package com.pocketvalley.app;

import android.content.Context;
import android.content.pm.ApplicationInfo;
import android.content.pm.PackageManager;
import android.util.AtomicFile;
import android.util.Base64;
import android.util.Log;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.net.HttpURLConnection;
import java.net.URL;
import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.security.Signature;
import java.security.cert.CertificateFactory;
import java.util.Properties;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.zip.ZipEntry;
import java.util.zip.ZipInputStream;

import javax.crypto.Cipher;
import javax.crypto.spec.GCMParameterSpec;
import javax.crypto.spec.SecretKeySpec;

/**
 * Fetches newer game files and decides which copy of the game to open.
 *
 * The address in res/values/update.xml holds latest.txt, a short note signed with the app's own key, and the file it
 * names. Nothing is used unless the signature, size and checksum all fit, and each version is unpacked into a folder of
 * its own that only gets its real name once it is whole. The copy packed in the app is always there to fall back on.
 * Worlds are kept elsewhere and are never written here. android/pack-update.mjs makes the files.
 */
class Updates {
    static final String TAG = "PocketValley";
    /** What this app offers the game (window.PVApp and so on). Raise it when a game version needs a newer app. */
    static final int SHELL = 1;
    static final long CHECK_EVERY = 15 * 60_000L;
    static final int MAX_NOTE = 4096, MAX_FILE = 16 << 20, MAX_GAME = 64 << 20, MAX_TRIES = 3;
    static final ExecutorService NET = Executors.newSingleThreadExecutor();

    final Context app;
    final File dir;
    final AtomicFile notes;
    final long packed;
    private long lastCheck;

    Updates(Context c) {
        app = c.getApplicationContext();
        dir = new File(app.getNoBackupFilesDir(), "game");
        dir.mkdirs();
        notes = new AtomicFile(new File(dir, "notes"));
        long n = 0;
        try (InputStream in = app.getAssets().open("www/version.txt")) {
            n = Long.parseLong(new String(read(in, 64), StandardCharsets.US_ASCII).trim());
        } catch (IOException | NumberFormatException e) {
            Log.w(TAG, "The packed game has no version", e);
        }
        packed = n;
    }

    /** The newest good version on the phone: a folder, or null for the one packed in the app. */
    synchronized File newest() {
        Properties p = notes();
        long best = packed;
        String[] names = dir.list();
        if (names != null) for (String s : names) {
            if (s.matches("[0-9]{1,15}") && Long.parseLong(s) > best && Long.parseLong(s) > number(p, "bad")
                    && new File(dir, s + "/index.html").isFile()) best = Long.parseLong(s);
        }
        return best == packed ? null : new File(dir, "" + best);
    }

    static long version(File game, long packed) {
        return game == null ? packed : Long.parseLong(game.getName());
    }

    /** Picks the version to open now. One that has never opened properly gets a few goes, then it is dropped. */
    synchronized File open() {
        for (;;) {
            File game = newest();
            if (game == null) return null;
            Properties p = notes();
            long n = version(game, packed);
            if (number(p, "opened") >= n) return game;
            long tries = number(p, "trying") == n ? number(p, "tries") : 0;
            if (tries >= MAX_TRIES) {
                failed(game);
                continue;
            }
            if (tries == 0) keepWorld();
            p.setProperty("trying", "" + n);
            p.setProperty("tries", "" + (tries + 1));
            write(p);
            return game;
        }
    }

    /** Called once the page is up. True the first time a new version opens. */
    synchronized boolean opened(File game) {
        Properties p = notes();
        long n = version(game, packed);
        if (game == null || number(p, "opened") >= n) return false;
        p.setProperty("opened", "" + n);
        write(p);
        Log.i(TAG, "Opened update " + n);
        String[] names = dir.list(); // older copies have done their job
        if (names != null) for (String s : names) if (s.matches("[0-9]{1,15}") && Long.parseLong(s) < n) delete(new File(dir, s));
        return true;
    }

    /** A version that doesn't open is never tried again, only newer ones. */
    synchronized void failed(File game) {
        Properties p = notes();
        p.setProperty("bad", game.getName());
        write(p);
        delete(game);
        Log.w(TAG, "Dropped update " + game.getName());
    }

    /** A spare copy of the world from just before a new version first opens it. Nothing reads it by itself. */
    private void keepWorld() {
        synchronized (MainActivity.FILE_LOCK) {
            File to = new File(dir, "world-before-update.json");
            try (InputStream in = new AtomicFile(new File(app.getFilesDir(), "world.json")).openRead();
                 FileOutputStream out = new FileOutputStream(to)) {
                byte[] b = new byte[65536];
                for (int k; (k = in.read(b)) > 0; ) out.write(b, 0, k);
            } catch (IOException e) {
                // no world yet
            }
        }
    }

    /** Looks for a newer version in the background, and runs `ready` if one has arrived. Being offline is fine. */
    void check(Runnable ready) {
        long now = android.os.SystemClock.elapsedRealtime();
        String at = address();
        if (at.isEmpty() || lastCheck != 0 && now - lastCheck < CHECK_EVERY) return;
        lastCheck = now;
        NET.execute(() -> {
            try {
                if (fetch(at)) ready.run();
            } catch (Exception e) {
                lastCheck = 0; // look again next time the game comes up
                Log.i(TAG, "No update: " + e);
            }
        });
    }

    private boolean debug() {
        return (app.getApplicationInfo().flags & ApplicationInfo.FLAG_DEBUGGABLE) != 0;
    }

    private String address() {
        String at = app.getString(R.string.update_address).trim();
        if (debug()) { // the tests serve their own updates
            try (InputStream in = new FileInputStream(new File(app.getFilesDir(), "update-address"))) {
                return new String(read(in, 200), StandardCharsets.UTF_8).trim();
            } catch (IOException e) {
                return at;
            }
        }
        return at.startsWith("https://") ? at : "";
    }

    private boolean fetch(String at) throws Exception {
        if (!at.endsWith("/")) at += "/";
        String note = new String(get(at + "latest.txt", MAX_NOTE), StandardCharsets.UTF_8);
        int cut = note.lastIndexOf("signature=");
        if (!note.startsWith("pocket-valley-update 1\n") || cut < 0) throw new IOException("not an update note");
        byte[] cert = certificate();
        Signature sig = Signature.getInstance("SHA256withECDSA");
        sig.initVerify(CertificateFactory.getInstance("X.509").generateCertificate(new ByteArrayInputStream(cert)));
        sig.update(note.substring(0, cut).getBytes(StandardCharsets.UTF_8));
        if (!sig.verify(Base64.decode(note.substring(cut + 10).trim(), Base64.DEFAULT))) throw new IOException("not signed by us");

        Properties u = new Properties();
        u.load(new java.io.StringReader(note.substring(note.indexOf('\n') + 1, cut)));
        long n = number(u, "game"), size = number(u, "size");
        synchronized (this) {
            if (n <= version(newest(), packed) || n <= number(notes(), "bad")) return false; // already here, older, or didn't work
        }
        if (number(u, "shell") > SHELL) throw new IOException("version " + n + " needs a newer app");
        if (size <= 0 || size > MAX_FILE) throw new IOException("wrong size");
        byte[] file = get(at + "game-" + n + ".bin", (int) size);
        String sum = String.format("%064x", new java.math.BigInteger(1, MessageDigest.getInstance("SHA-256").digest(file)));
        if (file.length != size || !sum.equals(u.getProperty("sha256"))) throw new IOException("the file didn't arrive whole");

        // the file is locked with a key worked out from the app's own certificate, so only the app can read it
        MessageDigest d = MessageDigest.getInstance("SHA-256");
        d.update("pocket-valley-update file\n".getBytes(StandardCharsets.US_ASCII));
        Cipher c = Cipher.getInstance("AES/GCM/NoPadding");
        c.init(Cipher.DECRYPT_MODE, new SecretKeySpec(d.digest(cert), "AES"), new GCMParameterSpec(128, file, 0, 12));
        unpack(c.doFinal(file, 12, file.length - 12), n);
        Log.i(TAG, "Update " + n + " is ready");
        return true;
    }

    private void unpack(byte[] zip, long n) throws IOException {
        File part = new File(dir, "part"), done = new File(dir, "" + n);
        delete(part);
        int left = MAX_GAME;
        try (ZipInputStream in = new ZipInputStream(new ByteArrayInputStream(zip))) {
            for (ZipEntry e; (e = in.getNextEntry()) != null; ) {
                if (e.isDirectory()) continue;
                if (!e.getName().matches("([A-Za-z0-9_-][A-Za-z0-9._-]*/)?[A-Za-z0-9_-][A-Za-z0-9._-]*")) throw new IOException("odd file name");
                File f = new File(part, e.getName());
                f.getParentFile().mkdirs();
                byte[] b = read(in, left);
                left -= b.length;
                try (FileOutputStream out = new FileOutputStream(f)) {
                    out.write(b);
                    out.getFD().sync();
                }
            }
        }
        if (!new File(part, "index.html").isFile()) throw new IOException("no game inside");
        synchronized (this) {
            delete(done);
            if (!part.renameTo(done)) throw new IOException("could not keep the update");
        }
    }

    private byte[] certificate() throws PackageManager.NameNotFoundException {
        @SuppressWarnings("deprecation")
        android.content.pm.Signature[] s = app.getPackageManager().getPackageInfo(app.getPackageName(), PackageManager.GET_SIGNATURES).signatures;
        return s[0].toByteArray();
    }

    private static byte[] get(String url, int max) throws IOException {
        HttpURLConnection c = (HttpURLConnection) new URL(url).openConnection();
        c.setConnectTimeout(15000);
        c.setReadTimeout(20000);
        c.setUseCaches(false);
        try {
            if (c.getResponseCode() != 200) throw new IOException("answer " + c.getResponseCode());
            return read(c.getInputStream(), max);
        } finally {
            c.disconnect();
        }
    }

    private static byte[] read(InputStream in, int max) throws IOException {
        ByteArrayOutputStream out = new ByteArrayOutputStream();
        byte[] b = new byte[16384];
        for (int k; (k = in.read(b)) > 0; ) {
            if (out.size() + k > max) throw new IOException("too big");
            out.write(b, 0, k);
        }
        return out.toByteArray();
    }

    private Properties notes() {
        Properties p = new Properties();
        try (InputStream in = notes.openRead()) {
            p.load(in);
        } catch (IOException | IllegalArgumentException e) {
            // nothing noted yet
        }
        return p;
    }

    private void write(Properties p) {
        FileOutputStream out = null;
        try {
            out = notes.startWrite();
            p.store(out, null);
            notes.finishWrite(out);
        } catch (IOException e) {
            notes.failWrite(out);
        }
    }

    private static long number(Properties p, String key) {
        try {
            return Long.parseLong(p.getProperty(key, "0"));
        } catch (NumberFormatException e) {
            return 0;
        }
    }

    private static void delete(File f) {
        File[] in = f.listFiles();
        if (in != null) for (File x : in) delete(x);
        f.delete();
    }
}
