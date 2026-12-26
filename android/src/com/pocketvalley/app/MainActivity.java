package com.pocketvalley.app;

import android.app.Activity;
import android.content.ClipData;
import android.content.ClipboardManager;
import android.content.pm.ApplicationInfo;
import android.graphics.Color;
import android.graphics.Insets;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.os.SystemClock;
import android.util.AtomicFile;
import android.view.MotionEvent;
import android.view.WindowInsets;
import android.view.WindowManager;
import android.webkit.JavascriptInterface;
import android.webkit.RenderProcessGoneDetail;
import android.webkit.WebResourceRequest;
import android.webkit.WebResourceResponse;
import android.webkit.WebSettings;
import android.webkit.WebView;
import android.webkit.WebViewClient;
import android.widget.FrameLayout;
import android.widget.TextView;
import android.widget.Toast;

import java.io.ByteArrayInputStream;
import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.util.Collections;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;

/** Pocket Valley: shows the game files on the phone (packed in the app, or a newer copy from Updates), and keeps the world in a file on the phone. */
public class MainActivity extends Activity {
    // A made-up address that Google reserves for apps' own files. The page itself never goes online.
    static final String HOST = "appassets.androidplatform.net";
    static final String START = "https://" + HOST + "/index.html";
    static final int PANEL = 0xff203d37;
    static final Object FILE_LOCK = new Object();
    static final ExecutorService DISK = Executors.newSingleThreadExecutor();

    FrameLayout root;
    WebView web;
    Updates updates;
    private String page; // the address of the newest load. Each has its own, to tell a page that was cut off from the one replacing it
    private int loads;
    volatile File game; // the version that is open: a folder from Updates, or null for the one packed in the app
    boolean touched;
    long leftAt;
    static final long AWAY = 10 * 60_000L;

    @Override
    protected void onCreate(Bundle state) {
        super.onCreate(state);
        updates = new Updates(this);
        root = new FrameLayout(this);
        root.setBackgroundColor(PANEL);
        setContentView(root);
        fitScreen();
        openGame();
    }

    /** Keeps the game clear of the status bar, the navigation bar, the camera hole and the keyboard. */
    void fitScreen() {
        if (Build.VERSION.SDK_INT < 30) return; // older Android does this by itself
        getWindow().setDecorFitsSystemWindows(false);
        WindowManager.LayoutParams lp = getWindow().getAttributes();
        lp.layoutInDisplayCutoutMode = WindowManager.LayoutParams.LAYOUT_IN_DISPLAY_CUTOUT_MODE_ALWAYS;
        getWindow().setAttributes(lp);
        root.setOnApplyWindowInsetsListener((v, all) -> {
            Insets in = all.getInsets(WindowInsets.Type.systemBars() | WindowInsets.Type.displayCutout() | WindowInsets.Type.ime());
            v.setPadding(in.left, in.top, in.right, in.bottom);
            return WindowInsets.CONSUMED;
        });
    }

    void openGame() {
        boolean debug = (getApplicationInfo().flags & ApplicationInfo.FLAG_DEBUGGABLE) != 0;
        try {
            WebView.setWebContentsDebuggingEnabled(debug);
            web = new WebView(this);
        } catch (RuntimeException e) {
            TextView t = new TextView(this);
            t.setTextColor(Color.WHITE);
            t.setPadding(48, 96, 48, 48);
            t.setTextSize(18);
            t.setText("Pocket Valley needs Android System WebView. Update or turn it on in the Play Store, then open the game again.");
            root.addView(t);
            return;
        }
        web.setBackgroundColor(PANEL);
        web.setOverScrollMode(WebView.OVER_SCROLL_NEVER);
        web.setHorizontalScrollBarEnabled(false);
        web.setVerticalScrollBarEnabled(false);
        WebSettings s = web.getSettings();
        s.setJavaScriptEnabled(true);
        s.setDomStorageEnabled(true);
        s.setBlockNetworkLoads(true);
        s.setAllowFileAccess(false);
        s.setAllowContentAccess(false);
        s.setTextZoom(100); // the tool bar is laid out for the game's own text size
        web.setWebViewClient(new GameFiles());
        web.addJavascriptInterface(new Bridge(), "PVApp");
        root.addView(web, new FrameLayout.LayoutParams(FrameLayout.LayoutParams.MATCH_PARENT, FrameLayout.LayoutParams.MATCH_PARENT));
        load();
    }

    /** Opens the newest version of the game that is on the phone. */
    void load() {
        touched = false;
        game = updates.open();
        page = START + "?" + ++loads;
        web.loadUrl(page);
    }

    /** A newer version has just arrived. It opens at once if nothing has been touched yet, and otherwise next time. */
    void updateReady() {
        if (isDestroyed() || web == null) return;
        if (!touched) load();
        else Toast.makeText(this, "A new version is ready. It opens the next time you start the game.", Toast.LENGTH_LONG).show();
    }

    @Override
    public boolean dispatchTouchEvent(MotionEvent e) {
        touched = true;
        return super.dispatchTouchEvent(e);
    }

    /** Hands the page its files from inside the app, and nothing else. */
    class GameFiles extends WebViewClient {
        @Override
        public WebResourceResponse shouldInterceptRequest(WebView v, WebResourceRequest rq) {
            Uri u = rq.getUrl();
            String path = u.getPath();
            if (HOST.equals(u.getHost()) && path != null && !path.contains("..")) {
                try {
                    File from = game;
                    return new WebResourceResponse(type(path), "utf-8", 200, "OK", Collections.singletonMap("Cache-Control", "no-store"),
                            from == null ? getAssets().open("www" + path) : new FileInputStream(new File(from, path)));
                } catch (IOException e) {
                    // not one of the game's files
                }
            }
            return new WebResourceResponse("text/plain", "utf-8", 404, "Not found",
                    Collections.<String, String>emptyMap(), new ByteArrayInputStream(new byte[0]));
        }

        @Override
        public void onPageFinished(WebView v, String url) {
            File from = game;
            String at = page;
            if (from == null || v != web || !at.equals(url)) return;
            v.evaluateJavascript("location.href!=='" + at + "'?null:typeof globalThis.__pvBack==='function'", up -> { // the last thing the game sets up
                if (!at.equals(page) || web == null || "null".equals(up)) return;
                if (!"true".equals(up)) {
                    updates.failed(from);
                    load();
                } else if (updates.opened(from)) {
                    Toast.makeText(MainActivity.this, "Pocket Valley is up to date with the newest version.", Toast.LENGTH_LONG).show();
                }
            });
        }

        @Override
        public boolean shouldOverrideUrlLoading(WebView v, WebResourceRequest rq) {
            return true; // the game is one page, so there is nowhere to go
        }

        @Override
        public boolean onRenderProcessGone(WebView v, RenderProcessGoneDetail d) {
            // Android can stop the page to free memory. Open the game again; the world is in its file.
            root.removeView(v);
            v.destroy();
            web = null;
            openGame();
            return true;
        }
    }

    static String type(String path) {
        if (path.endsWith(".html")) return "text/html";
        if (path.endsWith(".js")) return "text/javascript";
        if (path.endsWith(".css")) return "text/css";
        if (path.endsWith(".woff2")) return "font/woff2";
        if (path.endsWith(".png")) return "image/png";
        if (path.endsWith(".jpg")) return "image/jpeg";
        if (path.endsWith(".svg")) return "image/svg+xml";
        if (path.endsWith(".json")) return "application/json";
        return "application/octet-stream";
    }

    /** What the game can ask of the phone (window.PVApp in game.js and move.js). */
    class Bridge {
        final AtomicFile file = new AtomicFile(new File(getFilesDir(), "world.json"));
        final ClipboardManager clip = (ClipboardManager) getSystemService(CLIPBOARD_SERVICE);

        @JavascriptInterface
        public void save(String world) {
            DISK.execute(() -> {
                synchronized (FILE_LOCK) {
                    FileOutputStream out = null;
                    try {
                        // written beside the old file and swapped in only once it is whole
                        out = file.startWrite();
                        out.write(world.getBytes(StandardCharsets.UTF_8));
                        file.finishWrite(out);
                    } catch (IOException e) {
                        file.failWrite(out);
                    }
                }
            });
        }

        @JavascriptInterface
        public String load() {
            synchronized (FILE_LOCK) {
                try {
                    return new String(file.readFully(), StandardCharsets.UTF_8);
                } catch (IOException e) {
                    return null; // no world yet
                }
            }
        }

        @JavascriptInterface
        public boolean copy(String text) {
            try {
                clip.setPrimaryClip(ClipData.newPlainText("Pocket Valley world", text));
                return true;
            } catch (RuntimeException e) {
                return false; // too big for this phone's clipboard
            }
        }

        @JavascriptInterface
        public String paste() {
            try {
                ClipData d = clip.getPrimaryClip();
                return d == null || d.getItemCount() == 0 ? "" : String.valueOf(d.getItemAt(0).coerceToText(MainActivity.this));
            } catch (RuntimeException e) {
                return "";
            }
        }
    }

    @Override
    protected void onPause() {
        if (web != null) web.evaluateJavascript("globalThis.__pvSave&&__pvSave()", null);
        super.onPause();
    }

    @Override
    protected void onStop() {
        if (web != null) web.onPause();
        leftAt = SystemClock.elapsedRealtime();
        super.onStop();
    }

    @Override
    protected void onStart() {
        super.onStart();
        if (web == null) return;
        web.onResume();
        // back after a while: a version that arrived earlier opens now. Leaving saved the world.
        File newest = updates.newest();
        if (leftAt != 0 && SystemClock.elapsedRealtime() - leftAt > AWAY && newest != null && !newest.equals(game)) load();
        updates.check(() -> runOnUiThread(this::updateReady));
    }

    @Override
    protected void onDestroy() {
        if (web != null) {
            root.removeView(web);
            web.destroy();
        }
        super.onDestroy();
    }

    @Override
    @SuppressWarnings("deprecation")
    public void onBackPressed() {
        if (web == null) {
            super.onBackPressed();
            return;
        }
        web.evaluateJavascript("!!(globalThis.__pvBack&&__pvBack())", closed -> {
            if (!"true".equals(closed)) moveTaskToBack(true);
        });
    }
}
