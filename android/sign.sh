#!/usr/bin/env bash
# Signs an app with the key made from SIGNING_PHRASE.
#   SIGNING_PHRASE=… android/sign.sh in.apk out.apk [update-folder]
# With an update folder it also packs the same game as an update for apps already on phones, signed with the same key.
# Android only installs an update that is signed with the same key as the app already on the phone. The key is worked
# out from the phrase every time and never stored, so the phrase is the one thing to keep. signing-cert.pem is the
# public half: it holds no secret, it's inside every copy of the app, and it lets this script catch a wrong phrase.
# Keep it out of public places all the same: updates are locked with a key worked out from it (pack-update.mjs).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); bt=$(ls -d "${ANDROID_HOME:?}"/build-tools/3[4-9].* | sort -V | tail -1)
cert=$here/signing-cert.pem; umask 077; w=$(mktemp -d); trap 'rm -rf "${w:?}"' EXIT
python3 -I - "$w/ec.der" <<'PY'
import hashlib, os, sys
phrase = " ".join(os.environ.get("SIGNING_PHRASE", "").split())
if len(phrase) < 20:
    sys.exit("SIGNING_PHRASE is missing or shorter than 20 characters")
n = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551  # order of the P-256 curve
k = hashlib.pbkdf2_hmac("sha256", phrase.encode(), b"com.pocketvalley.app signing key 1", 3_000_000, 48)
d = int.from_bytes(k, "big") % (n - 1) + 1
with open(sys.argv[1], "wb") as f:  # RFC 5915 private key; openssl works out the public half
    f.write(bytes.fromhex("30310201010420") + d.to_bytes(32, "big") + bytes.fromhex("a00a06082a8648ce3d030107"))
PY
openssl pkcs8 -topk8 -nocrypt -inform DER -in "$w/ec.der" -outform PEM -out "$w/key.pem"
openssl pkcs8 -topk8 -nocrypt -in "$w/key.pem" -outform DER -out "$w/key.pk8"
if [ ! -s "$cert" ]; then
  openssl req -new -x509 -key "$w/key.pem" -sha256 -days 18250 -subj "/CN=Pocket Valley" -out "$cert"
  echo "Made $cert. Commit it: every later version has to match it."
fi
[ "$(openssl x509 -in "$cert" -noout -pubkey)" = "$(openssl pkey -in "$w/key.pem" -pubout)" ] || {
  echo "This phrase doesn't match the one the app was first signed with, so phones would refuse the update."; exit 1; }
"$bt/apksigner" sign --key "$w/key.pk8" --cert "$cert" --out "$2" "$1"
"$bt/apksigner" verify --verbose --print-certs "$2" | grep -E '^Verifie[sd]|SHA-256 digest' || exit 1
if [ -n "${3:-}" ]; then "$here/www.sh" "$w/www"; node "$here/pack-update.mjs" "$w/www" "$w/key.pem" "$cert" "$3"; fi
