#!/usr/bin/env bash
# Packs the game files in the repo's main folder into an unsigned Android app.
# Needs a JDK and the Android SDK (ANDROID_HOME) with platform 35 and build tools. No Gradle, no downloads.
#   android/build.sh out.apk            the real thing
#   android/build.sh out.apk debug      a copy the tests can look inside
#   VERSION_CODE=2 android/build.sh …   overrides version.txt (used to test updating)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); game=$(dirname "$here"); out=$1; mode=${2:-release}
sdk=${ANDROID_HOME:?set ANDROID_HOME to the Android SDK}
bt=$(ls -d "$sdk"/build-tools/3[4-9].* | sort -V | tail -1); jar=$sdk/platforms/android-35/android.jar
code=${VERSION_CODE:-$(sed -n 's/^code=//p' "$here/version.txt")}; name=$(sed -n 's/^name=//p' "$here/version.txt")
w=$(mktemp -d); trap 'rm -rf "${w:?}"' EXIT

mkdir -p "$w/classes" "$w/dex"
"$here/www.sh" "$w/assets/www"
cp "$here/AndroidManifest.xml" "$w/AndroidManifest.xml"
# the tests serve updates from the computer next to the emulated phone, which has no https
if [ "$mode" = debug ]; then sed -i 's/<application$/<application android:usesCleartextTraffic="true"/' "$w/AndroidManifest.xml"; grep -q usesCleartext "$w/AndroidManifest.xml"; fi

"$bt/aapt2" compile --dir "$here/res" -o "$w/res.zip"
"$bt/aapt2" link -o "$w/app.apk" -I "$jar" --manifest "$w/AndroidManifest.xml" -A "$w/assets" --java "$w/gen" \
  --version-code "$code" --version-name "$name" $([ "$mode" = debug ] && echo --debug-mode) "$w/res.zip"
javac -nowarn -Xlint:-options -source 8 -target 8 -bootclasspath "$jar:$bt/core-lambda-stubs.jar" -d "$w/classes" $(find "$here/src" "$w/gen" -name '*.java')
"$bt/d8" --min-api 26 --lib "$jar" --output "$w/dex" $(find "$w/classes" -name '*.class')
(cd "$w/dex" && zip -q "$w/app.apk" classes.dex)
"$bt/zipalign" -f -p 4 "$w/app.apk" "$out"
echo "Game $(cat "$w/assets/www/version.txt")"
echo "Built $out ($mode, version $name, code $code, $(stat -c %s "$out") bytes)"
