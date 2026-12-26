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

# The game: every .js and .html in the main folder, with the web font swapped for the packed one.
mkdir -p "$w/assets/www/fonts" "$w/classes" "$w/dex"
cp "$game"/*.html "$game"/*.js "$w/assets/www/"
cp "$here"/fonts/* "$w/assets/www/fonts/"
sed -i -e '/<link rel="preconnect"/d' -e 's#<link href="https://fonts.googleapis.com[^>]*>#<link rel="stylesheet" href="fonts/fonts.css">#' "$w/assets/www/index.html"
# phones that never updated their WebView don't know the short way to say this
sed -i 's/inset:0;/top:0;right:0;bottom:0;left:0;/g' "$w"/assets/www/*.html
grep -q 'fonts/fonts.css' "$w/assets/www/index.html" || { echo "index.html: the font link has changed, so it wasn't swapped"; exit 1; }
if grep -nE '(src|href)="(https?:)?//' "$w"/assets/www/*.html; then echo "The page loads something from the web, which the app can't do"; exit 1; fi

"$bt/aapt2" compile --dir "$here/res" -o "$w/res.zip"
"$bt/aapt2" link -o "$w/app.apk" -I "$jar" --manifest "$here/AndroidManifest.xml" -A "$w/assets" \
  --version-code "$code" --version-name "$name" $([ "$mode" = debug ] && echo --debug-mode) "$w/res.zip"
javac -nowarn -Xlint:-options -source 8 -target 8 -bootclasspath "$jar:$bt/core-lambda-stubs.jar" -d "$w/classes" $(find "$here/src" -name '*.java')
"$bt/d8" --min-api 26 --lib "$jar" --output "$w/dex" $(find "$w/classes" -name '*.class')
(cd "$w/dex" && zip -q "$w/app.apk" classes.dex)
"$bt/zipalign" -f -p 4 "$w/app.apk" "$out"
echo "Built $out ($mode, version $name, code $code, $(stat -c %s "$out") bytes)"
