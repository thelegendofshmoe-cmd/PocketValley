#!/usr/bin/env bash
# Gathers the game as the app needs it, for build.sh (packed in the app) and pack-update.mjs (sent to it later).
#   android/www.sh folder
# version.txt inside is the time of the last change to the game, so a later change always counts as newer.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); game=$(dirname "$here"); to=$1
mkdir -p "$to/fonts"
cp "$game"/*.html "$game"/*.js "$to/"; cp "$here"/fonts/* "$to/fonts/"
# the web font is swapped for the packed one
sed -i -e '/<link rel="preconnect"/d' -e 's#<link href="https://fonts.googleapis.com[^>]*>#<link rel="stylesheet" href="fonts/fonts.css">#' "$to/index.html"
# phones that never updated their WebView don't know the short way to say this
sed -i 's/inset:0;/top:0;right:0;bottom:0;left:0;/g' "$to"/*.html
grep -q 'fonts/fonts.css' "$to/index.html" || { echo "index.html: the font link has changed, so it wasn't swapped"; exit 1; }
if grep -nE '(src|href)="(https?:)?//' "$to"/*.html; then echo "The page loads something from the web, which the app can't do"; exit 1; fi
[ "$(git -C "$game" rev-parse --is-shallow-repository)" = false ] || { echo "The whole history is needed to number this version (fetch-depth: 0)"; exit 1; }
n=${GAME_VERSION:-$(git -C "$game" log -1 --format=%ct -- ':(glob)*.html' ':(glob)*.js' android/fonts android/www.sh)}
[[ $n =~ ^[0-9]{1,15}$ ]] || { echo "No version number for the game"; exit 1; }
echo "$n" >"$to/version.txt"
