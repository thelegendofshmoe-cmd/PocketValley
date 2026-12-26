#!/usr/bin/env bash
# Starts an emulated phone on a GitHub runner, with its connection off.
#   android/test/phone.sh 35 720x1520-320        Android version (API) and screen
set -euo pipefail
api=$1 screen=$2
echo 'KERNEL=="kvm", GROUP="kvm", MODE="0666", OPTIONS+="static_node=kvm"' | sudo tee /etc/udev/rules.d/99-kvm.rules
sudo udevadm control --reload-rules; sudo udevadm trigger --name-match=kvm; sleep 1
export ANDROID_AVD_HOME=$HOME/avd PATH=$ANDROID_HOME/platform-tools:$PATH; mkdir -p "$ANDROID_AVD_HOME"
echo "$ANDROID_HOME/platform-tools" >>"$GITHUB_PATH"
sm=$ANDROID_HOME/cmdline-tools/latest/bin
$sm/sdkmanager --install "platform-tools" "emulator" "system-images;android-$api;google_apis;x86_64" </dev/null >sdk.log || { tail -5 sdk.log; exit 1; }
echo no | $sm/avdmanager create avd -n phone -k "system-images;android-$api;google_apis;x86_64" -d pixel_5
# a smaller screen, because everything here is drawn by the processor
c=$ANDROID_AVD_HOME/phone.avd/config.ini; sed -i -E '/^(hw\.lcd\.|skin\.|hw\.device\.|showDeviceFrame)/d' "$c"
IFS=x- read -r w h d <<<"$screen"
printf "hw.lcd.width=$w\nhw.lcd.height=$h\nhw.lcd.density=$d\nskin.name=${w}x$h\nskin.path=_no_skin\n" >>"$c"
nohup $ANDROID_HOME/emulator/emulator -avd phone -no-window -no-audio -no-boot-anim -no-snapshot -gpu swiftshader_indirect -memory 4096 -cores 4 >emu.log 2>&1 &
timeout 400 adb wait-for-device shell 'while [ -z "$(getprop sys.boot_completed)" ]; do sleep 2; done'
adb shell settings put global hide_error_dialogs 1; sleep 20; adb shell svc wifi disable; adb shell svc data disable; adb shell input keyevent 82
adb shell getprop ro.build.version.release
