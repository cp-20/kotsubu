#!/usr/bin/env bash
# Get the font for texts in SVG files. font.mjs turns it into font/font.h.
set -euo pipefail
source "$(dirname "$0")/../fetch.sh"
fonts=https://raw.githubusercontent.com/google/fonts/9437b806936896fa1a8c812e561067a5f30f5933/ofl/abel
fetch "$BUILD_DIR/src/Abel-Regular.ttf" $fonts/Abel-Regular.ttf 8809dcad25318225052f88333e208c5aad4adcb7b2c934c135735ec19aa410b4
fetch "$BUILD_DIR/src/Abel-OFL.txt" $fonts/OFL.txt 4f4bc3806a1e55789c6ef75ca5fc628297b05292f74966474dc0d40324abc609
