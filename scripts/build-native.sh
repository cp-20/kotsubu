#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for tool in emcc em++ emcmake cmake ninja patch curl rustc cargo python3; do
    command -v "$tool" >/dev/null || { echo "Missing build tool: $tool" >&2; exit 2; }
done
export BUILD_DIR="$PWD/build/native" OUT_DIR="$PWD/build/wasm"
export HEIC_BUILD_DIR="$BUILD_DIR/heic" AVIF_BUILD_DIR="$BUILD_DIR/avif"
export LIVE_GIF=1 LIVE_WRITER=1
bash native/complete/build.sh
node scripts/assets.mjs
