#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export BUILD_DIR="$PWD/build/native" OUT_DIR="$PWD/build/wasm"
export PROXY_FONT="$BUILD_DIR/font/Abel-Regular.ttf" CARGO_TARGET_DIR="$BUILD_DIR/test"
test -e "$PROXY_FONT" || { echo "Run npm run build:wasm first." >&2; exit 2; }
cargo test --quiet --locked --features emoji,wide --manifest-path native/resize/Cargo.toml
cargo test --quiet --locked --manifest-path native/complete/rare/Cargo.toml
bash native/live/check-lowlevel.sh
cd native/complete
lean -j1 --run Size.lean | cmp ../../src/engine/choose.mjs -
lean -j1 --run Size.lean header | cmp size-check.h -
echo "Native tests and generated Lean artifacts passed."
