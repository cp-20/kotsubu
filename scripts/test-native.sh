#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export BUILD_DIR="$PWD/build/native" OUT_DIR="$PWD/build/wasm"
export PROXY_FONT="$BUILD_DIR/font/Abel-Regular.ttf" CARGO_TARGET_DIR="$BUILD_DIR/test"
test -e "$PROXY_FONT" || { echo "Run npm run build:wasm first." >&2; exit 2; }
cargo test --quiet --locked --manifest-path native/parsers/Cargo.toml
cargo test --quiet --locked --manifest-path native/complete/rare/Cargo.toml
bash native/test/run.sh
bash native/test/prove.sh
SANITIZE=1 OUT_DIR="$BUILD_DIR/sanitized" bash native/compact.sh
node native/test/module.mjs "$BUILD_DIR/sanitized/raster.mjs"
python3 native/vp8/tables.py "$BUILD_DIR/webp/src" | cmp native/vp8/tables.h -
lean -j1 native/test/Offsets.lean
export LEAN_PATH="$BUILD_DIR/lean"
mkdir -p "$LEAN_PATH"
for name in Geometry Memory; do
    lean -j1 -o "$LEAN_PATH/$name.olean" "native/$name.lean"
done
for file in native/geometry.h src/engine/geometry.mjs test/memory-plans.mjs; do
    lean -j1 --run native/Write.lean "${file##*/}" | cmp "$file" -
done
cd native/complete
lean -j1 --run Size.lean | cmp ../../src/engine/choose.mjs -
lean -j1 --run Size.lean header | cmp size-check.h -
echo "Native tests and generated Lean artifacts passed."
