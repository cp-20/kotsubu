#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export BUILD_DIR="$PWD/build/native" OUT_DIR="$PWD/build/wasm"
test -e "$BUILD_DIR/font/font.h" || { echo "Run npm run build:wasm first." >&2; exit 2; }
bash native/test/run.sh
bash native/test/simd.sh
bash native/test/prove.sh
SANITIZE=1 OUT_DIR="$BUILD_DIR/sanitized" bash native/compact.sh
node native/test/module.mjs "$BUILD_DIR/sanitized/raster.mjs"
node native/test/memory.mjs "$BUILD_DIR/sanitized/raster.mjs"
node native/test/jpeg-transform.mjs
python3 native/vp8/tables.py "$BUILD_DIR/webp/src" | cmp native/vp8/tables.h -
bash native/proofs/check.sh
echo "Native tests and generated Lean artifacts passed."
