#!/usr/bin/env bash
# Write the modules of the Go package and the notices for what is inside: build-go.sh, after `npm run build`.
# They are the same C code as raster.wasm and avif-write.wasm, but without relaxed SIMD instructions, which wazero doesn't know.
set -euo pipefail
cd "$(dirname "$0")/.."
export BUILD_DIR="$PWD/build/native" OUT_DIR="$PWD/build/go"
mkdir -p "$OUT_DIR"
export RELAXED=0
bash native/compact.sh
MODULES=avif-write bash native/complete/avif-link.sh
install -m 644 "$OUT_DIR/raster.wasm" go/raster.wasm
install -m 644 "$OUT_DIR/avif-write.wasm" go/avif.wasm
node scripts/go-notices.mjs
cp LICENSE go/LICENSE
