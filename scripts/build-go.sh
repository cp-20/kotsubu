#!/usr/bin/env bash
# Write the module of the Go package and the notices for what is inside: build-go.sh, after `npm run build`.
# It is the same C code as raster.wasm, but without relaxed SIMD instructions, which wazero doesn't know.
set -euo pipefail
cd "$(dirname "$0")/.."
export BUILD_DIR="$PWD/build/native" OUT_DIR="$PWD/build/go"
mkdir -p "$OUT_DIR"
RELAXED=0 bash native/compact.sh
install -m 644 "$OUT_DIR/raster.wasm" go/raster.wasm
node scripts/go-notices.mjs
cp LICENSE go/LICENSE
