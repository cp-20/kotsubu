#!/usr/bin/env bash
# whole.sh: on GitHub Actions (gha -b -T emscripten): the time of whole conversions with the old encoder (native/vp8old), the new one and a copy of the old one
set -euo pipefail
cd "$(dirname "$0")/../.."
export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm
pack() { bash native/compact.sh > "$OUT/compact-$1.txt" 2>&1 || { tail -20 "$OUT/compact-$1.txt"; exit 1; }; mkdir -p packs; cp -r dist "packs/$1"; cp build/wasm/raster.{wasm,mjs} "packs/$1/wasm/"; cp -r src/. "packs/$1/"; }
pack new
mv native/vp8 native/vp8keep; cp -r native/vp8old native/vp8; pack old; cp -r packs/old packs/control
rm -rf native/vp8; mv native/vp8keep native/vp8
cmp -s packs/old/wasm/raster.wasm packs/new/wasm/raster.wasm && { echo "both modules are the same"; exit 1; }
lscpu | grep Model
SHARD=$((PART - 1))/$PARTS taskset -c 2 node --wasm-enforce-bounds-checks native/proto/whole.mjs "$OUT/whole.$PART.json" packs/old packs/control packs/new
