#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm
pack() { rm -rf native/vp8; cp -r "native/vp8$2" native/vp8; bash native/compact.sh > "$OUT/compact-$1.txt" 2>&1 || { tail -20 "$OUT/compact-$1.txt"; exit 1; }; mkdir -p packs; cp -r dist "packs/$1"; cp build/wasm/raster.{wasm,mjs} "packs/$1/wasm/"; cp -r src/. "packs/$1/"; }
pack h h; cp -r packs/h packs/control; pack new fin; pack base old
cmp -s packs/h/wasm/raster.wasm packs/new/wasm/raster.wasm && { echo "both modules are the same"; exit 1; }
lscpu | grep Model
SHARD=$((PART - 1))/$PARTS taskset -c 2 node --wasm-enforce-bounds-checks native/proto/whole.mjs "$OUT/whole.$PART.json" packs/h packs/control packs/new packs/base
