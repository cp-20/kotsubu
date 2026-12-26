#!/usr/bin/env bash
# whole4.sh NAME=FOLDER...: whole conversions with the encoders in native/vp8FOLDER (the first one again as control), for the qualities in QS
set -euo pipefail
cd "$(dirname "$0")/../.."
export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm; mkdir -p packs; names=()
for a in "$@"; do n=${a%%=*}; rm -rf native/vp8; cp -r "native/vp8${a#*=}" native/vp8; bash native/compact.sh > "$OUT/compact-$n.txt" 2>&1 || { tail -20 "$OUT/compact-$n.txt"; exit 1; }
    cp -r dist "packs/$n"; cp build/wasm/raster.{wasm,mjs} "packs/$n/wasm/"; cp -r src/. "packs/$n/"; [[ ${#names[@]} != 0 ]] || { cp -r "packs/$n" packs/control; names=("packs/$n" packs/control); continue; }; names+=("packs/$n"); done
sha1sum packs/*/wasm/raster.wasm; lscpu | grep Model
for q in ${QS:-80 90}; do Q=$q SHARD=$((PART - 1))/$PARTS taskset -c 2 node --wasm-enforce-bounds-checks native/proto/whole.mjs "$OUT/whole$q.$PART.json" "${names[@]}"; done
