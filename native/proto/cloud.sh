#!/usr/bin/env bash
# cloud.sh LIST.json...: on GitHub Actions, one of PARTS machines. Every list becomes OUT/LIST.PIECE.json
set -euo pipefail
cd "$(dirname "$0")/../.."
export LAB= CACHE=$PWD/build/proto-cache METRIC=$PWD/build/jxl
mkdir -p "$METRIC" build/proto
(cd "$METRIC"; curl -fsSL --retry 3 https://github.com/libjxl/libjxl/releases/download/v0.11.1/jxl-linux-x86_64-static-v0.11.1.tar.gz | tar xz; find . -name 'ssimulacra2' -o -name 'butteraugli_main') & a=$!
(for m in ${MODULES:-now}; do bash native/proto/build.sh "$m"; done) & b=$!
wait $a; wait $b
pids=()
for i in 0 1 2 3; do
    (for list in "$@"; do SHARD=$((4 * (PART - 1) + i))/$((4 * PARTS)) OUT=$OUT/$list.$PART.$i.json node --wasm-enforce-bounds-checks native/proto/tune.mjs "native/proto/$list.json"; done) & pids+=($!)
done
for p in "${pids[@]}"; do wait "$p"; done
