#!/usr/bin/env bash
# cloud-dense.sh: rooms for coarser waves by the size of the result, at five widths
set -euo pipefail
cd "$(dirname "$0")/../.."
export LAB= METRIC=$PWD/build/jxl BUTTER=1 Q=50,60,65,70,72,75,77,80,82,85,87,90,93; mkdir -p "$METRIC" build/proto
(cd "$METRIC"; curl -fsSL --retry 3 https://github.com/libjxl/libjxl/releases/download/v0.11.1/jxl-linux-x86_64-static-v0.11.1.tar.gz | tar xz) & a=$!
bash native/proto/build-real.sh old h & b=$!
wait $a; wait $b
pids=(); for i in 0 1 2 3; do (n=$((4 * (PART - 1) + i))
    for job in 128:2 200:2 360:2 640:3 1000:4; do w=${job%:*}; CACHE=$PWD/build/proto-cache-$i WIDTH=$w EVERY=${job#*:} SHARD=$n/$((4 * PARTS)) OUT=$OUT/dense-$w.$PART.$i.json node --wasm-enforce-bounds-checks native/proto/tune.mjs native/proto/dense.json; done) & pids+=($!); done
for p in "${pids[@]}"; do wait "$p"; done
