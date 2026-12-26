#!/usr/bin/env bash
# cloud-check.sh: 0.3.0, h and the new rule at six widths that the rule was not chosen with
set -euo pipefail
cd "$(dirname "$0")/../.."
export LAB= METRIC=$PWD/build/jxl BUTTER=1 Q=50,60,65,70,75,78,80,82,84,85,88,90,93; mkdir -p "$METRIC" build/proto
(cd "$METRIC"; curl -fsSL --retry 3 https://github.com/libjxl/libjxl/releases/download/v0.11.1/jxl-linux-x86_64-static-v0.11.1.tar.gz | tar xz) & a=$!
bash native/proto/build-real.sh old h n & b=$!
wait $a; wait $b
pids=(); for i in 0 1 2 3; do (n=$((4 * (PART - 1) + i))
    for job in 110:2 180:2 300:2 450:2 700:2 900:3; do w=${job%:*}; CACHE=$PWD/build/proto-cache-$i WIDTH=$w FROM=0 EVERY=${job#*:} SHARD=$n/$((4 * PARTS)) OUT=$OUT/check-$w.$PART.$i.json node --wasm-enforce-bounds-checks native/proto/tune.mjs native/proto/check.json; done) & pids+=($!); done
for p in "${pids[@]}"; do wait "$p"; done
