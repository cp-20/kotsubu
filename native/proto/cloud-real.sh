#!/usr/bin/env bash
# cloud-real.sh LIST MODULE...: the times of these encoders on one machine (one process, nothing next to it), after their bytes and scores with 4 processes
set -euo pipefail
cd "$(dirname "$0")/../.."; list=$1; shift
export LAB= CACHE=$PWD/build/proto-cache METRIC=$PWD/build/jxl
mkdir -p "$METRIC" build/proto
(cd "$METRIC"; curl -fsSL --retry 3 https://github.com/libjxl/libjxl/releases/download/v0.11.1/jxl-linux-x86_64-static-v0.11.1.tar.gz | tar xz) & a=$!
bash native/proto/build-real.sh "$@" & b=$!
wait $a; wait $b
pids=(); for i in 0 1 2 3; do SHARD=$((4 * (PART - 1) + i))/$((4 * PARTS)) OUT=$OUT/$list.$PART.$i.json node --wasm-enforce-bounds-checks native/proto/tune.mjs "native/proto/$list.json" & pids+=($!); done
for p in "${pids[@]}"; do wait "$p"; done
[[ -z ${NOTIMES:-} ]] || exit 0
lscpu | grep Model
taskset -c 2 node --wasm-enforce-bounds-checks native/proto/time.mjs "$OUT/time.$PART.json" "$@"
