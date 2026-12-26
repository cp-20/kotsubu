#!/usr/bin/env bash
# cloud-lib.sh LIST...: libwebp without one of its parts, on GitHub Actions (needs -b for its source)
set -euo pipefail
cd "$(dirname "$0")/../.."
export LAB= METRIC=$PWD/build/jxl BUTTER=1; mkdir -p "$METRIC" build/proto
(cd "$METRIC"; curl -fsSL --retry 3 https://github.com/libjxl/libjxl/releases/download/v0.11.1/jxl-linux-x86_64-static-v0.11.1.tar.gz | tar xz) & a=$!
bash native/proto/build-lib.sh; bash native/proto/build-real.sh ${REAL:-old h}
wait $a
pids=(); for i in 0 1 2 3; do (for l in "$@"; do CACHE=$PWD/build/proto-cache-$i SHARD=$((4 * (PART - 1) + i))/$((4 * PARTS)) OUT=$OUT/$l.$PART.$i.json node --wasm-enforce-bounds-checks native/proto/tune.mjs "native/proto/$l.json"; done) & pids+=($!); done
for p in "${pids[@]}"; do wait "$p"; done
[[ -n ${TIMES_OF:-} ]] || exit 0
lscpu | grep Model
for q in ${TIME_QS:-80}; do for i in 0 1; do TIME_Q=$q CACHE=$PWD/build/proto-cache-$i taskset -c 2 node --wasm-enforce-bounds-checks native/proto/time.mjs "$OUT/time$q.$PART.$i.json" $TIMES_OF; done; done
