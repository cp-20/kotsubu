#!/usr/bin/env bash
# build.sh NAME: the bench as build/proto/NAME.mjs
set -euo pipefail
cd "$(dirname "$0")/.."; mkdir -p ../build/proto
rm -f "../build/proto/$1".*
EMCC_CORES=1 BINARYEN_CORES=1 emcc -O3 -flto -DNDEBUG -msimd128 -mrelaxed-simd -ffp-contract=off -Wno-macro-redefined \
    proto/bench.c output.c unseen.c -sENVIRONMENT=node -sMODULARIZE=1 -sEXPORT_ES6=1 -sALLOW_MEMORY_GROWTH=1 -sSTACK_SIZE=524288 -sINITIAL_MEMORY=33554432 \
    -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPF32,HEAP32 --no-entry -o "../build/proto/$1.mjs"
