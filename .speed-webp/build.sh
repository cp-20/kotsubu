#!/usr/bin/env bash
# build.sh NAME...: the encoders of src/NAME as out/NAME.mjs, several at a time
set -euo pipefail
cd "$(dirname "$0")"; mkdir -p out
for name; do (
    from=${name%-rolled}; more=; [ $from = $name ] || more=-fno-unroll-loops # NAME-rolled: the same source with loops as they are
    EMCC_CORES=1 BINARYEN_CORES=1 emcc -O3 -flto --profiling-funcs -DNDEBUG -msimd128 -mrelaxed-simd -ffp-contract=off -Wno-macro-redefined -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30 \
        $more -Isrc/$from/native bench.c src/$from/native/output.c src/$from/native/unseen.c -sENVIRONMENT=node -sMODULARIZE=1 -sEXPORT_ES6=1 -sALLOW_MEMORY_GROWTH=1 -sSTACK_SIZE=524288 -sINITIAL_MEMORY=33554432 \
        -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPU32 --no-entry -o out/$name.mjs
) & done
wait; ls -la out/*.wasm
