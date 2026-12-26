#!/usr/bin/env bash
# count.sh NAME...: out/NAME-count.mjs, the same module with counters
set -euo pipefail
cd "$(dirname "$0")"; bin=$(dirname "$(readlink -f "$(command -v emcc)")")/../bin
for name; do (
    "$bin/wasm-dis" -all out/$name.wasm -o out/$name.wat; node instrument.mjs out/$name.wat out/$name-count.wat out/$name-pieces.json
    "$bin/wasm-as" --enable-simd --enable-relaxed-simd --enable-bulk-memory --enable-bulk-memory-opt --enable-mutable-globals --enable-sign-ext --enable-nontrapping-float-to-int --enable-multivalue --enable-reference-types out/$name-count.wat -o out/$name-count.wasm; sed "s/$name\.wasm/$name-count.wasm/g" out/$name.mjs > out/$name-count.mjs
) & done; wait
