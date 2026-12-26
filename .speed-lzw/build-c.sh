# build-c.sh OUT SOURCE [FLAGS]: a small module from one C file
out=$1 src=$2; shift 2
emcc -O3 -flto -DNDEBUG -msimd128 -mrelaxed-simd -mbulk-memory -ffp-contract=off --no-entry -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=node -sINITIAL_MEMORY=268435456 -sSTACK_SIZE=524288 -sEXPORTED_FUNCTIONS=_malloc -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPF64 -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30 -o "$out.mjs" "$src" "$@" 2>&1 | grep -E 'error|warning: unused' | head -20
