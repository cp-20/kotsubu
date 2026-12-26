# build.sh VARIANT...: build/inf/VARIANT.cjs from trials-png/VARIANT.c, or from the reader of the package if it's "base"
mkdir -p build/inf
for v in "$@"; do f=../native/zlib-reader.c; [ $v = base ] || f=../trials-png/$v.c
rm -f build/inf/$v.*
emcc -std=gnu11 -O3 -flto -DNDEBUG -msimd128 -mrelaxed-simd -Wall -Inative -Itrials-png ${CFLAGS:-} "-DZLIB=\"$f\"" trials-png/inflate.c -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30 -ffp-contract=off -sALLOW_MEMORY_GROWTH=1 -sMODULARIZE=1 -sENVIRONMENT=node -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPU32,HEAPF64 -o build/inf/$v.cjs 2> build/inf/$v.err || { grep -E "error|undefined" build/inf/$v.err | head -20; exit 1; }; done
