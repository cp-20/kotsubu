set -e; W=../work; mkdir -p $W; OUT_DIR=$PWD/build/wasm bash native/compact.sh > /dev/null
cp -r ~/kotsubu-lab/rate/next $W/dist-why 2>/dev/null || true; rm -rf $W/dist-why/wasm/none; cp build/wasm/raster.{wasm,mjs} $W/dist-why/wasm/; cp -r src/. $W/dist-why/
emcc -std=gnu11 -O2 -DNDEBUG -msimd128 -mrelaxed-simd -ffp-contract=off -Inative proto/why.c native/{checksums,output,png-chunks}.c native/deflate*.c -lm --no-entry -sMODULARIZE=1 -sEXPORT_ES6=1 -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=67108864 -sSTACK_SIZE=524288 -sENVIRONMENT=node -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8 -o $W/why.mjs
node proto/why.mjs $W/dist-why
