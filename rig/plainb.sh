# plainb.sh NAME SOURCES: build the calls of a conversion
N=0; grep -q "vp8l_new(void)" $2/vp8l.h && N=
emcc "-DNEW=$N" $3 -O3 -msimd128 -mrelaxed-simd -ffp-contract=off -Wall -Wno-unused-function -I$2 rig/plain.c $2/{vp8l,vp8l-any,vp8l-writer,output}.c -sSTACK_SIZE=524288 -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30 -sMODULARIZE=1 -sEXPORT_ES6=1 -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=64MB -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8 -sENVIRONMENT=node -o rig/rig-$1.mjs 2>&1 | grep -E "error|warning" -A4 | head -30
