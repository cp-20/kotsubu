# build.sh NAME FOLDER [FLAGS]: ../work/NAME.mjs with the writer of this folder
set -e; W=../work; mkdir -p $W; n=$1; d=$2; shift 2; P=$BUILD_DIR/prefix
emcc -std=gnu11 -O3 -flto -DNDEBUG -msimd128 -mrelaxed-simd -ffp-contract=off "$@" -I$d -I$P/include proto/one.c $(ls $d/{checksums,output,png-chunks,png-writer}.c $d/deflate*.c) $P/lib/libpng16.a $P/lib/libz.a -lm --no-entry \
  -sMODULARIZE=1 -sEXPORT_ES6=1 -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=33554432 -sSTACK_SIZE=524288 -sENVIRONMENT=node -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8 -o $W/$n.mjs
