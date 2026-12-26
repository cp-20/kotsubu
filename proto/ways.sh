set -e; export BUILD_DIR=$PWD/build/native ALL_THERE=1; W=../work; mkdir -p $W
export PICTURES=$PWD/bench/local/pictures; for i in 1 2 3 4; do node bench/fetch.mjs > /dev/null 2>&1 && break; sleep 20; done
source build/tools/env.sh 2>/dev/null || true
emcc -std=gnu11 -O3 -flto -DNDEBUG -msimd128 -mrelaxed-simd -ffp-contract=off -Inative proto/ways.c native/{checksums,output,png-chunks}.c native/deflate*.c -lm --no-entry -sMODULARIZE=1 -sEXPORT_ES6=1 -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=67108864 -sSTACK_SIZE=524288 -sENVIRONMENT=node -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8 -o $W/ways.mjs
one() { node proto/pack.mjs $W/$1.pack $1 1 > /dev/null; node proto/ways.mjs $W/$1.pack $OUT/$1.tsv $1; rm $W/$1.pack; wc -l $OUT/$1.tsv; }
case $PART in 1) one 200 & one 360 & one 500 & one 720 & wait ;; 2) one 1000 & one 1400 & wait ;; 3) rm -rf $PICTURES/{photos,large}; one 9000 ;; esac
