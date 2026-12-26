# On GitHub: packages old, copy and new, and the reader alone (old, copy, new), on the public pictures
set -eo pipefail; lscpu | grep "Model name"; export BUILD_DIR=$PWD/build/native
node bench/fetch.mjs | tail -1 &
make() { ( cd "$1"; OUT_DIR=$2 bash native/compact.sh > "$2.txt" 2>&1 || { tail -20 "$2.txt"; exit 1; } ); mkdir -p build/p-$3; cp -r dist/. build/p-$3/; cp -r $1/src/. build/p-$3/; cp $2/raster.{wasm,mjs} build/p-$3/wasm/; }
mkdir -p build/o-old build/o-new
make epyc/old $PWD/build/o-old old & a=$!; make . $PWD/build/o-new new & b=$!; wait $a; wait $b
cp -r build/p-old build/p-copy
for p in old copy new; do node epyc/mark.mjs build/p-$p/wasm/raster.wasm $p; done
flags="-O3 -flto -DNDEBUG -msimd128 -mrelaxed-simd -ffp-contract=off --no-entry -sENVIRONMENT=node -sFILESYSTEM=0 -sINITIAL_MEMORY=134217728 -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30 -sMODULARIZE=1 -sEXPORT_ES6=1 -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPU32"
emcc $flags epyc/inflate.c epyc/old/native/zlib-reader.c -Iepyc/old/native -o build/r-old.mjs; emcc $flags epyc/inflate.c native/zlib-reader.c -Inative -o build/r-new.mjs
cp build/r-old.wasm build/r-copy.wasm; sed 's/r-old\.wasm/r-copy.wasm/g' build/r-old.mjs > build/r-copy.mjs
for p in old copy new; do node epyc/mark.mjs build/r-$p.wasm r-$p; done
wait; ls -la build/p-*/wasm/raster.wasm build/r-*.wasm | awk '{print $5, $9}'
taskset -c 2 node --wasm-enforce-bounds-checks epyc/speed.mjs reader ${EVERY:-2}
taskset -c 2 node --wasm-enforce-bounds-checks epyc/speed.mjs package ${EVERY:-2}
