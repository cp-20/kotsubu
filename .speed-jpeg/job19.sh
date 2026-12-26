export BUILD_DIR=$PWD/build/native LOG=/tmp; lscpu | grep 'Model name' | tee $OUT/cpu.txt
node .speed-jpeg/fetch.mjs & bash .speed-jpeg/build.sh head e8 || exit 1; wait; cp -a build/head build/control; for p in head control e8; do node .speed-jpeg/unique.mjs $p; done
if [ $PART = 1 ]; then WIDTHS=128,200,240,360,720,1000 node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/head build/e8; exit; fi
GROUP=large taskset -c 2 node .speed-jpeg/duel.mjs $OUT/l.json 4 head control e8 & GROUP=photos taskset -c 0 node .speed-jpeg/duel.mjs $OUT/p.json 4 head control e8; wait
taskset -c 0-3 node .speed-jpeg/cold.mjs $OUT/cold.json 420 head control e8
ids="photos/083 photos/097 photos/018 photos/017 photos/000"; for p in head e8; do echo "== $p"; taskset -c 2 node .speed-jpeg/one.mjs $PWD/build/$p build/$p/symbols $ids; done
