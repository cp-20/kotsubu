set -e; export BUILD_DIR=$PWD/build/native LOG=/tmp; lscpu | grep 'Model name' | tee $OUT/cpu.txt; node .speed-jpeg/fetch.mjs
fit() { node --wasm-enforce-bounds-checks .speed-jpeg/counts.mjs $OUT/c-$2-$1.json $1 $2; WIDTH=$1 GROUP=$2 taskset -c 2 node .speed-jpeg/duel.mjs $OUT/f-$2-$1.json 2 never5 always5 | cut -c1-100; }
if [ $PART -le 4 ]; then bash .speed-jpeg/build.sh never5 always5 counted; fit 360 large; fit 80 photos; fit 160 photos; fit 360 photos
else bash .speed-jpeg/build.sh joined new1 new3 new5 top; cp -a build/joined build/control; node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/joined build/new5
   GROUP=large taskset -c 2 node .speed-jpeg/duel.mjs $OUT/l.json 4 joined control new1 new3 new5 top; GROUP=photos taskset -c 2 node .speed-jpeg/duel.mjs $OUT/p.json 2 joined control new5; fi
