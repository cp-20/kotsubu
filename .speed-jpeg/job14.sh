export BUILD_DIR=$PWD/build/native LOG=/tmp; lscpu | grep 'Model name' | tee $OUT/cpu.txt
if [ $PART -le 4 ]; then
  bash .speed-jpeg/build.sh none any head; node .speed-jpeg/unseen.mjs $OUT/unseen.json 240 3000; cp -a build/none build/control; for p in none any head control; do node .speed-jpeg/unique.mjs $p; done
  WIDTH=360 taskset -c 2 node .speed-jpeg/duel-files.mjs $OUT/long.json 5 $OUT/unseen.json 26 80 none control any head
  exit
fi
node .speed-jpeg/fetch.mjs; bash .speed-jpeg/build.sh head w11 w10; cp -a build/head build/control; for p in head control w11 w10; do node .speed-jpeg/unique.mjs $p; done
for p in w11 w10; do node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/head build/$p | head -5; done
GROUP=large taskset -c 2 node .speed-jpeg/duel.mjs $OUT/l.json 4 head control w11 w10 & GROUP=photos taskset -c 0 node .speed-jpeg/duel.mjs $OUT/p.json 4 head control w11 w10; wait
taskset -c 0-3 node .speed-jpeg/cold.mjs $OUT/cold.json 1200 head control w11 w10
