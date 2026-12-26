export BUILD_DIR=$PWD/build/native LOG=/tmp; lscpu | grep 'Model name' | tee $OUT/cpu.txt
if [ $PART = 1 ]; then # the C tests of the prototype, with sanitizers
  rm -rf /tmp/e8; cp -a "$PWD" /tmp/e8; tar xzf .speed-jpeg/v/e8.src -C /tmp/e8; cd /tmp/e8; export BUILD_DIR=/tmp/e8/build/native; taskset -c 0 bash native/test/run.sh jpeg 300 1226; exit
fi
node .speed-jpeg/fetch.mjs; bash .speed-jpeg/build.sh head e8 e8w11; cp -a build/head build/control; for p in head control e8 e8w11; do node .speed-jpeg/unique.mjs $p; done
for p in e8 e8w11; do WIDTHS=200,360,720 node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/head build/$p > /tmp/same.txt 2>&1 || { echo "$p differs"; head -c 1500 /tmp/same.txt; exit 1; }; echo "$p: same bytes"; done
GROUP=large taskset -c 2 node .speed-jpeg/duel.mjs $OUT/l.json 4 head control e8 e8w11 & GROUP=photos taskset -c 0 node .speed-jpeg/duel.mjs $OUT/p.json 4 head control e8 e8w11; wait
taskset -c 0-3 node .speed-jpeg/cold.mjs $OUT/cold.json ${COLD:-1200} head control e8 e8w11
ids="photos/083 photos/097 photos/018 photos/017 photos/000"; for p in head e8 e8w11; do echo "== $p"; taskset -c 2 node .speed-jpeg/one.mjs $PWD/build/$p build/$p/symbols $ids; done
