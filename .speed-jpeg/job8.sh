export BUILD_DIR=$PWD/build/native LOG=/tmp
if [ $PART = 1 ]; then taskset -c 0 bash native/test/run.sh jpeg 300 1226 & a=$!; taskset -c 1 bash native/test/run.sh jpeg 300 5; e=$?; wait $a || e=1; exit $e; fi
if [ $PART = 2 ]; then node .speed-jpeg/fetch.mjs; bash .speed-jpeg/build.sh joined s2 s2la s2never s2count; for p in s2 s2la s2never; do WIDTHS=128,240,360,720,1000 node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/joined build/$p || e=1; done; for w in 200 360 720; do node .speed-jpeg/counts4.mjs s2count $w $OUT/c-$w.json; done; exit ${e:-0}; fi
if [ $PART -le 6 ]; then bash .speed-jpeg/duels.sh 4 fewtag2 s1 s2 s2la; ids="large/049 large/017 large/033 large/013 photos/083 photos/018"; taskset -c 2 node .speed-jpeg/one.mjs $PWD/build/s2la build/s2la/symbols $ids; exit; fi
lscpu | grep 'Model name' | tee $OUT/cpu.txt; node .speed-jpeg/fetch.mjs; bash .speed-jpeg/build.sh s2never s2la
for p in s2never s2la; do node .speed-jpeg/unique.mjs $p; done
for w in 200 360 720; do WIDTH=$w taskset -c 2 node .speed-jpeg/duel.mjs $OUT/f-$w.json 2 s2never s2la > $OUT/f-$w.txt; done
