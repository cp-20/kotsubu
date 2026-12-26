export BUILD_DIR=$PWD/build/native LOG=/tmp
if [ $PART = 1 ]; then bash native/test/run.sh jpeg 300 1226; e=$?; bash native/test/run.sh jpeg 300 5 || e=1; exit $e; fi
if [ $PART = 2 ]; then node .speed-jpeg/fetch.mjs; bash .speed-jpeg/build.sh joined s1 s1la; for p in s1 s1la; do WIDTHS=128,240,360,720,1000 node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/joined build/$p || e=1; done; exit ${e:-0}; fi
bash .speed-jpeg/duels.sh 4 fewtag2 s1 s1la
ids="large/049 large/017 large/033 large/013 photos/027 photos/101 photos/004 photos/062 photos/111 photos/083 photos/097 photos/018"
for p in s1 s1la; do echo "== $p"; taskset -c 2 node .speed-jpeg/one.mjs $PWD/build/$p build/$p/symbols $ids; done
