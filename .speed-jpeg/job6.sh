export BUILD_DIR=$PWD/build/native LOG=/tmp; lscpu | grep 'Model name' | tee $OUT/cpu.txt; node .speed-jpeg/fetch.mjs; bash .speed-jpeg/build.sh fewtag2 la lacount
ids="large/049 large/017 large/033 large/013 photos/027 photos/101 photos/004 photos/062 photos/111 photos/083 photos/097 photos/018"
[ $PART = 1 ] && node .speed-jpeg/counts3.mjs $PWD/build/lacount $ids
for p in fewtag2 la fewtag2 la; do echo "== $p"; taskset -c 2 node .speed-jpeg/one.mjs $PWD/build/$p build/$p/symbols $ids; done
