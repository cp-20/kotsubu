# duels.sh ROUNDS PACKAGE...: compare with joined, on one CPU of any machine
set -e; export BUILD_DIR=$PWD/build/native LOG=/tmp; lscpu | grep 'Model name' | tee $OUT/cpu.txt; node .speed-jpeg/fetch.mjs
r=$1; shift; bash .speed-jpeg/build.sh ${BASE:-joined} "$@"; [ -z "${BASE:-}" ] || { rm -rf build/joined; cp -a build/$BASE build/joined; }; cp -a build/joined build/control; true
for p in joined control "$@"; do node .speed-jpeg/unique.mjs $p; done

for p in control "$@"; do node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/joined build/$p | head -1; done
export WIDTH=${WIDTH:-360}; GROUP=large taskset -c 2 node .speed-jpeg/duel.mjs $OUT/l.json $r joined control "$@" & GROUP=photos taskset -c 0 node .speed-jpeg/duel.mjs $OUT/p.json $r joined control "$@"; wait
