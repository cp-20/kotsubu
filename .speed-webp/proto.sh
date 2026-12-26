# The checks on the first machine, and the times of the prototypes against "second" on all
cd .speed-webp; lscpu | grep 'Model name' | tee $OUT/cpu.txt; bad=0; try() { "$@" || { echo "## FAILED: $*"; bad=1; }; }
bash build.sh second padded "$@" > $OUT/build.txt 2>&1 & node pictures.mjs ${EVERY:-4} photos large screens drawings & wait; grep -A3 error $OUT/build.txt | head -40
export F=--wasm-enforce-bounds-checks
[ $PART != 1 ] || for q in 1 20 40 60 80 90 100; do export QUALITY=$q; try node $F same.mjs second padded colors; try node $F decode.mjs second symbols; done
unset QUALITY; SHORTER=1 try taskset -c 1 node duel.mjs ${ROUNDS:-4} second "$@"; exit $bad
