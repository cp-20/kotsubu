# The same sources with loops that aren't unrolled
cd .speed-webp; lscpu | grep 'Model name' | tee $OUT/cpu.txt; bad=0; try() { "$@" || { echo "## FAILED: $*"; bad=1; }; }
bash build.sh second "$@" > $OUT/build.txt 2>&1 & node pictures.mjs ${EVERY:-4} photos large screens drawings & wait; grep -A3 error $OUT/build.txt | head -40; grep wasm $OUT/build.txt
export F=--wasm-enforce-bounds-checks
[ $PART != 1 ] || for q in 40 90; do export QUALITY=$q; try node $F same.mjs second second-rolled; try node $F same.mjs masks masks-rolled once once-rolled; done
unset QUALITY; FREE=1 try taskset -c 1 node duel.mjs ${ROUNDS:-4} second "$@"
taskset -c 1 node $F profile.mjs $OUT/profile.json second second-rolled once-rolled > $OUT/profile.txt; cut -c1-800 $OUT/profile.txt; exit $bad
