# The final form of the colors, and errors from sums
cd .speed-webp; lscpu | grep 'Model name' | tee $OUT/cpu.txt; bad=0; try() { "$@" || { echo "## FAILED: $*"; bad=1; }; }
bash build.sh second pairs0 "$@" > $OUT/build.txt 2>&1 & node pictures.mjs ${EVERY:-4} photos large screens drawings & wait; grep -A3 error $OUT/build.txt | head -40
export F=--wasm-enforce-bounds-checks
[ $PART != 1 ] || for q in 1 20 40 60 80 90 100; do export QUALITY=$q; try node $F same.mjs second sums; try node $F same.mjs masks both; echo "against second, only where TM is cut off:"; node $F same.mjs second masks; done
unset QUALITY; FREE=1 try taskset -c 1 node duel.mjs ${ROUNDS:-4} second pairs0 "$@"
taskset -c 1 node $F profile.mjs $OUT/profile.json second both > $OUT/profile.txt; cut -c1-800 $OUT/profile.txt; exit $bad
