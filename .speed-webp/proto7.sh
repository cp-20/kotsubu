# Edges of the large predictions without unrolled loops
cd .speed-webp; lscpu | grep 'Model name' | tee $OUT/cpu.txt; bad=0; try() { "$@" || { echo "## FAILED: $*"; bad=1; }; }
bash build.sh "$@" > $OUT/build.txt 2>&1 & node pictures.mjs ${EVERY:-4} photos large screens drawings & wait; grep -A3 error $OUT/build.txt | head -40
export F=--wasm-enforce-bounds-checks
[ $PART != 1 ] || for q in 1 20 40 60 80 90 100; do QUALITY=$q try node $F same.mjs "$@"; done
try taskset -c 1 node duel.mjs ${ROUNDS:-5} "$@"
taskset -c 1 node $F profile.mjs $OUT/profile.json "$@" > $OUT/profile.txt; grep -oE '^(photos|drawings) [a-z0-9]+:|large_edges [0-9]+' $OUT/profile.txt | paste - - ; exit $bad
