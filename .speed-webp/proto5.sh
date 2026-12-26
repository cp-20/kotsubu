# All four color modes in one function
cd .speed-webp; lscpu | grep 'Model name' | tee $OUT/cpu.txt; bad=0; try() { "$@" || { echo "## FAILED: $*"; bad=1; }; }
bash build.sh second checkonce "$@" > $OUT/build.txt 2>&1 & node pictures.mjs ${EVERY:-4} photos large screens drawings & wait; grep -A3 error $OUT/build.txt | head -40
export F=--wasm-enforce-bounds-checks
sed 's/"check"/"checkonce"/' check.mjs > checkonce.mjs
[ $PART != 1 ] || for q in 1 20 40 60 80 90 100; do export QUALITY=$q; try node $F checkonce.mjs; try node $F same.mjs masks once; done
unset QUALITY; FREE=1 try taskset -c 1 node duel.mjs ${ROUNDS:-4} second "$@"
taskset -c 1 node $F profile.mjs $OUT/profile.json second once > $OUT/profile.txt; cut -c1-800 $OUT/profile.txt; exit $bad
