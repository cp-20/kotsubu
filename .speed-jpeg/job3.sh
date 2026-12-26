bash .speed-jpeg/build.sh never always counted || exit 1
for x in "360 large" "700 large" "80 photos" "160 photos"; do set -- $x; node --wasm-enforce-bounds-checks .speed-jpeg/counts.mjs build/c-$2-$1.json $1 $2; WIDTH=$1 GROUP=$2 node .speed-jpeg/duel.mjs build/f-$2-$1.json 2 never always > build/f-$2-$1.txt; head -4 build/f-$2-$1.txt; done
tar czf build/fit.tgz build/c-*.json build/f-*-*.json
