mkdir -p bench/local; [ -e bench/local/pictures ] || ln -s ~/kotsubu-lab/bench-pictures bench/local/pictures
bash .speed-jpeg/build.sh base new1 || exit 1
rm -rf build/control; cp -a build/base build/control
time node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/base build/new1
time node .speed-jpeg/duel.mjs build/d1.json 2 base new1 control
for g in large photos; do node --wasm-enforce-bounds-checks .speed-jpeg/hot.mjs $PWD/build/base build/base/symbols 1 40 $g; done
