bash .speed-jpeg/build.sh joined new2 top slots512 slots2048 || exit 1
for p in new2 top; do node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/joined build/$p | head -1; done
GROUP=large node .speed-jpeg/duel.mjs build/d4l.json 2 joined new2 top
GROUP=photos EVERY=2 node .speed-jpeg/duel.mjs build/d4p.json 2 joined new2 slots512 slots2048
