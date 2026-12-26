bash .speed-jpeg/build.sh joined new2 top slots2048 || exit 1
rm -rf build/control; cp -a build/joined build/control
GROUP=large node .speed-jpeg/duel.mjs build/d5l.json 4 joined control base new1 new2 top
GROUP=photos EVERY=2 node .speed-jpeg/duel.mjs build/d5p.json 4 joined control new2 slots2048
