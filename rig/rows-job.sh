export BUILD_DIR=$PWD/build/native; sed -i "s|^static int built_fixed;|static int built_fixed __attribute__((unused));|" native/zlib-reader.c
npm ci > /dev/null 2>&1; npm run build > b 2>&1 || tail -n 20 b; export KEEP=$(mktemp -d)
(bash scripts/one-cpu.sh bash scripts/test-native.sh codecs > c0 2>&1; echo "codecs $?") & (for n in $(bash native/test/readers/run.sh --list); do bash native/test/readers/run.sh $n > c-$n 2>&1; echo "$n $?"; done); wait; ls $KEEP | wc -l
COUNT=1 OUT_DIR=$BUILD_DIR/counted bash native/compact.sh > b 2>&1 || tail -n 20 b
cp native/test/passes.txt old.txt; cp native/test/passes.mjs keep.mjs; sed -i "s/^if (write && !wrong) {/if (write) {/; s/^    readTable(text, compiled, NEVER);//" native/test/passes.mjs
node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --files $KEEP --rounds 3000 --write > w 2>&1; echo "write $?"; grep "never runs" w | head -20; mkdir -p out; cp native/test/passes.txt out/all.txt; cp keep.mjs native/test/passes.mjs
node rig/rows.mjs out/all.txt old.txt out/passes.txt
# other seeds against the new rows
for seed in 2 3; do node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --files $KEEP --rounds 1000 --seed $seed > s$seed 2>&1; echo "seed $seed: $?"; grep -E "but the bound|faults|Error" s$seed | head -8 | cut -c1-250; done
