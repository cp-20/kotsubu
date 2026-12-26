export BUILD_DIR=$PWD/build/native ALL_THERE=1
FILES="--file deflate-parts.c --file deflate-paths.c --file deflate.c --file deflate-blocks.c --file png-writer.c"
if [ $PART = 1 ]; then
    OUT_DIR=$PWD/build/wasm bash native/compact.sh 2>&1 | grep -E "error|warning" -A4 | head -30
    for t in png-writer png-models codecs; do taskset -c 0 bash native/test/run.sh $t 2>&1 | tail -4; done
else node native/proofs/memory/prove.mjs $FILES --shard $((PART - 1))/$((PARTS - 1)) --limit 2400 --lines 40; fi
