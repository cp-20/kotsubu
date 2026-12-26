set -e; lscpu | grep "Model name"; export BUILD_DIR=$PWD/build/native ALL_THERE=1
FILES="--file deflate-parts.c --file deflate-paths.c --file deflate.c --file deflate-blocks.c --file png-writer.c"
use() { OUT_DIR=$PWD/build/wasm bash native/compact.sh > /dev/null; cp build/wasm/raster.{wasm,mjs} dist/wasm/; cp -r src/. dist/; }
case $PART in
1)  export KEEP=$PWD/../keep; mkdir -p $KEEP; use; bash native/test/references.sh > /dev/null 2>&1 || true
    (taskset -c 0 bash native/test/run.sh > $OUT/codecs.log 2>&1; echo "codecs $?") & (taskset -c 1-3 npm run test:formats > $OUT/formats.log 2>&1; echo "formats $?") & wait
    COUNT=1 OUT_DIR=$BUILD_DIR/counted bash native/compact.sh > /dev/null
    node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --files $KEEP --rounds 3000 --write 2>&1 | tail -20; cp native/test/passes.txt $OUT/; node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --files $KEEP 2>&1 | tail -3 ;;
2)  use; bash native/proofs/check.sh && echo "Lean is right"; SANITIZE=1 OUT_DIR=$BUILD_DIR/sanitized bash native/compact.sh > /dev/null; node native/test/module.mjs $BUILD_DIR/sanitized/raster.mjs 2>&1 | tail -5; node native/test/memory.mjs $BUILD_DIR/sanitized/raster.mjs 2>&1 | tail -3 | cut -c1-200; npm test 2>&1 | grep -E "^(not ok|# |✖)|ℹ (pass|fail)" | tail -20
    for s in 31 32 33; do taskset -c $((s - 31)) bash native/test/run.sh png-writer 1500 $s & done; wait; node native/proofs/memory/prove.mjs $FILES --limit 1500 --lines 60 ;;
*)  sed -i 's/PART - 3/PART - 3/' proto/final2.sh; bash proto/final2.sh ;;
esac
