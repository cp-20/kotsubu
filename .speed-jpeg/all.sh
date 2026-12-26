export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm LOG=/tmp
bad=0; try() { echo "## $*"; "$@" || { echo "## FAILED ($?): $*"; bad=1; }; }
case $PART in
1) try taskset -c 0 bash native/test/run.sh jpeg 300 1226 & try taskset -c 1 bash native/test/run.sh jpeg 300 8 & (try taskset -c 2 bash native/test/run.sh tiff; try taskset -c 2 bash native/test/run.sh samples) & wait; ! grep -q '## FAILED' $OUT/log.txt ;;
2) try bash native/test/prove.sh twins; try bash native/test/prove.sh jpeg_fetched jpeg_changes jpeg_steps jpeg_filled jpeg_odd jpeg_value jpeg_few jpeg_slots jpeg_averages jpeg_bytes; try node native/test/vectors.mjs; exit $bad ;;
3|4|5|6) node native/proofs/memory/prove.mjs --limit 1700 --lines 25 --file jpeg-lanes.h --file jpeg-coefficients.h --file jpeg-steps.h --file jpeg-reader.c --shard $((PART - 2))/4 ;;
7) bash .speed-jpeg/build.sh joined final2; cp build/final2/wasm/raster.{wasm,mjs} dist/wasm/; node .speed-jpeg/fetch.mjs; WIDTHS=128,240,360,720,1000 try node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/joined build/final2
   try node --test --test-concurrency=3 test/*.test.mjs > $OUT/js.txt 2>&1; grep -E '^(ℹ|#) (pass|fail)|^not ok|✖' $OUT/js.txt | head -20; exit $bad ;;
8) SANITIZE=1 OUT_DIR=$BUILD_DIR/sanitized bash native/compact.sh > $OUT/s.txt 2>&1; try node native/test/module.mjs $BUILD_DIR/sanitized/raster.mjs; try node native/test/memory.mjs $BUILD_DIR/sanitized/raster.mjs
   COUNT=1 OUT_DIR=$BUILD_DIR/counted bash native/compact.sh > $OUT/c.txt 2>&1; try node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --rounds 300; exit $bad ;;
*) bash .speed-jpeg/duels.sh 6 final2 ;;
esac
