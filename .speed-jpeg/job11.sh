export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm LOG=/tmp
bad=0; try() { echo "## $*"; "$@" || { echo "## FAILED ($?): $*"; bad=1; }; }
module() { bash .speed-jpeg/build.sh "$@"; for p; do :; done; mkdir -p build/wasm; cp build/$p/wasm/raster.{wasm,mjs} dist/wasm/; cp build/$p/wasm/raster.{wasm,mjs} build/wasm/; }
case $PART in
1) try taskset -c 0 bash native/test/run.sh jpeg 300 1226 & try taskset -c 1 bash native/test/run.sh jpeg 300 8 & try taskset -c 2 bash native/test/run.sh tiff & try taskset -c 3 bash native/test/run.sh samples & wait; ! grep -q '## FAILED' $OUT/log.txt ;;
2) node native/proofs/memory/prove.mjs --limit 2500 --lines 25 --file jpeg-lanes.h ;;
3|4) node native/proofs/memory/prove.mjs --limit 2500 --lines 25 --file jpeg-reader.c --shard $((PART - 2))/2 ;;
5) try node native/proofs/memory/prove.mjs --missing; try bash native/test/prove.sh twins; try node native/test/vectors.mjs; try bash native/test/prove.sh jpeg_steps jpeg_changes jpeg_few jpeg_slots; exit $bad ;;
6) SANITIZE=1 OUT_DIR=$BUILD_DIR/sanitized bash native/compact.sh > $OUT/s.txt 2>&1; try node native/test/module.mjs $BUILD_DIR/sanitized/raster.mjs; try node native/test/memory.mjs $BUILD_DIR/sanitized/raster.mjs
   COUNT=1 OUT_DIR=$BUILD_DIR/counted bash native/compact.sh > $OUT/c.txt 2>&1; try node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --rounds 300; exit $bad ;;
7) module joined s5; node .speed-jpeg/fetch.mjs; WIDTHS=128,200,240,360,720,1000 try node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/joined build/s5
   try node --test --test-concurrency=3 test/*.test.mjs > $OUT/js.txt 2>&1; grep -E '^(ℹ|#) (pass|fail)|^not ok|✖' $OUT/js.txt | head -20
   try bash native/test/readers/run.sh results > $OUT/first.txt 2>&1; tail -2 $OUT/first.txt; try node native/test/readers/results.mjs 5000 7; try bash native/test/readers/run.sh jpeg > $OUT/jpeg.txt 2>&1; tail -3 $OUT/jpeg.txt | cut -c1-300; exit $bad ;;
*) bash .speed-jpeg/duels.sh 6 now s5 ;;
esac
