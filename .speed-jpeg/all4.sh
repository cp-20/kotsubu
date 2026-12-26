export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm LOG=/tmp
bad=0; try() { echo "## $*"; "$@" || { echo "## FAILED ($?): $*"; bad=1; }; }
module() { bash .speed-jpeg/build.sh "$@"; for p; do :; done; mkdir -p build/wasm; cp build/$p/wasm/raster.{wasm,mjs} dist/wasm/; cp build/$p/wasm/raster.{wasm,mjs} build/wasm/; cp build/$p/symbols build/wasm/raster.mjs.symbols; }
case $PART in
1) node native/proofs/memory/prove.mjs --limit 5000 --lines 25 sequential_row ;;
2) node native/proofs/memory/prove.mjs --limit 5000 --lines 25 average_mcu few_first read_few few_more few_again lane_word place_of ;;
3) try taskset -c 0 bash native/test/run.sh jpeg 300 1226 & try taskset -c 1 bash native/test/run.sh jpeg 300 8 & wait; ! grep -q '## FAILED' $OUT/log.txt ;;
4) try bash native/test/prove.sh twins; try node native/proofs/memory/prove.mjs --missing
   SANITIZE=1 OUT_DIR=$BUILD_DIR/sanitized bash native/compact.sh > $OUT/s.txt 2>&1; try node native/test/module.mjs $BUILD_DIR/sanitized/raster.mjs; try node native/test/memory.mjs $BUILD_DIR/sanitized/raster.mjs; exit $bad ;;
5) module joined fewtag2; node .speed-jpeg/fetch.mjs; WIDTHS=128,240,360,720,1000 try node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/joined build/fewtag2
   try node --test --test-concurrency=3 test/*.test.mjs > $OUT/js.txt 2>&1; grep -E '^(ℹ|#) (pass|fail)|^not ok|✖' $OUT/js.txt | head -20; exit $bad ;;
6) module fewtag2; try bash native/test/readers/run.sh results > $OUT/first.txt 2>&1; tail -3 $OUT/first.txt; try node native/test/readers/results.mjs 5000 7; exit $bad ;;
*) bash .speed-jpeg/duels.sh 6 final2 fewtag2
   ids="large/049 large/017 large/054 large/005 large/001 large/039 large/033 photos/083 photos/097 photos/027 photos/018"
   taskset -c 2 node .speed-jpeg/one.mjs $PWD/build/fewtag2 build/fewtag2/symbols $ids | tee $OUT/one.txt ;;
esac
