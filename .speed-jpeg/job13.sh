export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm LOG=/tmp
bad=0; try() { echo "## $*"; "$@" || { echo "## FAILED ($?): $*"; bad=1; }; }
case $PART in
1) COUNT=1 OUT_DIR=$BUILD_DIR/counted bash native/compact.sh > $OUT/c.txt 2>&1; try node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --rounds 300; try node native/test/vectors.mjs; try node native/proofs/memory/prove.mjs --missing; exit $bad ;;
2) bash .speed-jpeg/build.sh joined s6; cp build/s6/wasm/raster.{wasm,mjs} dist/wasm/; node .speed-jpeg/fetch.mjs; WIDTHS=128,200,240,360,720,1000 try node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/joined build/s6
   try node --test --test-concurrency=3 test/*.test.mjs > $OUT/js.txt 2>&1; grep -E '^(ℹ|#) (pass|fail)|^not ok|✖' $OUT/js.txt | head -20
   SANITIZE=1 OUT_DIR=$BUILD_DIR/sanitized bash native/compact.sh > $OUT/s.txt 2>&1; try node native/test/module.mjs $BUILD_DIR/sanitized/raster.mjs; exit $bad ;;
*) WIDTH=360 bash .speed-jpeg/duels.sh 6 now s6 ;;
esac
