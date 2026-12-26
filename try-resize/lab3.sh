bash native/proofs/check.sh && echo LEAN ok
COUNT=1 OUT_DIR=$BUILD_DIR/counted bash native/compact.sh >/dev/null 2>&1; node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --rounds 300 2>&1 | cut -c1-200 | tail -60
SANITIZE=1 OUT_DIR=$BUILD_DIR/sanitized bash native/compact.sh >/dev/null 2>&1; node native/test/memory.mjs $BUILD_DIR/sanitized/raster.mjs 200 2>&1 | cut -c1-300 | tail -20
