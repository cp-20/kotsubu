# The table of loop counts, also if a loop outside of the PNG writer happens not to run
set -e; export BUILD_DIR=$PWD/build/native KEEP=$PWD/../keep; mkdir -p $KEEP
OUT_DIR=$PWD/build/wasm bash native/compact.sh > /dev/null; cp build/wasm/raster.{wasm,mjs} dist/wasm/; cp -r src/. dist/; bash native/test/references.sh > /dev/null 2>&1 || true
(taskset -c 0 bash native/test/run.sh > $OUT/codecs.log 2>&1; echo "codecs $?") & (taskset -c 1-3 npm run test:formats > $OUT/formats.log 2>&1; echo "formats $?") & wait
COUNT=1 OUT_DIR=$BUILD_DIR/counted bash native/compact.sh > /dev/null; sed -i 's/^if (write \&\& !wrong)/if (write)/' native/test/passes.mjs
node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --files $KEEP --rounds 3000 --write 2>&1 | grep -v "^  "; cp native/test/passes.txt $OUT/
