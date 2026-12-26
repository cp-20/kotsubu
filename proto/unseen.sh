set -e; lscpu | grep "Model name"; export BUILD_DIR=$PWD/build/native LIST=$PWD/proto/unseen.json FOLDER=$PWD/../unseen; mkdir -p $FOLDER; node proto/load-unseen.mjs $LIST $FOLDER
for v in old new; do cp -r dist dist-$v; [ $v = old ] && from=proto/base/native || from=native; OUT_DIR=$PWD/build/wasm-$v bash $from/compact.sh > /dev/null; cp build/wasm-$v/raster.{wasm,mjs} dist-$v/wasm/; cp -r src/. dist-$v/; done
cp -r dist-old dist-control; for v in old new control; do node proto/mark.mjs dist-$v/wasm/raster.wasm $v; done
OUT_FILE=$OUT/unseen.json MS=60 taskset -c 1 node proto/whole.mjs 360,1000,128 dist-old dist-control dist-new
