set -e; W=../work; mkdir -p $W/v; rm -rf ./proto/v-long; mkdir -p proto/v-long; cp -r native proto/v-long/native; node proto/ways-edit.mjs proto/v-long/native/png-writer.c long
for v in new long; do [ $v = new ] && from=native || from=proto/v-long/native; OUT_DIR=$PWD/build/wasm-$v bash $from/compact.sh > /dev/null; [ -e $W/dist-$v ] || cp -r ~/kotsubu-lab/rate/next $W/dist-$v; cp build/wasm-$v/raster.{wasm,mjs} $W/dist-$v/wasm/; cp -r src/. $W/dist-$v/; done
node proto/lines32.mjs $W/dist-new $W/dist-long
