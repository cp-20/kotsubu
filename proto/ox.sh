# On GitHub: compare with oxipng 10.2.1
set -e; export BUILD_DIR=$PWD/build/native ALL_THERE=1; T=$(mktemp -d)
curl -sSfL -o $T/ox.tar.gz https://github.com/oxipng/oxipng/releases/download/v10.2.1/oxipng-10.2.1-x86_64-unknown-linux-musl.tar.gz
echo "1813750ef592c5350ca79c88f98b2c0876d05c826dc7156245256d4255c1ad17  $T/ox.tar.gz" | sha256sum -c -; mkdir $T/ox; tar xzf $T/ox.tar.gz -C $T/ox; OX=$(find $T/ox -name oxipng -type f)
for i in 1 2 3 4; do node bench/fetch.mjs > /dev/null 2>&1 && break; sleep 20; done
for v in old new; do cp -r dist dist-$v; [ $v = old ] && from=proto/base/native || from=native; OUT_DIR=$PWD/build/wasm-$v bash $from/compact.sh > /dev/null; cp build/wasm-$v/raster.{wasm,mjs} dist-$v/wasm/; cp -r src/. dist-$v/; done
for k in 0 1 2 3; do OUT_FILE=$OUT/ox$k.json SHARD=$((4 * PART - 4 + k))/$((4 * PARTS)) node proto/ox.mjs 128,360,1000 dist-old dist-new $OX > $OUT/ox$k.log 2>&1 & done; wait; grep -h -v " px " $OUT/ox*.log | head -5; ls $OUT
