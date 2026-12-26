set -e; lscpu | grep "Model name"; export BUILD_DIR=$PWD/build/native ALL_THERE=1
FILES="--file deflate-parts.c --file deflate-paths.c --file deflate.c --file deflate-blocks.c --file png-writer.c"
case $PART in
1)  sed -i '/^tail -5/d' proto/final.sh; sed -i 's/; tail -5 \$OUT\/codecs.log \$OUT\/formats.log//' proto/final.sh; bash proto/final.sh ;;
2)  taskset -c 0 bash native/test/simd.sh; bash native/test/prove.sh $(grep -ohE "function\* (png|deflate)_[a-z0-9_]+" native/test/formulas.mjs | sed 's/function\* //' | sort -u | tr '\n' ' ') 2>&1 | tail -25
    for s in 21 22 23; do taskset -c $((s - 21)) bash native/test/run.sh png-writer 1500 $s & done; taskset -c 3 bash native/test/run.sh png-models 800 4; wait
    node native/proofs/memory/prove.mjs $FILES --limit 1500 --lines 60 ;;
*)  export i=$((PART - 3)); T=$(mktemp -d); curl -sSfL -o $T/ox.tar.gz https://github.com/oxipng/oxipng/releases/download/v10.2.1/oxipng-10.2.1-x86_64-unknown-linux-musl.tar.gz
    echo "1813750ef592c5350ca79c88f98b2c0876d05c826dc7156245256d4255c1ad17  $T/ox.tar.gz" | sha256sum -c - > /dev/null; mkdir $T/ox; tar xzf $T/ox.tar.gz -C $T/ox; OX=$(find $T/ox -name oxipng -type f)
    for k in 1 2 3 4; do node bench/fetch.mjs > /dev/null 2>&1 && break; sleep 20; done
    for v in old new; do cp -r dist dist-$v; [ $v = old ] && from=proto/base/native || from=native; OUT_DIR=$PWD/build/wasm-$v bash $from/compact.sh > /dev/null; cp build/wasm-$v/raster.{wasm,mjs} dist-$v/wasm/; cp -r src/. dist-$v/; done
    cp -r dist-old dist-control; for v in old new control; do node proto/mark.mjs dist-$v/wasm/raster.wasm $v; done
    OUT_FILE=$OUT/whole.json SHARD=$i/8 MS=80 taskset -c 1 node proto/whole.mjs 128,360,1000 dist-old dist-control dist-new | tail -1
    [ $PART != 3 ] || taskset -c 1 node proto/extra.mjs dist-old dist-new
    for k in 0 1 2 3; do OUT_FILE=$OUT/ox$k.json SHARD=$((4 * i + k))/32 node proto/ox.mjs 128,360,1000 dist-old dist-new $OX > $OUT/ox$k.log 2>&1 & done; wait ;;
esac
