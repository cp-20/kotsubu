# On GitHub. TIMES machines measure old and new in turns, with a second copy of the old one as control. One does so with animations and runs the C tests. The others prove.
set -e; lscpu | grep -E "Model name"; export BUILD_DIR=$PWD/build/native; W=../work; mkdir -p $W; T=${TIMES:-2}
FILES="--file deflate-parts.c --file deflate-paths.c --file deflate.c --file deflate-blocks.c --file png-writer.c"
if [ "$PART" -gt $((T + 1)) ]; then
    node native/proofs/memory/prove.mjs $FILES --shard $((PART - T - 1))/$((PARTS - T - 1)) --limit ${LIMIT:-900} --lines 60; exit
fi
export PICTURES=$PWD/bench/local/pictures ALL_THERE=1; for i in 1 2 3 4; do node bench/fetch.mjs --every=${EVERY:-4} > /dev/null 2>&1 && break; sleep 20; done
if [ "$PART" = $((T + 1)) ]; then
    for v in old new; do
        cp -r dist dist-$v; [ $v = old ] && from=proto/base/native || from=native
        OUT_DIR=$PWD/build/wasm-$v bash $from/compact.sh > /dev/null; cp build/wasm-$v/raster.{wasm,mjs} dist-$v/wasm/; cp -r src/. dist-$v/
    done
    cp -r dist-old dist-control; for v in old new control; do node proto/mark.mjs dist-$v/wasm/raster.wasm $v; done
    taskset -c 1 node proto/frames.mjs 360 1 dist-old dist-control dist-new || true
    taskset -c 0 bash native/test/run.sh png-writer 900 7 & a=$!; taskset -c 1 bash native/test/run.sh png-writer 900 8 & b=$!; taskset -c 2 bash native/test/run.sh png-models 500 & c=$!; wait $a; wait $b; wait $c; exit
fi
for w in 128 360 1000; do node proto/pack.mjs $W/$w.pack $w 1 & done; wait
bash proto/build.sh base proto/base/native & bash proto/build.sh new native & wait
for w in 128 360 1000; do MS=20 taskset -c 1 node --wasm-enforce-bounds-checks proto/turns.mjs $W/$w.pack $W/t$w.tsv base base new; echo "== $w, $(lscpu | grep -oP 'Model name:\s+\K.*')"; node proto/times.mjs start,control,new $W/t$w.tsv; cp $W/t$w.tsv $OUT/; done
