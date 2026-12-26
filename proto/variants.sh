# On GitHub: whole conversions with variants of the new code. VARIANTS="name=flags ..." with a comma between flags. Each machine takes a part of the pictures.
set -e; lscpu | grep -E "Model name"; export BUILD_DIR=$PWD/build/native
export ALL_THERE=1; for i in 1 2 3 4; do node bench/fetch.mjs --every=${EVERY:-2} > /dev/null 2>&1 && break; sleep 20; done
make() { cp -r dist dist-$1; EMCC_CFLAGS="${3//,/ }" OUT_DIR=$PWD/build/wasm-$1 bash $2/compact.sh > build/$1.log 2>&1 || { tail -20 build/$1.log; touch build/failed; exit 1; }; cp build/wasm-$1/raster.{wasm,mjs} dist-$1/wasm/; cp -r src/. dist-$1/; node proto/mark.mjs dist-$1/wasm/raster.wasm $1; }
make old proto/base/native "" & all="dist-old dist-control"
for v in $VARIANTS; do make ${v%%=*} native "$(sed 's/^[^=]*=//' <<< "$v")" & all="$all dist-${v%%=*}"; done; wait; [ ! -e build/failed ] || { echo "A build failed"; exit 1; }
cp -r dist-old dist-control; node proto/mark.mjs dist-control/wasm/raster.wasm control
OUT_FILE=$OUT/whole.json SHARD=$((PART - 1))/$PARTS taskset -c 1 node proto/whole.mjs 128,360,1000 $all
