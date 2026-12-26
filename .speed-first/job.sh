# On GitHub: job.sh NAME... (sources in .speed-first/v/NAME.src; the first one is the base)
export BUILD_DIR=$PWD/build/native LOG=/tmp; lscpu | grep 'Model name' > $OUT/cpu.txt; cp -r src/. dist/
for name; do rm -rf "build/v/$name"; mkdir -p "build/v/$name/out"; tar xzf ".speed-first/v/$name.src" -C "build/v/$name"; (OUT_DIR=$PWD/build/v/$name/out bash build/v/$name/native/compact.sh > $OUT/build-$name.txt 2>&1 || { echo "$name failed"; tail -c 1500 $OUT/build-$name.txt; }) & done; wait
for name; do mkdir -p build/$name; cp -a dist/. build/$name/; cp build/v/$name/out/raster.{wasm,mjs} build/$name/wasm/ || exit 1; cp build/v/$name/out/raster.mjs.symbols build/$name/symbols; [ ! -f .speed-first/v/$name-warm-up.mjs ] || cp .speed-first/v/$name-warm-up.mjs build/$name/engine/warm-up.mjs; done
base=$1; [ $base = base ] || { rm -rf build/base; cp -a build/$base build/base; }; rm -rf build/control; cp -a build/base build/control
[ -z "${LATER:-}" ] || { exec node .speed-first/later.mjs $OUT/later.json $LATER $base control "${@:2}"; }
node .speed-first/cases.mjs ${EACH:-6} || exit 1
[ $PART != 1 ] || node .speed-first/counts.mjs $OUT/counts.json "$@" || exit 1
node .speed-first/times.mjs $OUT/node.json ${NODE:-420} $base control "${@:2}" || exit 1
node .speed-first/workerd.mjs $OUT/workerd.json ${WORKERD:-420} $base control "${@:2}"
