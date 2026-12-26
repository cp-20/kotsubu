# packages.sh: for gha -b. build/new from these files, and build/old and build/control with the PNG reader from before
export BUILD_DIR=$PWD/build/native
make() { OUT_DIR=$PWD/build/wasm bash native/compact.sh > $OUT/compact-$1.txt 2>&1 || { tail -30 $OUT/compact-$1.txt; exit 1; }; rm -rf build/$1; cp -r dist build/$1; cp build/wasm/raster.{wasm,mjs} build/$1/wasm/; cp -r src/. build/$1/; cp build/wasm/raster.mjs.symbols build/$1.symbols; }
make new
cp native/png-reader.c build/kept.c; cp trials-png/old-png-reader.c native/png-reader.c; make old; cp build/kept.c native/png-reader.c
cp -r build/old build/control
ls -l build/{old,new}/wasm/raster.wasm | awk '{print $5, $9}'
