#!/usr/bin/env bash
set -euo pipefail
export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm ANY_CPUS=1
export JOBS=4 CPUS=4 EMCC_CORES=4 BINARYEN_CORES=4 LEAN_NUM_THREADS=4
mkdir -p build/hunt
cc -std=c11 -O2 -Wall -Wextra -Werror hunt-writers/reference.c -o build/hunt/reference -lwebp -lwebpdemux -lwebpmux -lpng -ljpeg
if test "$PART" = 1; then
    (cd native/proofs; lake build show)
    if node native/test/readers/profiles.mjs > "$OUT/original.txt" 2>&1; then echo 'The test missed the original fault'; exit 1; fi
    grep -m1 'the color profile is one' "$OUT/original.txt"
fi
if test "$PART" = 4; then
    cp build/wasm/raster.wasm build/hunt/old.wasm
    if test -s build/wasm/raster.mjs.symbols; then cp build/wasm/raster.mjs.symbols build/hunt/old.mjs.symbols; fi
fi
bash native/compact.sh
cp build/wasm/raster.{wasm,mjs} dist/wasm/
wc -c dist/wasm/raster.wasm
passed=0
check() {
    local name=$1
    shift
    if "$@" > "$OUT/$name.txt" 2>&1; then
        echo "PASS $name"
        tail -4 "$OUT/$name.txt" | cut -c1-180
    else
        echo "FAIL $name"
        tail -30 "$OUT/$name.txt" | cut -c1-240
        passed=1
    fi
}
if test "$PART" = 4; then
    if test -s build/hunt/old.mjs.symbols; then
        tool=$(dirname "$(readlink -f "$(command -v emcc)")")/../bin/wasm-dis
        check code node hunt-writers/disassembly.mjs "$tool"
    fi
    check missing node native/proofs/memory/prove.mjs --missing
    check proof node native/proofs/memory/prove.mjs --again --jobs 1 --memory 6 save_profile
    check api node --test --test-concurrency=2 --test-reporter=tap test/{api,animations,hidden-colors,valid,leftovers,memory}.test.mjs
    SANITIZE=1 OUT_DIR="$BUILD_DIR/sanitized" bash native/compact.sh
    check module node native/test/module.mjs "$BUILD_DIR/sanitized/raster.mjs"
    check memory node native/test/memory.mjs "$BUILD_DIR/sanitized/raster.mjs"
else
    (cd native/proofs; lake build show judge)
    case "$PART" in
    1)
        check profiles node native/test/readers/profiles.mjs
        check details node hunt-writers/icc.mjs lean
        if test -d build/hunt/icc; then cp -r build/hunt/icc "$OUT/"; fi
        check strict node native/test/readers/results.mjs 10000 917532
        ;;
    2)
        check strips node hunt-writers/stills.mjs profile
        check movie node hunt-writers/animations.mjs profile
        ;;
    3)
        check timing node hunt-writers/webp-movies.mjs
        ;;
    esac
    check formats bash native/test/readers/run.sh --shard "$PART/3"
    if test -s build/readers/judge/parts.mjs; then check judge node native/test/readers/judge.mjs 1200 287135; fi
fi
exit "$passed"
