#!/usr/bin/env bash
# Everything that coverage.mjs can count, in four parts: PART=1..4 OUT=FOLDER coverage-all.sh SECONDS [SEED]. Parts 1 and 2 are the properties, 3 and 4 the tests of readers with random files.
# These need Lean, ffmpeg and a build of the package.
set -uo pipefail
cd "$(dirname "$0")/../.."
export BUILD_DIR=$PWD/build/native
case $PART in
1 | 2)
    node test/properties/coverage.mjs build | tail -n 3
    node test/properties/coverage.mjs run "$OUT/properties" --seconds "$1" --shard "$PART/2" --seed "${2:-1}" ;;
3 | 4)
    [[ $PART == 3 ]] && kind=--code || kind=--ways
    node test/properties/coverage.mjs build $kind | tail -n 3
    # The package in the build can be older than these files.
    OUT_DIR=$PWD/build/wasm bash native/compact.sh | tail -n 1
    cp build/wasm/raster.wasm dist/wasm/ && cp -r src/. dist/
    for name in judge results trails bmp gif jpeg png tiff vp8 webp; do
        timeout 1500 node test/properties/coverage.mjs also "$OUT/readers" $name $kind -- bash native/test/readers/run.sh $name
    done ;;
esac
