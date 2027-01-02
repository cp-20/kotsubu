#!/usr/bin/env bash
# Test the C code: test-native.sh [codecs] [simd] [module]. With proofs, it runs those that aren't in native/proofs/memory/.
set -euo pipefail
cd "$(dirname "$0")/.."
export BUILD_DIR="$PWD/build/native" OUT_DIR="$PWD/build/wasm"
test -e "$BUILD_DIR/font/font.h" || { echo "Run npm run build:wasm first." >&2; exit 2; }
bash native/test/references.sh
(( $# )) || set -- codecs simd module
for part in "$@"; do
    case $part in
    codecs)
        node native/test/enough.mjs
        node native/test/distances.mjs
        node native/av1/encoder-tables.mjs "$BUILD_DIR/av1-spec" | cmp native/av1/encoder-tables.h -
        node native/av1/weights.mjs "$BUILD_DIR/av1-spec" | cmp native/av1/weights.h -
        bash native/test/frees.sh
        bash native/test/run.sh ;;
    simd)
        # Only the first one needs a single CPU. The other one uses all of them.
        bash scripts/one-cpu.sh bash native/test/simd.sh
        bash native/test/prove.sh random ;;
    proofs)
        bash native/test/prove.sh
        bash native/proofs/check.sh ;;
    module)
        SANITIZE=1 OUT_DIR="$BUILD_DIR/sanitized" bash native/compact.sh
        node native/test/module.mjs "$BUILD_DIR/sanitized/raster.mjs"
        node native/test/memory.mjs "$BUILD_DIR/sanitized/raster.mjs"
        EMCC_CFLAGS="-DCOMING_LEAST=700 -DLANES_WAIT=1500" SANITIZE=1 OUT_DIR="$BUILD_DIR/coming" bash native/compact.sh
        node native/test/coming.mjs "$BUILD_DIR/coming/raster.mjs"
        COUNT=1 OUT_DIR="$BUILD_DIR/counted" bash native/compact.sh
        inputs=()
        if [[ -n ${KEEP:-} ]]; then inputs=(--files "$KEEP"); fi
        node native/test/passes.mjs "$BUILD_DIR/counted/raster.mjs" "${inputs[@]}"
        node native/test/jpeg-transform.mjs
        node native/vp8/tables.mjs "$BUILD_DIR/webp/src" | cmp native/vp8/tables.h -
        bash native/proofs/check.sh files ;;
    *)
        echo "Unknown part: $part" >&2; exit 2 ;;
    esac
done
echo "Native tests passed: $*."
