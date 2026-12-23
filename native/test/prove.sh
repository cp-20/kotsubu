#!/usr/bin/env bash
# Compile the functions of kernels.c, and prove for all samples what they
# compute. This needs the Python package z3-solver.
#
#   prove.sh [NAME...]
source "$(dirname "$0")/../complete/env.sh"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
binaryen=$(dirname "$(readlink -f "$(command -v emcc)")")/../bin
for subject in PNG JPEG PLANES LOSSLESS LOSSY RESIZE; do
    emcc -std=gnu11 -O3 -DNDEBUG -msimd128 "-D$subject" -I"$BUILD_DIR/prefix/include" test/kernels.c \
        --no-entry -sSTANDALONE_WASM -sWARN_ON_UNDEFINED_SYMBOLS=0 --profiling-funcs -o "$tmp/$subject.wasm"
    "$binaryen/wasm-dis" "$tmp/$subject.wasm" -o "$tmp/$subject.wat"
done
export PYTHONDONTWRITEBYTECODE=1
[ $# -gt 0 ] || python3 test/terms.py
python3 test/prove.py "$tmp" "$@"
node test/replay.mjs "$tmp"
