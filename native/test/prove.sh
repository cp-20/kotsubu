#!/usr/bin/env bash
# Compile the functions of kernels.c, and prove for all samples what they
# compute. This needs the Python package z3-solver.
#
#   prove.sh [NAME...]
source "$(dirname "$0")/../complete/env.sh"
tmp=${KERNELS:-$(mktemp -d)}
[[ ${KERNELS:-} ]] || trap 'rm -rf -- "$tmp"' EXIT
binaryen=$(dirname "$(readlink -f "$(command -v emcc)")")/../bin
compile() { # SUBJECT FILE
    emcc -std=gnu11 -O3 -DNDEBUG -msimd128 "-D$1" -I"$BUILD_DIR/prefix/include" "$2" \
        --no-entry -sSTANDALONE_WASM -sWARN_ON_UNDEFINED_SYMBOLS=0 --profiling-funcs "-Wl,-Map=$tmp/$1.map" -o "$tmp/$1.wasm"
    "$binaryen/wasm-dis" "$tmp/$1.wasm" -o "$tmp/$1.wat"
}
compile FAULTS test/faults.c
for subject in PNG JPEG PLANES LOSSLESS LOSSY RESIZE; do
    compile "$subject" test/kernels.c
done
export PYTHONDONTWRITEBYTECODE=1
if [[ $# == 0 ]]; then
    python3 test/terms.py
    python3 test/instructions.py "$tmp"
    "$binaryen/wasm-as" -all "$tmp/PROGRAMS.wat" -o "$tmp/PROGRAMS.wasm"
    node test/replay.mjs "$tmp"
fi
python3 test/prove.py "$tmp" "$@"
node test/replay.mjs "$tmp"
