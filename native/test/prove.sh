#!/usr/bin/env bash
# Prove for all samples what the functions of kernels.c compute, and that the
# assembly in twins.c does the same as the C code next to it. No function with
# SIMD may be missing in the table docs/simd.md. This needs the Python package
# z3-solver.
#
#   prove.sh           everything
#   prove.sh twins     only the assembly
#   prove.sh NAME...   only these functions of formulas.py
source "$(dirname "$0")/../complete/env.sh"
tmp=${KERNELS:-$(mktemp -d)}
[[ ${KERNELS:-} ]] || trap 'rm -rf -- "$tmp"' EXIT
binaryen=$(dirname "$(readlink -f "$(command -v emcc)")")/../bin
export PYTHONDONTWRITEBYTECODE=1

# Like in compact.sh, the functions of the package stay apart. The map has the
# places of static variables.
compile() { # NAME FILE FLAGS...
    emcc -std=gnu11 -O3 -DNDEBUG -msimd128 -I"$BUILD_DIR/prefix/include" -I"$BUILD_DIR/webp" -I"$BUILD_DIR/webp/out" \
        -DHAVE_CONFIG_H -DWEBP_REDUCE_CSP -DWEBP_REDUCE_SIZE -c "${@:2}" -o "$tmp/$1.o"
    emcc -O3 "$tmp/$1.o" --no-entry -sSTANDALONE_WASM -sWARN_ON_UNDEFINED_SYMBOLS=0 --profiling-funcs \
        -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30 "-Wl,-Map=$tmp/$1.map" -o "$tmp/$1.wasm"
    "$binaryen/wasm-dis" "$tmp/$1.wasm" -o "$tmp/$1.wat"
}

if [[ $# == 0 ]]; then
    node test/vectors.mjs
    python3 test/terms.py
    python3 test/instructions.py "$tmp"
    "$binaryen/wasm-as" -all "$tmp/PROGRAMS.wat" -o "$tmp/PROGRAMS.wasm"
    node test/replay.mjs "$tmp"
fi
if [[ $# == 0 || $1 == twins ]]; then
    for subject in MISTAKES IN_ZLIB IN_LANES IN_COEFFICIENTS; do
        compile "$subject" test/twins.c "-D$subject"
        # Optimization would remove loads that the C code has.
        compile "${subject}_C" test/twins.c "-D$subject" -DONLY_C -Wno-builtin-macro-redefined -O0
    done
    python3 test/twins.py "$tmp"
    node test/replay.mjs "$tmp"
fi
if [[ $# == 0 || $1 != twins ]]; then
    subjects=$(python3 test/prove.py --subjects "$@")
    compile FAULTS test/faults.c
    for subject in $subjects; do
        compile "$subject" test/kernels.c "-D$subject"
    done
    python3 test/prove.py "$tmp" "$@"
    node test/replay.mjs "$tmp"
fi
