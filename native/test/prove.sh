#!/usr/bin/env bash
# Prove for all samples what the functions of kernels.c compute, and that the
# assembly in twins.c does the same as the C code next to it. No function with
# SIMD may be missing in the table docs/simd.md. This needs the Python package
# z3-solver.
#
#   prove.sh           everything
#   prove.sh twins     only the assembly
#   prove.sh NAME...   only these functions of formulas.py
#
# It uses all CPUs that it may run on, see taskset, and up to 3 GB for each.
# Everything takes about 40 minutes of CPU time. Proofs are repeated only if
# something has changed: the compiled code, the formulas or the tools. Delete
# proven/ in the build directory to repeat all of them.
export ANY_CPUS=1 BUILD_DIR=${BUILD_DIR:-$(cd "$(dirname "$0")/../.." && pwd)/build/native}
source "$(dirname "$0")/../complete/env.sh"
tmp=${KERNELS:-$(mktemp -d)}
[[ ${KERNELS:-} ]] || trap 'rm -rf -- "$tmp"' EXIT
binaryen=$(dirname "$(readlink -f "$(command -v emcc)")")/../bin
export PYTHONDONTWRITEBYTECODE=1 tmp binaryen
mkdir -p "$tmp"/{tools,twins,proofs} "$BUILD_DIR/proven"
export PROVEN=$BUILD_DIR/proven/proven.json

# Like in compact.sh, the functions of the package stay apart. The map has the
# places of static variables.
compile() { # DIRECTORY SUBJECT
    local out=$tmp/$1/$2 name=${2%_C} file=kernels.c flags=()
    [[ $1 != twins ]] || file=twins.c
    [[ $2 != FAULTS ]] || file=faults.c
    # Optimization would remove loads that the C code has.
    [[ $2 == "$name" ]] || flags=(-DONLY_C -Wno-builtin-macro-redefined -O0)
    emcc -std=gnu11 -O3 -DNDEBUG -msimd128 -mrelaxed-simd -ffp-contract=off -I"$BUILD_DIR/prefix/include" \
        -c "test/$file" "-D$name" "${flags[@]}" -o "$out.o"
    emcc -O3 "$out.o" --no-entry -sSTANDALONE_WASM -sWARN_ON_UNDEFINED_SYMBOLS=0 --profiling-funcs \
        -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30 "-Wl,-Map=$out.map" -o "$out.wasm"
    "$binaryen/wasm-dis" "$out.wasm" -o "$out.wat"
}
export -f compile
compile_all() { # DIRECTORY SUBJECT...
    printf '%s\n' "${@:2}" | xargs -P "$(nproc)" -I{} bash -euo pipefail -c "compile $1 {}"
}

# The programs and our tools, for all of which a result is right
versions() {
    cat test/{terms,instructions,symbolic,reals,prove,formulas,faults}.py test/replay.mjs
    python3 -c 'import sys, z3; print(sys.version, z3.get_full_version())'
    node --version
    emcc --version
}
tools() {
    node test/vectors.mjs
    local key
    key=$(versions | sha256sum)
    if [[ $(cat "$BUILD_DIR/proven/tools" 2> /dev/null) == "$key" ]]; then
        echo "The tools and what checks them are the same as the last time."
        return
    fi
    python3 test/terms.py
    python3 test/instructions.py "$tmp/tools"
    "$binaryen/wasm-as" -all "$tmp/tools/PROGRAMS.wat" -o "$tmp/tools/PROGRAMS.wasm"
    node test/replay.mjs "$tmp/tools"
    echo "$key" > "$BUILD_DIR/proven/tools"
}
twins() {
    compile_all twins {MISTAKES,IN_ZLIB,IN_LANES,IN_COEFFICIENTS,IN_SYMBOLS}{,_C}
    python3 test/twins.py --sources
    local key
    key=$( (versions
        cat test/twins.py
        cat "$tmp"/twins/*.{wat,map} | sed "s|$tmp||g") | sha256sum)
    if [[ $(cat "$BUILD_DIR/proven/twins" 2> /dev/null) == "$key" ]]; then
        echo "The assembly and its C code are the same as the last time."
        return
    fi
    python3 test/twins.py "$tmp/twins"
    node test/replay.mjs "$tmp/twins"
    echo "$key" > "$BUILD_DIR/proven/twins"
}
proofs() { # NAME...
    local subjects failed=0
    rm -f "$tmp"/proofs/{runs,proven}.json
    read -ra subjects <<< "$(python3 test/prove.py --subjects "$@")"
    compile_all proofs FAULTS "${subjects[@]}"
    python3 test/prove.py "$tmp/proofs" "$@" || failed=1
    node test/replay.mjs "$tmp/proofs"
    # What is right is only remembered after the engine has agreed.
    mv "$tmp/proofs/proven.json" "$PROVEN"
    return "$failed"
}

if [[ $# != 0 ]]; then
    if [[ $1 == twins ]]; then twins; else proofs "$@"; fi
    exit
fi
tools > "$tmp/tools.txt" 2>&1 & others=($!)
twins > "$tmp/twins.txt" 2>&1 & others+=($!)
proofs & last=$!
failed=0
for part in "${others[@]}" "$last"; do
    wait "$part" || failed=1
done
cat "$tmp"/{tools,twins}.txt
exit "$failed"
