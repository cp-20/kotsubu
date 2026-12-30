#!/usr/bin/env bash
# Prove for all samples what the functions of kernels.c compute, and that the
# assembly in twins.c does the same as the C code next to it. No function with
# SIMD may be missing in the table docs/simd.md. This needs the npm package
# z3-solver, which npm ci installs.
#
#   prove.sh           everything
#   prove.sh ways      only whether all proofs together go everywhere
#   prove.sh tools     only what checks our tools
#   prove.sh slices    only the test of what repeats a proof
#   prove.sh twins     only the assembly
#   prove.sh random [NAME...]  no proofs: compare the functions with their
#                      formulas for random numbers, others for each SEED. This
#                      is what every change needs, and it takes some minutes.
#   prove.sh NAME...   only these functions of formulas.mjs
#
# If something fails, the rest goes on. The end lists all that has failed, and
# the exit status is 1.
#
# It uses all CPUs that it may run on, see taskset, and up to 3 GB for each.
# Everything takes more than two hours of CPU time. A proof is repeated only if
# something has changed that it uses: the compiled functions that it runs, its
# formulas (see slices.mjs) or our tools. Delete proven/ in the build directory
# to repeat all of them, as CI does on the main branch.
export ANY_CPUS=1 BUILD_DIR=${BUILD_DIR:-$(cd "$(dirname "$0")/../.." && pwd)/build/native}
source "$(dirname "$0")/../complete/env.sh"
tmp=${KERNELS:-$(mktemp -d)}
[[ ${KERNELS:-} ]] || trap 'rm -rf -- "$tmp"' EXIT
binaryen=$(dirname "$(readlink -f "$(command -v emcc)")")/../bin
export tmp binaryen
mkdir -p "$tmp"/{tools,twins,proofs,slices} "$BUILD_DIR/proven"
export PROVEN=$BUILD_DIR/proven/proven.json

# Like in compact.sh, the functions of the package stay apart. The map has the
# places of static variables.
compile() { # DIRECTORY SUBJECT
    local out=$tmp/$1/$2 name=${2%_C} file=kernels.c flags=()
    [[ $1 != twins ]] || file=twins.c
    [[ $2 != FAULTS ]] || file=faults.c
    # Optimization would remove loads that the C code has.
    [[ $2 == "$name" ]] || flags=(-DONLY_C -Wno-builtin-macro-redefined -O0)
    emcc -std=gnu11 -O3 -DNDEBUG -msimd128 -mrelaxed-simd \
        -c "test/$file" "-D$name" "${flags[@]}" -o "$out.o"
    emcc -O3 "$out.o" --no-entry -sSTANDALONE_WASM -sWARN_ON_UNDEFINED_SYMBOLS=0 --profiling-funcs \
        -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30 "-Wl,-Map=$out.map" -o "$out.wasm"
    "$binaryen/wasm-dis" "$out.wasm" -o "$out.wat"
}
export -f compile
compile_all() { # DIRECTORY SUBJECT...
    printf '%s\n' "${@:2}" | xargs -P "$(nproc)" -I{} bash -euo pipefail -c "compile $1 {}"
}

# Compile what these proofs need, or all of them.
compile_for() { # DIRECTORY [NAME...]
    local subjects
    # An unknown name ends prove.sh here, because this is an assignment of its own.
    subjects=$(node test/prove-all.mjs --subjects "${@:2}")
    # shellcheck disable=SC2086
    compile_all "$1" FAULTS $subjects
}

# Run something, unless it was right before with the same programs and data.
once() { # NAME "PROGRAM..." "DATA..." COMMAND...
    local used versions key
    # Each on its own, so that prove.sh ends if one of them fails.
    used=$(node test/slices.mjs $2)
    versions=$(node -p 'process.version + require("z3-solver/package.json").version' && emcc --version)
    key=$( (echo "$used $versions" && cat /dev/null $3 | sed "s|$tmp||g") | sha256sum)
    if [[ $(cat "$BUILD_DIR/proven/$1" 2> /dev/null) == "$key" ]]; then
        echo "$1: everything is the same as the last time."
        return
    fi
    "${@:4}"
    echo "$key" > "$BUILD_DIR/proven/$1"
}
# Run a part in a process of its own, so that its first error ends it, but
# nothing else. failures has the names of those which have failed.
failures=()
part() { # NAME COMMAND...
    "${@:2}" & wait "$!" || failures+=("$1")
}
instructions() {
    node test/instructions.mjs "$tmp/tools"
    "$binaryen/wasm-as" -all "$tmp/tools/PROGRAMS.wat" -o "$tmp/tools/PROGRAMS.wasm"
    node test/replay.mjs "$tmp/tools"
}
# Some quick proofs. Two share their compiled module, and two others also a formula.
FEW="resize_half(1, 1, 'hidden');resize_add(1, 1);png_rows(2, 8, 1, (4), 'more', 0);jpeg_reduce(2, 0.5001);lossy_prediction('DC');lossy_submode"
export FEW
slices() {
    local titles
    IFS=';' read -ra titles <<< "$FEW"
    compile_for slices "${titles[@]}"
    SLICES=$tmp/slices node --test --test-reporter=dot test/slices.test.mjs
}
tools() {
    failures=()
    part vectors node test/vectors.mjs
    part pool node --test --test-reporter=dot test/pool.test.mjs test/prove.test.mjs
    part slices slices
    part ranges once ranges ranges.mjs "" node test/ranges.mjs
    part terms once terms terms.mjs "" node test/terms.mjs
    part instructions once instructions "instructions.mjs replay.mjs" "" instructions
    part definitions once definitions definitions.mjs "" node test/definitions.mjs
    [[ ${#failures[@]} == 0 ]] || { echo "FAILED tools: ${failures[*]}"; return 1; }
}
both_twins() {
    node test/twins.mjs "$tmp/twins"
    node test/replay.mjs "$tmp/twins"
}
twins() {
    compile_all twins {MISTAKES,MOVED,IN_ZLIB,IN_LANES,IN_COEFFICIENTS,IN_SYMBOLS}{,_C}
    node test/twins.mjs --sources
    once twins "twins.mjs replay.mjs" "$(echo "$tmp"/twins/*.{wat,map})" both_twins
}
ways() {
    rm -f "$tmp/proofs/ways.txt"
    compile_for proofs
    node test/prove-all.mjs --ways "$tmp/proofs"
}
proofs() { # NAME...
    local failed=0
    rm -f "$tmp"/proofs/{runs.json,proven.json,refused.txt}
    node test/prove-all.mjs "$tmp/proofs" "$@" || failed=1
    # Nothing was executed if a fault in faults.mjs was accepted.
    [[ -e $tmp/proofs/runs.json ]] || return 1
    node test/replay.mjs "$tmp/proofs"
    # What is right is only remembered after the engine has agreed.
    mv "$tmp/proofs/proven.json" "$PROVEN"
    return "$failed"
}

random() { # [NAME...]
    local failed=0
    rm -f "$tmp/proofs/runs.json"
    compile_for proofs "$@"
    node test/prove-all.mjs --sample "$tmp/proofs" "$@" || failed=1
    node test/replay.mjs "$tmp/proofs"
    return "$failed"
}

# These would be lost above everything else.
refusals() {
    local file
    for file in "$tmp"/proofs/{ways,refused}.txt; do
        [[ ! -e $file ]] || cat "$file"
    done
}

if [[ $# != 0 ]]; then
    if [[ $1 =~ ^(ways|tools|slices|twins)$ ]]; then
        "$1"
        exit
    fi
    if [[ $1 == random ]]; then
        random "${@:2}"
        exit
    fi
    compile_for proofs "$@"
    part proofs proofs "$@"
    refusals
    exit "${#failures[@]}"
fi
declare -A running
# This takes a few minutes, and all the rest much longer.
part ways ways
# Without this file, the functions weren't compiled, or something else is wrong with our tools.
[[ -e $tmp/proofs/ways.txt ]] || exit 1
tools > "$tmp/tools.txt" 2>&1 & running=([tools]=$!)
twins > "$tmp/twins.txt" 2>&1 & running+=([twins]=$!)
proofs & running+=([proofs]=$!)
for name in tools twins proofs; do
    wait "${running[$name]}" || failures+=("$name")
done
cat "$tmp"/{tools,twins}.txt
refusals
if [[ ${#failures[@]} != 0 ]]; then
    echo "FAILED: ${failures[*]}"
    exit 1
fi
