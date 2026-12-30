#!/usr/bin/env bash
# All SIMD instructions in our C files need a stand-in for the proofs, and a line in simd.c that compares it. This says all that are
# missing, not only the first one. It needs no compiler, so npm test runs it, too.
set -euo pipefail
cd "$(dirname "$0")/.."
missing=0
for name in $(grep -ohE '\bwasm_[a-z0-9_]+\b' ./*.[ch] svg/*.[ch] vp8/*.[ch] complete/*.[ch] | grep -v wasm_simd128 | sort -u); do
    grep -qw "$name" proofs/memory/wasm_simd128.h || { echo "No stand-in for $name" >&2; missing=1; }
    short=$(sed 's/^wasm_//; s/_const_splat/_splat/' <<< "$name")
    grep -qwE "$short|wasm_$short" test/simd.c || { echo "$name isn't tested" >&2; missing=1; }
done
exit $missing
