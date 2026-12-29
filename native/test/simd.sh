#!/usr/bin/env bash
# The stand-ins for SIMD operations have to compute the same as the real ones,
# and there has to be one for each operation in our files.
source "$(dirname "$0")/../complete/env.sh"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
emcc -std=gnu11 -O1 -Wall -Wextra -Werror -msimd128 -mrelaxed-simd test/simd.c -o "$tmp/real.cjs"
emcc -std=gnu11 -O1 -Wall -Wextra -Werror -Iproofs/memory test/simd.c -o "$tmp/plain.cjs"
node "$tmp/real.cjs" > "$tmp/real"
node "$tmp/plain.cjs" > "$tmp/plain"
cmp "$tmp/real" "$tmp/plain" || { diff "$tmp/real" "$tmp/plain" | head -20; exit 1; }
# All that is missing, not only the first one
missing=0
for name in $(grep -ohE '\bwasm_[a-z0-9_]+\b' ./*.[ch] svg/*.[ch] vp8/*.[ch] complete/*.[ch] | grep -v wasm_simd128 | sort -u); do
    grep -qw "$name" proofs/memory/wasm_simd128.h || { echo "No stand-in for $name" >&2; missing=1; }
    short=$(sed 's/^wasm_//; s/_const_splat/_splat/' <<< "$name")
    grep -qwE "$short|wasm_$short" test/simd.c || { echo "$name isn't tested" >&2; missing=1; }
done
[[ $missing == 0 ]] || exit 1
echo "$(wc -l < "$tmp/real") SIMD operations are the same"
