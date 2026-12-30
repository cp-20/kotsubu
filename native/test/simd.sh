#!/usr/bin/env bash
# Compare the plain C operations used by the proofs and the replacements in
# simd.h for machines without relaxed SIMD with the WebAssembly instructions.
source "$(dirname "$0")/../complete/env.sh"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
emcc -std=gnu11 -O1 -Wall -Wextra -Werror -msimd128 -mrelaxed-simd test/simd.c -o "$tmp/real.cjs"
emcc -std=gnu11 -O1 -Wall -Wextra -Werror -Iproofs/memory test/simd.c -o "$tmp/plain.cjs"
emcc -std=gnu11 -O1 -Wall -Wextra -Werror -Iproofs/memory -DVALUES test/simd.c -o "$tmp/values.cjs"
emcc -std=gnu11 -O1 -Wall -Wextra -Werror -msimd128 -include simd.h test/simd.c -o "$tmp/fallback.cjs"
node "$tmp/real.cjs" > "$tmp/real"
for mode in plain values fallback; do
    node "$tmp/$mode.cjs" > "$tmp/$mode"
    cmp "$tmp/real" "$tmp/$mode" || { diff "$tmp/real" "$tmp/$mode" | head -20; exit 1; }
done
# All that is missing, not only the first one
missing=0
for name in $(grep -ohE '\bwasm_[a-z0-9_]+\b' ./*.[ch] svg/*.[ch] vp8/*.[ch] complete/*.[ch] | grep -v wasm_simd128 | sort -u); do
    grep -qw "$name" proofs/memory/wasm_simd128.h || { echo "No stand-in for $name" >&2; missing=1; }
    short=$(sed 's/^wasm_//; s/_const_splat/_splat/' <<< "$name")
    grep -qwE "$short|wasm_$short" test/simd.c || { echo "$name isn't tested" >&2; missing=1; }
done
[[ $missing == 0 ]] || exit 1
echo "$(wc -l < "$tmp/real") SIMD operations are the same"
