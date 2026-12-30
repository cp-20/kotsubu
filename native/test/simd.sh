#!/usr/bin/env bash
# Compare the plain C operations used by the proofs and the replacements in
# simd.h for machines without relaxed SIMD with the WebAssembly instructions.
source "$(dirname "$0")/../complete/env.sh"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
emcc -std=gnu11 -O1 -Wall -Wextra -Werror -msimd128 -mrelaxed-simd test/simd.c -o "$tmp/real.cjs"
emcc -std=gnu11 -O1 -Wall -Wextra -Werror -Iproofs/memory test/simd.c -o "$tmp/plain.cjs"
emcc -std=gnu11 -O1 -Wall -Wextra -Werror -msimd128 -include simd.h test/simd.c -o "$tmp/fallback.cjs"
node "$tmp/real.cjs" > "$tmp/real"
for mode in plain fallback; do
    node "$tmp/$mode.cjs" > "$tmp/$mode"
    cmp "$tmp/real" "$tmp/$mode" || { diff "$tmp/real" "$tmp/$mode" | head -20; exit 1; }
done
bash test/simd-names.sh
echo "$(wc -l < "$tmp/real") SIMD operations are the same"
