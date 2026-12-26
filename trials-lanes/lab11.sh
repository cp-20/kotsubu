mkdir -p build; cp native/jpeg-coefficients.h build/coefficients.keep
node native/proofs/memory/prove.mjs --help 2>&1 | head -5; for n in few_entries few_first_bits few_next_codes few_codes few_state few_table fill_few says_few_first; do echo "== $n"; node native/proofs/memory/prove.mjs --limit 200 --lines 12 $n 2>&1 | grep -v '^$' | tail -c 1500; done
