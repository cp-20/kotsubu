# variants.sh: one proof with other options, PART chooses
export BUILD_DIR=$PWD/build/native; mkdir -p $OUT
F="Proof: cases PNG_IS_PAETH PNG_HAS_KEY; no-tables"; T="Proof: cases PNG_IS_PAETH PNG_HAS_KEY"
P="node native/proofs/memory/prove.mjs --lines 14 --limit 1500"
above() { sed -i "s/PNG_IS_PAETH PNG_HAS_KEY;/PNG_IS_PAETH PNG_HAS_KEY PNG_HAS_ABOVE;/; s/^#ifndef PNG_HAS_KEY/#ifndef PNG_HAS_ABOVE\n#define PNG_HAS_ABOVE (r->y != 0)\n#endif\n&/; s/!r->keyed == !PNG_HAS_KEY)/!r->keyed == !PNG_HAS_KEY \&\& !r->y == !PNG_HAS_ABOVE)/" native/png-reader.c
   sed -i 's/call(r_, p_, up_, a_, b_, c_, d_); \\/call(r_, p_, PNG_HAS_ABOVE ? PNG_PIXEL_AT(r, r->newest) : r->zeros, a_, b_, c_, d_); \\/' native/proofs/memory/png-rows.h; }
case $PART in
1) sed -i "s/$F/$T; separate/" native/png-reader.c; $P --jobs 2 decode_four;;
2) sed -i "s/$F/$F; separate/" native/png-reader.c; $P --jobs 2 decode_four;;
3) above; sed -i "s/PNG_HAS_ABOVE; no-tables/PNG_HAS_ABOVE; separate/" native/png-reader.c; $P --jobs 2 decode_four;;
4) above; $P --jobs 1 decode_four;;
5) $P --lines 400 --trace complete_rows.loop_invariant_step.30 complete_rows > $OUT/trace.txt 2>&1; tail -c 9000 $OUT/trace.txt;;
esac
git diff --stat 2>/dev/null | tail -1; grep -n "Proof: cases PNG_IS" native/png-reader.c
