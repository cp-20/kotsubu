/* Included in the private copy of libwebp's frame_enc.c. */
#include <wasm_simd128.h>

/* The 16 coefficients are in zigzag order. Saturating signed narrowing
 * preserves exactly the zero/nonzero mask, including -2047 and +2047. */
static inline void
live_levels(const int16_t *levels, VP8Residual *r)
{
	const v128_t bytes = wasm_i8x16_narrow_i16x8(
		wasm_v128_load(levels), wasm_v128_load(levels + 8));
	const unsigned mask = wasm_i8x16_bitmask(wasm_i8x16_ne(bytes, wasm_i8x16_splat(0)));
	r->last = mask ? 31 - __builtin_clz(mask) : -1;
	r->coeffs = levels;
}

/* Use the coefficient decision tree directly. The upstream generic version
 * traverses a sparse list of bits from a pattern table. The counter update
 * retains libwebp's rescaling rule for large images and multiple passes. */
static int
live_count(int context, const VP8Residual *r)
{
	int n = r->first;
	proba_t *s = r->stats[n][context];
	if (!VP8RecordStats(r->last >= 0, s))
		return 0;
	for (;;) {
		int value = r->coeffs[n++];
		if (!VP8RecordStats(value != 0, s + 1)) {
			s = r->stats[VP8EncBands[n]][0];
			continue;
		}
		value = abs(value);
		const int many = value > 1;
		if (VP8RecordStats(many, s + 2)) {
			if (!VP8RecordStats(value > 4, s + 3)) {
				if (VP8RecordStats(value > 2, s + 4))
					VP8RecordStats(value > 3, s + 5);
			} else if (!VP8RecordStats(value > 10, s + 6)) {
				VP8RecordStats(value > 6, s + 7);
			} else if (!VP8RecordStats(value >= 35, s + 8)) {
				VP8RecordStats(value >= 19, s + 9);
			} else {
				VP8RecordStats(value >= 67, s + 10);
			}
		}
		if (n == 16)
			break;
		s = r->stats[VP8EncBands[n]][1 + many];
		if (!VP8RecordStats(n <= r->last, s))
			break;
	}
	return 1;
}
