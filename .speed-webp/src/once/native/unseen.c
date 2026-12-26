#include "unseen.h"
#include <string.h>
#include "simd.h"

/* The groups of four columns without any of these 16 bits. Each one has a bit. */
INLINE unsigned
empty_fours(unsigned bits)
{
	bits |= bits >> 1;
	bits = (bits | bits >> 2) & 0x1111;
	return (bits * 0x1248 >> 12 & 15) ^ 15;
}

/* 16 values from column x on. Behind the end of the row, all are zero. */
INLINE vec
values_from(const uint8_t *row, int x, int w)
{
	if (x + 16 <= w)
		return wasm_v128_load(row + x);
	uint8_t rest[16] = { 0 };
	memcpy(rest, row + x, (w - x) & 15);
	return wasm_v128_load(rest);
}

/* A bit for each value that isn't zero */
INLINE unsigned
seen_bits(vec values)
{
	return wasm_i8x16_bitmask(wasm_i8x16_eq(values, wasm_i32x4_const_splat(0))) ^ 0xffff;
}

/* The squares of colors of a macroblock, from what somebody sees in the ten rows for each half of it.
 * These bits begin with the last column of the macroblock to the left. */
INLINE Unseen
unseen_colors(uint32_t upper, uint32_t lower)
{
	enum { TEN = 0x3ff };
	return (upper & TEN ? 0 : UNSEEN_COLOR) | (upper >> 8 & TEN ? 0 : UNSEEN_COLOR << 1) |
		(lower & TEN ? 0 : UNSEEN_COLOR << 2) | (lower >> 8 & TEN ? 0 : UNSEEN_COLOR << 3);
}

void
unseen_row(const uint8_t *alpha, int above, int rows, int below, int w, int moving, Unseen *out)
{
	const int columns = UNSEEN_COLUMNS(w), inside = w & 15 ? columns - 1 : columns;
	const uint8_t *const first = alpha + above * w;
	/* What somebody sees in these ten rows, for each column of macroblocks and one at both ends */
	uint16_t upper[WIDEST / 16 + 2], lower[WIDEST / 16 + 2];
	upper[0] = lower[0] = upper[columns + 1] = lower[columns + 1] = 0;
	for (int i = 0; i < columns; i++)
	COUNTS(i, columns, whole(upper), whole(lower), whole(out))
	{
		const vec zero = wasm_i32x4_const_splat(0);
		vec fours[4], all = wasm_i32x4_const_splat(-1), near[2];
		near[0] = above ? values_from(alpha, 16 * i, w) : zero;
		near[1] = below ? values_from(first + rows * w, 16 * i, w) : zero;
		for (int k = 0; k < 4; k++)
		COUNTS(k, 4, whole(fours), whole(near), all)
		{
			fours[k] = zero;
			for (int y = 4 * k; y < 4 * k + 4 && y < rows; y++)
			COUNTS(y, 4 * k + 4, whole(fours), whole(near), all)
			{
				const vec a = values_from(first + y * w, 16 * i, w);
				fours[k] = wasm_v128_or(fours[k], a);
				all = wasm_v128_and(all, a);
				if (y == 7 || y == 8)
					near[y == 7] = wasm_v128_or(near[y == 7], a);
			}
		}
		near[0] = wasm_v128_or(near[0], wasm_v128_or(fours[0], fours[1]));
		near[1] = wasm_v128_or(near[1], wasm_v128_or(fours[2], fours[3]));
		upper[i + 1] = seen_bits(near[0]);
		lower[i + 1] = seen_bits(near[1]);
		const unsigned light = empty_fours(seen_bits(fours[0])) | empty_fours(seen_bits(fours[1])) << 4 |
			empty_fours(seen_bits(fours[2])) << 8 | empty_fours(seen_bits(fours[3])) << 12;
		out[i] = (moving || light == UNSEEN_LIGHT ? light : 0) |
			((wasm_i8x16_bitmask(wasm_i8x16_eq(all, wasm_i32x4_const_splat(-1))) | (i < inside ? 0 : 0xffff << (w & 15) & 0xffff)) == 0xffff ? 0 : UNSEEN_CLEAR);
	}
	for (int i = 0; i < columns; i++)
	COUNTS(i, columns, whole(out))
		if (out[i] & UNSEEN_LIGHT)
			out[i] |= unseen_outside(w - 16 * i, rows) | unseen_colors(upper[i] >> 15 | (uint32_t) upper[i + 1] << 1 | (uint32_t) upper[i + 2] << 17,
				lower[i] >> 15 | (uint32_t) lower[i + 1] << 1 | (uint32_t) lower[i + 2] << 17);
}
