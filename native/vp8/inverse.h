/* The inverse transform of 4x4 blocks in VP8 (RFC 6386, 14.4), for the encoder
 * and the decoder. test/formulas.py proves the compiled code. */
#pragma once
#include "../simd.h"

/* One pass. p has pairs of the first two numbers for each lane, and q of the
 * last two. Both products round down on their own, so they cannot be merged. */
INLINE void
inverse_pass(vec p, vec q, vec bias, vec out[4])
{
	const vec first = PAIR16(1, 0), k1 = PAIR16(0, 20091), k2 = PAIR16(0, 17734);
	const vec i0 = wasm_i32x4_add(wasm_i32x4_dot_i16x8(p, first), bias);
	const vec i2 = wasm_i32x4_dot_i16x8(q, first);
	const vec i1 = wasm_i32x4_shr(p, 16), i3 = wasm_i32x4_shr(q, 16);
	const vec a = wasm_i32x4_add(i0, i2), b = wasm_i32x4_sub(i0, i2);
	const vec m1 = wasm_i32x4_add(i1, wasm_i32x4_shr(wasm_i32x4_dot_i16x8(p, k1), 16));
	const vec m3 = wasm_i32x4_add(i3, wasm_i32x4_shr(wasm_i32x4_dot_i16x8(q, k1), 16));
	const vec n1 = wasm_i32x4_shr(wasm_i32x4_dot_i16x8(p, k2), 15);
	const vec n3 = wasm_i32x4_shr(wasm_i32x4_dot_i16x8(q, k2), 15);
	const vec c = wasm_i32x4_sub(n1, m3), d = wasm_i32x4_add(m1, n3);
	out[0] = wasm_i32x4_add(a, d);
	out[1] = wasm_i32x4_add(b, c);
	out[2] = wasm_i32x4_sub(b, c);
	out[3] = wasm_i32x4_sub(a, d);
}

/* The zigzag scan of coefficients in the order of these pairs: the rows 0 and 1,
 * then the rows 2 and 3 */
#define ZIGZAG_PAIRED 0, 2, 1, 8, 3, 4, 6, 5, 10, 9, 11, 12, 7, 14, 13, 15
/* the places in the scan for these pairs */
#define UNPAIRED_LOW 0, 2, 1, 4, 5, 7, 6, 12
#define UNPAIRED_HIGH 3, 9, 8, 10, 11, 14, 13, 15
/* and for plain rows, used by the second transform */
#define ZIGZAG_ROWS 0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15

/* What dequantized coefficients add to the predicted pixels of a block, in
 * column order. p has pairs of the rows 0 and 1, and q of the rows 2 and 3.
 *
 * In valid files, the numbers between both passes have 16 bits. The last sums
 * can have more. Then their pixel is 0 or 255, and it still is with the nearest
 * number of 16 bits, which is what narrowing leaves. */
INLINE void
differences(vec p, vec q, vec out[2])
{
	vec t[4];
	inverse_pass(p, q, wasm_i32x4_splat(0), t);
	const vec r01 = wasm_i16x8_narrow_i32x4(t[0], t[1]), r23 = wasm_i16x8_narrow_i32x4(t[2], t[3]);
	inverse_pass(wasm_i32x4_shuffle(r01, r23, 0, 2, 4, 6), wasm_i32x4_shuffle(r01, r23, 1, 3, 5, 7),
		SPLAT32(4), t);
	out[0] = wasm_i16x8_shr(wasm_i16x8_narrow_i32x4(t[0], t[1]), 3);
	out[1] = wasm_i16x8_shr(wasm_i16x8_narrow_i32x4(t[2], t[3]), 3);
}

INLINE vec
reconstruct(vec p, vec q, vec pred0, vec pred1)
{
	vec d[2];
	differences(p, q, d);
	return wasm_u8x16_narrow_i16x8(wasm_i16x8_add(d[0], pred0), wasm_i16x8_add(d[1], pred1));
}
