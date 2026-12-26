/* Predictions of 4x4 blocks from the pixels around them, for the encoder and
 * the decoder. Pixels are kept in column order: byte 4 * x + y. Then the last
 * column is the edge of the next block. test/formulas.mjs proves the compiled
 * code. */
#pragma once
#include "../contracts.h"
#include "../simd.h"

/* The first four predictions are those of large blocks, too. */
enum { MODE_DC, MODE_TM, MODE_V, MODE_H };

/* The 13 neighbours of a block, counterclockwise: the left column from
 * the bottom, the corner, then 8 pixels above. Both ends are repeated:
 * L3 L3 L2 L1 L0 C T0 ... T7 T7. */
typedef struct {
	vec raw, two, three;       /* pixels, averages of 2 and 3 neighbours */
} Edge;

INLINE Edge
smooth_edge(vec e)
{
	const vec next = pick8(e, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15);
	const vec last = pick8(e, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14);
	/* (a + 2b + c + 2) / 4 rounds like two averages when the first one
	 * rounds down. */
	const vec odd = wasm_v128_and(wasm_v128_xor(last, next), SPLAT8(1));
	const vec outer = wasm_i8x16_sub(wasm_u8x16_avgr(last, next), odd);
	return (Edge) { e, wasm_u8x16_avgr(e, next), wasm_u8x16_avgr(e, outer) };
}

INLINE vec
predict_dc(vec e)
{
	const vec used = wasm_v128_and(e, KEPT8(0, -1, -1, -1, -1, 0, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0));
	vec sum = wasm_i32x4_dot_i16x8(wasm_u16x8_extadd_pairwise_u8x16(used), SPLAT16(1));
	sum = wasm_i32x4_add(sum, swap_halves(sum));
	sum = wasm_i32x4_add(sum, wasm_i32x4_shuffle(sum, sum, 1, 0, 3, 2));
	sum = wasm_u32x4_shr(wasm_i32x4_add(sum, SPLAT32(4)), 3);
	return pick8(sum, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
}

INLINE vec
predict_tm(vec e)
{
	const vec left = pick8(e, 4, -1, 3, -1, 2, -1, 1, -1, 4, -1, 3, -1, 2, -1, 1, -1);
	const vec corner = pick8(e, 5, -1, 5, -1, 5, -1, 5, -1, 5, -1, 5, -1, 5, -1, 5, -1);
	const vec top0 = pick8(e, 6, -1, 6, -1, 6, -1, 6, -1, 7, -1, 7, -1, 7, -1, 7, -1);
	const vec top2 = pick8(e, 8, -1, 8, -1, 8, -1, 8, -1, 9, -1, 9, -1, 9, -1, 9, -1);
	const vec base = wasm_i16x8_sub(left, corner);
	return wasm_u8x16_narrow_i16x8(wasm_i16x8_add(base, top0), wasm_i16x8_add(base, top2));
}

/* Each directional mode copies averages. X marks the two exceptions. Four bits
 * hold any mode, so there are 16 rows. */
#define X -1
static const int8_t from_two[16][16] = {
	{ X, X, X, X, X, X, X, X, X, X, X, X, X, X, X, X },
	{ X, X, X, X, X, X, X, X, X, X, X, X, X, X, X, X },
	{ X, X, X, X, X, X, X, X, X, X, X, X, X, X, X, X }, /* VE */
	{ X, X, X, X, X, X, X, X, X, X, X, X, X, X, X, X }, /* HE */
	{ X, X, X, X, X, X, X, X, X, X, X, X, X, X, X, X }, /* RD */
	{ 5, X, X, X, 6, X, 5, X, 7, X, 6, X, 8, X, 7, X }, /* VR */
	{ X, X, X, X, X, X, X, X, X, X, X, X, X, X, X, X }, /* LD */
	{ 6, X, 7, X, 7, X, 8, X, 8, X, 9, X, 9, X, X, X }, /* VL */
	{ 4, 3, 2, 1, X, X, X, X, X, 4, 3, 2, X, X, X, X }, /* HD */
	{ 3, 2, 1, 0, X, X, X, 0, 2, 1, 0, 0, X, X, 0, 0 }, /* HU */
};
static const int8_t from_three[16][16] = {
	{ X, X, X, X, X, X, X, X, X, X, X, X, X, X, X, X },
	{ X, X, X, X, X, X, X, X, X, X, X, X, X, X, X, X },
	{ 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9 },
	{ 4, 3, 2, 1, 4, 3, 2, 1, 4, 3, 2, 1, 4, 3, 2, 1 },
	{ 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 8, 7, 6, 5 },
	{ X, 5, 4, 3, X, 6, X, 5, X, 7, X, 6, X, 8, X, 7 },
	{ 7, 8, 9, 10, 8, 9, 10, 11, 9, 10, 11, 12, 10, 11, 12, 13 },
	{ X, 7, X, 8, X, 8, X, 9, X, 9, X, 10, X, 10, 11, 12 },
	{ X, X, X, X, 5, 4, 3, 2, 6, X, X, X, 7, 5, 4, 3 },
	{ X, X, X, X, 3, 2, 1, X, X, X, X, X, 2, 1, X, X },
};
#undef X

INLINE vec
predict_mode(vec e, int mode)
PROMISE(needs(mode >= 0 && mode < 16) writes())
{
	const Edge s = smooth_edge(e);
	const vec two = pick(s.two, wasm_v128_load(from_two[mode]));
	const vec three = pick(s.three, wasm_v128_load(from_three[mode]));
	return wasm_v128_or(two, three);
}

/* The same for all modes */
INLINE vec
predict_small(vec edge, int mode)
PROMISE(needs(mode >= 0 && mode < 16) writes())
{
	return mode == MODE_DC ? predict_dc(edge) : mode == MODE_TM ? predict_tm(edge) : predict_mode(edge, mode);
}

/* Assemble the neighbours of the four blocks in a row. left holds five
 * pixels from the bottom up to the corner, above 16 pixels and right the
 * four which follow them. */
#define EDGE_0(left, above) wasm_v128_or( \
	pick8(left, 0, 0, 1, 2, 3, 4, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1), \
	pick8(above, -1, -1, -1, -1, -1, -1, 0, 1, 2, 3, 4, 5, 6, 7, 7, 7))
#define EDGE_1(block, above) wasm_v128_or( \
	pick8(block, 15, 15, 14, 13, 12, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1), \
	pick8(above, -1, -1, -1, -1, -1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11, 11))
#define EDGE_2(block, above) wasm_v128_or( \
	pick8(block, 15, 15, 14, 13, 12, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1), \
	pick8(above, -1, -1, -1, -1, -1, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15, 15))
#define EDGE_3(block, above, right) EDGE_1(block, wasm_i8x16_shuffle(above, right, \
	8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23))

/* The bottom rows of four blocks. */
INLINE vec
bottom_row(const vec r[4])
{
	/* The top byte of each column, narrowed twice. */
	return wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(wasm_u32x4_shr(r[0], 24), wasm_u32x4_shr(r[1], 24)),
		wasm_i16x8_narrow_i32x4(wasm_u32x4_shr(r[2], 24), wasm_u32x4_shr(r[3], 24)));
}
