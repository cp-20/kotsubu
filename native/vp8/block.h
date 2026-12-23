/* Prediction, transforms and quantization of 4x4 blocks. Pixels are kept
 * in column order: byte 4 * x + y. The horizontal transform then works on
 * whole vectors, and the last column is the edge of the next block. */
#pragma once
#include "symbols.h"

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

/* Each directional mode copies averages. X marks the two exceptions. */
#define X -1
static const int8_t from_two[10][16] = {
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
static const int8_t from_three[10][16] = {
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
{
	const Edge s = smooth_edge(e);
	const vec two = wasm_i8x16_swizzle(s.two, wasm_v128_load(from_two[mode]));
	const vec three = wasm_i8x16_swizzle(s.three, wasm_v128_load(from_three[mode]));
	return wasm_v128_or(two, three);
}

/* Forward transform with 2 additional fractional bits. The outputs have
 * pairs of rows interleaved: (v0,h0) (v1,h0) (v0,h1) (v1,h1) ... and the
 * same for v2 and v3. The inverse needs exactly these pairs. */
INLINE void
forward_pass(vec a, vec b, vec *even, vec *odd)
{
	/* a = [x0 | x1], b = [x2 | x3] */
	b = swap_halves(b);
	vec sum = wasm_i16x8_add(a, b), diff = wasm_i16x8_sub(a, b);
	sum = wasm_i16x8_shuffle(sum, sum, 0, 4, 1, 5, 2, 6, 3, 7);
	diff = wasm_i16x8_shuffle(diff, diff, 0, 4, 1, 5, 2, 6, 3, 7);
	const vec o0 = wasm_i32x4_dot_i16x8(sum, PAIR16(16384, 16384));
	const vec o1 = wasm_i32x4_dot_i16x8(diff, PAIR16(21407, 8867));
	const vec o2 = wasm_i32x4_dot_i16x8(sum, PAIR16(16384, -16384));
	const vec o3 = wasm_i32x4_dot_i16x8(diff, PAIR16(8867, -21407));
	*even = wasm_i16x8_shuffle(wasm_u32x4_shr(o0, 16), o1, 0, 9, 2, 11, 4, 13, 6, 15);
	*odd = wasm_i16x8_shuffle(wasm_u32x4_shr(o2, 16), o3, 0, 9, 2, 11, 4, 13, 6, 15);
}

INLINE void
forward(vec d0, vec d1, vec out[2])
{
	vec p, q;
	forward_pass(wasm_i16x8_shl(d0, 5), wasm_i16x8_shl(d1, 5), &p, &q);
	forward_pass(zip_low32(p, q), zip_high32(p, q), &out[0], &out[1]);
}

/* The inverse transform of the format. Both products round down on their
 * own, so they cannot be merged. */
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

/* p and q are dequantized coefficients in the order of forward(). */
INLINE vec
reconstruct(vec p, vec q, vec pred0, vec pred1)
{
	vec t[4];
	inverse_pass(p, q, wasm_i32x4_splat(0), t);
	const vec r01 = wasm_i16x8_narrow_i32x4(t[0], t[1]), r23 = wasm_i16x8_narrow_i32x4(t[2], t[3]);
	inverse_pass(wasm_i32x4_shuffle(r01, r23, 0, 2, 4, 6), wasm_i32x4_shuffle(r01, r23, 1, 3, 5, 7),
		SPLAT32(4), t);
	const vec c01 = wasm_i16x8_shr(wasm_i16x8_narrow_i32x4(t[0], t[1]), 3);
	const vec c23 = wasm_i16x8_shr(wasm_i16x8_narrow_i32x4(t[2], t[3]), 3);
	return wasm_u8x16_narrow_i16x8(wasm_i16x8_add(c01, pred0), wasm_i16x8_add(c23, pred1));
}

typedef struct {
	vec step[2], inverse[2], dead[2];
} Matrix;

/* Zigzag scan of bytes in the order produced by forward(). */
#define ZIGZAG_PAIRED 0, 2, 1, 8, 3, 4, 6, 5, 10, 9, 11, 12, 7, 14, 13, 15
/* and for plain rows, used by the second luma transform. */
#define ZIGZAG_ROWS 0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15

static const uint8_t vector_base[4][16] __attribute__((aligned(16))) = {
#define N(t, n) 3 * (16 * t + n)
#define TYPE(t) { N(t, 0), N(t, 1), N(t, 2), N(t, 3), N(t, 4), N(t, 5), N(t, 6), N(t, 7), \
	N(t, 8), N(t, 9), N(t, 10), N(t, 11), N(t, 12), N(t, 13), N(t, 14), N(t, 15) }
	TYPE(0), TYPE(1), TYPE(2), TYPE(3)
#undef TYPE
#undef N
};
static uint8_t ending_row[17][16];
static uint8_t first_context[2][3][16];

static void
block_tables(void)
{
	memset(ending_row, 0, sizeof(ending_row));
	for (int count = 1; count <= 16; count++)
		ending_row[count][count - 1] = count == 16 ? ROW_FULL : ROW_LAST;
	memset(first_context, 0, sizeof(first_context));
	for (int first = 0; first < 2; first++)
		for (int context = 0; context < 3; context++)
			first_context[first][context][first] = context;
}

/* The classes of the magnitudes from 7, 11, 19, 35 and 67. */
static __attribute__((noinline)) vec
large_classes(vec bytes)
{
	const vec class = wasm_u8x16_min(bytes, SPLAT8(CLASS_EXTRA));
	vec above = wasm_i8x16_add(wasm_u8x16_gt(bytes, SPLAT8(10)), wasm_u8x16_gt(bytes, SPLAT8(18)));
	above = wasm_i8x16_add(above, wasm_u8x16_gt(bytes, SPLAT8(34)));
	above = wasm_i8x16_add(above, wasm_u8x16_gt(bytes, SPLAT8(66)));
	return wasm_i8x16_sub(class, above);
}

/* Insert the symbols which complete large magnitudes. s is the symbol of
 * the coefficient at position first. Returns how many were added. */
static __attribute__((noinline)) int
complete_large(uint32_t *s, int first, vec bytes, vec m0, vec m1, int paired)
{
	static const uint8_t order[2][16] = { { ZIGZAG_ROWS }, { ZIGZAG_PAIRED } };
	static const uint8_t base[5] = { 7, 11, 19, 35, 67 };
	uint16_t value[16];
	uint32_t copy[16 + 16];
	wasm_v128_store(value, m0);
	wasm_v128_store(value + 8, m1);
	for (int i = 0; i < 16; i += 4)
		wasm_v128_store(copy + i, wasm_v128_load(s + i));
	int added = 0;
	for (unsigned set = wasm_i8x16_bitmask(wasm_u8x16_ge(bytes, SPLAT8(CLASS_EXTRA))); set; set &= set - 1) {
		const int n = __builtin_ctz(set), at = n - first;
		const uint32_t prefix = copy[at];
		const int row = prefix >> 8 & 255, class = ((row & 31) >> 1) - CLASS_EXTRA;
		const unsigned rest = value[order[paired][n]] - base[class];
		uint32_t *out = s + at + 1 + added;
		if (class < 4) {
			const int bits = 2 + class;
			*out++ = symbol_of(bits, ROW_BITS + (1 << bits) - 4 + rest, VEC_BITS + class);
		}
		else {
			*out++ = symbol_of(4, ROW_BITS + 12 + (rest >> 7), VEC_BITS + 4);
			*out++ = symbol_of(4, ROW_BITS + 12 + (rest >> 3 & 15), VEC_BITS + 5);
			*out++ = symbol_of(3, ROW_BITS + 4 + (rest & 7), VEC_BITS + 6);
		}
		const int ending = row >= ROW_FULL ? 2 : row >= ROW_LAST;
		*out++ = symbol_of(ending < 2 ? 2 : 1, ROW_TAIL + 2 * ending + (row & 1), prefix >> 24);
		added = (int) (out - s) - (at + 1);
		for (int i = 0; i < 16; i += 4)
			wasm_v128_store(out + i, wasm_v128_load(copy + at + 1 + i));
	}
	return added;
}

/* Append the symbols of one block. m0 and m1 are magnitudes, s0 and s1
 * the signs as masks. Returns whether any coefficient is nonzero. */
INLINE unsigned
put_block(uint32_t **out, vec m0, vec m1, vec s0, vec s1, int paired, int type, unsigned context)
{
	const int first = type == 0;
	const vec zero = wasm_i8x16_splat(0), most = SPLAT8(CLASS_EXTRA);
	const vec scan = paired ? KEPT8(ZIGZAG_PAIRED) : KEPT8(ZIGZAG_ROWS);
	const vec bytes = wasm_i8x16_swizzle(wasm_u8x16_narrow_i16x8(m0, m1), scan);
	const vec signs = wasm_i8x16_swizzle(wasm_i8x16_narrow_i16x8(s0, s1), scan);
	const unsigned zeros = wasm_i8x16_bitmask(wasm_i8x16_eq(bytes, zero));
	const unsigned count = 32 - __builtin_clz((zeros ^ 0xffff) << 1 | 1) - 1;
	vec class = wasm_u8x16_min(bytes, most);
	const vec large = wasm_i8x16_eq(class, most);
	const int any_large = wasm_v128_any_true(large);
	if (__builtin_expect(any_large, 0))
		class = large_classes(bytes);
	const vec ending = wasm_v128_load(ending_row[count]);
	const vec row = wasm_i8x16_add(wasm_i8x16_sub(wasm_i8x16_add(class, class), signs), ending);
	/* Without a flag for the end after position 15. */
	vec bits = wasm_i8x16_swizzle(KEPT8(1, 4, 6, 7, 7, 8, 8, 5, 6, 6, 6, 6, 0, 0, 0, 0), class);
	bits = wasm_i8x16_add(bits, wasm_v128_andnot(wasm_i8x16_gt(ending, SPLAT8(ROW_START)), large));
	/* The context is the magnitude before, limited to 2. */
	vec at = wasm_i8x16_shuffle(zero, wasm_u8x16_min(bytes, SPLAT8(2)), 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30);
	at = wasm_i8x16_add(at, wasm_v128_load(vector_base[type]));
	at = wasm_i8x16_add(at, wasm_v128_load(first_context[first][context]));
	uint32_t *s = *out;
	const vec a0 = zip_low8(bits, row), a1 = zip_high8(bits, row);
	const vec b0 = zip_low8(zero, at), b1 = zip_high8(zero, at);
	wasm_v128_store(s + 1 - first, zip_low16(a0, b0));
	wasm_v128_store(s + 5 - first, zip_high16(a0, b0));
	wasm_v128_store(s + 9 - first, zip_low16(a1, b1));
	wasm_v128_store(s + 13 - first, zip_high16(a1, b1));
	const unsigned some = count > 0;
	*s = symbol_of(1, ROW_START + 4 * context + 2 * some, VEC_START + 3 * type);
	*out = s + 1 + count - (some & first);
	if (__builtin_expect(any_large, 0))
		*out += complete_large(s + 1, first, bytes, m0, m1, paired);
	return some;
}

/* Bounds for the symbols of a block, and what the last store may touch. */
enum { BLOCK_SYMBOLS = 1 + 16 * 5, BLOCK_SLACK = 32 };

/* Quantize, emit and dequantize a block of transformed residuals. */
INLINE unsigned
code_block(uint32_t **out, const Matrix *m, vec c[2], int type, unsigned context)
{
	const vec s0 = wasm_i16x8_shr(c[0], 15), s1 = wasm_i16x8_shr(c[1], 15);
	const vec m0 = wasm_i16x8_q15mulr_sat(wasm_i16x8_sub(wasm_i16x8_abs(c[0]), m->dead[0]), m->inverse[0]);
	const vec m1 = wasm_i16x8_q15mulr_sat(wasm_i16x8_sub(wasm_i16x8_abs(c[1]), m->dead[1]), m->inverse[1]);
	c[0] = wasm_i16x8_mul(wasm_i16x8_sub(wasm_v128_xor(m0, s0), s0), m->step[0]);
	c[1] = wasm_i16x8_mul(wasm_i16x8_sub(wasm_v128_xor(m1, s1), s1), m->step[1]);
	return put_block(out, m0, m1, s0, s1, 1, type, context);
}
