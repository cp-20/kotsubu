/* Transforms and quantization of 4x4 blocks. Pixels are kept in column order,
 * see predict.h. The horizontal transform then works on whole vectors. */
#pragma once
#include "inverse.h"
#include "predict.h"
#include "symbols.h"

/* Forward transform with 2 additional fractional bits. The outputs have
 * pairs of rows interleaved: (v0,h0) (v1,h0) (v0,h1) (v1,h1) ... and the
 * same for v2 and v3. The inverse needs exactly these pairs. */
INLINE void
forward_pass(vec a, vec b, vec *even, vec *odd)
{
	/* a = [x0 | x1], b = [x2 | x3] */
	b = swap_halves(b);
	vec sum = wasm_i16x8_add(a, b), diff = wasm_i16x8_sub(a, b);
	sum = pick8(sum, 0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7, 14, 15);
	diff = pick8(diff, 0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7, 14, 15);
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

typedef struct {
	vec step[2], inverse[2], dead[2];
	vec least[2];                /* coefficients of brightness have no level up to these */
	/* For estimates, see cost_of_levels(): the steps with the scale of the coefficients, and what an eighth of a bit costs. */
	vec wide[2], eighth;
	/* For guesses, see guessed_cost(): a coefficient up to this limit costs its square, and a stronger one the bits of its level.
	 * These are an eighth of the price of a usual level, and what each unit of the coefficient adds to it, in all lanes. */
	vec limit[2], price, slope;
} Matrix;

static const uint8_t scans[2][16] = { { ZIGZAG_ROWS }, { ZIGZAG_PAIRED } };

static const uint8_t vector_base[4][16] __attribute__((aligned(16))) = {
#define N(t, n) 3 * (16 * t + n)
#define TYPE(t) { N(t, 0), N(t, 1), N(t, 2), N(t, 3), N(t, 4), N(t, 5), N(t, 6), N(t, 7), \
	N(t, 8), N(t, 9), N(t, 10), N(t, 11), N(t, 12), N(t, 13), N(t, 14), N(t, 15) }
	TYPE(0), TYPE(1), TYPE(2), TYPE(3)
#undef TYPE
#undef N
};
static uint8_t ending_row[17][16];

static void
block_tables(void)
PROMISE(needs(1) writes(whole(ending_row)))
{
	memset(ending_row, 0, sizeof(ending_row));
	for (int count = 1; count <= 16; count++)
		ending_row[count][count - 1] = count == 16 ? ROW_FULL : ROW_LAST;
}

/* The smallest magnitudes of the classes that continue with more bits */
static const uint8_t class_base[16] = { [CLASS_EXTRA] = 7, 11, 19, 35, 67 };

static __attribute__((noinline)) vec
large_classes(vec bytes)
{
	const vec class = wasm_u8x16_min(bytes, SPLAT8(CLASS_EXTRA));
	vec above = wasm_i8x16_add(wasm_u8x16_gt(bytes, SPLAT8(10)), wasm_u8x16_gt(bytes, SPLAT8(18)));
	above = wasm_i8x16_add(above, wasm_u8x16_gt(bytes, SPLAT8(34)));
	above = wasm_i8x16_add(above, wasm_u8x16_gt(bytes, SPLAT8(66)));
	return wasm_i8x16_sub(class, above);
}

/* Bounds for the symbols of a block, and what the last store may touch. */
enum { BLOCK_SYMBOLS = 1 + 16 * 5, BLOCK_SLACK = 32 };

/* Insert the symbols which complete large magnitudes, at most four for each.
 * s is the symbol of the coefficient at position first. Returns how many were
 * added. */
static __attribute__((noinline)) int
complete_large(uint32_t *s, int first, vec bytes, vec m0, vec m1, int paired)
PROMISE(
	needs(first >= 0 && first <= 1 && paired >= 0 && paired <= 1 && object(s, sizeof(uint32_t) * (BLOCK_SYMBOLS - 1 + BLOCK_SLACK)))
	writes(whole(s))
	gives(returned >= 0 && returned <= 4 * 16)
)
{
	uint16_t value[16];
	uint32_t copy[16 + 16];
	wasm_v128_store(value, m0);
	wasm_v128_store(value + 8, m1);
	wasm_v128_store(copy, wasm_v128_load(s));
	wasm_v128_store(copy + 4, wasm_v128_load(s + 4));
	wasm_v128_store(copy + 8, wasm_v128_load(s + 8));
	wasm_v128_store(copy + 12, wasm_v128_load(s + 12));
	int added = 0;
	for (unsigned set = wasm_i8x16_bitmask(wasm_u8x16_ge(bytes, SPLAT8(CLASS_EXTRA))) >> first; set; set &= set - 1)
	LOOP(
		writes(set, added, whole(s))
		keeps(set <= 0xffffu >> first && added >= 0 && added <= 4 * (set ? __builtin_ctz(set) : 16))
		lessens(set)
	)
	{
		const int at = __builtin_ctz(set);
		const uint32_t prefix = copy[at];
		const unsigned row = prefix >> 8 & 255, kind = row >> 1 & 15, class = kind - CLASS_EXTRA;
		const unsigned rest = value[scans[paired][at + first]] - class_base[kind];
		uint32_t *out = s + at + 1 + added;
		if (class < 4) {
			const unsigned bits = 2 + class;
			*out++ = symbol_of(bits, ROW_BITS + (1u << bits) - 4 + rest, VEC_BITS + class);
		}
		else {
			*out++ = symbol_of(4, ROW_BITS + 12 + (rest >> 7), VEC_BITS + 4);
			*out++ = symbol_of(4, ROW_BITS + 12 + (rest >> 3 & 15), VEC_BITS + 5);
			*out++ = symbol_of(3, ROW_BITS + 4 + (rest & 7), VEC_BITS + 6);
		}
		const int ending = row >= ROW_FULL ? 2 : row >= ROW_LAST;
		*out++ = symbol_of(ending < 2 ? 2 : 1, ROW_TAIL + 2 * ending + (row & 1), prefix >> 24);
		added = (int) (out - s) - (at + 1);
		wasm_v128_store(out, wasm_v128_load(copy + at + 1));
		wasm_v128_store(out + 4, wasm_v128_load(copy + at + 5));
		wasm_v128_store(out + 8, wasm_v128_load(copy + at + 9));
		wasm_v128_store(out + 12, wasm_v128_load(copy + at + 13));
	}
	return added;
}

/* The vectors of probabilities for the symbols of a block: the context is the
 * magnitude before, limited to 2. */
INLINE vec
places(vec bytes, int type, unsigned context)
{
	const vec small = wasm_u8x16_min(bytes, SPLAT8(2));
	/* The first position of type 0 is empty. */
	const vec at = type ? wasm_i8x16_shuffle(wasm_i8x16_splat(context), small, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30)
		: wasm_i8x16_shuffle(wasm_i8x16_const_splat(0), wasm_v128_or(small, wasm_i32x4_make(context, 0, 0, 0)),
			15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30);
	return wasm_i8x16_add(at, kept(vector_base[type]));
}

INLINE void
put_symbols(uint32_t *s, vec bits, vec row, vec at)
{
	const vec zero = wasm_i8x16_const_splat(0);
	const vec a0 = zip_low8(bits, row), a1 = zip_high8(bits, row);
	const vec b0 = zip_low8(zero, at), b1 = zip_high8(zero, at);
	wasm_v128_store(s, zip_low16(a0, b0));
	wasm_v128_store(s + 4, zip_high16(a0, b0));
	wasm_v128_store(s + 8, zip_low16(a1, b1));
	wasm_v128_store(s + 12, zip_high16(a1, b1));
}

/* The nearest levels of transformed residuals */
INLINE vec
levels_of(vec c, vec dead, vec inverse)
{
	const vec sign = wasm_i16x8_shr(c, 15);
	return wasm_i16x8_sub(wasm_v128_xor(times(wasm_i16x8_sub(wasm_i16x8_abs(c), dead), inverse), sign), sign);
}

/* The symbols of a block with large magnitudes, from its levels in the order of
 * the scan. Returns their number after the first one. */
static __attribute__((noinline)) int
put_large(uint32_t *s, vec level, vec q0, vec q1, int paired, int type, unsigned context, int count)
{
	const int first = type == 0;
	const vec zero = wasm_i8x16_const_splat(0), bytes = wasm_i8x16_abs(level);
	const vec class = large_classes(bytes), large = wasm_u8x16_ge(bytes, SPLAT8(CLASS_EXTRA));
	const vec ending = wasm_v128_load(ending_row[count]);
	const vec row = wasm_i8x16_add(class, wasm_i8x16_add(wasm_i8x16_sub(class, wasm_i8x16_lt(level, zero)), ending));
	/* Without a flag for the end after position 15. */
	vec bits = pick(KEPT8(1, 4, 6, 7, 7, 8, 8, 5, 6, 6, 6, 6, 0, 0, 0, 0), class);
	bits = wasm_i8x16_add(bits, wasm_v128_andnot(wasm_i8x16_gt(ending, SPLAT8(ROW_START)), large));
	put_symbols(s + 1 - first, bits, row, places(bytes, type, context));
	return count - first + complete_large(s + 1, first, bytes, wasm_i16x8_abs(q0), wasm_i16x8_abs(q1), paired);
}

/* Append the symbols of one block with these levels. Returns whether any of them
 * is nonzero. */
INLINE unsigned
put_block(uint32_t **out, vec q0, vec q1, int paired, int type, unsigned context)
PROMISE(
	needs(paired >= 0 && paired <= 1 && type >= 0 && type < 4 && context <= 2)
	needs(object(out, sizeof(*out)) && object(*out, sizeof(uint32_t) * (BLOCK_SYMBOLS + BLOCK_SLACK)))
	writes(pointer(*out), whole(*out))
	gives(returned <= 1 && within(before(*out), *out, before(*out) + BLOCK_SYMBOLS))
)
{
	const int first = type == 0;
	uint32_t *const s = *out;
	const vec zero = wasm_i8x16_const_splat(0);
	/* Magnitudes above 127 only have to stay large. */
	const vec level = pick(wasm_i8x16_narrow_i16x8(q0, q1), paired ? KEPT8(ZIGZAG_PAIRED) : KEPT8(ZIGZAG_ROWS));
	const unsigned set = wasm_i8x16_bitmask(wasm_i8x16_eq(level, zero)) ^ 0xffff;
	const uint32_t start = symbol_of(1, ROW_START + 4 * context + 2 * (set != 0), VEC_START + 3 * type);
	if (first && !set) {
		*s = start;
		*out = s + 1;
		return 0;
	}
	const int count = 32 - __builtin_clz(set << 1 | 1) - 1;
	const vec bytes = wasm_i8x16_abs(level);
	if (__builtin_expect(wasm_i8x16_bitmask(wasm_u8x16_add_sat(bytes, SPLAT8(128 - CLASS_EXTRA))), 0)) {
		*out = s + 1 + put_large(s, level, q0, q1, paired, type, context, count);
		*s = start;
		return 1;
	}
	const vec ending = wasm_v128_load(ending_row[count]);
	const vec row = wasm_i8x16_add(bytes, wasm_i8x16_add(wasm_i8x16_sub(bytes, wasm_i8x16_lt(level, zero)), ending));
	/* Without a flag for the end after position 15. */
	const vec bits = wasm_i8x16_add(pick(KEPT8(1, 4, 6, 7, 7, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0), bytes), wasm_i8x16_gt(ending, SPLAT8(ROW_START)));
	put_symbols(s + 1 - first, bits, row, places(bytes, type, context));
	*s = start;
	*out = s + 1 + count - (first & (set != 0));
	return set != 0;
}
