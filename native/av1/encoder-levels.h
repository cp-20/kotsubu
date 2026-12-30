/* From levels to symbols, section 5.11.39 of the specification
 *
 * A file has the levels of a transform from the last one to the first one. The
 * probabilities for each of them depend on the next ones in both directions,
 * which come before it. Vectors compute this for all levels at once, in the
 * order in which quantize() stores them. Then they put the results into the
 * order of the file and make the words of 16 levels at a time. */
#pragma once
#include "encoder-quantizer.h"
#include "encoder-symbols.h"

enum {
	MOST_LEVELS = 256,           /* of a transform */
	/* A level with four further symbols and a sign, and an exponential code */
	WORDS_FOR_LEVEL = 6 + 2 * 15,
	WORDS_FOR_TRANSFORM = MOST_LEVELS * WORDS_FOR_LEVEL + 32,
	/* Contexts of a level: for the first one, near to it, and for all others */
	NEAR = 1,
	NOT_FAR = 6,
	FAR = 11,
	BASE_CONTEXTS = 16,
	LINE_CONTEXTS = 15,
	MORE_CONTEXTS = 21,
};

/* Words for transforms of one size, of the brightness or the colors */
typedef struct {
	uint32_t zero, end, half, last, base, more;
	int eighth;                  /* of the levels of a transform */
} Words;

#define WORDS(log, colors, at_end) { \
	WORD(AT_ZERO + 13 * (log - 2), 2), WORD(at_end, 2 * log + 1), WORD(AT_END_BIT + (2 * (log - 2) + colors) * 9, 2), \
	WORD(AT_LAST + (2 * (log - 2) + colors) * 4, 3), WORD(AT_BASE + (2 * (log - 2) + colors) * BASE_CONTEXTS, 4), \
	WORD(AT_MORE + (2 * (log - 2) + colors) * MORE_CONTEXTS, 4), 1 << 2 * log >> 3 }
static const Words words_for[SIZES][2] = {
	{ WORDS(2, 0, AT_END16), WORDS(2, 1, AT_END16 + 1) },
	{ WORDS(3, 0, AT_END64), WORDS(3, 1, AT_END64 + 1) },
	{ WORDS(4, 0, AT_END256), WORDS(4, 1, AT_END256 + 2) },
	{ WORDS(5, 0, AT_END1024), WORDS(5, 1, AT_END1024 + 2) },
};
/* The same for transforms with a cosine in one direction only */
static const Words words_for_lines[2] = {
	{ WORD(AT_ZERO, 2), WORD(AT_END16_LINES, 5), WORD(AT_END_BIT, 2), WORD(AT_LAST, 3), WORD(AT_BASE_LINES, 4), WORD(AT_MORE, 4), 2 },
	{ WORD(AT_ZERO + 13, 2), WORD(AT_END64_LINES, 7), WORD(AT_END_BIT + 2 * 9, 2), WORD(AT_LAST + 2 * 4, 3), WORD(AT_BASE_LINES + LINE_CONTEXTS, 4),
		WORD(AT_MORE + 2 * MORE_CONTEXTS, 4), 8 },
};
#undef WORDS

/* The further symbols of a level above 2, and how many they are */
#define MORE(symbol) (WORD(0, 4) + (symbol) * NEXT_SYMBOL)
#define THREE(...) { __VA_ARGS__ __VA_OPT__(,) MORE(0) }, { __VA_ARGS__ __VA_OPT__(,) MORE(1) }, { __VA_ARGS__ __VA_OPT__(,) MORE(2) }
static const uint32_t more_words[16][4] __attribute__((aligned(16))) = {
	{ 0 }, { 0 }, { 0 }, THREE(), THREE(MORE(3)), THREE(MORE(3), MORE(3)), THREE(MORE(3), MORE(3), MORE(3)),
	{ MORE(3), MORE(3), MORE(3), MORE(3) },
};
#undef THREE
#undef MORE
static const uint8_t more_counts[16] = { 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4 };

/* Where the last level is: how many bits its number has, then the bits after
 * the highest one, at most MOST_BITS */
INLINE uint32_t *
put_end(uint32_t *to, const Words *w, int end, int most_bits)
{
	enum { MOST_BITS = 8 };
	static const uint32_t bit_values[MOST_BITS + 8] __attribute__((aligned(16))) = { 128, 64, 32, 16, 8, 4, 2, 1 };
	const int bits = 31 - __builtin_clz(2 * end - 1), more = bits > 1 ? bits - 2 : 0;
	to[0] = nth(w->end, bits);
	to[1] = nth(in_table(w->half, bits - 2), (end - 1) << 2 >> bits & 1);
	to += 1 + (bits > 1);
	for (int i = 0; i < most_bits; i += 4) {
		const vec values = wasm_v128_load(bit_values + MOST_BITS - more + i);
		const vec ones = wasm_i32x4_eq(wasm_v128_and(wasm_i32x4_splat(end - 1), values), values);
		wasm_v128_store(to + i, wasm_i32x4_add(SPLAT32(BIT_WORD), wasm_v128_and(ones, SPLAT32(NEXT_SYMBOL))));
	}
	return to + more;
}

/* What a level has above 14 */
static uint32_t *
put_exponential(uint32_t *to, unsigned value)
{
	const int length = 32 - __builtin_clz(value);
	for (int i = 1; i < length; i++)
		*to++ = BIT_WORD;
	for (int i = length - 1; i >= 0; i--)
		*to++ = nth(BIT_WORD, value >> i & 1);
	return to;
}

/* The signs of levels with the rest of the large ones between them. `places`
 * are those of a function with `side` levels down. */
STEP uint32_t *
put_large_signs(uint32_t *to, const int16_t *levels, int from, int side, const uint8_t *places, int end)
{
	for (int i = end - 1; i >= 0; i--) {
		const int level = levels[places[i] / side * from + places[i] % side];
		if (level)
			*to++ = nth(BIT_WORD, level < 0);
		if (abs(level) > 14)
			to = put_exponential(to, abs(level) - 14);
	}
	return to;
}

/* The signs of up to 64 levels, from the highest bit on */
INLINE uint32_t *
put_signs(uint32_t *to, uint64_t nonzero, uint64_t negative)
{
	while (nonzero) {
		const int zeros = __builtin_clzll(nonzero);
		negative <<= zeros;
		nonzero <<= zeros;
		*to++ = nth(BIT_WORD, negative >> 63);
		negative <<= 1;
		nonzero <<= 1;
	}
	return to;
}

/* The words for 16 levels, written to two places. A byte has the level up to 3
 * in the lowest bits, 8 times its context, and the sign in the highest one. */
INLINE void
store_levels(uint32_t *to, uint32_t *copy, vec levels, uint32_t base)
{
	const vec twice = wasm_i8x16_add(levels, levels), place = wasm_i16x8_splat(base >> WORD_PLACE);
	const vec least = wasm_v128_andnot(SPLAT8(12), wasm_i8x16_add(twice, twice)), rate = SPLAT8(7);
	const vec a = zip_low8(rate, least), b = zip_high8(rate, least);
	const vec c = wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(twice), place);
	const vec d = wasm_i16x8_add(wasm_u16x8_extend_high_u8x16(twice), place);
	const vec words[4] = { zip_low16(a, c), zip_high16(a, c), zip_low16(b, d), zip_high16(b, d) };
#pragma clang loop unroll(full)
	for (int i = 3; i >= 0; i--) {
		wasm_v128_store(to + 4 * i, words[i]);
		wasm_v128_store(copy + 4 * i, words[i]);
	}
}

/* Bytes of the next lane, or of the second next one, and zeros at the end */
#define NEXT_BYTES(x, zero) wasm_i8x16_shuffle(x, zero, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)
#define SECOND_BYTES(x, zero) wasm_i8x16_shuffle(x, zero, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17)

/* The next ones down, across and in both directions of 16 levels, with `side` of them down */
#define NEXT(x) \
	const vec down = side == 4 ? wasm_u32x4_shr(x[i], 8) : side == 8 ? wasm_u64x2_shr(x[i], 8) : NEXT_BYTES(x[i], zero); \
	const vec across = side == 4 ? wasm_i32x4_shuffle(x[i], zero, 1, 2, 3, 4) : side == 8 ? wasm_i64x2_shuffle(x[i], x[i + 1], 1, 2) : x[i + 1]; \
	const vec both = side == 4 ? wasm_u32x4_shr(across, 8) : side == 8 ? wasm_u64x2_shr(across, 8) : NEXT_BYTES(across, zero)

/* The contexts of 16 levels, from those in `low`, which are at most 3. Two more vectors after them are zero. `lines` says that only
 * the direction down has a cosine. */
INLINE vec
base_context(const vec *low, int i, int side, int lines)
{
	const vec zero = wasm_i8x16_const_splat(0);
	/* The first of the contexts for all levels but the first one, by their distance from it */
#define A NEAR
#define B NOT_FAR
#define C FAR
	static const uint8_t distance4[16] __attribute__((aligned(16))) = { 0, A, B, B, A, B, B, C, B, B, C, C, B, C, C, C };
	static const uint8_t distance8[4][16] __attribute__((aligned(16))) = {
		{ 0, A, B, B, C, C, C, C, A, B, B, C, C, C, C, C }, { B, B, C, C, C, C, C, C, B, C, C, C, C, C, C, C },
		{ C, C, C, C, C, C, C, C, C, C, C, C, C, C, C, C }, { C, C, C, C, C, C, C, C, C, C, C, C, C, C, C, C },
	};
	static const uint8_t distance16[5][16] __attribute__((aligned(16))) = {
		{ 0, A, B, B, C, C, C, C, C, C, C, C, C, C, C, C }, { A, B, B, C, C, C, C, C, C, C, C, C, C, C, C, C },
		{ B, B, C, C, C, C, C, C, C, C, C, C, C, C, C, C }, { B, C, C, C, C, C, C, C, C, C, C, C, C, C, C, C },
		{ C, C, C, C, C, C, C, C, C, C, C, C, C, C, C, C },
	};
#undef A
#undef B
#undef C
	/* For lines, only the place down counts. */
	static const uint8_t lines4[16] __attribute__((aligned(16))) = { 0, 5, 10, 10, 0, 5, 10, 10, 0, 5, 10, 10, 0, 5, 10, 10 };
	static const uint8_t lines8[16] __attribute__((aligned(16))) = { 0, 5, 10, 10, 10, 10, 10, 10, 0, 5, 10, 10, 10, 10, 10, 10 };
	NEXT(low);
	const vec down2 = side == 4 ? wasm_u32x4_shr(low[i], 16) : side == 8 ? wasm_u64x2_shr(low[i], 16) : SECOND_BYTES(low[i], zero);
	const vec across2 = side == 4 ? wasm_i64x2_shuffle(low[i], zero, 1, 2) : side == 8 ? low[i + 1] : low[i + 2];
	const vec down3 = side == 4 ? wasm_u32x4_shr(low[i], 24) : wasm_u64x2_shr(low[i], 24), down4 = side == 4 ? zero : wasm_u64x2_shr(low[i], 32);
	const vec all = wasm_i8x16_add(wasm_i8x16_add(wasm_i8x16_add(down, across), lines ? down3 : both), wasm_i8x16_add(down2, lines ? down4 : across2));
	const vec distance = wasm_v128_load(lines ? side == 4 ? lines4 : lines8 : side == 4 ? distance4 : side == 8 ? distance8[i] : distance16[i < 4 ? i : 4]);
	const vec context = wasm_i8x16_add(wasm_u8x16_min(wasm_u8x16_avgr(all, zero), SPLAT8(4)), distance);
	return i || lines ? context : wasm_v128_and(context, KEPT8(0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1));
}

/* The levels up to number `end`, with `side` of them down in this function and
 * `from` in the source. `sign` is the word for the sign of the first one. `lines` says that only the direction
 * down has a cosine. */
INLINE uint32_t *
put_sized(uint32_t *to, const int16_t *levels, int from, int side, int lines, const Words *w, int end, uint32_t sign, int *sum)
{
	const int count = side * side / 16;
	const vec zero = wasm_i8x16_const_splat(0), three = SPLAT8(3);
#define D 14
	static const uint8_t near4[16] __attribute__((aligned(16))) = { 0, 7, D, D, 7, 7, D, D, D, D, D, D, D, D, D, D };
	static const uint8_t near8[2][16] __attribute__((aligned(16))) = {
		{ 0, 7, D, D, D, D, D, D, 7, 7, D, D, D, D, D, D }, { D, D, D, D, D, D, D, D, D, D, D, D, D, D, D, D },
	};
	static const uint8_t near16[3][16] __attribute__((aligned(16))) = {
		{ 0, 7, D, D, D, D, D, D, D, D, D, D, D, D, D, D }, { 7, 7, D, D, D, D, D, D, D, D, D, D, D, D, D, D },
		{ D, D, D, D, D, D, D, D, D, D, D, D, D, D, D, D },
	};
	/* For lines, only the place down counts. */
	static const uint8_t lines4[16] __attribute__((aligned(16))) = { 0, D, D, D, 7, D, D, D, 7, D, D, D, 7, D, D, D };
	static const uint8_t lines8[2][16] __attribute__((aligned(16))) = {
		{ 0, D, D, D, D, D, D, D, 7, D, D, D, D, D, D, D }, { 7, D, D, D, D, D, D, D, 7, D, D, D, D, D, D, D },
	};
#undef D
	/* Two more vectors are zero. */
	vec sizes[16 + 2], low[16 + 2], symbols[16], more[16], any = zero, sums = zero;
	for (int i = 0; i < count; i++) {
		vec a, b;
		if (side == 4) {
			a = wasm_v128_load64_lane(levels + from, wasm_v128_load64_zero(levels), 1);
			b = wasm_v128_load64_lane(levels + 3 * from, wasm_v128_load64_zero(levels + 2 * from), 1);
		}
		else if (side == 8) {
			a = wasm_v128_load(levels + 2 * i * from);
			b = wasm_v128_load(levels + (2 * i + 1) * from);
		}
		else {
			a = wasm_v128_load(levels + i * from);
			b = wasm_v128_load(levels + i * from + 8);
		}
		const vec both = wasm_i8x16_narrow_i16x8(a, b);
		sizes[i] = wasm_i8x16_abs(both);
		any = wasm_u8x16_max(any, sizes[i]);
		sums = wasm_i16x8_add(sums, wasm_u16x8_extadd_pairwise_u8x16(sizes[i]));
		low[i] = wasm_u8x16_min(sizes[i], three);
		symbols[i] = wasm_v128_or(low[i], wasm_v128_and(both, SPLAT8(-128)));
	}
	sizes[count] = sizes[count + 1] = low[count] = low[count + 1] = zero;
	for (int i = 0; i < count; i++) {
		const vec context = base_context(low, i, side, lines);
		symbols[i] = wasm_v128_or(symbols[i], wasm_i16x8_shl(context, 3));
	}
	const int further = wasm_v128_any_true(wasm_i8x16_eq(wasm_u8x16_min(any, three), three));
	if (further) {
		for (int i = 0; i <= count; i++)
			low[i] = wasm_u8x16_min(sizes[i], SPLAT8(15));
		for (int i = 0; i < count; i++) {
			NEXT(low);
			const vec down2 = side == 4 ? wasm_u32x4_shr(low[i], 16) : wasm_u64x2_shr(low[i], 16);
			const vec half = wasm_u8x16_avgr(wasm_i8x16_add(wasm_i8x16_add(down, across), lines ? down2 : both), zero);
			more[i] = wasm_i8x16_add(wasm_u8x16_min(half, SPLAT8(6)),
				wasm_v128_load(lines ? side == 4 ? lines4 : lines8[i > 0] : side == 4 ? near4 : side == 8 ? near8[i > 0] : near16[i < 2 ? i : 2]));
		}
	}
	*sum = at_most(sum16(sums), 63);

	/* The bytes in the order of the file, and which levels aren't zero or negative there */
	const uint8_t *const places = (lines ? side == 4 ? backwards_lines4 : backwards_lines8 : side == 4 ? backwards4 : side == 8 ? backwards8 : backwards16) +
		side * side - end;
	vec ordered[16 + 1];
	if (side == 16) {
		for (int i = 0; i < end; i++)
			((uint8_t *) ordered)[i] = ((const uint8_t *) symbols)[places[i]];
		wasm_v128_store((uint8_t *) ordered + end, zero);
	}
	uint32_t *const first = to, copy[MOST_LEVELS], *const words = further ? copy : to;
	uint64_t nonzero[4] = { 0 }, negative[4] = { 0 }, large = 0;
	for (int i = 0; i < (side == 4 ? 16 : end); i += 16) {
		vec x;
		if (side == 16)
			x = ordered[i / 16];
		else {
			const vec place = wasm_v128_load(places + i);
			x = wasm_i8x16_swizzle(symbols[0], place);
			if (side == 8) {
				x = wasm_v128_or(x, wasm_i8x16_swizzle(symbols[1], wasm_i8x16_sub(place, SPLAT8(16))));
				x = wasm_v128_or(x, wasm_i8x16_swizzle(symbols[2], wasm_i8x16_sub(place, SPLAT8(32))));
				x = wasm_v128_or(x, wasm_i8x16_swizzle(symbols[3], wasm_i8x16_sub(place, SPLAT8(48))));
			}
		}
		store_levels(to + i, words + i, x, w->base);
		const vec level = wasm_v128_and(x, three);
		const int group = side == 16 ? i / 64 : 0, bit = i % 64;
		nonzero[group] |= (uint64_t) (wasm_i8x16_bitmask(wasm_i8x16_eq(level, zero)) ^ 0xffff) << bit;
		negative[group] |= (uint64_t) wasm_i8x16_bitmask(x) << bit;
		if (side < 16)
			large |= (uint64_t) wasm_i8x16_bitmask(wasm_i8x16_eq(level, three)) << bit;
	}
	to += end;
	if (further) {
		/* All words from the first large level on move. */
		const int start = side < 16 ? __builtin_ctzll(large) : 0;
		to = first + start;
		for (int i = start; i < end; i++) {
			const int at = places[i], level = ((const uint8_t *) low)[at];
			*to++ = copy[i];
			wasm_v128_store(to, wasm_i32x4_add(wasm_v128_load(more_words[level]),
				wasm_i32x4_splat((w->more & -1u << WORD_PLACE) + ((uint32_t) ((const uint8_t *) more)[at] << (WORD_PLACE + 4)))));
			to += more_counts[level];
		}
	}
	const int last = end - 1, size = ((const uint8_t *) sizes)[places[0]];
	*first = nth(in_table(w->last, (last > 0) + (last > w->eighth) + (last > 2 * w->eighth)), (size < 3 ? size : 3) - 1);

	uint32_t *const signs = to;
	if (__builtin_expect(further && wasm_v128_any_true(wasm_u8x16_gt(any, SPLAT8(14))), 0))
		to = put_large_signs(to, levels, from, side, places, end);
	else {
		for (int i = side == 16 ? last / 64 : 0; i >= 0; i--)
			to = put_signs(to, nonzero[i], negative[i]);
	}
	const uint32_t of_first = nth(sign, levels[0] < 0);
	*signs = levels[0] ? of_first : *signs;
	return to;
}

/* The levels of a transform with `from` ones down: the first 10 are in a corner
 * of 4 x 4, and the first 36 in one of 8 x 8. */
STEP uint32_t *
put_few(uint32_t *to, const int16_t *levels, int from, const Words *w, int end, uint32_t sign, int *sum)
{
	return put_sized(put_end(to, w, end, 2), levels, from, 4, 0, w, end, sign, sum);
}

STEP uint32_t *
put_some(uint32_t *to, const int16_t *levels, int from, const Words *w, int end, uint32_t sign, int *sum)
{
	return put_sized(put_end(to, w, end, 4), levels, from, 8, 0, w, end, sign, sum);
}

STEP uint32_t *
put_many(uint32_t *to, const int16_t *levels, const Words *w, int end, uint32_t sign, int *sum)
{
	return put_sized(put_end(to, w, end, 6), levels, 16, 16, 0, w, end, sign, sum);
}

/* Those of a transform with a cosine down only, with a side of 4 or 8 */
STEP uint32_t *
put_lines4(uint32_t *to, const int16_t *levels, const Words *w, int end, uint32_t sign, int *sum)
{
	return put_sized(put_end(to, w, end, 2), levels, 4, 4, 1, w, end, sign, sum);
}

STEP uint32_t *
put_lines8(uint32_t *to, const int16_t *levels, const Words *w, int end, uint32_t sign, int *sum)
{
	return put_sized(put_end(to, w, end, 4), levels, 8, 8, 1, w, end, sign, sum);
}

INLINE uint32_t *
put_levels(uint32_t *to, const int16_t *levels, int log, const Words *w, int end, uint32_t sign, int *sum)
{
	const int side = log < 4 ? 1 << log : 16;
	return side == 4 || end <= 10 ? put_few(to, levels, side, w, end, sign, sum) :
		side == 8 || end <= 36 ? put_some(to, levels, side, w, end, sign, sum) : put_many(to, levels, w, end, sign, sum);
}
