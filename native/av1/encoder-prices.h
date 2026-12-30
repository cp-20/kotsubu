/* What transforms cost in a file, with the probabilities of now
 *
 * All levels of a transform get their prices at once, as bytes in 1 / 8 bits. What a level costs only depends on its context, and
 * what its error is worth only on how far the wave is from it. So these numbers come from tables of 16 bytes. */
#pragma once
#include "encoder-levels.h"

/* Prices of the levels of transforms that have the same probabilities */
typedef struct {
	vec levels[4];               /* those of 0, 1, 2 and more, by the context */
	vec more;                    /* the sign and all further symbols, by the level */
	vec last;                    /* the last one if it is 1, 2 or more, for each of its four contexts */
	uint8_t ends[8];             /* how many levels there are, by the bits of that number */
	uint8_t none, some;          /* whether there are any */
} Prices;

/* 1 / 8 bits for 4 probabilities, each in 1 / 32768. The bits of a float are about its logarithm. */
INLINE vec
prices_of(vec probabilities)
{
	const vec logs = wasm_f32x4_convert_i32x4(wasm_v128_or(probabilities, wasm_i32x4_const_splat(1)));
	return wasm_i32x4_sub(wasm_i32x4_const_splat(8 * (127 + 15)), wasm_u32x4_shr(wasm_i32x4_add(logs, wasm_i32x4_const_splat(3 << 17)), 20));
}

INLINE int
price_in(const uint16_t *tables, int at, int symbol, int count)
{
	const uint16_t *const t = tables + 8 * at;
	return wasm_i32x4_extract_lane(prices_of(wasm_i32x4_splat((symbol ? t[symbol] : 32768) - (symbol < count - 1 ? t[symbol + 1] : 0))), 0);
}

/* Prices of all 4 symbols in 16 tables, which follow each other. to[i] has those of symbol i. */
INLINE void
prices_of_four(vec to[4], const uint16_t *tables)
{
	vec rows[4];
#pragma clang loop unroll_count(1)
	for (int i = 0; i < 4; i++) {
		vec four[4];
#pragma clang loop unroll(full)
		for (int k = 0; k < 4; k++) {
			/* Number i is the probability of all symbols from i on. */
			const vec all = wasm_i32x4_replace_lane(wasm_u32x4_load16x4(tables + 8 * (4 * i + k)), 0, 32768);
			four[k] = prices_of(wasm_i32x4_sub(all, wasm_i32x4_shuffle(all, wasm_i32x4_const_splat(0), 1, 2, 3, 4)));
		}
		const vec bytes = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(four[0], four[1]), wasm_i16x8_narrow_i32x4(four[2], four[3]));
		rows[i] = pick8(bytes, 0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
	}
	const vec a = zip_low32(rows[0], rows[1]), b = zip_high32(rows[0], rows[1]), c = zip_low32(rows[2], rows[3]), d = zip_high32(rows[2], rows[3]);
	to[0] = low_halves(a, c), to[1] = high_halves(a, c), to[2] = low_halves(b, d), to[3] = high_halves(b, d);
}

STEP void
prepare_prices(Prices *p, const uint16_t *tables, int log, int lines)
{
	const int at_end = lines ? log == 2 ? AT_END16_LINES : AT_END64_LINES : log == 2 ? AT_END16 : AT_END64;
	const int at_last = AT_LAST + 2 * (log - 2) * 4, at_none = AT_ZERO + 13 * (log - 2) + (log == 2 ? 3 : 0);
	/* Lines have 15 contexts. What comes after them isn't used. */
	prices_of_four(p->levels, tables + 8 * (lines ? AT_BASE_LINES + (log - 2) * LINE_CONTEXTS : AT_BASE + 2 * (log - 2) * BASE_CONTEXTS));
	for (int level = 0; level < 16; level++) {
		/* Levels like this are around a large one. */
		const int at = AT_MORE + 2 * (log - 2) * MORE_CONTEXTS + 14 + at_most((level + 1) / 2, 6);
		int sum = level > 14 ? 3 * 8 : level ? 8 : 0;
		for (int rest = level - 3, i = 0; rest >= 0 && i < 4; rest -= 3, i++)
			sum += price_in(tables, at, at_most(rest, 3), 4);
		((uint8_t *) &p->more)[level] = at_most(sum, 255);
		((uint8_t *) &p->last)[level] = level & 3 ? price_in(tables, at_last + level / 4, (level & 3) - 1, 3) : 0;
	}
	for (int bits = 0; bits <= 2 * log; bits++)
		p->ends[bits] = price_in(tables, at_end, bits, 2 * log + 1) + (bits > 1 ? 8 * (bits - 1) : 0);
	p->none = price_in(tables, at_none, 1, 2);
	p->some = price_in(tables, at_none, 0, 2);
}

/* The prices for sides of 4 and 8: with sines, cosines or none of them, and for lines */
typedef struct {
	Prices of[2][2];
	int ready;                   /* a bit for the first ones, and one for lines */
} PriceList;

/* Prepare what isn't ready. `lines` is 1 if all are needed. */
INLINE void
prepare_price_list(PriceList *l, const uint16_t *tables, int lines)
{
	for (int i = 0; i <= lines; i++) {
		if (l->ready >> i & 1)
			continue;
		prepare_prices(&l->of[0][i], tables, 2, i);
		prepare_prices(&l->of[1][i], tables, 3, i);
		l->ready |= 1 << i;
	}
}

/* The number of the last level that isn't zero, from the places of all others */
INLINE int
largest_byte(vec x)
{
	x = wasm_u8x16_max(x, swap_halves(x));
	x = wasm_u8x16_max(x, wasm_u64x2_shr(x, 32));
	x = wasm_u8x16_max(x, wasm_u32x4_shr(x, 16));
	return wasm_u8x16_extract_lane(wasm_u8x16_max(x, wasm_u16x8_shr(x, 8)), 0);
}

/* What a transform with a side of 2^log costs if its waves are x eighths of their steps: its levels, and the squares of all errors */
INLINE int
price(const vec *x, const Prices *p, int log, int lines)
{
	/* The error in 1 / 8 steps is 3 less than the place here. Its square is worth this many 1 / 8 bits. */
	const vec errors = KEPT8(PRICE_OF_ERROR(-3), PRICE_OF_ERROR(-2), PRICE_OF_ERROR(-1), 0, PRICE_OF_ERROR(1), PRICE_OF_ERROR(2), PRICE_OF_ERROR(3),
		PRICE_OF_ERROR(4), 0, 0, 0, 0, 0, 0, 0, 0);
	const int side = 1 << log, count = side * side / 16;
	const vec zero = wasm_i8x16_const_splat(0), three = SPLAT8(3);
	const vec *const places = (const vec *) numbers[log - 2][lines];
	vec sizes[4], low[4 + 2], sum = zero, end = zero;
#pragma clang loop unroll(full)
	for (int i = 0; i < count; i++) {
		const vec y = wasm_u8x16_add_sat(x[i], three);
		sizes[i] = wasm_v128_and(wasm_u16x8_shr(y, 3), SPLAT8(31));
		low[i] = wasm_u8x16_min(sizes[i], three);
		sum = wasm_i16x8_add(sum, pairs_of(pick(errors, wasm_v128_and(y, SPLAT8(7)))));
		end = wasm_u8x16_max(end, wasm_v128_andnot(places[i], wasm_i8x16_eq(sizes[i], zero)));
	}
	const int last = largest_byte(end);
	if (!last)
		return sum16(sum) + p->none;
	low[count] = low[count + 1] = zero;
	end = wasm_i8x16_splat(last);
	const vec context_of_last = wasm_i8x16_splat(4 * ((last > 1) + (last > side * side / 8 + 1) + (last > side * side / 4 + 1)));
#pragma clang loop unroll(full)
	for (int i = 0; i < count; i++) {
		const vec context = base_context(low, i, side, lines), size = low[i];
		const vec few = wasm_v128_bitselect(pick(p->levels[0], context), pick(p->levels[1], context), wasm_i8x16_eq(size, zero));
		const vec many = wasm_v128_bitselect(pick(p->levels[2], context), pick(p->levels[3], context), wasm_i8x16_lt(size, three));
		const vec usual = wasm_v128_bitselect(few, many, wasm_i8x16_lt(size, SPLAT8(2)));
		const vec first = wasm_v128_bitselect(pick(p->last, wasm_i8x16_add(size, context_of_last)), usual, wasm_i8x16_eq(places[i], end));
		const vec all = wasm_u8x16_add_sat(first, pick(p->more, wasm_u8x16_min(sizes[i], SPLAT8(15))));
		sum = wasm_i16x8_add(sum, pairs_of(wasm_v128_and(all, wasm_u8x16_le(places[i], end))));
	}
	return sum16(sum) + p->some + p->ends[31 - __builtin_clz(2 * last - 1)];
}

STEP int
price4(vec x, const Prices *p, int lines)
{
	return lines ? price(&x, p, 2, 1) : price(&x, p, 2, 0);
}

STEP int
price8(const vec *x, const Prices *p, int lines)
{
	return lines ? price(x, p, 3, 1) : price(x, p, 3, 0);
}
