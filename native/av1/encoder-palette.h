/* Blocks with few different colors, sections 5.11.46, 5.11.49 and 5.11.50 of
 * the specification: a list of the colors, and for each pixel which of them it
 * has. Here they always have 8 x 8 pixels. */
#pragma once
#include <string.h>
#include "encoder-quantizer.h"
#include "encoder-symbols.h"

enum {
	MOST_COLORS = 8,
	PIXELS_OF_PALETTE = 64,
	/* The colors of one list with the numbers of its pixels */
	WORDS_FOR_PALETTE = 384,
};

typedef struct {
	int count;                   /* 0 if there are more than MOST_COLORS */
	uint8_t colors[2][MOST_COLORS]; /* of one or two planes, ascending in the first one */
	int first;                   /* the number of the first pixel */
	/* For each pixel: the place of its color among the likely ones, and 8 times
	 * the number of the table for that */
	vec symbols[4];
	vec places[4];               /* the number of the color of each pixel */
	int others;                  /* how many pixels aren't the most likely one */
	int cost;                    /* about, in 1 / 8 bits */
} Palette;

/* The same for 16 x 16 pixels, with a row in each vector */
typedef struct {
	Palette list;                /* the colors and what they cost, without pixels */
	vec symbols[16], places[16];
} LargePalette;

/* The colors which have been used on one side of a block, for each 8 pixels.
 * The next lists refer to them. */
typedef struct {
	uint8_t count, colors[MOST_COLORS];
} KnownColors;

INLINE uint32_t *
put_bits(uint32_t *to, unsigned value, int bits)
{
	for (int i = bits - 1; i >= 0; i--)
		*to++ = nth(BIT_WORD, value >> i & 1);
	return to;
}

/* The symbols of 16 pixels x with these ones around them, for all tables but the one of the edges */
INLINE vec
symbols_of(vec x, vec left, vec above, vec corner, vec *table, vec *other)
{
	const vec one = SPLAT8(1);
	const vec sides = wasm_i8x16_eq(left, above), same_left = wasm_i8x16_eq(left, corner), same_above = wasm_i8x16_eq(above, corner);
	*table = wasm_i8x16_add(wasm_i8x16_add(one, wasm_v128_and(sides, SPLAT8(2))), wasm_v128_and(wasm_v128_or(same_left, same_above), one));
	const vec by_left = wasm_v128_or(sides, same_left), alone = wasm_v128_or(by_left, same_above);
	/* The likely ones in their order. If two sides are the same, there are only two. */
	const vec likely = wasm_v128_bitselect(left, wasm_v128_bitselect(above, wasm_u8x16_min(left, above), same_above), by_left);
	const vec second = wasm_v128_bitselect(corner, wasm_v128_xor(wasm_v128_xor(left, above), likely), sides);
	/* All others follow in the order of their numbers. */
	vec symbol = wasm_i8x16_sub(x, wasm_i8x16_gt(likely, x));
	symbol = wasm_i8x16_sub(symbol, wasm_v128_andnot(wasm_i8x16_gt(second, x), wasm_i8x16_eq(second, likely)));
	symbol = wasm_i8x16_sub(symbol, wasm_v128_andnot(wasm_i8x16_gt(corner, x), alone));
	symbol = wasm_v128_bitselect(SPLAT8(2), symbol, wasm_v128_andnot(wasm_i8x16_eq(x, corner), alone));
	symbol = wasm_v128_bitselect(one, symbol, wasm_i8x16_eq(x, second));
	*other = wasm_i8x16_ne(x, likely);
	return wasm_v128_and(symbol, *other);
}

/* As find_symbols(), for the numbers in `places` */
STEP void
find_large_symbols(LargePalette *p)
{
	const vec first = KEPT8(-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0), zero = wasm_i8x16_const_splat(0);
	vec unlikely = zero;
#define NEXT_PIXEL(x) wasm_i8x16_shuffle(zero, x, 0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30)
	for (int i = 0; i < 16; i++) {
		const vec x = p->places[i], above = i ? p->places[i - 1] : NEXT_PIXEL(x), edge = wasm_v128_and(above, first);
		const vec left = wasm_v128_or(NEXT_PIXEL(x), edge), corner = i ? wasm_v128_or(NEXT_PIXEL(above), edge) : left;
		vec table, other;
		const vec symbol = symbols_of(x, left, above, corner, &table, &other);
		table = wasm_v128_andnot(table, i ? first : wasm_i8x16_const_splat(-1));
		p->symbols[i] = wasm_v128_or(wasm_i16x8_shl(table, 3), symbol);
		if (!i)
			unlikely = wasm_v128_andnot(wasm_i8x16_sub(zero, other), first);
		else
			unlikely = wasm_i8x16_sub(unlikely, other);
	}
#undef NEXT_PIXEL
	p->list.first = wasm_u8x16_extract_lane(p->places[0], 0);
	const int others = p->list.others = sum16(wasm_u16x8_extadd_pairwise_u8x16(unlikely));
	p->list.cost = COST_OF_PALETTE + COST_OF_COLOR * p->list.count + COST_OF_OTHER * others + COST_OF_LIKELY * (256 - others);
}

/* The least of 16 bytes */
INLINE int
least_byte(vec x)
{
	x = wasm_u8x16_min(x, swap_halves(x));
	x = wasm_u8x16_min(x, wasm_u64x2_shr(x, 32));
	x = wasm_u8x16_min(x, wasm_u32x4_shr(x, 16));
	return wasm_u8x16_extract_lane(wasm_u8x16_min(x, wasm_u16x8_shr(x, 8)), 0);
}

/* Where a color stands for several values of a square with sides of 8 or 16, it's the middle of them. But if at least half of its pixels have the darkest or
 * the brightest one of these, like those of a ground, it becomes that. */
STEP void
keep_most_values(Palette *p, const vec *places, const uint8_t *at, int side)
{
	struct {
		int all, darkest, brightest;
		uint8_t from, to;
	} groups[MOST_COLORS] = { 0 };
	for (int i = 0; i < side * side; i++) {
		const int value = at[i / side * PITCH + i % side], n = ((const uint8_t *) places)[i];
		if (!groups[n].all || value < groups[n].from)
			groups[n].from = value, groups[n].darkest = 0;
		if (!groups[n].all || value > groups[n].to)
			groups[n].to = value, groups[n].brightest = 0;
		groups[n].all++;
		groups[n].darkest += value == groups[n].from;
		groups[n].brightest += value == groups[n].to;
	}
	for (int n = 0; n < p->count; n++)
		if (2 * (groups[n].darkest > groups[n].brightest ? groups[n].darkest : groups[n].brightest) >= groups[n].all)
			p->colors[0][n] = groups[n].darkest > groups[n].brightest ? groups[n].from : groups[n].to;
}

/* The colors of 16 x 16 pixels of one plane, as find_palette() */
STEP void
find_large_palette(LargePalette *p, const uint8_t *at, int width)
{
	vec most = wasm_i8x16_const_splat(0), least = SPLAT8(-1);
#pragma clang loop unroll(disable)
	for (int i = 0; i < 16; i++) {
		const vec x = wasm_v128_load(at + i * PITCH);
		least = wasm_u8x16_min(least, x);
		most = wasm_u8x16_max(most, x);
		p->places[i] = wasm_i8x16_const_splat(0);
	}
	p->list.count = 0;
	for (int n = 0; n < MOST_COLORS; n++) {
		const int color = least_byte(least);
		const vec c = bytes_of(at_most(color + width, 255));
		p->list.colors[0][n] = at_most(color + width / 2, 255);
		if (!wasm_v128_any_true(wasm_v128_xor(wasm_u8x16_max(most, c), c))) {
			p->list.count = n + 1;
			find_large_symbols(p);
			return;
		}
		/* Pixels above this color, and 255 instead of the others. They have at least the next number. */
		least = SPLAT8(-1);
#pragma clang loop unroll(disable)
		for (int i = 0; i < 16; i++) {
			const vec x = wasm_v128_load(at + i * PITCH), above = wasm_i8x16_ne(wasm_u8x16_max(x, c), c);
			p->places[i] = wasm_i8x16_sub(p->places[i], above);
			least = wasm_u8x16_min(least, wasm_v128_or(x, wasm_v128_not(above)));
		}
	}
}

/* As fill_palette() */
STEP int
fill_large_palette(const LargePalette *p, uint8_t *at, int write)
{
	const vec colors = wasm_v128_load64_zero(p->list.colors[0]);
	vec sum = wasm_i32x4_const_splat(0);
#pragma clang loop unroll(disable)
	for (int i = 0; i < 16; i++, at += PITCH) {
		const vec x = wasm_v128_load(at), now = wasm_i8x16_swizzle(colors, p->places[i]);
		const vec error = wasm_v128_or(wasm_u8x16_sub_sat(x, now), wasm_u8x16_sub_sat(now, x));
		const vec a = wasm_u16x8_extend_low_u8x16(error), b = wasm_u16x8_extend_high_u8x16(error);
		sum = wasm_i32x4_add(sum, wasm_i32x4_add(wasm_i32x4_dot_i16x8(a, a), wasm_i32x4_dot_i16x8(b, b)));
		if (write)
			wasm_v128_store(at, now);
	}
	return total(sum);
}

/* What each pixel costs depends on the ones above, on the left, and above on
 * the left. Their numbers are the most likely ones. `places` are the numbers of
 * all pixels, with two rows in each vector. */
INLINE void
find_symbols(Palette *p, const vec *places)
{
	const vec first = KEPT8(-1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0);
	vec unlikely = wasm_i8x16_const_splat(0);
	for (int i = 0; i < 4; i++) {
		const vec x = places[i], shifted = wasm_i64x2_shl(x, 8);
		vec above, left, corner;
		if (i) {
			above = wasm_i64x2_shuffle(places[i - 1], x, 1, 2);
			left = wasm_v128_or(shifted, wasm_v128_and(above, first));
			corner = wasm_v128_or(wasm_i64x2_shl(above, 8), wasm_v128_and(above, first));
		}
		else {
			/* The first row only has pixels on the left. */
			above = low_halves(shifted, x);
			left = wasm_v128_or(shifted, wasm_v128_and(above, first));
			corner = wasm_i64x2_shuffle(left, wasm_v128_or(wasm_i64x2_shl(above, 8), wasm_v128_and(above, first)), 0, 3);
		}
		vec table, other;
		const vec symbol = symbols_of(x, left, above, corner, &table, &other);
		/* Pixels at the edges have a table of their own. */
		table = wasm_v128_andnot(table, i ? first : wasm_v128_or(first, wasm_i64x2_const(-1, 0)));
		p->symbols[i] = wasm_v128_or(wasm_i16x8_shl(table, 3), symbol);
		unlikely = wasm_i8x16_sub(unlikely, other);
	}
	p->first = wasm_u8x16_extract_lane(places[0], 0);
	const int others = sum16(wasm_u16x8_extadd_pairwise_u8x16(unlikely));
	p->others = others;
	p->cost = COST_OF_PALETTE + COST_OF_COLOR * p->count + COST_OF_OTHER * others + COST_OF_LIKELY * (PIXELS_OF_PALETTE - others);
}

/* The least that a palette can cost for 8 x 8 pixels: those that differ by more than `width` from the one above and the one
 * on the left have another color. */
INLINE int
least_for_palette(const uint8_t *at, int width)
{
	const vec most = bytes_of(at_most(width, 255)), seven = KEPT8(-1, -1, -1, -1, -1, -1, -1, 0, -1, -1, -1, -1, -1, -1, -1, 0);
	vec changes = wasm_i8x16_const_splat(0);
#define TWO(p) wasm_v128_load64_lane((p) + PITCH, wasm_v128_load64_zero(p), 1)
#define DIFFERS(a, b) wasm_u8x16_gt(wasm_v128_or(wasm_u8x16_sub_sat(a, b), wasm_u8x16_sub_sat(b, a)), most)
	for (int y = 1; y < 8; y += 2) {
		const uint8_t *const row = at + (y < 7 ? y : 6) * PITCH;
		const vec here = TWO(row + 1), both = wasm_v128_and(DIFFERS(here, TWO(row)), DIFFERS(here, TWO(row + 1 - PITCH)));
		/* The last row is alone. */
		changes = wasm_i8x16_sub(changes, wasm_v128_and(both, y < 7 ? seven : wasm_v128_and(seven, wasm_i64x2_const(0, -1))));
	}
#undef TWO
#undef DIFFERS
	return COST_OF_PALETTE + 2 * COST_OF_COLOR + COST_OF_LIKELY * PIXELS_OF_PALETTE + (COST_OF_OTHER - COST_OF_LIKELY) * sum16(wasm_u16x8_extadd_pairwise_u8x16(changes));
}

/* The colors of 8 x 8 pixels of one plane. Each of them stands for all values
 * which are up to `width` larger than the first one. */
STEP void
find_palette(Palette *p, const uint8_t *at, int width)
{
	vec x[4], places[4] = { 0 };
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++)
		x[i] = wasm_v128_load64_lane(at + (2 * i + 1) * PITCH, wasm_v128_load64_zero(at + 2 * i * PITCH), 1);
	const vec most = wasm_u8x16_max(wasm_u8x16_max(x[0], x[1]), wasm_u8x16_max(x[2], x[3]));
	/* All pixels above the last color, and 255 instead of the others */
	vec rest[4] = { x[0], x[1], x[2], x[3] };
	for (int n = 0; n < MOST_COLORS; n++) {
		vec least = wasm_u8x16_min(wasm_u8x16_min(rest[0], rest[1]), wasm_u8x16_min(rest[2], rest[3]));
		least = wasm_u8x16_min(least, swap_halves(least));
		least = wasm_u8x16_min(least, wasm_u64x2_shr(least, 32));
		least = wasm_u8x16_min(least, wasm_u32x4_shr(least, 16));
		const int color = wasm_u8x16_extract_lane(wasm_u8x16_min(least, wasm_u16x8_shr(least, 8)), 0);
		const vec c = bytes_of(at_most(color + width, 255));
		p->colors[0][n] = at_most(color + width / 2, 255);
#pragma clang loop unroll(full)
		for (int i = 0; i < 4; i++) {
			const vec done = wasm_i8x16_eq(wasm_u8x16_max(x[i], c), c);
			rest[i] = wasm_v128_or(x[i], done);
			places[i] = wasm_i8x16_add(places[i], done);
		}
		if (!wasm_v128_any_true(wasm_v128_xor(wasm_u8x16_max(most, c), c))) {
			p->count = n + 1;
#pragma clang loop unroll(full)
			for (int i = 0; i < 4; i++)
				p->places[i] = places[i] = wasm_i8x16_add(places[i], bytes_of(p->count));
			find_symbols(p, places);
			return;
		}
	}
	p->count = 0;
}

/* Replace pixels by the colors of a palette. Returns the sum of the squared errors. */
STEP int
fill_palette(const Palette *p, uint8_t *at, int write)
{
	const vec colors = wasm_v128_load64_zero(p->colors[0]);
	vec sum = wasm_i32x4_const_splat(0);
	for (int i = 0; i < 4; i++, at += 2 * PITCH) {
		const vec x = wasm_v128_load64_lane(at + PITCH, wasm_v128_load64_zero(at), 1), now = wasm_i8x16_swizzle(colors, p->places[i]);
		const vec error = wasm_v128_or(wasm_u8x16_sub_sat(x, now), wasm_u8x16_sub_sat(now, x));
		const vec a = wasm_u16x8_extend_low_u8x16(error), b = wasm_u16x8_extend_high_u8x16(error);
		sum = wasm_i32x4_add(sum, wasm_i32x4_add(wasm_i32x4_dot_i16x8(a, a), wasm_i32x4_dot_i16x8(b, b)));
		if (write) {
			wasm_v128_store64_lane(at, now, 0);
			wasm_v128_store64_lane(at + PITCH, now, 1);
		}
	}
	return total(sum);
}

/* The same for the pairs of colors in two planes */
STEP void
find_pairs(Palette *p, const uint8_t *first, const uint8_t *second)
{
	vec x[8], places[8] = { 0 }, rest[8], most = wasm_i8x16_const_splat(0);
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++) {
		x[i] = rest[i] = zip_low8(wasm_v128_load64_zero(second + i * PITCH), wasm_v128_load64_zero(first + i * PITCH));
		most = wasm_u16x8_max(most, x[i]);
	}
	for (int n = 0; n < MOST_COLORS; n++) {
		vec least = rest[0];
#pragma clang loop unroll(full)
		for (int i = 1; i < 8; i++)
			least = wasm_u16x8_min(least, rest[i]);
		least = wasm_u16x8_min(least, swap_halves(least));
		least = wasm_u16x8_min(least, wasm_u64x2_shr(least, 32));
		const int pair = wasm_u16x8_extract_lane(wasm_u16x8_min(least, wasm_u32x4_shr(least, 16)), 0);
		const vec c = wasm_i16x8_splat((int16_t) pair);
		p->colors[0][n] = pair >> 8;
		p->colors[1][n] = pair;
#pragma clang loop unroll(full)
		for (int i = 0; i < 8; i++) {
			const vec done = wasm_i16x8_eq(wasm_u16x8_max(x[i], c), c);
			rest[i] = wasm_v128_or(x[i], done);
			places[i] = wasm_i16x8_add(places[i], done);
		}
		if (!wasm_v128_any_true(wasm_v128_xor(wasm_u16x8_max(most, c), c))) {
			p->count = n + 1;
			vec both[4];
			for (int i = 0; i < 4; i++)
				both[i] = wasm_i8x16_add(wasm_i8x16_narrow_i16x8(places[2 * i], places[2 * i + 1]), bytes_of(p->count));
			find_symbols(p, both);
			return;
		}
	}
	p->count = 0;
}

/* How many bits numbers below x need */
INLINE int
bits_below(int x)
{
	return x < 2 ? 0 : 32 - __builtin_clz(x - 1);
}

/* The colors of the first plane: which of the known ones, then all others. In
 * pairs a color can follow itself. */
INLINE uint32_t *
put_colors(uint32_t *to, const uint8_t *colors, int count, const KnownColors *above, const KnownColors *left, int pairs)
{
	/* Sets with a bit for each color */
	uint64_t known[4] = { 0 }, mine[4] = { 0 };
	for (int i = 0; i < above->count; i++)
		known[above->colors[i] / 64] |= (uint64_t) 1 << above->colors[i] % 64;
	for (int i = 0; i < left->count; i++)
		known[left->colors[i] / 64] |= (uint64_t) 1 << left->colors[i] % 64;
	uint8_t others[MOST_COLORS];
	int n = 0, largest = 0;
	for (int i = 0; i < count; i++) {
		const int color = colors[i], again = i && color == colors[i - 1];
		mine[color / 64] |= (uint64_t) 1 << color % 64;
		if (again || !(known[color / 64] >> color % 64 & 1)) {
			if (n && color - others[n - 1] > largest)
				largest = color - others[n - 1];
			others[n++] = color;
		}
	}
	for (int i = 0, found = 0; i < 4; i++) {
		for (uint64_t rest = known[i]; rest && found < count; rest &= rest - 1) {
			const int used = mine[i] >> __builtin_ctzll(rest) & 1;
			*to++ = nth(BIT_WORD, used);
			found += used;
		}
	}
	if (n)
		to = put_bits(to, others[0], 8);
	if (n > 1) {
		int bits = bits_below(largest + pairs);
		bits = bits < 5 ? 5 : bits;
		to = put_bits(to, bits - 5, 2);
		for (int i = 1; i < n; i++) {
			to = put_bits(to, others[i] - others[i - 1] - !pairs, bits);
			bits = at_most(bits, bits_below(256 - others[i] - !pairs));
		}
	}
	return to;
}

/* The colors of the second plane, directly or as differences */
INLINE uint32_t *
put_partners(uint32_t *to, const uint8_t *colors, int count)
{
	int largest = 0, others = 0;
	for (int i = 1; i < count; i++) {
		const int difference = abs((int8_t) (colors[i] - colors[i - 1]));
		largest = difference > largest ? difference : largest;
		others += difference > 0;
	}
	int bits = bits_below(largest + 1);
	bits = bits < 4 ? 4 : bits;
	const int shorter = bits < 8 && 2 + bits * (count - 1) + others < 8 * (count - 1);
	*to++ = nth(BIT_WORD, shorter);
	if (!shorter) {
		for (int i = 0; i < count; i++)
			to = put_bits(to, colors[i], 8);
		return to;
	}
	to = put_bits(put_bits(to, bits - 4, 2), colors[0], 8);
	for (int i = 1; i < count; i++) {
		const int difference = (int8_t) (colors[i] - colors[i - 1]);
		to = put_bits(to, abs(difference), bits);
		if (difference)
			*to++ = nth(BIT_WORD, difference < 0);
	}
	return to;
}

/* The list of colors of a block, after the symbol which says that it has one */
STEP uint32_t *
put_palette(uint32_t *to, const Palette *p, int colors, int log, const KnownColors *above, const KnownColors *left)
{
	to = put(to, AT_PALETTE_SIZE + 2 * colors + log - 3, p->count - 2, 7);
	to = put_colors(to, p->colors[0], p->count, above, left, colors);
	return colors ? put_partners(to, p->colors[1], p->count) : to;
}

/* What is the same in all words for pixels that have one of n colors */
typedef struct {
	vec place, rate, most, wide;
} PlaceWords;

INLINE PlaceWords
words_for_places(int n, int colors)
{
	static const uint8_t tables[MOST_COLORS + 1][2] = {
		[2] = { AT_INDEX2 - AT_INDEX2, 5 }, [3] = { AT_INDEX3 - AT_INDEX2, 5 }, [4] = { AT_INDEX4 - AT_INDEX2, 5 }, [5] = { AT_INDEX5 - AT_INDEX2, 5 },
		[6] = { AT_INDEX6 - AT_INDEX2, 5 }, [7] = { AT_INDEX7 - AT_INDEX2, 5 }, [8] = { AT_INDEX8 - AT_INDEX2, 10 },
	};
	const uint32_t base = WORD(AT_INDEX2 + tables[n][0] + (colors ? tables[n][1] : 0), n);
	return (PlaceWords) { .place = wasm_i16x8_splat(base >> WORD_PLACE), .rate = bytes_of(base), .most = bytes_of(base >> WORD_LEAST), .wide = bytes_of(n == 8 ? 7 << 4 : 0) };
}

/* The words for 16 pixels with these symbols and tables */
INLINE void
put_words_for_places(uint32_t *to, vec x, const PlaceWords *w)
{
	const vec twice = wasm_i8x16_add(x, x), least = wasm_i8x16_sub(w->most, wasm_v128_and(wasm_i8x16_add(twice, twice), SPLAT8(7 << 2)));
	const vec offset = wasm_i8x16_add(twice, wasm_v128_and(twice, w->wide));
	const vec a = zip_low8(w->rate, least), b = zip_high8(w->rate, least);
	const vec c = wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(offset), w->place), d = wasm_i16x8_add(wasm_u16x8_extend_high_u8x16(offset), w->place);
	wasm_v128_store(to + 12, zip_high16(b, d));
	wasm_v128_store(to + 8, zip_low16(b, d));
	wasm_v128_store(to + 4, zip_high16(a, c));
	wasm_v128_store(to, zip_low16(a, c));
}

/* The first pixel has a code of its own, where the last numbers take one bit more. */
INLINE uint32_t *
put_first_place(uint32_t *to, int first, int n)
{
	const int bits = bits_below(n), rest = (1 << bits) - n;
	return first < rest ? put_bits(to, first, bits - 1) : put_bits(to, first + rest, bits);
}

/* Which of n colors each pixel has: the number of the first one, and `count` symbols with their tables for all others in their order */
STEP uint32_t *
put_places(uint32_t *to, const uint8_t *symbols, int count, int n, int first, int colors)
{
	const PlaceWords words = words_for_places(n, colors);
	to = put_first_place(to, first, n);
	for (int i = 0; i < count; i += 16)
		put_words_for_places(to + i, wasm_v128_load(symbols + i), &words);
	return to + count;
}

/* Which color each pixel has: along diagonals, from their upper right end. `large` is the palette of 16 x 16 pixels, or NULL. */
STEP uint32_t *
put_pixels(uint32_t *to, const Palette *p, int colors, const LargePalette *large)
{
	const PlaceWords words = words_for_places(p->count, colors);
	to = put_first_place(to, p->first, p->count);
	const int count = large ? 256 : PIXELS_OF_PALETTE;
	uint8_t all[256];
	all[255] = 0;
	for (int sum = 1, i = 0; large && sum < 31; sum++)
#pragma clang loop unroll(disable)
		for (int x = at_most(sum, 15); x >= 0 && sum - x < 16; x--)
			all[i++] = ((const uint8_t *) large->symbols)[16 * (sum - x) + x];
	for (int i = 0; i < count - 1; i += 16) {
		vec x;
		if (large)
			x = wasm_v128_load(all + i);
		else {
			const vec order = wasm_v128_load(diagonals8 + i);
			x = wasm_i8x16_swizzle(p->symbols[0], order);
			x = wasm_v128_or(x, wasm_i8x16_swizzle(p->symbols[1], wasm_i8x16_sub(order, SPLAT8(16))));
			x = wasm_v128_or(x, wasm_i8x16_swizzle(p->symbols[2], wasm_i8x16_sub(order, SPLAT8(32))));
			x = wasm_v128_or(x, wasm_i8x16_swizzle(p->symbols[3], wasm_i8x16_sub(order, SPLAT8(48))));
		}
		put_words_for_places(to + i, x, &words);
	}
	return to + count - 1;
}
