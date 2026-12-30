/* Reads the symbols of a tile, section 8.2 of the specification. All odds are
 * inverse numbers, see odds.h. */
#pragma once
#include "../bytes.h"
#include "../simd.h"
#include "odds.h"

typedef struct {
	/* At least 8 bytes. After its end, there are zeros, so `at` can be there. */
	const uint8_t *data;
	uint32_t at, size;
	/* The next bits, but inverted. The first 16 are a number below the range. */
	uint64_t window;
	uint32_t range;
	/* How many bits are known after the first 16 */
	int left;
	/* Do the odds follow what is read? */
	int adapts;
} Symbols;

/* 48 more bits. All bits of the window after the known ones are 0. */
INLINE void
refill(Symbols *s)
{
	const uint32_t last = s->size - 8, at = s->at < last ? s->at : last, over = s->at - at < 8 ? s->at - at : 8;
	/* The bytes in the opposite order, without the first ones that were read before */
	const vec bytes = wasm_i8x16_shuffle(wasm_v128_load64_zero(s->data + at), wasm_i64x2_const(0, 0), 7, 6, 5, 4, 3, 2, 1, 0, 8, 8, 8, 8, 8, 8, 8, 8);
	const uint64_t next = (uint64_t) wasm_i64x2_extract_lane(bytes, 0) << 4 * over << 4 * over;
	s->window |= (~next >> 16) << -s->left;
	s->left += 48;
	s->at += 6;
}

INLINE void
start_symbols(Symbols *s, int adapts)
{
	s->at = 0;
	s->window = 0;
	s->range = 1 << 15;
	/* The first bit of the window is always 0. */
	s->left = -15;
	s->adapts = adapts;
	refill(s);
}

/* How many bits belong to the symbols until now, and the one that ends them */
static inline uint32_t
end_of_symbols(const Symbols *s)
{
	return 8 * s->at - s->left - 14;
}

/* Take the part of the range from low to high. */
INLINE void
take(Symbols *s, uint32_t low, uint32_t high)
{
	const int bits = __builtin_clz(high - low) - 16;
	s->window = (s->window - ((uint64_t) low << 48)) << bits;
	s->range = (high - low) << bits;
	s->left -= bits;
	if (s->left < 0)
		refill(s);
}

/* With each symbol, all of its odds come closer to a target: 32768 for values
 * below it, and 0 for the others. The distance is divided by a power of two and
 * rounded down, so the second target is a little above 0. How often the odds
 * were used is one more number, whose target is so far away that it grows by 1.
 * These are the targets for up to 4 values: for 3 or 4 of them, by how often
 * they were used (16 times are 1), and by the symbol. */
static const uint16_t targets4[2][3][4][4] = {
	{
		{ { 15, 15, 15, 31 }, { 32768, 15, 15, 31 }, { 32768, 32768, 15, 31 } },
		{ { 31, 31, 31, 63 }, { 32768, 31, 31, 63 }, { 32768, 32768, 31, 63 } },
		{ { 63, 63, 63, 63 }, { 32768, 63, 63, 63 }, { 32768, 32768, 63, 63 } },
	}, {
		{ { 31, 31, 31, 63 }, { 32768, 31, 31, 63 }, { 32768, 32768, 31, 63 }, { 32768, 32768, 32768, 63 } },
		{ { 63, 63, 63, 127 }, { 32768, 63, 63, 127 }, { 32768, 32768, 63, 127 }, { 32768, 32768, 32768, 127 } },
		{ { 127, 127, 127, 127 }, { 32768, 127, 127, 127 }, { 32768, 32768, 127, 127 }, { 32768, 32768, 32768, 127 } },
	}
};

/* A symbol with 3 or 4 values. There is no branch that depends on it, because it
 * can't be predicted. */
INLINE int
read_few(Symbols *s, uint16_t *odds, int n)
{
	uint64_t all;
	__builtin_memcpy(&all, odds, 8);
	const uint32_t part = s->range >> 8, value = s->window >> 48;
	/* The first and the third product don't touch each other. */
	const uint64_t outer = (all >> 6 & 0x1ff000001ff) * part;
	const uint32_t a = ((uint32_t) outer >> 1) + 4 * (n - 1), b = ((uint32_t) (all >> 22 & 0x1ff) * part >> 1) + 4 * (n - 2);
	const uint32_t c = (uint32_t) (outer >> 33) + 4 * (n - 3);
	const int symbol = (value < a) + (value < b) + (value < c);
	const uint32_t low = value < b ? (value < c ? 0 : c) : (value < a ? b : a);
	const uint32_t high = value < b ? (value < c ? c : b) : (value < a ? a : s->range);
	take(s, low, high);
	if (s->adapts) {
		const uint32_t used = all >> 52;
		const vec before = wasm_v128_load64_zero(odds), target = wasm_v128_load64_zero(targets4[n == 4][used][symbol]);
		wasm_v128_store64_lane(odds, wasm_i16x8_add(before, wasm_i16x8_shr(wasm_i16x8_sub(target, before), used + (n == 4 ? 5 : 4))), 0);
	}
	return symbol;
}

/* Yes or no, and these odds stay the same. */
INLINE int
pick_flag(Symbols *s, uint32_t odds)
{
	const uint32_t value = s->window >> 48, middle = ((odds >> 6) * (s->range >> 8) >> 1) + 4;
	const int flag = value < middle;
	take(s, flag ? 0 : middle, flag ? middle : s->range);
	return flag;
}

INLINE int
read_flag(Symbols *s, uint16_t *odds)
{
	uint32_t all;
	__builtin_memcpy(&all, odds, 4);
	const int flag = pick_flag(s, all & 0xffff);
	if (s->adapts) {
		const uint32_t used = all >> 16, rate = 4 + (used >> 4), now = all & 0xffff;
		const int target = flag ? 32768 : (1 << rate) - 1;
		all = (now + ((target - (int) now) >> rate)) | (used + 1 - (used >> 5)) << 16;
		__builtin_memcpy(odds, &all, 4);
	}
	return flag;
}

/* The same targets for tables with more places, except the first one. The
 * colors of palettes can also have 2 or 3 values there. */
static const uint16_t targets8[2][3][8] = {
	{
		{ 15, 15, 15, 15, 15, 15, 15, 31 }, { 31, 31, 31, 31, 31, 31, 31, 63 }, { 63, 63, 63, 63, 63, 63, 63, 63 }
	}, {
		{ 31, 31, 31, 31, 31, 31, 31, 63 }, { 63, 63, 63, 63, 63, 63, 63, 127 }, { 127, 127, 127, 127, 127, 127, 127, 127 }
	}
};
/* What each value adds to its part of the range: from 16 - n on for n values */
static const uint16_t least_parts[32] = { 60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4 };

/* odds >> 6 times part, divided by 2: a product with up to 17 bits */
INLINE vec
parts_of(vec odds, vec part, vec least)
{
	const vec last_bit = wasm_i16x8_shr(wasm_i16x8_shl(odds, 9), 15);
	const vec all = wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_shr(odds, 7), part), wasm_v128_and(last_bit, wasm_u16x8_shr(part, 1)));
	return wasm_i16x8_add(all, least);
}

INLINE vec
follow(vec odds, vec behind, vec last, int rate)
{
	const vec target = wasm_v128_bitselect(last, wasm_i16x8_const_splat(-32768), behind);
	return wasm_i16x8_add(odds, wasm_i16x8_shr(wasm_i16x8_sub(target, odds), rate));
}

/* A symbol whose odds take 8 places */
static int
read_some(Symbols *s, uint16_t *odds, int n)
{
	const vec all = wasm_v128_load(odds), value = wasm_i16x8_splat(s->window >> 48);
	const vec parts = parts_of(all, wasm_i16x8_splat(s->range >> 8), wasm_v128_load(least_parts + 16 - n));
	const vec behind = wasm_u16x8_le(parts, value);
	const int symbol = __builtin_ctz(wasm_i16x8_bitmask(behind));
	uint16_t borders[10];
	borders[1] = s->range;
	wasm_v128_store(borders + 2, parts);
	take(s, borders[symbol + 2], borders[symbol + 1]);
	if (s->adapts) {
		const int used = odds[7] >> 4;
		wasm_v128_store(odds, follow(all, behind, wasm_v128_load(targets8[n > 3][used]), (n > 3 ? 5 : 4) + used));
	}
	return symbol;
}

/* and with up to 16 */
static int
read_many(Symbols *s, uint16_t *odds, int n)
{
	const vec first = wasm_v128_load(odds), second = wasm_v128_load(odds + 8), value = wasm_i16x8_splat(s->window >> 48);
	const vec part = wasm_i16x8_splat(s->range >> 8);
	const vec parts = parts_of(first, part, wasm_v128_load(least_parts + 16 - n)), more = parts_of(second, part, wasm_v128_load(least_parts + 24 - n));
	const vec behind = wasm_u16x8_le(parts, value), behind_too = wasm_u16x8_le(more, value);
	const int symbol = __builtin_ctz(wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(behind, behind_too)));
	uint16_t borders[18];
	borders[1] = s->range;
	wasm_v128_store(borders + 2, parts);
	wasm_v128_store(borders + 10, more);
	take(s, borders[symbol + 2], borders[symbol + 1]);
	if (s->adapts) {
		const int used = odds[15] >> 4;
		const vec last = wasm_v128_load(targets8[1][used]);
		wasm_v128_store(odds, follow(first, behind, wasm_i16x8_shuffle(last, last, 0, 1, 2, 3, 4, 5, 6, 6), 5 + used));
		wasm_v128_store(odds + 8, follow(second, behind_too, last, 5 + used));
	}
	return symbol;
}

/* A symbol with n values whose odds take this many places */
INLINE int
read_symbol(Symbols *s, uint16_t *odds, int places, int n)
{
	return places == 2 ? read_flag(s, odds) : places == 4 ? read_few(s, odds, n) : places == 8 ? read_some(s, odds, n) : read_many(s, odds, n);
}

#define SYMBOL(s, odds) read_symbol(s, odds, sizeof(odds) / 2, sizeof(odds) / 2)

/* A bit that is 0 or 1 equally often */
INLINE int
read_bit(Symbols *s)
{
	const uint32_t low = (s->range >> 8 << 7) + 4;
	const int bit = (s->window >> 48) < low;
	take(s, bit ? 0 : low, bit ? low : s->range);
	return bit;
}

INLINE int
read_bits(Symbols *s, int n)
{
	int value = 0;
	for (int i = 0; i < n; i++)
		value = value * 2 + read_bit(s);
	return value;
}

/* A number below n, with fewer bits for the first ones */
INLINE int
read_uniform(Symbols *s, int n)
{
	const int bits = 32 - __builtin_clz(n), few = (1 << bits) - n;
	const int value = read_bits(s, bits - 1);
	return value < few ? value : value * 2 - few + read_bit(s);
}
