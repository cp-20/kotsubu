/* Symbols of AV1 and their range coder, section 8.2 of the specification.
 *
 * A symbol is a number below n with probabilities from a table, which adapts
 * to each symbol that was coded with it. The encoder first writes down the
 * symbols of a block as 32-bit words. So the contexts that choose the tables
 * can be computed with vectors, and one tight loop codes many symbols.
 *
 * The first lane of a table counts its symbols. The next lanes have the
 * probabilities, in 1 / 32768, that a symbol is more than 0, 1 and so on. They
 * end with a zero, and there is one more table for 8 to 15 of them. */
#pragma once
#include <string.h>
#include "../contracts.h"
#include "../simd.h"
#include "encoder-tables.h"

enum {
	/* The bytes of a word: how fast the table adapts in the end, as a shift, with
	 * WORD_LONG for tables with two vectors, then 4 * (n - 1 - symbol), and in the
	 * upper half the place of the number in lane `symbol` */
	WORD_LONG = 1 << 7,
	WORD_LEAST = 8,
	WORD_PLACE = 16,
	/* The table for bits which are 0 or 1 with the same probability. A shift
	 * by 15 leaves it as it is. */
	AT_BIT = 0,
	BIT_RATE = 15,
	/* Counters start here and stop at 0. A table adapts four times as fast as in
	 * the end for its first 16 symbols, and twice as fast for the next 16. */
	COUNTER = 47,
	/* Bytes that a symbol can add to the output at most, with some more for the
	 * end and for storing whole vectors */
	SYMBOL_BYTES = 2,
	CODER_SPARE = 32,
};

/* What a word changes by if its symbol is one larger */
#define NEXT_SYMBOL ((2 << WORD_PLACE) - (4 << WORD_LEAST))

/* The word for symbol 0 of n, in the table at a vector */
#define WORD(at, n) ((uint32_t) (16 * (at)) << WORD_PLACE | (4 * ((n) - 1)) << WORD_LEAST | ((n) > 7 ? WORD_LONG : 0) | ((n) < 4 ? 6 : 7))
#define BIT_WORD ((4 << WORD_LEAST) | BIT_RATE)

INLINE uint32_t
nth(uint32_t word, unsigned symbol)
{
	return word + symbol * NEXT_SYMBOL;
}

/* The same symbol in a later table, for up to 7 symbols */
INLINE uint32_t
in_table(uint32_t word, unsigned number)
{
	return word + (number << (WORD_PLACE + 4));
}

INLINE uint32_t *
put(uint32_t *to, unsigned at, unsigned symbol, unsigned n)
{
	*to = nth(WORD(at, n), symbol);
	return to + 1;
}

/* The code value has `pending` bits, at least 15, which aren't written yet. The
 * bit above them is a carry into the last byte. */
typedef struct {
	uint64_t low;
	unsigned pending;
	unsigned range;
} Coder;

static Coder
coder_start(void)
{
	return (Coder) { .pending = 15, .range = 1 << 15 };
}

/* The tables at the start of a picture */
STEP void
fill_tables(uint16_t *tables, int quantizer)
{
	const uint16_t *const sets[2] = {
		mode_probabilities,
		level_probabilities[quantizer <= 20 ? 0 : quantizer <= 60 ? 1 : quantizer <= 120 ? 2 : 3]
	};
	memset(tables, 0, PROBABILITY_VECTORS * 16);
	tables[8 * AT_BIT + 1] = 1 << 14;
	uint16_t *to = tables + 8 * AT_SPLIT8;
	const uint16_t *from = sets[0];
	for (int i = 0; i < GROUPS; i++) {
		if (i == MODE_GROUPS)
			from = sets[1];
		const int n = probability_groups[i].symbols;
		const int size = n < 8 ? 8 : (n + 16) & ~15;
		if (n > 7)
			to += (to - tables) & 8;
		for (int j = probability_groups[i].tables; j > 0; j--) {
			to[0] = COUNTER;
			for (int k = 1; k < n; k++)
				to[k] = 32768 - *from++;
			to += size;
		}
	}
}

/* and at the start of a later frame, which goes on with those of the last one */
STEP void
start_counters(uint16_t *tables)
{
	uint16_t *to = tables + 8 * AT_SPLIT8;
	for (int i = 0; i < GROUPS; i++) {
		const int n = probability_groups[i].symbols, size = n < 8 ? 8 : (n + 16) & ~15;
		if (n > 7)
			to += (to - tables) & 8;
		for (int j = probability_groups[i].tables; j > 0; j--, to += size)
			to[0] = COUNTER;
	}
}

/* A table after a symbol: numbers move closer to 32768 before it, and closer to
 * 0 from there on, which is -1 in `rest`. The `goal` of the counter stays so
 * close above it that it doesn't move. */
INLINE vec
adapted(vec table, vec rest, vec goal, int rate)
{
	return wasm_i16x8_sub(wasm_i16x8_add(table, wasm_i16x8_shr(wasm_i16x8_sub(wasm_u16x8_avgr(rest, goal), table), rate)), rest);
}

/* Add one to a number of which `at` is the byte after the last one. */
static __attribute__((noinline)) void
carry_into(uint8_t *at)
{
#pragma clang loop unroll(disable)
	while (++*--at == 0)
		;
}

/* Write all bytes except for the last 16 to 23 bits. They make a later carry
 * into the written bytes rare. */
#define SPILL(out, low, pending) do { \
	const uint64_t top_ = low << (63 - pending); \
	if (__builtin_expect((int64_t) top_ < 0, 0)) \
		carry_into(out); \
	wasm_v128_store64_lane(out, wasm_i8x16_swizzle(wasm_i64x2_splat(top_ << 1), \
		KEPT8(7, 6, 5, 4, 3, 2, 1, 0, 7, 6, 5, 4, 3, 2, 1, 0)), 0); \
	out += (pending >> 3) - 2; \
	pending = 16 | (pending & 7); \
	low &= ((uint64_t) 1 << pending) - 1; \
} while (0)

/* Code symbols and append their bytes. The first byte of a picture never gets
 * a carry. */
static uint8_t *
code_symbols(Coder *c, uint16_t *tables, const uint32_t *words, const uint32_t *end, uint8_t *out)
{
	const vec lanes = KEPT16(-1, 2, 4, 6, 8, 10, 12, 14), one = KEPT16(1, 0, 0, 0, 0, 0, 0, 0);
	const vec goal = KEPT16(2 * COUNTER, -1, -1, -1, -1, -1, -1, -1);
	uint64_t low = c->low;
	unsigned pending = c->pending, range = c->range;
	while (words < end) {
		do {
			const uint32_t word = *words++;
			const unsigned place = word >> WORD_PLACE, least = word >> WORD_LEAST & 0xff, kind = word & 0xff, high = range >> 8;
			uint8_t *const at = (uint8_t *) tables + place;
			uint32_t pair;
			memcpy(&pair, at, 4);
			const unsigned after = (high * (pair >> 22) >> 1) + least;
			const unsigned until = (high * ((pair & 0xffff) >> 6) >> 1) + least + 4;
			unsigned lane = place & 15;
			if (__builtin_expect(kind & WORD_LONG, 0)) {
				lane = place & 31;
				vec *const table = (vec *) (at - lane);
				const vec symbol = wasm_i16x8_splat(lane);
				const int rate = kind - (wasm_u16x8_extract_lane(table[0], 0) >> 4);
				table[0] = wasm_u16x8_sub_sat(adapted(table[0], wasm_i16x8_gt(lanes, symbol), goal, rate), one);
				table[1] = adapted(table[1], wasm_i16x8_gt(KEPT16(16, 18, 20, 22, 24, 26, 28, 30), symbol), wasm_i16x8_const_splat(-1), rate);
			}
			else {
				vec *const table = (vec *) (at - lane);
				const vec old = *table;
				const int rate = kind - (wasm_u16x8_extract_lane(old, 0) >> 4);
				*table = wasm_u16x8_sub_sat(adapted(old, wasm_i16x8_gt(lanes, wasm_i16x8_splat(lane)), goal, rate), one);
			}
			const unsigned upper = lane ? until : range;
			low += range - upper;
			range = upper - after;
			const int shift = __builtin_clz(range) - 16;
			range <<= shift;
			low <<= shift;
			pending += shift;
		} while (pending < 48 && words < end);
		if (pending >= 48)
			SPILL(out, low, pending);
	}
	*c = (Coder) { low, pending, range };
	return out;
}

/* The rest of the code value: the shortest one that stays in the range,
 * whatever follows it. It ends with a one, then zeros up to the next byte. */
static uint8_t *
coder_end(const Coder *c, uint8_t *out)
{
	const uint64_t mask = (1 << 14) - 1;
	uint64_t low = ((c->low + mask) & ~mask) | (mask + 1);
	int bits = c->pending;
	if (low >> bits & 1)
		carry_into(out);
	/* 14 bits are zero */
	for (; bits > 14; bits -= 8)
		*out++ = bits >= 8 ? low >> (bits - 8) : low << (8 - bits);
	return out;
}
