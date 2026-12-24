/* The arithmetic coder of VP8 (RFC 6386, 7), and the levels of the frequencies
 * that it stores as tokens (13). */
#pragma once
#include <stdint.h>
#include "../simd.h"

/* One of the partitions of a frame */
typedef struct {
	const uint8_t *at, *end;
	uint64_t value;              /* the next bits, from the highest one on */
	int bits;                    /* how many of them come from the data */
	uint32_t range;              /* 128 to 255 */
	int missing;                 /* Did it have to go on with zeros? */
} Bools;

static void
start_bools(Bools *b, const uint8_t *data, size_t size)
{
	*b = (Bools) { .at = data, .end = data + size, .range = 255, .missing = !size };
}

/* The chance for a zero is chance / 256. */
static int
next_bool(Bools *b, int chance)
{
	for (; b->bits <= 56 && b->at < b->end; b->bits += 8)
		b->value |= (uint64_t) *b->at++ << (56 - b->bits);
	b->missing |= b->bits < 8;
	const uint32_t split = 1 + ((b->range - 1) * chance >> 8);
	const int bit = b->value >> 56 >= split;
	b->value -= (uint64_t) (bit ? split : 0) << 56;
	b->range = bit ? b->range - split : split;
	const int shift = __builtin_clz(b->range) - 24;
	b->range <<= shift;
	b->value <<= shift;
	b->bits -= shift;
	return bit;
}

static int
next_bits(Bools *b, int count)
{
	int value = 0;
	while (count--)
		value = 2 * value + next_bool(b, 128);
	return value;
}

/* A number that is only there if it isn't zero, with its sign behind it */
static int
next_change(Bools *b, int count)
{
	if (!next_bits(b, 1))
		return 0;
	const int value = next_bits(b, count);
	return next_bits(b, 1) ? -value : value;
}

/* The chances for the tokens at a place in a square: by the size of the level
 * before it, and then for each decision */
typedef uint8_t Chances[3][11];

static const uint8_t vp8_bands[17] = { 0, 1, 2, 3, 6, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 0 };
static const uint8_t vp8_zigzag[16] = { 0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15 };

/* A level above 4 */
static int
next_large_level(Bools *b, const uint8_t *p)
{
	static const struct { int least; uint8_t chances[12]; } kinds[4] = {
		{ 11, { 173, 148, 140 } }, { 19, { 176, 155, 140, 135 } }, { 35, { 180, 157, 141, 134, 130 } },
		{ 67, { 254, 254, 243, 230, 196, 177, 153, 140, 133, 130, 129 } },
	};
	if (!next_bool(b, p[6])) {
		if (!next_bool(b, p[7]))
			return 5 + next_bool(b, 159);
		const int high = next_bool(b, 165);
		return 7 + 2 * high + next_bool(b, 145);
	}
	const int high = next_bool(b, p[8]), kind = 2 * high + next_bool(b, p[9 + high]);
	int extra = 0;
	for (const uint8_t *chance = kinds[kind].chances; *chance; chance++)
		extra = 2 * extra + next_bool(b, *chance);
	return kinds[kind].least + extra;
}

/* Read the levels of a square from this place on, and multiply them with the
 * steps for the first one and the others. Returns the place where they end. */
static int
next_square(Bools *b, const Chances *chances, int place, int before, const uint16_t steps[2], int16_t *out)
{
	const uint8_t *p = chances[vp8_bands[place]][before];
	while (place < 16) {
		if (!next_bool(b, p[0]))
			return place;
		while (!next_bool(b, p[1])) {
			if (++place == 16)
				return 16;
			p = chances[vp8_bands[place]][0];
		}
		int level = 1;
		if (next_bool(b, p[2]))
			level = next_bool(b, p[3]) ? next_large_level(b, p) : !next_bool(b, p[4]) ? 2 : 3 + next_bool(b, p[5]);
		p = chances[vp8_bands[place + 1]][level > 1 ? 2 : 1];
		const int sign = next_bool(b, 128);
		out[vp8_zigzag[place]] = (sign ? -level : level) * steps[place > 0];
		place++;
	}
	return 16;
}
