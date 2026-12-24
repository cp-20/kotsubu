/* The arithmetic decoder of VP8 (RFC 6386, 7) */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "../simd.h"

/* One of the partitions of a frame */
typedef struct {
	const uint8_t *at, *end;
	uint64_t value;              /* The next bits, from the highest one on. Behind them is a 1, and then zeros. */
	uint32_t range;              /* 128 to 255 */
	int missing;                 /* Did a bool need more than there is? */
} Bools;

static void
start_bools(Bools *b, const uint8_t *data, size_t size)
{
	*b = (Bools) { .at = data, .end = data + size, .value = 1ull << 63, .range = 255, .missing = !size };
}

/* Add 32 bits when all that are left are in the upper half. */
INLINE void
add_bits(Bools *b)
{
	uint32_t next;
	memcpy(&next, b->at, 4);
	b->at += 4;
	/* The 1 moves by 32 places. */
	b->value += (2 * (uint64_t) __builtin_bswap32(next) + 1 - (1ull << 32)) << (__builtin_ctzll(b->value) - 32);
}

/* If there are less than 32 bits, add 32, or all that are left. */
INLINE void
fill(Bools *b)
{
	if ((uint32_t) b->value)
		return;
	if (b->end - b->at >= 4) {
		add_bits(b);
		return;
	}
	while (b->at < b->end && !(uint32_t) b->value)
		b->value += (2 * (uint64_t) *b->at++ + 1 - (1 << 8)) << (__builtin_ctzll(b->value) - 8);
}

/* Read a bool when there are bits. The chance for a zero is chance / 256. */
INLINE int
any_bool(Bools *b, int chance)
{
	const uint32_t split = 1 + ((b->range - 1) * chance >> 8);
	const uint64_t least = (uint64_t) split << 56;
	const int bit = b->value >= least;
	b->range = bit ? b->range - split : split;
	b->value -= bit ? least : 0;
	const int moves = __builtin_clz(b->range) - 24;
	b->range <<= moves;
	b->value <<= moves;
	return bit;
}

/* The same with a branch, for bools which are easy to guess */
INLINE int
guess_bool(Bools *b, int chance)
{
	const uint32_t split = 1 + ((b->range - 1) * chance >> 8);
	const uint64_t least = (uint64_t) split << 56;
	const int bit = b->value >= least;
	if (bit) {
		b->range -= split;
		b->value -= least;
	}
	else
		b->range = split;
	const int moves = __builtin_clz(b->range) - 24;
	b->range <<= moves;
	b->value <<= moves;
	return bit;
}

/* Get more bits before. */
INLINE int
bool_of(Bools *b, int chance)
{
	fill(b);
	return any_bool(b, chance);
}

/* Four more bytes are there for sure. */
INLINE int
sure_bool(Bools *b, int chance)
{
	if (!(uint32_t) b->value)
		add_bits(b);
	return guess_bool(b, chance);
}

/* It also notices when data are missing. */
INLINE int
checked_bool(Bools *b, int chance)
{
	fill(b);
	b->missing |= !(b->value << 8);
	return any_bool(b, chance);
}

STEP int
next_bool(Bools *b, int chance)
{
	return checked_bool(b, chance);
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
