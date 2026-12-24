/* The arithmetic decoder of VP8 (RFC 6386, 7) */
#pragma once
#include <string.h>
#include "state.h"

/* How many zeros are behind the last 1, or 64 if there is none. That only happens
 * when bits are missing. */
#define ZEROS_BEHIND(value) __builtin_ctzg(value, 64)

INLINE Bools
start_bools(const uint8_t *data, uint32_t at, uint32_t end)
{
	return (Bools) { .data = data, .at = at, .end = end, .value = 1ull << 63, .range = 255, .missing = at == end };
}

/* Add 32 bits when all that are left are in the upper half. */
INLINE void
add_bits(Bools *b)
{
	uint32_t next;
	memcpy(&next, b->data + b->at, 4);
	b->at += 4;
	/* The 1 moves by 32 places. */
	b->value += (2 * (uint64_t) __builtin_bswap32(next) + 1 - (1ull << 32)) << (ZEROS_BEHIND(b->value) - 32);
}

/* If there are less than 32 bits, add 32, or all that are left. */
INLINE void
fill(Bools *b)
PROMISE(needs(BOOLS(b)) writes(b->at, b->value) gives(PARTITION(b)))
{
	if ((uint32_t) b->value)
		return;
	if (b->end - b->at >= 4) {
		add_bits(b);
		return;
	}
	while (b->at < b->end && !(uint32_t) b->value)
	LOOP(writes(b->at, b->value) keeps(b->at <= b->end) lessens(b->end - b->at))
		b->value += (2 * (uint64_t) b->data[b->at++] + 1 - (1 << 8)) << (ZEROS_BEHIND(b->value) - 8);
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

#define CHANCE(chance) ((chance) >= 0 && (chance) <= 255)

/* Get more bits before. */
INLINE int
bool_of(Bools *b, int chance)
PROMISE(needs(BOOLS(b) && CHANCE(chance)) writes(READING(b)) gives(PARTITION(b) && returned >= 0 && returned <= 1))
{
	fill(b);
	return any_bool(b, chance);
}

/* So many bits were read, if the first byte is at 0. A bool takes up to 7, and data
 * for 32 more are there as long as this isn't more than the end. */
#define BITS_UP_TO(at, value) (8 * (uint64_t) (at) + ZEROS_BEHIND(value))
#define BITS_READ(b) BITS_UP_TO((b)->at, (b)->value)
#define BITS_BEFORE(b) BITS_UP_TO(before((b)->at), before((b)->value))
#define ENOUGH(b, bools) (BITS_READ(b) + 7 * (bools) <= 8 * (uint64_t) (b)->end + 7)

/* Four more bytes are there for sure. */
INLINE int
sure_bool(Bools *b, int chance)
PROMISE(
	needs(BOOLS(b) && CHANCE(chance) && ENOUGH(b, 1))
	writes(READING(b))
	gives(PARTITION(b) && returned >= 0 && returned <= 1 && BITS_READ(b) <= BITS_BEFORE(b) + 7)
)
{
	if (!(uint32_t) b->value)
		add_bits(b);
	return guess_bool(b, chance);
}

/* It also notices when data are missing. */
INLINE int
checked_bool(Bools *b, int chance)
PROMISE(needs(BOOLS(b) && CHANCE(chance)) writes(READING(b)) gives(PARTITION(b) && returned >= 0 && returned <= 1))
{
	fill(b);
	b->missing |= !(b->value << 8);
	return any_bool(b, chance);
}

STEP int
next_bool(Bools *b, int chance)
PROMISE(needs(BOOLS(b) && CHANCE(chance)) writes(READING(b)) gives(PARTITION(b) && returned >= 0 && returned <= 1))
{
	return checked_bool(b, chance);
}

/* The different ways to read a bool, for functions that are inlined */
typedef enum { GET_MORE, SURE, CHECKED, CALLED } How;

INLINE int
read_bool(Bools *b, int chance, How how)
{
	return how == GET_MORE ? bool_of(b, chance) : how == SURE ? sure_bool(b, chance) : how == CHECKED ? checked_bool(b, chance) : next_bool(b, chance);
}

/* A number with up to eight bits */
static int
next_bits(Bools *b, int count)
PROMISE(
	needs(BOOLS(b) && count >= 0 && count <= 8)
	writes(READING(b))
	gives(PARTITION(b) && returned >= 0 && returned < 1 << count)
)
{
	int value = 0;
	for (int i = 0; i < count; i++)
	LOOP(writes(i, value, READING(b)) keeps(i >= 0 && i <= count && value >= 0 && value < 1 << i && PARTITION(b)) lessens(count - i))
		value = 2 * value + next_bool(b, 128);
	return value;
}

/* A number that is only there if it isn't zero, with its sign behind it */
static int
next_signed(Bools *b, int count)
PROMISE(
	needs(BOOLS(b) && count >= 0 && count <= 7)
	writes(READING(b))
	gives(PARTITION(b) && returned > -128 && returned < 128)
)
{
	if (!next_bits(b, 1))
		return 0;
	const int value = next_bits(b, count);
	return next_bits(b, 1) ? -value : value;
}
