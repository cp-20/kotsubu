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
PROMISE(
	needs(BOOLS(b)) writes(b->at, b->value) gives(PARTITION(b))
	gives(b->value << 8 || NOTHING_LEFT(before(b->at), before(b->value), b->end))
	VP8_MEANS(gives(b->value << 31 || b->end - b->at < 4))
)
{
	if ((uint32_t) b->value)
		return;
	if (b->end - b->at >= 4) {
		add_bits(b);
		return;
	}
	while (b->at < b->end && !(uint32_t) b->value)
	LOOP(
		writes(b->at, b->value)
		keeps(b->at >= entered(b->at) && b->at <= b->end)
		keeps(b->at == entered(b->at) ? b->value == entered(b->value) : b->value << 8 || !entered(b->value))
		lessens(b->end - b->at)
	)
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

#define CHANCE(chance) ((chance) >= 0 && (chance) <= 255)

/* Get more bits before. */
INLINE int
bool_of(Bools *b, int chance)
PROMISE(
	needs(BOOLS(b) && CHANCE(chance)) writes(b->at, b->value, b->range) gives(PARTITION(b) && returned >= 0 && returned <= 1)
	VP8_MEANS(gives(VP8_LOADED(b, b->value) && (chance != 128 || b->range % 2 == 0)))
)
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

/* It also notices when data are missing. */
INLINE int
checked_bool(Bools *b, int chance)
PROMISE(
	needs(BOOLS(b) && CHANCE(chance)) writes(READING(b)) gives(PARTITION(b) && returned >= 0 && returned <= 1)
	gives(b->missing == before(b->missing) || NOTHING_LEFT(before(b->at), before(b->value), b->end))
)
{
	fill(b);
	b->missing |= !(b->value << 8);
	return any_bool(b, chance);
}

/* Only modes.c and levels.c follow the numbers made of these bools. */
#ifdef VP8_MODES_SAYS
#include "../proofs/memory/vp8-words.h"
#define VP8_WORD_MEANS(...) __VA_ARGS__
#define VP8_WORD_ALSO(...) , __VA_ARGS__
#define VP8_CHECKED vp8_checked
#else
#define VP8_WORD_MEANS(...)
#define VP8_WORD_ALSO(...)
#define VP8_CHECKED checked_bool
#endif

STEP int
next_bool(Bools *b, int chance)
PROMISE(
	needs(BOOLS(b) && CHANCE(chance)) writes(READING(b)) gives(PARTITION(b) && returned >= 0 && returned <= 1)
	VP8_WORD_MEANS(
		needs(VP8_WORD_NEXT(b)) writes(said_bools, said_word)
		gives(VP8_RESULT(b, VP8_DECISION, chance, returned))
		gives(said_bools.missing == (before(said_bools.missing) | NOTHING_LEFT(before(b->at), before(b->value), b->end)))
		gives(b->missing == before(b->missing) || NOTHING_LEFT(before(b->at), before(b->value), b->end))
	)
)
{
	return VP8_CHECKED(b, chance);
}

/* The different ways to read a bool, for functions that are inlined */
typedef enum { GET_MORE, CHECKED } How;

INLINE int
read_bool(Bools *b, int chance, How how)
{
	return how == GET_MORE ? bool_of(b, chance) : checked_bool(b, chance);
}

/* A number with up to eight bits */
static int
next_bits(Bools *b, int count)
PROMISE(
	needs(BOOLS(b) && count >= 0 && count <= 8)
	writes(READING(b))
	gives(PARTITION(b) && returned >= 0 && returned < 1 << count)
	VP8_WORD_MEANS(needs(VP8_WORD_NEXT(b)) writes(said_bools, said_word) gives(VP8_RESULT(b, VP8_NUMBER, count, returned)))
)
{
	int value = 0;
	VP8_WORD_MEANS(int number = 0, bits = 0;)
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, value, READING(b) VP8_WORD_ALSO(number, bits, said_bools, said_word))
		keeps(i >= 0 && i <= count && value >= 0 && value < 1 << i && PARTITION(b))
		VP8_WORD_MEANS(keeps(VP8_WORD_NEXT(b) && VP8_ACCEPTS(b, entered) && number == value && bits == i))
		lessens(count - i)
	)
	{
		value = 2 * value + next_bool(b, 128);
		VP8_WORD_MEANS(number = 2 * number + vp8_take_word(VP8_DECISION, 128); bits++;)
	}
	VP8_WORD_MEANS(vp8_says_word(VP8_NUMBER, bits, number);)
	return value;
}

/* A number that is only there if it isn't zero, with its sign behind it */
static int
next_signed(Bools *b, int count)
PROMISE(
	needs(BOOLS(b) && count >= 0 && count <= 7)
	writes(READING(b))
	gives(PARTITION(b) && returned > -128 && returned < 128)
	VP8_WORD_MEANS(needs(VP8_WORD_NEXT(b)) writes(said_bools, said_word) gives(VP8_RESULT(b, VP8_SIGNED, count, returned)))
)
{
	if (!next_bits(b, 1)) {
		VP8_WORD_MEANS(
			__CPROVER_assert(!vp8_take_word(VP8_NUMBER, 1), "the signed number is absent");
			vp8_says_word(VP8_SIGNED, count, 0);
		)
		return 0;
	}
	VP8_WORD_MEANS(__CPROVER_assert(vp8_take_word(VP8_NUMBER, 1), "the signed number is present");)
	const int value = next_bits(b, count);
	VP8_WORD_MEANS(const int magnitude = vp8_take_word(VP8_NUMBER, count);)
	const int negative = next_bits(b, 1);
	VP8_WORD_MEANS(vp8_says_word(VP8_SIGNED, count, vp8_take_word(VP8_NUMBER, 1) ? -magnitude : magnitude);)
	return negative ? -value : value;
}
