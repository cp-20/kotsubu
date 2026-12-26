/* The numbers of the first partition, for the proofs in vp8/modes.c.
 *
 * Each read leaves its result for the caller. The next read needs the last one to have
 * been taken, and the caller has to know the probability or the number of bits. The
 * decoder must be where the last decision left it, in the same data, with the same end.
 * See decision, nextBits and nextSigned in Spec/Vp8HeaderPlaces.lean. */
#pragma once

static struct {
	const uint8_t *data;
	uint32_t end;
} said_source;

enum { VP8_TAKEN, VP8_DECISION, VP8_NUMBER, VP8_SIGNED };

static struct {
	int kind, count, value;
} said_word;

#define VP8_SOURCE(b) (said_source.data == (b)->data && said_source.end == (b)->end)
#define VP8_WORD_NEXT(b) (VP8_SOURCE(b) && VP8_BOOLS(b) && said_word.kind == VP8_TAKEN)
#define VP8_RESULT(b, type, n, result) (VP8_SOURCE(b) && VP8_BOOLS(b) && VP8_ACCEPTS(b, before) && \
	said_word.kind == (type) && said_word.count == (n) && said_word.value == (result))

static void
vp8_says_word(int kind, int count, int value)
{
	__CPROVER_assert(said_word.kind == VP8_TAKEN, "the last number has been taken");
	said_word.kind = kind;
	said_word.count = count;
	said_word.value = value;
}

static int
vp8_take_word(int kind, int count)
{
	__CPROVER_assert(said_word.kind == kind && said_word.count == count, "the right kind and size of number");
	said_word.kind = VP8_TAKEN;
	return said_word.value;
}

/* Only checked_bool reads data. Its promise includes the case where the last decision
 * moves the decoder past the end. The next one, if any, would have no bits. */
static int
vp8_checked(Bools *b, int chance)
{
	__CPROVER_assert(VP8_WORD_NEXT(b), "the next decision of this partition");
	said_bools.missing |= NOTHING_LEFT(b->at, b->value, b->end);
	const int bit = checked_bool(b, chance);
	said_bools.at = b->at;
	said_bools.value = b->value;
	said_bools.range = b->range;
	vp8_says_word(VP8_DECISION, chance, bit);
	return bit;
}
