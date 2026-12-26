/* Only the proofs of the numbers, modes and header of a key frame use this file. */
#define VP8_SAYS
#define VP8_MODES_SAYS
#include "decoder.c"

/* With the start of the data and both offsets of the partition. */
static void
vp8_start_partition(Bools *b, const uint8_t *data, uint32_t at, uint32_t end)
PROMISE(
	needs(object(b, sizeof(*b)) && at <= end && end <= 1u << 28 && object(data, end))
	writes(*b)
	gives(points(b->data, data) && b->at == at && b->end == end)
	gives(b->value == 1ull << 63 && b->range == 255 && b->missing == (at == end))
)
{
	*b = start_bools(data, at, end);
}

/* The word program receives the actual bool, with its probability. Compare
 * the calls, too: the fill and the decision are the two operations already
 * proved on compiled code by lossy_filled and lossy_bool.
 * Meaning: inline checked_bool fill; unwind fill.0:4 */
static int
vp8_checked_decision(Bools *b, int chance)
PROMISE(
	needs(BOOLS(b) && CHANCE(chance))
	writes(READING(b))
	gives(PARTITION(b))
	VP8_WORD_MEANS(
		needs(VP8_WORD_NEXT(b)) writes(said_word, said_bools)
		gives(VP8_RESULT(b, VP8_DECISION, chance, returned))
		gives(said_bools.missing == (before(said_bools.missing) | NOTHING_LEFT(before(b->at), before(b->value), b->end)))
	)
)
{
	Bools expected = *b;
	const int bit = VP8_CHECKED(b, chance);
	fill(&expected);
	const int answer = any_bool(&expected, chance);
	__CPROVER_assert(bit == answer && b->at == expected.at && b->range == expected.range && b->value == expected.value,
		"one fill and one decision with this probability");
	return bit;
}

void *const vp8_mode_functions[] = { vp8_start_partition, vp8_checked_decision, next_bool, next_bits, next_signed, vp8_says_mode_row, vp8_small_chance,
	vp8_update_chance, vp8_usual_chance, vp8_outer, vp8_inner, vp8_interior, vp8_rough };
