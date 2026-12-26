/* The fast DEFLATE calls, checked against the individual input words.
 * Choose a bit independently of the writer, in the committed bytes or in
 * the remaining high bits. Four long literals and the old residue can
 * exceed 64 bits. No shift by the sum and no wide temporary are needed. */
#pragma once

anything(writer_bit);
#define WIDTH_OF(c) ((unsigned) (c) & 63)
#define CLEAN_CODE(c, limit) (WIDTH_OF(c) <= (limit) && !((c) & (~0ull >> WIDTH_OF(c) & ~63ull)))
#define HIGH_BIT(v, n) (unsigned) (((v) >> (-(unsigned) (n) & 63)) & 1)
#define HELD_BITS before(*count)
#define INPUT_BIT(c, end) HIGH_BIT(c, (end) - (unsigned) writer_bit)
#define OUTPUT_BIT(total) ((unsigned) writer_bit < ((total) & ~7u) ? \
	((unsigned) to[writer_bit / 8] >> (writer_bit & 7)) & 1 : HIGH_BIT(*bits, (total) - (unsigned) writer_bit))
#define SAME_BITS(total, expected) (returned == to + (total) / 8 && *count == (total) % 8 && \
	whichever(writer_bit, (int) (total), OUTPUT_BIT(total) == ((unsigned) writer_bit < HELD_BITS ? \
	INPUT_BIT(before(*bits), HELD_BITS) : (expected))))

#define FIRST_END(a) (HELD_BITS + WIDTH_OF(a))
#define SECOND_END(a, b) (FIRST_END(a) + WIDTH_OF(b))
#define THIRD_END(a, b, c) (SECOND_END(a, b) + WIDTH_OF(c))
#define FOURTH_END(a, b, c, d) (THIRD_END(a, b, c) + WIDTH_OF(d))
#define FOUR_CLEAN(a, b, c, d, limit) (CLEAN_CODE(a, limit) && CLEAN_CODE(b, limit) && \
	CLEAN_CODE(c, limit) && CLEAN_CODE(d, limit))
#define FOUR_BITS_IN_ORDER(a, b, c, d) SAME_BITS(FOURTH_END(a, b, c, d), \
	(unsigned) writer_bit < FIRST_END(a) ? INPUT_BIT(a, FIRST_END(a)) : \
	(unsigned) writer_bit < SECOND_END(a, b) ? INPUT_BIT(b, SECOND_END(a, b)) : \
	(unsigned) writer_bit < THIRD_END(a, b, c) ? INPUT_BIT(c, THIRD_END(a, b, c)) : \
	INPUT_BIT(d, FOURTH_END(a, b, c, d)))

#define LITERAL_AT(i) literals[from[i]]
#define SHORT_AT(i) ((i) < n ? LITERAL_AT(i) : 0ull)
#define PAIR_AT(i) pairs[at >> (16 * (i) + 3) & (PAIRS - 1)]

/* In the pair table the low six index bits choose the earlier literal.
 * Unpack the two original words, concatenate their low-end bit strings
 * and compare with the unpacked result. */
anything(writer_pair);
#define FIRST_LIT (writer_pair % (2 * NEAR))
#define SECOND_LIT (writer_pair / (2 * NEAR))
#define NEAR_CODE(i) literals[((i) + 256 - NEAR) % 256]
#define PAIR_PART(i, end) ((i) >= (end) || (codes[i] == (NEAR_CODE(i) & ~63ull) && lengths[i] == WIDTH_OF(NEAR_CODE(i))))
#define PAIR_READY(end) whichever(writer_pair, PAIRS, PAIR_PART(FIRST_LIT, end) && PAIR_PART(SECOND_LIT, end))
#define PAIR_SAME(p, a, b) (!CLEAN_CODE(a, LIMIT) || !CLEAN_CODE(b, LIMIT) || \
	(CLEAN_CODE(p, 2 * LIMIT) && WIDTH_OF(p) == WIDTH_OF(a) + WIDTH_OF(b) && \
	TOP_BITS(p, WIDTH_OF(p)) == JOIN_LOW(TOP_BITS(a, WIDTH_OF(a)), WIDTH_OF(a), TOP_BITS(b, WIDTH_OF(b)))))
#define PAIR_DONE(end) whichever(writer_pair, end, PAIR_SAME(pairs[writer_pair], NEAR_CODE(FIRST_LIT), NEAR_CODE(SECOND_LIT)))

/* The distance suffix is the last 'extra' bits. It is supplied separately,
 * in the high bits of Sequence.more. The distance code leaves them clear. */
#define MATCH_LENGTH c->lengths[s->length]
#define MATCH_DISTANCE c->distances[s->distance]
#define EXTRA_BITS (s->distance < 4 ? 0u : (unsigned) s->distance / 2 - 1)
#define MATCH_END SECOND_END(MATCH_LENGTH, MATCH_DISTANCE)
#define MATCH_CLEAN (s->distance < DISTANCES && CLEAN_CODE(MATCH_LENGTH, LIMIT + 5) && \
	CLEAN_CODE(MATCH_DISTANCE, LIMIT + EXTRA_BITS) && WIDTH_OF(MATCH_DISTANCE) >= EXTRA_BITS && \
	!(MATCH_DISTANCE & ~(~0ull >> EXTRA_BITS)) && !(s->more & (~0u >> EXTRA_BITS)))
#define MATCH_BITS_IN_ORDER SAME_BITS(MATCH_END, \
	(unsigned) writer_bit < FIRST_END(MATCH_LENGTH) ? INPUT_BIT(MATCH_LENGTH, FIRST_END(MATCH_LENGTH)) : \
	(unsigned) writer_bit < MATCH_END - EXTRA_BITS ? INPUT_BIT(MATCH_DISTANCE, MATCH_END) : \
	INPUT_BIT((uint64_t) s->more << 32, MATCH_END))
