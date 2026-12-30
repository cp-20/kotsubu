/* The functions of deflate-blocks.c which add several codes at once: their
 * output has the bits of one code after the other. Each bit of it is
 * compared with the bit of the code to which it belongs, in the complete bytes
 * or in what is left. There can be more than 64 of them, so nothing here
 * shifts by their sum. */
#pragma once

anything(writer_bit);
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
#define FOUR_RIGHT(a, b, c, d, most) (TOP_RIGHT(a, most) && TOP_RIGHT(b, most) && TOP_RIGHT(c, most) && TOP_RIGHT(d, most))
#define FOUR_BITS_IN_ORDER(a, b, c, d) SAME_BITS(FOURTH_END(a, b, c, d), \
	(unsigned) writer_bit < FIRST_END(a) ? INPUT_BIT(a, FIRST_END(a)) : \
	(unsigned) writer_bit < SECOND_END(a, b) ? INPUT_BIT(b, SECOND_END(a, b)) : \
	(unsigned) writer_bit < THIRD_END(a, b, c) ? INPUT_BIT(c, THIRD_END(a, b, c)) : \
	INPUT_BIT(d, FOURTH_END(a, b, c, d)))

#define LITERAL_AT(i) literals[from[i]]
#define SHORT_AT(i) ((i) < SHORT_COUNT ? LITERAL_AT(i) : 0ull)
#define PAIR_AT(i) pairs[at >> (16 * (i) + 3) & (PAIRS - 1)]

/* In the table of pairs, the low six bits of the index select the first
 * literal. An entry has the bits of both, the first ones first. */
#define FIRST_LIT (any_symbol % (2 * NEAR))
#define SECOND_LIT (any_symbol / (2 * NEAR))
#define NEAR_OF(words, i) (words)[((i) + 256 - NEAR) % 256]
#define NEAR_CODE(i) NEAR_OF(literals, i)
#define PAIR_PART(i, end) ((i) >= (end) || (codes[i] == (NEAR_CODE(i) & ~63ull) && lengths[i] == WIDTH_OF(NEAR_CODE(i)) && \
	TOP_RIGHT(NEAR_CODE(i), LIMIT)))
#define PAIR_READY(end) whichever(any_symbol, PAIRS, PAIR_PART(FIRST_LIT, end) && PAIR_PART(SECOND_LIT, end))
#define PAIR_SAME(p, a, b) (TOP_RIGHT(p, 2 * LIMIT) && WIDTH_OF(p) == WIDTH_OF(a) + WIDTH_OF(b) && \
	TOP_BITS(p, WIDTH_OF(p)) == JOIN_LOW(TOP_BITS(a, WIDTH_OF(a)), WIDTH_OF(a), TOP_BITS(b, WIDTH_OF(b))))
/* Every use of a pair must still have the very same literal table. */
#define PAIRS_OF(table, words, end) whichever(any_symbol, end, PAIR_SAME((table)[any_symbol], NEAR_OF(words, FIRST_LIT), NEAR_OF(words, SECOND_LIT)))
#define PAIR_DONE(end) PAIRS_OF(pairs, literals, end)

/* A match: the code of the length with its extra bits, that of the distance, and
 * the extra bits of this one */
#define MATCH_LENGTH c->lengths[s->length]
#define MATCH_DISTANCE c->distances[s->distance]
#define MATCH_END SECOND_END(MATCH_LENGTH, MATCH_DISTANCE)
#define MATCH_BITS_IN_ORDER SAME_BITS(MATCH_END, \
	(unsigned) writer_bit < FIRST_END(MATCH_LENGTH) ? INPUT_BIT(MATCH_LENGTH, FIRST_END(MATCH_LENGTH)) : \
	(unsigned) writer_bit < MATCH_END - EXTRA_BITS(s->distance) ? INPUT_BIT(MATCH_DISTANCE, MATCH_END) : \
	INPUT_BIT((uint64_t) s->more << 32, MATCH_END))
