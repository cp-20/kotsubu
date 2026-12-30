/* Space for the longer codewords of a complete DEFLATE code.
 * See the second tables of zlib-reader.c. */
#pragma once

_Static_assert(MAX_BITS == 15 && TOKEN_BITS == 11 && DISTANCE_BITS == 8, "where a second table begins");

/* The code is canonical. After all symbols of length n, exactly
 * FINISHED prefixes of BITS bits are complete. Each remaining
 * prefix needs two entries at BITS, two more at BITS+1, then
 * four, eight, and so on up to its longest symbol. */
#define FINISHED(name, BITS, n) (BEHIND_ROW(name##_firsts, name##_end, n) >> ((n) - (BITS)))
#define OUTSTANDING(name, BITS, g, n) ((g) > FINISHED(name, BITS, n) ? (g) - FINISHED(name, BITS, n) : 0u)
#define distance_due(g, n) OUTSTANDING(distance, DISTANCE_BITS, g, n)
#define litlen_due(g, n) OUTSTANDING(litlen, TOKEN_BITS, g, n)
#define distance_cost(g) (2 * distance_due(g, 8) + 2 * distance_due(g, 9) + 4 * distance_due(g, 10) + \
	8 * distance_due(g, 11) + 16 * distance_due(g, 12) + 32 * distance_due(g, 13) + 64 * distance_due(g, 14))
#define litlen_cost(g) (2 * litlen_due(g, 11) + 2 * litlen_due(g, 12) + 4 * litlen_due(g, 13) + 8 * litlen_due(g, 14))
#define PREFIX_NUMBER(bits, prefix) (REVERSED(prefix) >> (MAX_BITS - (bits)))
#define ALREADY_PAID(name, BITS, previous, used) ((previous) == (unsigned) NO_PREFIX ? (used) == 0 : \
	(used) <= name##_cost(PREFIX_NUMBER(BITS, previous) + 1))
#define WITHIN_COST(name, BITS, p) ALREADY_PAID(name, BITS, (p)->prefix, name##_size)

/* There are at least four short symbols for the literals and
 * lengths, five for distances. Rounding at each extra depth
 * costs at most 1 + 3 + 7 = 11 entries, or 120 for distances.
 * The total is even, so 288 - 4 + 11 leaves at most 294,
 * and 32 - 5 + 120 at most 146. */
#define COUNT_SECOND(name, MOST, BITS, ROOM, SHORT, EXTRA) \
static void \
name##_total(void) \
PROMISE( \
	needs(CODE_RIGHT(name##_firsts, name##_end, MOST) && CODE_COMPLETE(name)) \
	needs(name##_end[BITS] < name##_end[MAX_BITS]) \
	writes() \
	gives(name##_end[BITS] >= SHORT) \
	gives(name##_cost(1u << BITS) <= (unsigned) (name##_end[MAX_BITS] - name##_end[BITS]) + EXTRA) \
	gives(name##_cost(1u << BITS) <= ROOM) \
) \
{ \
}

/* For each new prefix the last doubling is needed exactly
 * when the preceding length still leaves part of it open.
 * The previous charge accounts for all earlier prefixes. */
#define CHARGE_SECOND(name, MOST, BITS, ROOM) \
static void \
name##_charge(unsigned previous, unsigned prefix, unsigned used, int bits) \
PROMISE( \
	needs(CODE_RIGHT(name##_firsts, name##_end, MOST) && CODE_COMPLETE(name)) \
	needs(name##_end[BITS] < name##_end[MAX_BITS]) \
	needs(prefix < 1u << BITS && bits >= 1 && bits <= MAX_BITS - BITS) \
	needs(previous == (unsigned) NO_PREFIX || (previous < 1u << BITS && PREFIX_NUMBER(BITS, previous) + 1 == PREFIX_NUMBER(BITS, prefix))) \
	needs(used <= ROOM && ALREADY_PAID(name, BITS, previous, used)) \
	needs(FINISHED(name, BITS, BITS + bits - 1) <= PREFIX_NUMBER(BITS, prefix)) \
	writes() \
	gives(used + (1u << bits) <= ROOM) \
	gives(ALREADY_PAID(name, BITS, prefix, used + (1u << bits))) \
) \
{ \
	(void) previous, (void) prefix, (void) used, (void) bits; \
	name##_total(); \
}

COUNT_SECOND(distance, DISTANCES, DISTANCE_BITS, DISTANCE_ROOM, 5, 120)
COUNT_SECOND(litlen, SYMBOLS, TOKEN_BITS, LITLEN_ROOM, 4, 11)
CHARGE_SECOND(distance, DISTANCES, DISTANCE_BITS, DISTANCE_ROOM)
CHARGE_SECOND(litlen, SYMBOLS, TOKEN_BITS, LITLEN_ROOM)
