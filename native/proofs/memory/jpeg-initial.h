/* The first difference of a progressive scan, or two in one table
 * entry. The low six bits count consumed bits. A signed difference
 * in a pair has twelve bits and still needs the scan's scale. */
#pragma once

#define INITIAL_CELL(table, in) ((table)[before((in)->bits) >> (64 - AC_BITS)])
#define INITIAL_USED(in, e) ((in)->at == before((in)->at) && (in)->bits == before((in)->bits) << ((e) & 63) && \
	(((in)->count + (e)) & 63) == (before((in)->count) & 63))
#define INITIAL_SMALL(e) (((e) >> 6 & 255) != 192)
#define INITIAL_LEVEL(e) ((int) (((e) >> 16) ^ 32768) - 32768)
#define INITIAL_SINGLE(in, e) (!INITIAL_SMALL(e) || (returned == INITIAL_LEVEL(e) && INITIAL_USED(in, e)))
#define INITIAL_TWELVE(e, from, low) ((int16_t) (((int) ((((e) >> (from)) & 4095) ^ 2048) - 2048) * (1 << (low))))
#define INITIAL_BOTH(in, e, low, out) (!(e) || (INITIAL_USED(in, e) && (out)[0] == INITIAL_TWELVE(e, 20, low) && (out)[1] == INITIAL_TWELVE(e, 8, low)))
#define INITIAL_LONG(e, bits, low) ((int16_t) (EXTENDED(EXTRA(bits, (e) >> 10, (e) >> 6 & 15), (int) ((e) >> 6 & 15)) * (1 << (low))))

/* In a legal lookup table all suffixes of the first code have the
 * same entry. Even with arbitrary contents, keep the exact position
 * which supplied the first word, and recover the second from the
 * remaining bits of the key. */
anything(any_pair_key);
#define PAIR_SIZE (1u << AC_BITS)
#define PAIR_KEY ((unsigned) any_pair_key & (PAIR_SIZE - 1))
#define PAIR_N(e) ((e) & 63)
#define PAIR_MORE(e) (AC_BITS - PAIR_N(e))
#define PAIR_BEHIND(k, e) ((unsigned) (k) << PAIR_N(e) & (PAIR_SIZE - 1))
#define PAIR_FIELD(e, low) ((uint32_t) (INITIAL_LEVEL(e) >> (low)) & 4095)
#define PAIR_NUMBER(a, b, low) (PAIR_FIELD(a, low) * 1048576u + PAIR_FIELD(b, low) * 256u + PAIR_N(a) + PAIR_N(b))
#define PAIR_WORDS(a, b) (INITIAL_SMALL(a) && PAIR_N(a) < AC_BITS && INITIAL_SMALL(b) && PAIR_N(b) <= PAIR_MORE(a))
#define PAIR_FROM(word, k, src, a, b, low) (PAIR_WORDS(a, b) && ((src) >> PAIR_MORE(a)) == ((k) >> PAIR_MORE(a)) && \
	(word) == PAIR_NUMBER(a, b, low))
#define PAIR_STORED(t, values, low, src) ((t)[PAIR_KEY] == 0 || ((src) < PAIR_SIZE && \
	PAIR_N((values)[src]) < AC_BITS && PAIR_FROM((t)[PAIR_KEY], PAIR_KEY, src, (values)[src], \
		(values)[PAIR_BEHIND(PAIR_KEY, (values)[src])], low)))
