/* From the lookup of a JPEG symbol to the arguments of append_four
 * and append_bits. The latter two have their own proofs of the bit
 * sequence under the width and cleanliness bounds in jpeg_four. */
#pragma once

#ifdef VALUES
#define SENT_GIVES(...) gives(__VA_ARGS__)
#else
#define SENT_GIVES(...)
#endif

/* The low byte counts the bits that follow it. A code from
 * number_codes has at most sixteen bits. Raw data has code zero. */
#define SENT_LENGTH(e) ((unsigned) (e) & 255)
#define SENT_CODE(e) ((e) >> 8)
#define SENT_VALID(e) (SENT_LENGTH(e) <= 16 && IN_BITS(SENT_CODE(e), SENT_LENGTH(e)))
#define SENT_PREFIX(e, n, r) (SENT_LENGTH(r) == SENT_LENGTH(e) + (n) && \
	SENT_CODE(r) == (uint64_t) SENT_CODE(e) * (1ull << (n)) && IN_BITS(SENT_CODE(r), SENT_LENGTH(r)))

/* The byte order of the stored tokens, before a load of eight bytes. */
#define SENT_TWO(p) ((unsigned) (p)[0] | (unsigned) (p)[1] << 8)
#define SENT_FOUR(p) (SENT_TWO(p) | SENT_TWO((p) + 2) << 16)
#define SENT_EIGHT(p) (SENT_FOUR(p) | (uint64_t) SENT_FOUR((p) + 4) << 32)
#define SENT_INPUT(i) (size == 4 ? SENT_FOUR(tokens + (i) * 4) : SENT_TWO(tokens + (i) * 2))
#define SENT_KIND(t) ((t) >> expected)
#define SENT_SUFFIX(t) ((t) & ((1u << expected) - 1))
#define SENT_PAIR(t, v, e) ((e) == bits[SENT_KIND(t)] && (v) == (SENT_CODE(e) | SENT_SUFFIX(t)))
#define SENT_ONE(i, v, e) __CPROVER_assert(SENT_PAIR(SENT_INPUT(i), v, e), \
	"each token selects its own code and carries its own uncoded bits")
#define SENT_TAIL(t, v, k) ((k) == (bits[SENT_KIND(t)] & 63) && \
	(v) == (SENT_CODE(bits[SENT_KIND(t)]) | SENT_SUFFIX(t)))
