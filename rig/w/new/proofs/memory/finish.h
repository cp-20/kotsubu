/* The final calls are part of the proof, including the values and bit
 * counts passed to the regular appenders. See Spec/WriterFinish.lean. */
#pragma once
#ifdef CBMC
#define FINISH_PROOF(...) __VA_ARGS__
#define FINISH_ALIGN(to, x, n) do { \
	__CPROVER_assert((to) == closing && (x) == 0 && (n) + partial == 8, "align the final deflate block with zeros"); \
	add_bits(to, x, n); \
} while (0)
#define FINISH_ADLER(to, x, n) do { \
	__CPROVER_assert((to) == closing && closing->count == 0 && closing->size == complete + (partial != 0) && (n) == 32, \
		"the checksum begins at the next byte"); \
	__CPROVER_assert(every(j, 4, (uint8_t) ((x) >> (8 * j)) == (uint8_t) (sum >> (8 * (3 - j)))), \
		"Adler-32 in network byte order"); \
	add_bits(to, x, n); \
} while (0)
#define FINISH_MASK(to, x, n, prior) do { \
	__CPROVER_assert((to) == b && (x) == ((prior) ? 0x1111 : 0) && (n) == (prior) + 7, \
		"seven zero bits end the mask"); \
	append_bits(to, x, n); \
} while (0)
#else
#define FINISH_PROOF(...)
#define FINISH_ALIGN add_bits
#define FINISH_ADLER add_bits
#define FINISH_MASK(to, x, n, prior) append_bits(to, x, n)
#endif
