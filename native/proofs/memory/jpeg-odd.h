/* The first marked token in an arbitrary half-open interval.
 * Picking any bit in the skipped prefix tests that all of it is clear. */
#pragma once

anything(any_odd_bit);
#define ODD_BIT (any_odd_bit & 2047)
#define ODD_SET(l, k) (((l)->odd[(k) / 8] & (1u << ((k) % 8))) != 0)
/* Observe the original byte. The test on it belongs outside before(). */
#define ODD_WAS(l, k) ((before((l)->odd[(k) / 8]) & (1u << ((k) % 8))) != 0)
#define ODD_CLEAR(l, first, stop) (ODD_BIT < (first) || ODD_BIT >= (stop) || !ODD_SET(l, ODD_BIT))

#ifdef VALUES
#define ODD_GIVES(...) gives(__VA_ARGS__)
#else
#define ODD_GIVES(...)
#endif
