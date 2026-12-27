/* Tables that find several codes at once in the scans of a progressive JPEG file. Most of these
 * codes are short: in the later scans, a coefficient that was zero until now gets the smallest
 * value. */
#pragma once
#include "jpeg-bits.h"

/* Making a table takes longer than it saves for less blocks than this. Then it stays empty, and
 * each code is read on its own. The test has small files, so it takes other numbers. */
typedef struct {
	int fine;
} TableLimits;
#ifndef LANE_LIMITS
static const TableLimits table_limits = { .fine = 1000 };
#else
static TableLimits table_limits;
#endif

/* The memory for them. There is one for each number of bits, one behind the other. That for n bits
 * begins at 1 << n. */
enum { MOST_STEPS = 1 << 11 };
static uint64_t scan_steps[1][MOST_STEPS];

enum {
	FINE_BITS = 10,                /* for a look-up */
	FINE_REACH = 16,               /* coefficients that an entry passes at most */
};
/* An entry of the table for these scans, or 0 if its first code is too long for it:
 * bit 0: how many bits to drop
 * bit 6: how many coefficients it passes
 * bit 12: the same, and one more if blocks end behind a coefficient
 * bit 20: how many blocks end behind them, with this one, or 0
 * bit 32: the set of those that are new
 * bit 48: the set of the negative ones */
#define FINE_PASSED(e) ((int) (e) >> 6 & 31)
#define FINE_NEEDED(e) ((int) (e) >> 12 & 31)
#define FINE_ENDS(e) ((uint32_t) (e) >> 20)
#define FINE_NEW(e) ((e) >> 32 & 0xffff)
#define FINE_NEGATIVE(e) ((e) >> 48)

#define fine_steps scan_steps[0]
_Static_assert(2 << FINE_BITS <= MOST_STEPS, "there is room for all tables");

INLINE uint64_t
fine_entry(uint64_t new, uint64_t negative, unsigned ends, int passed, int bits)
{
	return negative << 48 | new << 32 | (uint64_t) ends << 20 | (passed + (passed && ends)) << 12 | passed << 6 | bits;
}

/* The entries whose first code is this one. from: the entries for the bits behind it, n of them.
 * first: its own entry, with a coefficient */
INLINE void
fine_codes_behind(uint64_t *out, const uint64_t *from, int n, uint64_t first)
{
	const int passed = FINE_PASSED(first);
	for (int i = 0; i < n; i++) {
		const uint64_t others = from[i], ended = others >> 20 & 0xfff;
		const int fits = others && passed + FINE_PASSED(others) <= FINE_REACH;
		const uint64_t both = first + (others & 0xfff00fff) + (uint64_t) (FINE_PASSED(others) + (ended != 0)) * (1 << 12)
			+ ((others >> 32 & 0xffff) << passed << 32) + (others >> 48 << passed << 48);
		out[i] = fits ? both : first;
	}
}

/* ac: the table with one code for each entry. blocks: how many the scan has */
STEP void
fine_table(const uint32_t *ac, uint32_t blocks)
{
	if (blocks < (uint32_t) table_limits.fine) {
		memset(fine_steps, 0, sizeof(fine_steps));
		return;
	}
	fine_steps[1] = 0;
	for (int bits = 1; bits <= FINE_BITS; bits++) {
		uint64_t *const out = fine_steps + (1 << bits);
		/* An entry of `ac` is there for all bits that can follow its code. */
		for (int at = 0, step; at < 1 << bits; at += step) {
			const uint32_t e = ac[at << (AC_BITS - bits)];
			const int n = e & 63, value = VALUE_OF(e), rest = bits - n;
			step = 1;
			if (STEP_OF(e) == STEP_SLOW || rest < 0) {
				out[at] = 0;
				continue;
			}
			step = 1 << rest;
			if (STEP_OF(e) == STEP_END)
				for (int i = 0; i < step; i++)
					out[at + i] = value > rest ? 0 : fine_entry(0, 0, (1u << value) + (i >> (rest - value)), 0, n + value);
			else {
				const int passed = -STEP_OF(e);
				fine_codes_behind(out + at, fine_steps + step, step,
					fine_entry((uint64_t) (value != 0) << (passed - 1), (uint64_t) (value < 0) << (passed - 1), 0, passed, n));
			}
		}
	}
}
