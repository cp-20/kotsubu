/* Tables that find several codes at once in the scans of a progressive JPEG file. Most of these
 * codes are short: in the later scans, a coefficient that was zero until now gets the smallest
 * value. */
#pragma once
#include "jpeg-bits.h"

/* Making a table takes longer than it saves for less blocks than this. Then it stays empty, and
 * each code is read on its own. The test has small files, so it takes other numbers. */
typedef struct {
	int first, fine, rough;
} TableLimits;
#ifndef LANE_LIMITS
static const TableLimits table_limits = { .first = 4000, .fine = 1000, .rough = 4000 };
#else
static TableLimits table_limits;
#endif

/* The memory for them. No scan needs more than one kind. */
enum { MOST_STEPS = 1 << 11 };
#ifdef CBMC
/* The same memory without a union, whose facts CBMC loses when a loop changes it */
static uint64_t scan_steps[2][MOST_STEPS];
#define scan_pairs ((uint32_t (*)[1 << AC_BITS]) scan_steps)
#else
static union {
	/* There is one for each number of bits, one behind the other. That for n bits begins at 1 << n. */
	uint64_t steps[2][MOST_STEPS];
	uint32_t pairs[4][1 << AC_BITS];
} scan_tables;
#define scan_steps scan_tables.steps
#define scan_pairs scan_tables.pairs
#endif
_Static_assert(sizeof(uint32_t[4][1 << AC_BITS]) == sizeof(uint64_t[2][MOST_STEPS]), "both kinds have the same size");

/* Two first coefficients at once, or 0 if they don't fit into the bits of a look-up:
 * bit 0: how many bits to drop
 * bit 8: twelve bits for the second difference
 * bit 20: and for the first one */
#define PAIR_FIRST(e) ((int32_t) (e) >> 20)
#define PAIR_SECOND(e) ((int32_t) ((e) << 12) >> 20)

#ifdef CBMC
#include "proofs/memory/jpeg-initial.h"
#endif

/* values: the table with one of them for each entry. low: their scale there. blocks: how many the
 * scan has. Proof: separate; values; z3 */
STEP void
pair_table(uint32_t *t, const uint32_t *values, int low, uint32_t blocks)
PROMISE(
	needs(object(t, sizeof(*t) << AC_BITS) && object(values, sizeof(*values) << AC_BITS) && low >= 0 && low <= 13)
	writes(whole(t))
	gives(blocks >= (uint32_t) table_limits.first || t[PAIR_KEY] == 0)
	gives((t[PAIR_KEY] & 255) <= AC_BITS)
)
{
	memset(t, 0, sizeof(*t) << AC_BITS);
	if (blocks < (uint32_t) table_limits.first)
		return;
	/* An entry of `values` is there for all bits that can follow its code. */
	only_proof(unsigned source = PAIR_SIZE;)
	for (int at = 0, step; at < 1 << AC_BITS; at += step)
	LOOP(
		writes(at, step, source, whole(t))
		keeps(PAIR_STORED(t, values, low, source))
		keeps(at >= 0 && at < 2 << AC_BITS)
		lessens((2 << AC_BITS) - at)
	)
	{
		const uint32_t e = values[at];
		const int n = e & 63, rest = AC_BITS - n;
		step = 1;
		if (STEP_OF(e) == STEP_SLOW || rest <= 0)
			continue;
		step = 1 << rest;
		const uint32_t first = (uint32_t) (VALUE_OF(e) >> low) << 20 | n;
		/* These begin at a multiple of their number. So whatever is in a table, this stays inside. */
		uint32_t *const out = t + (at & -step);
		for (int i = 0; i < step; i++)
		LOOP(
			writes(i, source, whole(t))
			keeps(i >= 0 && i <= step)
			keeps(PAIR_STORED(t, values, low, source))
			lessens(step - i)
		)
		{
			const uint32_t second = values[i << n];
			if (STEP_OF(second) != STEP_SLOW && (int) (second & 63) <= rest) {
				only_proof(if (out + i == t + PAIR_KEY) source = (unsigned) at;)
				out[i] = first + (second & 63) + ((uint32_t) (VALUE_OF(second) >> low) << 20 >> 12);
			}
			only_proof(__CPROVER_assert(!PAIR_WORDS(e, second) || out[i] == PAIR_NUMBER(e, second, low),
				"both differences and both lengths fit the paired DC word");)
		}
	}
	only_proof(
		if (t[PAIR_KEY]) {
			const uint32_t e = values[source], same = values[PAIR_KEY];
			__CPROVER_assert(e != same || t[PAIR_KEY] == PAIR_NUMBER(same, values[PAIR_BEHIND(PAIR_KEY, same)], low),
				"when the first entry repeats it gives exactly the two codes of this key");
		}
	)
}

enum {
	FINE_BITS = 10,                /* for a look-up */
	FINE_REACH = 16,               /* coefficients that an entry passes at most */
};
/* How many zeros a code from a table passes in front of its coefficient. Whatever is in the table,
 * that's at most 15. */
#define ZEROS_OF(e) ((int) (~(e) >> 6 & 15))

/* An entry of the table for these scans, or 0 if its first code is too long for it:
 * bit 0: how many bits to drop
 * bit 6: how many coefficients it passes, less one. So each look-up gets ahead, whatever is in a table.
 * bit 12: the same, but not less one, and one more if blocks end behind them. 0 if there is only an end
 * bit 20: how many blocks end behind them, with this one, or 0
 * bit 32: the set of those that are new
 * bit 48: the set of the negative ones */
#define FINE_PASSED(e) (((int) (e) >> 6 & 31) + 1)
#define FINE_NEEDED(e) ((int) (e) >> 12 & 31)
#define FINE_ENDS(e) ((uint32_t) (e) >> 20)
#define FINE_NEW(e) ((e) >> 32 & 0xffff)
#define FINE_NEGATIVE(e) ((e) >> 48)

#define fine_steps scan_steps[0]
_Static_assert(2 << FINE_BITS <= MOST_STEPS, "there is room for all tables");

/* What an entry says, in promises. passed: 0 if there is only an end, or nothing */
#define FINE_HAS(r, new, negative, ends, passed, bits) (FINE_NEW(r) == (new) && FINE_NEGATIVE(r) == (negative) && FINE_ENDS(r) == (ends) && \
	((r) & 63) == (uint64_t) (bits) && FINE_NEEDED(r) == (passed) + ((passed) && (ends)) && (!(passed) || FINE_PASSED(r) == (passed)))
#define FINE_ALL(r) (FINE_NEEDED(r) ? FINE_PASSED(r) : 0)
/* Only coefficients that it passes are new, and only new ones are negative. This is true for an entry
 * of its own, and for a sum if it is true for what is behind the first code. So it's true for all. */
#define FINE_CLEAN(r) (!(FINE_NEW(r) >> FINE_ALL(r)) && !(FINE_NEGATIVE(r) & ~FINE_NEW(r)) && \
	FINE_NEEDED(r) == FINE_ALL(r) + (FINE_ALL(r) && FINE_ENDS(r)))
/* The bit for the coefficient of a code */
#define NEW_BIT(e) ((uint64_t) (VALUE_OF(e) != 0) << ZEROS_OF(e))
#define NEGATIVE_BIT(e) ((uint64_t) (VALUE_OF(e) < 0) << ZEROS_OF(e))
/* An entry with code e in front has the codes behind it, too, if all of them fit in. Then it says the
 * sum of both. */
#define FINE_JOINS(e, behind) ((behind) && ZEROS_OF(e) + 1 + FINE_ALL(behind) <= FINE_REACH && ((e) & 63) + ((behind) & 63) <= FINE_BITS)
#define FINE_SUM(r, e, behind) (FINE_JOINS(e, behind) ? \
	FINE_HAS(r, NEW_BIT(e) | FINE_NEW(behind) << (ZEROS_OF(e) + 1), NEGATIVE_BIT(e) | FINE_NEGATIVE(behind) << (ZEROS_OF(e) + 1), \
		FINE_ENDS(behind), ZEROS_OF(e) + 1 + FINE_ALL(behind), ((e) & 63) + ((behind) & 63)) : \
	FINE_HAS(r, NEW_BIT(e), NEGATIVE_BIT(e), 0, ZEROS_OF(e) + 1, (e) & 63))
/* How many blocks end: more of the next bits tell it. `rest` of them are there behind the code. */
#define ENDS_SAY(next, rest, more) ((1u << (more)) + (((next) & ((1u << (rest)) - 1)) >> ((rest) - (more))))
#define MORE_OF(e) (VALUE_OF(e) & 15)
/* All together. e: the first code of the next bits. behind: the entry for those behind it */
#define FINE_RIGHT(r, e, bits, next, behind) (!((e) & 63) || (int) ((e) & 63) > (bits) ? (r) == 0 : \
	STEP_OF(e) != STEP_END ? !FINE_CLEAN(behind) || (FINE_SUM(r, e, behind) && FINE_CLEAN(r)) : \
	(int) ((e) & 63) + MORE_OF(e) > (bits) ? (r) == 0 : \
	FINE_HAS(r, 0, 0, ENDS_SAY(next, (bits) - (int) ((e) & 63), MORE_OF(e)), 0, (int) ((e) & 63) + MORE_OF(e)))
/* Where the entry for the bits behind a code is */
#define BEHIND_AT(e, bits, next) (!((e) & 63) || (int) ((e) & 63) > (bits) ? 1 : (1u << ((bits) - (int) ((e) & 63))) + ((next) & ((1u << ((bits) - (int) ((e) & 63))) - 1)))
/* This is true for any next bits, and for any number of them, except for 0. */
#ifdef CBMC
anything(any_scan_bits);
anything(any_level);
#endif
#define THE_BITS (any_scan_bits >= 0 && any_scan_bits < 1 << AC_BITS)
#define NEXT_OF(bits) ((uint32_t) (any_scan_bits & ((1 << (bits)) - 1)))
#define CODE_AT(ac, bits) (ac)[NEXT_OF(bits) << (AC_BITS - (bits))]
/* What an entry in a table of the levels up to this one has to be. The entries for the bits behind its
 * first code are in a level below. right: FINE_RIGHT, or the same for the other table */
#define LEVEL_IS(right, t, ac, upto, ...) (!THE_BITS || any_level < 1 || any_level > (upto) || \
	right((t)[(1u << (any_level & 15)) + NEXT_OF(any_level & 15)], CODE_AT(ac, any_level & 15), any_level, NEXT_OF(any_level & 15), \
		(t)[BEHIND_AT(CODE_AT(ac, any_level & 15), any_level, NEXT_OF(any_level & 15))], ##__VA_ARGS__))
#define FINE_TABLE(ac, upto) (fine_steps[1] == 0 && LEVEL_IS(FINE_RIGHT, fine_steps, ac, upto))

INLINE uint64_t
fine_entry(uint32_t new, uint32_t negative, uint32_t ends, int passed, int bits)
PROMISE(
	needs(new < 1 << 16 && negative < 1 << 16 && ends < 1 << 12 && passed >= 0 && passed <= FINE_REACH && bits >= 0 && bits <= FINE_BITS)
	writes()
	gives(FINE_HAS(returned, new, negative, ends, passed, bits))
)
{
	return (uint64_t) (negative << 16 | new) << 32 | (ends << 20 | (uint32_t) (passed + (passed && ends)) << 12 | (uint32_t) (passed - (passed > 0)) << 6 | (uint32_t) bits);
}

/* An entry for a code with a coefficient. behind: what the bits behind it tell */
INLINE uint64_t
fine_sum(uint32_t e, uint64_t behind)
PROMISE(
	needs((e & 63) <= FINE_BITS && (e & 63))
	writes()
	gives(!FINE_CLEAN(behind) || (FINE_SUM(returned, e, behind) && FINE_CLEAN(returned)))
)
{
	const int bits = e & 63, run = ZEROS_OF(e), value = VALUE_OF(e);
	const uint32_t new = (uint32_t) (value != 0) << run, negative = (uint32_t) (value < 0) << run;
	const int passed = run + 1, more = FINE_NEEDED(behind) ? FINE_PASSED(behind) : 0, all = bits + (int) (behind & 63);
	if (!behind || passed + more > FINE_REACH || all > FINE_BITS)
		return fine_entry(new, negative, 0, passed, bits);
	return fine_entry(new | (FINE_NEW(behind) << passed & 0xffff), negative | (FINE_NEGATIVE(behind) << passed & 0xffff), FINE_ENDS(behind), passed + more, all);
}

/* The entry for `bits` bits, the next ones. e: the first code of them, from the table with a single
 * code for each entry */
INLINE uint64_t
fine_step(uint32_t e, int bits, uint32_t next)
PROMISE(
	needs(bits >= 1 && bits <= FINE_BITS && next < 1u << bits)
	writes()
	gives(FINE_RIGHT(returned, e, bits, next, fine_steps[BEHIND_AT(e, bits, next)]))
)
{
	const int n = e & 63, more = VALUE_OF(e) & 15, rest = bits - n;
	if (!n || rest < 0)
		return 0;
	const uint32_t behind = next & ((1u << rest) - 1);
	if (STEP_OF(e) != STEP_END)
		return fine_sum(e, fine_steps[(1u << rest) + behind]);
	return more > rest ? 0 : fine_entry(0, 0, (1u << more) + (behind >> (rest - more)), 0, n + more);
}

/* The table for this number of bits. ac: the one with a single code for each entry, which is
 * there for all bits that can follow it */
INLINE void
fine_level(const uint32_t *ac, int bits)
PROMISE(
	needs(object(ac, sizeof(*ac) << AC_BITS) && bits >= 1 && bits <= FINE_BITS)
	needs(FINE_TABLE(ac, bits - 1))
	writes(whole(scan_steps))
	gives(FINE_TABLE(ac, bits))
)
{
	for (int i = 0; i < 1 << bits; i++)
	LOOP(
		writes(i, whole(scan_steps))
		keeps(i >= 0 && i <= 1 << bits)
		keeps(FINE_TABLE(ac, any_level == bits && (int) NEXT_OF(bits) >= i ? 0 : bits))
		lessens((1 << bits) - i)
	)
		fine_steps[(1 << bits) + i] = fine_step(ac[i << (AC_BITS - bits)], bits, i);
}

/* blocks: how many the scan has */
STEP void
fine_table(const uint32_t *ac, uint32_t blocks)
PROMISE(
	needs(object(ac, sizeof(*ac) << AC_BITS))
	writes(whole(scan_steps))
	gives(blocks < (uint32_t) table_limits.fine ? !THE_BITS || fine_steps[(1 << FINE_BITS) + NEXT_OF(FINE_BITS)] == 0 : FINE_TABLE(ac, FINE_BITS))
)
{
	if (blocks < (uint32_t) table_limits.fine) {
		memset(fine_steps, 0, sizeof(fine_steps));
		return;
	}
	fine_steps[1] = 0;
	for (int bits = 1; bits <= FINE_BITS; bits++)
	LOOP(
		writes(bits, whole(scan_steps))
		keeps(bits >= 1 && bits <= FINE_BITS + 1 && FINE_TABLE(ac, bits - 1))
		lessens(FINE_BITS + 1 - bits)
	)
		fine_level(ac, bits);
}

#ifdef CBMC
/* A look-up with several codes gives the same as reading the first one, and then those behind it.
 * k: the next coefficient. stop: the end of the block */
void
jpeg_fine_codes(uint32_t e, uint64_t behind, int k, int stop, uint64_t new, uint64_t negative)
PROMISE(
	needs((e & 63) && (e & 63) <= FINE_BITS && FINE_CLEAN(behind) && FINE_JOINS(e, behind) && (FINE_NEEDED(behind) || FINE_ENDS(behind)))
	needs(k >= 1 && k < stop && stop <= 64)
	writes()
)
{
	const uint64_t both = fine_sum(e, behind);
	if (k + FINE_NEEDED(both) > stop)
		return;
	const int next = k + ZEROS_OF(e) + 1;
	__CPROVER_assert(next < stop && next + FINE_NEEDED(behind) <= stop, "the block goes on behind the first code");
	__CPROVER_assert((both & 63) == (e & 63) + (behind & 63) && FINE_ENDS(both) == FINE_ENDS(behind), "the same bits are used, and the same blocks end");
	__CPROVER_assert(FINE_ENDS(both) || k + FINE_PASSED(both) == next + FINE_PASSED(behind), "the next coefficient is the same");
	__CPROVER_assert((new | FINE_NEW(both) << k) == (new | NEW_BIT(e) << k | (FINE_NEEDED(behind) ? FINE_NEW(behind) << (next & 63) : 0)), "the same ones are new");
	__CPROVER_assert((negative | FINE_NEGATIVE(both) << k) == (negative | NEGATIVE_BIT(e) << k | (FINE_NEEDED(behind) ? FINE_NEGATIVE(behind) << (next & 63) : 0)), "and negative");
}
#endif

/* The first bits of the coefficients, but not the lowest ones. Here an entry has up to two of
 * them. It is 0 if its first code is too long for it, or if too many blocks end:
 * bit 0: how many bits to drop
 * bit 6: how many zeros are in front of the first coefficient
 * bit 13: how many coefficients are in front of the second one, or the same again if there is only one
 * bit 20: how many coefficients it passes, and one more if blocks end behind them. 0 if there is only an end
 * bit 26: how many blocks end behind them, with this one, or 0
 * bit 32: the first coefficient
 * bit 48: the second one, or the first one again */
enum { ROUGH_BITS = 11, NOWHERE = 64, ROUGH_ENDED = 1 << 6 };
#define ROUGH_FIRST(e) ((int) (e) >> 6 & 127)
#define ROUGH_SECOND(e) ((int) (e) >> 13 & 127)
#define ROUGH_NEEDED(e) ((int) (e) >> 20 & 63)
#define ROUGH_ENDS(e) ((uint32_t) (e) >> 26)
/* Those with a single coefficient for all numbers of bits, and the one for look-ups */
enum { SINGLES, PAIRS };
#define rough_steps scan_steps[PAIRS]
_Static_assert(1 << ROUGH_BITS <= MOST_STEPS && (int) ROUGH_BITS == AC_BITS, "there is room for all tables");

/* What an entry says, in promises. needed: 0 if there is only an end, or nothing */
#define ROUGH_VALUE(r) ((uint32_t) ((r) >> 32))
#define ROUGH_HAS(r, values, first, second, needed, ends, bits) (ROUGH_VALUE(r) == (values) && ROUGH_FIRST(r) == (first) && ROUGH_SECOND(r) == (second) && \
	ROUGH_NEEDED(r) == (int) (needed) && ROUGH_ENDS(r) == (ends) && ((r) & 63) == (uint64_t) (bits))
#define TWICE(value) ((uint32_t) (value) << 16 | (uint32_t) (value))
/* One that has a single code, or nothing */
#define ROUGH_SINGLE(r) ((r) == 0 || (!ROUGH_NEEDED(r) ? ROUGH_ENDS(r) > 0 && ROUGH_VALUE(r) == 0 : \
	ROUGH_FIRST(r) == ROUGH_SECOND(r) && ROUGH_FIRST(r) <= 15 && ROUGH_NEEDED(r) == ROUGH_FIRST(r) + 1 + (ROUGH_ENDS(r) > 0) && ROUGH_VALUE(r) == TWICE(ROUGH_VALUE(r) & 0xffff)))
/* An entry with code e in front has the end behind it, and also another coefficient if there is room
 * for that and neither of them is 0. */
#define ROUGH_JOINS(e, behind, two) ((behind) && ((e) & 63) + ((behind) & 63) <= ROUGH_BITS && (!ROUGH_NEEDED(behind) || ((two) && (e) >> 16 && ROUGH_VALUE(behind))))
#define ROUGH_SUM(r, e, behind, two) (!ROUGH_JOINS(e, behind, two) ? \
	ROUGH_HAS(r, TWICE((e) >> 16), ZEROS_OF(e), ZEROS_OF(e), ZEROS_OF(e) + 1, 0, (e) & 63) : !ROUGH_NEEDED(behind) ? \
	ROUGH_HAS(r, TWICE((e) >> 16), ZEROS_OF(e), ZEROS_OF(e), ZEROS_OF(e) + 2, ROUGH_ENDS(behind), ((e) & 63) + ((behind) & 63)) : \
	ROUGH_HAS(r, ROUGH_VALUE(behind) << 16 | (e) >> 16, ZEROS_OF(e), ZEROS_OF(e) + 1 + ROUGH_FIRST(behind), ZEROS_OF(e) + 1 + ROUGH_NEEDED(behind), \
		ROUGH_ENDS(behind), ((e) & 63) + ((behind) & 63)))
#define ROUGH_RIGHT(r, e, bits, next, behind, two) (!((e) & 63) || (int) ((e) & 63) > (bits) ? (r) == 0 : \
	STEP_OF(e) != STEP_END ? !ROUGH_SINGLE(behind) || (ROUGH_SUM(r, e, behind, two) && ((two) || ROUGH_SINGLE(r))) : \
	(int) ((e) & 63) + MORE_OF(e) > (bits) || 2 << MORE_OF(e) > ROUGH_ENDED ? (r) == 0 : \
	ROUGH_HAS(r, 0, NOWHERE, NOWHERE, 0, ENDS_SAY(next, (bits) - (int) ((e) & 63), MORE_OF(e)), (int) ((e) & 63) + MORE_OF(e)))
#define SINGLES_TABLE(ac, upto) (scan_steps[SINGLES][1] == 0 && LEVEL_IS(ROUGH_RIGHT, scan_steps[SINGLES], ac, upto, 0))
#define PAIR_IS(ac) (!THE_BITS || ROUGH_RIGHT(rough_steps[any_scan_bits], (ac)[any_scan_bits], ROUGH_BITS, (uint32_t) any_scan_bits, \
	scan_steps[SINGLES][BEHIND_AT((ac)[any_scan_bits], ROUGH_BITS, (uint32_t) any_scan_bits)], 1))

#ifdef CBMC
#include "proofs/memory/jpeg-early.h"
#endif

/* first, second: where they are. values: what they are, with the first one in the lower half */
INLINE uint64_t
rough_entry(uint32_t values, int first, int second, uint32_t ends, int bits)
PROMISE(
	needs(first >= 0 && first <= NOWHERE && second >= 0 && second <= NOWHERE && (second < 32 || second == NOWHERE))
	needs(ends < ROUGH_ENDED && bits >= 0 && bits <= ROUGH_BITS)
	writes()
	gives(ROUGH_HAS(returned, values, first, second, second == NOWHERE ? 0 : second + 1 + (ends > 0), ends, bits))
)
{
	const uint32_t needed = second == NOWHERE ? 0 : second + 1 + (ends > 0);
	return (uint64_t) values << 32 | (ends << 26 | needed << 20 | (uint32_t) second << 13 | (uint32_t) first << 6 | (uint32_t) bits);
}

/* An entry for a code with a coefficient. behind: the one with a single code for the bits behind it.
 * two: whether there is room for its coefficient */
INLINE uint64_t
rough_sum(uint32_t e, uint64_t behind, int two)
PROMISE(
	needs((e & 63) <= ROUGH_BITS && (e & 63))
	writes()
	gives(!ROUGH_SINGLE(behind) || EARLY_GROUP(returned))
	gives(!ROUGH_SINGLE(behind) || (ROUGH_SUM(returned, e, behind, two) && (two || ROUGH_SINGLE(returned))))
)
{
	const int bits = e & 63, run = ZEROS_OF(e), all = bits + (int) (behind & 63);
	const uint32_t value = e >> 16, second = behind >> 32 & 0xffff, twice = value << 16 | value;
	if (all > ROUGH_BITS || !behind)
		return rough_entry(twice, run, run, 0, bits);
	if (!ROUGH_NEEDED(behind))
		return rough_entry(twice, run, run, ROUGH_ENDS(behind), all);
	if (two && value && second)
		return rough_entry(second << 16 | value, run, run + 1 + (ROUGH_FIRST(behind) & 15), ROUGH_ENDS(behind), all);
	return rough_entry(twice, run, run, 0, bits);
}

#ifdef CBMC
/* The same for these entries: reading the first code, and then the one behind it, gives the same. */
void
jpeg_rough_codes(uint32_t e, uint64_t behind, int k, int stop)
PROMISE(
	needs((e & 63) && (e & 63) <= ROUGH_BITS && ROUGH_SINGLE(behind) && ROUGH_JOINS(e, behind, 1))
	needs(k >= 1 && k < stop && stop <= 64)
	writes()
)
{
	const uint64_t both = rough_sum(e, behind, 1);
	if (k + ROUGH_NEEDED(both) > stop)
		return;
	const int next = k + ZEROS_OF(e) + 1, two = ROUGH_NEEDED(behind) > 0;
	__CPROVER_assert(next < stop && next + ROUGH_NEEDED(behind) <= stop, "the block goes on behind the first code");
	__CPROVER_assert((both & 63) == (e & 63) + (behind & 63) && ROUGH_ENDS(both) == ROUGH_ENDS(behind), "the same bits are used, and the same blocks end");
	__CPROVER_assert(k + ROUGH_FIRST(both) == next - 1 && (ROUGH_VALUE(both) & 0xffff) == e >> 16, "the first coefficient is the same");
	__CPROVER_assert(k + ROUGH_SECOND(both) == (two ? next + ROUGH_FIRST(behind) : next - 1), "the second one is at the same place, if there is one");
	__CPROVER_assert(ROUGH_VALUE(both) >> 16 == (two ? ROUGH_VALUE(behind) & 0xffff : e >> 16), "and has the same value");
}
#endif

/* The entry for `bits` bits, the next ones. e: the first code of them, from the table with a single
 * code for each entry. two: whether it can have two coefficients */
INLINE uint64_t
rough_step(uint32_t e, int bits, uint32_t next, int two)
PROMISE(
	needs(bits >= 1 && bits <= ROUGH_BITS && next < 1u << bits)
	writes()
	gives(!returned || !ROUGH_SINGLE(scan_steps[SINGLES][BEHIND_AT(e, bits, next)]) || EARLY_GROUP(returned))
	gives(ROUGH_RIGHT(returned, e, bits, next, scan_steps[SINGLES][BEHIND_AT(e, bits, next)], two))
)
{
	const int n = e & 63, more = VALUE_OF(e) & 15, rest = bits - n;
	if (!n || rest < 0)
		return 0;
	const uint32_t behind = next & ((1u << rest) - 1);
	if (STEP_OF(e) != STEP_END)
		return rough_sum(e, scan_steps[SINGLES][(1u << rest) + behind], two);
	return more > rest || 2 << more > ROUGH_ENDED ? 0 : rough_entry(0, NOWHERE, NOWHERE, (1u << more) + (behind >> (rest - more)), n + more);
}

/* The table with single coefficients for this number of bits. ac: the one with a single code for
 * each entry, which is there for all bits that can follow it */
INLINE void
singles_level(const uint32_t *ac, int bits)
PROMISE(
	needs(object(ac, sizeof(*ac) << AC_BITS) && bits >= 1 && bits < ROUGH_BITS)
	needs(SINGLES_TABLE(ac, bits - 1))
	writes(whole(scan_steps))
	gives(SINGLES_TABLE(ac, bits))
)
{
	for (int i = 0; i < 1 << bits; i++)
	LOOP(
		writes(i, whole(scan_steps))
		keeps(i >= 0 && i <= 1 << bits)
		keeps(SINGLES_TABLE(ac, any_level == bits && (int) NEXT_OF(bits) >= i ? 0 : bits))
		lessens((1 << bits) - i)
	)
		scan_steps[SINGLES][(1 << bits) + i] = rough_step(ac[i << (AC_BITS - bits)], bits, i, 0);
}

STEP void
rough_table(const uint32_t *ac, uint32_t blocks)
PROMISE(
	needs(object(ac, sizeof(*ac) << AC_BITS))
	writes(whole(scan_steps))
	gives(blocks < (uint32_t) table_limits.rough ? !THE_BITS || rough_steps[any_scan_bits] == 0 : SINGLES_TABLE(ac, ROUGH_BITS - 1) && PAIR_IS(ac))
)
{
	if (blocks < (uint32_t) table_limits.rough) {
		memset(rough_steps, 0, sizeof(rough_steps));
		return;
	}
	scan_steps[SINGLES][1] = 0;
	for (int bits = 1; bits < ROUGH_BITS; bits++)
	LOOP(
		writes(bits, whole(scan_steps))
		keeps(bits >= 1 && bits <= ROUGH_BITS && SINGLES_TABLE(ac, bits - 1))
		lessens(ROUGH_BITS - bits)
	)
		singles_level(ac, bits);
	for (int i = 0; i < 1 << ROUGH_BITS; i++)
	LOOP(
		writes(i, bytes(rough_steps, sizeof(rough_steps)))
		keeps(i >= 0 && i <= 1 << ROUGH_BITS && SINGLES_TABLE(ac, ROUGH_BITS - 1) && (!THE_BITS || any_scan_bits >= i || PAIR_IS(ac)))
		lessens((1 << ROUGH_BITS) - i)
	)
		rough_steps[i] = rough_step(ac[i], ROUGH_BITS, i, 1);
}
