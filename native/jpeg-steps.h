/* Tables for reading a sequential scan at several places at once, see
 * jpeg-lanes.h */
#pragma once
#include "jpeg-bits.h"

/* A lane is a place in the data and what is known about it, in one number.
 * Each lookup takes the number that it finds from it:
 *
 *   bits 0-7    room for the shifts of a round, all ones at its start
 *   bits 8-14   127 minus the coefficients of the block so far
 *   bits 15-20  the number of the block, counted up from its place in an MCU
 *   bits 21-22  what comes next in the block, see below
 *   bit 23      set, unless this round has passed a value that is in no table
 *   bits 24-42  the bit in memory that is AHEAD places in front of the next one
 *
 * So a step has 32 bits, and many of them fit into the first cache. If the values
 * of the other coefficients are needed, too, the entries are larger anyway, and
 * steps have 64 bits. Numbers begin with bits 8-23 from above then:
 *
 *   bits 0-15   the same
 *   bits 16-31  the sum of the first coefficients
 *   bits 32-44  room for the shifts
 *   bits 45-63  the bit in memory
 *
 * The data is in reverse order, so that places count down. It's inverted, too.
 * A lookup also drops its bits from a word, all of them when a block ends. The
 * word is zero then, which stands for a code of only ones. That doesn't exist,
 * so its entry is zero, too: nothing happens until the next round.
 *
 * A shift takes only the lowest six bits, so it can use a whole step or its upper
 * half. Those halves are numbers without a sign, although they can stand for
 * negative ones. What they borrow comes from the place, because a step with 32 bits
 * always drops at least one bit then, or from the room for the shifts. */
enum {
	LANES = 4,
	ROUNDS = 48,                   /* in a turn. A block's number has to stay below 64. */
	WINDOW = 12,                   /* the bits that a lookup sees */
	AHEAD = 55,
	MOST_SHIFT = 22,               /* a lookup drops up to as many, except at the end of a round */
	LATER = 8,
	SHOWN = 8,                     /* coefficients of a lookup that can have values */
	MOST_LARGE = 7,                /* values with more than eight bits in a slot */
	/* A lookup passes up to so many coefficients. See below why. */
	MOST_PASSED = 21,
	AT_LEFT = 8, AT_BLOCK = 15, AT_KIND = 21, AT_PLAIN = 23, AT_PLACE = 24,
	WIDE_SUM = 16, WIDE_ROOM = 32, WIDE_PLACE = 45,
	LONG_CHANGE = -32768,          /* a first coefficient that isn't in its table */
};
FITS(2 * MOST_SHIFT + WINDOW, AHEAD + 1);
FITS(3 * 63, (1 << AT_LEFT) - 1);
FITS(3 * 64, (1 << (WIDE_PLACE - WIDE_ROOM)) - 1);

/* A block starts, then its codes follow. The other kinds are the rest of a
 * long code, and the last LATER bits of a value. */
enum { NEXT_BLOCK = 1 << AT_BLOCK, KIND = 1 << AT_KIND, PLAIN = 1 << AT_PLAIN, LEFT_MASK = 127 << AT_LEFT };
/* This bit is set until a block has all of its 64 coefficients, so also at the
 * start of each round. The three lookups of a round pass no more of them than it
 * stands for. That can't lead below zero, which would set it again. So the end of
 * the round sees that the block is full. */
#define OPEN 64u
FITS(3 * MOST_PASSED, OPEN);
/* The values of a lookup go up to SHOWN - 1 bytes in front of the place of its
 * first one. The third lookup can start behind the end of a block, but doesn't
 * reach what is at the start of the slot, see large_value(). */
FITS(1 + 2 * MOST_LARGE + SHOWN - 1 + 2 * MOST_PASSED, OPEN);
/* For the lower half of a number, as it is with narrow tables */
#define LEFT_OF(low) ((uint32_t) (low) >> AT_LEFT & 127)
#define BLOCK_OF(low) ((uint32_t) (low) >> AT_BLOCK & 63)
#define KIND_OF(low) ((uint32_t) (low) >> AT_KIND & 3)
/* The number of the block and what comes next in it */
#define INDEX_OF(low) ((uint32_t) (low) >> AT_BLOCK & 255)
/* What that is for a number with wide tables */
#define WIDE_LOW(x) ((uint32_t) (x) << AT_LEFT)

INLINE uint64_t
new_step(int shift, int bits, int passed, uint32_t more, int wide)
{
	const uint32_t low = ((uint32_t) passed << AT_LEFT) - more;
	return wide ? (uint64_t) bits << WIDE_PLACE | (uint64_t) shift << WIDE_ROOM | (uint32_t) ((int32_t) low >> AT_LEFT) :
		((uint32_t) bits << AT_PLACE) + low + shift;
}

/* Two steps in one. Their halves don't change each other. */
INLINE uint64_t
both_steps(uint64_t a, uint64_t b)
{
	return ((a >> 32) + (b >> 32)) << 32 | (uint32_t) (a + b);
}

/* What takes a change of a first coefficient away from a sum, so that a step adds
 * it. There are only sums with wide tables. */
INLINE uint64_t
first_change(int change, int wide)
{
	return wide ? (uint32_t) -change << WIDE_SUM : 0;
}

/* The next code isn't in the table: drop the word, but stay in front of it. */
#define UNKNOWN new_step(63, 0, 0, 0, wide)

/* There is a table for each kind, one behind the other. They are narrow or
 * wide. A wide one is for when the other coefficients are needed. Its entries
 * have 16 bytes: first the values of up to eight coefficients, with the next
 * one in the highest byte, and then the step. A value that can't be there has
 * its size in its place, or in the lowest byte if that is too far. */
#define ENTRIES(n) ((size_t) (n) << 2 * wide)

enum { TABLE = 1 << WINDOW };

/* In promises: n entries. As many belong to a code, so that's a power of two. */
#define NEW_ENTRIES(t, n) bytes(t, sizeof(*(t)) * ENTRIES(n))
#define SOME_ENTRIES(t, n) \
	needs(ONE_WIDTH && (n) >= 1 && (n) <= TABLE && !((n) & ((n) - 1)) && (wide == 0 || wide == 1) && object(t, sizeof(*(t)) * ENTRIES(n)))
/* A function fills all of a table. For its proof and those of functions which call it with all of their own
 * table, that is an object. CBMC handles one as a whole much faster than its bytes one by one. */
#ifdef OWN_TABLES
#define ALL_ENTRIES(t, n) whole(t)
#define OWN_TABLE(t, n) needs(__CPROVER_POINTER_OFFSET(t) == 0 && __CPROVER_OBJECT_SIZE(t) == sizeof(*(t)) * ENTRIES(n))
#else
#define ALL_ENTRIES NEW_ENTRIES
#define OWN_TABLE(t, n)
#endif
/* A loop over them which writes 16 bytes at a time, if there are as many. A promise is about one
 * of them, which has this property as soon as it's written. */
#define FEW_ENTRIES(n) (ENTRIES(n) < 4)
#define FILL_ENTRIES(i, t, n, ...) for (int i = 0; i < (int) ENTRIES(n); i += 4) LOOP( \
	writes(i, NEW_ENTRIES(t, n)) \
	keeps(i >= 0 && i <= (int) ENTRIES(n) && !(i & 3)) \
	keeps(i <= (int) ENTRIES(seen_entry) || !SEEN_IN(n) || (__VA_ARGS__)) \
	lessens((int) ENTRIES(n) - i) \
)
/* and one for up to two entries of a narrow table */
#define FILL_FEW(i, t, n, ...) for (int i = 0; i < n; i++) LOOP( \
	writes(i, NEW_ENTRIES(t, n)) \
	keeps(i >= 0 && i <= n) \
	keeps(i <= seen_entry || !SEEN_IN(n) || (__VA_ARGS__)) \
	lessens(n - i) \
)

/* Some proofs are easier for one width of a table at a time. */
#ifdef WIDE_TABLE
#define ONE_WIDTH ((wide) == WIDE_TABLE)
#define KNOW_WIDTH() (wide = WIDE_TABLE)
#else
#define ONE_WIDTH 1
#define KNOW_WIDTH() ((void) 0)
#endif

#ifdef CBMC
#include "proofs/memory/lane-tables.h"
#else
#define SEE_ENTRY(i) ((void) 0)
#define SEE_PLACE(...) ((void) 0)
#define SAYS_ONE() ((void) 0)
#define UNSEEN_SIZE(n) (n)
#define SAYS_LANE_CODE(...) ((void) 0)
#define SAYS_FIRST_CODE(...) ((void) 0)
#define SAYS_OWN_SHOWN(...) ((void) 0)
#define SAYS_STEP_KNOWN(...) ((void) 0)
#define SAYS_REST_NUMBER(...) ((void) 0)
#endif

/* An entry, as often as it fits into 16 bytes */
INLINE vec
entry_of(uint64_t values, uint64_t step, int wide)
{
	return wide ? wasm_u64x2_make(values, step) : wasm_u32x4_splat(step);
}

/* The step of an entry */
INLINE uint64_t
step_of(const uint32_t *entry, int wide)
{
	return wide ? eight_bytes((const uint8_t *) (entry + 2)) : *entry;
}

/* Proof: values; separate; cases WIDE_TABLE */
INLINE void
fill_steps(uint32_t *out, int n, uint64_t values, uint64_t e, int wide)
PROMISE(SOME_ENTRIES(out, n) writes(NEW_ENTRIES(out, n)) gives(!SEEN_IN(n) || ENTRY_IS(out, seen_entry, e, values, wide)))
{
	KNOW_WIDTH();
	const vec v = entry_of(values, e, wide);
	if (FEW_ENTRIES(n))
		FILL_FEW(i, out, n, ENTRY_IS(out, seen_entry, e, values, wide))
			out[i] = e;
	else
		FILL_ENTRIES(i, out, n, ENTRY_IS(out, seen_entry, e, values, wide))
			wasm_v128_store(out + i, v);
}

/* The same for all entries of a table, without values. Proof: own-tables; values; z3; separate; cases WIDE_TABLE */
INLINE void
fill_table(uint32_t *out, uint64_t e, int wide)
PROMISE(SOME_ENTRIES(out, TABLE) OWN_TABLE(out, TABLE) writes(ALL_ENTRIES(out, TABLE)) gives(!SEEN_IN(TABLE) || ENTRY_IS(out, seen_entry, e, 0, wide)))
{
	KNOW_WIDTH();
	const vec v = entry_of(0, e, wide);
	for (int i = 0; i < (int) ENTRIES(TABLE); i += 4)
	LOOP(
		writes(i, ALL_ENTRIES(out, TABLE))
		keeps(i >= 0 && i <= (int) ENTRIES(TABLE) && !(i & 3))
		keeps(i <= (int) ENTRIES(seen_entry) || !SEEN_IN(TABLE) || ENTRY_IS(out, seen_entry, e, 0, wide))
		lessens((int) ENTRIES(TABLE) - i)
	)
		wasm_v128_store(out + i, v);
}

/* What the entries for some bits have at most: coefficients that they pass,
 * and those that can have values */
typedef struct { uint8_t passed, reach; } Most;

/* The coefficients that a step passes. If it also changes something else, that
 * doesn't matter here. */
INLINE int
passed_by(uint64_t step, int wide)
{
	return LEFT_OF(wide ? WIDE_LOW(step) : step);
}

/* In promises: what an entry gets, and if `most` is right for the one that it comes from */
#define MOST_COPIED (!MOST_HOLDS(most, STEP_IN(from, seen_entry, wide), SHOWN_IN(from, seen_entry), wide) || COPIED)
#define COPIED COPY_IS(out, seen_entry, passed, values, first, STEP_IN(from, seen_entry, wide), SHOWN_IN(from, seen_entry), wide)

/* n entries like those in `from`, but behind another step with a value and the
 * coefficients that it passes. Where that gets too much, take only this step.
 * Proof: open-steps; values; separate; cases WIDE_TABLE */
INLINE void
copy_steps(uint32_t *out, const uint32_t *from, int n, Most most, int passed, uint64_t values, uint64_t first, int wide)
PROMISE(SOME_ENTRIES(out, n) SOME_ENTRIES(from, n) needs(passed >= 0 && passed <= 16) writes(NEW_ENTRIES(out, n))
	needs(wide ? VALUES_FIT(values, passed) : first <= ~0u)
	gives(!SEEN_IN(n) || MOST_COPIED))
{
	KNOW_WIDTH();
	const vec add = entry_of(values, first, wide);
	/* the bytes of coefficients that don't fit in */
	const uint64_t low = passed < SHOWN ? ((uint64_t) 1 << 8 * passed) - 1 : ~(uint64_t) 0;
	if (most.passed + passed > MOST_PASSED)
		for (int i = 0; i < n; i++)
		LOOP(writes(i, NEW_ENTRIES(out, n)) keeps(i >= 0 && i <= n) keeps(i <= seen_entry || !SEEN_IN(n) || COPIED) lessens(n - i))
		{
			const uint64_t e = step_of(from + ENTRIES(i), wide);
			const uint64_t shown = wide ? eight_bytes((const uint8_t *) (from + ENTRIES(i))) : 0;
			const int alone = passed_by(e, wide) + passed > MOST_PASSED || shown & low;
			const uint64_t step = alone ? first : both_steps(first, e);
			if (wide) {
				const uint64_t both = alone || passed >= SHOWN ? values : values + (shown >> 8 * passed);
				memcpy(out + ENTRIES(i), &both, 8);
				memcpy(out + ENTRIES(i) + 2, &step, 8);
			}
			else
				out[i] = step;
		}
	else if (FEW_ENTRIES(n))
		FILL_FEW(i, out, n, MOST_COPIED)
			out[i] = first + from[i];
	else if (!wide)
		FILL_ENTRIES(i, out, n, MOST_COPIED)
			wasm_v128_store(out + i, wasm_i32x4_add(wasm_v128_load(from + i), add));
	else {
		int8_t order[16];
#define ORDER_IS(i) ((i) >= SHOWN ? (i) : (i) + passed < SHOWN ? (i) + passed : -1)
		for (int i = 0; i < 16; i++)
		LOOP(writes(i, whole(order)) keeps(i >= 0 && i <= 16 && every(k, 16, k >= i || order[k] == ORDER_IS(k))) lessens(16 - i))
			order[i] = ORDER_IS(i);
		const vec moved = wasm_v128_load(order), lost = wasm_u64x2_make(low, 0);
		if (most.reach + passed <= SHOWN)
			FILL_ENTRIES(i, out, n, MOST_COPIED)
				wasm_v128_store(out + i, wasm_i32x4_add(pick(wasm_v128_load(from + i), moved), add));
		else
			FILL_ENTRIES(i, out, n, MOST_COPIED)
			{
				const vec v = wasm_v128_load(from + i);
				wasm_v128_store(out + i, wasm_v128_any_true(wasm_v128_and(v, lost)) ? add :
					wasm_i32x4_add(pick(v, moved), add));
			}
#undef ORDER_IS
	}
}

/* In promises: the entry that belongs to seen_place, counted from the start of its part */
#define OF_PART (seen_place & ((1 << tail) - 1))

/* copy_steps() for part j of a table for `rest` bits. A part has 1 << tail entries. The parts in front of it stay.
 * Proof: open-steps; z3; separate; cases WIDE_TABLE */
INLINE void
copy_to_part(uint32_t *out, int rest, int j, const uint32_t *from, int tail, Most most, int passed, uint64_t values, uint64_t first, int wide)
PROMISE(
	needs(rest >= 0 && rest <= WINDOW && tail >= 0 && tail <= rest && j >= 0 && j < 1 << (rest - tail) && passed >= 0 && passed <= 16)
	SOME_ENTRIES(out, 1 << rest) SOME_ENTRIES(from, 1 << tail)
	needs(wide ? VALUES_FIT(values, passed) : first <= ~0u)
	needs(seen_place < 0 || (seen_place < 1 << rest && (seen_place >> tail >= j || ENTRY_IS(out, seen_place, kept_step, kept_shown, wide))))
	writes(NEW_ENTRIES(out, 1 << rest), seen_entry)
	gives(seen_place < 0 || seen_place >> tail >= j || ENTRY_IS(out, seen_place, kept_step, kept_shown, wide))
	gives(seen_place < 0 || seen_place >> tail != j || !MOST_HOLDS(most, STEP_IN(from, OF_PART, wide), SHOWN_IN(from, OF_PART), wide) ||
		COPY_IS(out, seen_place, passed, values, first, STEP_IN(from, OF_PART, wide), SHOWN_IN(from, OF_PART), wide))
)
{
	KNOW_WIDTH();
	(void) rest;
	SEE_ENTRY(OF_PART);
	copy_steps(out + ENTRIES(j << tail), from, 1 << tail, most, passed, values, first, wide);
}

/* In promises: any_window has this code, and everything is known about it. Then the entry and the Most are right. */
#define CODE_KNOWN (IS_WINDOW(any_window) && NOTHING_LEFT(any) && STEP_MEANS(any, left, symbol, n, wide) && BEHIND_IS(any, tails, most, BEHIND(symbol, n, left, wide), wide))
#define CODE_ENTRY ENTRY_IS(out, PLACE_OF_REST(any_window, left - n), any_step[left], any_shown[left], wide)

/* The entries for a code with n bits and this symbol, if it's the next one of
 * the `left` bits. Returns what they have at most. See code_steps().
 * Proof: open-steps; z3; separate; cases WIDE_TABLE */
INLINE Most
code_entries(uint32_t *out, const uint32_t *tails, const Most *most, int symbol, int n, int left, int wide)
PROMISE(
	needs(left >= 1 && left <= WINDOW && n >= 1 && n <= left && symbol >= 0 && symbol < 256)
	SOME_ENTRIES(out, 1 << (left - n)) SOME_ENTRIES(tails, 1 << left)
	needs(object(most, sizeof(*most) * (WINDOW + 1)))
	writes(NEW_ENTRIES(out, 1 << (left - n)), SEEN_NOW)
	gives(!CODE_KNOWN || CODE_ENTRY)
	gives(!CODE_KNOWN || left == WINDOW || MOST_ABOVE(returned, any_step[left], any_shown[left], wide))
	gives(!CODE_KNOWN || SHIFT_FITS(any_step[left], left, wide))
)
{
	KNOW_WIDTH();
	const int run = symbol >> 4, size = symbol & 15, rest = left - n, used = n + size, passed = run + 1, whole = left == WINDOW;
	const uint64_t e = new_step(used, used, passed, 0, wide);
	known(int, any, CODE_KNOWN);
	SEE_ENTRY(PLACE_OF_REST(any_window, rest));
	if (!size && run < 15) {
		fill_steps(out, 1 << rest, 0, new_step(63 - WINDOW + left, n, 0, NEXT_BLOCK - KIND, wide), wide);
		return (Most) { 0, 0 };
	}
	if (wide && size && (size > rest || size > 7 || run >= SHOWN)) {
		fill_steps(out, 1 << rest, whole ? (uint64_t) size << (run < SHOWN ? 8 * (SHOWN - passed) : 0) : 0,
			whole ? new_step(63, used, passed, -PLAIN, wide) : 0, wide);
		return (Most) { passed, 0 };
	}
	if (size > rest) {
		fill_steps(out, 1 << rest, 0, used <= MOST_SHIFT - WINDOW + left ? e :
			whole ? new_step(63, used - LATER, passed, 2 * KIND, wide) : 0, wide);
		return (Most) { passed, 0 };
	}
	const int tail = rest - size;
	SAYS_OWN_SHOWN(symbol, n, left, wide);
	SEE_PLACE(any ? PLACE_OF_REST(any_window, rest) : -1, any_step[left], any_shown[left]);
	for (int j = 0; j < 1 << size; j++)
	LOOP(
		writes(j, NEW_ENTRIES(out, 1 << rest), seen_entry)
		keeps(j >= 0 && j <= 1 << size)
		keeps(!any || PLACE_OF_REST(any_window, rest) >> tail >= j || CODE_ENTRY)
		lessens((1 << size) - j)
	)
		copy_to_part(out, rest, j, tails + ENTRIES(1 << tail), tail, most[tail], passed,
			wide && size ? (uint64_t) (uint8_t) extend(~j & ((1 << size) - 1), size) << 8 * (SHOWN - passed) : 0, e, wide);
	return (Most) { passed + most[tail].passed, most[tail].reach || size ? passed + most[tail].reach : 0 };
}

/* How many ones all codes start with that are longer than a window */
INLINE int
ones_of(const Codes *c)
{
	return __builtin_clz(~((uint32_t) c->limit[WINDOW] << 16));
}

/* In promises: the entry for any_window is right, and `all` and `far` belong in a Most for it. */
#define ALL_RIGHT ENTRY_IS(out, PLACE_OF_REST(any_window, left), any_step[left], any_shown[left], wide)
#define ALL_MOST(all, far) (PASSED_BY(any_step[left], wide) <= (all) && (!wide || (far) >= SHOWN || !(any_shown[left] << 8 * ((far) < SHOWN ? (far) : 0))))

/* In promises: whether these entries of a table include that of any_window */
#define IS_FROM(at, place, n) ((place) >= (at) && (place) < (at) + (n))

/* Put the entries of code k, which has n bits, into the table, from `at` on. Returns
 * what they have at most. Proof: open-steps; own-tables; z3; separate; cases WIDE_TABLE */
INLINE Most
one_code(uint32_t *out, const uint32_t *tails, const Most *most, const Codes *c, int k, int n, int left, int at, int wide)
PROMISE(
	needs(left >= 1 && left <= WINDOW && n >= 1 && n <= left && k >= 0 && k < 256 && at >= 0 && at <= (1 << left) - (1 << (left - n)) && !(at & ((1 << (left - n)) - 1)))
	SOME_ENTRIES(out, 1 << left) OWN_TABLE(out, 1 << left) SOME_ENTRIES(tails, 1 << left)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(c, sizeof(*c)))
	needs(!STEPS_KNOWN(any, c, tails, most, left, wide) || !IS_FROM(at, PLACE_OF_REST(any_window, left), 1 << (left - n)) || (any_code[left] == n && any_symbol[left] == c->symbols[k]))
	needs(!STEPS_KNOWN(any, c, tails, most, left, wide) || PLACE_OF_REST(any_window, left) < at + (1 << (left - n)) || ALL_RIGHT)
	writes(ALL_ENTRIES(out, 1 << left), SEEN_NOW)
	gives(!STEPS_KNOWN(any, c, tails, most, left, wide) || PLACE_OF_REST(any_window, left) < at || ALL_RIGHT)
	gives(!STEPS_KNOWN(any, c, tails, most, left, wide) || !IS_FROM(at, PLACE_OF_REST(any_window, left), 1 << (left - n)) || left == WINDOW || MOST_ABOVE(returned, any_step[left], any_shown[left], wide))
	gives(!STEPS_KNOWN(any, c, tails, most, left, wide) || !IS_FROM(at, PLACE_OF_REST(any_window, left), 1 << (left - n)) || SHIFT_FITS(any_step[left], left, wide))
)
{
	KNOW_WIDTH();
	return code_entries(out + ENTRIES(at), tails, most, c->symbols[k], n, left, wide);
}

/* What to do for the lowest `left` bits of a window, if there is a code of
 * other coefficients in front of them. tails has the same for less bits, from
 * entry 1 << bits on, and `most` what they have at most. In a wide table, a
 * code belongs to an entry only if its value does, too. Otherwise the value can
 * go on behind the window. Proof: open-steps; own-tables; z3; object-bits 9; separate; cases WIDE_TABLE; parts 2 */
INLINE void
code_steps(uint32_t *out, const uint32_t *tails, Most *most, const Codes *c, int left, int wide)
PROMISE(
	needs(left >= 1 && left <= WINDOW)
	SOME_ENTRIES(out, 1 << left) OWN_TABLE(out, 1 << left) SOME_ENTRIES(tails, 1 << left)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(c, sizeof(*c)))
	writes(ALL_ENTRIES(out, 1 << left), most[left], SEEN_NOW)
	gives(!STEPS_KNOWN(any, c, tails, most, left, wide) || ALL_RIGHT)
	gives(!STEPS_KNOWN(any, c, tails, most, left, wide) || left == WINDOW || MOST_HOLDS(most[left], any_step[left], any_shown[left], wide))
	gives(!STEPS_KNOWN(any, c, tails, most, left, wide) || SHIFT_FITS(any_step[left], left, wide))
)
{
	KNOW_WIDTH();
	known(int, ready, CODES_READY(c));
	known(int, any, STEPS_KNOWN(any, c, tails, most, left, wide));
	known(int, place, PLACE_OF_REST(any_window, left));
	int all = 0, far = 0, at = 1 << left;
	uint8_t k = 0;
	for (int n = 1; n <= left; n++)
	LOOP(
		writes(n, k, at, all, far, ALL_ENTRIES(out, 1 << left), SEEN_NOW)
		keeps(n >= 1 && n <= left + 1 && at >= 0 && at <= 1 << left && all >= 0 && far >= 0)
		keeps(LENGTH_NEXT(c, n, k, (1 << left) - at, left) && !(at & ((2 << left >> n) - 1)))
		keeps(!any || place < at || ALL_RIGHT)
		keeps(!any || place < at || left == WINDOW || ALL_MOST(all, far))
		keeps(!any || place < at || SHIFT_FITS(any_step[left], left, wide))
		lessens(left + 1 - n)
	)
		for (int i = 0; i < c->counts[n] && at >= 1 << (left - n); i++, k++)
		LOOP(
			writes(i, k, at, all, far, ALL_ENTRIES(out, 1 << left), SEEN_NOW)
			keeps(i >= 0 && i <= c->counts[n] && at >= 0 && at <= 1 << left && all >= 0 && far >= 0)
			keeps(COMES_NEXT(c, n, i, k, (1 << left) - at, left) && !(at & ((1 << (left - n)) - 1)))
			keeps(!any || place < at || ALL_RIGHT)
			keeps(!any || place < at || left == WINDOW || ALL_MOST(all, far))
			keeps(!any || place < at || SHIFT_FITS(any_step[left], left, wide))
			lessens(c->counts[n] - i)
		)
		{
			SAYS_LANE_CODE(c, left, n, i, k, (1 << left) - at);
			at -= 1 << (left - n);
			const Most here = one_code(out, tails, most, c, k, n, left, at, wide);
			all = here.passed > all ? here.passed : all;
			far = here.reach > far ? here.reach : far;
		}
	most[left] = (Most) { all < MOST_PASSED ? all : MOST_PASSED, far < SHOWN ? far : SHOWN };
	/* longer codes, which start with the same ones */
	const int ones = ones_of(c);
	const uint64_t longer = left == WINDOW && ones < WINDOW && ones >= 16 - WINDOW ? new_step(63, ones, 0, KIND, wide) : 0;
	SEE_ENTRY(0);
	for (int i = 0; i < at; i++)
	LOOP(
		writes(i, ALL_ENTRIES(out, 1 << left))
		keeps(i >= 0 && i <= at)
		keeps(!any || (place >= i && place < at) || ALL_RIGHT)
		lessens(at - i)
	)
		fill_steps(out + ENTRIES(i), 1, 0, longer, wide);
}

/* In promises: the same as above, for a code of a first coefficient */
#define FIRST_KNOWN (IS_WINDOW(any_window) && NOTHING_LEFT(any) && any_first_code == n && any_first_size == size && BEHIND_IS(any, tails, most, FIRST_LEFT(size, n), wide))

/* The entries for the start of a block, if it has a code with n bits for a
 * first coefficient of this size. Proof: open-steps; z3; separate; cases WIDE_TABLE */
INLINE void
first_entries(uint32_t *out, const uint32_t *tails, const Most *most, int size, int n, int wide)
PROMISE(
	needs(n >= 1 && n <= WINDOW && size >= 0 && size < 256)
	SOME_ENTRIES(out, 1 << (WINDOW - n)) SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)))
	writes(NEW_ENTRIES(out, 1 << (WINDOW - n)), SEEN_NOW)
	gives(!FIRST_KNOWN || START_IS(any, out, PLACE_OF_REST(any_window, WINDOW - n), wide))
)
{
	KNOW_WIDTH();
	const int left = WINDOW - n, used = n + size, tail = left - size;
	known(int, any, FIRST_KNOWN);
	SEE_ENTRY(PLACE_OF_REST(any_window, left));
	if (size > MOST_DC)
		fill_steps(out, 1 << left, 0, UNKNOWN, wide);
	else if (tail < 0)
		fill_steps(out, 1 << left, 0, both_steps(first_change(LONG_CHANGE, wide), used <= MOST_SHIFT ?
			new_step(used, used, 1, KIND, wide) : new_step(63, used - LATER, 1, 3 * KIND, wide)), wide);
	else {
		SEE_ENTRY(PLACE_OF_REST(any_window, tail));
		for (int j = 0; j < 1 << size; j++)
		LOOP(
			writes(j, NEW_ENTRIES(out, 1 << left))
			keeps(j >= 0 && j <= 1 << size)
			keeps(!any || PLACE_OF_REST(any_window, left) >> tail >= j || START_IS(any, out, PLACE_OF_REST(any_window, left), wide))
			lessens((1 << size) - j)
		)
			copy_steps(out + ENTRIES(j << tail), tails + ENTRIES(1 << tail), 1 << tail, most[tail], 1, 0,
				both_steps(first_change(extend(~j & ((1 << size) - 1), size), wide), new_step(used, used, 1, KIND, wide)), wide);
	}
}

/* In promises: the entries from `at` on are right. */
#define FIRST_RIGHT(at) (PLACE_OF_REST(any_window, WINDOW) < (at) || START_IS(any, out, PLACE_OF_REST(any_window, WINDOW), wide))

/* The same as one_code() for a first coefficient. Proof: open-steps; own-tables; z3; separate; cases WIDE_TABLE */
INLINE void
one_first(uint32_t *out, const uint32_t *tails, const Most *most, const Codes *dc, int k, int n, int at, int wide)
PROMISE(
	needs(n >= 1 && n <= WINDOW && k >= 0 && k < 256 && at >= 0 && at <= TABLE - (TABLE >> n) && !(at & ((TABLE >> n) - 1)))
	SOME_ENTRIES(out, TABLE) OWN_TABLE(out, TABLE) SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(dc, sizeof(*dc)))
	needs(!STARTS_KNOWN(any, dc, tails, most, wide) || !IS_FROM(at, PLACE_OF_REST(any_window, WINDOW), TABLE >> n) || (any_first_code == n && any_first_size == dc->symbols[k]))
	needs(!STARTS_KNOWN(any, dc, tails, most, wide) || FIRST_RIGHT(at + (TABLE >> n)))
	writes(ALL_ENTRIES(out, TABLE), SEEN_NOW)
	gives(!STARTS_KNOWN(any, dc, tails, most, wide) || FIRST_RIGHT(at))
)
{
	KNOW_WIDTH();
	first_entries(out + ENTRIES(at), tails, most, dc->symbols[k], n, wide);
}

/* The entries in front of all codes: longer ones, and what isn't a code. Proof: any-tables; own-tables; any-tails; values; z3; separate; cases WIDE_TABLE */
INLINE void
no_first(uint32_t *out, const uint32_t *tails, const Most *most, const Codes *dc, int at, int wide)
PROMISE(
	SOME_ENTRIES(out, TABLE) OWN_TABLE(out, TABLE) SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(dc, sizeof(*dc)) && at >= 0 && at <= TABLE)
	needs(!STARTS_KNOWN(any, dc, tails, most, wide) || FIRST_RIGHT(at))
	needs(!STARTS_KNOWN(any, dc, tails, most, wide) || PLACE_OF_REST(any_window, WINDOW) >= at || !any_first_code)
	writes(ALL_ENTRIES(out, TABLE), SEEN_NOW)
	gives(!STARTS_KNOWN(any, dc, tails, most, wide) || START_IS(any, out, PLACE_OF_REST(any_window, WINDOW), wide))
)
{
	KNOW_WIDTH();
	(void) tails;
	(void) most;
	(void) dc;
	known(int, any, STARTS_KNOWN(any, dc, tails, most, wide));
	known(int, place, PLACE_OF_REST(any_window, WINDOW));
	known(uint64_t, step, START_STEP(any, wide));
	known(uint64_t, shown, START_SHOWN(any, wide));
	const vec v = entry_of(0, UNKNOWN, wide);
	for (int i = 0; i < at; i++)
	LOOP(
		writes(i, ALL_ENTRIES(out, TABLE))
		keeps(i >= 0 && i <= at)
		keeps(!any || (place >= i && place < at) || ENTRY_IS(out, place, step, shown, wide))
		lessens(at - i)
	)
		if (wide)
			wasm_v128_store(out + ENTRIES(i), v);
		else
			out[i] = UNKNOWN;
}

/* The table for the start of a block. Proof: open-steps; own-tables; any-tails; z3; separate; cases WIDE_TABLE */
INLINE void
first_steps(uint32_t *out, const uint32_t *tails, const Most *most, const Codes *dc, int wide)
PROMISE(
	SOME_ENTRIES(out, TABLE) OWN_TABLE(out, TABLE) SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(dc, sizeof(*dc)))
	writes(ALL_ENTRIES(out, TABLE), SEEN_NOW)
	gives(!STARTS_KNOWN(any, dc, tails, most, wide) || START_IS(any, out, PLACE_OF_REST(any_window, WINDOW), wide))
)
{
	KNOW_WIDTH();
	known(int, ready, CODES_READY(dc));
	known(int, any, STARTS_KNOWN(any, dc, tails, most, wide));
	known(int, place, PLACE_OF_REST(any_window, WINDOW));
	known(uint64_t, step, START_STEP(any, wide));
	known(uint64_t, shown, START_SHOWN(any, wide));
	int at = TABLE;
	uint8_t k = 0;
	for (int n = 1; n <= WINDOW; n++)
	LOOP(
		writes(n, k, at, ALL_ENTRIES(out, TABLE), SEEN_NOW)
		keeps(n >= 1 && n <= WINDOW + 1 && at >= 0 && at <= TABLE)
		keeps(LENGTH_NEXT(dc, n, k, TABLE - at, WINDOW) && !(at & ((2 << WINDOW >> n) - 1)))
		keeps(!any || place < at || ENTRY_IS(out, place, step, shown, wide))
		lessens(WINDOW + 1 - n)
	)
		for (int i = 0; i < dc->counts[n] && at >= 1 << (WINDOW - n); i++, k++)
		LOOP(
			writes(i, k, at, ALL_ENTRIES(out, TABLE), SEEN_NOW)
			keeps(i >= 0 && i <= dc->counts[n] && at >= 0 && at <= TABLE)
			keeps(COMES_NEXT(dc, n, i, k, TABLE - at, WINDOW) && !(at & ((1 << (WINDOW - n)) - 1)))
			keeps(!any || place < at || ENTRY_IS(out, place, step, shown, wide))
			lessens(dc->counts[n] - i)
		)
		{
			SAYS_FIRST_CODE(dc, n, i, k, TABLE - at);
			at -= 1 << (WINDOW - n);
			one_first(out, tails, most, dc, k, n, at, wide);
		}
	no_first(out, tails, most, dc, at, wide);
}

/* In promises: the first entry for a code whose last bits are these */
#define REST_FROM (((1 << bits) - 1 - code) << (WINDOW - bits))

/* The rest of a long code: its last bits, and what they mean. Proof: open-steps; cases WIDE_TABLE */
INLINE void
rest_entries(uint32_t *out, int bits, int code, int symbol, int wide)
PROMISE(
	needs(bits >= 1 && bits <= WINDOW && code >= 0 && code < 1 << bits && symbol >= 0 && symbol < 256)
	SOME_ENTRIES(out, TABLE)
	writes(NEW_ENTRIES(out + ENTRIES(REST_FROM), 1 << (WINDOW - bits)), SEEN_NOW)
	gives(!IS_WINDOW(any_window) || any_window >> (WINDOW - bits) != code || ENTRY_IS(out, PLACE_OF_REST(any_window, WINDOW), REST_SAYS(symbol, bits, wide), REST_SHOWN(symbol), wide))
)
{
	KNOW_WIDTH();
	const int run = symbol >> 4, size = symbol & 15, used = bits + size, passed = run + 1;
	SEE_ENTRY(PLACE_OF_REST(any_window, WINDOW) - REST_FROM);
	fill_steps(out + ENTRIES(((1 << bits) - 1 - code) << (WINDOW - bits)), 1 << (WINDOW - bits),
		(uint64_t) size << (run < SHOWN ? 8 * (SHOWN - passed) : 0),
		!size && run < 15 ? new_step(63, bits, 0, NEXT_BLOCK - 2 * KIND, wide) :
		wide && size ? new_step(63, used, passed, -KIND - PLAIN, wide) :
		used <= MOST_SHIFT ? new_step(used, used, passed, -KIND, wide) : new_step(63, used - LATER, passed, KIND, wide), wide);
}

/* The entries for the i-th code with n bits, if a step can lead to them. Proof: open-steps; own-tables; separate; cases WIDE_TABLE */
INLINE void
one_rest(uint32_t *out, const Codes *ac, int n, int i, int wide)
PROMISE(
	SOME_ENTRIES(out, TABLE) OWN_TABLE(out, TABLE)
	needs(object(ac, sizeof(*ac)) && n > WINDOW && n <= 16 && i >= 0 && i < ac->counts[n])
	needs(!RESTS_KNOWN(any, ac) || REST_RIGHT(any, out, RESTS_BEFORE(any, ac, n, i, ONES_OF(ac)) ? any_rest_code : 0, ONES_OF(ac), wide))
	writes(ALL_ENTRIES(out, TABLE), SEEN_NOW)
	gives(!RESTS_KNOWN(any, ac) || REST_RIGHT(any, out, RESTS_BEFORE(any, ac, n, i + 1, ONES_OF(ac)) ? any_rest_code : 0, ONES_OF(ac), wide))
)
{
	KNOW_WIDTH();
	const int bits = n - ones_of(ac), code = (ac->limit[n - 1] >> (16 - n)) + i;
	if (bits >= 1 && bits <= WINDOW)
		rest_entries(out, bits, code & ((1 << bits) - 1), ac->symbols[(uint8_t) (ac->offset[n] + code)], wide);
}

/* Proof: own-tables; any-tables; z3; separate; cases WIDE_TABLE */
INLINE void
rest_steps(uint32_t *out, const Codes *ac, int wide)
PROMISE(
	SOME_ENTRIES(out, TABLE) OWN_TABLE(out, TABLE)
	needs(object(ac, sizeof(*ac)))
	writes(ALL_ENTRIES(out, TABLE), SEEN_NOW)
	gives(!RESTS_KNOWN(any, ac) || REST_RIGHT(any, out, any_rest_code, ONES_OF(ac), wide))
)
{
	KNOW_WIDTH();
	known(int, any, RESTS_KNOWN(any, ac));
	known(int, ones, ONES_OF(ac));
	SEE_ENTRY(PLACE_OF_REST(any_window, WINDOW));
	fill_table(out, UNKNOWN, wide);
	for (int n = WINDOW + 1; n <= 16; n++)
	LOOP(
		writes(n, ALL_ENTRIES(out, TABLE), SEEN_NOW)
		keeps(n > WINDOW && n <= 17)
		keeps(!any || REST_RIGHT(any, out, any_rest_code < n ? any_rest_code : 0, ones, wide))
		lessens(17 - n)
	) {
		SAYS_REST_NUMBER(ac, n);
		for (int i = 0; i < ac->counts[n]; i++)
		LOOP(
			writes(i, ALL_ENTRIES(out, TABLE), SEEN_NOW)
			keeps(i >= 0 && i <= ac->counts[n])
			keeps(!any || REST_RIGHT(any, out, RESTS_BEFORE(any, ac, n, i, ones) ? any_rest_code : 0, ones, wide))
			lessens(ac->counts[n] - i)
		)
			one_rest(out, ac, n, i, wide);
	}
}

/* The table for so many bits, behind those for less. Proof: any-tables; z3; object-bits 9; separate; cases WIDE_TABLE; parts 3 */
INLINE void
next_steps(uint32_t *tails, Most *most, const Codes *ac, int left, int wide)
PROMISE(
	SOME_ENTRIES(tails, TABLE) OWN_TABLE(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(ac, sizeof(*ac)))
	needs(left >= 1 && left < WINDOW)
	needs(!ALL_KNOWN(any, ac, wide) || EACH_LESS(LESS_IS, any, tails, most, left, wide))
	writes(ALL_ENTRIES(tails, TABLE), whole(most), SEEN_NOW)
	gives(!ALL_KNOWN(any, ac, wide) || EACH_LESS(LESS_IS, any, tails, most, left + 1, wide))
)
{
	KNOW_WIDTH();
	SAYS_STEP_KNOWN(ac, left, wide);
	code_steps(tails + ENTRIES(1 << left), tails, most, ac, left, wide);
}

/* The tables for less bits, one behind the other. Proof: own-tables; any-tables; z3; separate; cases WIDE_TABLE; parts 3 */
INLINE void
shorter_steps(uint32_t *tails, Most *most, const Codes *ac, int wide)
PROMISE(
	SOME_ENTRIES(tails, TABLE) OWN_TABLE(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(ac, sizeof(*ac)) && most[0].passed == 0 && most[0].reach == 0)
	writes(ALL_ENTRIES(tails, TABLE), whole(most), SEEN_NOW)
	gives(!ALL_KNOWN(any, ac, wide) || TAILS_RIGHT(any, tails, most, wide))
)
{
	KNOW_WIDTH();
	known(int, any, ALL_KNOWN(any, ac, wide));
	SEE_ENTRY(0);
	fill_steps(tails + ENTRIES(1), 1, 0, 0, wide);
	for (int left = 1; left < WINDOW; left++)
	LOOP(
		writes(left, whole(most), ALL_ENTRIES(tails, TABLE), SEEN_NOW)
		keeps(left >= 1 && left <= WINDOW)
		keeps(!any || EACH_LESS(LESS_IS, any, tails, most, left, wide))
		lessens(WINDOW - left)
	)
		next_steps(tails, most, ac, left, wide);
}

/* The table for a whole window. Proof: own-tables; any-tables; z3; separate; cases WIDE_TABLE */
INLINE void
whole_steps(uint32_t *out, const uint32_t *tails, Most *most, const Codes *ac, int wide)
PROMISE(
	SOME_ENTRIES(out, TABLE) OWN_TABLE(out, TABLE) SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(ac, sizeof(*ac)))
	writes(ALL_ENTRIES(out, TABLE), most[WINDOW], SEEN_NOW)
	gives(!ALL_KNOWN(any, ac, wide) || !TAILS_RIGHT(any, tails, most, wide) || ENTRY_IS(out, PLACE_OF_REST(any_window, WINDOW), any_step[WINDOW], any_shown[WINDOW], wide))
)
{
	KNOW_WIDTH();
	SAYS_STEP_KNOWN(ac, WINDOW, wide);
	code_steps(out, tails, most, ac, WINDOW, wide);
}

/* One of 1 << LATER groups of entries for that. Proof: open-steps; own-tables; z3; separate; cases WIDE_TABLE */
INLINE void
some_later(uint32_t *out, const uint32_t *tails, const Most *most, int j, int wide)
PROMISE(
	SOME_ENTRIES(out, TABLE) OWN_TABLE(out, TABLE) SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && j >= 0 && j < 1 << LATER)
	needs(!TAILS_RIGHT(any, tails, most, wide) || PLACE_OF_REST(any_window, WINDOW) >> (WINDOW - LATER) >= j || LATER_IS(any, out, wide))
	writes(ALL_ENTRIES(out, TABLE), LANE_SEEN)
	gives(!TAILS_RIGHT(any, tails, most, wide) || PLACE_OF_REST(any_window, WINDOW) >> (WINDOW - LATER) > j || LATER_IS(any, out, wide))
)
{
	KNOW_WIDTH();
	enum { TAIL = TABLE >> LATER };
	SAYS_ONE();
	SEE_ENTRY(PLACE_OF_REST(any_window, WINDOW - LATER));
	copy_steps(out + ENTRIES(j * TAIL), tails + ENTRIES(TAIL), UNSEEN_SIZE(TAIL), most[WINDOW - LATER], 0, 0, new_step(LATER, LATER, 0, -2 * KIND, wide), wide);
}

/* The last bits of a value, and what follows them. Proof: open-steps; own-tables; z3; separate; cases WIDE_TABLE */
INLINE void
later_steps(uint32_t *out, const uint32_t *tails, const Most *most, int wide)
PROMISE(
	SOME_ENTRIES(out, TABLE) OWN_TABLE(out, TABLE) SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)))
	writes(ALL_ENTRIES(out, TABLE), LANE_SEEN)
	gives(!TAILS_RIGHT(any, tails, most, wide) || LATER_IS(any, out, wide))
)
{
	KNOW_WIDTH();
	for (int j = 0; j < 1 << LATER; j++)
	LOOP(
		writes(j, ALL_ENTRIES(out, TABLE), LANE_SEEN)
		keeps(j >= 0 && j <= 1 << LATER)
		keeps(!TAILS_RIGHT(any, tails, most, wide) || PLACE_OF_REST(any_window, WINDOW) >> (WINDOW - LATER) >= j || LATER_IS(any, out, wide))
		lessens((1 << LATER) - j)
	)
		some_later(out, tails, most, j, wide);
}

/* In promises: a table that is filled, in memory with others */
#ifdef OWN_TABLES
#define BUILT_TABLE(t) SOME_ENTRIES(t, TABLE) OWN_TABLE(t, TABLE) writes(whole(t))
#else
#define BUILT_TABLE(t) SOME_ENTRIES(t, TABLE) writes(NEW_ENTRIES(t, UNSEEN_SIZE(TABLE)))
#endif

/* The tables of all kinds. Proof: own-tables; any-tables; z3; separate; cases WIDE_TABLE */
INLINE void
build_steps(uint32_t *first, uint32_t *others, uint32_t *rest, uint32_t *later, const Codes *dc, const Codes *ac, int wide)
PROMISE(
	BUILT_TABLE(first) BUILT_TABLE(others) BUILT_TABLE(rest) BUILT_TABLE(later)
	needs(object(dc, sizeof(*dc)) && object(ac, sizeof(*ac)) && ONE_SAID)
	writes(LANE_SEEN)
	gives(STARTS_RIGHT(any, first, dc, ac, wide))
	gives(OTHERS_RIGHT(any, others, ac, wide))
	gives(RESTS_RIGHT(any, rest, ac, wide))
	gives(LATERS_RIGHT(any, later, ac, wide))
)
{
	KNOW_WIDTH();
	/* The table for the rest of a long code isn't needed yet. */
	uint32_t *const tails = rest;
	Most most[WINDOW + 1] = { { 0, 0 } };
	shorter_steps(tails, most, ac, wide);
	whole_steps(others, tails, most, ac, wide);
	first_steps(first, tails, most, dc, wide);
	later_steps(later, tails, most, wide);
	rest_steps(rest, ac, wide);
	/* Nothing begins with only ones. */
	SEE_ENTRY(0);
	fill_steps(first, 1, 0, 0, wide);
	fill_steps(others, 1, 0, 0, wide);
	fill_steps(rest, 1, 0, 0, wide);
	fill_steps(later, 1, 0, 0, wide);
}
#define BUILD_STEPS(t, wide) build_steps(t, (t) + ENTRIES(TABLE), (t) + ENTRIES(2 * TABLE), (t) + ENTRIES(3 * TABLE), dc, ac, wide)

/* In promises: the codes, and room for the tables of all kinds */
#define FOR_STEPS(size) \
	needs(object(t, size) && object(dc, sizeof(*dc)) && object(ac, sizeof(*ac)) && ONE_SAID) \
	writes(bytes(t, UNSEEN_SIZE(size)), LANE_SEEN)

/* Proof: any-tables; z3; separate */
STEP void
narrow_steps(uint32_t *t, const Codes *dc, const Codes *ac)
PROMISE(FOR_STEPS(sizeof(*t) * 4 * TABLE) TABLES_RIGHT(any, gives, t, dc, ac, 0))
{
	enum { wide = 0 };
	SAYS_ONE();
	BUILD_STEPS(t, wide);
}

/* Proof: any-tables; z3; separate */
STEP void
wide_steps(uint32_t *t, const Codes *dc, const Codes *ac)
PROMISE(FOR_STEPS(sizeof(*t) * 16 * TABLE) TABLES_RIGHT(any, gives, t, dc, ac, 1))
{
	enum { wide = 1 };
	SAYS_ONE();
	BUILD_STEPS(t, wide);
}

/* How much a first coefficient changes, by the next bits. This is for narrow tables,
 * which have no sums. codes: for first coefficients. Proof: open-steps; z3; separate */
STEP void
first_changes(int16_t *t, const Codes *codes)
PROMISE(
	needs(object(t, sizeof(*t) * TABLE) && object(codes, sizeof(*codes)) && ONE_SAID)
	writes(bytes(t, UNSEEN_SIZE(sizeof(*t) * TABLE)))
	gives(CHANGE_RIGHT(any, t, codes))
)
{
	known(int, ready, CODES_READY(codes));
	known(int, any, CHANGE_KNOWN(any, codes));
	known(int, place, PLACE_OF_REST(any_window, WINDOW));
	int at = TABLE;
	uint8_t k = 0;
	for (int n = 1; n <= WINDOW; n++)
	LOOP(
		writes(n, k, at, bytes(t, sizeof(*t) * TABLE))
		keeps(n >= 1 && n <= WINDOW + 1 && at >= 0 && at <= TABLE)
		keeps(LENGTH_NEXT(codes, n, k, TABLE - at, WINDOW) && !(at & ((2 << WINDOW >> n) - 1)))
		keeps(!any || place < at || t[place] == ANY_CHANGE(any))
		lessens(WINDOW + 1 - n)
	)
		for (int i = 0; i < codes->counts[n] && at >= 1 << (WINDOW - n); i++, k++)
		LOOP(
			writes(i, k, at, bytes(t, sizeof(*t) * TABLE))
			keeps(i >= 0 && i <= codes->counts[n] && at >= 0 && at <= TABLE)
			keeps(COMES_NEXT(codes, n, i, k, TABLE - at, WINDOW) && !(at & ((1 << (WINDOW - n)) - 1)))
			keeps(!any || place < at || t[place] == ANY_CHANGE(any))
			lessens(codes->counts[n] - i)
		)
		{
			SAYS_FIRST_CODE(codes, n, i, k, TABLE - at);
			const int size = codes->symbols[k], rest = WINDOW - n - size;
			at -= 1 << (WINDOW - n);
			for (int j = 0; j < 1 << (WINDOW - n); j++)
			LOOP(
				writes(j, bytes(t, sizeof(*t) * TABLE))
				keeps(j >= 0 && j <= 1 << (WINDOW - n))
				keeps(!any || place < at || (place >= at + j && place < at + (1 << (WINDOW - n))) || t[place] == ANY_CHANGE(any))
				lessens((1 << (WINDOW - n)) - j)
			)
				t[at + j] = size > MOST_DC || rest < 0 ? LONG_CHANGE : extend(~(j >> rest) & ((1 << size) - 1), size);
		}
	for (int i = 0; i < at; i++)
	LOOP(
		writes(i, bytes(t, sizeof(*t) * TABLE))
		keeps(i >= 0 && i <= at)
		keeps(!any || (place >= i && place < at) || t[place] == ANY_CHANGE(any))
		lessens(at - i)
	)
		t[i] = LONG_CHANGE;
}
