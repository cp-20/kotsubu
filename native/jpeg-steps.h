/* Tables for reading a sequential scan at several places at once, see
 * jpeg-lanes.h */
#pragma once
#include "jpeg-bits.h"

/* A lane is a place in the data and what is known about it, in one number.
 * Each lookup takes the number that it finds from it:
 *
 *   bits 0-6    127 minus the coefficients of the block so far
 *   bits 7-12   the number of the block, counted up from its place in an MCU
 *   bits 13-14  what comes next in the block, see below
 *   bit 15      set, unless this round has passed a value that is in no table
 *   bits 16-31  the sum of the first coefficients
 *   bits 32-44  room for the shifts of a round, all ones at its start
 *   bits 45-63  the bit in memory that is AHEAD places in front of the next one
 *
 * The data is in reverse order, so that places count down. It's inverted, too.
 * A lookup also drops its bits from a word, all of them when a block ends. The
 * word is zero then, which stands for a code of only ones. That doesn't exist,
 * so its entry is zero, too: nothing happens until the next round.
 *
 * The lower half of an entry is a number without a sign, although it can stand
 * for a negative one. What it borrows comes from the room for the shifts.
 *
 * Each part of such a number is only as large as what it leads to has room for.
 * So a lane stays inside of its memory, whatever is in the tables. */
enum {
	LANES = 4,
	ROUNDS = 48,                   /* in a turn. A block's number has to stay below 64. */
	WINDOW = 12,                   /* the bits that a lookup sees */
	AHEAD = 56,
	MOST_SHIFT = 22,               /* a lookup drops up to as many, except at the end of a round */
	LATER = 8,
	SHOWN = 8,                     /* coefficients of a lookup that can have values */
	MOST_LARGE = 7,                /* values with more than eight bits in a slot */
	/* A lookup passes up to so many coefficients. See below why. */
	MOST_PASSED = 21,
	AT_BLOCK = 7, AT_KIND = 13, AT_SUM = 16, AT_ROOM = 32, AT_PLACE = 45,
	LONG_CHANGE = -32768,          /* a first coefficient that doesn't fit */
};
FITS(2 * MOST_SHIFT + WINDOW, AHEAD + 1);
FITS(3 * 63 + 1, (1 << (AT_PLACE - AT_ROOM)) - 1);

/* A block starts, then its codes follow. The other kinds are the rest of a
 * long code, and the last LATER bits of a value. */
enum { NEXT_BLOCK = 1 << AT_BLOCK, KIND = 1 << AT_KIND, PLAIN = 1 << 15, LEFT_MASK = 127 };
/* This bit is set until a block has all of its 64 coefficients, so also at the
 * start of each round. The three lookups of a round pass no more of them than it
 * stands for. That can't lead below zero, which would set it again. So the end of
 * the round sees that the block is full. */
#define OPEN 64u
FITS(3 * MOST_PASSED, OPEN);
/* The values of a lookup go up to SHOWN - 1 bytes in front of the place of its
 * first one. The third lookup can start behind the end of a block, but doesn't
 * reach what is at the start of the slot, see lane_value(). */
FITS(1 + 2 * MOST_LARGE + SHOWN - 1 + 2 * MOST_PASSED, OPEN);
#define SUM_MASK (~0u << AT_SUM)
#define ROOM (((uint64_t) 1 << AT_PLACE) - ((uint64_t) 1 << AT_ROOM))
#define BLOCK_OF(x) ((uint32_t) (x) >> AT_BLOCK & 63)
#define KIND_OF(x) ((uint32_t) (x) >> AT_KIND & 3)
/* The number of the block and what comes next in it */
#define INDEX_OF(x) ((uint32_t) (x) >> AT_BLOCK & 255)

INLINE uint64_t
new_step(int shift, int bits, int passed, uint32_t more)
{
	return (uint64_t) bits << AT_PLACE | (uint64_t) shift << AT_ROOM | (uint32_t) (passed - more);
}

/* The next code isn't in the table: drop the word, but stay in front of it. */
#define UNKNOWN new_step(63, 0, 0, 0)

/* There is a table for each kind, one behind the other. They are narrow or
 * wide. A wide one is for when the other coefficients are needed. Its entries
 * have two numbers: first the values of up to eight coefficients, with the next
 * one in the highest byte, and then the step. A value that can't be there has
 * its size in its place, or in the lowest byte if that is too far. */
#define ENTRIES(n) ((size_t) (n) << wide)
enum { TABLE = 1 << WINDOW };

/* In promises: n entries. As many belong to a code, so that's a power of two. */
#define NEW_ENTRIES(t, n) bytes(t, sizeof(*(t)) * ENTRIES(n))
#define SOME_ENTRIES(t, n) \
	needs((n) >= 1 && (n) <= TABLE && !((n) & ((n) - 1)) && (wide == 0 || wide == 1) && object(t, sizeof(*(t)) * ENTRIES(n)))
/* A loop over them which writes two numbers at a time */
#define FOR_ENTRIES(i, t, n) for (int i = 0; i < (int) ENTRIES(n); i += 2) \
	LOOP(writes(i, NEW_ENTRIES(t, n)) keeps(i >= 0 && i <= (int) ENTRIES(n) && !(i & 1)) lessens((int) ENTRIES(n) - i))

INLINE void
fill_steps(uint64_t *out, int n, uint64_t values, uint64_t e, int wide)
PROMISE(SOME_ENTRIES(out, n) writes(NEW_ENTRIES(out, n)))
{
	const vec v = wasm_u64x2_make(wide ? values : e, e);
	if (ENTRIES(n) == 1)
		*out = e;
	else
		FOR_ENTRIES(i, out, n)
			wasm_v128_store(out + i, v);
}

/* What the entries for some bits have at most: coefficients that they pass,
 * and those that can have values */
typedef struct { uint8_t passed, reach; } Most;

/* n entries like those in `from`, but behind another step with a value and the
 * coefficients that it passes. Where that gets too much, take only this step. */
INLINE void
copy_steps(uint64_t *out, const uint64_t *from, int n, Most most, int passed, uint64_t values, uint64_t first, int wide)
PROMISE(SOME_ENTRIES(out, n) SOME_ENTRIES(from, n) needs(passed >= 0 && passed <= 16) writes(NEW_ENTRIES(out, n)))
{
	const vec add = wasm_u64x2_make(wide ? values : first, first);
	/* the bytes of coefficients that don't fit in */
	const uint64_t low = passed < SHOWN ? ((uint64_t) 1 << 8 * passed) - 1 : ~(uint64_t) 0;
	if (most.passed + passed > MOST_PASSED)
		for (int i = 0; i < n; i++)
		COUNTS(i, n, NEW_ENTRIES(out, n))
		{
			const uint64_t shown = from[ENTRIES(i)], e = from[ENTRIES(i) + wide];
			const int alone = (e & LEFT_MASK) + passed > MOST_PASSED || (wide && shown & low);
			if (wide)
				out[ENTRIES(i)] = alone || passed >= SHOWN ? values : values + (shown >> 8 * passed);
			out[ENTRIES(i) + wide] = alone ? first : ((first >> 32) + (e >> 32)) << 32 | (uint32_t) (first + e);
		}
	else if (ENTRIES(n) == 1)
		wasm_v128_store64_lane(out, wasm_i32x4_add(wasm_v128_load64_zero(from), add), 0);
	else if (!wide)
		FOR_ENTRIES(i, out, n)
			wasm_v128_store(out + i, wasm_i32x4_add(wasm_v128_load(from + i), add));
	else {
		int8_t order[16];
		for (int i = 0; i < 16; i++)
		COUNTS(i, 16, whole(order))
			order[i] = i >= SHOWN ? i : i + passed < SHOWN ? i + passed : -1;
		const vec moved = wasm_v128_load(order), lost = wasm_u64x2_make(low, 0);
		if (most.reach + passed <= SHOWN)
			FOR_ENTRIES(i, out, n)
				wasm_v128_store(out + i, wasm_i32x4_add(wasm_i8x16_swizzle(wasm_v128_load(from + i), moved), add));
		else
			FOR_ENTRIES(i, out, n)
			{
				const vec v = wasm_v128_load(from + i);
				wasm_v128_store(out + i, wasm_v128_any_true(wasm_v128_and(v, lost)) ? add :
					wasm_i32x4_add(wasm_i8x16_swizzle(v, moved), add));
			}
	}
}

/* The entries for a code with n bits and this symbol, if it's the next one of
 * the `left` bits. Returns what they have at most. See code_steps(). */
INLINE Most
code_entries(uint64_t *out, const uint64_t *tails, const Most *most, int symbol, int n, int left, int wide)
PROMISE(
	needs(left >= 1 && left <= WINDOW && n >= 1 && n <= left && symbol >= 0 && symbol < 256)
	SOME_ENTRIES(out, 1 << (left - n)) SOME_ENTRIES(tails, 1 << left)
	needs(object(most, sizeof(*most) * (WINDOW + 1)))
	writes(NEW_ENTRIES(out, 1 << (left - n)))
)
{
	const int run = symbol >> 4, size = symbol & 15, rest = left - n, used = n + size, passed = run + 1, whole = left == WINDOW;
	const uint64_t e = new_step(used, used, passed, 0);
	if (!size && run < 15) {
		fill_steps(out, 1 << rest, 0, new_step(63 - WINDOW + left, n, 0, NEXT_BLOCK - KIND), wide);
		return (Most) { 0, 0 };
	}
	if (wide && size && (size > rest || size > 7 || run >= SHOWN)) {
		fill_steps(out, 1 << rest, whole ? (uint64_t) size << (run < SHOWN ? 8 * (SHOWN - passed) : 0) : 0,
			whole ? new_step(63, used, passed, -PLAIN) : 0, wide);
		return (Most) { passed, 0 };
	}
	if (size > rest) {
		fill_steps(out, 1 << rest, 0, used <= MOST_SHIFT - WINDOW + left ? e :
			whole ? new_step(63, used - LATER, passed, 2 * KIND) : 0, wide);
		return (Most) { passed, 0 };
	}
	const int tail = rest - size;
	for (int j = 0; j < 1 << size; j++)
	COUNTS(j, 1 << size, NEW_ENTRIES(out, 1 << rest))
		copy_steps(out + ENTRIES(j << tail), tails + ENTRIES(1 << tail), 1 << tail, most[tail], passed,
			wide && size ? (uint64_t) (uint8_t) extend(~j & ((1 << size) - 1), size) << 8 * (SHOWN - passed) : 0, e, wide);
	return (Most) { passed + most[tail].passed, most[tail].reach || size ? passed + most[tail].reach : 0 };
}

/* How many ones all codes start with that are longer than a window */
INLINE int
ones_of(const Codes *c)
{
	return __builtin_clz(~(c->limit[WINDOW] << 16));
}

/* In promises: a loop over codes, whose entries begin at the end of a table.
 * `at` of them have no meaning yet. */
#define CODES_LOOP(n, k, at, bits, ...) LOOP( \
	writes(n, k, at, __VA_ARGS__) \
	keeps(n >= 1 && n <= (bits) + 1 && at >= 0 && at <= 1 << (bits)) \
	lessens((bits) + 1 - n) \
)
#define CODES_LOOP_INSIDE(i, k, at, count, bits, ...) LOOP( \
	writes(i, k, at, __VA_ARGS__) \
	keeps(i >= 0 && i <= (count) && at >= 0 && at <= 1 << (bits)) \
	lessens((count) - i) \
)

/* What to do for the lowest `left` bits of a window, if there is a code of
 * other coefficients in front of them. tails has the same for less bits, from
 * entry 1 << bits on, and `most` what they have at most. In a wide table, a
 * code belongs to an entry only if its value does, too. Otherwise the value can
 * go on behind the window. */
INLINE void
code_steps(uint64_t *out, const uint64_t *tails, Most *most, const Codes *c, int left, int wide)
PROMISE(
	needs(left >= 1 && left <= WINDOW)
	SOME_ENTRIES(out, 1 << left) SOME_ENTRIES(tails, 1 << left)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(c, sizeof(*c)))
	writes(NEW_ENTRIES(out, 1 << left), most[left])
)
{
	int all = 0, far = 0, at = 1 << left;
	uint8_t k = 0;
	for (int n = 1; n <= left; n++)
	CODES_LOOP(n, k, at, left, all, far, NEW_ENTRIES(out, 1 << left))
		for (int i = 0; i < c->counts[n] && at >= 1 << (left - n); i++, k++)
		CODES_LOOP_INSIDE(i, k, at, c->counts[n], left, all, far, NEW_ENTRIES(out, 1 << left))
		{
			at -= 1 << (left - n);
			const Most here = code_entries(out + ENTRIES(at), tails, most, c->symbols[k], n, left, wide);
			all = here.passed > all ? here.passed : all;
			far = here.reach > far ? here.reach : far;
		}
	most[left] = (Most) { all < MOST_PASSED ? all : MOST_PASSED, far < SHOWN ? far : SHOWN };
	/* longer codes, which start with the same ones */
	const int ones = ones_of(c);
	const uint64_t longer = left == WINDOW && ones < WINDOW && ones >= 16 - WINDOW ? new_step(63, ones, 0, KIND) : 0;
	for (int i = 0; i < at; i++)
	COUNTS(i, at, NEW_ENTRIES(out, 1 << left))
		fill_steps(out + ENTRIES(i), 1, 0, longer, wide);
}

/* The entries for the start of a block, if it has a code with n bits for a
 * first coefficient of this size */
INLINE void
first_entries(uint64_t *out, const uint64_t *tails, const Most *most, int size, int n, int wide)
PROMISE(
	needs(n >= 1 && n <= WINDOW && size >= 0 && size < 256)
	SOME_ENTRIES(out, 1 << (WINDOW - n)) SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)))
	writes(NEW_ENTRIES(out, 1 << (WINDOW - n)))
)
{
	const int left = WINDOW - n, used = n + size, tail = left - size;
	if (size > MOST_DC)
		fill_steps(out, 1 << left, 0, UNKNOWN, wide);
	else if (tail < 0)
		fill_steps(out, 1 << left, 0, used <= MOST_SHIFT ? new_step(used, used, 1, KIND + ((uint32_t) LONG_CHANGE << AT_SUM)) :
			new_step(63, used - LATER, 1, 3 * KIND + ((uint32_t) LONG_CHANGE << AT_SUM)), wide);
	else
		for (int j = 0; j < 1 << size; j++)
		COUNTS(j, 1 << size, NEW_ENTRIES(out, 1 << left))
			copy_steps(out + ENTRIES(j << tail), tails + ENTRIES(1 << tail), 1 << tail, most[tail], 1, 0,
				new_step(used, used, 1, KIND + ((uint32_t) extend(~j & ((1 << size) - 1), size) << AT_SUM)), wide);
}

INLINE void
first_steps(uint64_t *out, const uint64_t *tails, const Most *most, const Codes *dc, int wide)
PROMISE(
	SOME_ENTRIES(out, TABLE) SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(dc, sizeof(*dc)))
	writes(NEW_ENTRIES(out, TABLE))
)
{
	int at = TABLE;
	uint8_t k = 0;
	for (int n = 1; n <= WINDOW; n++)
	CODES_LOOP(n, k, at, WINDOW, NEW_ENTRIES(out, TABLE))
		for (int i = 0; i < dc->counts[n] && at >= 1 << (WINDOW - n); i++, k++)
		CODES_LOOP_INSIDE(i, k, at, dc->counts[n], WINDOW, NEW_ENTRIES(out, TABLE))
		{
			at -= 1 << (WINDOW - n);
			first_entries(out + ENTRIES(at), tails, most, dc->symbols[k], n, wide);
		}
	for (int i = 0; i < at; i++)
	COUNTS(i, at, NEW_ENTRIES(out, TABLE))
		fill_steps(out + ENTRIES(i), 1, 0, UNKNOWN, wide);
}

/* The rest of a long code: its last bits, and what they mean */
INLINE void
rest_entries(uint64_t *out, int bits, int code, int symbol, int wide)
PROMISE(
	needs(bits >= 1 && bits <= WINDOW && code >= 0 && code < 1 << bits && symbol >= 0 && symbol < 256)
	SOME_ENTRIES(out, TABLE)
	writes(NEW_ENTRIES(out, TABLE))
)
{
	const int run = symbol >> 4, size = symbol & 15, used = bits + size, passed = run + 1;
	fill_steps(out + ENTRIES(((1 << bits) - 1 - code) << (WINDOW - bits)), 1 << (WINDOW - bits),
		(uint64_t) size << (run < SHOWN ? 8 * (SHOWN - passed) : 0),
		!size && run < 15 ? new_step(63, bits, 0, NEXT_BLOCK - 2 * KIND) :
		wide && size ? new_step(63, used, passed, -KIND - PLAIN) :
		used <= MOST_SHIFT ? new_step(used, used, passed, -KIND) : new_step(63, used - LATER, passed, KIND), wide);
}

INLINE void
rest_steps(uint64_t *out, const Codes *ac, int wide)
PROMISE(
	SOME_ENTRIES(out, TABLE)
	needs(object(ac, sizeof(*ac)))
	writes(NEW_ENTRIES(out, TABLE))
)
{
	const int ones = ones_of(ac);
	uint8_t k = 0;
	for (int n = 1; n <= WINDOW; n++)
	LOOP(writes(n, k) keeps(n >= 1 && n <= WINDOW + 1) lessens(WINDOW + 1 - n))
		k += ac->counts[n];
	fill_steps(out, TABLE, 0, UNKNOWN, wide);
	for (int n = WINDOW + 1; n <= 16; n++)
	LOOP(writes(n, k, NEW_ENTRIES(out, TABLE)) keeps(n > WINDOW && n <= 17) lessens(17 - n))
		for (int i = 0; i < ac->counts[n]; i++, k++)
		LOOP(writes(i, k, NEW_ENTRIES(out, TABLE)) keeps(i >= 0 && i <= ac->counts[n]) lessens(ac->counts[n] - i))
		{
			const int bits = n - ones;
			if (bits >= 1 && bits <= WINDOW)
				rest_entries(out, bits, (k - ac->offset[n]) & ((1 << bits) - 1), ac->symbols[k], wide);
		}
}

INLINE void
build_steps(uint64_t *t, const Codes *dc, const Codes *ac, int wide)
{
	uint64_t *const rest = t + ENTRIES(2 * TABLE), *const later = t + ENTRIES(3 * TABLE);
	/* The table for the rest of a long code isn't needed yet. */
	uint64_t *const tails = rest;
	Most most[WINDOW + 1] = { { 0, 0 } };
	fill_steps(tails + ENTRIES(1), 1, 0, 0, wide);
	for (int left = 1; left < WINDOW; left++)
	LOOP(writes(left, whole(most), NEW_ENTRIES(t, 4 * TABLE)) keeps(left >= 1 && left <= WINDOW) lessens(WINDOW - left))
		code_steps(tails + ENTRIES(1 << left), tails, most, ac, left, wide);
	code_steps(t + ENTRIES(TABLE), tails, most, ac, WINDOW, wide);
	first_steps(t, tails, most, dc, wide);

	enum { TAIL = TABLE >> LATER };
	for (int j = 0; j < 1 << LATER; j++)
	COUNTS(j, 1 << LATER, NEW_ENTRIES(t, 4 * TABLE))
		copy_steps(later + ENTRIES(j * TAIL), tails + ENTRIES(TAIL), TAIL, most[WINDOW - LATER], 0, 0, new_step(LATER, LATER, 0, -2 * KIND), wide);
	rest_steps(rest, ac, wide);
	for (int kind = 0; kind < 4; kind++)
	COUNTS(kind, 4, NEW_ENTRIES(t, 4 * TABLE))
		fill_steps(t + ENTRIES(kind * TABLE), 1, 0, 0, wide);
}

/* In promises: the codes, and room for the tables of all kinds */
#define FOR_STEPS(size) \
	needs(object(t, size) && object(dc, sizeof(*dc)) && object(ac, sizeof(*ac))) \
	writes(bytes(t, size))

STEP void
narrow_steps(uint64_t *t, const Codes *dc, const Codes *ac)
PROMISE(FOR_STEPS(sizeof(*t) * 4 * TABLE))
{
	build_steps(t, dc, ac, 0);
}

STEP void
wide_steps(uint64_t *t, const Codes *dc, const Codes *ac)
PROMISE(FOR_STEPS(sizeof(*t) * 8 * TABLE))
{
	build_steps(t, dc, ac, 1);
}
