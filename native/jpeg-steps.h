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
	needs((n) >= 1 && (n) <= TABLE && !((n) & ((n) - 1)) && (wide == 0 || wide == 1) && object(t, sizeof(*(t)) * ENTRIES(n)))
/* A loop over them which writes 16 bytes at a time, if there are as many */
#define FEW_ENTRIES(n) (ENTRIES(n) < 4)
#define FOR_ENTRIES(i, t, n) for (int i = 0; i < (int) ENTRIES(n); i += 4) \
	LOOP(writes(i, NEW_ENTRIES(t, n)) keeps(i >= 0 && i <= (int) ENTRIES(n) && !(i & 3)) lessens((int) ENTRIES(n) - i))
/* and one for up to two entries of a narrow table */
#define FOR_FEW(i, t, n) for (int i = 0; i < n; i++) COUNTS(i, n, NEW_ENTRIES(t, n))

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

INLINE void
fill_steps(uint32_t *out, int n, uint64_t values, uint64_t e, int wide)
PROMISE(SOME_ENTRIES(out, n) writes(NEW_ENTRIES(out, n)))
{
	const vec v = entry_of(values, e, wide);
	if (FEW_ENTRIES(n))
		FOR_FEW(i, out, n)
			out[i] = e;
	else
		FOR_ENTRIES(i, out, n)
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

/* n entries like those in `from`, but behind another step with a value and the
 * coefficients that it passes. Where that gets too much, take only this step. */
INLINE void
copy_steps(uint32_t *out, const uint32_t *from, int n, Most most, int passed, uint64_t values, uint64_t first, int wide)
PROMISE(SOME_ENTRIES(out, n) SOME_ENTRIES(from, n) needs(passed >= 0 && passed <= 16) writes(NEW_ENTRIES(out, n)))
{
	const vec add = entry_of(values, first, wide);
	/* the bytes of coefficients that don't fit in */
	const uint64_t low = passed < SHOWN ? ((uint64_t) 1 << 8 * passed) - 1 : ~(uint64_t) 0;
	if (most.passed + passed > MOST_PASSED)
		for (int i = 0; i < n; i++)
		COUNTS(i, n, NEW_ENTRIES(out, n))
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
		FOR_FEW(i, out, n)
			out[i] = first + from[i];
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
				wasm_v128_store(out + i, wasm_i32x4_add(pick(wasm_v128_load(from + i), moved), add));
		else
			FOR_ENTRIES(i, out, n)
			{
				const vec v = wasm_v128_load(from + i);
				wasm_v128_store(out + i, wasm_v128_any_true(wasm_v128_and(v, lost)) ? add :
					wasm_i32x4_add(pick(v, moved), add));
			}
	}
}

/* The entries for a code with n bits and this symbol, if it's the next one of
 * the `left` bits. Returns what they have at most. See code_steps(). */
INLINE Most
code_entries(uint32_t *out, const uint32_t *tails, const Most *most, int symbol, int n, int left, int wide)
PROMISE(
	needs(left >= 1 && left <= WINDOW && n >= 1 && n <= left && symbol >= 0 && symbol < 256)
	SOME_ENTRIES(out, 1 << (left - n)) SOME_ENTRIES(tails, 1 << left)
	needs(object(most, sizeof(*most) * (WINDOW + 1)))
	writes(NEW_ENTRIES(out, 1 << (left - n)))
)
{
	const int run = symbol >> 4, size = symbol & 15, rest = left - n, used = n + size, passed = run + 1, whole = left == WINDOW;
	const uint64_t e = new_step(used, used, passed, 0, wide);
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
	return __builtin_clz(~((uint32_t) c->limit[WINDOW] << 16));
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
code_steps(uint32_t *out, const uint32_t *tails, Most *most, const Codes *c, int left, int wide)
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
	const uint64_t longer = left == WINDOW && ones < WINDOW && ones >= 16 - WINDOW ? new_step(63, ones, 0, KIND, wide) : 0;
	for (int i = 0; i < at; i++)
	COUNTS(i, at, NEW_ENTRIES(out, 1 << left))
		fill_steps(out + ENTRIES(i), 1, 0, longer, wide);
}

/* The entries for the start of a block, if it has a code with n bits for a
 * first coefficient of this size */
INLINE void
first_entries(uint32_t *out, const uint32_t *tails, const Most *most, int size, int n, int wide)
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
		fill_steps(out, 1 << left, 0, both_steps(first_change(LONG_CHANGE, wide), used <= MOST_SHIFT ?
			new_step(used, used, 1, KIND, wide) : new_step(63, used - LATER, 1, 3 * KIND, wide)), wide);
	else
		for (int j = 0; j < 1 << size; j++)
		COUNTS(j, 1 << size, NEW_ENTRIES(out, 1 << left))
			copy_steps(out + ENTRIES(j << tail), tails + ENTRIES(1 << tail), 1 << tail, most[tail], 1, 0,
				both_steps(first_change(extend(~j & ((1 << size) - 1), size), wide), new_step(used, used, 1, KIND, wide)), wide);
}

INLINE void
first_steps(uint32_t *out, const uint32_t *tails, const Most *most, const Codes *dc, int wide)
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
rest_entries(uint32_t *out, int bits, int code, int symbol, int wide)
PROMISE(
	needs(bits >= 1 && bits <= WINDOW && code >= 0 && code < 1 << bits && symbol >= 0 && symbol < 256)
	SOME_ENTRIES(out, TABLE)
	writes(NEW_ENTRIES(out, TABLE))
)
{
	const int run = symbol >> 4, size = symbol & 15, used = bits + size, passed = run + 1;
	fill_steps(out + ENTRIES(((1 << bits) - 1 - code) << (WINDOW - bits)), 1 << (WINDOW - bits),
		(uint64_t) size << (run < SHOWN ? 8 * (SHOWN - passed) : 0),
		!size && run < 15 ? new_step(63, bits, 0, NEXT_BLOCK - 2 * KIND, wide) :
		wide && size ? new_step(63, used, passed, -KIND - PLAIN, wide) :
		used <= MOST_SHIFT ? new_step(used, used, passed, -KIND, wide) : new_step(63, used - LATER, passed, KIND, wide), wide);
}

INLINE void
rest_steps(uint32_t *out, const Codes *ac, int wide)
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
build_steps(uint32_t *t, const Codes *dc, const Codes *ac, int wide)
{
	uint32_t *const rest = t + ENTRIES(2 * TABLE), *const later = t + ENTRIES(3 * TABLE);
	/* The table for the rest of a long code isn't needed yet. */
	uint32_t *const tails = rest;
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
		copy_steps(later + ENTRIES(j * TAIL), tails + ENTRIES(TAIL), TAIL, most[WINDOW - LATER], 0, 0, new_step(LATER, LATER, 0, -2 * KIND, wide), wide);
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
narrow_steps(uint32_t *t, const Codes *dc, const Codes *ac)
PROMISE(FOR_STEPS(sizeof(*t) * 4 * TABLE))
{
	build_steps(t, dc, ac, 0);
}

STEP void
wide_steps(vec *t, const Codes *dc, const Codes *ac)
PROMISE(FOR_STEPS(sizeof(*t) * 4 * TABLE))
{
	build_steps((uint32_t *) t, dc, ac, 1);
}

/* How much a first coefficient changes, by the next bits. This is for narrow tables,
 * which have no sums. codes: for first coefficients */
STEP void
first_changes(int16_t *t, const Codes *codes)
PROMISE(
	needs(object(t, sizeof(*t) * TABLE) && object(codes, sizeof(*codes)))
	writes(bytes(t, sizeof(*t) * TABLE))
)
{
	int at = TABLE;
	uint8_t k = 0;
	for (int n = 1; n <= WINDOW; n++)
	CODES_LOOP(n, k, at, WINDOW, bytes(t, sizeof(*t) * TABLE))
		for (int i = 0; i < codes->counts[n] && at >= 1 << (WINDOW - n); i++, k++)
		CODES_LOOP_INSIDE(i, k, at, codes->counts[n], WINDOW, bytes(t, sizeof(*t) * TABLE))
		{
			const int size = codes->symbols[k], rest = WINDOW - n - size;
			at -= 1 << (WINDOW - n);
			for (int j = 0; j < 1 << (WINDOW - n); j++)
			COUNTS(j, 1 << (WINDOW - n), bytes(t, sizeof(*t) * TABLE))
				t[at + j] = size > MOST_DC || rest < 0 ? LONG_CHANGE : extend(~(j >> rest) & ((1 << size) - 1), size);
		}
	for (int i = 0; i < at; i++)
	COUNTS(i, at, bytes(t, sizeof(*t) * TABLE))
		t[i] = LONG_CHANGE;
}
