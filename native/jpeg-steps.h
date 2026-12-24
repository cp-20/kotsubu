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
 *   bits 32-38  room for the shifts of a round, all ones at its start
 *   bits 39-63  the bit in memory that is AHEAD places in front of the next one
 *
 * The data is in reverse order, so that places count down. It's inverted, too.
 * A lookup also drops its bits from a word, all of them when a block ends. The
 * word is zero then, which stands for a code of only ones. That doesn't exist,
 * so its entry is zero, too: nothing happens until the next round.
 *
 * The lower half of an entry is a number without a sign, although it can stand
 * for a negative one. What it borrows comes from the room for the shifts. */
enum {
	LANES = 4,
	ROUNDS = 48,                   /* in a turn. A block's number has to stay below 64. */
	WINDOW = 12,                   /* the bits that a lookup sees */
	AHEAD = 56,
	MOST_SHIFT = 22,               /* a lookup drops up to as many, except at the end of a round */
	LATER = 8,
	MOST_PASSED = 21,              /* coefficients in a lookup, less than 64 in a round */
	SHOWN = 8,                     /* coefficients of a lookup that can have values */
	AT_BLOCK = 7, AT_KIND = 13, AT_SUM = 16, AT_PLACE = 39,
	LONG_CHANGE = -32768,          /* a first coefficient that doesn't fit */
};
FITS(2 * MOST_SHIFT + WINDOW, AHEAD + 1);

/* A block starts, then its codes follow. The other kinds are the rest of a
 * long code, and the last LATER bits of a value. */
enum { NEXT_BLOCK = 1 << AT_BLOCK, KIND = 1 << AT_KIND, PLAIN = 1 << 15, LEFT_MASK = 127 };
/* This bit is set until a block has all of its 64 coefficients. */
#define OPEN 64u
#define SUM_MASK (~0u << AT_SUM)
#define ROOM ((uint64_t) 127 << 32)
#define BLOCK_OF(x) ((uint32_t) (x) >> AT_BLOCK & 63)
#define KIND_OF(x) ((uint32_t) (x) >> AT_KIND & 3)
/* The number of the block and what comes next in it */
#define INDEX_OF(x) ((uint32_t) (x) >> AT_BLOCK & 255)

INLINE uint64_t
step(int shift, int bits, int passed, uint32_t more)
{
	return (uint64_t) (bits << 7 | shift) << 32 | (uint32_t) (passed - more);
}

/* The next code isn't in the table: drop the word, but stay in front of it. */
#define UNKNOWN step(63, 0, 0, 0)

/* There is a table for each kind, one behind the other. They are narrow or
 * wide. A wide one is for when the other coefficients are needed. Its entries
 * have two numbers: first the values of up to eight coefficients, with the next
 * one in the highest byte, and then the step. A value that can't be there has
 * its size in its place, or in the lowest byte if that is too far. */
#define ENTRIES(n) ((size_t) (n) << wide)
enum { TABLE = 1 << WINDOW };

/* n entries, a power of two */
INLINE void
fill_steps(uint64_t *out, int n, uint64_t values, uint64_t e, int wide)
{
	const vec v = wasm_u64x2_make(wide ? values : e, e);
	if (!wide && n == 1)
		*out = e;
	else
		for (uint64_t *const end = out + ENTRIES(n); out < end; out += 2)
			wasm_v128_store(out, v);
}

/* What the entries for some bits have at most: coefficients that they pass,
 * and those that can have values */
typedef struct { uint8_t passed, reach; } Most;

/* n entries like those in `from`, but behind another step with a value and the
 * coefficients that it passes. Where that gets too much, take only this step. */
INLINE void
copy_steps(uint64_t *out, const uint64_t *from, int n, Most most, int passed, uint64_t values, uint64_t first, int wide)
{
	const vec add = wasm_u64x2_make(wide ? values : first, first);
	/* the bytes of coefficients that don't fit in */
	const uint64_t low = passed < SHOWN ? ((uint64_t) 1 << 8 * passed) - 1 : ~(uint64_t) 0;
	uint64_t *const end = out + ENTRIES(n);
	if (most.passed + passed > MOST_PASSED)
		for (; out < end; out += ENTRIES(1), from += ENTRIES(1)) {
			const uint64_t e = from[wide];
			const int alone = (e & LEFT_MASK) + passed > MOST_PASSED || (wide && *from & low);
			if (wide)
				*out = alone || passed >= SHOWN ? values : values + (*from >> 8 * passed);
			out[wide] = alone ? first : ((first >> 32) + (e >> 32)) << 32 | (uint32_t) (first + e);
		}
	else if (!wide && n == 1)
		wasm_v128_store64_lane(out, wasm_i32x4_add(wasm_v128_load64_zero(from), add), 0);
	else if (!wide)
		for (; out < end; out += 2, from += 2)
			wasm_v128_store(out, wasm_i32x4_add(wasm_v128_load(from), add));
	else {
		int8_t order[16];
		for (int i = 0; i < 16; i++)
			order[i] = i >= SHOWN ? i : i + passed < SHOWN ? i + passed : -1;
		const vec moved = wasm_v128_load(order), lost = wasm_u64x2_make(low, 0);
		if (most.reach + passed <= SHOWN)
			for (; out < end; out += 2, from += 2)
				wasm_v128_store(out, wasm_i32x4_add(wasm_i8x16_swizzle(wasm_v128_load(from), moved), add));
		else
			for (; out < end; out += 2, from += 2) {
				const vec v = wasm_v128_load(from);
				wasm_v128_store(out, wasm_v128_any_true(wasm_v128_and(v, lost)) ? add :
					wasm_i32x4_add(wasm_i8x16_swizzle(v, moved), add));
			}
	}
}

/* What to do for the lowest `left` bits of a window, if there is a code of
 * other coefficients in front of them. tails has the same for less bits, from
 * entry 1 << bits on. In a wide table, a code belongs to an entry only if its
 * value does, too. Otherwise the value can go on behind the window. */
INLINE void
code_steps(uint64_t *out, const uint64_t *tails, Most *most, const Codes *c, int left, int wide)
{
	const int whole = left == WINDOW;
	uint64_t *end = out + ENTRIES(1 << left);
	int all = 0, far = 0;
	for (int n = 1, k = 0; n <= left; n++)
		for (int i = 0; i < c->counts[n]; i++, k++) {
			const int run = c->symbols[k] >> 4, size = c->symbols[k] & 15, rest = left - n, used = n + size;
			int passed = run + 1, reach = 0;
			const uint64_t e = step(used, used, passed, 0);
			end -= ENTRIES(1 << rest);
			if (!size && run < 15) {
				fill_steps(end, 1 << rest, 0, step(63 - WINDOW + left, n, 0, NEXT_BLOCK - KIND), wide);
				continue;
			}
			if (wide && size && (size > rest || size > 7 || run >= SHOWN))
				fill_steps(end, 1 << rest, whole ? (uint64_t) size << (run < SHOWN ? 8 * (SHOWN - passed) : 0) : 0,
					whole ? step(63, used, passed, -PLAIN) : 0, wide);
			else if (size > rest)
				fill_steps(end, 1 << rest, 0, used <= MOST_SHIFT - WINDOW + left ? e :
					whole ? step(63, used - LATER, passed, 2 * KIND) : 0, wide);
			else {
				const int tail = rest - size;
				for (int j = 0; j < 1 << size; j++)
					copy_steps(end + ENTRIES(j << tail), tails + ENTRIES(1 << tail), 1 << tail, most[tail], passed,
						wide && size ? (uint64_t) (uint8_t) extend(~j & ((1 << size) - 1), size) << 8 * (SHOWN - passed) : 0, e, wide);
				reach = most[tail].reach || size ? most[tail].reach + passed : 0;
				passed += most[tail].passed;
			}
			if (passed > all)
				all = passed;
			if (reach > far)
				far = reach;
		}
	most[left] = (Most) { all < MOST_PASSED ? all : MOST_PASSED, far < SHOWN ? far : SHOWN };
	/* longer codes, which start with the same ones */
	const int ones = __builtin_clz(~(c->limit[WINDOW] << 16));
	while (end > out) {
		end -= ENTRIES(1);
		fill_steps(end, 1, 0, whole && ones < WINDOW && ones >= 16 - WINDOW ? step(63, ones, 0, KIND) : 0, wide);
	}
}

INLINE void
build_steps(uint64_t *t, const Codes *dc, const Codes *ac, int wide)
{
	uint64_t *const start = t, *const other = t + ENTRIES(TABLE), *const rest = t + ENTRIES(2 * TABLE), *const later = t + ENTRIES(3 * TABLE);
	/* The table for the rest of a long code isn't needed yet. */
	uint64_t *const tails = rest;
	Most most[WINDOW + 1] = { { 0, 0 } };
	fill_steps(tails + ENTRIES(1), 1, 0, 0, wide);
	for (int left = 1; left < WINDOW; left++)
		code_steps(tails + ENTRIES(1 << left), tails, most, ac, left, wide);
	code_steps(other, tails, most, ac, WINDOW, wide);

	uint64_t *end = start + ENTRIES(TABLE);
	for (int n = 1, k = 0; n <= WINDOW; n++)
		for (int i = 0; i < dc->counts[n]; i++, k++) {
			const int size = dc->symbols[k], left = WINDOW - n, used = n + size;
			end -= ENTRIES(1 << left);
			if (size > 11)
				fill_steps(end, 1 << left, 0, UNKNOWN, wide);
			else if (size > left)
				fill_steps(end, 1 << left, 0, used <= MOST_SHIFT ? step(used, used, 1, KIND + ((uint32_t) LONG_CHANGE << AT_SUM)) :
					step(63, used - LATER, 1, 3 * KIND + ((uint32_t) LONG_CHANGE << AT_SUM)), wide);
			else
				for (int j = 0, tail = left - size; j < 1 << size; j++)
					copy_steps(end + ENTRIES(j << tail), tails + ENTRIES(1 << tail), 1 << tail, most[tail], 1, 0,
						step(used, used, 1, KIND + ((uint32_t) extend(~j & ((1 << size) - 1), size) << AT_SUM)), wide);
		}
	while (end > start) {
		end -= ENTRIES(1);
		fill_steps(end, 1, 0, UNKNOWN, wide);
	}

	for (int j = 0; j < TABLE; j += TABLE >> LATER)
		copy_steps(later + ENTRIES(j), tails + ENTRIES(TABLE >> LATER), TABLE >> LATER, most[WINDOW - LATER], 0, 0,
			step(LATER, LATER, 0, -2 * KIND), wide);

	const int ones = __builtin_clz(~(ac->limit[WINDOW] << 16));
	int k = 0;
	for (int n = 1; n <= WINDOW; n++)
		k += ac->counts[n];
	fill_steps(rest, TABLE, 0, UNKNOWN, wide);
	for (int n = WINDOW + 1; n <= 16; n++)
		for (int i = 0; i < ac->counts[n]; i++, k++) {
			const int bits = n - ones, run = ac->symbols[k] >> 4, size = ac->symbols[k] & 15, used = bits + size, passed = run + 1;
			if (bits > WINDOW)
				continue;
			const int code = (k - ac->offset[n]) & ((1 << bits) - 1);
			fill_steps(rest + ENTRIES(((1 << bits) - 1 - code) << (WINDOW - bits)), 1 << (WINDOW - bits),
				(uint64_t) size << (run < SHOWN ? 8 * (SHOWN - passed) : 0),
				!size && run < 15 ? step(63, bits, 0, NEXT_BLOCK - 2 * KIND) :
				wide && size ? step(63, used, passed, -KIND - PLAIN) :
				used <= MOST_SHIFT ? step(used, used, passed, -KIND) : step(63, used - LATER, passed, KIND), wide);
		}
	for (int kind = 0; kind < 4; kind++)
		fill_steps(t + ENTRIES(kind * TABLE), 1, 0, 0, wide);
}

STEP void
narrow_steps(uint64_t *t, const Codes *dc, const Codes *ac)
{
	build_steps(t, dc, ac, 0);
}

STEP void
wide_steps(uint64_t *t, const Codes *dc, const Codes *ac)
{
	build_steps(t, dc, ac, 1);
}
