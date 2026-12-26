/* The entropy-coded part of JPEG files. */
#pragma once
#include <stdint.h>
#include <string.h>
#include "contracts.h"
#include "jpeg-types.h"
#include "simd.h"

/* ---- Codes ---- */

enum {
	DC_BITS = 10, AC_BITS = 11, SKIP_BITS = 12,  /* for a lookup */
	MOST_CODE = 16, MOST_DC = 11, MOST_AC = 15,  /* of a code, and behind it */
	REFILLED = 56,                 /* after a refill, at least */
};
/* The codes between two refills have to fit in. These are the longest ones. */
#define FITS(bits, room) _Static_assert((bits) <= (room), "too many bits")

/* A lookup tells how many bits to drop in its lowest six bits, which is all
 * that a 64-bit shift looks at. The next eight are how the number of
 * coefficients changes that are left in the block, from -256 to -1. So a block
 * always comes to an end, whatever is in a table. The upper half is the
 * coefficient. These steps lead beyond the block: */
enum {
	/* Not in the table, nothing dropped. If only the coefficient doesn't fit in, the
	 * upper half is the symbol, and then the length of its code from bit 0. */
	STEP_SLOW = -64,
	STEP_END = -128,       /* the rest is zero */
};

#define STEP_OF(e) ((int32_t) (e) >> 6 | -256)
#define VALUE_OF(e) ((int32_t) (e) >> 16)
/* How many coefficients follow one in its block */
#define FOLLOWING(index) (63 - (index))

/* If values aren't needed, an entry has 16 bits: those to drop, then how many
 * coefficients it passes, less one. More than what is left also ends a block. */
#define PASSED(e) (((e) >> 6) + 1)
enum { PASSED_ONE = 1 << 6 };

typedef struct {
	/* The first coefficients: how many bits to drop, the size from bit 6
	 * and the length of the code from bit 10. Zero is for longer codes. */
	uint16_t dc[1 << DC_BITS];
	/* The others, one by one */
	uint32_t ac[1 << AC_BITS];
	/* The same without their values, but as many as possible at a time. Two of
	 * them never use more than the bits after a refill. */
	uint16_t skip[1 << SKIP_BITS];
} Tables;

/* The same as within() in loops, for a pointer that they change. Until this has
 * told where it is, not even comparing it is allowed. */
#define within_loop(low, p, high) (__CPROVER_same_object(low, p) && \
	__CPROVER_POINTER_OFFSET(p) >= __CPROVER_POINTER_OFFSET(low) && __CPROVER_POINTER_OFFSET(p) <= __CPROVER_POINTER_OFFSET(high))

/* What a coefficient with the given extra bits means */
INLINE int
extend(int extra, int size)
{
	return extra < 1 << size >> 1 ? extra - (1 << size) + 1 : extra;
}

/* Find the codes for a table as it is in the file. Returns 0 if it is invalid.
 * Everything below also works for invalid ones, but finds something else. */
STEP int
codes_ready(Codes *c)
PROMISE(
	needs(object(c, sizeof(*c)))
	writes(bytes(c->limit, sizeof(c->limit)), bytes(c->offset, sizeof(c->offset)), c->known)
)
{
	uint32_t code = 0, k = 0;
	c->known = 0;
	for (int n = 1; n <= 16; n++)
	LOOP(
		writes(n, code, k, bytes(c->limit, sizeof(c->limit)), bytes(c->offset, sizeof(c->offset)))
		keeps(n >= 1 && n <= 17)
		lessens(17 - n)
	)
	{
		c->offset[n] = k - code;
		k += c->counts[n];
		code += c->counts[n];
		/* There must be no code of only ones. */
		if (code >= 1u << n)
			return 0;
		c->limit[n] = code << (16 - n);
		code <<= 1;
	}
	return c->known = k <= 256;
}

/* How long the next code is, from its first 16 bits: one more than there are
 * limits that it reaches. 17 if there is none */
INLINE int
code_length(const Codes *c, uint32_t next)
PROMISE(needs(object(c, sizeof(*c))) writes() gives(returned >= 1 && returned <= 17))
{
	const vec v = wasm_i16x8_splat(next);
	const vec low = wasm_u16x8_ge(v, wasm_v128_load(c->limit + 1)), high = wasm_u16x8_ge(v, wasm_v128_load(c->limit + 9));
	return 1 + __builtin_popcount(wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(low, high)));
}

/* Its symbol */
INLINE int
symbol_of(const Codes *c, uint32_t next, int n)
{
	return c->symbols[(uint8_t) (c->offset[n] + (next >> (16 - n)))];
}

INLINE uint32_t
entry(int value, int step, int bits)
{
	return (uint32_t) value << 16 | (step & 255) << 6 | bits;
}

/* The entry for a code with n bits and this symbol, in front of these bits */
INLINE uint32_t
symbol_entry(int symbol, int n, uint64_t bits, int shift)
PROMISE(needs(symbol >= 0 && symbol < 256 && n >= 1 && n <= MOST_CODE && shift >= 0 && shift <= 15) writes())
{
	const int run = symbol >> 4, size = symbol & 15;
	if (!size)
		return run < 15 ? entry(run, STEP_END, n) : entry(0, -16, n);
	return entry(extend(bits << n >> (64 - size), size) * (1 << shift), -1 - run, n + size);
}

/* What the AC table would tell for the next code, whatever its size.
 * Returns 0 if there is no such code. */
STEP uint32_t
slow_code(const Codes *c, uint64_t bits, int shift)
PROMISE(
	needs(object(c, sizeof(*c)) && shift >= 0 && shift <= 15)
	writes()
)
{
	const uint32_t next = bits >> 48;
	const int n = code_length(c, next);
	if (n > MOST_CODE)
		return 0;
	return symbol_entry(symbol_of(c, next, n), n, bits, shift);
}

/* The next code of a block whose coefficients aren't needed, for those that
 * are not in the table */
INLINE unsigned
single_step(const Codes *c, uint64_t bits)
PROMISE(needs(object(c, sizeof(*c))) writes() gives(returned < 1 << 16))
{
	const uint32_t next = bits >> 48;
	const int n = code_length(c, next);
	if (n > MOST_CODE)
		return 0;
	const int symbol = symbol_of(c, next, n), run = symbol >> 4, size = symbol & 15;
	return (!size && run < 15 ? -STEP_END - 1 : run) << 6 | (n + size);
}

/* What the DC table would tell for a code that isn't in it. That can also be a
 * short one with a size that doesn't exist, which returns 0, too. */
INLINE unsigned
long_dc(const Codes *c, uint64_t bits)
PROMISE(needs(object(c, sizeof(*c))) writes() gives(returned < 1 << 16))
{
	const uint32_t next = bits >> 48;
	const int n = code_length(c, next), size = n > MOST_CODE ? MOST_DC + 1 : symbol_of(c, next, n);
	return size > MOST_DC ? 0 : n << 10 | size << 6 | (n + size);
}

STEP unsigned
slow_dc(const Codes *c, uint64_t bits)
PROMISE(needs(object(c, sizeof(*c))) writes() gives(returned < 1 << 16))
{
	return long_dc(c, bits);
}

/* The difference behind a code, from its entry in the DC table. These are
 * often too long for a table with their values. */
INLINE int
difference(unsigned e, uint64_t bits)
{
	const uint64_t extra = bits << (e >> 10);
	const int size = e >> 6 & 15, ones = (1 << size) - 1;
	return (int) (extra >> 1 >> (63 - size)) - (ones & (int) ~((int64_t) extra >> 63));
}

/* In a table, the codes follow each other. Each has the entries whose first
 * bits are the same. There is always room for valid ones. */
STEP void
dc_table(uint16_t *t, const Codes *c)
PROMISE(
	needs(object(t, sizeof(*t) << DC_BITS) && object(c, sizeof(*c)))
	writes(bytes(t, sizeof(*t) << DC_BITS))
)
{
	memset(t, 0, sizeof(*t) << DC_BITS);
	uint8_t k = 0;
	int at = 0;
	for (int n = 1; n <= DC_BITS; n++)
	LOOP(
		writes(n, k, at, bytes(t, sizeof(*t) << DC_BITS))
		keeps(n >= 1 && n <= DC_BITS + 1 && at >= 0 && at <= 1 << DC_BITS)
		lessens(DC_BITS + 1 - n)
	)
		for (int i = 0; i < c->counts[n]; i++, k++)
		LOOP(
			writes(i, k, at, bytes(t, sizeof(*t) << DC_BITS))
			keeps(i >= 0 && i <= c->counts[n] && at >= 0 && at <= 1 << DC_BITS)
			lessens(c->counts[n] - i)
		)
		{
			const int size = c->symbols[k], stop = at + (1 << (DC_BITS - n));
			if (stop > 1 << DC_BITS)
				return;
			for (; size <= MOST_DC && at < stop; at++)
			COUNTS(at, stop, bytes(t, sizeof(*t) << DC_BITS))
				t[at] = n << 10 | size << 6 | (n + size);
			at = stop;
		}
}

/* The entries for a code with n bits. shift, runs, single: see ac_table() */
INLINE void
ac_entries(uint32_t *t, int n, int symbol, int shift, int runs, int single)
PROMISE(
	needs(n >= 1 && n <= AC_BITS && symbol >= 0 && symbol < 256 && shift >= 0 && shift <= 15)
	needs(object(t, sizeof(*t) << (AC_BITS - n)))
	writes(bytes(t, sizeof(*t) << (AC_BITS - n)))
)
{
	const int run = symbol >> 4, size = symbol & 15, rest = AC_BITS - n - size;
	if (size > 1 && single)
		return;
	if (rest < 0) {
		for (int i = 0; i < 1 << (AC_BITS - n); i++)
		COUNTS(i, 1 << (AC_BITS - n), bytes(t, sizeof(*t) << (AC_BITS - n)))
			t[i] = entry(symbol << 8 | n, STEP_SLOW, 0);
		return;
	}
	const int step = size || run == 15 ? -1 - run : STEP_END, more = runs && step == STEP_END ? run : 0;
	for (int i = 0; i < 1 << size; i++)
	COUNTS(i, 1 << size, bytes(t, sizeof(*t) << (AC_BITS - n)))
	{
		const uint32_t e = entry(size ? extend(i, size) * (1 << shift) : more, step, n + size);
		for (int j = 0; j < 1 << rest; j++)
		COUNTS(j, 1 << rest, bytes(t, sizeof(*t) << (AC_BITS - n)))
			t[(i << rest) + j] = e;
	}
}

/* A table with values, for the other coefficients or for a scan with only the
 * first ones. shift: the scale of the coefficients. runs: whether symbols
 * without a size can end several blocks. Then they have a value, how many
 * bits follow for their number. single: leave out coefficients with more than
 * one bit. */
STEP void
ac_table(uint32_t *t, const Codes *c, int shift, int runs, int single)
PROMISE(
	needs(object(t, sizeof(*t) << AC_BITS) && object(c, sizeof(*c)) && shift >= 0 && shift <= 15)
	writes(bytes(t, sizeof(*t) << AC_BITS))
)
{
	for (int i = 0; i < 1 << AC_BITS; i++)
	COUNTS(i, 1 << AC_BITS, bytes(t, sizeof(*t) << AC_BITS))
		t[i] = entry(0, STEP_SLOW, 0);
	uint8_t k = 0;
	int at = 0;
	for (int n = 1; n <= AC_BITS; n++)
	LOOP(
		writes(n, k, at, bytes(t, sizeof(*t) << AC_BITS))
		keeps(n >= 1 && n <= AC_BITS + 1 && at >= 0 && at <= 1 << AC_BITS)
		lessens(AC_BITS + 1 - n)
	)
		for (int i = 0; i < c->counts[n]; i++, k++)
		LOOP(
			writes(i, k, at, bytes(t, sizeof(*t) << AC_BITS))
			keeps(i >= 0 && i <= c->counts[n] && at >= 0 && at <= 1 << AC_BITS)
			lessens(c->counts[n] - i)
		)
		{
			const int from = at;
			at += 1 << (AC_BITS - n);
			if (at > 1 << AC_BITS)
				return;
			ac_entries(t + from, n, c->symbols[k], shift, runs, single);
		}
}

/* The entries for a code with n bits in one of the tables of skip_table() */
INLINE void
skip_entries(uint16_t *t, const uint16_t *shorter, int bits, int n, int symbol)
PROMISE(
	needs(bits >= 1 && bits <= SKIP_BITS && n >= 1 && n <= bits && symbol >= 0 && symbol < 256)
	needs(object(t, sizeof(*t) << (bits - n)) && object(shorter, sizeof(*shorter) << bits))
	writes(bytes(t, sizeof(*t) << (bits - n)))
)
{
	const int run = symbol >> 4, size = symbol & 15, end = !size && run < 15, rest = bits - n - size;
	const unsigned first = (end ? -STEP_END : run + 1) << 6 | (n + size);
	/* The bits of the coefficient can be behind those of the index. */
	if (rest <= 0 || end)
		for (int i = 0; i < 1 << (bits - n); i++)
		COUNTS(i, 1 << (bits - n), bytes(t, sizeof(*t) << (bits - n)))
			t[i] = first;
	else
		for (int i = 0; i < 1 << size; i++)
		COUNTS(i, 1 << size, bytes(t, sizeof(*t) << (bits - n)))
			for (int j = 0; j < 1 << rest; j++)
			COUNTS(j, 1 << rest, bytes(t, sizeof(*t) << (bits - n)))
			{
				/* Without an end, a step to 128 or more would look like one. */
				const unsigned both = first + shorter[(1 << rest) + j];
				t[(i << rest) + j] = (both >> 6 & 127) > 64 ? first : both;
			}
}

/* One of the tables of skip_table(). Here an entry has all coefficients that
 * it passes from bit 6 on, or is zero if there is no code. */
STEP void
skip_codes(uint16_t *t, const uint16_t *shorter, const Codes *c, int bits)
PROMISE(
	needs(bits >= 1 && bits <= SKIP_BITS && object(c, sizeof(*c)))
	needs(object(t, sizeof(*t) << bits) && object(shorter, sizeof(*shorter) << bits))
	writes(bytes(t, sizeof(*t) << bits))
)
{
	uint8_t k = 0;
	int at = 0;
	for (int n = 1; n <= bits; n++)
	LOOP(
		writes(n, k, at, bytes(t, sizeof(*t) << bits))
		keeps(n >= 1 && n <= bits + 1 && at >= 0 && at <= 1 << bits)
		lessens(bits + 1 - n)
	)
		for (int i = 0; i < c->counts[n]; i++, k++)
		LOOP(
			writes(i, k, at, bytes(t, sizeof(*t) << bits))
			keeps(i >= 0 && i <= c->counts[n] && at >= 0 && at <= 1 << bits)
			lessens(c->counts[n] - i)
		)
		{
			const int from = at;
			at += 1 << (bits - n);
			if (at > 1 << bits)
				return;
			skip_entries(t + from, shorter, bits, n, c->symbols[k]);
		}
	memset(t + at, 0, sizeof(*t) * ((1 << bits) - at));
}

/* Each entry holds as many symbols as its bits tell. For what follows the
 * first one, look at the same table for fewer bits. Those are built first,
 * one behind the other. */
STEP void
skip_table(uint16_t *t, const Codes *c)
PROMISE(
	needs(object(t, sizeof(*t) << SKIP_BITS) && object(c, sizeof(*c)))
	writes(bytes(t, sizeof(*t) << SKIP_BITS))
)
{
	static uint16_t shorter[1 << SKIP_BITS];
	shorter[1] = 0;                /* for no bits. The table for n bits starts at 1 << n. */
	for (int bits = 1; bits < SKIP_BITS; bits++)
	COUNTS(bits, SKIP_BITS, whole(shorter))
		skip_codes(shorter + (1 << bits), shorter, c, bits);
	skip_codes(t, shorter, c, SKIP_BITS);
	for (int i = 0; i < 1 << SKIP_BITS; i++)
	COUNTS(i, 1 << SKIP_BITS, bytes(t, sizeof(*t) << SKIP_BITS))
		t[i] = (t[i] ? t[i] : -STEP_SLOW * PASSED_ONE) - PASSED_ONE;
}

/* ---- Input ---- */

enum {
	/* No MCU has more bytes, whatever is in the tables: ten blocks with 64
	 * lookups, which drop up to 63 bits each. What is behind the end of a scan
	 * also counts. */
	MOST_LOOKUPS = 64, MOST_DROPPED = 63,
	MCU_BYTES = 5120,
	/* There is as much below the end, and what is left goes to the top. */
	INPUT_TOP = INPUT_ROOM - 16,
};
FITS(10 * MOST_LOOKUPS * MOST_DROPPED + 63, (MCU_BYTES - 16) * 8);

/* In promises: where a reader can be. If more input follows, there is an MCU
 * between the floor and the end. */
#define BITS(b) ((b)->end >= MCU_BYTES && (b)->end <= INPUT_ROOM && (b)->floor == FLOOR(b) && \
	(b)->at >= ((b)->over ? 0 : (b)->end - 16) && (b)->at <= INPUT_TOP)
/* `at` is up to eight bytes behind what was used. The last MCU doesn't go on
 * behind the end, but only what comes next tells that it is the last one. */
#define FLOOR(b) ((b)->over ? (b)->end - 16 : (b)->end < INPUT_ROOM - MCU_BYTES ? (b)->end + MCU_BYTES : INPUT_ROOM)

/* Where the reader is within a row, as a copy which can stay in registers. After
 * a refill all 64 bits are valid, although only 56 or more of them are counted.
 * No more than those can be dropped. */
typedef struct {
	uint64_t bits;
	uint32_t count;
	const uint8_t *at;
} Cursor;

INLINE Cursor
cursor_of(const Bits *b)
{
	return (Cursor) { b->bits, b->count, b->bytes + b->at };
}

INLINE void
keep_cursor(Bits *b, const Cursor *in)
{
	b->bits = in->bits;
	b->count = in->count;
	b->at = in->at - b->bytes;
}

INLINE uint64_t
eight_bytes(const uint8_t *p)
PROMISE(needs(object(p, 8)) writes())
{
	uint64_t v;
	memcpy(&v, p, 8);
	return v;
}

/* Take the bytes that fit in. */
INLINE void
refill(Cursor *in)
{
	in->bits |= eight_bytes(in->at) >> (in->count & 63);
	in->at -= ~in->count >> 3 & 7;
	in->count |= REFILLED;
}

/* Drop the number of bits that the lowest six of n tell. */
INLINE void
drop(Cursor *in, uint32_t n)
{
	in->bits <<= n & 63;
	in->count -= n;
}

/* The entry of a table for the next `size` bits. It can be anything. */
INLINE unsigned
look16(const uint16_t *table, int size, const Cursor *in)
PROMISE(needs(object(in, sizeof(*in)) && size >= 1 && size <= 16 && object(table, sizeof(*table) << size)) writes() gives(returned < 1 << 16))
{
	return table[in->bits >> (64 - size)];
}

INLINE uint32_t
look32(const uint32_t *table, int size, const Cursor *in)
PROMISE(needs(object(in, sizeof(*in)) && size >= 1 && size <= 16 && object(table, sizeof(*table) << size)) writes())
{
	return table[in->bits >> (64 - size)];
}

/* How many bits are in front of a place. A refill doesn't change that. */
#define POSITION(bytes, at, count) ((int) ((at) - (bytes)) * 8 + (int) ((count) & 63))

/* Go to one that was passed. */
INLINE void
go_to(const uint8_t *bytes, Cursor *in, int position)
{
	const uint8_t *const p = bytes + (position >> 3);
	const int more = position & 7;
	*in = (Cursor) { .bits = (uint64_t) p[8] << 56 << (8 - more) | eight_bytes(p) >> more, .count = REFILLED + more, .at = p - 7 };
}

STEP void
bits_start(Bits *b)
PROMISE(
	needs(object(b, sizeof(*b)))
	writes(b->bits, b->count, b->at, b->floor, b->end, b->over)
	gives(BITS(b) && !b->over && b->at < b->floor)
)
{
	b->bits = b->count = b->over = 0;
	b->end = INPUT_ROOM - 8;
	b->at = b->end - 8;
	b->floor = FLOOR(b);
}

/* How many bits are left */
INLINE int
bits_left(const Bits *b)
{
	return (b->at + 8 - b->end) * 8 + (int) (b->count & 63);
}

/* Copy 16 bytes in this order. Returns how many there are up to the first 0xff,
 * or 0 if none of them is one. */
INLINE int
copy_group(uint8_t *out, const uint8_t *from, vec order, vec ones)
PROMISE(needs(object(out, 16) && object(from, 16)) writes(*(vec *) out) gives(returned >= 0 && returned <= 16))
{
	const vec v = wasm_v128_load(from);
	wasm_v128_store(out, pick(v, order));
	const unsigned found = wasm_i8x16_bitmask(wasm_i8x16_eq(v, ones));
	return found ? __builtin_ctz(found) + 1 : 0;
}

/* Fetch more of the input behind *pos. This stops in front of a marker. */
STEP void
bits_fetch(Bits *b, const uint8_t *data, size_t *pos, size_t size)
PROMISE(
	needs(object(b, sizeof(*b)) && BITS(b) && !b->over && object(b->bytes, INPUT_ROOM))
	needs(object(pos, sizeof(*pos)) && object(data, size) && *pos <= size)
	writes(*pos, b->at, b->floor, b->end, b->over, whole(b->bytes))
	gives(BITS(b) && b->at == INPUT_TOP && *pos >= before(*pos) && *pos <= size && (!b->over || *pos < size))
)
{
	/* Move what is left back to the top, with the bytes that were loaded but
	 * possibly not used. */
	uint8_t *const bytes = b->bytes;
	int out = b->end + INPUT_TOP - b->at, over = 0;
	memmove(bytes + out, bytes + b->end, b->at + 16 - b->end);

	const vec reverse = KEPT8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0), ones = SPLAT8(-1);
	size_t at = *pos;
	while (!over && out >= MCU_BYTES + 16 && at < size)
	LOOP(
		writes(at, out, over, whole(bytes))
		keeps(at >= entered(at) && at <= size && out >= MCU_BYTES && out <= entered(out) && (!over || at < size))
		lessens(size - at)
	)
	{
		if (size - at > 16) {
			const int found = copy_group(bytes + out - 16, data + at, reverse, ones), n = found ? found : 16;
			at += n;
			out -= n;
			if (!found)
				continue;
		}
		else {
			const uint8_t value = data[at++];
			bytes[--out] = value;
			if (value != 0xff)
				continue;
		}
		/* Any number of 0xff can precede a marker. */
		size_t next = at;
		while (next < size && data[next] == 0xff)
		COUNTS(next, size)
			next++;
		if (next == size) {
			at--;
			out++;
			break;
		}
		over = data[next] != 0;
		at = next + !over;
		out += over;
	}
	/* The last bits of damaged data can look like the start of a longer code. What
	 * follows must not depend on another picture. */
	memset(bytes + out - 16, 0, 16);
	*pos = at;
	b->at = INPUT_TOP;
	b->end = out;
	b->over = over;
	b->floor = FLOOR(b);
}
