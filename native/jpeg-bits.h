/* The entropy-coded part of JPEG files. */
#pragma once
#include <stdint.h>
#include <string.h>
#include "contracts.h"
#include "jpeg-types.h"
#include "simd.h"
/* What a proof has to know in all of a function */
#ifdef CBMC
#define known(type, name, ...) const type name = (__VA_ARGS__)
#else
#define known(type, name, ...) _Static_assert(1, "only for the proofs")
#endif
/* jpeg-scan.c also proves that the bytes of a scan are the right ones, with a second program next to
 * the readers. All other files prove without it that the memory is safe. */
#ifdef SCAN_SAYS
#include "proofs/memory/jpeg-scan.h"
#define SCAN_MEANS(...) __VA_ARGS__
#define SCAN_ALSO(...) , __VA_ARGS__
#else
#define SCAN_MEANS(...)
#define SCAN_ALSO(...)
#define jpeg_says_run(data, size, n) ((void) (data), (void) (size), (void) (n))
#define jpeg_says_end(data, size, next) ((void) (data), (void) (size), (void) (next))
#define jpeg_says_segment(data, size) ((void) (data), (void) (size))
#define jpeg_says_gone(filled) ((void) (filled))
#define jpeg_says_lost() ((void) 0)
#define jpeg_says_listed(i, number, marks, n, filled) ((void) 0)
#endif
/* A promise for proofs with "values" only. Its own function needs this option, too. */
#ifdef VALUES
#define tells(...) gives(__VA_ARGS__)
#else
#define tells(...)
#endif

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

#if defined(CBMC) || defined(JPEG_SAYS)
#include "proofs/memory/jpeg-codes.h"
#endif
#ifdef CBMC
#define SAYS_ANY_CODE(...) says_any_code(__VA_ARGS__)
#ifdef BITS_LESS_ONE
#define IN_CASE(bits) ((bits) == BITS_LESS_ONE + 1)
#else
#define IN_CASE(bits) 1
#endif
#else
#define SAYS_ANY_CODE(...) ((void) 0)
#endif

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
 * Everything below also works for invalid ones, but finds something else.
 * Proof: no-tables; unwind codes_ready.0:17 */
STEP int
codes_ready(Codes *c)
PROMISE(
	needs(object(c, sizeof(*c)))
	writes(bytes(c->limit, sizeof(c->limit)), bytes(c->offset, sizeof(c->offset)), c->known)
	gives(returned == c->known && returned >= 0 && returned <= 1 && (returned ? CODES_READY(c) : !VALID_COUNTS(c)))
)
{
	uint32_t code = 0, k = 0;
	c->known = 0;
	for (int n = 1; n <= 16; n++) {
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
 * limits that it reaches. 17 if there is none. Proof: values */
INLINE int
code_length(const Codes *c, uint32_t next)
PROMISE(
	needs(object(c, sizeof(*c)) && next < 1 << 16)
	writes()
	gives(returned >= 1 && returned <= 17)
	gives(!CODES_READY(c) || (returned == 17 ? HAS_NONE(c, next) : HAS_LENGTH(c, next, returned)))
)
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
PROMISE(
	needs(symbol >= 0 && symbol < 256 && n >= 1 && n <= MOST_CODE && shift >= 0 && shift <= 15)
	writes()
	gives(returned == AC_SAYS(symbol, n, bits, shift))
)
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
	gives(!SAID(c, bits) || returned == AC_SAYS(SAID_SYMBOL(c, bits), said.length, bits, shift))
	gives(!returned || ((returned & 63) >= 1 && (returned & 63) <= MOST_CODE + MOST_AC && (STEP_OF(returned) == STEP_END || (STEP_OF(returned) >= -16 && STEP_OF(returned) < 0))))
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
PROMISE(
	needs(object(c, sizeof(*c)))
	writes()
	gives(returned < 1 << 16)
	gives(!SAID(c, bits) || returned == SKIP_SAYS(SAID_SYMBOL(c, bits), said.length))
)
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
PROMISE(
	needs(object(c, sizeof(*c)))
	writes()
	gives(returned < 1 << 16 && (!returned || ((returned & 63) >= 1 && (returned & 63) <= MOST_CODE + MOST_DC)))
	gives(!SAID(c, bits) || returned == DC_SAYS(SAID_SYMBOL(c, bits), said.length))
)
{
	const uint32_t next = bits >> 48;
	const int n = code_length(c, next), size = n > MOST_CODE ? MOST_DC + 1 : symbol_of(c, next, n);
	return size > MOST_DC ? 0 : n << 10 | size << 6 | (n + size);
}

STEP unsigned
slow_dc(const Codes *c, uint64_t bits)
PROMISE(
	needs(object(c, sizeof(*c)))
	writes()
	gives(returned < 1 << 16)
	gives(!SAID(c, bits) || returned == DC_SAYS(SAID_SYMBOL(c, bits), said.length))
)
{
	return long_dc(c, bits);
}

/* The difference behind a code, from its entry in the DC table. These are
 * often too long for a table with their values. */
INLINE int
difference(unsigned e, uint64_t bits)
PROMISE(
	needs(e < 1 << 16)
	writes()
	gives(returned == EXTENDED(EXTRA(bits, e >> 10, e >> 6 & 15), (int) (e >> 6 & 15)))
)
{
	const uint64_t extra = bits << (e >> 10);
	const int size = e >> 6 & 15, ones = (1 << size) - 1;
	return (int) (extra >> 1 >> (63 - size)) - (ones & (int) ~((int64_t) extra >> 63));
}

/* In a table, the codes follow each other. Each has the entries whose first
 * bits are the same. There is always room for valid ones. Proof: z3 */
STEP void
dc_table(uint16_t *t, const Codes *c)
PROMISE(
	needs(object(t, sizeof(*t) << DC_BITS) && object(c, sizeof(*c)))
	writes(bytes(t, sizeof(*t) << DC_BITS))
	gives(DC_RIGHT(t, c))
)
{
	known(int, ready, CODES_READY(c));
	known(int, right, ready && HAS_LENGTH(c, any_next, any_length) ? (int) DC_ANY(c) : -1);
	known(int, place, (uint16_t) any_next >> (16 - DC_BITS));
	memset(t, 0, sizeof(*t) << DC_BITS);
	uint8_t k = 0;
	int at = 0;
	for (int n = 1; n <= DC_BITS; n++)
	LOOP(
		writes(n, k, at, bytes(t, sizeof(*t) << DC_BITS))
		keeps(n >= 1 && n <= DC_BITS + 1 && at >= 0 && at <= 1 << DC_BITS)
		keeps(LENGTH_NEXT(c, n, k, at, DC_BITS))
		keeps(right < 0 || t[place] == (place < at ? right : 0))
		lessens(DC_BITS + 1 - n)
	)
		for (int i = 0; i < c->counts[n]; i++, k++)
		LOOP(
			writes(i, k, at, bytes(t, sizeof(*t) << DC_BITS))
			keeps(i >= 0 && i <= c->counts[n] && at >= 0 && at <= 1 << DC_BITS)
			keeps(COMES_NEXT(c, n, i, k, at, DC_BITS))
			keeps(right < 0 || t[place] == (place < at ? right : 0))
			lessens(c->counts[n] - i)
		)
		{
			const int size = c->symbols[k], stop = at + (1 << (DC_BITS - n));
			if (stop > 1 << DC_BITS)
				return;
			for (; size <= MOST_DC && at < stop; at++)
			LOOP(
				writes(at, bytes(t, sizeof(*t) << DC_BITS))
				keeps(at >= entered(at) && at <= stop)
				keeps(right < 0 || t[place] == (place < at ? right : 0))
				lessens(stop - at)
			)
				t[at] = n << 10 | size << 6 | (n + size);
			at = stop;
		}
}

/* The entries for a code with n bits, from this one on. shift, runs, single: see
 * ac_table(). Proof: z3 */
INLINE void
ac_entries(uint32_t *t, int from, int n, int symbol, int shift, int runs, int single)
PROMISE(
	needs(n >= 1 && n <= AC_BITS && symbol >= 0 && symbol < 256 && shift >= 0 && shift <= 15)
	needs(from >= 0 && from <= (1 << AC_BITS) - (1 << (AC_BITS - n)) && !(from & ((1 << (AC_BITS - n)) - 1)))
	needs(object(t, sizeof(*t) << AC_BITS))
	writes(bytes(t, sizeof(*t) << AC_BITS))
	gives(t[AC_PLACE] == (AC_PLACE >> (AC_BITS - n) == from >> (AC_BITS - n) && !(single && SIZE_OF(symbol) > 1) ?
		AC_ENTRY(symbol, n, ANY_BITS, shift, runs, 0) : before(t[AC_PLACE])))
)
{
	uint32_t *const out = t + from;
	const int run = symbol >> 4, size = symbol & 15, rest = AC_BITS - n - size;
	known(int, old, t[AC_PLACE]);
	known(int, right, AC_ENTRY(symbol, n, ANY_BITS, shift, runs, 0));
	if (size > 1 && single)
		return;
	if (rest < 0) {
		for (int i = 0; i < 1 << (AC_BITS - n); i++)
		LOOP(
			writes(i, bytes(t, sizeof(*t) << AC_BITS))
			keeps(i >= 0 && i <= 1 << (AC_BITS - n))
			keeps((int) t[AC_PLACE] == (AC_PLACE >= from && AC_PLACE < from + i ? right : old))
			lessens((1 << (AC_BITS - n)) - i)
		)
			out[i] = entry(symbol << 8 | n, STEP_SLOW, 0);
		return;
	}
	const int step = size || run == 15 ? -1 - run : STEP_END, more = runs && step == STEP_END ? run : 0;
	for (int i = 0; i < 1 << size; i++)
	LOOP(
		writes(i, bytes(t, sizeof(*t) << AC_BITS))
		keeps(i >= 0 && i <= 1 << size)
		keeps((int) t[AC_PLACE] == (AC_PLACE >= from && AC_PLACE < from + (i << rest) ? right : old))
		lessens((1 << size) - i)
	)
	{
		const uint32_t e = entry(size ? extend(i, size) * (1 << shift) : more, step, n + size);
		for (int j = 0; j < 1 << rest; j++)
		LOOP(
			writes(j, bytes(t, sizeof(*t) << AC_BITS))
			keeps(j >= 0 && j <= 1 << rest)
			keeps((int) t[AC_PLACE] == (AC_PLACE >= from && AC_PLACE < from + (i << rest) + j ? right : old))
			lessens((1 << rest) - j)
		)
			out[(i << rest) + j] = e;
	}
}

/* A table with values, for the other coefficients or for a scan with only the
 * first ones. shift: the scale of the coefficients. runs: whether symbols
 * without a size can end several blocks. Then they have a value, how many
 * bits follow for their number. single: leave out coefficients with more than
 * one bit. Proof: z3 */
STEP void
ac_table(uint32_t *t, const Codes *c, int shift, int runs, int single)
PROMISE(
	needs(object(t, sizeof(*t) << AC_BITS) && object(c, sizeof(*c)) && shift >= 0 && shift <= 15)
	writes(bytes(t, sizeof(*t) << AC_BITS))
	gives(AC_RIGHT(t, c, shift, runs, single))
)
{
	known(int, ready, CODES_READY(c));
	known(int, any, ready && HAS_LENGTH(c, any_next, any_length));
	known(int, right, any ? (int) AC_ANY(c, shift, runs, single) : 0);
	known(int, place, AC_PLACE);
	for (int i = 0; i < 1 << AC_BITS; i++)
	LOOP(
		writes(i, bytes(t, sizeof(*t) << AC_BITS))
		keeps(i >= 0 && i <= 1 << AC_BITS)
		keeps(place >= i || t[place] == AC_NONE)
		lessens((1 << AC_BITS) - i)
	)
		t[i] = entry(0, STEP_SLOW, 0);
	uint8_t k = 0;
	int at = 0;
	for (int n = 1; n <= AC_BITS; n++)
	LOOP(
		writes(n, k, at, bytes(t, sizeof(*t) << AC_BITS))
		keeps(n >= 1 && n <= AC_BITS + 1 && at >= 0 && at <= 1 << AC_BITS)
		keeps(LENGTH_NEXT(c, n, k, at, AC_BITS) && !(at & ((2 << AC_BITS >> n) - 1)))
		keeps(!any || t[place] == (place < at ? (uint32_t) right : AC_NONE))
		lessens(AC_BITS + 1 - n)
	)
		for (int i = 0; i < c->counts[n]; i++, k++)
		LOOP(
			writes(i, k, at, bytes(t, sizeof(*t) << AC_BITS))
			keeps(i >= 0 && i <= c->counts[n] && at >= 0 && at <= 1 << AC_BITS)
			keeps(COMES_NEXT(c, n, i, k, at, AC_BITS) && !(at & ((1 << (AC_BITS - n)) - 1)))
			keeps(!any || t[place] == (place < at ? (uint32_t) right : AC_NONE))
			lessens(c->counts[n] - i)
		)
		{
			const int from = at;
			at += 1 << (AC_BITS - n);
			if (at > 1 << AC_BITS)
				return;
			ac_entries(t, from, n, c->symbols[k], shift, runs, single);
		}
}

/* In promises: the entry for the same code among those for the bits behind this one, and their sum */
#define SKIP_NEXT (LAST_CODE(symbol, n, bits) ? 0 : shorter[(1 << (LAST_CODE(symbol, n, bits) ? 0 : bits - n - SIZE_OF(symbol))) + \
	REST(any_window, LAST_CODE(symbol, n, bits) ? 0 : bits - n - SIZE_OF(symbol))])
/* The entries for a code with n bits in one of the tables of skip_table(), from this
 * one on. Proof: z3 */
INLINE void
skip_entries(uint16_t *t, int from, const uint16_t *shorter, int bits, int n, int symbol)
PROMISE(
	needs(bits >= 1 && bits <= SKIP_BITS && n >= 1 && n <= bits && symbol >= 0 && symbol < 256)
	needs(from >= 0 && from <= (1 << bits) - (1 << (bits - n)) && !(from & ((1 << (bits - n)) - 1)))
	needs(object(t, sizeof(*t) << bits) && object(shorter, sizeof(*shorter) << bits))
	writes(whole(t))
	gives(t[REST(any_window, bits)] == (REST(any_window, bits) >> (bits - n) == from >> (bits - n) ?
		(uint16_t) SUM_SAYS(symbol, n, bits, SKIP_NEXT) : before(t[REST(any_window, bits)])))
)
{
	uint16_t *const out = t + from;
	const int run = symbol >> 4, size = symbol & 15, end = !size && run < 15, rest = bits - n - size;
	const unsigned first = (end ? -STEP_END : run + 1) << 6 | (n + size);
	known(int, place, REST(any_window, bits));
	known(int, old, t[place]);
	known(int, next, SKIP_NEXT);
	known(int, right, (uint16_t) SUM_SAYS(symbol, n, bits, (unsigned) next));
	/* The bits of the coefficient can be behind those of the index. */
	if (rest <= 0 || end)
		for (int i = 0; i < 1 << (bits - n); i++)
		LOOP(
			writes(i, whole(t))
			keeps(i >= 0 && i <= 1 << (bits - n))
			keeps(t[place] == (place >= from && place < from + i ? right : old))
			lessens((1 << (bits - n)) - i)
		)
			out[i] = first;
	else
		for (int i = 0; i < 1 << size; i++)
		LOOP(
			writes(i, whole(t))
			keeps(i >= 0 && i <= 1 << size)
			keeps(t[place] == (place >= from && place < from + (i << rest) ? right : old))
			lessens((1 << size) - i)
		)
			for (int j = 0; j < 1 << rest; j++)
			LOOP(
				writes(j, whole(t))
				keeps(j >= 0 && j <= 1 << rest)
				keeps(t[place] == (place >= from && place < from + (i << rest) + j ? right : old))
				lessens((1 << rest) - j)
			)
			{
				/* Without an end, a step to 128 or more would look like one. */
				const unsigned both = first + shorter[(1 << rest) + j];
				out[(i << rest) + j] = (both >> 6 & 127) > 64 ? first : both;
			}
}

/* One of the tables of skip_table(). Here an entry has all coefficients that
 * it passes from bit 6 on, or is zero if there is no code. Proof: z3 */
STEP void
skip_codes(uint16_t *t, const uint16_t *shorter, const Codes *c, int bits)
PROMISE(
	needs(bits >= 1 && bits <= SKIP_BITS && object(c, sizeof(*c)))
	needs(object(t, sizeof(*t) << bits) && object(shorter, sizeof(*shorter) << bits))
	writes(bytes(t, sizeof(*t) << bits))
	gives(!ANY_CHAIN_OF(c, bits) || !SHORTER_RIGHT(shorter, bits) || t[REST(any_window, bits)] == any_sum[bits])
)
{
	known(int, ready, CODES_READY(c));
	known(int, any, ANY_CHAIN_OF(c, bits) && SHORTER_RIGHT(shorter, bits));
	known(int, place, REST(any_window, bits));
	uint8_t k = 0;
	int at = 0;
	for (int n = 1; n <= bits; n++)
	LOOP(
		writes(n, k, at, whole(t))
		keeps(n >= 1 && n <= bits + 1 && at >= 0 && at <= 1 << bits)
		keeps(LENGTH_NEXT(c, n, k, at, bits) && !(at & ((2 << bits >> n) - 1)))
		keeps(!any || place >= at || t[place] == any_sum[bits])
		lessens(bits + 1 - n)
	)
		for (int i = 0; i < c->counts[n]; i++, k++)
		LOOP(
			writes(i, k, at, whole(t))
			keeps(i >= 0 && i <= c->counts[n] && at >= 0 && at <= 1 << bits)
			keeps(COMES_NEXT(c, n, i, k, at, bits) && !(at & ((1 << (bits - n)) - 1)))
			keeps(!any || place >= at || t[place] == any_sum[bits])
			lessens(c->counts[n] - i)
		)
		{
			SAYS_ANY_CODE(c, bits, n, i, k, at);
			const int from = at;
			at += 1 << (bits - n);
			if (at > 1 << bits)
				return;
			skip_entries(t, from, shorter, bits, n, c->symbols[k]);
		}
	memset(t + at, 0, sizeof(*t) * ((1 << bits) - at));
}

/* The tables for less bits, only while a table is made. The one for n bits
 * starts at 1 << n. */
static uint16_t short_skips[1 << SKIP_BITS];

/* The one for so many bits. Proof: flat-tables; cases BITS_LESS_ONE:11 */
INLINE void
shorter_codes(const Codes *c, int bits)
PROMISE(
	needs(bits >= 1 && bits < SKIP_BITS && object(c, sizeof(*c)))
	needs(IN_CASE(bits))
	writes(whole(short_skips))
	gives(short_skips[1] == before(short_skips[1]) && EACH_REST(SHORTER_STAYS, short_skips, bits))
	gives(!ANY_CHAIN_OF(c, bits) || !SHORTER_RIGHT(short_skips, bits) || short_skips[(1 << bits) + REST(any_window, bits)] == any_sum[bits])
)
{
#ifdef BITS_LESS_ONE
	bits = BITS_LESS_ONE + 1;
#endif
	skip_codes(short_skips + (1 << bits), short_skips, c, bits);
}

/* Each entry holds as many symbols as its bits tell. For what follows the
 * first one, look at the same table for fewer bits. Those are built first,
 * one behind the other. Proof: z3 */
STEP void
skip_table(uint16_t *t, const Codes *c)
PROMISE(
	needs(object(t, sizeof(*t) << SKIP_BITS) && object(c, sizeof(*c)))
	writes(bytes(t, sizeof(*t) << SKIP_BITS), whole(short_skips))
	gives(SKIP_RIGHT(t, c))
)
{
	known(int, any, ANY_CHAIN(c));
	short_skips[1] = 0;
	for (int bits = 1; bits < SKIP_BITS; bits++)
	LOOP(
		writes(bits, whole(short_skips))
		keeps(bits >= 1 && bits <= SKIP_BITS && short_skips[1] == 0)
		keeps(!any || EACH_REST(SHORTER_KNOWN, short_skips, bits))
		lessens(SKIP_BITS - bits)
	)
		shorter_codes(c, bits);
	skip_codes(t, short_skips, c, SKIP_BITS);
	for (int i = 0; i < 1 << SKIP_BITS; i++)
	LOOP(
		writes(i, bytes(t, sizeof(*t) << SKIP_BITS))
		keeps(i >= 0 && i <= 1 << SKIP_BITS)
		keeps(!any || t[any_window] == (any_window < i ? SKIP_ENTRY(any_sum[SKIP_BITS]) : any_sum[SKIP_BITS]))
		lessens((1 << SKIP_BITS) - i)
	)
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

/* Proof: values */
INLINE uint64_t
eight_bytes(const uint8_t *p)
PROMISE(needs(object(p, 8)) writes() tells(returned == LONG_AT(p)))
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

/* The entry of a table for the next `size` bits. It can be anything. Proof: values */
INLINE unsigned
look16(const uint16_t *table, int size, const Cursor *in)
PROMISE(needs(object(in, sizeof(*in)) && size >= 1 && size <= 16 && object(table, sizeof(*table) << size)) writes() gives(returned < 1 << 16)
	tells(returned == table[in->bits >> (64 - size)]))
{
	return table[in->bits >> (64 - size)];
}

/* Proof: values */
INLINE uint32_t
look32(const uint32_t *table, int size, const Cursor *in)
PROMISE(needs(object(in, sizeof(*in)) && size >= 1 && size <= 16 && object(table, sizeof(*table) << size)) writes()
	tells(returned == table[in->bits >> (64 - size)]))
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
	gives(!b->bits && !b->count && b->at == b->end - 8)
	SCAN_MEANS(
		needs(object(b->bytes, INPUT_ROOM) && SCAN_KNOWN(said_scan.first == said_scan.passed))
		gives(SCAN_HOLDS(b->bytes, b->end, b->at + 16, said_scan.first, 0))
	)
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
 * or 0 if none of them is one. Meaning: values */
INLINE int
copy_group(uint8_t *out, const uint8_t *from, vec order, vec ones)
PROMISE(
	needs(object(out, 16) && object(from, 16)) writes(*(vec *) out) gives(returned >= 0 && returned <= 16)
	SCAN_MEANS(
		needs(every(i, 16, ((const uint8_t *) &order)[i] == 15 - i && ((const uint8_t *) &ones)[i] == 0xff))
		gives(SCAN_16(SCAN_COPIED, 0, out, from, 16, 0, returned ? (uint32_t) returned - 1 : 16))
		gives(!returned || from[returned - 1] == 0xff)
	)
)
{
	const vec v = wasm_v128_load(from);
	wasm_v128_store(out, pick(v, order));
	const unsigned found = wasm_i8x16_bitmask(wasm_i8x16_eq(v, ones));
	return found ? __builtin_ctz(found) + 1 : 0;
}

/* The first byte from `at` on that isn't 0xff, or the end of the data. Meaning: z3 */
INLINE size_t
behind_fill(const uint8_t *data, size_t at, size_t size)
PROMISE(
	needs(object(data, size) && at <= size)
	writes()
	gives(returned >= at && returned <= size && (returned == size || data[returned] != 0xff))
	SCAN_MEANS(gives(SCAN_ONLY_FF(data, at, returned)))
)
{
	while (at < size && data[at] == 0xff)
	LOOP(
		writes(at)
		keeps(at >= entered(at) && at <= size)
		SCAN_MEANS(keeps(SCAN_ONLY_FF(data, entered(at), at)))
		lessens(size - at)
	)
		at++;
	return at;
}

/* Move the last n bytes of the input, which begin at `from`. Meaning: z3 */
INLINE void
keep_input(uint8_t *bytes, int to, int from, int n)
PROMISE(
	needs(object(bytes, INPUT_ROOM) && from >= 0 && to >= from && n >= 0 && n <= INPUT_ROOM && to <= INPUT_ROOM - n)
	writes(whole(bytes))
	SCAN_MEANS(
		needs(SCAN_HOLDS(bytes, from, from + n, said_scan.first, 0))
		gives(SCAN_HOLDS(bytes, to, to + n, said_scan.first, 0))
		gives(n < 16 || LONG_AT(bytes + to + n - 16) == before(LONG_AT(bytes + from + (n < 16 ? 16 : n) - 16)))
		gives(n < 8 || LONG_AT(bytes + to + n - 8) == before(LONG_AT(bytes + from + (n < 8 ? 8 : n) - 8)))
	)
)
{
	memmove(bytes + to, bytes + from, n);
}

/* Copy the next bytes in front of bytes[*out]: up to 16 of them, but none behind the first 0xff. Returns whether the
 * last one is 0xff. The program is still in front of that one, because the next byte says what it means. Meaning: z3 */
INLINE int
copy_input(uint8_t *bytes, int *out, const uint8_t *data, size_t *at, size_t size)
PROMISE(
	needs(object(bytes, INPUT_ROOM) && object(out, sizeof(*out)) && *out >= MCU_BYTES + 16 && *out <= INPUT_ROOM)
	needs(object(data, size) && object(at, sizeof(*at)) && *at < size)
	writes(bytes(bytes, *out), *out, *at)
	gives(*at > before(*at) && *at <= size && *at - before(*at) <= 16 && *out == before(*out) - (int) (*at - before(*at)) && returned >= 0 && returned <= 1)
	SCAN_MEANS(
		needs(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at == *at && said_scan.status == SCAN_READING))
		needs(SCAN_HOLDS(bytes, *out, INPUT_TOP + 16, said_scan.first, 0) && *out <= INPUT_TOP + 16)
		writes(SCAN_READS)
		gives(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.at + returned == *at && said_scan.status == SCAN_READING))
		gives(SCAN_HOLDS(bytes, *out + returned, INPUT_TOP + 16, said_scan.first, 0))
		gives(!returned || (bytes[*out] == 0xff && data[*at - 1] == 0xff))
		gives(said_scan.status == before(said_scan.status) && said_scan.passed >= before(said_scan.passed))
		gives(SCAN_KNOWN(*at - before(*at) == said_scan.passed - before(said_scan.passed) + returned))
	)
)
{
	const vec reverse = KEPT8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0), ones = SPLAT8(-1);
	if (size - *at > 16) {
		const int found = copy_group(bytes + *out - 16, data + *at, reverse, ones), n = found ? found : 16;
		jpeg_says_run(data, size, n - !!found);
		*at += n;
		*out -= n;
		return found != 0;
	}
	const uint8_t value = data[*at];
	bytes[--*out] = value;
	if (value != 0xff)
		jpeg_says_run(data, size, 1);
	++*at;
	return value == 0xff;
}

/* Fetch more of the input behind *pos. This stops in front of a marker. Meaning: z3 */
STEP void
bits_fetch(Bits *b, const uint8_t *data, size_t *pos, size_t size)
PROMISE(
	needs(object(b, sizeof(*b)) && BITS(b) && !b->over && object(b->bytes, INPUT_ROOM))
	needs(object(pos, sizeof(*pos)) && object(data, size) && *pos <= size)
	writes(*pos, b->at, b->floor, b->end, b->over, whole(b->bytes))
	gives(BITS(b) && b->at == INPUT_TOP && *pos >= before(*pos) && *pos <= size && (!b->over || *pos < size))
	/* No byte of the input is lost. */
	gives(b->at - b->end >= before(b->at) - before(b->end))
	SCAN_MEANS(
		needs(SCAN_NUMBERS(size) && SCAN_KNOWN(said_scan.status == SCAN_READING && said_scan.at == *pos))
		needs(SCAN_HOLDS(b->bytes, b->end, b->at + 16, said_scan.first, 0))
		writes(SCAN_READS)
		gives(SCAN_NUMBERS(size) && (before(said_scan.status) != SCAN_WRONG || said_scan.status == SCAN_WRONG) && said_scan.passed >= before(said_scan.passed))
		gives(SCAN_HOLDS(b->bytes, b->end, b->at + 16, said_scan.first, 0))
		gives(SCAN_KNOWN(said_scan.at == *pos && said_scan.status == (b->over ? SCAN_MARKER : SCAN_READING)))
		gives(b->over || b->end < MCU_BYTES + 16 || SCAN_ONLY_FF(data, *pos, size))
		/* What was loaded is still there. */
		gives(LONG_AT(b->bytes + INPUT_TOP + 8) == before(LONG_AT(b->bytes + b->at + 8)) || before(b->at) + 8 < before(b->end))
		gives(LONG_AT(b->bytes + INPUT_TOP) == before(LONG_AT(b->bytes + b->at)) || before(b->at) < before(b->end))
		gives(SCAN_KNOWN((uint32_t) (b->at - b->end) == (uint32_t) (before(b->at) - before(b->end)) + (said_scan.passed - before(said_scan.passed))))
	)
)
{
	/* Move what is left back to the top, with the bytes that were loaded but
	 * possibly not used. */
	uint8_t *const bytes = b->bytes;
	int out = b->end + INPUT_TOP - b->at, over = 0;
	known(int, kept, out);
	keep_input(bytes, out, b->end, b->at + 16 - b->end);
	size_t at = *pos;
	while (!over && out >= MCU_BYTES + 16 && at < size)
	LOOP(
		writes(at, out, over, bytes(bytes, kept) SCAN_ALSO(SCAN_READS))
		keeps(at >= entered(at) && at <= size && out >= MCU_BYTES && out <= kept && (!over || at < size))
		SCAN_MEANS(
			keeps(SCAN_NUMBERS(size) && (entered(said_scan.status) != SCAN_WRONG || said_scan.status == SCAN_WRONG) && said_scan.passed >= entered(said_scan.passed))
			keeps(SCAN_HOLDS(bytes, out, INPUT_TOP + 16, said_scan.first, 0))
			keeps(SCAN_KNOWN(said_scan.at == at && said_scan.status == (over ? SCAN_MARKER : SCAN_READING)))
			keeps(SCAN_KNOWN((uint32_t) out + (said_scan.passed - entered(said_scan.passed)) == (uint32_t) entered(out)))
		)
		lessens(size - at)
	)
	{
		if (!copy_input(bytes, &out, data, &at, size))
			continue;
		/* Any number of 0xff can precede a marker. */
		const size_t next = behind_fill(data, at, size);
		if (next == size) {
			at--;
			out++;
			break;
		}
		jpeg_says_end(data, size, next);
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
