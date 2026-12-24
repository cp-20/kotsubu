/* The entropy-coded part of JPEG files. */
#pragma once
#include <stdint.h>
#include <string.h>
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
 * that a 64-bit shift looks at. The next eight are by how much the index of
 * the next coefficient grows. The upper half is the coefficient. These steps
 * lead beyond the block: */
enum {
	STEP_SLOW = 64,        /* not in the table, nothing dropped */
	STEP_END = 128,        /* the rest is zero */
};

#define STEP_OF(e) ((e) >> 6 & 255)
#define VALUE_OF(e) ((int32_t) (e) >> 16)

typedef struct {
	uint8_t counts[17], symbols[256];
	/* For codes with n bits: where they end, as 16 bits, and what leads from
	 * the code to its symbol. */
	uint32_t limit[17];
	int offset[17];
	int known;
} Codes;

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

/* What a coefficient with the given extra bits means */
INLINE int
extend(int extra, int size)
{
	return extra < 1 << size >> 1 ? extra - (1 << size) + 1 : extra;
}

/* Find the codes for a table as it is in the file. Returns 0 if it is invalid. */
STEP int
codes_ready(Codes *c)
{
	uint32_t code = 0;
	int k = 0;
	for (int n = 1; n <= 16; n++) {
		c->offset[n] = k - (int) code;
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

INLINE uint32_t
entry(int value, int step, int bits)
{
	return (uint32_t) value << 16 | step << 6 | bits;
}

/* What the AC table would tell for the next code, whatever its size.
 * Returns 0 if there is no such code. */
STEP uint32_t
slow_code(const Codes *c, uint64_t bits, int shift)
{
	const uint32_t next = bits >> 48;
	for (int n = 1; n <= 16; n++)
		if (next < c->limit[n]) {
			const int symbol = c->symbols[(uint8_t) (c->offset[n] + (int) (next >> (16 - n)))];
			const int run = symbol >> 4, size = symbol & 15;
			if (!size)
				return run < 15 ? entry(run, STEP_END, n) : entry(0, 16, n);
			return entry(extend(bits << n >> (64 - size), size) * (1 << shift), run + 1, n + size);
		}
	return 0;
}

/* The next code of a block whose coefficients aren't needed, for those that
 * are not in the table */
INLINE unsigned
single_step(const Codes *c, uint64_t bits)
{
	const uint32_t next = bits >> 48;
	int n = 1;
	while (n <= 16 && next >= c->limit[n])
		n++;
	if (n > 16)
		return 0;
	const int symbol = c->symbols[(uint8_t) (c->offset[n] + (int) (next >> (16 - n)))];
	const int run = symbol >> 4, size = symbol & 15;
	return (!size && run < 15 ? STEP_END : run + 1) << 6 | (n + size);
}

/* What the DC table would tell for a code that isn't in it. That can also be a
 * short one with a size that doesn't exist, which returns 0, too. */
INLINE unsigned
long_dc(const Codes *c, uint64_t bits)
{
	const uint32_t next = bits >> 48;
	int n = 1;
	while (n <= 16 && next >= c->limit[n])
		n++;
	const int size = n > 16 ? MOST_DC + 1 : c->symbols[(uint8_t) (c->offset[n] + (int) (next >> (16 - n)))];
	return size > MOST_DC ? 0 : n << 10 | size << 6 | (n + size);
}

STEP unsigned
slow_dc(const Codes *c, uint64_t bits)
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

STEP void
dc_table(uint16_t *t, const Codes *c)
{
	memset(t, 0, sizeof(*t) << DC_BITS);
	int k = 0;
	for (int n = 1; n <= DC_BITS; n++)
		for (int i = 0; i < c->counts[n]; i++, k++) {
			const int size = c->symbols[k];
			uint16_t *const out = t + ((k - c->offset[n]) << (DC_BITS - n));
			for (int j = 0; size <= MOST_DC && j < 1 << (DC_BITS - n); j++)
				out[j] = n << 10 | size << 6 | (n + size);
		}
}

/* A table with values, for the other coefficients or for a scan with only the
 * first ones. shift: the scale of the coefficients. runs: whether symbols
 * without a size can end several blocks. Then they have a value, how many
 * bits follow for their number. single: leave out coefficients with more than
 * one bit. */
STEP void
ac_table(uint32_t *t, const Codes *c, int shift, int runs, int single)
{
	for (int i = 0; i < 1 << AC_BITS; i++)
		t[i] = entry(0, STEP_SLOW, 0);
	int k = 0;
	for (int n = 1; n <= AC_BITS; n++)
		for (int i = 0; i < c->counts[n]; i++, k++) {
			const int run = c->symbols[k] >> 4, size = c->symbols[k] & 15, used = n + size;
			if (used > AC_BITS || (size > 1 && single))
				continue;
			const int step = size || run == 15 ? run + 1 : STEP_END, more = runs && step == STEP_END ? run : 0;
			uint32_t *out = t + ((uint32_t) (k - c->offset[n]) << (AC_BITS - n));
			for (int extra = 0; extra < 1 << size; extra++) {
				const uint32_t e = entry(size ? extend(extra, size) * (1 << shift) : more, step, used);
				for (int j = 0; j < 1 << (AC_BITS - used); j++)
					*out++ = e;
			}
		}
}

/* Each entry holds as many symbols as its bits tell. For what follows the
 * first one, look at the same table for fewer bits. Those are built first,
 * one behind the other. */
STEP void
skip_table(uint16_t *t, const Codes *c)
{
	static uint16_t shorter[1 << SKIP_BITS];
	shorter[1] = 0;                /* for no bits. The table for n bits starts at 1 << n. */
	for (int bits = 1; bits <= SKIP_BITS; bits++) {
		uint16_t *const table = bits < SKIP_BITS ? shorter + (1 << bits) : t;
		uint16_t *out = table;
		int k = 0;
		for (int n = 1; n <= bits; n++)
			for (int i = 0; i < c->counts[n]; i++, k++) {
				const int run = c->symbols[k] >> 4, size = c->symbols[k] & 15, used = n + size;
				const int end = !size && run < 15, rest = bits - used;
				const unsigned first = entry(0, end ? STEP_END : run + 1, used);
				/* The bits of the coefficient can be behind those of the index. */
				if (rest <= 0 || end)
					for (int j = 0; j < 1 << (bits - n); j++)
						*out++ = first;
				else
					for (int extra = 0; extra < 1 << size; extra++)
						for (int j = 0; j < 1 << rest; j++) {
							/* Without an end, a step to 128 or more would look like one. */
							const unsigned both = first + shorter[(1 << rest) + j];
							*out++ = (STEP_OF(both) & 127) > 64 ? first : both;
						}
			}
		memset(out, 0, (uint8_t *) (table + (1 << bits)) - (uint8_t *) out);
	}
	for (int i = 0; i < 1 << SKIP_BITS; i++)
		if (!t[i])
			t[i] = entry(0, STEP_SLOW, 0);
}

/* ---- Input ---- */

enum {
	/* More bytes than any MCU has: ten blocks with 64 codes */
	MCU_BYTES = 2560,
	INPUT_BYTES = 16384,
	/* The end can be overrun by an MCU. */
	INPUT_ROOM = INPUT_BYTES + 2 * MCU_BYTES,
};

FITS(10 * 64 * (MOST_CODE + MOST_AC), MCU_BYTES * 8);

/* The bytes of a scan without the zero behind each 0xff. They are in reverse
 * order, so the first of eight bytes that are loaded together comes out on
 * top. */
typedef struct {
	uint64_t bits;         /* the next ones, from the top */
	uint32_t count;        /* how many are valid, in the lowest six bits */
	const uint8_t *at;     /* the next eight bytes */
	const uint8_t *floor;  /* `at` may not be lower at the start of an MCU */
	uint8_t *end;          /* the last byte */
	int over;              /* it is followed by a marker */
	uint8_t bytes[INPUT_ROOM];
} Bits;

INLINE uint64_t
load64(const uint8_t *p)
{
	uint64_t v;
	memcpy(&v, p, 8);
	return v;
}

/* These work on local copies. After a refill all 64 bits are valid, although
 * only 56 or more of them are counted. No more than those can be dropped. */
#define LOAD_BITS(b) uint64_t bits = (b)->bits; uint32_t count = (b)->count; const uint8_t *at = (b)->at
#define SAVE_BITS(b) ((b)->bits = bits, (b)->count = count, (b)->at = at)
#define REFILL() (bits |= load64(at) >> (count & 63), at -= ~count >> 3 & 7, count |= REFILLED)
#define DROP(n) (bits <<= (n) & 63, count -= (n))

STEP void
bits_start(Bits *b)
{
	b->bits = b->count = b->over = 0;
	b->end = b->bytes + INPUT_ROOM - 8;
	b->at = b->end - 8;
	b->floor = b->end;
}

/* How many bits are left */
INLINE int
bits_left(const Bits *b)
{
	return (int) (b->at + 8 - b->end) * 8 + (int) (b->count & 63);
}

/* Fetch more of the input behind *pos. This stops in front of a marker. */
STEP void
bits_fetch(Bits *b, const uint8_t *data, size_t *pos, size_t size)
{
	/* Move what is left back to the top, with the bytes that were loaded but
	 * possibly not used. */
	const size_t shift = b->bytes + INPUT_ROOM - 16 - b->at;
	memmove(b->end + shift, b->end, b->at + 16 - b->end);
	b->end += shift;
	b->at += shift;

	uint8_t *out = b->end;
	const uint8_t *p = data + *pos, *const stop = data + size, *const low = b->bytes + MCU_BYTES;
	const vec reverse = KEPT8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0), ones = SPLAT8(-1);
	while (!b->over && out - low >= 16 && p < stop) {
		if (stop - p > 16) {
			const vec v = wasm_v128_load(p);
			wasm_v128_store(out - 16, wasm_i8x16_swizzle(v, reverse));
			const unsigned found = wasm_i8x16_bitmask(wasm_i8x16_eq(v, ones));
			const int n = found ? __builtin_ctz(found) + 1 : 16;
			p += n;
			out -= n;
			if (!found)
				continue;
		}
		else {
			*--out = *p++;
			if (*out != 0xff)
				continue;
		}
		/* Any number of 0xff can precede a marker. */
		const uint8_t *next = p;
		while (next < stop && *next == 0xff)
			next++;
		if (next == stop) {
			p--;
			out++;
			break;
		}
		if (*next)
			b->over = 1;
		p = next + !*next;
		out += b->over;
	}
	*pos = p - data;
	b->end = out;
	/* `at` is up to eight bytes behind what was used. */
	b->floor = b->over ? out - 16 : out + MCU_BYTES;
}
