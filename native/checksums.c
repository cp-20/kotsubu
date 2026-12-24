#include "checksums.h"
#include <string.h>
#include "simd.h"

/* ---- CRC-32 ----
 *
 * The bits of the data are the coefficients of a polynomial, and the checksum
 * is its remainder for
 *   P(x) = x^32 + x^26 + x^23 + x^22 + x^16 + x^12 + x^11 + x^10 + x^8 + x^7 + x^5 + x^4 + x^2 + x + 1.
 * Each coefficient is 0 or 1, and 1 + 1 = 0. So squaring P(x) only doubles all
 * exponents, and after five times
 *   P(x^32) = x^(32*32) + x^(26*32) + ... + 1
 * is still a multiple of P(x). This means that a word of 32 bits can be taken
 * away, if it is added to those which are 6, 9, ..., 32 words later. Doing so
 * from the start leaves only the last 32 words. */

enum { BACK = 8 };             /* vectors with these 32 words */

/* Of polynomials, where 1 + 1 = 0 */
INLINE vec
sum(vec a, vec b)
{
	return wasm_v128_xor(a, b);
}

/* What the 32 words before add to the next four. v1 has the last four of them.
 * This is the sum of
 * - v4 to v8, for 16, 20, 24, 28 and 32 words before
 * - four words which start in the middle of v2, v3, v6 and v8: 6, 10, 22, 30
 * - those which start with the last word of v3, v6 and v7: 9, 21, 25
 * - and with the second word of v7 and v8: 27, 31. */
INLINE vec
from_before(vec v1, vec v2, vec v3, vec v4, vec v5, vec v6, vec v7, vec v8)
{
	const vec a = sum(v6, v7), b = sum(v7, v8), c = sum(v2, v5);
	const vec whole = sum(sum(sum(v4, v5), v6), b);
	const vec middle = wasm_i32x4_shuffle(sum(sum(sum(v2, v3), v6), v8), sum(sum(v1, c), v7), 2, 3, 4, 5);
	const vec last = wasm_i32x4_shuffle(sum(v3, a), sum(c, v6), 3, 4, 5, 6);
	return sum(sum(sum(whole, middle), last), wasm_i32x4_shuffle(b, a, 1, 2, 3, 4));
}

/* Take away everything except for the last BACK vectors, and return these.
 * count is a multiple of BACK, and at least twice as large. */
STEP void
fold(uint32_t crc, const uint8_t *data, size_t count, uint8_t *rest)
PROMISE(
	needs(count >= 2 * BACK && count % BACK == 0 && count <= 1 << 27 && object(data, 16 * count) && object(rest, 16 * BACK))
	writes(whole(rest))
)
{
	/* The newest one takes the place of the oldest one, so nothing has to
	 * move. */
	const vec zero = wasm_i32x4_const_splat(0);
	/* What is 32 words before the data only arrives at its first word. */
	vec v[BACK] = { zero, zero, zero, zero, zero, zero, zero, wasm_i32x4_make(crc, 0, 0, 0) };
#define NEXT(i) sum(wasm_v128_load(data + at + 16 * (i)), from_before(v[-(i) & 7], v[(1 - i) & 7], v[(2 - i) & 7], v[(3 - i) & 7], \
	v[(4 - i) & 7], v[(5 - i) & 7], v[(6 - i) & 7], v[(7 - i) & 7]))
#define TAKE(i) v[(7 - i) & 7] = NEXT(i);
#define KEEP(i) wasm_v128_store(rest + 16 * (i), NEXT(i)); v[(7 - i) & 7] = zero;
#define EACH(X) X(0) X(1) X(2) X(3) X(4) X(5) X(6) X(7)
	size_t at = 0;
	const size_t last = 16 * (count - BACK);
	for (; at < last; at += 16 * BACK)
	LOOP(
		writes(at, whole(v))
		keeps(at <= last && at % (16 * BACK) == 0)
		lessens(last - at)
	) {
		EACH(TAKE)
	}
	EACH(KEEP)
}

/* What the value of each four bits does to the checksum after four more bytes */
static const uint32_t later[8][16] = {
	{ 0x00000000, 0xb8bc6765, 0xaa09c88b, 0x12b5afee, 0x8f629757, 0x37def032, 0x256b5fdc, 0x9dd738b9,
	  0xc5b428ef, 0x7d084f8a, 0x6fbde064, 0xd7018701, 0x4ad6bfb8, 0xf26ad8dd, 0xe0df7733, 0x58631056 },
	{ 0x00000000, 0x5019579f, 0xa032af3e, 0xf02bf8a1, 0x9b14583d, 0xcb0d0fa2, 0x3b26f703, 0x6b3fa09c,
	  0xed59b63b, 0xbd40e1a4, 0x4d6b1905, 0x1d724e9a, 0x764dee06, 0x2654b999, 0xd67f4138, 0x866616a7 },
	{ 0x00000000, 0x01c26a37, 0x0384d46e, 0x0246be59, 0x0709a8dc, 0x06cbc2eb, 0x048d7cb2, 0x054f1685,
	  0x0e1351b8, 0x0fd13b8f, 0x0d9785d6, 0x0c55efe1, 0x091af964, 0x08d89353, 0x0a9e2d0a, 0x0b5c473d },
	{ 0x00000000, 0x1c26a370, 0x384d46e0, 0x246be590, 0x709a8dc0, 0x6cbc2eb0, 0x48d7cb20, 0x54f16850,
	  0xe1351b80, 0xfd13b8f0, 0xd9785d60, 0xc55efe10, 0x91af9640, 0x8d893530, 0xa9e2d0a0, 0xb5c473d0 },
	{ 0x00000000, 0x191b3141, 0x32366282, 0x2b2d53c3, 0x646cc504, 0x7d77f445, 0x565aa786, 0x4f4196c7,
	  0xc8d98a08, 0xd1c2bb49, 0xfaefe88a, 0xe3f4d9cb, 0xacb54f0c, 0xb5ae7e4d, 0x9e832d8e, 0x87981ccf },
	{ 0x00000000, 0x4ac21251, 0x958424a2, 0xdf4636f3, 0xf0794f05, 0xbabb5d54, 0x65fd6ba7, 0x2f3f79f6,
	  0x3b83984b, 0x71418a1a, 0xae07bce9, 0xe4c5aeb8, 0xcbfad74e, 0x8138c51f, 0x5e7ef3ec, 0x14bce1bd },
	{ 0x00000000, 0x77073096, 0xee0e612c, 0x990951ba, 0x076dc419, 0x706af48f, 0xe963a535, 0x9e6495a3,
	  0x0edb8832, 0x79dcb8a4, 0xe0d5e91e, 0x97d2d988, 0x09b64c2b, 0x7eb17cbd, 0xe7b82d07, 0x90bf1d91 },
	{ 0x00000000, 0x1db71064, 0x3b6e20c8, 0x26d930ac, 0x76dc4190, 0x6b6b51f4, 0x4db26158, 0x5005713c,
	  0xedb88320, 0xf00f9344, 0xd6d6a3e8, 0xcb61b38c, 0x9b64c2b0, 0x86d3d2d4, 0xa00ae278, 0xbdbdf21c },
};

static uint32_t
add_bytes(uint32_t crc, const uint8_t *data, size_t n)
PROMISE(needs(n <= INT32_MAX && object(data, n)) writes())
{
	size_t i = 0;
	for (; i + 4 <= n; i += 4) COUNTS(i, n, crc) {
		uint32_t x;
		memcpy(&x, data + i, 4);
		x ^= crc;
		crc = later[0][x & 15] ^ later[1][x >> 4 & 15] ^ later[2][x >> 8 & 15] ^ later[3][x >> 12 & 15] ^
			later[4][x >> 16 & 15] ^ later[5][x >> 20 & 15] ^ later[6][x >> 24 & 15] ^ later[7][x >> 28];
	}
	for (; i < n; i++) COUNTS(i, n, crc) {
		const uint32_t x = (crc ^ data[i]) << 24;
		crc = crc >> 8 ^ later[6][x >> 24 & 15] ^ later[7][x >> 28];
	}
	return crc;
}

uint32_t
crc_of(uint32_t crc, const uint8_t *data, size_t n)
{
	crc = ~crc;
	size_t at = 0;
	uint8_t rest[BACK * sizeof(vec)];
	if (n >= 2 * sizeof(rest)) {
		at = n & -sizeof(rest);
		fold(crc, data, at / sizeof(vec), rest);
		crc = add_bytes(0, rest, sizeof(rest));
	}
	return ~add_bytes(crc, data + at, n - at);
}

/* ---- Adler-32 ---- */

/* The sums in 16 bits have room for so many vectors: 255 * (1 + 2 + ... + 22) */
enum { ADLER = 65521, FULL = 22 };

typedef struct {
	/* For each of 16 columns: its sum, and the sum of this after each row */
	vec low, high, lows, highs;
} Columns;

INLINE void
add_row(Columns *c, vec v)
{
	c->low = wasm_i16x8_add(c->low, wasm_u16x8_extend_low_u8x16(v));
	c->high = wasm_i16x8_add(c->high, wasm_u16x8_extend_high_u8x16(v));
	c->lows = wasm_i16x8_add(c->lows, c->low);
	c->highs = wasm_i16x8_add(c->highs, c->high);
}

INLINE uint32_t
total(vec v)
{
	v = wasm_i32x4_add(v, swap_halves(v));
	return wasm_u32x4_extract_lane(v, 0) + wasm_u32x4_extract_lane(v, 1);
}

/* The two parts of the checksum are the sum of all bytes, and the sum of what
 * the first one is after each byte. */
uint32_t
adler_of(uint32_t adler, const uint8_t *data, size_t n)
{
	uint32_t a = adler & 65535, b = adler >> 16;
	size_t at = 0;
	while (n - at >= sizeof(vec)) COUNTS(at, n, a, b) {
		const size_t left = (n - at) / sizeof(vec), count = left < FULL ? left : FULL;
		Columns c = { 0 };
		size_t i = 0;
		for (; i + 2 <= count; i += 2, at += 2 * sizeof(vec))
		LOOP(
			writes(i, at, c)
			keeps(i <= count && at == entered(at) + i * sizeof(vec))
			lessens(count - i)
		) {
			const vec second = wasm_v128_load(data + at + sizeof(vec)), first = wasm_v128_load(data + at);
			add_row(&c, first);
			add_row(&c, second);
		}
		if (i < count) {
			add_row(&c, wasm_v128_load(data + at));
			at += sizeof(vec);
		}
		b += count * sizeof(vec) * a;
		b += sizeof(vec) * total(wasm_i32x4_add(wasm_u32x4_extadd_pairwise_u16x8(c.lows), wasm_u32x4_extadd_pairwise_u16x8(c.highs)));
		b -= total(wasm_i32x4_add(wasm_i32x4_dot_i16x8(c.low, wasm_i16x8_const(0, 1, 2, 3, 4, 5, 6, 7)),
			wasm_i32x4_dot_i16x8(c.high, wasm_i16x8_const(8, 9, 10, 11, 12, 13, 14, 15))));
		a += total(wasm_i32x4_dot_i16x8(wasm_i16x8_add(c.low, c.high), wasm_i16x8_const_splat(1)));
		a %= ADLER;
		b %= ADLER;
	}
	for (; at < n; at++) COUNTS(at, n, a, b) {
		a += data[at];
		b += a;
	}
	return b % ADLER << 16 | a % ADLER;
}
