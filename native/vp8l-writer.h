/* What all ways to write lossless WebP pictures share: bits, prefix codes,
 * the codes of copies, and masks of equal pixels */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "contracts.h"
#include "simd.h"
#include "vp8l.h"
#ifdef WRITER_SAYS
#include <assert.h>
#endif

enum {
	LITERALS = 256,
	GREENS = LITERALS + 24,    /* and the prefixes of the lengths */
	CACHE_BITS = 10,
	ALPHABET = GREENS + (1 << CACHE_BITS),    /* and the entries of a color cache */
	DISTANCES = 40,            /* the prefixes of the distances */
	LENGTH_MAX = 4096,
	/* A token has nine bits for its symbol. Tables for tokens have an entry
	 * for each value of them, and those with a color cache four times as
	 * many. */
	SYMBOLS = 512,
	WIDE_SYMBOLS = 2048,
	/* A prefix code takes less than this, with the bytes that spill() writes
	 * behind it: without and with a color cache. */
	CODE_ROOM = 512,
	WIDE_CODE_ROOM = 2560,
};

/* ---- Bits ---- */

typedef struct {
	uint8_t *out;
	uint64_t bits;
	unsigned used;
} Bits;

/* In promises: there is room for n bytes, with those behind the end, */
#define BITS(b, n) (object(b, sizeof(Bits)) && object((b)->out, n) && (b)->used <= 24)
/* and at most n bytes became complete. */
#define WROTE(b, n) (within(before((b)->out), (b)->out, before((b)->out) + (n)) && (b)->used <= 7)
/* In loops: since b wrote at `start`, it got at most n bits. */
#define GOT(b, start, n) (together((b).out, start) && moved((b).out, start) <= (n) / 8 && \
	8 * moved((b).out, start) + (b).used <= (n))

/* At most 56 bits fit between two calls of spill. */
INLINE void
put(Bits *b, uint64_t x, unsigned n)
{
#ifdef WRITER_SAYS
	assert(b->used < 64 && n < 64 - b->used);
	assert(!(x >> n) && "clean WebP word");
	assert(!(b->bits >> b->used) && "clean WebP residue");
#endif
	b->bits |= x << b->used;
	b->used += n;
}

/* Write the complete bytes, and up to seven more. */
INLINE void
spill(Bits *b)
{
#ifdef WRITER_SAYS
	assert(b->used < 64 && !(b->bits >> b->used) && "clean WebP spill");
#endif
	memcpy(b->out, &b->bits, 8);
	b->out += b->used / 8;
	b->bits >>= b->used & 56;
	b->used &= 7;
}

/* ---- Prefix codes ---- */

/* In promises: a table with this many codes, which have at most this many bits.
 * Each table of a promise needs another name for k. */
#define CODES(k, codes, size, limit) every(k, SYMBOLS, k >= (size) || (codes)[k] >> 16 <= (limit))

/* A code of this length, as put() needs it: its bits in the order of the
 * output, and the length from bit 16 */
INLINE uint32_t
ordered(uint32_t x, unsigned length)
{
	x <<= 16 - length;
	x = (x & 0x5555) << 1 | (x >> 1 & 0x5555);
	x = (x & 0x3333) << 2 | (x >> 2 & 0x3333);
	x = (x & 0x0f0f) << 4 | (x >> 4 & 0x0f0f);
	x = (x & 0x00ff) << 8 | x >> 8;
	return x | length << 16;
}

/* The code for a zero, or for nothing */
#define PUT_ZERO(b) put(b, 1, 4)

/* The codes of the channels without green, if they are always zero */
INLINE void
put_zeros(Bits *b)
{
	PUT_ZERO(b);
	PUT_ZERO(b);
	PUT_ZERO(b);
}

/* Write a prefix code for symbols with these numbers of uses, and return it
 * in codes: the bits in the order of the output, and their number from bit 16.
 * Those of the other symbols stay the same. The result is the number of bits
 * for all uses. This one is for bytes. */
size_t write_byte_code(Bits *b, const uint32_t *uses, uint32_t *codes)
PROMISE(
	needs(BITS(b, CODE_ROOM) && object(uses, sizeof(*uses) * LITERALS))
	needs(object(codes, sizeof(*codes) * LITERALS) && CODES(k_, codes, LITERALS, 15))
	writes(*b, whole(b->out), bytes(codes, sizeof(*codes) * LITERALS))
	gives(WROTE(b, CODE_ROOM - 8) && CODES(k_, codes, LITERALS, 15))
);
/* For green or distances */
/* Proof: z3 */
size_t write_token_code(Bits *b, const uint32_t *uses, int size, uint32_t *codes)
PROMISE(
	needs(size >= 4 && size <= GREENS && size % 4 == 0 && BITS(b, CODE_ROOM) && object(uses, sizeof(*uses) * size))
	needs(object(codes, sizeof(*codes) * SYMBOLS) && CODES(k_, codes, SYMBOLS, 15))
	writes(*b, whole(b->out), bytes(codes, sizeof(*codes) * SYMBOLS))
	gives(WROTE(b, CODE_ROOM - 8) && CODES(k_, codes, SYMBOLS, 15))
);
/* For green with a color cache */
/* Proof: z3 */
size_t write_wide_code(Bits *b, const uint32_t *uses, int size, uint32_t *codes)
PROMISE(
	needs(size > GREENS && size <= ALPHABET && size % 4 == 0 && BITS(b, WIDE_CODE_ROOM) && object(uses, sizeof(*uses) * ALPHABET))
	needs(object(codes, sizeof(*codes) * WIDE_SYMBOLS))
	writes(*b, whole(b->out), whole(codes))
	gives(WROTE(b, WIDE_CODE_ROOM - 8))
);

/* ---- Copies ---- */

/* A token has its symbol in the first bits, then the number of the bits
 * after the code, and these: the rest of the length, and the distance. */
enum { TOKEN_MORE = 9, TOKEN_BITS = 13 };

/* The number of a prefix, then the count and the value of the bits after it */
INLINE uint32_t
prefix_token(unsigned x, unsigned first)
{
	if (--x < 2)
		return first + x;
	const unsigned bits = 30 - __builtin_clz(x);
	return (first + 2 * bits + (x >> bits)) | bits << TOKEN_MORE | (x & ((1u << bits) - 1)) << TOKEN_BITS;
}

enum { NEAR_CODES = 120 };       /* the codes for distances to near pixels */

/* The code for a distance in a picture of this width */
unsigned distance_code(size_t distance, size_t w)
PROMISE(
	needs(distance >= 1 && distance <= VP8L_AREA && w >= 1 && w <= 8192)
	writes()
	gives(returned >= 1 && returned <= distance + NEAR_CODES)
);

/* ---- Masks of equal pixels ---- */

/* The bytes of a mask for n elements. Reading a run of them goes on behind
 * the last one. */
#define MASK(n) ((n) / 8 + LENGTH_MAX / 8 + 16)

/* Set a bit for each of n elements which equals the one d before it. The mask
 * is followed by zeros. */
void compare_bytes(const uint8_t *p, size_t n, size_t d, uint8_t *mask)
PROMISE(
	needs(object(p, sizeof(*p) * n) && object(mask, MASK(n)) && d >= 1 && d <= n && n <= VP8L_AREA)
	writes(whole(mask))
);
void compare_pixels(const uint32_t *p, size_t n, size_t d, uint8_t *mask)
PROMISE(
	needs(object(p, sizeof(*p) * n) && object(mask, MASK(n)) && d >= 1 && d <= n && n <= VP8L_AREA)
	writes(whole(mask))
);

/* The number of bits which are set from bit i. There may be more if the
 * result is at least 57. */
INLINE unsigned
run_at(const uint8_t *mask, size_t i)
{
	uint64_t x;
	memcpy(&x, mask + i / 8, 8);
	x = ~(x >> i % 8);
	return x ? __builtin_ctzll(x) : 64;
}

/* The same without an end, up to LENGTH_MAX */
unsigned long_run(const uint8_t *mask, size_t i)
PROMISE(
	needs(object(mask, MASK(i)) && i < VP8L_AREA)
	writes()
	gives(returned <= LENGTH_MAX)
);

/* Make sure that there are masks for n pixels, and this many tokens. Returns 0
 * if memory runs out. */
int make_tables(Vp8l *v, size_t n, size_t tokens)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && n >= 1 && n <= VP8L_AREA && tokens >= 1 && tokens <= VP8L_AREA + 9)
	needs(VP8L_TOKENS(v))
	needs(VP8L_MASK(v, above))
	needs(VP8L_MASK(v, left))
	writes(pointer(v->tokens), v->tokens_room, pointer(v->above), pointer(v->left), v->mask_size, heap)
	frees(v->tokens, v->above, v->left)
	gives(VP8L_TOKENS_THEN(v))
	gives(VP8L_MASK_THEN(v, above))
	gives(VP8L_MASK_THEN(v, left))
	gives(!returned || (v->tokens_room >= tokens && v->mask_size >= MASK(n)))
);
