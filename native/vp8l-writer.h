/* What all ways to write lossless WebP pictures share: bits, prefix codes,
 * the codes of copies, and masks of equal pixels */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "contracts.h"
#include "proofs/memory/clean.h"
#include "simd.h"
#include "changes.h"
#include "vp8l.h"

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
#define BITS(b, n) (object(b, sizeof(Bits)) && object((b)->out, n) && PENDING(b, 24))
/* and at most n bytes became complete. */
#define WROTE(b, n) (within(before((b)->out), (b)->out, before((b)->out) + (n)) && PENDING(b, 7))
/* In loops: since b wrote at `start`, it got at most n bits. */
#define GOT(b, start, n) (together((b).out, start) && moved((b).out, start) <= (n) / 8 && IN_BITS((b).bits, (b).used) && \
	8 * moved((b).out, start) + (b).used <= (n))

/* At most 56 bits fit between two calls of spill. */
INLINE void
put(Bits *b, uint64_t x, unsigned n)
{
	WORD_CHECK(b->used < 64 && n < 64 - b->used, "put() has room");
	WORD_CHECK(IN_BITS(x, n) && IN_BITS(b->bits, b->used), "put() gets clean bits");
	b->bits |= x << b->used;
	b->used += n;
}

/* Write the complete bytes, and up to seven more. */
INLINE void
spill(Bits *b)
{
	memcpy(b->out, &b->bits, 8);
	b->out += b->used / 8;
	b->bits >>= b->used & 56;
	b->used &= 7;
}

/* ---- Prefix codes ---- */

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

/* Read a code. The proofs learn that it is right if all of them are (see
 * "choose" in contracts.h).
 * Proof: choose */
INLINE uint32_t
code_at(const uint32_t *codes, unsigned symbol, unsigned size, unsigned most)
PROMISE(
	needs(symbol < size && size <= WIDE_SYMBOLS && object(codes, sizeof(*codes) * size) && most <= 15)
	needs(CODES_RIGHT(codes, size, most) && choose(any_symbol, symbol))
	writes()
	gives(CODE_RIGHT(returned, most))
)
{
	(void) size, (void) most;
	return codes[symbol];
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
	needs(object(codes, sizeof(*codes) * LITERALS) && CODES_RIGHT(codes, LITERALS, 15))
	writes(*b, whole(b->out), bytes(codes, sizeof(*codes) * LITERALS))
	gives(WROTE(b, CODE_ROOM - 8) && CODES_RIGHT(codes, LITERALS, 15))
);
/* For green or distances */
/* Proof: z3 */
size_t write_token_code(Bits *b, const uint32_t *uses, int size, uint32_t *codes)
PROMISE(
	needs(size >= 4 && size <= GREENS && size % 4 == 0 && BITS(b, CODE_ROOM) && object(uses, sizeof(*uses) * size))
	needs(object(codes, sizeof(*codes) * SYMBOLS) && CODES_RIGHT(codes, SYMBOLS, 15))
	writes(*b, whole(b->out), bytes(codes, sizeof(*codes) * SYMBOLS))
	gives(WROTE(b, CODE_ROOM - 8) && CODES_RIGHT(codes, SYMBOLS, 15))
);
/* For green with a color cache */
/* Proof: z3 */
size_t write_wide_code(Bits *b, const uint32_t *uses, int size, uint32_t *codes)
PROMISE(
	needs(size > GREENS && size <= ALPHABET && size % 4 == 0 && BITS(b, WIDE_CODE_ROOM) && object(uses, sizeof(*uses) * ALPHABET))
	needs(object(codes, sizeof(*codes) * WIDE_SYMBOLS) && CODES_RIGHT(codes, WIDE_SYMBOLS, 15))
	writes(*b, whole(b->out), whole(codes))
	gives(WROTE(b, WIDE_CODE_ROOM - 8) && CODES_RIGHT(codes, WIDE_SYMBOLS, 15))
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
/* For vp8l-copies.c: how far away the pixel with this code is */
#ifdef COPIES_SAYS
#include "proofs/memory/distances.h"
#endif

/* The code for a distance in a picture of this width */
unsigned distance_code(size_t distance, size_t w)
PROMISE(
	needs(distance >= 1 && distance <= VP8L_AREA && w >= 1 && w <= 8192)
	writes()
	gives(returned >= 1 && returned <= distance + NEAR_CODES)
	COPIES_MEANS(gives(DISTANCE_OF(returned, w) == (int) distance))
);

/* ---- Masks of equal pixels ---- */

/* The bytes of a mask for n elements. Reading a run of them goes on behind
 * the last one. */
#define MASK(n) ((n) / 8 + LENGTH_MAX / 8 + 16)

/* For vp8l-table.c: the bit of element i, */
#define MASK_BIT(mask, i) ((mask)[(i) / 8] >> (i) % 8 & 1)
/* whether it equals the one d before it, */
#define SAME_AS(p, d, i) ((i) >= (d) && (p)[i] == (p)[(i) >= (d) ? (i) - (d) : 0])
/* and what a mask says about any one of n elements. The first bit behind them isn't set, so each run ends there. */
#ifdef COLORS_SAYS
anything(any_pixel);
#define IS_PIXEL(n) (any_pixel >= 0 && (size_t) any_pixel < (n))
/* All bits of a run are set. So it doesn't go on behind an end without a bit. */
#define RUN_SAYS(mask, i, length, bit, known) (!(known) || (bit) < (i) || (bit) >= (i) + (length) || MASK_BIT(mask, bit))
#define MASK_SAYS(mask, p, n, d) ((!IS_PIXEL(n) || MASK_BIT(mask, (size_t) any_pixel) == SAME_AS(p, d, (size_t) any_pixel)) && !MASK_BIT(mask, n))
#endif

/* Set a bit for each of n elements which equals the one d before it. The mask
 * is followed by zeros. Meaning: values */
void compare_bytes(const uint8_t *p, size_t n, size_t d, uint8_t *mask)
PROMISE(
	needs(object(p, sizeof(*p) * n) && object(mask, MASK(n)) && d >= 1 && d <= n && n <= VP8L_AREA)
	writes(whole(mask))
	COLORS_MEANS(gives(MASK_SAYS(mask, p, n, d)))
);
/* The same for pixels. Meaning: values */
void compare_pixels(const uint32_t *p, size_t n, size_t d, uint8_t *mask)
PROMISE(
	needs(object(p, sizeof(*p) * n) && object(mask, MASK(n)) && d >= 1 && d <= n && n <= VP8L_AREA)
	writes(whole(mask))
	COLORS_MEANS(gives(MASK_SAYS(mask, p, n, d)))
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
unsigned long_run(const uint8_t *mask, size_t i COLORS_MEANS(, size_t end))
PROMISE(
	needs(object(mask, MASK(i)) && i < VP8L_AREA)
	writes()
	gives(returned <= LENGTH_MAX)
	COLORS_MEANS(gives(RUN_SAYS(mask, i, returned, (size_t) any_pixel, any_pixel >= 0) && RUN_SAYS(mask, i, returned, end, 1)))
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

/* ---- Tables of colors ---- */

/* Complete the file of a picture with a table of colors. The last `front` bytes
 * are its head, and `head` has the bits behind them, up to whether there are
 * groups of codes. The indices are the green
 * values in v->tokens, perhaps several in one, and v->above and v->left have
 * enough room. `symbols` are their numbers in the file. `h` is the number of
 * rows if each pixel has an index of its own, or else 0. Then a shorter file
 * without a table can take the place of this one. The result is an HTTP
 * status, or 0. It is 415 if the file takes more than `most` bytes. */
int vp8l_indices(Vp8l *v, size_t n, int w, int h, const uint8_t *symbols, Bits head, size_t front, size_t most, Buffer *out)
PROMISE(
	needs(n >= 1 && n <= VP8L_AREA && w >= 1 && w <= 8192 && (size_t) w <= n && h >= 0 && h <= 8192 && PENDING(&head, 7) && most <= 5 * (size_t) VP8L_AREA)
	needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v) && object(v->tokens, sizeof(uint32_t) * (n + 8)) && object(v->above, MASK(n)) && object(v->left, MASK(n)))
	needs(object(symbols, LITERALS) && object(out, sizeof(Buffer)) && BUFFER(out) && front <= out->size)
	writes(whole(v->above), whole(v->left), heap, BUFFER_ALL(out))
	frees(out->data)
	gives(BUFFER_THEN(out) && out->size >= before(out->size) - front && (returned == 0 || returned == 413 || returned == 415))
	gives(returned ? out->size == before(out->size) : out->size - (before(out->size) - front) <= most)
);

/* Does a picture with a table of colors take less space with predictions? It can be known to be gray. */
int vp8l_is_photo(const uint32_t *pixels, int stride, int w, int h, int gray)
PROMISE(
	needs(VP8L_PICTURE(pixels, stride, w, h))
	writes(heap)
);
