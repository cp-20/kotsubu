/* The bits of lossless WebP data, and its prefix codes:
 * https://www.rfc-editor.org/rfc/rfc9649#section-5.2 */
#pragma once
#include <stdint.h>
#include "contracts.h"
#include "simd.h"

/* ---- Vp8lBits ---- */

/* So many of the last bytes have a copy. */
enum { LAST_BYTES = 64 };

/* The next bit is the lowest one of a byte. Behind the data are only zeros. */
typedef struct {
	const uint8_t *data;
	uint32_t size;
	uint32_t at;                 /* the next bit */
	uint32_t kept;               /* how many bytes the copy has */
	uint8_t last[2 * LAST_BYTES]; /* the copy, with zeros behind it */
} Vp8lBits;
/* In promises: the data is there, and the copy has its last bytes. */
#define BITS_NUMBERS(b) ((b)->size <= 1 << 28 && (b)->kept == ((b)->size < LAST_BYTES ? (b)->size : LAST_BYTES))
#define BITS_RIGHT(b) (object((b)->data, (b)->size) && BITS_NUMBERS(b))

INLINE void
start_bits(Vp8lBits *b, const uint8_t *data, uint32_t size)
{
	const uint32_t kept = size < LAST_BYTES ? size : LAST_BYTES;
	*b = (Vp8lBits) { .data = data, .size = size, .kept = kept };
	for (uint32_t i = 0; i < kept; i++)
	COUNTS(i, kept, bytes(b->last, LAST_BYTES))
		b->last[i] = data[size - kept + i];
}

/* 64 bits at any address */
typedef struct {
	uint64_t v;
} __attribute__((packed, may_alias)) AnyLong;

INLINE uint64_t
bits_at(const uint8_t *data, uint32_t at)
{
	return any_at((const AnyLong *) (data + (at >> 3))).v >> (at & 7);
}

/* At least the next 57 bits */
INLINE uint64_t
next_bits(const Vp8lBits *b)
{
	const uint32_t byte = b->at >> 3, left = b->size > byte ? b->size - byte : 0;
	return left >= 8 ? bits_at(b->data, b->at) : bits_at(b->last + b->kept - left, b->at & 7);
}

INLINE uint32_t
take_bits(Vp8lBits *b, int count)
{
	const uint32_t value = next_bits(b) & ((1u << count) - 1);
	b->at += count;
	return value;
}

/* The last bit that somebody can read. Like in libwebp, data with less than eight
 * bytes can be a little shorter than it should be. */
INLINE uint32_t
last_bit(const Vp8lBits *b)
{
	return 8 * (b->size < 8 ? 8 : b->size);
}

INLINE int
too_far(const Vp8lBits *b)
{
	return b->at > last_bit(b);
}

/* ---- Codes ---- */

enum { LITERALS = 256, LENGTHS = 24, DISTANCES = 40, MOST_CACHE_BITS = 11,
	MOST_SYMBOLS = LITERALS + LENGTHS + (1 << MOST_CACHE_BITS),
	MOST_CODE_BITS = 15 };

/* The symbols that have a codeword. Each entry has the length of the codeword in the
 * lowest four bits, and the symbol above them. They are in the order of the lengths
 * and symbols. A single symbol needs no bits. */
typedef struct {
	int count;
	int ends[MOST_CODE_BITS + 1]; /* where the entries end which have this length at most, if there are more than one */
	uint16_t entries[MOST_SYMBOLS];
} PrefixCode;
#define CODE_RIGHT(c) ((c)->count >= 1 && (c)->count <= MOST_SYMBOLS && \
	((c)->count == 1 || every(n_, MOST_CODE_BITS + 1, (c)->ends[n_] >= 0 && (c)->ends[n_] <= MOST_SYMBOLS)))

/* Read a code for an alphabet. Returns 0 if it isn't complete, or damaged. */
int read_prefix_code(Vp8lBits *b, PrefixCode *c, int alphabet)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b))
	needs(object(c, sizeof(PrefixCode)) && alphabet >= DISTANCES && alphabet <= MOST_SYMBOLS)
	writes(b->at, bytes(c, sizeof(PrefixCode)))
	gives(!returned || CODE_RIGHT(c))
);

/* A table has an entry for each value of the next bits. If the lowest four bits of
 * it are more than FIRST_BITS, the codeword is longer. Then the next bits, so many
 * less FIRST_BITS, are the place in a second table, which starts at the number
 * above. The room is enough for all codes. */
enum { FIRST_BITS = 8, COLOR_ROOM = 630, DISTANCE_ROOM = 410, GREEN_ROOM = 656 };

/* Returns 0 if the room isn't enough, which doesn't happen. */
int build_table(uint16_t *table, int room, const PrefixCode *c)
PROMISE(
	needs(room >= 1 << FIRST_BITS && room <= 1 << 12 && object(table, 2 * room))
	needs(object(c, sizeof(PrefixCode)) && CODE_RIGHT(c))
	writes(bytes(table, 2 * room))
);

/* A table with only the codewords that have up to `bits` bits. The others have
 * TOO_LONG instead. There are at least 16 entries. */
enum { TOO_LONG = 15 };
void build_first_table(uint16_t *table, int bits, const PrefixCode *c)
PROMISE(
	needs(bits >= 4 && bits <= 10 && object(table, 2 << bits))
	needs(object(c, sizeof(PrefixCode)) && CODE_RIGHT(c))
	writes(bytes(table, 2 << bits))
);

/* The entry for the next bits. `place` is limited, so that tables never lead away. */
INLINE uint32_t
find_entry(const uint16_t *table, int room, uint32_t next)
{
	const uint32_t entry = any_at(&table[next & ((1 << FIRST_BITS) - 1)]), more = entry & 15;
	if (more <= FIRST_BITS)
		return entry;
	const uint32_t place = (entry >> 4) + (next >> FIRST_BITS & ((1 << (more - FIRST_BITS)) - 1));
	return any_at(&table[place < (uint32_t) room ? place : 0]) + FIRST_BITS;
}

INLINE unsigned
read_symbol(Vp8lBits *b, const uint16_t *table, int room)
{
	const uint32_t entry = find_entry(table, room, next_bits(b));
	b->at += entry & 15;
	return entry >> 4;
}
