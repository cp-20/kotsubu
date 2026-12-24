/* The blocks of compressed data: what the search found, and how it becomes
 * bits. See https://www.rfc-editor.org/rfc/rfc1951, section 3.2. */
#pragma once
#include <string.h>
#include "output.h"
#include "simd.h"

enum {
	VECTOR = 16,
	LITERALS = 256,
	DISTANCES = 30,
	SHORTEST = 3, LONGEST = 258,   /* match */
	/* A block ends before it has more literals than this, or when it has so
	 * many sequences. One long match needs several of them. */
	LITERAL_ROOM = 65535,
	SEQUENCES = 1 << 13, MORE_SEQUENCES = 1 << 8,
	/* The bits are collected here. SPARE is what can follow between two looks at
	 * the size. */
	PACKED = 1 << 14, SPARE = 512,
};

/* A number of literals, and then a copy of what came before */
typedef struct {
	uint16_t literals;
	uint8_t length;                /* minus SHORTEST */
	uint8_t distance;              /* the symbol */
	uint32_t more;                 /* the other bits of the distance, at the top */
} Sequence;

/* How often each literal, length and symbol for a distance is in a block */
typedef struct {
	uint32_t literals[LITERALS], lengths[LITERALS], distances[DISTANCES + 2];
} Uses;

typedef struct {
	uint8_t literals[LITERAL_ROOM + VECTOR];
	Sequence list[SEQUENCES + MORE_SEQUENCES];
	size_t literal_count, count;
	size_t run;                    /* literals since the last match */
	/* What is in `uses`. In photos this is only a part of the literals, but
	 * each one stands for several. */
	size_t counted, listed;
	int sampled;
	Uses uses;
} Block;

/* Compressed data. The bits which don't fill a byte yet are the highest ones. */
typedef struct {
	uint8_t packed[PACKED + SPARE];
	size_t size;
	uint64_t bits;
	unsigned count;
	uint32_t crc;
	Output *to;
} Bits;

/* Add 1 to 32 bits. The first one is the lowest. */
void put_bits(Bits *b, uint32_t value, unsigned length);

/* Give what is complete to the output. Returns 0 if there is no memory. */
int flush_bits(Bits *b);

void clear_block(Block *b);

/* Count bytes. If there are many, this takes one of `step` groups of them, and each one
 * stands for so many. */
void count_bytes(uint32_t *uses, const uint8_t *p, size_t n, int step);

/* Count what was found since the last time. */
void count_uses(Block *b);

/* Write everything that was found, in the shortest kind of block. `from` is the data for
 * which it stands, or NULL if that is gone. Returns 0 if there is no memory. */
int write_block(Block *b, const uint8_t *from, size_t n, int last, Bits *to);
