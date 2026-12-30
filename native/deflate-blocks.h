/* The blocks of compressed data: what the search found, and how it becomes
 * bits. See https://www.rfc-editor.org/rfc/rfc1951, section 3.2. */
#pragma once
#include <string.h>
#include "output.h"
#include "proofs/memory/clean.h"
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
#if defined(CBMC) && defined(FOLLOWS_LISTS)
	size_t place, literal;         /* see proofs/memory/list.h */
#endif
} Sequence;

/* How often each literal, length and symbol for a distance is in a block */
typedef struct {
	uint32_t literals[LITERALS], lengths[LITERALS], distances[DISTANCES + 2];
} Uses;

/* Compressed data. The bits which don't fill a byte yet are the highest ones. */
typedef struct {
	uint8_t *packed;               /* PACKED + SPARE bytes */
	size_t size;
	uint64_t bits;
	unsigned count;
	uint32_t crc;
	Output *to;
	size_t measures;               /* Count only (SIZE_MAX) or write if at most this many bytes. Zero always writes. */
	size_t measured;
	size_t left;                   /* Give up if there are so many bits or more, see deflate_give_up(). 0: never */
} Bits;

typedef struct {
	uint8_t *literals;             /* LITERAL_ROOM + VECTOR of them */
	Sequence *list;                /* with SEQUENCES + MORE_SEQUENCES */
	size_t literal_count, count;
	size_t run;                    /* literals since the last match */
	size_t first_literal, first;   /* write_block() begins here. */
	/* What is in `uses`. In photos this is only a part of the literals, but
	 * each one stands for several. */
	size_t counted, listed;
	int sampled;
	Uses uses;
	Bits bits;                     /* where it goes */
} Block;

/* In promises: the blocks of memory, and what is always true about them. There is room
 * for more until the bits are flushed. */
#define BLOCK(b) (OPEN_BLOCK(b) && SEQUENCES_RIGHT((b)->list, (b)->count))
/* This is enough until the block is written. */
#define OPEN_BLOCK(b) (object((b)->literals, LITERAL_ROOM + VECTOR) && object((b)->list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && \
	(b)->literal_count <= LITERAL_ROOM && (b)->count <= SEQUENCES + MORE_SEQUENCES && \
	(b)->first_literal <= (b)->literal_count && (b)->first <= (b)->count && (b)->run <= (b)->literal_count && \
	(b)->counted <= (b)->literal_count && (b)->listed <= (b)->count && SEQUENCES_MARKED((b)->list, (b)->count))
/* Each distance is one of the format. */
#define SEQUENCES_RIGHT(list, n) whichever(any_sequence, n, SEQUENCE_RIGHT((list)[any_sequence]))
#define SEQUENCES_MARKED(list, n) whichever(any_sequence, n, SEQUENCE_MARKED((list)[any_sequence]))
/* The same with what is known about the numbers of uses: the symbols of the first distances were
 * counted. So their numbers can't be 0, and none is larger than n. */
#define COUNTED_BLOCK(b) (BLOCK(b) && USES_KNOWN(b, (b)->listed))
#define COUNTED_OPEN(b) (OPEN_BLOCK(b) && USES_KNOWN(b, (b)->listed))
#define USES_KNOWN(b, n) (whichever(any_sequence, (b)->count, any_sequence < (b)->first || any_sequence >= (n) || \
	(b)->uses.distances[(b)->list[any_sequence].distance]) && \
	whichever(any_symbol, DISTANCES + 2, (b)->uses.distances[any_symbol] <= (n)))
#define BITS(b, most) (object((b)->packed, PACKED + SPARE) && (b)->count <= 7 && (b)->size <= (most))
#define NEW_BITS(b) (b)->size, (b)->bits, (b)->count, whole((b)->packed)
#define NEW_FILE(b) NEW_BITS(b), (b)->measures, (b)->measured, (b)->left, (b)->crc, *(b)->to, heap
#define FLUSHED(b) ((b)->count <= 7 && (b)->size <= PACKED / 2)

/* The symbol for a length minus SHORTEST, and how many extra bits it has */
int length_symbol(int x, int *more)
PROMISE(
	needs(x >= 0 && x < LITERALS && object(more, sizeof(int)))
	writes(*more)
	gives(returned > LITERALS && returned < LITERALS + 30 && *more >= 0 && *more <= 5)
	gives(LENGTH_MEANS(returned, x) && *more == LENGTH_EXTRA(returned))
);

/* Add up to 32 bits. The first one is the lowest. */
void add_bits(Bits *b, uint32_t value, unsigned length)
PROMISE(
	needs(object(b, sizeof(Bits)) && BITS(b, PACKED + SPARE - 8) && length <= 32 && IN_BITS(value, length))
	writes(NEW_BITS(b))
	gives(b->count <= 7 && b->size <= before(b->size) + 4)
	gives(8 * b->size + b->count == 8 * before(b->size) + before(b->count) + length)
);

/* Give what is complete to the output. Returns 0 if there is no memory. */
int flush_bits(Bits *b)
PROMISE(
	needs(object(b, sizeof(Bits)) && object(b->to, sizeof(Output)) && BITS(b, PACKED + SPARE))
	writes(b->size, b->crc, *b->to, heap)
	gives(b->size == 0)
);

/* A stream with one unfiltered row of four bytes, behind a zero. */
void deflate_pixel(uint8_t *out, const uint8_t *row)
PROMISE(needs(object(out, 13) && object(row, 5)) writes(bytes(out, 13)));

void clear_block(Block *b)
PROMISE(
	needs(object(b, sizeof(Block)))
	writes(b->literal_count, b->count, b->run, b->first_literal, b->first, b->counted, b->listed, b->sampled, b->uses)
	gives(b->literal_count == 0 && b->count == 0 && b->run == 0 && b->first_literal == 0 && b->first == 0 && b->counted == 0 && b->listed == 0)
	gives(USES_KNOWN(b, 0))
);

/* Count bytes. If there are many, this takes one of `step` groups of them, and each one
 * stands for so many. */
void count_bytes(uint32_t *uses, const uint8_t *p, size_t n, int step)
PROMISE(
	needs(n <= 1 << 20 && step >= 1 && step <= 8 && object(uses, LITERALS * 4) && object(p, n))
	writes(bytes(uses, LITERALS * 4))
);

/* How many bits all literals and lengths take together, with their own code. The `matches` are counted by their length. */
uint32_t symbols_size(const uint32_t *literals, const uint32_t *matches)
PROMISE(
	needs(object(literals, 4 * LITERALS) && object(matches, 4 * LITERALS))
	writes()
);

/* Count what was found since the last time. */
void count_uses(Block *b)
PROMISE(
	needs(object(b, sizeof(Block)) && COUNTED_OPEN(b))
	writes(b->uses, b->sampled, b->counted, b->listed)
	gives(b->counted == b->literal_count && b->listed == b->count && USES_KNOWN(b, b->count))
);

/* Everything in `uses` takes so many bits or more, whatever codes the block gets. The literals
 * can be others than those in `uses`, which are only a sample in photos. */
size_t least_bits(const Block *b, const uint32_t *literals)
PROMISE(needs(object(b, sizeof(Block)) && (points(literals, b->uses.literals) || object(literals, 4 * LITERALS))) writes());

#ifdef CBMC
#include "proofs/memory/block-call.h"
#define RECORD_BLOCK(...) , __VA_ARGS__
#else
#define RECORD_BLOCK(...)
#endif

/* Only the proofs of deflate-blocks.c follow what is written. */
#if defined(CBMC) && defined(FOLLOWS_BLOCKS)
#include "proofs/memory/block.h"
#define ALSO_WRITTEN , written
#else
#define ALSO_WRITTEN
#endif

/* Write everything that was found from `first` on, in the shortest kind of block. If there are matches,
 * `from` is the data for which it stands, or NULL if that is gone. Returns 0 if there is
 * no memory. */
int write_block(Block *b, const uint8_t *from, size_t n, int last RECORD_BLOCK(BlockCall *sent))
PROMISE(
	needs(object(b, sizeof(Block)) && COUNTED_BLOCK(b) && (last == 0 || last == 1) && n <= 1 << 28)
	needs(BITS(&b->bits, PACKED / 2) && object(b->bits.to, sizeof(Output)))
	needs(from == NULL || object(from, n))
	needs(object(sent, sizeof(BlockCall)))
	writes(*sent, b->uses, b->sampled, b->counted, b->listed, NEW_FILE(&b->bits) ALSO_WRITTEN)
	gives(REPORTED_BLOCK(sent, b, from, n, last))
	gives(b->counted == b->literal_count && b->listed == b->count)
	gives(!returned || FLUSHED(&b->bits))
);
