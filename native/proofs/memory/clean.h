/* When a writer adds a value to the bits that it collects, neither of them
 * has bits above its length, and there is room for both. This is what
 * Buffer.puts_bits needs in Spec/WriterBatch.lean. Otherwise a value would
 * change the bits of others: put(2, 1) and put(0, 7) would write 02. */
#pragma once
#include "../../contracts.h"

#ifdef CBMC
#define WORD_CHECK(p, why) __CPROVER_assert(p, why)
#elif defined(WRITER_SAYS)
#include <assert.h>
#define WORD_CHECK(p, why) assert((p) && why)
#else
#define WORD_CHECK(p, why) ((void) 0)
#endif

/* The value has at most n bits, which are fewer than 64. */
#define IN_BITS(value, n) (!((uint64_t) (value) >> (n)))

/* How many codes there are with 1 to 15 bits, but with at most `limit` of them, from the
 * numbers of codes for each length */
#define COUNT_IF(counts, i, limit) ((i) <= (limit) ? (counts)[i] : 0u)
#define COUNT_THREE(counts, i, limit) (COUNT_IF(counts, i, limit) + COUNT_IF(counts, i + 1, limit) + COUNT_IF(counts, i + 2, limit))
#define COUNTS_UP_TO(counts, limit) (COUNT_THREE(counts, 1, limit) + COUNT_THREE(counts, 4, limit) + \
	COUNT_THREE(counts, 7, limit) + COUNT_THREE(counts, 10, limit) + COUNT_THREE(counts, 13, limit))

/* ---- Lossless WebP ---- */

/* Between two calls of spill(), and before the first one */
#define PENDING(b, most) ((b)->used <= (most) && IN_BITS((b)->bits, (b)->used))
/* A code: its bits, and from bit 16 their number */
#define CODE_RIGHT(code, most) ((code) >> 16 <= (most) && IN_BITS((code) & 0xffff, (code) >> 16))
/* All codes of a table, those for symbols without any use as well */
anything(any_symbol);
#define CODES_RIGHT(codes, size, most) whichever(any_symbol, size, CODE_RIGHT((codes)[any_symbol], most))

/* ---- DEFLATE ---- */

/* A code as in deflate-blocks.c: up to so many bits at the top, their number in
 * the lowest six bits, and zeros between them */
#define WIDTH_OF(code) ((unsigned) (code) & 63)
#define TOP_RIGHT(code, most) (WIDTH_OF(code) <= (most) && !((code) & (~0ull >> WIDTH_OF(code) & ~63ull)))
#define ENTRIES_RIGHT(table, n, most) whichever(any_symbol, n, TOP_RIGHT((table)[any_symbol], most))
/* The table of lengths in RFC 1951 (3.2.5): how many extra bits this symbol has, and the first
 * length for it, minus 3. Spec/WriterInputExamples.lean compares both with Deflate.lengthTable.
 * Symbol 284 with 31 would be the length with a symbol of its own (Block.usedLength). */
#define LENGTH_EXTRA(s) ((s) < 265 || (s) >= 285 ? 0 : ((s) - 261) / 4)
#define LENGTH_FROM(s) ((s) < 265 ? (s) - 257 : (s) >= 285 ? 255 : (4 + ((s) - 265) % 4) << LENGTH_EXTRA(s))
#define LENGTH_MEANS(s, x) ((s) >= 257 && (s) <= 285 && (x) >= LENGTH_FROM(s) && \
	(x) < LENGTH_FROM(s) + (1 << LENGTH_EXTRA(s)) && ((s) != 284 || (x) != 255))
/* The number of extra bits for this symbol of a distance. They are the top ones
 * of Sequence.more, and an entry has zeros at their places. */
#define EXTRA_BITS(distance) ((distance) < 4 ? 0u : (unsigned) (distance) / 2 - 1)
#define GAP_RIGHT(entry, distance) (TOP_RIGHT(entry, 15 + EXTRA_BITS(distance)) && \
	WIDTH_OF(entry) >= EXTRA_BITS(distance) && !((entry) & ~(~0ull >> EXTRA_BITS(distance))))
#define SEQUENCE_RIGHT(s) ((s).distance < DISTANCES && !((s).more & (~0u >> EXTRA_BITS((s).distance))))
/* The same while the lowest bits can have a mark: TAKEN in deflate.c. It's gone when the block is written. */
#define SEQUENCE_MARKED(s) ((s).distance < DISTANCES && !((s).more & (~0u >> EXTRA_BITS((s).distance)) & ~255u))
/* An arbitrary one of the sequences in a block */
anything(any_sequence);
