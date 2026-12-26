/* One arbitrary output entry, for the proofs of the writers. The witness
 * has its own position and reads the inputs of the call at that position.
 * The implementation cannot supply a symbol or a number for it to accept.
 * See Spec/WriterRows.lean and Spec/WriterCodes.lean. */
#pragma once

#if defined(CBMC) || defined(WRITER_SAYS)
#define NUMBER_PROOF(...) __VA_ARGS__
#define NUMBER_OUTPUT , NumberWatch *watch
#define NUMBER_NOTE , &(NumberWatch){ 0 }
#ifdef CBMC
anything(writer_symbol);
anything(writer_input);
#define NUMBER_CHECK(p, why) __CPROVER_assert(p, why)
#else
#include <assert.h>
static int writer_symbol;
static int writer_input __attribute__((unused));
#define NUMBER_CHECK(p, why) assert(p)
#endif

/* Record the latest assignment. With distinct symbols this is the only
 * one. The same proofs also cover untrusted lengths and repetitions. */
typedef struct {
	int width, at, index;
	unsigned next;
	int seen;
	uint32_t word;
	/* DEFLATE: a row start from the histogram of the original lengths,
	 * and the number of earlier symbols of the selected length. */
	uint32_t first, earlier;
} NumberWatch;

/* number_codes is inside each of the four WebP proofs. Keep the original
 * arguments of the enclosing call, including its two constant limits. */
typedef struct {
	const uint16_t *symbols;
	int n;
	const uint8_t *lengths;
	const uint32_t *counts, *codes;
	int limit, size;
} NumberInput;

#define NUMBER_INPUT NUMBER_OUTPUT, NumberInput source
#define NUMBER_FROM(limit, size) , watch, (NumberInput){ symbols, n, lengths, counts, codes, limit, size }
#define NUMBER_WEBP(limit, size) (watch->width == (limit) + 1 && watch->index == n && NUMBER_MATCH(codes, size) && \
	NUMBER_NAMED(symbols, n, size))

#define NUMBER_MATCH(out, size) whichever(writer_symbol, size, !watch->seen || (out)[writer_symbol] == watch->word)

/* Choose an input position independently of the output slot. In
 * particular, the witness cannot skip a named slot by leaving seen
 * clear, even when the output already holds the correct value. */
#define NUMBER_NAMED(names, end, size) whichever(writer_input, end, \
	(writer_symbol != ((names)[writer_input] & ((size) - 1))) || watch->seen)

/* How much of HUFFVAL is due before this length? The memory proof
 * allows malformed headers as well, including counts with the wrong
 * sum. On a valid DHT the final boundary is exactly c->symbols. */
#define NUMBER_ROW(c, n, width_) ((width_) > (n) ? (c)->count[n] : 0)
#define NUMBER_ROWS(c, n, width_) (NUMBER_ROW(c, n, width_) + NUMBER_ROW(c, (n) + 1, width_) + \
	NUMBER_ROW(c, (n) + 2, width_) + NUMBER_ROW(c, (n) + 3, width_))
#define NUMBER_BEFORE(c, width_) (NUMBER_ROWS(c, 1, width_) + NUMBER_ROWS(c, 5, width_) + \
	NUMBER_ROWS(c, 9, width_) + NUMBER_ROWS(c, 13, width_))
#define NUMBER_JPEG(c, width_, offset, pos) ((pos) <= NUMBER_BEFORE(c, width_) + (offset) && \
	((pos) == (c)->symbols || (pos) == NUMBER_BEFORE(c, width_) + (offset)) && \
	(pos) <= (c)->symbols && NUMBER_NAMED((c)->symbol, pos, 256))

/* The low n bits in reverse order, without using the writer's sequence
 * of shifts and masks. Bit zero contributes the highest power of two. */
#define NUMBER_BIT(x, i) ((((x) >> (i)) & 1u) << (15 - (i)))
#define FOUR_BITS(x, i) (NUMBER_BIT(x, i) | NUMBER_BIT(x, (i) + 1) | NUMBER_BIT(x, (i) + 2) | NUMBER_BIT(x, (i) + 3))
#define NUMBER_REVERSE(x, n) ((FOUR_BITS(x, 0) | FOUR_BITS(x, 4) | FOUR_BITS(x, 8) | FOUR_BITS(x, 12)) >> (16 - (n)))

#define NUMBER_LENGTH(input) ((input)[writer_symbol] & 15)
#define NUMBER_DEFLATE(input, end) whichever(writer_symbol, end, watch->seen && \
	watch->word == NUMBER_REVERSE(watch->first + watch->earlier, NUMBER_LENGTH(input)) && codes[writer_symbol] == watch->word)

/* Scanning one row of a list of lengths visits this symbol exactly then. */
#define NUMBER_VISITED(lengths, size, width_, i) whichever(writer_symbol, size, \
	watch->seen == ((lengths)[writer_symbol] > 0 && ((lengths)[writer_symbol] < (width_) || \
		((lengths)[writer_symbol] == (width_) && writer_symbol < (i)))))

static void
number_says(NumberWatch *w, unsigned symbol, uint32_t word)
{
	if (writer_symbol >= 0 && symbol == (unsigned) writer_symbol) {
		w->word = word;
		w->seen = 1;
	}
}

/* The start of the next row of consecutive numbers. */
static inline void
number_next_row(NumberWatch *w)
{
	w->width++;
	w->index = 0;
	w->next *= 2;
}

#else
#define NUMBER_PROOF(...)
#define NUMBER_OUTPUT
#define NUMBER_NOTE
#define NUMBER_INPUT
#define NUMBER_FROM(limit, size)
#endif
