/* A lossless picture with the colors 0 and 255 has a bit for each pixel, so
 * each macroblock takes two bytes in a row. The first row of a macroblock is
 * written as it is. The others are a copy of it, and so are all rows of the
 * macroblocks below if they hide the same columns. */
#include "alpha-mask.h"
#include <string.h>

enum {
	LITERALS = 256, LENGTHS = 24, CODES = LITERALS + LENGTHS,
	MOST_COPY = 4096,
	COPY_BITS = 11,            /* the most extra bits of a length */
	LONGEST = 8,               /* the most bits of a code here */
	ZEROS = 18,                /* the code for 11 to 138 lengths of zero */
	LENGTH_CODES = 19,
};

typedef struct {
	uint8_t *out;
	uint64_t bits;
	int count;
} Writer;

static void
put(Writer *b, unsigned value, int bits)
{
	b->bits |= (uint64_t) value << b->count;
	for (b->count += bits; b->count >= 8; b->count -= 8) {
		*b->out++ = b->bits;
		b->bits >>= 8;
	}
}

/* ---- Codes ---- */

/* The bits of a code for each symbol, and their number */
typedef struct {
	uint8_t length[CODES];
	uint8_t code[CODES];
} Codes;

/* Codes for the symbols which are used. The three most frequent ones get
 * short codes. The others are rare, and share the rest. */
static void
choose_lengths(const uint32_t *uses, int symbols, uint8_t *length)
{
	int left = 0;
	for (int i = 0; i < symbols; i++) {
		length[i] = 0;
		left += uses[i] != 0;
	}
	int bits = 0;
	for (; bits < 3 && left > 1; bits++, left--) {
		int most = -1;
		for (int i = 0; i < symbols; i++)
			if (uses[i] && !length[i] && (most < 0 || uses[i] > uses[most]))
				most = i;
		length[most] = bits + 1;
	}
	/* 2^more codes for the others, or half as many for some of them */
	int more = 0;
	while (1 << more < left)
		more++;
	int shorter = (1 << more) - left;
	for (int i = 0; i < symbols; i++)
		if (uses[i] && !length[i])
			length[i] = bits + more - (shorter-- > 0);
}

/* The codes of each length follow each other. Their first bit is the lowest
 * one in the file. */
static void
number_codes(const uint8_t *length, int symbols, uint8_t *code)
{
	unsigned next = 0;
	for (int bits = 1; bits <= LONGEST; bits++, next <<= 1)
		for (int i = 0; i < symbols; i++)
			if (length[i] == bits) {
				unsigned turned = 0;
				for (int k = 0; k < bits; k++)
					turned |= (next >> k & 1) << (bits - 1 - k);
				code[i] = turned;
				next++;
			}
}

/* A code for one symbol, which is 0 and takes no bits */
static void
put_single(Writer *b)
{
	put(b, 1, 4);
}

/* Write the lengths of the codes: each of them, or a number of zeros. */
static void
put_lengths(Writer *b, const uint8_t *length)
{
	static const uint8_t order[LENGTH_CODES] = { 17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
	uint8_t symbol[CODES], extra[CODES];
	int n = 0;
	for (int i = 0; i < CODES;) {
		int zeros = 0;
		while (i + zeros < CODES && zeros < 138 && !length[i + zeros])
			zeros++;
		if (zeros >= 11) {
			symbol[n] = ZEROS;
			extra[n++] = zeros - 11;
			i += zeros;
		}
		else
			symbol[n++] = length[i++];
	}
	uint32_t uses[LENGTH_CODES] = { 0 };
	for (int i = 0; i < n; i++)
		uses[symbol[i]]++;
	uint8_t bits[LENGTH_CODES], code[LENGTH_CODES];
	choose_lengths(uses, LENGTH_CODES, bits);
	number_codes(bits, LENGTH_CODES, code);
	int last = LENGTH_CODES - 1;
	while (!bits[order[last]])
		last--;
	put(b, 0, 1);              /* not a simple code */
	put(b, last - 3, 4);
	for (int i = 0; i <= last; i++)
		put(b, bits[order[i]], 3);
	put(b, 0, 1);              /* a length for each symbol */
	for (int i = 0; i < n; i++) {
		put(b, code[symbol[i]], bits[symbol[i]]);
		if (symbol[i] == ZEROS)
			put(b, extra[i], 7);
	}
}

/* ---- Rows ---- */

/* Visit the symbols: count them, or write them. */
typedef struct {
	uint32_t uses[CODES];
	Codes codes;
	Writer *writer;            /* NULL to count */
} Symbols;

static void
add_symbol(Symbols *s, int symbol)
{
	if (s->writer)
		put(s->writer, s->codes.code[symbol], s->codes.length[symbol]);
	else
		s->uses[symbol]++;
}

/* Copy so many pixels from the row above. */
static void
add_copy(Symbols *s, int pixels)
{
	while (pixels > 0) {
		const int n = pixels < MOST_COPY ? pixels : MOST_COPY, value = n - 1;
		int extra = 0;
		while (value >> extra >= 4)
			extra++;
		/* The two highest bits, and those below them */
		add_symbol(s, LITERALS + (value < 4 ? value : 2 * extra + (value >> extra)));
		if (s->writer)
			put(s->writer, value & ((1 << extra) - 1), extra);
		/* The distance is the only one, and takes no bits. */
		pixels -= n;
	}
}

static void
add_rows(Symbols *s, const uint8_t *hidden, int w, int h)
{
	const int columns = (w + 15) >> 4, bytes = (w + 7) >> 3;
	int copies = 0;
	for (int y = 0; y < h; y += 16, hidden += columns) {
		const int rows = h - y < 16 ? h - y : 16;
		if (y && !memcmp(hidden, hidden - columns, columns)) {
			copies += rows;
			continue;
		}
		add_copy(s, copies * bytes);
		for (int i = 0; i < bytes; i++)
			add_symbol(s, hidden[i >> 1] ? 0 : 255);
		copies = rows - 1;
	}
	add_copy(s, copies * bytes);
}

int
mask_write(const uint8_t *hidden, int w, int h, Buffer *out)
{
	if (!buffer_reserve(out, MASK_BYTES(w, h)))
		return 0;
	Writer b = { .out = out->data + out->size };
	put(&b, 1, 8);             /* a lossless picture, without a filter */
	/* A palette with two colors, whose green is the alpha */
	put(&b, 1, 1);
	put(&b, 3, 2);
	put(&b, 2 - 1, 8);
	put(&b, 0, 1);             /* no color cache */
	put(&b, 1 | 1 << 1 | 1 << 2, 3);
	put(&b, 0, 8);
	put(&b, 255, 8);
	for (int i = 0; i < 4; i++)
		put_single(&b);
	put(&b, 1 << 1, 2);        /* 0, and 255 more */
	/* No other change, no color cache, and one set of codes */
	put(&b, 0, 3);

	Symbols s = { 0 };
	add_rows(&s, hidden, w, h);
	choose_lengths(s.uses, CODES, s.codes.length);
	number_codes(s.codes.length, CODES, s.codes.code);
	put_lengths(&b, s.codes.length);
	for (int i = 0; i < 4; i++)
		put_single(&b);
	s.writer = &b;
	add_rows(&s, hidden, w, h);
	put(&b, 0, 7);
	out->size = b.out - out->data;
	return 1;
}
