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
	uint32_t size, most;
	uint64_t bits;
	int count;
} Writer;
/* What proofs have to know about it, and what changes */
#define WRITER(b) ((b)->most >= 1 && (b)->most <= 1 << 24 && (b)->size <= (b)->most && (b)->count >= 0 && (b)->count < 8)
#define ALL_WRITER(b) (object(b, sizeof(Writer)) && object((b)->out, (b)->most) && WRITER(b))
#define WRITES(b) (b)->size, (b)->bits, (b)->count, whole((b)->out)

static void
append_bits(Writer *b, unsigned value, int bits)
PROMISE(needs(ALL_WRITER(b) && bits >= 0 && bits <= 32) writes(WRITES(b)) gives(WRITER(b)))
{
	b->bits |= (uint64_t) value << b->count;
	for (b->count += bits; b->count >= 8; b->count -= 8)
	LOOP(writes(WRITES(b)) keeps(b->count >= 0 && b->count <= 40 && b->size <= b->most) lessens(b->count))
	{
		/* MASK_BYTES() is enough for all of it. But that is hard to prove, and
		 * the safety of memory relies on it. */
		if (b->size < b->most)
			b->out[b->size++] = b->bits;
		b->bits >>= 8;
	}
}

/* ---- Codes ---- */

/* The bits of a code for each symbol, and their number. All tables have room
 * for CODES symbols. */
typedef struct {
	uint8_t length[CODES];
	uint8_t code[CODES];
} Codes;

/* Codes for the symbols which are used. The three most frequent ones get
 * short codes. The others are rare, and share the rest. */
static void
choose_lengths(const uint32_t *uses, int symbols, uint8_t *length)
PROMISE(
	needs(symbols >= 1 && symbols <= CODES && object(uses, sizeof(*uses) * CODES) && object(length, CODES))
	writes(whole(length))
)
{
	int left = 0;
	for (int i = 0; i < symbols; i++)
	LOOP(writes(i, left, whole(length)) keeps(i >= 0 && i <= symbols && left >= 0 && left <= i) lessens(symbols - i))
	{
		length[i] = 0;
		left += uses[i] != 0;
	}
	int bits = 0;
	for (; bits < 3 && left > 1; bits++, left--)
	LOOP(writes(bits, left, whole(length)) keeps(bits >= 0 && bits <= 3 && left >= 0 && left <= symbols) lessens(3 - bits))
	{
		int most = 0;
		for (int i = 0; i < symbols; i++)
		LOOP(writes(i, most) keeps(i >= 0 && i <= symbols && most >= 0 && most < symbols) lessens(symbols - i))
			if (uses[i] && !length[i] && (!uses[most] || length[most] || uses[i] > uses[most]))
				most = i;
		length[most] = bits + 1;
	}
	/* 2^more codes for the others, or half as many for some of them */
	const int more = left > 1 ? 32 - __builtin_clz(left - 1) : 0;
	int shorter = (1 << more) - left;
	for (int i = 0; i < symbols; i++)
	LOOP(writes(i, shorter, whole(length)) keeps(i >= 0 && i <= symbols && shorter >= -CODES - i && shorter <= CODES) lessens(symbols - i))
		if (uses[i] && !length[i])
			length[i] = bits + more - (shorter-- > 0);
}

/* The codes of each length follow each other. Their first bit is the lowest
 * one in the file. */
static void
number_codes(const uint8_t *length, int symbols, uint8_t *code)
PROMISE(
	needs(symbols >= 1 && symbols <= CODES && object(length, CODES) && object(code, CODES))
	writes(whole(code))
)
{
	unsigned next = 0;
	for (int bits = 1; bits <= LONGEST; bits++, next <<= 1)
	LOOP(writes(bits, next, whole(code)) keeps(bits >= 1 && bits <= LONGEST + 1) lessens(LONGEST + 1 - bits))
		for (int i = 0; i < symbols; i++)
		COUNTS(i, symbols, next, whole(code))
			if (length[i] == bits) {
				unsigned turned = 0;
				for (int k = 0; k < bits; k++)
				COUNTS(k, bits, turned)
					turned |= (next >> k & 1) << (bits - 1 - k);
				code[i] = turned;
				next++;
			}
}

/* A code for one symbol, which is 0 and takes no bits */
static void
put_single(Writer *b)
PROMISE(needs(ALL_WRITER(b)) writes(WRITES(b)) gives(WRITER(b)))
{
	append_bits(b, 1, 4);
}

/* Write the lengths of the codes: each of them, or a number of zeros. */
static void
put_lengths(Writer *b, const uint8_t *length)
PROMISE(needs(ALL_WRITER(b) && object(length, CODES)) writes(WRITES(b)) gives(WRITER(b)))
{
	static const uint8_t order[LENGTH_CODES] = { 17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
	uint8_t symbol[CODES], extra[CODES];
	int n = 0;
	for (int i = 0; i < CODES;)
	LOOP(writes(i, n, whole(symbol), whole(extra)) keeps(n >= 0 && n <= i && i <= CODES) lessens(CODES - i))
	{
		int zeros = 0;
		while (i + zeros < CODES && zeros < 138 && !length[i + zeros])
		LOOP(writes(zeros) keeps(zeros >= 0 && zeros <= 138 && zeros <= CODES - i) lessens(138 - zeros))
			zeros++;
		if (zeros >= 11) {
			symbol[n] = ZEROS;
			extra[n++] = zeros - 11;
			i += zeros;
		}
		else
			symbol[n++] = length[i++];
	}
	uint32_t uses[CODES] = { 0 };
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(uses))
		uses[symbol[i]]++;
	uint8_t bits[CODES], code[CODES];
	choose_lengths(uses, LENGTH_CODES, bits);
	number_codes(bits, LENGTH_CODES, code);
	int last = LENGTH_CODES - 1;
	while (last > 3 && !bits[order[last]])
	LOOP(writes(last) keeps(last >= 3 && last < LENGTH_CODES) lessens(last))
		last--;
	append_bits(b, 0, 1);              /* not a simple code */
	append_bits(b, last - 3, 4);
	for (int i = 0; i <= last; i++)
	LOOP(writes(i, WRITES(b)) keeps(i >= 0 && i <= last + 1 && WRITER(b)) lessens(last + 1 - i))
		append_bits(b, bits[order[i]], 3);
	append_bits(b, 0, 1);              /* a length for each symbol */
	for (int i = 0; i < n; i++)
	LOOP(writes(i, WRITES(b)) keeps(i >= 0 && i <= n && WRITER(b)) lessens(n - i))
	{
		const int s = symbol[i];
		append_bits(b, code[s], bits[s] % 16);
		if (symbol[i] == ZEROS)
			append_bits(b, extra[i], 7);
	}
}

/* ---- Rows ---- */

/* The rows are visited twice: first to count the symbols, and then to write
 * them. */
typedef struct {
	int counting;
	uint32_t uses[CODES];
	Codes codes;
} Symbols;
#define ALL_SYMBOLS(s, b) needs(object(s, sizeof(Symbols)) && ALL_WRITER(b)) \
	writes(VISITS(s, b)) gives(WRITER(b))
#define VISITS(s, b) bytes((s)->uses, sizeof((s)->uses)), WRITES(b)

static void
add_symbol(Symbols *s, Writer *b, int symbol)
PROMISE(ALL_SYMBOLS(s, b) needs(symbol >= 0 && symbol < CODES))
{
	if (!s->counting)
		append_bits(b, s->codes.code[symbol], s->codes.length[symbol] % 16);
	else
		s->uses[symbol]++;
}

/* Copy so many pixels from the row above. */
static void
copy_above(Symbols *s, Writer *b, int pixels)
PROMISE(ALL_SYMBOLS(s, b) needs(pixels >= 0))
{
	while (pixels > 0)
	LOOP(writes(pixels, VISITS(s, b)) keeps(pixels >= 0 && WRITER(b)) lessens(pixels))
	{
		const int n = pixels < MOST_COPY ? pixels : MOST_COPY, value = n - 1;
		/* The two highest bits, and those below them */
		const int extra = value < 4 ? 0 : 30 - __builtin_clz(value);
		add_symbol(s, b, LITERALS + (value < 4 ? value : 2 * extra + (value >> extra)));
		if (!s->counting)
			append_bits(b, value & ((1 << extra) - 1), extra);
		/* The distance is the only one, and takes no bits. */
		pixels -= n;
	}
}

static void
add_lines(Symbols *s, Writer *b, const uint8_t *hidden, int w, int h)
PROMISE(ALL_SYMBOLS(s, b) needs(MASK_OF(hidden, w, h)))
{
	const int columns = (w + 15) >> 4, lines = (h + 15) >> 4, bytes = (w + 7) >> 3;
	int copies = 0;
	for (int i = 0; i < lines; i++)
	LOOP(
		writes(i, copies, VISITS(s, b))
		keeps(i >= 0 && i <= lines && copies >= 0 && copies <= 16 * i && WRITER(b))
		lessens(lines - i)
	)
	{
		const uint8_t *const line = hidden + line_start(i, lines, columns);
		const int rows = h - 16 * i < 16 ? h - 16 * i : 16;
		if (i && !memcmp(line, hidden + line_start(i - 1, lines, columns), columns)) {
			copies += rows;
			continue;
		}
		copy_above(s, b, copies * bytes);
		for (int x = 0; x < bytes; x++)
		LOOP(writes(x, VISITS(s, b)) keeps(x >= 0 && x <= bytes && WRITER(b)) lessens(bytes - x))
			add_symbol(s, b, line[x >> 1] ? 0 : 255);
		copies = rows - 1;
	}
	copy_above(s, b, copies * bytes);
}

/* Write all of it. */
static void
write_mask(const uint8_t *hidden, int w, int h, Writer *b)
PROMISE(needs(ALL_WRITER(b)) needs(MASK_OF(hidden, w, h)) writes(WRITES(b)) gives(WRITER(b)))
{
	append_bits(b, 1, 8);              /* a lossless picture, without a filter */
	/* A palette with two colors, whose green is the alpha */
	append_bits(b, 1, 1);
	append_bits(b, 3, 2);
	append_bits(b, 2 - 1, 8);
	append_bits(b, 0, 1);              /* no color cache */
	append_bits(b, 1 | 1 << 1 | 1 << 2, 3);
	append_bits(b, 0, 8);
	append_bits(b, 255, 8);
	for (int i = 0; i < 4; i++)
	LOOP(writes(i, WRITES(b)) keeps(i >= 0 && i <= 4 && WRITER(b)) lessens(4 - i))
		put_single(b);
	append_bits(b, 1 << 1, 2);         /* 0, and 255 more */
	/* No other change, no color cache, and one set of codes */
	append_bits(b, 0, 3);

	Symbols s = { .counting = 1 };
	add_lines(&s, b, hidden, w, h);
	choose_lengths(s.uses, CODES, s.codes.length);
	number_codes(s.codes.length, CODES, s.codes.code);
	put_lengths(b, s.codes.length);
	for (int i = 0; i < 4; i++)
	LOOP(writes(i, WRITES(b)) keeps(i >= 0 && i <= 4 && WRITER(b)) lessens(4 - i))
		put_single(b);
	s.counting = 0;
	add_lines(&s, b, hidden, w, h);
	append_bits(b, 0, 7);
}

int
mask_write(const uint8_t *hidden, int w, int h, Buffer *out)
{
	const uint32_t most = MASK_BYTES(w, h);
	if (!buffer_reserve(out, most))
		return 0;
	Writer b = { .out = out->data + out->size, .most = most };
	write_mask(hidden, w, h, &b);
	out->size += b.size;
	return 1;
}
