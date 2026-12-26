/* A lossless picture with the colors 0 and 255 has a bit for each pixel, so a byte stands for
 * two squares. All bytes that are the same as in the row above are copies of these. */
#include "alpha-mask.h"
#include <string.h>
#include "simd.h"
#include "proofs/memory/writer.h"
#include "proofs/memory/finish.h"
#include "proofs/memory/mask.h"

enum {
	LITERALS = 256, LENGTHS = 24, CODES = LITERALS + LENGTHS,
	MOST_COPY = 4096,
	SHORT = 4,                 /* bytes */
	COPY_BITS = 11,            /* the most extra bits of a length */
	LONGEST = 10,              /* the most bits of a code here, and of one for lengths */
	LONGEST_LENGTH = 7,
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
#define WRITER(b) ((b)->most >= 1 && (b)->most <= 1 << 24 && (b)->size <= (b)->most && (b)->count >= 0 && (b)->count < 8 && \
	MASK_CLEAN((b)->bits, (b)->count))
#define ALL_WRITER(b) (object(b, sizeof(Writer)) && object((b)->out, (b)->most) && WRITER(b))
#define WRITES(b) (b)->size, (b)->bits, (b)->count, whole((b)->out)

static void
append_bits(Writer *b, unsigned value, int bits)
PROMISE(
	needs(ALL_WRITER(b) && bits >= 0 && bits <= 32 && MASK_CLEAN(value, bits) && MASK_ROOM(b, bits))
	writes(WRITES(b))
	gives(WRITER(b) && MASK_POS(b) == MASK_AT(b, before) + bits)
)
{
#ifdef WRITER_SAYS
	assert(bits >= 0 && bits <= 32 && !((uint64_t) value >> bits) && "clean mask word");
	assert(b->count >= 0 && b->count < 8 && !(b->bits >> b->count) && "clean mask residue");
	assert(b->size + (b->count + bits) / 8 <= b->most && "mask has room");
#endif
	b->bits |= (uint64_t) value << b->count;
	for (b->count += bits; b->count >= 8; b->count -= 8)
	LOOP(
		writes(WRITES(b))
		keeps(b->count >= 0 && b->count <= 40 && b->size <= b->most && MASK_CLEAN(b->bits, b->count))
		keeps(MASK_ROOM(b, 0) && MASK_POS(b) == MASK_AT(b, entered))
		lessens(b->count)
	)
	{
		/* MASK_BYTES() is enough for all of it, so this is always true. */
		if (b->size < b->most)
			b->out[b->size++] = b->bits;
		b->bits >>= 8;
	}
}

#ifdef CBMC
#include "proofs/memory/append.h"

/* Include the case when the buffer fills before the last byte.
 * Proof: inline append_bits; unwind append_bits.0:5 */
void
mask_appends(Writer *b, unsigned value, int bits)
#define ALL_BITS (before(b->count) + bits)
#define MERGED JOIN_LOW(before(b->bits), before(b->count), value)
#define WANTED (before(b->size) + ALL_BITS / 8)
PROMISE(
	needs(ALL_WRITER(b) && bits >= 0 && bits <= 32)
	writes(b->size, b->count, b->bits, bytes(b->out + b->size, b->most - b->size))
	gives(b->size == (WANTED < b->most ? WANTED : b->most) && b->count == ALL_BITS % 8)
	gives(COMPLETE(b->out + before(b->size), 8 * (b->size - before(b->size)), MERGED))
	gives(b->bits == REMAIN(MERGED, ALL_BITS))
)
#undef WANTED
#undef MERGED
#undef ALL_BITS
{
	append_bits(b, value, bits);
}
#endif

/* ---- Codes ---- */

/* The bits of a code for each symbol, and their number. All tables have room
 * for CODES symbols. */
typedef struct {
	uint8_t length[CODES];
	uint16_t code[CODES];
} Codes;

/* Codes for the symbols which are used, with at most so many bits. There are at least two of them.
 * Proof: z3 */
static void
choose_lengths(const uint32_t *uses, int symbols, int most, uint8_t *length)
PROMISE(
	needs(symbols >= 1 && symbols <= CODES && object(uses, sizeof(*uses) * CODES) && object(length, CODES))
	needs(most >= 1 && most <= LONGEST)
	writes(bytes(length, CODES))
	gives(MASK_CHOSEN(symbols))
)
{
	uint32_t all = 0, sum = 0;
	for (int i = 0; i < symbols; i++)
	COUNTS(i, symbols, all)
		all += uses[i];
	/* Rare symbols count as if they had this many uses. */
	const uint32_t least = (all >> (most - 1)) + 1;
	for (int i = 0; i < symbols; i++)
	COUNTS(i, symbols, sum)
		if (uses[i])
			sum += uses[i] > least ? uses[i] : least;
	/* So many of the longest codes are left. */
	int left = 1 << most;
	for (int i = 0; i < symbols; i++)
	LOOP(writes(i, left, whole(length)) keeps(i >= 0 && i <= symbols && MASK_CHOSEN(i)) lessens(symbols - i))
	{
		const uint64_t n = uses[i] > least ? uses[i] : least;
		int bits = 1;
		while (bits < most && n << bits < sum)
		LOOP(writes(bits) keeps(bits >= 1 && bits <= most) lessens(most - bits))
			bits++;
		length[i] = uses[i] ? bits : 0;
		left -= uses[i] ? 1u << (most - bits) : 0;
	}
	/* Each round makes at least one code shorter, until there are no others. */
	for (int round = 0; left > 0 && round < CODES; round++)
	LOOP(writes(round, left, whole(length)) keeps(round >= 0 && round <= CODES && MASK_CHOSEN(symbols)) lessens(CODES - round))
		for (int i = 0; i < symbols; i++)
		LOOP(writes(i, left, whole(length)) keeps(i >= 0 && i <= symbols && MASK_CHOSEN(symbols)) lessens(symbols - i))
			if (length[i] > 1 && 1 << ((most - length[i]) & 15) <= left) {
				left -= 1 << ((most - length[i]) & 15);
				length[i]--;
			}
}

/* In the loops below: the codes of this symbol so far */
#define MASK_ORDERED(bits, i) whichever(mask_symbol, symbols, \
	length[mask_symbol] && (length[mask_symbol] < (bits) || (length[mask_symbol] == (bits) && mask_symbol < (i))) ? \
	MASK_CLEAN(code[mask_symbol], length[mask_symbol] % 16) : code[mask_symbol] == entered(code[mask_symbol]))

/* The codes of each length follow each other. Their first bit is the lowest
 * one in the file.
 * Proof: z3 */
static void
order_codes(const uint8_t *length, int symbols, uint16_t *code NUMBER_OUTPUT)
PROMISE(
	needs(symbols >= 1 && symbols <= CODES && object(length, CODES) && object(code, 2 * CODES) && MASK_SMALL(length, symbols, LONGEST))
	needs(object(watch, sizeof(*watch)))
	writes(bytes(code, 2 * CODES), *watch)
	gives(watch->width == LONGEST + 1 && NUMBER_VISITED(length, symbols, LONGEST + 1, 0))
	gives(NUMBER_MATCH(code, symbols))
	gives(MASK_CODES(code, length, symbols))
	gives(whichever(mask_symbol, symbols, length[mask_symbol] || code[mask_symbol] == before(code[mask_symbol])))
)
{
	NUMBER_PROOF(
		const uint8_t *const input = length;
		const int total = symbols;
		*watch = (NumberWatch) { .width = 1 };
	)
	unsigned next = 0;
	for (int bits = 1; bits <= LONGEST; bits++, next <<= 1)
	LOOP(
		writes(bits, next, whole(code), *watch)
		keeps(bits >= 1 && bits <= LONGEST + 1 && watch->width == bits && watch->next == next && !watch->index)
		keeps(NUMBER_VISITED(length, symbols, bits, 0) && NUMBER_MATCH(code, symbols))
		keeps(MASK_ORDERED(bits, 0))
		lessens(LONGEST + 1 - bits)
	)
	{
		for (int i = 0; i < symbols; i++)
		LOOP(
			writes(i, next, whole(code), *watch)
			keeps(i >= 0 && i <= symbols && watch->width == bits && watch->next == next && watch->index == i)
			keeps(NUMBER_VISITED(length, symbols, bits, i) && NUMBER_MATCH(code, symbols))
			keeps(MASK_ORDERED(bits, i))
			lessens(symbols - i)
		)
		{
			if (length[i] == bits) {
				unsigned turned = 0;
				for (int k = 0; k < bits; k++)
				LOOP(
					writes(k, turned)
					keeps(k >= 0 && k <= bits && MASK_CLEAN(turned, bits) && turned == (NUMBER_REVERSE(next, bits) >> (bits - k) << (bits - k)))
					lessens(bits - k)
				)
					turned |= (next >> k & 1) << (bits - 1 - k);
				code[i] = turned;
				next++;
			}
			NUMBER_PROOF(
				NUMBER_CHECK(watch->index < total, "the length is inside the original table");
				if (input[watch->index] == watch->width) {
					number_says(watch, watch->index, NUMBER_REVERSE(watch->next, watch->width));
					watch->next++;
				}
				watch->index++;
			)
		}
		NUMBER_PROOF(
			NUMBER_CHECK(watch->index == total, "all symbols visited");
			number_next_row(watch);
		)
	}
}

/* A code for one symbol, which is 0 and takes no bits */
static void
put_single(Writer *b)
PROMISE(needs(ALL_WRITER(b) && MASK_ROOM(b, 4)) writes(WRITES(b)) gives(WRITER(b) && MASK_ADDED(b, 4)))
{
	append_bits(b, 1, 4);
}

/* These read an entry of a table, and tell the proofs what is true for all of
 * them (see "choose" in contracts.h). */

/* Proof: choose */
INLINE int
length_at(const uint8_t *length, int i, int n, int most)
PROMISE(
	needs(object(length, CODES) && n >= 1 && n <= CODES && i >= 0 && i < n && MASK_SMALL(length, n, most))
	needs(choose(mask_symbol, i))
	writes()
	gives(returned == length[i] && returned <= most)
)
{
	(void) n, (void) most;
	return length[i];
}

/* The same for all symbols of the mask
 * Proof: choose */
INLINE int
is_unused(const uint8_t *length, int i)
PROMISE(
	needs(object(length, CODES) && i >= 0 && i < CODES && MASK_GAP(length) && choose(mask_gap, i))
	writes()
	gives(returned == !length[i] && (returned || i < 16 || i >= 240))
)
{
	return !length[i];
}

/* The code of a symbol which has one
 * Proof: choose */
INLINE unsigned
code_at(const uint16_t *code, const uint8_t *length, const uint32_t *uses, int i, int n)
PROMISE(
	needs(object(code, 2 * CODES) && object(length, CODES) && object(uses, sizeof(*uses) * CODES))
	needs(n >= 1 && n <= CODES && i >= 0 && i < n && uses[i])
	needs(whichever(mask_symbol, n, length[mask_symbol] || !uses[mask_symbol]) && MASK_CODES(code, length, n) && choose(mask_symbol, i))
	writes()
	gives(returned == code[i] && MASK_CLEAN(returned, length[i] % 16))
)
{
	(void) length, (void) uses, (void) n;
	return code[i];
}

/* The symbol of a run of lengths, which has a code
 * Proof: choose */
INLINE int
run_at(const uint8_t *symbol, const uint8_t *extra, const uint32_t *uses, int i, int n)
PROMISE(
	needs(object(symbol, CODES) && object(extra, CODES) && object(uses, sizeof(*uses) * CODES))
	needs(n >= 1 && n <= CODES && i >= 0 && i < n && MASK_KNOWN_RUNS(n) && MASK_COUNTED(n, n) && choose(mask_run, i))
	writes()
	gives(returned == symbol[i] && (returned <= LONGEST || (returned == ZEROS && extra[i] < 128)) && uses[returned])
)
{
	(void) extra, (void) uses, (void) n;
	return symbol[i];
}

static const uint8_t length_order[LENGTH_CODES] = { 17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };

/* Write the lengths of the codes: each of them, or a number of zeros. */
static void
put_lengths(Writer *b, const uint8_t *length)
PROMISE(
	needs(ALL_WRITER(b) && object(length, CODES) && MASK_SMALL(length, CODES, LONGEST) && MASK_GAP(length))
	needs(MASK_ROOM(b, 63 + 14 * MASK_RUNS(CODES)))
	writes(WRITES(b))
	gives(WRITER(b) && MASK_ADDED(b, 63 + 14 * MASK_RUNS(CODES)))
)
{
	uint8_t symbol[CODES], extra[CODES];
	int n = 0;
	for (int i = 0; i < CODES;)
	LOOP(
		writes(i, n, whole(symbol), whole(extra))
		keeps(n >= 0 && n <= i && i <= CODES && n <= MASK_RUNS(i) && MASK_KNOWN_RUNS(n))
		lessens(CODES - i)
	)
	{
		int zeros = 0;
		while (i + zeros < CODES && zeros < 138 && is_unused(length, i + zeros))
		LOOP(writes(zeros) keeps(zeros >= 0 && zeros <= 138 && zeros <= CODES - i) lessens(138 - zeros))
			zeros++;
		if (zeros >= 11) {
			symbol[n] = ZEROS;
			extra[n++] = zeros - 11;
			i += zeros;
		}
		else
			symbol[n++] = length_at(length, i++, CODES, LONGEST);
	}
	uint32_t uses[CODES] = { 0 };
	for (int i = 0; i < n; i++)
	LOOP(writes(i, whole(uses)) keeps(i >= 0 && i <= n && MASK_COUNTED(n, i)) lessens(n - i))
		uses[symbol[i]]++;
	uint8_t bits[CODES];
	uint16_t code[CODES];
	choose_lengths(uses, LENGTH_CODES, LONGEST_LENGTH, bits);
	order_codes(bits, LENGTH_CODES, code NUMBER_NOTE);
	int last = LENGTH_CODES - 1;
	while (last > 3 && !bits[length_order[last]])
	LOOP(writes(last) keeps(last >= 3 && last < LENGTH_CODES) lessens(last))
		last--;
	append_bits(b, 0, 1);              /* not a simple code */
	append_bits(b, last - 3, 4);
	for (int i = 0; i <= last; i++)
	LOOP(writes(i, WRITES(b)) keeps(i >= 0 && i <= last + 1 && WRITER(b) && MASK_SPENT(b, 3u * i)) lessens(last + 1 - i))
		append_bits(b, length_at(bits, length_order[i], LENGTH_CODES, LONGEST_LENGTH), 3);
	append_bits(b, 0, 1);              /* a length for each symbol */
	for (int i = 0; i < n; i++)
	LOOP(writes(i, WRITES(b)) keeps(i >= 0 && i <= n && WRITER(b) && MASK_SPENT(b, 14u * i)) lessens(n - i))
	{
		const int s = run_at(symbol, extra, uses, i, n), size = length_at(bits, s, LENGTH_CODES, LONGEST_LENGTH);
		append_bits(b, code_at(code, bits, uses, s, LENGTH_CODES), size % 16);
		if (s == ZEROS)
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
/* Before the second visit, a symbol without a length has no bits either. */
#define SYMBOLS(s, b) (WRITER(b) && MASK_GAP((s)->uses) && MASK_SMALL((s)->codes.length, CODES, LONGEST) && \
	MASK_CODES((s)->codes.code, (s)->codes.length, CODES) && MASK_NO_CODES((s)->codes.code, (s)->codes.length, CODES))
#define ALL_SYMBOLS(s, b) needs(object(s, sizeof(Symbols)) && ALL_WRITER(b) && SYMBOLS(s, b)) \
	writes(VISITS(s, b)) gives(WRITER(b) && MASK_GAP((s)->uses))
#define VISITS(s, b) bytes((s)->uses, sizeof((s)->uses)), WRITES(b)

/* Proof: z3; choose */
static void
add_symbol(Symbols *s, Writer *b, int symbol)
PROMISE(
	ALL_SYMBOLS(s, b)
	needs(symbol >= 0 && symbol < CODES && (symbol < 16 || symbol >= 240) && choose(mask_symbol, symbol))
	needs(MASK_ROOM(b, MASK_COST(LONGEST)))
	gives(MASK_ADDED(b, MASK_COST(LONGEST)))
)
{
	if (!s->counting)
		append_bits(b, s->codes.code[symbol], s->codes.length[symbol] % 16);
	else
		s->uses[symbol]++;
}

/* Copy so many pixels from the row above.
 * Proof: z3 */
static void
copy_above(Symbols *s, Writer *b, int pixels)
PROMISE(
	ALL_SYMBOLS(s, b)
	needs(pixels >= 0 && pixels <= 1 << 28 && MASK_ROOM(b, MASK_COST(MASK_COPIES(pixels))))
	gives(MASK_ADDED(b, MASK_COST(MASK_COPIES(pixels))))
)
{
	MASK_BEGIN(pixels)
	while (pixels > 0)
	LOOP(
		writes(pixels, VISITS(s, b))
		keeps(pixels >= 0 && pixels <= 1 << 28 && SYMBOLS(s, b) && MASK_STEP(pixels, 0))
		lessens(pixels)
	)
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

/* For each of the four rows of squares in a row of macroblocks: the macroblocks where they are
 * different from the row above, 64 in each word */
enum { WIDEST_WORDS = 1 << (14 - 4 - 6) };
typedef struct {
	uint64_t macroblocks[4][WIDEST_WORDS];
} Changes;

/* If there is a row above, it comes first in `rows`. Without it, all of them are different. */
static void
find_changes(const Unseen *rows, int above, int columns, Changes *out)
PROMISE(
	needs(columns >= 1 && columns <= 1 << 10 && (above == 0 || above == 1))
	needs(object(rows, sizeof(Unseen) * (above ? 2 * columns : columns)))
	needs(object(out, sizeof(Changes)))
	writes(*out)
)
{
	const Unseen *const row = above ? rows + columns : rows;
	memset(out, 0, sizeof(*out));
	for (int i = 0; i < columns; i += 4)
	LOOP(writes(i, *out) keeps(i >= 0 && i % 4 == 0 && i <= columns + 3) lessens(columns + 4 - i))
	{
		Unseen here[4] = { 0 }, up[4] = { 0 };
		const Unseen *a = row + i, *b = above ? rows + i : up;
		if (i + 4 > columns) {
			memcpy(here, a, sizeof(Unseen) * (columns & 3));
			a = here;
			if (above)
				memcpy(up, b, sizeof(Unseen) * (columns & 3));
			b = up;
		}
		const vec now = wasm_v128_load(a), last = wasm_u32x4_shr(wasm_i32x4_shl(wasm_v128_load(b), 16), 28);
		const vec changed = wasm_v128_xor(now, wasm_v128_or(wasm_i32x4_shl(now, 4), last)), four = wasm_i32x4_const_splat(15), zero = wasm_i32x4_const_splat(0);
		uint32_t bits = wasm_i32x4_bitmask(wasm_i32x4_ne(wasm_v128_and(changed, four), zero));
		bits |= wasm_i32x4_bitmask(wasm_i32x4_ne(wasm_v128_and(wasm_u32x4_shr(changed, 4), four), zero)) << 4;
		bits |= wasm_i32x4_bitmask(wasm_i32x4_ne(wasm_v128_and(wasm_u32x4_shr(changed, 8), four), zero)) << 8;
		bits |= wasm_i32x4_bitmask(wasm_i32x4_ne(wasm_v128_and(wasm_u32x4_shr(changed, 12), four), zero)) << 12;
		if (!above)
			bits |= 15;
		for (int k = 0; k < 4; k++)
		COUNTS(k, 4, *out)
			out->macroblocks[k][i >> 6 & (WIDEST_WORDS - 1)] |= (uint64_t) (bits >> 4 * k & 15) << (i & 63);
	}
}

#ifdef CBMC
/* A fact for a proof: how much more a longer copy can cost */
INLINE void
longer_copy(int copies, int more)
PROMISE(
	needs(copies >= 0 && copies <= 1 << 28 && more >= 0 && more <= 1 << 14)
	writes()
	gives(MASK_COPIES(copies + more) <= MASK_COPIES(copies) + 10u * more + 10)
	gives(more == 1 || MASK_COPIES(copies + more) <= MASK_COPIES(copies) + 10u * more)
)
{
	(void) copies, (void) more;
}
#endif

/* The visible pixels of two squares, from the two bits for the hidden ones. */
static const uint8_t shown[4] = { 0xff, 0xf0, 0x0f, 0 };

/* The first row of pixels of a row of squares, which begins at this bit. So many bytes before it are the
 * same as above. Returns the number of those behind its last change.
 * Proof: cases COUNTING; no-tables */
static int
add_line(Symbols *s, Writer *b, const Unseen *row, const uint64_t changed[WIDEST_WORDS], int shift, int w, int copies)
PROMISE(
	ALL_SYMBOLS(s, b)
	needs(w >= 1 && w <= 1 << 14 && object(row, sizeof(Unseen) * ((w + 15) >> 4)) && object(changed, 8 * WIDEST_WORDS))
	needs(!s->counting == !COUNTING && shift >= 0 && shift <= 12 && copies >= 0 && copies <= 1 << 27)
	needs(MASK_ROOM(b, MASK_COST(MASK_COPIES(copies) + MASK_LINE((w + 7) / 8))))
	gives(returned >= 0 && returned <= copies + (w + 7) / 8)
	gives(MASK_CARRY(returned) <= MASK_AT(b, before) + MASK_COST(MASK_COPIES(copies) + MASK_LINE((w + 7) / 8)))
)
{
	const int columns = (w + 15) >> 4, bytes = (w + 7) >> 3;
	int done = 0;                /* bytes of this row */
	MASK_BEGIN(copies)
	for (int k = 0; 64 * k < columns; k++)
	LOOP(
		writes(k, done, copies, VISITS(s, b))
		keeps(k >= 0 && k <= WIDEST_WORDS && done >= 0 && done <= bytes && copies >= 0 && copies <= entered(copies))
		keeps((!copies || !done) && SYMBOLS(s, b) && MASK_STEP(copies, 10u * done))
		lessens(WIDEST_WORDS - k)
	)
		for (uint64_t left = changed[k]; left; left &= left - 1)
		LOOP(
			writes(left, done, copies, VISITS(s, b))
			keeps(done >= 0 && done <= bytes && copies >= 0 && copies <= entered(copies))
			keeps((!copies || !done) && SYMBOLS(s, b) && MASK_STEP(copies, 10u * done))
			lessens(left)
		)
		{
			const int i = 64 * k + __builtin_ctzll(left);
			if (i >= columns)
				break;
			/* Between two changes, a short copy takes more space than its bytes. */
			if (copies || 2 * i - done > SHORT) {
				only_proof(longer_copy(copies, 2 * i > done ? 2 * i - done : 0);)
				copy_above(s, b, copies + (2 * i > done ? 2 * i - done : 0));
				copies = 0;
				done = 2 * i;
			}
			for (; done < 2 * i + 2 && done < bytes; done++)
			LOOP(
				writes(done, VISITS(s, b))
				keeps(done >= 0 && done <= bytes && SYMBOLS(s, b) && MASK_STEP(copies, 10u * done))
				lessens(bytes - done)
			)
				add_symbol(s, b, shown[row[done >> 1] >> (shift + 2 * (done & 1)) & 3]);
		}
	only_proof(longer_copy(copies, bytes - done);)
	return copies + bytes - done;
}

/* Proof: no-tables */
static void
add_lines(Symbols *s, Writer *b, const Unseen *unseen, int w, int h)
PROMISE(
	ALL_SYMBOLS(s, b)
	needs(MASK_OF(unseen, w, h) && MASK_ALL(w, h) <= 1 << 30 && MASK_ROOM(b, MASK_COST(MASK_ALL(w, h))))
	gives(MASK_ADDED(b, MASK_COST(MASK_ALL(w, h))))
)
{
	const int columns = (w + 15) >> 4, lines = (h + 15) >> 4, bytes = (w + 7) >> 3;
	int copies = 0;
	Changes changes;
	MASK_BEGIN(0)
	only_proof((void) product(0, MASK_GROUP(w));)
	for (int i = 0; i < lines; i++)
	LOOP(
		writes(i, copies, changes, VISITS(s, b))
		keeps(i >= 0 && i <= lines && copies >= 0 && copies <= i << 15 && SYMBOLS(s, b))
		keeps(PRODUCT(4 * i, MASK_GROUP(w)) <= MASK_ALL(w, h) && MASK_STEP(copies, PRODUCT(4 * i, MASK_GROUP(w))))
		lessens(lines - i)
	)
	{
		const int above = i > 0;
		const Unseen *const rows = unseen + lines_start(i - above, 1 + above, lines, columns);
		(void) product(1 + above, columns);
		find_changes(rows, above, columns, &changes);
		const Unseen *const row = unseen + line_start(i, lines, columns);
		only_proof(inside(4 * i, 4, 4 * lines, MASK_GROUP(w));)
		for (int k = 0; k < 4 && 16 * i + 4 * k < h; k++)
		LOOP(
			writes(k, copies, VISITS(s, b))
			keeps(k >= 0 && k <= 4 && copies >= 0 && copies <= (i << 15) + (k << 13) && SYMBOLS(s, b))
			keeps(MASK_STEP(copies, PRODUCT(4 * i + k, MASK_GROUP(w))) && PRODUCT(4 * i + k, MASK_GROUP(w)) <= PRODUCT(4 * i + 4, MASK_GROUP(w)))
			lessens(4 - k)
		)
		{
			only_proof(
				inside(4 * i + k, 1, 4 * lines, MASK_GROUP(w));
				inside(4 * i + k + 1, 3 - k, 4 * lines, MASK_GROUP(w));
			)
			const int left = h - 16 * i - 4 * k;
			copies = add_line(s, b, row, changes.macroblocks[k], 4 * k, w, copies) + (left < 4 ? left - 1 : 3) * bytes;
		}
	}
	copy_above(s, b, copies);
}

/* Write all of it.
 * Proof: z3 */
static void
write_mask(const Unseen *unseen, int w, int h, Writer *b)
PROMISE(
	needs(ALL_WRITER(b) && MASK_POS(b) == 0)
	needs(MASK_OF(unseen, w, h) && MASK_ALL(w, h) <= 1 << 30 && MASK_ROOM(b, MASK_MOST + MASK_ALL(w, h)))
	writes(WRITES(b))
	gives(WRITER(b))
)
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
	LOOP(writes(i, WRITES(b)) keeps(i >= 0 && i <= 4 && WRITER(b) && MASK_SPENT(b, 4u * i)) lessens(4 - i))
		put_single(b);
	append_bits(b, 1 << 1, 2);         /* 0, and 255 more */
	/* No other change, no color cache, and one set of codes */
	append_bits(b, 0, 3);

	Symbols s = { .counting = 1 };
	add_lines(&s, b, unseen, w, h);
	/* A second row always adds a copy. In one row every byte can be the
	 * same literal, which then takes no bits after the codes. */
	if (h == 1) {
		(void) product(1, (w + 15) >> 4);
		const unsigned first = shown[unseen[0] & 3];
		if (s.uses[first] == ((unsigned) w + 7) / 8) {
			append_bits(b, 1 | 1 << 2 | first << 3, 11);
			FINISH_MASK(b, 0x1111, 16 + 7, 16);  /* four single zeros, then fill the byte */
			return;
		}
	}
	choose_lengths(s.uses, CODES, LONGEST, s.codes.length);
	order_codes(s.codes.length, CODES, s.codes.code NUMBER_NOTE);
	put_lengths(b, s.codes.length);
	for (int i = 0; i < 4; i++)
	LOOP(writes(i, WRITES(b)) keeps(i >= 0 && i <= 4 && WRITER(b) && MASK_SPENT(b, 4u * i)) lessens(4 - i))
		put_single(b);
	s.counting = 0;
	add_lines(&s, b, unseen, w, h);
	FINISH_MASK(b, 0, 7, 0);
}

/* The room for all bits is what buffer_reserve() gets.
 * Proof: products */
INLINE void
mask_fits(int w, int h)
PROMISE(
	needs(VP8L_SIDES(w, h))
	writes()
	gives(MASK_ALL(w, h) <= 1 << 30 && 8u * MASK_BYTES(w, h) == 8 * 160 + MASK_ALL(w, h))
)
{
	(void) w, (void) h;
}

int
mask_write(const Unseen *unseen, int w, int h, Buffer *out)
{
	mask_fits(w, h);
	const uint32_t most = MASK_BYTES(w, h);
	if (!buffer_reserve(out, most))
		return 0;
	Writer b = { .out = out->data + out->size, .most = most };
	write_mask(unseen, w, h, &b);
	out->size += b.size;
	return 1;
}
