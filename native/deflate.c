#include "deflate.h"
#include <stdlib.h>
#include <string.h>
#include "checksums.h"
#include "simd.h"

enum {
	VECTOR = 16,
	LITERALS = 256, STOP = 256,    /* the end of a block */
	/* The last two are never used, but the fixed code has them. */
	SYMBOLS = 288, USED_SYMBOLS = 286, DISTANCES = 30, CODE_LENGTHS = 19,
	SHORTEST = 3, LONGEST = 258,   /* match */
	LIMIT = 15,                    /* for the lengths of codes */
	/* How far back matches can start. The data begins at this place in the
	 * window, so the search never has to check whether it is before the
	 * window. */
	HISTORY = 1 << 15,
	/* The window moves by so much. The tables have the low 16 bits of places
	 * in it, so they stay right. */
	MOVE = 1 << 16,
	WINDOW = HISTORY + MOVE + DEFLATE_ROOM,
	PLACE_BITS = 12,
	/* A block ends when it has so many literals or matches. One match can
	 * need several sequences. */
	LITERAL_ROOM = 65535, SEQUENCES = 1 << 13, MORE_SEQUENCES = DEFLATE_ROOM / LONGEST + 2,
	PACKED = 1 << 14,
	/* What can be written between two looks at the size */
	SPARE = 512,
};

/* A number of literals, and then a copy of what came before */
typedef struct {
	uint16_t literals;
	uint8_t length;                /* minus SHORTEST */
	uint8_t distance;              /* symbol */
	uint32_t more;                 /* the extra bits for the distance, at the top */
} Sequence;

/* How often each symbol is in a block */
typedef struct {
	uint32_t literals[LITERALS], lengths[LITERALS], distances[DISTANCES + 2];
} Uses;

/* About how many bits everything takes, all of them doubled */
typedef struct {
	/* Literals by their distance to one of two values which have short codes.
	 * The last entry is for all others. */
	vec first, second;             /* these values */
	vec by_first, by_second;
	vec lengths;                   /* for matches of 1 to 16 bytes */
	uint8_t distances[16];         /* by the highest bit of the distance - 1 */
} Costs;

struct Deflater {
	uint8_t window[WINDOW + VECTOR];
	/* Where one pixel was seen last, and two of them */
	uint16_t single[1 << PLACE_BITS], couple[1 << PLACE_BITS];
	Costs costs;
	uint8_t gains[1 + VECTOR];     /* of a match with 0 to 16 bytes */
	size_t filled, at;             /* The window up to `at` was searched. */
	size_t row, row_at;            /* bytes in a row, and where this one starts */
	int unit;                      /* bytes in a pixel */
	int begun;
	size_t first_end;              /* of the first row, until it is done */
	/* The next block */
	uint8_t literals[LITERAL_ROOM + VECTOR];
	Sequence list[SEQUENCES + MORE_SEQUENCES];
	size_t literal_count, count, run;   /* literals since the last match */
	size_t counted, listed;        /* what is in `uses` */
	Uses uses;
	/* Compressed data, and the bits that don't fill a byte yet. They are the
	 * highest bits. */
	uint8_t packed[PACKED + SPARE];
	size_t size;
	uint64_t bits;
	unsigned bit_count;
	uint32_t crc, adler;
};

/* ---- Output ---- */

INLINE void
store64(uint8_t *p, uint64_t v)
{
	memcpy(p, &v, 8);
}

/* A code with its bits at the top, and its length in the lowest six bits. This
 * makes it cheap to add one behind others:
 *   bits = bits >> length | code; count += length;
 * What is left from the lengths in the lowest bits never moves up. So at most
 * 58 bits are right at any time. */
#define CODE(value, length) ((uint64_t) (value) << (64 - (length)) | (length))
#define ADD_CODE(bits, count, code) do { \
	const uint64_t code_ = (code); \
	(bits) = (bits) >> (code_ & 63) | code_; \
	(count) += (unsigned) code_; \
} while (0)

/* Write the complete bytes. The others stay at the top. */
#define WRITE_BITS(to, bits, count) do { \
	(count) &= 63; \
	store64(to, (bits) >> (-(count) & 63)); \
	(to) += (count) >> 3; \
	(count) &= 7; \
} while (0)

/* Add 1 to 32 bits. The first one is the lowest. */
static void
put(Deflater *d, uint32_t value, unsigned length)
{
	uint8_t *to = d->packed + d->size;
	ADD_CODE(d->bits, d->bit_count, CODE(value, length));
	WRITE_BITS(to, d->bits, d->bit_count);
	d->size = to - d->packed;
}

static int
spill(Deflater *d, Output *out)
{
	const size_t n = d->size;
	d->crc = crc_of(d->crc, d->packed, n);
	d->size = 0;
	return output_write(out, d->packed, n);
}

/* ---- Codes ---- */

typedef struct {
	uint8_t symbols[SYMBOLS], distances[DISTANCES];
} Lengths;

typedef struct {
	uint64_t literals[LITERALS], lengths[LITERALS], distances[DISTANCES + 2], stop;
} Codes;

/* The symbol for a length minus SHORTEST, and how many extra bits it has */
static int
length_symbol(int x, int *more)
{
	*more = 0;
	if (x < 8)
		return STOP + 1 + x;
	if (x == LONGEST - SHORTEST)
		return USED_SYMBOLS - 1;
	*more = 29 - __builtin_clz(x);
	return STOP + 1 + 4 * *more + (x >> *more);
}

static int
distance_bits(int symbol)
{
	return symbol < 4 ? 0 : symbol / 2 - 1;
}

static void
sort(uint32_t *a, int n)
{
	static const int gaps[] = { 57, 23, 10, 4, 1 };
	for (int g = 0; g < 5; g++)
		for (int gap = gaps[g], i = gap; i < n; i++) {
			const uint32_t x = a[i];
			int j = i;
			for (; j >= gap && a[j - gap] > x; j -= gap)
				a[j] = a[j - gap];
			a[j] = x;
		}
}

/* Find the lengths of the best prefix code. Symbols without a use get none,
 * but at least two of them get one. */
STEP void
make_lengths(const uint32_t *uses, int count, int limit, uint8_t *lengths)
{
	uint32_t key[SYMBOLS + 2], weight[2 * SYMBOLS];
	uint16_t parent[2 * SYMBOLS];
	uint8_t depth[2 * SYMBOLS];
	int of_length[LIMIT + 1] = { 0 }, n = 0;

	memset(lengths, 0, count);
	for (int i = 0; i < count; i++)
		if (uses[i])
			key[n++] = uses[i] << 9 | i;
	for (int i = 0; n < 2; i++)
		if (!uses[i])
			key[n++] = 1 << 9 | i;
	sort(key, n);
	for (int i = 0; i < n; i++)
		weight[i] = key[i] >> 9;
	/* Join the two lightest nodes. The new ones are in order as well. */
	const int root = 2 * n - 2;
	for (int next = n, leaf = 0, node = n; next <= root; next++) {
		uint32_t sum = 0;
		for (int k = 0; k < 2; k++) {
			const int from = leaf < n && (node == next || weight[leaf] <= weight[node]) ? leaf++ : node++;
			sum += weight[from];
			parent[from] = next;
		}
		weight[next] = sum;
	}
	depth[root] = 0;
	for (int i = root - 1; i >= 0; i--) {
		depth[i] = depth[parent[i]] + 1;
		if (i < n)
			of_length[depth[i] > limit ? limit : depth[i]]++;
	}
	/* Codes which were too long took too much space. Shorter ones give some
	 * of theirs. */
	uint32_t space = 0;
	for (int i = 1; i <= limit; i++)
		space += (uint32_t) of_length[i] << (limit - i);
	for (; space > 1u << limit; space--) {
		int i = limit - 1;
		while (!of_length[i])
			i--;
		of_length[limit]--;
		of_length[i]--;
		of_length[i + 1] += 2;
	}
	for (int length = limit, i = 0; length; length--)
		for (int k = of_length[length]; k; k--)
			lengths[key[i++] & 511] = length;
}

/* The bits of each code, in the order of the output */
static void
make_codes(const uint8_t *lengths, int count, uint16_t *codes)
{
	uint32_t next[LIMIT + 2] = { 0 };
	for (int i = 0; i < count; i++)
		next[lengths[i] + 1]++;
	next[1] = 0;
	for (int i = 2; i <= LIMIT; i++)
		next[i] = (next[i] + next[i - 1]) << 1;
	for (int i = 0; i < count; i++) {
		const unsigned length = lengths[i];
		uint32_t x = length ? next[length]++ << (16 - length) : 0;
		x = (x & 0x5555) << 1 | (x >> 1 & 0x5555);
		x = (x & 0x3333) << 2 | (x >> 2 & 0x3333);
		x = (x & 0x0f0f) << 4 | (x >> 4 & 0x0f0f);
		codes[i] = x << 8 | x >> 8;
	}
}

/* Prepare what write_sequences() adds to the output for each literal, length and
 * distance. The extra bits of a length are already in there, but there is
 * still a gap for those of a distance. */
static void
make_entries(Codes *c, const Lengths *l)
{
	uint16_t codes[SYMBOLS];
	make_codes(l->symbols, SYMBOLS, codes);
	for (int i = 0; i < LITERALS; i++)
		c->literals[i] = l->symbols[i] ? CODE(codes[i], l->symbols[i]) : 0;
	c->stop = CODE(codes[STOP], l->symbols[STOP]);
	for (int i = 0; i < LITERALS; i++) {
		int more;
		const int symbol = length_symbol(i, &more), length = l->symbols[symbol];
		c->lengths[i] = length ? CODE(codes[symbol] | (i & ((1 << more) - 1)) << length, length + more) : 0;
	}
	make_codes(l->distances, DISTANCES, codes);
	for (int i = 0; i < DISTANCES; i++) {
		const int length = l->distances[i];
		c->distances[i] = length ? CODE(codes[i], length + distance_bits(i)) : 0;
	}
}

/* The lengths of all codes, as the start of a block has them */
typedef struct {
	uint8_t symbol[SYMBOLS + DISTANCES], extra[SYMBOLS + DISTANCES];
	uint8_t lengths[CODE_LENGTHS];
	int count, symbols, distances, listed;
	uint32_t size;                 /* in bits */
} Header;

static const uint8_t header_order[CODE_LENGTHS] = { 16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15 };

/* Repetitions of a length, and of zeros */
enum { AGAIN = 16, ZERO_RUN = 17, LONG_ZERO_RUN = 18 };

static int
header_bits(int symbol)
{
	return symbol < AGAIN ? 0 : symbol == AGAIN ? 2 : symbol == ZERO_RUN ? 3 : 7;
}

STEP void
make_header(Header *h, const Lengths *l)
{
	uint8_t all[SYMBOLS + DISTANCES];
	uint32_t uses[CODE_LENGTHS] = { 0 };
	h->symbols = USED_SYMBOLS;
	while (h->symbols > STOP + 1 && !l->symbols[h->symbols - 1])
		h->symbols--;
	h->distances = DISTANCES;
	while (h->distances > 1 && !l->distances[h->distances - 1])
		h->distances--;
	memcpy(all, l->symbols, h->symbols);
	memcpy(all + h->symbols, l->distances, h->distances);
	const int n = h->symbols + h->distances;
	h->count = 0;
	for (int i = 0; i < n;) {
		const int length = all[i];
		int same = 1, symbol = length, extra = 0;
		while (i + same < n && all[i + same] == length)
			same++;
		if (!length && same >= 3) {
			same = same < 138 ? same : 138;
			symbol = same < 11 ? ZERO_RUN : LONG_ZERO_RUN;
			extra = same - (same < 11 ? 3 : 11);
		}
		else if (i && all[i - 1] == length && same >= 3) {
			same = same < 6 ? same : 6;
			symbol = AGAIN;
			extra = same - 3;
		}
		else
			same = 1;
		h->symbol[h->count] = symbol;
		h->extra[h->count++] = extra;
		uses[symbol]++;
		i += same;
	}
	make_lengths(uses, CODE_LENGTHS, 7, h->lengths);
	h->listed = CODE_LENGTHS;
	while (h->listed > 4 && !h->lengths[header_order[h->listed - 1]])
		h->listed--;
	h->size = 5 + 5 + 4 + 3 * h->listed;
	for (int i = 0; i < CODE_LENGTHS; i++)
		h->size += uses[i] * (h->lengths[i] + header_bits(i));
}

static void
write_header(Deflater *d, const Header *h)
{
	uint16_t codes[CODE_LENGTHS];
	put(d, (h->symbols - 257) | (h->distances - 1) << 5 | (h->listed - 4) << 10, 14);
	for (int i = 0; i < h->listed; i++)
		put(d, h->lengths[header_order[i]], 3);
	make_codes(h->lengths, CODE_LENGTHS, codes);
	for (int i = 0; i < h->count; i++) {
		const int symbol = h->symbol[i], length = h->lengths[symbol];
		put(d, codes[symbol] | h->extra[i] << length, length + header_bits(symbol));
	}
}

/* ---- Statistics ---- */

/* Count what was found since the last time. */
STEP void
count_uses(Deflater *d)
{
	Uses *const u = &d->uses;
	size_t i = d->counted;
	const size_t end = d->literal_count;
	for (; i + 8 <= end; i += 8) {
		uint64_t x;
		memcpy(&x, d->literals + i, 8);
		u->literals[x & 255]++;
		u->literals[x >> 8 & 255]++;
		u->literals[x >> 16 & 255]++;
		u->literals[x >> 24 & 255]++;
		u->literals[x >> 32 & 255]++;
		u->literals[x >> 40 & 255]++;
		u->literals[x >> 48 & 255]++;
		u->literals[x >> 56]++;
	}
	for (; i < end; i++)
		u->literals[d->literals[i]]++;
	d->counted = end;
	for (i = d->listed; i < d->count; i++) {
		u->lengths[d->list[i].length]++;
		u->distances[d->list[i].distance]++;
	}
	d->listed = d->count;
}

/* 2 * log2(x) for x > 0, rounded */
INLINE int
twice_log(uint32_t x)
{
	const int zeros = __builtin_clz(x);
	return 2 * (31 - zeros) + (x << zeros > 0xb504f333);
}

/* The costs of literals with this distance to a common value, up or down */
static vec
costs_around(const uint32_t *literals, int value, int all, int most)
{
	uint8_t cost[16];
	for (int i = 0; i < 15; i++) {
		const uint32_t n = literals[(value + i) & 255] + literals[(value - i) & 255];
		const int bits = all - twice_log(n + 1) + (i ? 2 : 0);
		cost[i] = bits < 2 ? 2 : bits > most ? most : bits;
	}
	cost[15] = most;
	return wasm_v128_load(cost);
}

/* Estimate how many bits literals and matches take from here on. */
STEP void
set_costs(Deflater *d)
{
	const Uses *const u = &d->uses;
	uint32_t literals = 0, matches = 0, classes[16] = { 0 };
	int first = 0, second = 1;
	for (int i = 0; i < LITERALS; i++) {
		const uint32_t n = u->literals[i];
		literals += n;
		if (n > u->literals[first]) {
			second = first;
			first = i;
		}
		else if (i != first && n > u->literals[second])
			second = i;
	}
	for (int i = 0; i < DISTANCES; i++) {
		matches += u->distances[i];
		classes[i / 2] += u->distances[i];
	}
	Costs *const c = &d->costs;
	const int all = twice_log(literals + matches + 1);
	/* The usual cost of a literal which is not near the common values */
	c->first = wasm_i8x16_splat(first);
	c->second = wasm_i8x16_splat(second);
	c->by_first = costs_around(u->literals, first, all, 18);
	c->by_second = costs_around(u->literals, second, all, 18);
	uint8_t lengths[16];
	for (int i = 0; i < 16; i++) {
		/* Neighbours tell about the ones which are rare by chance. */
		const uint32_t n = i < 2 ? 0 : 2 * u->lengths[i - 2] + u->lengths[i - 1] + (i > 2 ? u->lengths[i - 3] : 0);
		const int bits = all - twice_log(n / 4 + 1);
		lengths[i] = i < 2 ? 255 : bits < 2 ? 2 : bits > 20 ? 20 : bits;
	}
	c->lengths = wasm_v128_load(lengths);
	for (int i = 0; i < 16; i++) {
		const int bits = twice_log(matches + 8) - twice_log(classes[i] + 1);
		c->distances[i] = (bits < 2 ? 2 : bits > 14 ? 14 : bits) + (i > 1 ? 2 * (i - 1) : 0) + 1;
	}
}

/* ---- Blocks ---- */

/* How many bits a block has with these codes, without its start */
static size_t
block_size(const uint32_t *symbols, const uint32_t *distances, const Lengths *l)
{
	size_t size = 0;
	for (int i = 0; i < SYMBOLS; i++)
		size += symbols[i] * (l->symbols[i] + (i > 264 && i < 285 ? (i - 261) / 4 : 0));
	for (int i = 0; i < DISTANCES; i++)
		size += distances[i] * (l->distances[i] + distance_bits(i));
	return size;
}

/* How far write_some() came */
typedef struct {
	size_t literal, sequence;
	size_t run;                    /* literals until the next match */
} Progress;

/* Write literals and matches until the buffer is full, or everything is done. */
STEP void
write_some(Deflater *d, const Codes *c, Progress *p)
{
	uint8_t *to = d->packed + d->size;
	const uint8_t *const full = d->packed + PACKED;
	const uint8_t *from = d->literals + p->literal;
	const Sequence *s = d->list + p->sequence;
	const Sequence *const end = d->list + d->count;
	uint64_t bits = d->bits;
	unsigned count = d->bit_count;
	size_t run = p->run;
	for (;;) {
		for (; run >= 3 && to < full; run -= 3, from += 3) {
			uint32_t x;
			memcpy(&x, from, 4);
			ADD_CODE(bits, count, c->literals[x & 255]);
			ADD_CODE(bits, count, c->literals[x >> 8 & 255]);
			ADD_CODE(bits, count, c->literals[x >> 16 & 255]);
			WRITE_BITS(to, bits, count);
		}
		if (to >= full)
			break;
		for (; run; run--) {
			ADD_CODE(bits, count, c->literals[*from++]);
			WRITE_BITS(to, bits, count);
		}
		if (s == end)
			break;
		ADD_CODE(bits, count, c->lengths[s->length]);
		const uint64_t distance = c->distances[s->distance] | (uint64_t) s->more << 32;
		ADD_CODE(bits, count, distance);
		WRITE_BITS(to, bits, count);
		s++;
		run = s < end ? s->literals : d->run;
	}
	*p = (Progress) { from - d->literals, s - d->list, run };
	d->size = to - d->packed;
	d->bits = bits;
	d->bit_count = count;
}

static int
write_sequences(Deflater *d, const Lengths *l, Output *out)
{
	Codes codes;
	make_entries(&codes, l);
	Progress p = { .run = d->count ? d->list[0].literals : d->run };
	while (write_some(d, &codes, &p), p.sequence < d->count || p.run)
		if (!spill(d, out))
			return 0;
	ADD_CODE(d->bits, d->bit_count, codes.stop);
	uint8_t *to = d->packed + d->size;
	WRITE_BITS(to, d->bits, d->bit_count);
	d->size = to - d->packed;
	return 1;
}

/* The bytes as they are */
static int
write_stored(Deflater *d, Output *out)
{
	if (d->bit_count)
		put(d, 0, 8 - d->bit_count);
	put(d, d->literal_count | ~d->literal_count << 16, 32);
	if (!spill(d, out))
		return 0;
	d->crc = crc_of(d->crc, d->literals, d->literal_count);
	return output_write(out, d->literals, d->literal_count);
}

/* Write everything that was found, in the shortest kind of block. */
static int
write_block(Deflater *d, int last, Output *out)
{
	uint32_t symbols[SYMBOLS];
	Lengths fixed, best;
	Header header;
	count_uses(d);
	memcpy(symbols, d->uses.literals, sizeof(d->uses.literals));
	memset(symbols + LITERALS, 0, sizeof(symbols) - sizeof(d->uses.literals));
	symbols[STOP] = 1;
	for (int i = 0; i < LITERALS; i++) {
		int more;
		symbols[length_symbol(i, &more)] += d->uses.lengths[i];
	}
	for (int i = 0; i < SYMBOLS; i++)
		fixed.symbols[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
	memset(fixed.distances, 5, DISTANCES);
	make_lengths(symbols, USED_SYMBOLS, LIMIT, best.symbols);
	best.symbols[USED_SYMBOLS] = best.symbols[USED_SYMBOLS + 1] = 0;
	make_lengths(d->uses.distances, DISTANCES, LIMIT, best.distances);
	make_header(&header, &best);
	const size_t usual = block_size(symbols, d->uses.distances, &fixed), smallest = header.size + block_size(symbols, d->uses.distances, &best);
	const size_t stored = d->count ? SIZE_MAX : 8 * d->literal_count + 32 + 7;
	int good;
	if (stored < usual && stored < smallest) {
		put(d, last, 3);
		good = write_stored(d, out);
	}
	else if (usual <= smallest) {
		put(d, last | 1 << 1, 3);
		good = write_sequences(d, &fixed, out);
	}
	else {
		put(d, last | 2 << 1, 3);
		write_header(d, &header);
		good = write_sequences(d, &best, out);
	}
	d->literal_count = d->count = d->run = d->counted = d->listed = 0;
	d->uses = (Uses) { 0 };
	return good && (d->size < PACKED / 2 || spill(d, out));
}

/* ---- Search ---- */

INLINE void
take_literals(Deflater *d, size_t from, size_t end)
{
	const uint8_t *in = d->window + from;
	uint8_t *out = d->literals + d->literal_count;
	const size_t n = end - from;
	for (const uint8_t *const stop = in + n; in < stop; in += VECTOR, out += VECTOR)
		wasm_v128_store(out, wasm_v128_load(in));
	d->literal_count += n;
	d->run += n;
}

/* The symbols and extra bits are the same as in the output already. */
INLINE void
take_match(Deflater *d, size_t length, unsigned distance)
{
	const uint32_t x = distance - 1, zeros = __builtin_clz(x | 1), top = x << zeros;
	const Sequence whole = { 0, LONGEST - SHORTEST, x < 2 ? x : 2 * (31 - zeros) + (top >> 30 & 1), x < 2 ? 0 : top << 2 };
	Sequence *to = d->list + d->count;
	*to = whole;
	to->literals = d->run;
	d->run = 0;
	while (length > LONGEST) {
		/* The last one can't have only one or two bytes. */
		const size_t now = length < LONGEST + SHORTEST ? length - SHORTEST : LONGEST;
		to->length = now - SHORTEST;
		length -= now;
		*++to = whole;
	}
	to->length = length - SHORTEST;
	d->count = to + 1 - d->list;
}

INLINE unsigned
place_of(uint64_t bytes, int n)
{
	return (bytes << (64 - 8 * n)) * 0x9e3779b97f4a7c15 >> (64 - PLACE_BITS);
}

/* The distance to a place, of which only the low 16 bits are known */
INLINE unsigned
distance_to(size_t at, unsigned place)
{
	return ((at - place - 1) & (HISTORY - 1)) + 1;
}

/* How many of the next 16 bytes are the same as somewhere before */
INLINE unsigned
same_bytes(vec here, const uint8_t *p)
{
	return __builtin_ctz(~wasm_i8x16_bitmask(wasm_i8x16_eq(here, wasm_v128_load(p))));
}

INLINE size_t
extend(const uint8_t *p, size_t distance, size_t n, size_t most)
{
	for (; n < most; n += VECTOR) {
		const unsigned same = same_bytes(wasm_v128_load(p + n), p + n - distance);
		if (same < VECTOR) {
			n += same;
			break;
		}
	}
	return n < most ? n : most;
}

/* How many bits it saves not to have the next bytes as literals, for matches of
 * 1 to 16 bytes, before the costs of the distance */
INLINE void
set_gains(Deflater *d, vec here)
{
	const Costs *const c = &d->costs;
	const vec last = wasm_i8x16_const_splat(15), zero = wasm_i32x4_const_splat(0);
	const vec a = wasm_i8x16_swizzle(c->by_first, wasm_u8x16_min(wasm_i8x16_abs(wasm_i8x16_sub(here, c->first)), last));
	const vec b = wasm_i8x16_swizzle(c->by_second, wasm_u8x16_min(wasm_i8x16_abs(wasm_i8x16_sub(here, c->second)), last));
	vec sum = wasm_u8x16_min(a, b);
	sum = wasm_u8x16_add_sat(sum, wasm_i8x16_shuffle(zero, sum, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30));
	sum = wasm_u8x16_add_sat(sum, wasm_i8x16_shuffle(zero, sum, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29));
	sum = wasm_u8x16_add_sat(sum, wasm_i8x16_shuffle(zero, sum, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27));
	sum = wasm_u8x16_add_sat(sum, wasm_i8x16_shuffle(zero, sum, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23));
	wasm_v128_store(d->gains + 1, wasm_u8x16_sub_sat(sum, c->lengths));
}

INLINE int
distance_cost(const Deflater *d, unsigned distance)
{
	return d->costs.distances[31 - __builtin_clz((distance - 1) | 1)];
}

/* Find what is a copy of something before. up: the distance to the row above,
 * or `unit` if there is none */
INLINE void
search(Deflater *d, size_t end, unsigned up, const int unit)
{
	uint8_t *const w = d->window;
	const size_t row = d->row;
	const int one = unit > 2 ? unit : 3, two = unit > 2 ? 2 * unit : unit == 2 ? 6 : 5;
	size_t at = d->at, from = at, start = d->row_at;
	const int run_cost = distance_cost(d, unit), up_cost = distance_cost(d, up);
	while (at < end && d->count < SEQUENCES) {
		const uint8_t *const p = w + at;
		const vec here = wasm_v128_load(p);
		const uint64_t key = wasm_i64x2_extract_lane(here, 0);
		uint16_t *const couple = d->couple + place_of(key, two), *const single = d->single + place_of(key, one);
		const unsigned far = distance_to(at, *couple), near = distance_to(at, *single);
		*couple = *single = at;
		const unsigned a = same_bytes(here, p - unit), b = same_bytes(here, p - up);
		const size_t most = end - at;
		size_t length, distance;
		if (a == VECTOR || b == VECTOR) {
			const size_t along = a == VECTOR ? extend(p, unit, VECTOR, most) : a;
			length = b == VECTOR ? extend(p, up, VECTOR, most) : b;
			distance = up;
			if (length <= along) {
				length = along;
				distance = unit;
			}
		}
		else {
			const unsigned e = same_bytes(here, p - far), f = same_bytes(here, p - near);
			set_gains(d, here);
			int gain = d->gains[a] - run_cost;
			length = a;
			distance = unit;
#define BETTER(n, away, cost) do { \
	const int other = d->gains[n] - (cost); \
	const int more = other > gain; \
	gain = more ? other : gain; \
	length = more ? (n) : length; \
	distance = more ? (away) : distance; \
} while (0)
			BETTER(b, up, up_cost);
			BETTER(f, near, distance_cost(d, near));
			BETTER(e, far, distance_cost(d, far));
			if (gain <= 0) {
				at += at == start ? 1 : unit;
				if (at >= start + row)
					start += row;
				continue;
			}
			if (length == VECTOR)
				length = extend(p, distance, VECTOR, most);
		}
		if (length > most)
			length = most;
		if (length < SHORTEST) {
			at = end;
			break;
		}
		take_literals(d, from, at);
		take_match(d, length, distance);
		/* Remember the pixels in the match, unless there are many. */
		if (length > (size_t) unit && length < VECTOR)
			for (size_t i = at + (at == start ? 1 : unit); i < at + length; i += unit) {
				uint64_t bytes;
				memcpy(&bytes, w + i, 8);
				d->couple[place_of(bytes, two)] = d->single[place_of(bytes, one)] = i;
			}
		from = at += length;
		/* Go on with the next pixel. */
		while (at >= start + row)
			start += row;
		if (unit > 1 && at > start) {
			const size_t gone = at - start - 1 + unit - 1;
			at = start + 1 + (unit == 3 ? gone * 43691 >> 17 : gone / unit) * unit;
			if (at >= start + row)
				start += row;
		}
	}
	if (at > end)
		at = end;
	take_literals(d, from, at);
	d->at = at;
	d->row_at = start;
}

/* Find zeros which follow each other. */
STEP void
find_zeros(Deflater *d, size_t end)
{
	const vec zero = wasm_i32x4_const_splat(0);
	enum { LEAST = 5, WORD = 64 };
	const uint8_t *const w = d->window;
	size_t at = d->at, from = at;
	while (at < end && d->count < SEQUENCES) {
		uint64_t zeros = 0;
#define ZEROS_AT(i) ((uint64_t) wasm_i8x16_bitmask(wasm_i8x16_eq(wasm_v128_load(w + at + (i)), zero)) << (i))
		zeros = ZEROS_AT(0) | ZEROS_AT(16) | ZEROS_AT(32) | ZEROS_AT(48);
		uint64_t runs = zeros & zeros >> 1;
		runs = runs & runs >> 2 & zeros >> 4;
		if (!runs) {
			at += WORD - LEAST + 1;
			continue;
		}
		const size_t first = at + __builtin_ctzll(runs);
		if (first + LEAST > end)
			break;
		const size_t length = extend(w + first + 1, 1, LEAST - 1, end - first - 1);
		take_literals(d, from, first + 1);
		take_match(d, length, 1);
		from = at = first + 1 + length;
	}
	if (d->count < SEQUENCES || at > end)
		at = end;
	take_literals(d, from, at);
	d->at = at;
	while (d->row_at + d->row <= at)
		d->row_at += d->row;
}

STEP void search_1(Deflater *d, size_t end, unsigned up) { search(d, end, up, 1); }
STEP void search_2(Deflater *d, size_t end, unsigned up) { search(d, end, up, 2); }
STEP void search_3(Deflater *d, size_t end, unsigned up) { search(d, end, up, 3); }
STEP void search_4(Deflater *d, size_t end, unsigned up) { search(d, end, up, 4); }

static void
search_part(Deflater *d, size_t end, unsigned up)
{
	switch (d->unit) {
	case 1: search_1(d, end, up); break;
	case 2: search_2(d, end, up); break;
	case 3: search_3(d, end, up); break;
	default: search_4(d, end, up);
	}
}

/* ---- Interface ---- */

Deflater *
deflate_new(void)
{
	return malloc(sizeof(Deflater));
}

void
deflate_free(Deflater *d)
{
	free(d);
}

void
deflate_start(Deflater *d, size_t row, int unit, uint32_t crc)
{
	d->filled = d->at = d->row_at = HISTORY;
	d->row = row;
	d->unit = unit;
	d->literal_count = d->count = d->run = d->counted = d->listed = 0;
	d->uses = (Uses) { 0 };
	d->bits = d->bit_count = 0;
	d->crc = crc;
	d->adler = 1;
	d->begun = 0;
	d->first_end = HISTORY + row;
	d->gains[0] = 0;
	/* All places are the start of the data. */
	for (int i = 0; i < 1 << PLACE_BITS; i++)
		d->single[i] = d->couple[i] = HISTORY;
	set_costs(d);
	/* The kind of compression, and a checksum for it */
	d->packed[0] = 0x78;
	d->packed[1] = 0x5e;
	d->size = 2;
}

uint8_t *
deflate_room(Deflater *d, size_t n)
{
	if (d->filled + n > WINDOW) {
		memmove(d->window, d->window + MOVE, d->filled - MOVE);
		d->filled -= MOVE;
		d->at -= MOVE;
		d->row_at -= MOVE;
	}
	return d->window + d->filled;
}

int
deflate_push(Deflater *d, size_t n, enum Effort effort, Output *out)
{
	if (d->literal_count + n > LITERAL_ROOM && !write_block(d, 0, out))
		return 0;
	d->adler = adler_of(d->adler, d->window + d->filled, n);
	d->filled += n;
	const size_t end = d->filled;
	/* The search looks at what is behind the end. */
	wasm_v128_store(d->window + end, wasm_i32x4_const_splat(0));
	if (!d->begun) {
		/* The first pixel has nothing before it. */
		const size_t start = n < 1 + (size_t) d->unit ? n : 1 + (size_t) d->unit;
		take_literals(d, d->at, d->at + start);
		d->at += start;
		if (start == d->row)
			d->row_at += d->row;
		d->begun = 1;
	}
	while (d->at < end) {
		if (d->count >= SEQUENCES && !write_block(d, 0, out))
			return 0;
		if (effort == ZEROS)
			find_zeros(d, end);
		else if (d->at < d->first_end)
			/* The first row has nothing above it. */
			search_part(d, d->first_end < end ? d->first_end : end, d->unit);
		else {
			d->first_end = 0;
			search_part(d, end, d->row <= HISTORY ? d->row : (unsigned) d->unit);
		}
	}
	count_uses(d);
	set_costs(d);
	return 1;
}

int
deflate_end(Deflater *d, Output *out)
{
	if (!write_block(d, 1, out))
		return 0;
	if (d->bit_count)
		put(d, 0, 8 - d->bit_count);
	put(d, __builtin_bswap32(d->adler), 32);
	return spill(d, out);
}

uint32_t
deflate_crc(const Deflater *d)
{
	return d->crc;
}
