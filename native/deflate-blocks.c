#include "deflate-blocks.h"
#include "checksums.h"

enum {
	STOP = 256,                    /* the end of a block */
	/* The last two are never used, but the fixed code has them. */
	SYMBOLS = 288, USED_SYMBOLS = 286, CODE_LENGTHS = 19,
	LIMIT = 15,                    /* for the lengths of codes */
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

void
put_bits(Bits *b, uint32_t value, unsigned length)
{
	uint8_t *to = b->packed + b->size;
	ADD_CODE(b->bits, b->count, CODE(value, length));
	WRITE_BITS(to, b->bits, b->count);
	b->size = to - b->packed;
}

int
flush_bits(Bits *b)
{
	const size_t n = b->size;
	b->crc = crc_of(b->crc, b->packed, n);
	b->size = 0;
	return output_write(b->to, b->packed, n);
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

enum { COUNT_SHIFT = 9, FEW = 48 };

/* Sort numbers of uses, which have the symbol in their lowest bits. These are in order
 * already. */
static void
sort(uint32_t *a, int n)
{
	uint32_t other[SYMBOLS + 2], most = 0;
	if (n < FEW) {
		for (int i = 1; i < n; i++) {
			const uint32_t x = a[i];
			int j = i;
			for (; j && a[j - 1] > x; j--)
				a[j] = a[j - 1];
			a[j] = x;
		}
		return;
	}
	for (int i = 0; i < n; i++)
		most |= a[i];
	for (int shift = COUNT_SHIFT; most >> shift; shift += 8) {
		uint16_t start[256] = { 0 };
		for (int i = 0; i < n; i++)
			start[a[i] >> shift & 255]++;
		for (int i = 0, sum = 0; i < 256; i++) {
			const int here = start[i];
			start[i] = sum;
			sum += here;
		}
		for (int i = 0; i < n; i++)
			other[start[a[i] >> shift & 255]++] = a[i];
		memcpy(a, other, n * sizeof(*a));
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
			key[n++] = uses[i] << COUNT_SHIFT | i;
	for (int i = 0; n < 2; i++)
		if (!uses[i])
			key[n++] = 1 << COUNT_SHIFT | i;
	sort(key, n);
	for (int i = 0; i < n; i++)
		weight[i] = key[i] >> COUNT_SHIFT;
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
			lengths[key[i++] & ((1 << COUNT_SHIFT) - 1)] = length;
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
write_header(Bits *b, const Header *h)
{
	uint16_t codes[CODE_LENGTHS];
	put_bits(b, (h->symbols - 257) | (h->distances - 1) << 5 | (h->listed - 4) << 10, 14);
	for (int i = 0; i < h->listed; i++)
		put_bits(b, h->lengths[header_order[i]], 3);
	make_codes(h->lengths, CODE_LENGTHS, codes);
	for (int i = 0; i < h->count; i++) {
		const int symbol = h->symbol[i], length = h->lengths[symbol];
		put_bits(b, codes[symbol] | h->extra[i] << length, length + header_bits(symbol));
	}
}

/* ---- Statistics ---- */

void
clear_block(Block *b)
{
	b->literal_count = b->count = b->run = b->counted = b->listed = 0;
	b->sampled = 0;
	b->uses = (Uses) { 0 };
}

INLINE void
count_literals(uint32_t *uses, const uint8_t *p, uint32_t weight)
{
	uint64_t x;
	memcpy(&x, p, 8);
	uses[x & 255] += weight;
	uses[x >> 8 & 255] += weight;
	uses[x >> 16 & 255] += weight;
	uses[x >> 24 & 255] += weight;
	uses[x >> 32 & 255] += weight;
	uses[x >> 40 & 255] += weight;
	uses[x >> 48 & 255] += weight;
	uses[x >> 56] += weight;
}

enum { MANY = 4096, SAMPLE = 4 };

/* How many groups of eight bytes there are for each one that counts */
static int
step_for(size_t n, int most)
{
	return n < MANY ? 1 : most;
}

void
count_bytes(uint32_t *uses, const uint8_t *p, size_t n, int most)
{
	const size_t step = step_for(n, most), group = 8 * step;
	for (; n >= group; n -= group, p += group)
		count_literals(uses, p, step);
	for (; n; n--)
		uses[*p++]++;
}

void
count_uses(Block *b)
{
	Uses *const u = &b->uses;
	const size_t n = b->literal_count - b->counted;
	count_bytes(u->literals, b->literals + b->counted, n, SAMPLE);
	b->sampled |= step_for(n, SAMPLE) > 1;
	b->counted = b->literal_count;
	for (size_t i = b->listed; i < b->count; i++) {
		u->lengths[b->list[i].length]++;
		u->distances[b->list[i].distance]++;
	}
	b->listed = b->count;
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

/* Most literals in photos are small differences. The code of two such literals, for each
 * pair of them: the bits of both at the top, and the sum of their lengths below. */
enum { NEAR = 32, PAIRS = 4 * NEAR * NEAR, LONG_RUN = 32 };

/* So many bits can follow after up to seven others. See CODE. */
enum { MOST_BITS = 58 - 7 };

STEP void
make_pairs(uint64_t *pairs, const uint64_t *literals)
{
	uint64_t codes[2 * NEAR], lengths[2 * NEAR];
	for (int i = 0; i < 2 * NEAR; i++) {
		const uint64_t code = literals[(i - NEAR) & 255];
		codes[i] = code & ~(uint64_t) 63;
		lengths[i] = code & 63;
	}
	for (int second = 0; second < 2 * NEAR; second++, pairs += 2 * NEAR) {
		const uint64_t code = codes[second] | lengths[second];
		for (int first = 0; first < 2 * NEAR; first++)
			pairs[first] = (codes[first] >> lengths[second] | code) + lengths[first];
	}
}

/* How far write_some() came */
typedef struct {
	size_t literal, sequence;
	size_t run;                    /* literals until the next match */
} Progress;

/* Write four literals. Their codes are joined first, so only one step of four depends
 * on what came before. */
INLINE uint8_t *
write_four(uint8_t *to, const uint8_t *from, const uint64_t *literals, uint64_t *bits, unsigned *count)
{
	uint32_t x;
	memcpy(&x, from, 4);
	const uint64_t code1 = literals[x & 255], code2 = literals[x >> 8 & 255], code3 = literals[x >> 16 & 255], code4 = literals[x >> 24];
	const unsigned length = (unsigned) (code1 + code2) + (unsigned) (code3 + code4);
	if (length <= MOST_BITS) {
		uint64_t all = code1 >> (code2 & 63) | code2;
		all = all >> (code3 & 63) | code3;
		all = all >> (code4 & 63) | code4;
		*bits = *bits >> length | all;
		*count += length;
		WRITE_BITS(to, *bits, *count);
	}
	else
		for (int i = 0; i < 4; i++) {
			ADD_CODE(*bits, *count, literals[from[i]]);
			WRITE_BITS(to, *bits, *count);
		}
	return to;
}

/* Write groups of eight literals until fewer are left or the buffer is full. Returns how
 * many it wrote. */
STEP size_t
write_pairs(const uint8_t *from, size_t n, const Codes *c, const uint64_t *pairs, Bits *o)
{
	const vec middle = SPLAT8(NEAR), outside = SPLAT8((int8_t) ~(2 * NEAR - 1)), low = SPLAT16(255);
	const uint8_t *const start = from, *const last = from + n - 8, *const full = o->packed + PACKED;
	uint8_t *to = o->packed + o->size;
	uint64_t bits = o->bits;
	unsigned count = o->count;
	for (; from <= last && to < full; from += 8) {
		const vec v = wasm_i8x16_add(wasm_v128_load64_zero(from), middle);
		if (!wasm_i64x2_extract_lane(v & outside, 0)) {
			/* The second one of a pair selects 64 entries, and the first one an entry of 8 bytes. */
			const uint64_t at = wasm_i64x2_extract_lane(wasm_i16x8_shl(v & low, 3) | wasm_i16x8_shl(wasm_v128_andnot(v, low), 1), 0);
#define PAIR(i) *(const uint64_t *) ((const uint8_t *) pairs + (at >> 16 * (i) & 0xffff))
			const uint64_t code1 = PAIR(0), code2 = PAIR(1), code3 = PAIR(2), code4 = PAIR(3);
#undef PAIR
			const unsigned length1 = (unsigned) (code1 + code2), length2 = (unsigned) (code3 + code4);
			if (length1 + length2 <= MOST_BITS) {
				const uint64_t first = code1 >> (code2 & 63) | code2, second = code3 >> (code4 & 63) | code4;
				bits = bits >> (length1 + length2) | first >> length2 | second;
				count += length1 + length2;
				WRITE_BITS(to, bits, count);
				continue;
			}
		}
		to = write_four(to, from, c->literals, &bits, &count);
		to = write_four(to, from + 4, c->literals, &bits, &count);
	}
	o->size = to - o->packed;
	o->bits = bits;
	o->count = count;
	return from - start;
}

/* Write literals and matches until the buffer is full, or everything is done. */
STEP void
write_some(const Block *b, const Codes *c, const uint64_t *pairs, Progress *p, Bits *o)
{
	uint8_t *to = o->packed + o->size;
	const uint8_t *const full = o->packed + PACKED;
	const uint8_t *from = b->literals + p->literal;
	const Sequence *s = b->list + p->sequence;
	const Sequence *const end = b->list + b->count;
	uint64_t bits = o->bits;
	unsigned count = o->count;
	size_t run = p->run;
	for (;;) {
		if (pairs && run >= LONG_RUN) {
			o->size = to - o->packed;
			o->bits = bits;
			o->count = count;
			const size_t n = write_pairs(from, run, c, pairs, o);
			to = o->packed + o->size;
			bits = o->bits;
			count = o->count;
			from += n;
			run -= n;
		}
		for (; run >= 4 && to < full; run -= 4, from += 4)
			to = write_four(to, from, c->literals, &bits, &count);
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
		run = s < end ? s->literals : b->run;
	}
	*p = (Progress) { from - b->literals, s - b->list, run };
	o->size = to - o->packed;
	o->bits = bits;
	o->count = count;
}

static int
write_sequences(const Block *b, const Lengths *l, Bits *to)
{
	Codes codes;
	make_entries(&codes, l);
	uint64_t pairs[PAIRS];
	uint32_t near = 0, all = 0;
	for (int i = 0; i < LITERALS; i++) {
		all += b->uses.literals[i];
		near += i < NEAR || i >= LITERALS - NEAR ? b->uses.literals[i] : 0;
	}
	const int many = b->literal_count > 4 * PAIRS && all - near < all / 8;
	if (many)
		make_pairs(pairs, codes.literals);
	Progress p = { .run = b->count ? b->list[0].literals : b->run };
	while (write_some(b, &codes, many ? pairs : NULL, &p, to), p.sequence < b->count || p.run)
		if (!flush_bits(to))
			return 0;
	put_bits(to, codes.stop >> (64 - (codes.stop & 63)), codes.stop & 63);
	return 1;
}

/* The bytes as they are, in blocks with up to so many of them */
enum { MOST_STORED = 65535 };

static int
write_stored(const uint8_t *from, size_t n, int last, Bits *to)
{
	for (size_t part; ; from += part, n -= part) {
		part = n < MOST_STORED ? n : MOST_STORED;
		put_bits(to, last && part == n, 3);
		if (to->count)
			put_bits(to, 0, 8 - to->count);
		put_bits(to, part | ~(uint32_t) part << 16, 32);
		if (!flush_bits(to))
			return 0;
		to->crc = crc_of(to->crc, from, part);
		if (!output_write(to->to, from, part))
			return 0;
		if (part == n)
			return 1;
	}
}

int
write_block(Block *b, const uint8_t *from, size_t n, int last, Bits *to)
{
	uint32_t symbols[SYMBOLS];
	Lengths fixed, best;
	Header header;
	count_uses(b);
	/* Those which were not among the counted ones may exist as well. */
	for (int i = 0; i < LITERALS; i++)
		symbols[i] = b->uses.literals[i] + (b->sampled && !b->uses.literals[i]);
	memset(symbols + LITERALS, 0, sizeof(symbols) - LITERALS * sizeof(*symbols));
	symbols[STOP] = 1;
	for (int i = 0; i < LITERALS; i++) {
		int more;
		symbols[length_symbol(i, &more)] += b->uses.lengths[i];
	}
	for (int i = 0; i < SYMBOLS; i++)
		fixed.symbols[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
	memset(fixed.distances, 5, DISTANCES);
	make_lengths(symbols, USED_SYMBOLS, LIMIT, best.symbols);
	best.symbols[USED_SYMBOLS] = best.symbols[USED_SYMBOLS + 1] = 0;
	make_lengths(b->uses.distances, DISTANCES, LIMIT, best.distances);
	make_header(&header, &best);
	const size_t usual = block_size(symbols, b->uses.distances, &fixed), smallest = header.size + block_size(symbols, b->uses.distances, &best);
	const size_t stored = from ? 8 * n + (n / MOST_STORED + 1) * (3 + 7 + 32) : SIZE_MAX;
	int good;
	if (stored < usual && stored < smallest)
		good = write_stored(from, n, last, to);
	else if (usual <= smallest) {
		put_bits(to, last | 1 << 1, 3);
		good = write_sequences(b, &fixed, to);
	}
	else {
		put_bits(to, last | 2 << 1, 3);
		write_header(to, &header);
		good = write_sequences(b, &best, to);
	}
	return good && (to->size < PACKED / 2 || flush_bits(to));
}
