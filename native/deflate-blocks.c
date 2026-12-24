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

STEP void
count_all(uint32_t *uses, const uint8_t *p, size_t n)
{
	for (; n >= 8; n -= 8, p += 8)
		count_literals(uses, p, 1);
	for (; n; n--)
		uses[*p++]++;
}

enum { SAMPLE = 4 };

STEP void
count_some(uint32_t *uses, const uint8_t *p, size_t n)
{
	for (; n >= 8 * SAMPLE; n -= 8 * SAMPLE, p += 8 * SAMPLE)
		count_literals(uses, p, SAMPLE);
	for (; n; n--)
		uses[*p++]++;
}

void
count_uses(Block *b, int all)
{
	Uses *const u = &b->uses;
	const size_t n = b->literal_count - b->counted;
	(all ? count_all : count_some)(u->literals, b->literals + b->counted, n);
	b->sampled |= !all;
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

/* How far write_some() came */
typedef struct {
	size_t literal, sequence;
	size_t run;                    /* literals until the next match */
} Progress;

/* Write literals and matches until the buffer is full, or everything is done. */
STEP void
write_some(const Block *b, const Codes *c, Progress *p, Bits *o)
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
	Progress p = { .run = b->count ? b->list[0].literals : b->run };
	while (write_some(b, &codes, &p, to), p.sequence < b->count || p.run)
		if (!flush_bits(to))
			return 0;
	put_bits(to, codes.stop >> (64 - (codes.stop & 63)), codes.stop & 63);
	return 1;
}

/* The bytes as they are */
static int
write_stored(const Block *b, Bits *to)
{
	if (to->count)
		put_bits(to, 0, 8 - to->count);
	put_bits(to, b->literal_count | ~b->literal_count << 16, 32);
	if (!flush_bits(to))
		return 0;
	to->crc = crc_of(to->crc, b->literals, b->literal_count);
	return output_write(to->to, b->literals, b->literal_count);
}

int
write_block(Block *b, int last, Bits *to)
{
	uint32_t symbols[SYMBOLS];
	Lengths fixed, best;
	Header header;
	count_uses(b, 1);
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
	const size_t stored = b->count ? SIZE_MAX : 8 * b->literal_count + 32 + 7;
	int good;
	if (stored < usual && stored < smallest) {
		put_bits(to, last, 3);
		good = write_stored(b, to);
	}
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
