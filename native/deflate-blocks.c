#include "deflate-blocks.h"
#include "checksums.h"
#include "proofs/memory/writer.h"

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

/* Add this one, and write what is complete. Eight bytes have to be free. */
INLINE uint8_t *
append_code(uint8_t *to, uint64_t code, uint64_t *bits, unsigned *count)
PROMISE(
	needs(object(to, 8) && object(bits, 8) && object(count, 4))
	writes(whole(to), *bits, *count)
	gives(within(to, returned, to + 7) && *count <= 7)
)
{
	ADD_CODE(*bits, *count, code);
	WRITE_BITS(to, *bits, *count);
	return to;
}

void
add_bits(Bits *b, uint32_t value, unsigned length)
{
	uint8_t *to = b->packed + b->size;
	/* CODE() can't have a length of 0. */
	b->bits = b->bits >> length | (uint64_t) value << (32 - length) << 32;
	b->count += length;
	WRITE_BITS(to, b->bits, b->count);
	b->size = to - b->packed;
}

#ifdef CBMC
#include "proofs/memory/append.h"

/* The function bodies are checked here too. Keep the ordinary promises
 * small for callers which need only the bounds on memory.
 * Proof: inline add_bits; z3 */
void
deflate_adds(Bits *b, uint32_t value, unsigned length)
#define ALL_BITS (before(b->count) + length)
#define MERGED JOIN_LOW(TOP_BITS(before(b->bits), before(b->count)), before(b->count), BOTTOM(value, length))
PROMISE(
	needs(object(b, sizeof(Bits)) && BITS(b, PACKED + SPARE - 8) && length <= 32)
	writes(b->size, b->count, b->bits, bytes(b->packed + b->size, 8))
	gives(b->size == before(b->size) + ALL_BITS / 8 && b->count == ALL_BITS % 8)
	gives(COMPLETE(b->packed + before(b->size), ALL_BITS, MERGED))
	gives(TOP_BITS(b->bits, b->count) == REMAIN(MERGED, ALL_BITS))
)
#undef ALL_BITS
#undef MERGED
{
	add_bits(b, value, length);
}

/* Codes are clean between the length and the high bits. The low six
 * bits of count also suffice just after ADD_CODE, before WRITE_BITS.
 * Proof: inline append_code */
uint8_t *
deflate_appends(uint8_t *to, uint64_t code, uint64_t *bits, unsigned *count)
#define WIDTH (code & 63)
#define HELD (before(*count) & 63)
#define ALL_BITS (HELD + WIDTH)
#define MERGED JOIN_LOW(TOP_BITS(before(*bits), HELD), HELD, TOP_BITS(code, WIDTH))
#define FITS (ALL_BITS <= 58 && !(code & ((~0ull >> WIDTH) & ~63ull)))
PROMISE(
	needs(object(to, 8) && object(bits, 8) && object(count, 4))
	writes(bytes(to, 8), *bits, *count)
	gives(returned == to + (ALL_BITS & 63) / 8 && *count == ALL_BITS % 8)
	gives(!FITS || COMPLETE(to, ALL_BITS, MERGED))
	gives(!FITS || TOP_BITS(*bits, *count) == REMAIN(MERGED, ALL_BITS))
)
#undef WIDTH
#undef HELD
#undef ALL_BITS
#undef MERGED
#undef FITS
{
	return append_code(to, code, bits, count);
}
#endif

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
	uint64_t literals[LITERALS], lengths[LITERALS], distances[DISTANCES + 2];
	uint32_t stop, stop_length;
} Codes;

/* The symbol for a length minus SHORTEST, and how many extra bits it has */
static int
length_symbol(int x, int *more)
PROMISE(
	needs(x >= 0 && x < LITERALS && object(more, sizeof(int)))
	writes(*more)
	gives(returned > STOP && returned < USED_SYMBOLS && *more >= 0 && *more <= 5)
)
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

/* Tables have more places than there can be symbols. So an index from another table stays
 * inside, whatever that one contains. */
enum { COUNT_SHIFT = 9, FEW = 48, PLACES = 512, NODES = 2 * PLACES };

static void
sort_few(uint32_t *a, int n)
PROMISE(needs(n >= 0 && n < FEW && object(a, 4 * n)) writes(whole(a)))
{
	for (int i = 1; i < n; i++) COUNTS(i, n > 1 ? n : 1, whole(a)) {
		const uint32_t x = a[i];
		int j = i;
		for (; j && a[j - 1] > x; j--)
		LOOP(writes(j, whole(a)) keeps(j >= 0 && j <= i) lessens(j))
			a[j] = a[j - 1];
		a[j] = x;
	}
}

/* Sort by eight of the bits. Numbers that have the same ones stay in their order. */
static void
sort_byte(uint32_t *a, int n, int shift)
PROMISE(needs(n >= 0 && n <= PLACES && shift >= 0 && shift < 32 && object(a, 4 * n)) writes(whole(a)))
{
	uint32_t other[PLACES];
	uint16_t start[256] = { 0 };
	for (int i = 0; i < n; i++) COUNTS(i, n, whole(start))
		start[a[i] >> shift & 255]++;
	uint32_t sum = 0;
	for (int i = 0; i < 256; i++) COUNTS(i, 256, sum, whole(start)) {
		const uint32_t here = start[i];
		start[i] = sum;
		sum += here;
	}
	for (int i = 0; i < n; i++) COUNTS(i, n, whole(start), whole(other))
		other[start[a[i] >> shift & 255]++ % PLACES] = a[i];
	memcpy(a, other, n * sizeof(*a));
}

/* Sort numbers of uses, which have the symbol in their lowest bits. These are in order
 * already. */
static void
sort_uses(uint32_t *a, int n)
PROMISE(needs(n >= 0 && n <= PLACES && object(a, 4 * n)) writes(whole(a)))
{
	if (n < FEW) {
		sort_few(a, n);
		return;
	}
	uint32_t most = 0;
	for (int i = 0; i < n; i++) COUNTS(i, n, most)
		most |= a[i];
	for (int shift = COUNT_SHIFT; shift < 32 && most >> shift; shift += 8)
	LOOP(writes(shift, whole(a)) keeps(shift >= COUNT_SHIFT && shift < 40) lessens(40 - shift))
		sort_byte(a, n, shift);
}

/* Find the lengths of the best prefix code. Symbols without a use get none,
 * but at least two of them get one. */
STEP void
code_lengths(const uint32_t *uses, int count, int limit, uint8_t *lengths)
PROMISE(
	needs(count >= 2 && count <= SYMBOLS && limit >= 2 && limit <= LIMIT && object(uses, 4 * count) && object(lengths, count))
	writes(bytes(lengths, count))
)
{
	uint32_t key[SYMBOLS + 2], weight[NODES];
	uint16_t parent[NODES];
	uint8_t depth[NODES];
	uint32_t of_length[LIMIT + 1] = { 0 };
	int n = 0;

	memset(lengths, 0, count);
	for (int i = 0; i < count; i++)
	LOOP(writes(i, n, whole(key)) keeps(i >= 0 && i <= count && n >= 0 && n <= i) lessens(count - i))
		if (uses[i])
			key[n++] = uses[i] << COUNT_SHIFT | i;
	if (!n)
		key[n++] = 1 << COUNT_SHIFT;
	if (n == 1) {
		/* Any other symbol */
		const int used = key[0] % (1 << COUNT_SHIFT);
		key[n++] = 1 << COUNT_SHIFT | !used;
	}
	sort_uses(key, n);
	for (int i = 0; i < n; i++) COUNTS(i, n, whole(weight))
		weight[i] = key[i] >> COUNT_SHIFT;
	/* Join the two lightest nodes. The new ones are in order as well. */
	const int root = 2 * n - 2;
	int leaf = 0, node = n;
	for (int next = n; next <= root; next++)
	LOOP(
		writes(next, leaf, node, whole(weight), whole(parent))
		keeps(next >= n && next <= root + 1 && leaf >= 0 && leaf <= n && node >= n && node <= next && leaf + node == 2 * next - n)
		lessens(root + 1 - next)
	) {
#define LIGHTEST (leaf < n && (node == next || weight[leaf] <= weight[node]) ? leaf++ : node++)
		const int a = LIGHTEST, b = LIGHTEST;
#undef LIGHTEST
		parent[a] = parent[b] = next;
		weight[next] = weight[a] + weight[b];
	}
	depth[root] = 0;
	for (int i = root - 1; i >= 0; i--)
	LOOP(writes(i, whole(depth), whole(of_length)) keeps(i >= -1 && i < root) lessens(i + 1)) {
		depth[i] = depth[parent[i] % NODES] + 1;
		if (i < n)
			of_length[depth[i] > limit ? limit : depth[i]]++;
	}
	/* Codes which were too long took too much space. Shorter ones give some
	 * of theirs. */
	uint32_t space = 0;
	for (int i = 1; i <= limit; i++) COUNTS(i, limit + 1, space)
		space += of_length[i] << (limit - i);
	for (; space > 1u << limit; space--)
	LOOP(writes(space, whole(of_length)) keeps(space <= entered(space)) lessens(space)) {
		int i = limit - 1;
		while (i > 1 && !of_length[i])
		LOOP(writes(i) keeps(i >= 1 && i < limit) lessens(i))
			i--;
		of_length[limit]--;
		of_length[i]--;
		of_length[i + 1] += 2;
	}
	int length = limit;
	for (int i = 0; i < n && length; i++)
	LOOP(writes(i, length, whole(of_length), bytes(lengths, count)) keeps(i >= 0 && i <= n && length >= 0 && length <= limit) lessens(n - i)) {
		while (length && !of_length[length])
		LOOP(writes(length) keeps(length >= 0 && length <= limit) lessens(length))
			length--;
		const int symbol = key[i] % (1 << COUNT_SHIFT);
		if (symbol < count)
			lengths[symbol] = length;
		of_length[length]--;
	}
}

/* The bits of each code, in the order of the output */
static void
codes_from(const uint8_t *lengths, int count, uint16_t *codes NUMBER_OUTPUT)
PROMISE(
	needs(count >= 0 && count <= SYMBOLS && object(lengths, count) && object(codes, 2 * count))
	needs(object(watch, sizeof(*watch)))
	writes(whole(codes), *watch)
	gives(watch->index == count && watch->at == count && watch->width == LIMIT + 1)
	gives(NUMBER_DEFLATE(lengths, count))
)
{
	NUMBER_PROOF(
		const uint8_t *const input = lengths;
		const int total = count;
		uint32_t histogram[16] = { 0 }, reference[16] = { 0 };
		*watch = (NumberWatch) { .width = 2 };
	)
	uint32_t next[LIMIT + 2] = { 0 };
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, whole(next), whole(histogram), watch->at)
		keeps(i >= 0 && i <= count && watch->at == i && next[0] == 0)
		keeps(every(r, 16, next[r + 1] == histogram[r]))
		lessens(count - i)
	)
	{
		next[lengths[i] % (LIMIT + 1) + 1]++;
		NUMBER_PROOF(
			NUMBER_CHECK(watch->at < total, "the histogram reads an input length");
			histogram[input[watch->at++] & 15]++;
		)
	}
	next[1] = 0;
	for (int i = 2; i <= LIMIT; i++)
	LOOP(
		writes(i, whole(next), whole(reference), watch->width)
		keeps(i >= 2 && i <= LIMIT + 1 && watch->width == i)
		keeps(every(r, 16, next[r] == (r < i ? reference[r] : histogram[r - 1])))
		lessens(LIMIT + 1 - i)
	)
	{
		next[i] = (next[i] + next[i - 1]) << 1;
		NUMBER_PROOF(
			const int width = watch->width++;
			reference[width] = 2 * (reference[width - 1] + histogram[width - 1]);
		)
	}
	NUMBER_PROOF(
		if (writer_symbol >= 0 && writer_symbol < total)
			watch->first = reference[NUMBER_LENGTH(input)];
	)
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, whole(next), whole(codes), whole(reference), watch->index, watch->seen, watch->word, watch->earlier)
		keeps(i >= 0 && i <= count && watch->index == i)
		keeps(every(r, 16, next[r] == reference[r]))
		keeps(NUMBER_DEFLATE(lengths, i))
		keeps(whichever(writer_symbol, count, writer_symbol < i || (!watch->seen &&
			reference[NUMBER_LENGTH(input)] == watch->first + watch->earlier)))
		lessens(count - i)
	)
	{
		const unsigned length = lengths[i] % (LIMIT + 1);
		uint32_t x = length ? next[length]++ << (16 - length) : 0;
		x = (x & 0x5555) << 1 | (x >> 1 & 0x5555);
		x = (x & 0x3333) << 2 | (x >> 2 & 0x3333);
		x = (x & 0x0f0f) << 4 | (x >> 4 & 0x0f0f);
		codes[i] = x << 8 | x >> 8;
		NUMBER_PROOF(
			NUMBER_CHECK(watch->index < total, "assign a code inside the original table");
			const unsigned width = input[watch->index] & 15;
			const unsigned value = width ? reference[width]++ : 0;
			if (width && writer_symbol > watch->index && writer_symbol < total && width == NUMBER_LENGTH(input))
				watch->earlier++;
			number_says(watch, watch->index, NUMBER_REVERSE(value, width));
			watch->index++;
		)
	}
}

/* Prepare what write_sequences() adds to the output for each literal, length and
 * distance. The extra bits of a length are already in there, but there is
 * still a gap for those of a distance. */
static void
make_entries(Codes *c, const Lengths *l)
PROMISE(
	needs(object(c, sizeof(Codes)) && object(l, sizeof(Lengths)))
	writes(whole(c))
	gives(c->stop_length <= LIMIT)
)
{
	uint16_t codes[SYMBOLS];
	codes_from(l->symbols, SYMBOLS, codes NUMBER_NOTE);
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, whole(c)) {
		const int length = l->symbols[i] % (LIMIT + 1);
		c->literals[i] = length ? CODE(codes[i], length) : 0;
	}
	const uint32_t stop = codes[STOP];
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, whole(c)) {
		int more;
		const int symbol = length_symbol(i, &more), length = l->symbols[symbol] % (LIMIT + 1);
		c->lengths[i] = length ? CODE(codes[symbol] | (i & ((1 << more) - 1)) << length, length + more) : 0;
	}
	codes_from(l->distances, DISTANCES, codes NUMBER_NOTE);
	for (int i = 0; i < DISTANCES; i++) COUNTS(i, DISTANCES, whole(c)) {
		const int length = l->distances[i] % (LIMIT + 1);
		c->distances[i] = length ? CODE(codes[i], length + distance_bits(i)) : 0;
	}
	c->stop = stop;
	c->stop_length = l->symbols[STOP] % (LIMIT + 1);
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
PROMISE(
	needs(object(h, sizeof(Header)) && object(l, sizeof(Lengths)))
	writes(whole(h))
	gives(h->count >= 0 && h->count <= SYMBOLS + DISTANCES && h->symbols > STOP && h->symbols <= USED_SYMBOLS)
	gives(h->distances >= 1 && h->distances <= DISTANCES && h->listed >= 4 && h->listed <= CODE_LENGTHS)
)
{
	uint8_t all[SYMBOLS + DISTANCES];
	uint32_t uses[CODE_LENGTHS] = { 0 };
	h->symbols = USED_SYMBOLS;
	while (h->symbols > STOP + 1 && !l->symbols[h->symbols - 1])
	LOOP(writes(h->symbols) keeps(h->symbols > STOP && h->symbols <= USED_SYMBOLS) lessens(h->symbols))
		h->symbols--;
	h->distances = DISTANCES;
	while (h->distances > 1 && !l->distances[h->distances - 1])
	LOOP(writes(h->distances) keeps(h->distances >= 1 && h->distances <= DISTANCES) lessens(h->distances))
		h->distances--;
	const int symbols = h->symbols, n = symbols + h->distances;
	for (int i = 0; i < n; i++) COUNTS(i, n, whole(all))
		all[i] = i < symbols ? l->symbols[i] : l->distances[i - symbols];
	h->count = 0;
	for (int i = 0; i < n;)
	LOOP(
		writes(i, whole(uses), h->count, bytes(h->symbol, sizeof(h->symbol)), bytes(h->extra, sizeof(h->extra)))
		keeps(i >= 0 && i <= n && h->count >= 0 && h->count <= i)
		lessens(n - i)
	) {
		const int length = all[i] % AGAIN;
		int same = 1, symbol = length, extra = 0;
		while (i + same < n && all[i + same] == length)
		LOOP(writes(same) keeps(same >= 1 && same <= n - i) lessens(n - i - same))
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
	code_lengths(uses, CODE_LENGTHS, 7, h->lengths);
	h->listed = CODE_LENGTHS;
	while (h->listed > 4 && !h->lengths[header_order[h->listed - 1] % CODE_LENGTHS])
	LOOP(writes(h->listed) keeps(h->listed >= 4 && h->listed <= CODE_LENGTHS) lessens(h->listed))
		h->listed--;
	h->size = 5 + 5 + 4 + 3 * h->listed;
	for (int i = 0; i < CODE_LENGTHS; i++) COUNTS(i, CODE_LENGTHS, h->size)
		h->size += uses[i] * (h->lengths[i] + header_bits(i));
}

static void
write_trees(Bits *b, const Header *h)
PROMISE(
	needs(object(b, sizeof(Bits)) && BITS(b, PACKED / 2 + 1) && object(h, sizeof(Header)))
	needs(h->count >= 0 && h->count <= SYMBOLS + DISTANCES && h->symbols > STOP && h->symbols <= USED_SYMBOLS)
	needs(h->distances >= 1 && h->distances <= DISTANCES && h->listed >= 4 && h->listed <= CODE_LENGTHS)
	writes(NEW_BITS(b))
	gives(b->count <= 7 && b->size <= PACKED)
)
{
	uint16_t codes[CODE_LENGTHS];
	add_bits(b, (h->symbols - 257) | (h->distances - 1) << 5 | (h->listed - 4) << 10, 14);
	for (int i = 0; i < h->listed; i++)
	LOOP(writes(i, NEW_BITS(b)) keeps(i >= 0 && i <= h->listed && b->count <= 7 && b->size <= PACKED / 2 + 5 + i) lessens(h->listed - i))
		add_bits(b, h->lengths[header_order[i] % CODE_LENGTHS], 3);
	codes_from(h->lengths, CODE_LENGTHS, codes NUMBER_NOTE);
	for (int i = 0; i < h->count; i++)
	LOOP(writes(i, NEW_BITS(b)) keeps(i >= 0 && i <= h->count && b->count <= 7 && b->size <= PACKED / 2 + 24 + 4 * i) lessens(h->count - i)) {
		const int symbol = h->symbol[i] % 32 < CODE_LENGTHS ? h->symbol[i] % 32 : 0, length = h->lengths[symbol] % 8;
		add_bits(b, codes[symbol] | h->extra[i] << length, length + header_bits(symbol));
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
	size_t i = 0;
	for (; i + group <= n; i += group) COUNTS(i, n, bytes(uses, LITERALS * 4))
		count_literals(uses, p + i, step);
	for (; i < n; i++) COUNTS(i, n, bytes(uses, LITERALS * 4))
		uses[p[i]]++;
}

void
count_uses(Block *b)
{
	Uses *const u = &b->uses;
	const size_t n = b->literal_count - b->counted;
	count_bytes(u->literals, b->literals + b->counted, n, SAMPLE);
	b->sampled |= step_for(n, SAMPLE) > 1;
	b->counted = b->literal_count;
	for (size_t i = b->listed; i < b->count; i++) COUNTS(i, b->count, b->uses) {
		u->lengths[b->list[i].length]++;
		u->distances[b->list[i].distance % (DISTANCES + 2)]++;
	}
	b->listed = b->count;
}

/* ---- Blocks ---- */

/* How many bits a block has with these codes, without its start */
static size_t
block_size(const uint32_t *symbols, const uint32_t *distances, const Lengths *l)
PROMISE(
	needs(object(symbols, 4 * SYMBOLS) && object(distances, 4 * DISTANCES) && object(l, sizeof(Lengths)))
	writes()
)
{
	size_t size = 0;
	for (int i = 0; i < SYMBOLS; i++) COUNTS(i, SYMBOLS, size)
		size += symbols[i] * (l->symbols[i] + (i > 264 && i < 285 ? (i - 261) / 4 : 0));
	for (int i = 0; i < DISTANCES; i++) COUNTS(i, DISTANCES, size)
		size += distances[i] * (l->distances[i] + distance_bits(i));
	return size;
}

/* Most literals in photos are small differences. The code of two such literals, for each
 * pair of them: the bits of both at the top, and the sum of their lengths below. */
enum { NEAR = 32, PAIRS = 4 * NEAR * NEAR, LONG_RUN = 32 };

/* So many bits can follow after up to seven others. See CODE. */
enum { MOST_BITS = 58 - 7 };

#ifdef CBMC
#include "proofs/memory/fast.h"
#endif

STEP void
make_pairs(uint64_t *pairs, const uint64_t *literals)
PROMISE(
	needs(object(pairs, 8 * PAIRS) && object(literals, 8 * LITERALS))
	writes(whole(pairs))
	gives(PAIR_DONE(PAIRS))
)
{
	uint64_t codes[2 * NEAR], lengths[2 * NEAR];
	for (int i = 0; i < 2 * NEAR; i++)
	LOOP(
		writes(i, whole(codes), whole(lengths))
		keeps(i >= 0 && i <= 2 * NEAR && PAIR_READY(i))
		lessens(2 * NEAR - i)
	) {
		const uint64_t code = literals[(i - NEAR) & 255];
		codes[i] = code & ~(uint64_t) 63;
		lengths[i] = code & 63;
	}
	for (int second = 0; second < 2 * NEAR; second++)
	LOOP(
		writes(second, whole(pairs))
		keeps(second >= 0 && second <= 2 * NEAR && PAIR_DONE(2 * NEAR * second))
		lessens(2 * NEAR - second)
	) {
		const uint64_t code = codes[second] | lengths[second];
		for (int first = 0; first < 2 * NEAR; first++)
		LOOP(
			writes(first, whole(pairs))
			keeps(first >= 0 && first <= 2 * NEAR && PAIR_DONE(2 * NEAR * second + first))
			lessens(2 * NEAR - first)
		)
			pairs[2 * NEAR * second + first] = (codes[first] >> (code & 63) | code) + lengths[first];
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
append_four(uint8_t *to, const uint8_t *from, const uint64_t *literals, uint64_t *bits, unsigned *count)
PROMISE(
	needs(object(to, 32) && object(from, 4) && object(literals, 8 * LITERALS) && object(bits, 8) && object(count, 4))
	writes(whole(to), *bits, *count)
	gives(within(to, returned, to + 28) && *count <= 7)
)
{
	uint32_t x;
	memcpy(&x, from, 4);
	const uint64_t code1 = literals[x & 255], code2 = literals[x >> 8 & 255], code3 = literals[x >> 16 & 255], code4 = literals[x >> 24];
	const unsigned length = (unsigned) (code1 + code2) + (unsigned) (code3 + code4);
	if (length > MOST_BITS) {
		to = append_code(to, code1, bits, count);
		to = append_code(to, code2, bits, count);
		to = append_code(to, code3, bits, count);
		return append_code(to, code4, bits, count);
	}
	uint64_t all = code1 >> (code2 & 63) | code2;
	all = all >> (code3 & 63) | code3;
	all = all >> (code4 & 63) | code4;
	*bits = *bits >> length | all;
	*count += length;
	WRITE_BITS(to, *bits, *count);
	return to;
}

/* The place is in bytes. */
INLINE uint64_t
pair_at(const uint64_t *pairs, unsigned place)
PROMISE(needs(object(pairs, 8 * PAIRS)) writes())
{
	return *(const uint64_t *) ((const uint8_t *) pairs + (place & 8 * (PAIRS - 1)));
}

/* Write eight literals as four pairs, or return NULL if these are too long. Each 16 bits
 * of `at` are the place of a pair, in bytes. */
INLINE uint8_t *
append_pairs(uint8_t *to, uint64_t at, const uint64_t *pairs, uint64_t *bits, unsigned *count)
PROMISE(
	needs(object(to, 8) && object(pairs, 8 * PAIRS) && object(bits, 8) && object(count, 4) && *count <= 7)
	writes(whole(to), *bits, *count)
	gives(*count <= 7 && (returned == NULL || within(to, returned, to + 7)))
)
{
	const uint64_t code1 = pair_at(pairs, at), code2 = pair_at(pairs, at >> 16), code3 = pair_at(pairs, at >> 32), code4 = pair_at(pairs, at >> 48);
	const unsigned length1 = (unsigned) (code1 + code2), length2 = (unsigned) (code3 + code4);
	if (length1 + length2 > MOST_BITS)
		return NULL;
	const uint64_t first = code1 >> (code2 & 63) | code2, second = code3 >> (code4 & 63) | code4;
	*bits = *bits >> (length1 + length2) | first >> (length2 & 63) | second;
	*count += length1 + length2;
	WRITE_BITS(to, *bits, *count);
	return to;
}

/* Write up to three literals. */
INLINE uint8_t *
append_few(uint8_t *to, const uint8_t *from, size_t n, const uint64_t *literals, uint64_t *bits, unsigned *count)
PROMISE(
	needs(n <= 3 && object(to, 24) && object(from, n) && object(literals, 8 * LITERALS) && object(bits, 8) && object(count, 4) && *count <= 7)
	writes(whole(to), *bits, *count)
	gives(within(to, returned, to + 21) && *count <= 7)
)
{
	switch (n) {
	case 3: to = append_code(to, literals[*from++], bits, count); /* fall through */
	case 2: to = append_code(to, literals[*from++], bits, count); /* fall through */
	case 1: to = append_code(to, literals[*from], bits, count);
	}
	return to;
}

/* Write a match. */
INLINE uint8_t *
append_match(uint8_t *to, const Sequence *s, const Codes *c, uint64_t *bits, unsigned *count)
PROMISE(
	needs(object(to, 8) && object(s, sizeof(Sequence)) && object(c, sizeof(Codes)) && object(bits, 8) && object(count, 4) && *count <= 7)
	writes(whole(to), *bits, *count)
	gives(within(to, returned, to + 7) && *count <= 7)
)
{
	ADD_CODE(*bits, *count, c->lengths[s->length]);
	const uint64_t distance = c->distances[s->distance % (DISTANCES + 2)] | (uint64_t) s->more << 32;
	return append_code(to, distance, bits, count);
}

#ifdef CBMC

/* In all four proofs read the original input symbols and table entries,
 * independently of the lookups, grouping or branches in the writer.
 * Proof: inline append_four append_code */
uint8_t *
deflate_four(uint8_t *to, const uint8_t *from, const uint64_t *literals, uint64_t *bits, unsigned *count)
PROMISE(
	needs(object(to, 32) && object(from, 4) && object(literals, 8 * LITERALS) && object(bits, 8) && object(count, 4) && *count <= 7)
	writes(bytes(to, 32), *bits, *count)
	gives(!FOUR_CLEAN(LITERAL_AT(0), LITERAL_AT(1), LITERAL_AT(2), LITERAL_AT(3), LIMIT) ||
		FOUR_BITS_IN_ORDER(LITERAL_AT(0), LITERAL_AT(1), LITERAL_AT(2), LITERAL_AT(3)))
)
{
	return append_four(to, from, literals, bits, count);
}

#ifndef SHORT_COUNT
#define SHORT_COUNT n
#endif
/* Proof: inline append_few append_code; cases SHORT_COUNT:4 */
uint8_t *
deflate_few(uint8_t *to, const uint8_t *from, size_t n, const uint64_t *literals, uint64_t *bits, unsigned *count)
PROMISE(
	needs(n == SHORT_COUNT && n <= 3 && object(to, 24) && object(from, n) && object(literals, 8 * LITERALS))
	needs(object(bits, 8) && object(count, 4) && *count <= 7)
	writes(bytes(to, 24), *bits, *count)
	gives(!FOUR_CLEAN(SHORT_AT(0), SHORT_AT(1), SHORT_AT(2), 0ull, LIMIT) ||
		FOUR_BITS_IN_ORDER(SHORT_AT(0), SHORT_AT(1), SHORT_AT(2), 0ull))
)
{
	return append_few(to, from, SHORT_COUNT, literals, bits, count);
}

/* Proof: inline append_pairs pair_at */
uint8_t *
deflate_pairs(uint8_t *to, uint64_t at, const uint64_t *pairs, uint64_t *bits, unsigned *count)
PROMISE(
	needs(object(to, 8) && object(pairs, 8 * PAIRS) && object(bits, 8) && object(count, 4) && *count <= 7)
	writes(bytes(to, 8), *bits, *count)
	gives(!FOUR_CLEAN(PAIR_AT(0), PAIR_AT(1), PAIR_AT(2), PAIR_AT(3), 2 * LIMIT) ||
		(FOURTH_END(PAIR_AT(0), PAIR_AT(1), PAIR_AT(2), PAIR_AT(3)) - HELD_BITS > MOST_BITS ?
			returned == NULL && *count == HELD_BITS && *bits == before(*bits) :
			FOUR_BITS_IN_ORDER(PAIR_AT(0), PAIR_AT(1), PAIR_AT(2), PAIR_AT(3))))
	gives(returned != NULL || (to[0] == before(to[0]) && to[1] == before(to[1]) && to[2] == before(to[2]) && to[3] == before(to[3]) &&
		to[4] == before(to[4]) && to[5] == before(to[5]) && to[6] == before(to[6]) && to[7] == before(to[7])))
)
{
	return append_pairs(to, at, pairs, bits, count);
}

/* Proof: inline append_match append_code */
uint8_t *
deflate_match(uint8_t *to, const Sequence *s, const Codes *c, uint64_t *bits, unsigned *count)
PROMISE(
	needs(object(to, 8) && object(s, sizeof(Sequence)) && object(c, sizeof(Codes)) && object(bits, 8) && object(count, 4) && *count <= 7)
	writes(bytes(to, 8), *bits, *count)
	gives(!MATCH_CLEAN || MATCH_BITS_IN_ORDER)
)
{
	return append_match(to, s, c, bits, count);
}
#endif

/* Write groups of eight literals until fewer are left or the buffer is full. Returns how
 * many it wrote.
 * Proof: values; bytewise */
STEP size_t
write_pairs(const uint8_t *from, size_t n, const Codes *c, const uint64_t *pairs, Bits *o)
PROMISE(
	needs(n >= LONG_RUN && n <= LITERAL_ROOM && object(from, n) && object(c, sizeof(Codes)) && object(pairs, 8 * PAIRS))
	needs(object(o, sizeof(Bits)) && BITS(o, PACKED + SPARE / 2))
	writes(NEW_BITS(o))
	gives(returned <= n && o->count <= 7 && o->size <= PACKED + SPARE / 2 && (returned || before(o->size) >= PACKED))
)
{
	const vec middle = SPLAT8(NEAR), outside = SPLAT8((int8_t) ~(2 * NEAR - 1)), low = SPLAT16(255);
	const uint8_t *const start = from, *const last = from + n - 8, *const full = o->packed + PACKED;
	uint8_t *to = o->packed + o->size;
	uint64_t bits = o->bits;
	unsigned count = o->count;
	for (; from <= last && to < full; from += 8)
	LOOP(
		writes(from, to, bits, count, whole(o->packed))
		keeps(together(from, start) && moved(from, start) <= n && moved(from, start) % 8 == 0)
		keeps(from != start || to == entered(to))
		keeps(count <= 7 && together(to, o->packed) && moved(to, o->packed) <= PACKED + SPARE / 2)
		lessens(n - moved(from, start))
	) {
		remember(from, start);
		remember(to, o->packed);
		const vec v = wasm_i8x16_add(wasm_v128_load64_zero(from), middle);
		if (!wasm_i64x2_extract_lane(wasm_v128_and(v, outside), 0)) {
			/* The second one of a pair selects 64 entries, and the first one an entry of 8 bytes. */
			const uint64_t at = wasm_i64x2_extract_lane(wasm_v128_or(wasm_i16x8_shl(wasm_v128_and(v, low), 3), wasm_i16x8_shl(wasm_v128_andnot(v, low), 1)), 0);
#ifdef CBMC
			__CPROVER_assert(every(j, 8, (uint8_t) (from[j] + NEAR) < 2 * NEAR),
				"all eight inputs have entries in the pair table");
			__CPROVER_assert(every(j, 4, (uint16_t) (at >> (16 * j)) ==
				8 * ((uint8_t) (from[2 * j] + NEAR) + 2 * NEAR * (uint8_t) (from[2 * j + 1] + NEAR))),
				"use the four pairs of the original eight literals in order");
#endif
			uint8_t *const behind = append_pairs(to, at, pairs, &bits, &count);
			if (behind) {
				to = behind;
				continue;
			}
		}
		to = append_four(to, from, c->literals, &bits, &count);
		to = append_four(to, from + 4, c->literals, &bits, &count);
	}
	o->size = to - o->packed;
	o->bits = bits;
	o->count = count;
	return from - start;
}

/* Write literals and matches until the buffer is full, or everything is done. */
STEP void
write_some(Block *b, const Codes *c, const uint64_t *pairs, Progress *p)
PROMISE(
	needs(object(b, sizeof(Block)) && BLOCK(b) && BITS(&b->bits, PACKED) && object(c, sizeof(Codes)) && object(p, sizeof(Progress)))
	needs(pairs == NULL || object(pairs, 8 * PAIRS))
	needs(p->literal <= b->literal_count && p->run <= b->literal_count - p->literal && p->sequence <= b->count)
	writes(*p, NEW_BITS(&b->bits))
	gives(p->literal <= b->literal_count && p->run <= b->literal_count - p->literal && p->sequence <= b->count)
	gives(b->bits.count <= 7 && b->bits.size <= PACKED + SPARE / 2)
	gives(p->sequence >= before(p->sequence) && p->literal >= before(p->literal))
	gives((before(p->sequence) == b->count && !before(p->run)) || before(b->bits.size) >= PACKED ||
		p->sequence > before(p->sequence) || p->literal > before(p->literal))
)
{
	Bits *const o = &b->bits;
	uint8_t *to = o->packed + o->size;
	const uint8_t *const full = o->packed + PACKED;
	const uint8_t *from = b->literals + p->literal;
	const Sequence *s = b->list + p->sequence;
	const Sequence *const end = b->list + b->count;
	const uint8_t *const last = b->literals + b->literal_count;
	uint64_t bits = o->bits;
	unsigned count = o->count;
	size_t run = p->run;
	for (;;)
	LOOP(
		writes(to, from, s, bits, count, run, NEW_BITS(o))
		keeps(together(from, b->literals) && moved(from, b->literals) + run <= b->literal_count)
		keeps(moved(from, b->literals) >= p->literal)
		keeps(together(s, b->list) && moved(s, b->list) % sizeof(Sequence) == 0 && moved(s, b->list) <= sizeof(Sequence) * b->count)
		keeps(moved(s, b->list) >= sizeof(Sequence) * p->sequence)
		keeps(run == p->run || moved(s, b->list) > sizeof(Sequence) * p->sequence || moved(from, b->literals) > p->literal)
		keeps(to == entered(to) || moved(s, b->list) > sizeof(Sequence) * p->sequence || moved(from, b->literals) > p->literal)
		keeps(count <= 7 && together(to, o->packed) && moved(to, o->packed) <= PACKED + SPARE / 2)
		lessens(sizeof(Sequence) * b->count - moved(s, b->list))
	) {
		remember(from, b->literals);
		remember(s, b->list);
		remember(to, o->packed);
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
		LOOP(
			writes(run, from, to, bits, count, whole(o->packed))
			keeps(together(from, b->literals) && moved(from, b->literals) + run <= b->literal_count)
			keeps(moved(from, b->literals) >= p->literal && run <= entered(run))
			keeps(run == entered(run) ? to == entered(to) && from == entered(from) : moved(from, b->literals) > p->literal)
			keeps(count <= 7 && together(to, o->packed) && moved(to, o->packed) <= PACKED + SPARE / 2)
			lessens(run)
		) {
			remember(from, b->literals);
			remember(to, o->packed);
			to = append_four(to, from, c->literals, &bits, &count);
		}
		remember(from, b->literals);
		remember(to, o->packed);
		if (to >= full)
			break;
		to = append_few(to, from, run, c->literals, &bits, &count);
		from += run;
		run = 0;
		if (s == end)
			break;
		to = append_match(to, s, c, &bits, &count);
		s++;
		/* All of these together are as many as there are. */
		const size_t next = s < end ? s->literals : b->run, left = last - from;
		run = next < left ? next : left;
	}
	*p = (Progress) { from - b->literals, s - b->list, run };
	o->size = to - o->packed;
	o->bits = bits;
	o->count = count;
}

#if defined(CBMC) || defined(WRITER_SAYS)
/* BLOCK is a memory bound. A record of the input to write_sequences
 * needs the exact count as well. Its prefix sums start at zero and
 * each step uses the original list, including the distance symbol.
 * There may be a final run with no match after it. */
typedef struct {
	size_t sum[SEQUENCES + MORE_SEQUENCES + 1], bad;
} RunRecord;

#define RUN_PREFIX(b, r, n) ((r)->sum[0] == 0 && (r)->sum[n] <= (n) * LITERAL_ROOM && \
	(r)->bad <= (b)->count && ((r)->bad == (b)->count || ((r)->bad < (n) && (b)->list[(r)->bad].distance >= DISTANCES)) && \
	whichever(writer_input, n, (r)->sum[writer_input] <= writer_input * LITERAL_ROOM && \
		(r)->sum[writer_input + 1] == (r)->sum[writer_input] + (b)->list[writer_input].literals && \
		((r)->bad < (b)->count || (b)->list[writer_input].distance < DISTANCES)))

int
block_runs(const Block *b, RunRecord *r)
PROMISE(
	needs(object(b, sizeof(Block)) && BLOCK(b) && object(r, sizeof(*r)))
	writes(*r)
	gives(RUN_PREFIX(b, r, b->count))
	gives(returned == (r->bad == b->count && r->sum[b->count] + b->run == b->literal_count))
)
{
	r->bad = b->count;
	r->sum[0] = 0;
	for (size_t i = 0; i < b->count; i++)
	LOOP(
		writes(i, *r)
		keeps(i <= b->count && RUN_PREFIX(b, r, i))
		lessens(b->count - i)
	) {
		if (b->list[i].distance >= DISTANCES)
			r->bad = i;
		r->sum[i + 1] = r->sum[i] + b->list[i].literals;
	}
	return r->bad == b->count && r->sum[b->count] + b->run == b->literal_count;
}
#endif

static int
write_sequences(Block *b, const Lengths *l)
PROMISE(
	needs(object(b, sizeof(Block)) && BLOCK(b) && BITS(&b->bits, PACKED) && object(b->bits.to, sizeof(Output)) && object(l, sizeof(Lengths)))
	writes(NEW_FILE(&b->bits))
	gives(!returned || (b->bits.count <= 7 && b->bits.size <= PACKED + SPARE / 2 + 4))
)
{
#ifdef WRITER_SAYS
	RunRecord runs;
	NUMBER_CHECK(block_runs(b, &runs), "every literal and a legal distance for every match");
#endif
	Bits *const to = &b->bits;
	Codes codes;
	make_entries(&codes, l);
	uint64_t pairs[PAIRS];
	uint32_t near = 0, all = 0;
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, near, all) {
		all += b->uses.literals[i];
		near += i < NEAR || i >= LITERALS - NEAR ? b->uses.literals[i] : 0;
	}
	const int many = b->literal_count > 4 * PAIRS && all - near < all / 8;
	if (many)
		make_pairs(pairs, codes.literals);
	const size_t first = b->count ? b->list[0].literals : b->run;
	Progress p = { .run = first < b->literal_count ? first : b->literal_count };
	write_some(b, &codes, many ? pairs : NULL, &p);
	while (p.sequence < b->count || p.run)
	LOOP(
		writes(p, NEW_FILE(to))
		keeps(p.literal <= b->literal_count && p.run <= b->literal_count - p.literal && p.sequence <= b->count)
		keeps(to->count <= 7 && to->size <= PACKED + SPARE / 2)
		lessens(b->count - p.sequence + b->literal_count - p.literal)
	) {
		if (!flush_bits(to))
			return 0;
		write_some(b, &codes, many ? pairs : NULL, &p);
	}
	add_bits(to, codes.stop, codes.stop_length);
	return 1;
}

/* The bytes as they are, in blocks with up to so many of them */
enum { MOST_STORED = 65535 };

static int
write_stored(const uint8_t *from, size_t n, int last, Bits *to)
PROMISE(
	needs(n <= 1 << 28 && object(from, n))
	needs(object(to, sizeof(Bits)) && object(to->to, sizeof(Output)) && BITS(to, PACKED / 2))
	writes(NEW_FILE(to))
	gives(!returned || FLUSHED(to))
)
{
	size_t at = 0;
	for (;;)
	LOOP(
		writes(at, NEW_FILE(to))
		keeps(at <= n && FLUSHED(to))
		lessens(n - at)
	) {
		const size_t left = n - at, part = left < MOST_STORED ? left : MOST_STORED;
		add_bits(to, last && part == left, 3);
		if (to->count)
			add_bits(to, 0, 8 - to->count);
		add_bits(to, part | ~(uint32_t) part << 16, 32);
		if (!flush_bits(to))
			return 0;
		to->crc = crc_of(to->crc, from + at, part);
		if (!output_write(to->to, from + at, part))
			return 0;
		at += part;
		if (at == n)
			return 1;
	}
}

int
write_block(Block *b, const uint8_t *from, size_t n, int last)
{
	Bits *const to = &b->bits;
	uint32_t symbols[SYMBOLS];
	Lengths fixed, best;
	Header header;
	if (!b->count) {
		from = b->literals;
		n = b->literal_count;
	}
	count_uses(b);
	/* Those which were not among the counted ones may exist as well. */
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, whole(symbols))
		symbols[i] = b->uses.literals[i] + (b->sampled && !b->uses.literals[i]);
	memset(symbols + LITERALS, 0, sizeof(symbols) - LITERALS * sizeof(*symbols));
	symbols[STOP] = 1;
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, whole(symbols)) {
		int more;
		symbols[length_symbol(i, &more)] += b->uses.lengths[i];
	}
	for (int i = 0; i < SYMBOLS; i++) COUNTS(i, SYMBOLS, fixed)
		fixed.symbols[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
	memset(fixed.distances, 5, DISTANCES);
	code_lengths(symbols, USED_SYMBOLS, LIMIT, best.symbols);
	best.symbols[USED_SYMBOLS] = best.symbols[USED_SYMBOLS + 1] = 0;
	code_lengths(b->uses.distances, DISTANCES, LIMIT, best.distances);
	make_header(&header, &best);
	const size_t usual = block_size(symbols, b->uses.distances, &fixed), smallest = header.size + block_size(symbols, b->uses.distances, &best);
	const size_t stored = from ? 8 * n + (n / MOST_STORED + 1) * (3 + 7 + 32) : SIZE_MAX;
	if (to->measures) {
		const size_t least = usual < smallest ? usual : smallest;
		to->measured += 3 + (stored < least ? stored : least);
		return 1;
	}
	int good;
	if (stored < usual && stored < smallest)
		good = write_stored(from, n, last, to);
	else if (usual <= smallest) {
		add_bits(to, last | 1 << 1, 3);
		good = write_sequences(b, &fixed);
	}
	else {
		add_bits(to, last | 2 << 1, 3);
		write_trees(to, &header);
		good = write_sequences(b, &best);
	}
	return good && (to->size < PACKED / 2 || flush_bits(to));
}
