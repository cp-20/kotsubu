#define FOLLOWS_BLOCKS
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
	WORD_CHECK(TOP_RIGHT(code_, 58) && (count) + WIDTH_OF(code_) <= 58, "a clean code with room"); \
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
	needs(object(to, 8) && object(bits, 8) && object(count, 4) && TOP_RIGHT(code, 28) && *count <= 58 - WIDTH_OF(code))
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
	WORD_CHECK(b->count <= 7 && length <= 32 && IN_BITS(value, length), "a clean value with room");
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
#define MERGED JOIN_LOW(TOP_BITS(before(b->bits), before(b->count)), before(b->count), value)
PROMISE(
	needs(object(b, sizeof(Bits)) && BITS(b, PACKED + SPARE - 8) && length <= 32 && IN_BITS(value, length))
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

/* Proof: inline append_code */
uint8_t *
deflate_appends(uint8_t *to, uint64_t code, uint64_t *bits, unsigned *count)
#define WIDTH (code & 63)
#define HELD before(*count)
#define ALL_BITS (HELD + WIDTH)
#define MERGED JOIN_LOW(TOP_BITS(before(*bits), HELD), HELD, TOP_BITS(code, WIDTH))
PROMISE(
	needs(object(to, 8) && object(bits, 8) && object(count, 4) && TOP_RIGHT(code, 28) && *count <= 58 - WIDTH_OF(code))
	writes(bytes(to, 8), *bits, *count)
	gives(returned == to + ALL_BITS / 8 && *count == ALL_BITS % 8)
	gives(COMPLETE(to, ALL_BITS, MERGED))
	gives(TOP_BITS(*bits, *count) == REMAIN(MERGED, ALL_BITS))
)
#undef WIDTH
#undef HELD
#undef ALL_BITS
#undef MERGED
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

int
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

/* Tables have more places than there can be symbols. So an index from another table stays
 * inside, whatever that one contains. */
enum { COUNT_SHIFT = 9, FEW = 48, PLACES = 512, NODES = 2 * PLACES };

/* In promises: sorting keeps the numbers of a list. `place` is an argument only in the
 * proofs, the place of any one of them. AMONG says that x is one of the first n numbers,
 * but not at the place `hole`. */
#ifdef CBMC
#define PLACE , int place
#define PLACE_IS(i) , i
#define AMONG(a, n, hole, x) __CPROVER_exists { int p_; (0 <= p_ && p_ < DISTANCES) && p_ < (n) && p_ != (hole) && (a)[p_] == (x) }
/* The proofs only need it for the distances. */
#define NO_PLACE(n) ((n) > DISTANCES || place < 0 || place >= (n))
#else
#define PLACE
#define PLACE_IS(i)
#endif

/* Proof: z3 */
static void
sort_few(uint32_t *a, int n PLACE)
PROMISE(
	needs(n >= 0 && n < FEW && object(a, 4 * n))
	writes(whole(a))
	gives(NO_PLACE(n) || AMONG(a, n, -1, before(a[place])))
)
{
	only_proof(const uint32_t kept = NO_PLACE(n) ? 0 : a[place];)
	for (int i = 1; i < n; i++)
	LOOP(
		writes(i, whole(a))
		keeps(i >= 1 && i <= (n > 1 ? n : 1) && (NO_PLACE(n) || AMONG(a, n, -1, kept)))
		lessens((n > 1 ? n : 1) - i)
	) {
		const uint32_t x = a[i];
		int j = i;
		for (; j && a[j - 1] > x; j--)
		LOOP(
			writes(j, whole(a))
			keeps(j >= 0 && j <= i && (NO_PLACE(n) || x == kept || AMONG(a, n, j, kept)))
			lessens(j)
		)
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
sort_uses(uint32_t *a, int n PLACE)
PROMISE(
	needs(n >= 0 && n <= PLACES && object(a, 4 * n))
	writes(whole(a))
	gives(NO_PLACE(n) || AMONG(a, n, -1, before(a[place])))
)
{
	if (n < FEW) {
		sort_few(a, n PLACE_IS(place));
		return;
	}
	uint32_t most = 0;
	for (int i = 0; i < n; i++) COUNTS(i, n, most)
		most |= a[i];
	for (int shift = COUNT_SHIFT; shift < 32 && most >> shift; shift += 8)
	LOOP(writes(shift, whole(a)) keeps(shift >= COUNT_SHIFT && shift < 40) lessens(40 - shift))
		sort_byte(a, n, shift);
}

/* In promises: a node of the tree below. It is the parent of an earlier one, and not
 * farther from the root than there are nodes between them. */
anything(any_node);
#define PARENTS_RIGHT(parent, n, leaf, node, next) whichever(any_node, next, \
	!(any_node < (leaf) || (any_node >= (n) && any_node < (node))) || (parent[any_node] > any_node && parent[any_node] < (next)))
#define DEPTHS_RIGHT(depth, i, root) whichever(any_node, (root) + 1, any_node <= (i) || depth[any_node] <= (root) - any_node)
/* Proof: choose */
INLINE int
parent_at(const uint16_t *parent, int i, int root)
PROMISE(
	needs(object(parent, 2 * NODES) && i >= 0 && i < root && root < NODES)
	needs(whichever(any_node, root, parent[any_node] > any_node && parent[any_node] <= root) && choose(any_node, i))
	writes()
	gives(returned > i && returned <= root)
)
{
	(void) root;
	return parent[i];
}

/* Proof: choose */
INLINE int
depth_at(const uint8_t *depth, int at, int i, int root, int known)
PROMISE(
	needs(object(depth, NODES) && i >= 0 && at > i && at <= root && root < NODES && (!known || DEPTHS_RIGHT(depth, i, root)) && choose(any_node, at))
	writes()
	gives(returned >= 0 && returned <= 255 && (!known || returned <= root - at))
)
{
	(void) i, (void) root, (void) known;
	return depth[at];
}

/* In promises: `sum` codes have a length up to a limit. Both are arguments only in the proofs. */
#ifdef CBMC
#define SUM , int limit, uint32_t sum
#define SUM_UP_TO(limit) , limit, COUNTS_UP_TO(of_length, limit)
#else
#define SUM
#define SUM_UP_TO(limit)
#endif
#ifndef THIS_LENGTH
#define THIS_LENGTH length
#endif

/* Count n more codes with this length. For a single length, it's easy to prove that their sum changes
 * like that. If the length can be any one, it takes many minutes.
 * Proof: z3; cases THIS_LENGTH:16 */
INLINE void
add_codes(uint32_t *of_length, int length, int n SUM)
PROMISE(
	needs(object(of_length, 4 * (LIMIT + 1)) && limit <= LIMIT && length == THIS_LENGTH && length >= 0 && length <= limit)
	needs(COUNTS_UP_TO(of_length, limit) == sum)
	writes(whole(of_length))
	gives(!length || COUNTS_UP_TO(of_length, limit) == sum + n)
)
{
	of_length[length] += n;
}

/* In the proof below, the few symbols of distances are a case of their own, because only this one is
 * about more than the limit. For each of the two limits, sums up to it are easy for the solver. */
#ifndef FOR_DISTANCES
#define FOR_DISTANCES (count <= DISTANCES)
#endif
#ifndef FOR_HEADER
#define FOR_HEADER (limit != LIMIT)
#endif
#define THIS_LIMIT (FOR_HEADER ? 7 : LIMIT)

/* Find the lengths of the best prefix code. Symbols without a use get none,
 * but at least two of them get one.
 * Proof: cases FOR_DISTANCES FOR_HEADER */
STEP void
code_lengths(const uint32_t *uses, int count, int limit, uint8_t *lengths)
PROMISE(
	needs(count >= 2 && count <= SYMBOLS && FOR_DISTANCES == (count <= DISTANCES) && limit == THIS_LIMIT && object(uses, 4 * count) && object(lengths, count))
	writes(bytes(lengths, count))
	gives(whichever(any_symbol, count, lengths[any_symbol] <= limit))
	/* This is true for any count, but only the distances need a proof of it. */
	gives(!FOR_DISTANCES || whichever(any_symbol, count, !uses[any_symbol] || lengths[any_symbol]))
)
{
	uint32_t key[SYMBOLS + 2], weight[NODES];
	uint16_t parent[NODES];
	uint8_t depth[NODES];
	uint32_t of_length[LIMIT + 1] = { 0 };
	int n = 0;

	only_proof(__CPROVER_assert(limit == THIS_LIMIT, "it stays the same"); limit = THIS_LIMIT;)
	memset(lengths, 0, count);
	only_proof(int place = -1;)     /* of any_symbol, if it has a use */
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, n, whole(key), place)
		keeps(i >= 0 && i <= count && n >= 0 && n <= i && place < n)
		keeps(!FOR_DISTANCES || whichever(any_symbol, i, !uses[any_symbol] || (place >= 0 && key[place] % (1 << COUNT_SHIFT) == any_symbol)))
		lessens(count - i)
	)
		if (uses[i]) {
			only_proof(place = i == any_symbol ? n : place;)
			key[n++] = uses[i] << COUNT_SHIFT | i;
		}
	if (!n)
		key[n++] = 1 << COUNT_SHIFT;
	if (n == 1) {
		/* Any other symbol */
		const int used = key[0] % (1 << COUNT_SHIFT);
		key[n++] = 1 << COUNT_SHIFT | !used;
	}
	only_proof(const int known = FOR_DISTANCES && any_symbol >= 0 && any_symbol < count && uses[any_symbol]; const uint32_t kept = known ? key[place] : 0;)
	sort_uses(key, n PLACE_IS(place));
	for (int i = 0; i < n; i++) COUNTS(i, n, whole(weight))
		weight[i] = key[i] >> COUNT_SHIFT;
	/* Join the two lightest nodes. The new ones are in order as well. */
	const int root = 2 * n - 2;
	int leaf = 0, node = n;
	for (int next = n; next <= root; next++)
	LOOP(
		writes(next, leaf, node, whole(weight), whole(parent))
		keeps(next >= n && next <= root + 1 && leaf >= 0 && leaf <= n && node >= n && node <= next && leaf + node == 2 * next - n)
		keeps((next == n || node < next) && PARENTS_RIGHT(parent, n, leaf, node, next))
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
	LOOP(
		writes(i, whole(depth), whole(of_length))
		keeps(i >= -1 && i < root && (!FOR_DISTANCES || DEPTHS_RIGHT(depth, i, root)))
		keeps(!FOR_DISTANCES || COUNTS_UP_TO(of_length, limit) == (i + 1 < n ? n - 1 - i : 0))
		lessens(i + 1)
	) {
		depth[i] = depth_at(depth, parent_at(parent, i, root) % NODES, i, root, FOR_DISTANCES) + 1;
		if (i < n)
			add_codes(of_length, depth[i] > limit ? limit : depth[i], 1 SUM_UP_TO(limit));
	}
	/* Codes which were too long took too much space. Shorter ones give some
	 * of theirs. */
	uint32_t space = 0;
	for (int i = 1; i <= limit; i++) COUNTS(i, limit + 1, space)
		space += of_length[i] << (limit - i);
	for (; space > 1u << limit; space--)
	LOOP(
		writes(space, whole(of_length))
		keeps(space <= entered(space) && (!FOR_DISTANCES || COUNTS_UP_TO(of_length, limit) == n))
		lessens(space)
	) {
		int i = limit - 1;
		while (i > 1 && !of_length[i])
		LOOP(writes(i) keeps(i >= 1 && i < limit) lessens(i))
			i--;
		add_codes(of_length, limit, -1 SUM_UP_TO(limit));
		add_codes(of_length, i, -1 SUM_UP_TO(limit));
		add_codes(of_length, i + 1, 2 SUM_UP_TO(limit));
	}
	int length = limit;
	for (int i = 0; i < n && length; i++)
	LOOP(
		writes(i, length, whole(of_length), bytes(lengths, count))
		keeps(i >= 0 && i <= n && length >= 0 && length <= limit && whichever(any_symbol, count, lengths[any_symbol] <= limit))
		keeps(!FOR_DISTANCES || COUNTS_UP_TO(of_length, length) == n - i)
		keeps(!known || lengths[any_symbol] || every(p_, DISTANCES, p_ >= i || key[p_] != kept))
		lessens(n - i)
	) {
		while (length && !of_length[length])
		LOOP(
			writes(length)
			keeps(length >= 0 && length <= limit && (!FOR_DISTANCES || COUNTS_UP_TO(of_length, length) == n - i))
			lessens(length)
		)
			length--;
		const int symbol = key[i] % (1 << COUNT_SHIFT);
		if (symbol < count)
			lengths[symbol] = length;
		add_codes(of_length, length, -1 SUM_UP_TO(length));
	}
}

/* Reverse 16 bits to put a code in the order of the output. */
INLINE uint16_t
reversed(uint32_t x)
{
	x = (x & 0x5555) << 1 | (x >> 1 & 0x5555);
	x = (x & 0x3333) << 2 | (x >> 2 & 0x3333);
	x = (x & 0x0f0f) << 4 | (x >> 4 & 0x0f0f);
	return x << 8 | x >> 8;
}

/* In promises: codes without bits above their lengths */
#define NUMBERS_RIGHT(codes, lengths, n) whichever(any_symbol, n, IN_BITS((codes)[any_symbol], (lengths)[any_symbol] % (LIMIT + 1)))

/* The bits of each code, in the order of the output */
static void
codes_from(const uint8_t *lengths, int count, uint16_t *codes NUMBER_OUTPUT)
PROMISE(
	needs(count >= 0 && count <= SYMBOLS && object(lengths, count) && object(codes, 2 * count))
	needs(object(watch, sizeof(*watch)))
	writes(whole(codes), *watch)
	gives(watch->index == count && watch->at == count && watch->width == LIMIT + 1)
	gives(NUMBER_DEFLATE(lengths, count))
	gives(NUMBERS_RIGHT(codes, lengths, count))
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
		keeps(NUMBERS_RIGHT(codes, lengths, i))
		keeps(whichever(writer_symbol, count, writer_symbol < i || (!watch->seen &&
			reference[NUMBER_LENGTH(input)] == watch->first + watch->earlier)))
		lessens(count - i)
	)
	{
		const unsigned length = lengths[i] % (LIMIT + 1);
		codes[i] = reversed(length ? next[length]++ << (16 - length) : 0);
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

/* A row of one pixel has no matches. With the fixed code, five literals,
 * the end and the block header take 50 to 55 bits. A dynamic header alone
 * takes at least 65 bits (among at most six symbols one has length 1 or 2,
 * so the header must give at least 16 lengths for its own code). */
void
deflate_pixel(uint8_t *out, const uint8_t *row)
{
	uint64_t bits = 3;  /* A last block with the fixed code */
	int used = 3;
	for (int i = 0; i < 5; i++)
	LOOP(writes(i, used, bits) keeps(i >= 0 && i <= 5 && used >= 3 && used <= 3 + 9 * i && IN_BITS(bits, used)) lessens(5 - i))
	{
		const unsigned b = row[i], code = b < 144 ? (48 + b) << 8 : (256 + b) << 7;
		bits |= (uint64_t) reversed(code) << used;
		used += b < 144 ? 8 : 9;
	}
	/* The end and padding are zeros. The block always takes seven bytes. */
	out[0] = 0x78;
	out[1] = 0x5e;
	memcpy(out + 2, &bits, 7);
	const uint32_t check = __builtin_bswap32(adler_of(1, row, 5));
	memcpy(out + 9, &check, 4);
}

/* These read an entry of a table. The proofs learn that it is right if all of them
 * are (see "choose" in contracts.h). */

/* Proof: choose */
INLINE uint32_t
number_at(const uint16_t *codes, const uint8_t *lengths, unsigned i, unsigned n)
PROMISE(
	needs(n <= SYMBOLS && i < n && object(codes, 2 * n) && object(lengths, n) && NUMBERS_RIGHT(codes, lengths, n) && choose(any_symbol, i))
	writes()
	gives(returned == codes[i] && IN_BITS(returned, lengths[i] % (LIMIT + 1)))
)
{
	(void) lengths, (void) n;
	return codes[i];
}

/* Proof: choose */
INLINE uint64_t
entry_at(const uint64_t *table, unsigned i, unsigned n, unsigned most)
PROMISE(
	needs(n <= 4096 && i < n && object(table, 8 * n) && ENTRIES_RIGHT(table, n, most) && choose(any_symbol, i))
	writes()
	gives(returned == table[i] && TOP_RIGHT(returned, most))
)
{
	(void) n, (void) most;
	return table[i];
}

/* The same for the lengths of the codes for lengths
 * Proof: choose */
INLINE unsigned
length_at(const uint8_t *lengths, unsigned i, unsigned n, unsigned most)
PROMISE(
	needs(n <= SYMBOLS && i < n && object(lengths, n) && whichever(any_symbol, n, lengths[any_symbol] <= most) && choose(any_symbol, i))
	writes()
	gives(returned == lengths[i] && returned <= most)
)
{
	(void) n, (void) most;
	return lengths[i];
}

/* Prepare what write_sequences() adds to the output for each literal, length and
 * distance. The extra bits of a length are already in there, but there is
 * still a gap for those of a distance. */
#define DISTANCES_RIGHT(c, l, n) whichever(any_symbol, n, !((l)->distances[any_symbol] % (LIMIT + 1)) || \
	GAP_RIGHT((c)->distances[any_symbol], any_symbol))
/* An entry has the codeword of its symbol, which codes_from() has numbered, and behind that the
 * extra bits. This is about any symbol. For a length, it's also about any value of its extra bits:
 * the entry for the length that a reader gets from both has them. */
#define ENTRY_IS(entry, n, value) (WIDTH_OF(entry) == (n) && TOP_BITS(entry, n) == (value))
#define WORD_LENGTH(lengths) ((lengths)[writer_symbol] % (LIMIT + 1))
#define LITERALS_SAID(c, l, n) whichever(writer_symbol, n, ENTRY_IS((c)->literals[writer_symbol], WORD_LENGTH((l)->symbols), coded->word))
#define LENGTHS_SAID(c, l, n) whichever(any_symbol, n, !LENGTH_MEANS(writer_symbol, any_symbol) || !WORD_LENGTH((l)->symbols) || \
	ENTRY_IS((c)->lengths[any_symbol], WORD_LENGTH((l)->symbols) + LENGTH_EXTRA(writer_symbol), \
	coded->word | (uint64_t) (any_symbol - LENGTH_FROM(writer_symbol)) << WORD_LENGTH((l)->symbols)))
#define DISTANCES_SAID(c, l, n) whichever(writer_symbol, n, !WORD_LENGTH((l)->distances) || \
	ENTRY_IS((c)->distances[writer_symbol], WORD_LENGTH((l)->distances) + EXTRA_BITS(writer_symbol), distant->word))
/* The number in the order of the format */
#define WORD_SAID(watch, lengths, n) whichever(writer_symbol, n, (watch)->seen && \
	(watch)->word == NUMBER_REVERSE((watch)->first + (watch)->earlier, NUMBER_LENGTH(lengths)))
/* Proof: no-tables */
static void
make_entries(Codes *c, const Lengths *l NUMBER_PROOF(, NumberWatch *coded, NumberWatch *distant))
PROMISE(
	needs(object(c, sizeof(Codes)) && object(l, sizeof(Lengths)) && object(coded, sizeof(*coded)) && object(distant, sizeof(*distant)))
	writes(whole(c), *coded, *distant)
	gives(WORD_SAID(coded, l->symbols, SYMBOLS) && WORD_SAID(distant, l->distances, DISTANCES))
	gives(LITERALS_SAID(c, l, LITERALS))
	gives(LENGTHS_SAID(c, l, LITERALS))
	gives(DISTANCES_SAID(c, l, DISTANCES))
	gives(whichever(writer_symbol, SYMBOLS, writer_symbol != STOP || (c->stop == coded->word && c->stop_length == WORD_LENGTH(l->symbols))))
	gives(c->stop_length <= LIMIT && IN_BITS(c->stop, c->stop_length))
	gives(ENTRIES_RIGHT(c->literals, LITERALS, LIMIT))
	gives(ENTRIES_RIGHT(c->lengths, LITERALS, LIMIT + 5))
	gives(DISTANCES_RIGHT(c, l, DISTANCES))
)
{
	uint16_t codes[SYMBOLS];
	codes_from(l->symbols, SYMBOLS, codes NUMBER_PROOF(, coded));
	for (int i = 0; i < LITERALS; i++)
	LOOP(
		writes(i, bytes(c->literals, sizeof(c->literals)))
		keeps(i >= 0 && i <= LITERALS && ENTRIES_RIGHT(c->literals, i, LIMIT))
		keeps(LITERALS_SAID(c, l, i))
		lessens(LITERALS - i)
	) {
		const int length = l->symbols[i] % (LIMIT + 1);
		c->literals[i] = length ? CODE(number_at(codes, l->symbols, i, SYMBOLS), length) : 0;
	}
	const uint32_t stop = number_at(codes, l->symbols, STOP, SYMBOLS);
	for (int i = 0; i < LITERALS; i++)
	LOOP(
		writes(i, bytes(c->lengths, sizeof(c->lengths)))
		keeps(i >= 0 && i <= LITERALS && ENTRIES_RIGHT(c->lengths, i, LIMIT + 5))
		keeps(LENGTHS_SAID(c, l, i))
		lessens(LITERALS - i)
	) {
		int more;
		const int symbol = length_symbol(i, &more), length = l->symbols[symbol] % (LIMIT + 1);
		c->lengths[i] = length ? CODE(number_at(codes, l->symbols, symbol, SYMBOLS) | (i & ((1 << more) - 1)) << length, length + more) : 0;
	}
	codes_from(l->distances, DISTANCES, codes NUMBER_PROOF(, distant));
	for (int i = 0; i < DISTANCES; i++)
	LOOP(
		writes(i, bytes(c->distances, sizeof(c->distances)))
		keeps(i >= 0 && i <= DISTANCES && DISTANCES_RIGHT(c, l, i))
		keeps(DISTANCES_SAID(c, l, i))
		lessens(DISTANCES - i)
	) {
		const int length = l->distances[i] % (LIMIT + 1);
		c->distances[i] = length ? CODE(number_at(codes, l->distances, i, DISTANCES), length + distance_bits(i)) : 0;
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
/* In promises: the code for the lengths has at most seven bits for each of them, and each run
 * has as many extra bits as its symbol says. */
anything(any_run);
#define RUN_BITS(symbol) ((symbol) == AGAIN ? 2 : (symbol) == ZERO_RUN ? 3 : (symbol) == LONG_ZERO_RUN ? 7 : 0)
#define RUNS_RIGHT(h, n) whichever(any_run, n, IN_BITS((h)->extra[any_run], RUN_BITS((h)->symbol[any_run] % 32)))
#define HEADER_LENGTHS(h) whichever(any_symbol, CODE_LENGTHS, (h)->lengths[any_symbol] <= 7)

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
	gives(RUNS_RIGHT(h, h->count) && HEADER_LENGTHS(h))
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
		keeps(i >= 0 && i <= n && h->count >= 0 && h->count <= i && RUNS_RIGHT(h, h->count))
		lessens(n - i)
	) {
		const int length = all[i] % AGAIN, most = length ? 6 : 138; /* for one symbol */
		int same = 1, symbol = length, extra = 0;
		/* A small block can leave most of the alphabet unused. */
		if (!length)
			while (same < most && i + same + 16 <= n && !wasm_v128_any_true(wasm_v128_load(all + i + same)))
			LOOP(writes(same) keeps(same > 0 && same <= n - i) lessens(n - same))
				same += 16;
		while (same < most && i + same < n && all[i + same] == length)
		LOOP(writes(same) keeps(same >= 1 && same <= n - i && (!length || same <= most)) lessens(n - i - same))
			same++;
		if (!length && same >= 3) {
			same = same < most ? same : most;
			symbol = same < 11 ? ZERO_RUN : LONG_ZERO_RUN;
			extra = same - (same < 11 ? 3 : 11);
		}
		else if (i && all[i - 1] == length && same >= 3) {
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

/* Proof: choose */
INLINE unsigned
extra_at(const Header *h, int i)
PROMISE(
	needs(object(h, sizeof(Header)) && i >= 0 && i < h->count && h->count <= SYMBOLS + DISTANCES && RUNS_RIGHT(h, h->count) && choose(any_run, i))
	writes()
	gives(IN_BITS(returned, RUN_BITS(h->symbol[i] % 32)))
)
{
	return h->extra[i];
}

static void
write_trees(Bits *b, const Header *h)
PROMISE(
	needs(object(b, sizeof(Bits)) && BITS(b, PACKED / 2 + 1) && object(h, sizeof(Header)))
	needs(h->count >= 0 && h->count <= SYMBOLS + DISTANCES && h->symbols > STOP && h->symbols <= USED_SYMBOLS)
	needs(h->distances >= 1 && h->distances <= DISTANCES && h->listed >= 4 && h->listed <= CODE_LENGTHS)
	needs(RUNS_RIGHT(h, h->count) && HEADER_LENGTHS(h))
	writes(NEW_BITS(b))
	gives(b->count <= 7 && b->size <= PACKED)
)
{
	uint16_t codes[CODE_LENGTHS];
	add_bits(b, (h->symbols - 257) | (h->distances - 1) << 5 | (h->listed - 4) << 10, 14);
	for (int i = 0; i < h->listed; i++)
	LOOP(writes(i, NEW_BITS(b)) keeps(i >= 0 && i <= h->listed && b->count <= 7 && b->size <= PACKED / 2 + 5 + i) lessens(h->listed - i))
		add_bits(b, length_at(h->lengths, header_order[i] % CODE_LENGTHS, CODE_LENGTHS, 7), 3);
	codes_from(h->lengths, CODE_LENGTHS, codes NUMBER_NOTE);
	for (int i = 0; i < h->count; i++)
	LOOP(writes(i, NEW_BITS(b)) keeps(i >= 0 && i <= h->count && b->count <= 7 && b->size <= PACKED / 2 + 24 + 4 * i) lessens(h->count - i)) {
		const int symbol = h->symbol[i] % 32 < CODE_LENGTHS ? h->symbol[i] % 32 : 0, length = length_at(h->lengths, symbol, CODE_LENGTHS, 7) % 8;
		add_bits(b, number_at(codes, h->lengths, symbol, CODE_LENGTHS) | extra_at(h, i) << length, length + header_bits(symbol));
	}
}

/* ---- Statistics ---- */

void
clear_block(Block *b)
{
	b->literal_count = b->count = b->run = b->first_literal = b->first = b->counted = b->listed = 0;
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

/* How many bits all literals and lengths take together, with their own code */
uint32_t
symbols_size(const uint32_t *literals, const uint32_t *matches)
{
	uint32_t symbols[SYMBOLS] = { 0 }, sum = 0;
	uint8_t lengths[SYMBOLS];
	int more;
	memcpy(symbols, literals, LITERALS * sizeof(*symbols));
	symbols[STOP] = 1;
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, whole(symbols), sum, more) {
		symbols[length_symbol(i, &more)] += matches[i];
		sum += more * matches[i];
	}
	code_lengths(symbols, USED_SYMBOLS, LIMIT, lengths);
	for (int i = 0; i < USED_SYMBOLS; i++) COUNTS(i, USED_SYMBOLS, sum)
		sum += symbols[i] * lengths[i];
	return sum;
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

#ifdef CBMC
/* A fact for a proof: a number of uses which is far from an overflow
 * Proof: choose */
INLINE void
few_uses(const Uses *u, unsigned symbol, size_t most)
PROMISE(
	needs(object(u, sizeof(Uses)) && symbol < DISTANCES + 2 && whichever(any_symbol, DISTANCES + 2, u->distances[any_symbol] <= most))
	needs(choose(any_symbol, symbol))
	writes()
	gives(u->distances[symbol] <= most)
)
{
	(void) u, (void) symbol, (void) most;
}
#endif

/* Proof: z3 */
void
count_uses(Block *b)
{
	Uses *const u = &b->uses;
	const size_t n = b->literal_count - b->counted;
	count_bytes(u->literals, b->literals + b->counted, n, SAMPLE);
	b->sampled |= step_for(n, SAMPLE) > 1;
	b->counted = b->literal_count;
	for (size_t i = b->listed; i < b->count; i++)
	LOOP(
		writes(i, bytes(u->lengths, sizeof(u->lengths)), bytes(u->distances, sizeof(u->distances)))
		keeps(i >= entered(i) && i <= b->count && USES_KNOWN(b, i))
		lessens(b->count - i)
	) {
		only_proof(few_uses(u, b->list[i].distance % (DISTANCES + 2), i);)
		u->lengths[b->list[i].length]++;
		u->distances[b->list[i].distance % (DISTANCES + 2)]++;
	}
	b->listed = b->count;
}

/* 256 * log2(x), or less, but not by 24 */
INLINE vec
logs_of(vec x)
{
	/* The exponent of a float and the first bits behind it are a line from one power of two to the
	 * next. The logarithm is above it by up to 0.0861. */
	return wasm_i32x4_sub(wasm_i32x4_shr(wasm_f32x4_convert_i32x4(x), 15), SPLAT32(127 << 8));
}

/* No code for these symbols takes fewer bits: their entropy. `all` is how many there are, also
 * others that share the code. */
static uint32_t
entropy_of(const uint32_t *uses, int n, uint32_t all)
PROMISE(needs(n >= 0 && n <= LITERALS && n % 4 == 0 && object(uses, 4 * n)) writes())
{
	const vec most = wasm_i32x4_sub(logs_of(wasm_i32x4_splat(all)), SPLAT32(24));
	vec sum = SPLAT32(0);
	for (int i = 0; i < n; i += 4)
	LOOP(writes(i, sum) keeps(i >= 0 && i <= n && i % 4 == 0) lessens(n - i)) {
		const vec u = wasm_v128_load(uses + i);
		sum = wasm_i32x4_add(sum, wasm_i32x4_mul(u, wasm_i32x4_max(wasm_i32x4_sub(most, logs_of(u)), SPLAT32(0))));
	}
	sum = wasm_i32x4_add(sum, wasm_i32x4_shuffle(sum, sum, 2, 3, 0, 1));
	sum = wasm_i32x4_add(sum, wasm_i32x4_shuffle(sum, sum, 1, 0, 3, 2));
	const uint32_t bits = (uint32_t) wasm_i32x4_extract_lane(sum, 0) / 256;
	return bits;
}

size_t
least_bits(const Block *b, const uint32_t *literals)
{
	const Uses *const u = &b->uses;
	uint32_t lengths[32] = { 0 };
	size_t more = 0;
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, more, whole(lengths)) {
		int extra;
		lengths[(length_symbol(i, &extra) - LITERALS) & 31] += u->lengths[i];
		more += extra * u->lengths[i];
	}
	for (int i = 0; i < DISTANCES; i++) COUNTS(i, DISTANCES, more)
		more += distance_bits(i) * u->distances[i];
	/* No code is shorter than one bit either. */
	const uint32_t all = b->counted + b->listed, known = b->listed;
	const uint32_t first = entropy_of(literals, LITERALS, all) + entropy_of(lengths, 32, all);
	const uint32_t second = entropy_of(u->distances, DISTANCES + 2, known);
	return more + (first > all ? first : all) + (second > known ? second : known);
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
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, size)
		size += symbols[i] * l->symbols[i];
	for (int i = LITERALS; i < SYMBOLS; i++) COUNTS(i, SYMBOLS, size)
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
	needs(object(pairs, 8 * PAIRS) && object(literals, 8 * LITERALS) && ENTRIES_RIGHT(literals, LITERALS, LIMIT))
	writes(whole(pairs))
	gives(PAIR_DONE(PAIRS) && ENTRIES_RIGHT(pairs, PAIRS, 2 * LIMIT))
)
{
	uint64_t codes[2 * NEAR], lengths[2 * NEAR];
	for (int i = 0; i < 2 * NEAR; i++)
	LOOP(
		writes(i, whole(codes), whole(lengths))
		keeps(i >= 0 && i <= 2 * NEAR && PAIR_READY(i))
		lessens(2 * NEAR - i)
	) {
		const uint64_t code = entry_at(literals, (i - NEAR) & 255, LITERALS, LIMIT);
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

#define LITERAL(literals, i) entry_at(literals, i, LITERALS, LIMIT)

/* Only in proofs, the functions that add codes also get the place of their literals or their match
 * in the block. It comes from the same pointer. See proofs/memory/block.h. */
#ifdef CBMC
#define AND_PLACE , size_t place
/* Both parts of the lookup reach the fast path, including on a failed attempt. */
typedef struct {
	const uint64_t *table;
	uint64_t places;
} PairRead;
#define RECORD_PAIRS(x) , x
#define AT(p, start) p, (size_t) ((p) - (start))
#define AT_NEXT(p, n) p, n
#define AT_PLACE(p, start) p, place + (size_t) ((p) - (start))
#else
#define AND_PLACE
#define RECORD_PAIRS(x)
#define AT(p, start) p
#define AT_PLACE(p, start) p
#endif

/* Write four literals. Their codes are joined first, so only one step of four depends
 * on what came before. */
INLINE uint8_t *
append_four(uint8_t *to, const uint8_t *from AND_PLACE, const uint64_t *literals, uint64_t *bits, unsigned *count)
PROMISE(
	needs(object(to, 32) && object(from, 4) && object(literals, 8 * LITERALS) && object(bits, 8) && object(count, 4) && *count <= 7)
	needs(ENTRIES_RIGHT(literals, LITERALS, LIMIT) && NEXT_LITERALS(place, 4))
	writes(whole(to), *bits, *count, written.literal)
	gives(within(to, returned, to + 28) && *count <= 7 && written.literal == before(written.literal) + 4)
)
{
	only_proof(written_literals(4);)
	uint32_t x;
	memcpy(&x, from, 4);
	const uint64_t code1 = LITERAL(literals, x & 255), code2 = LITERAL(literals, x >> 8 & 255), code3 = LITERAL(literals, x >> 16 & 255), code4 = LITERAL(literals, x >> 24);
	const unsigned length = (unsigned) (code1 + code2) + (unsigned) (code3 + code4);
	if (length > MOST_BITS) {
		to = append_code(to, code1, bits, count);
		to = append_code(to, code2, bits, count);
		to = append_code(to, code3, bits, count);
		return append_code(to, code4, bits, count);
	}
	WORD_CHECK(*count + length <= 58, "room for four literals at once");
	uint64_t all = code1 >> (code2 & 63) | code2;
	all = all >> (code3 & 63) | code3;
	all = all >> (code4 & 63) | code4;
	*bits = *bits >> length | all;
	*count += length;
	WRITE_BITS(to, *bits, *count);
	return to;
}

/* The place is in bytes.
 * Proof: choose */
INLINE uint64_t
pair_at(const uint64_t *pairs, unsigned place)
PROMISE(
	needs(object(pairs, 8 * PAIRS) && ENTRIES_RIGHT(pairs, PAIRS, 2 * LIMIT) && choose(any_symbol, place / 8 % PAIRS))
	writes()
	gives(TOP_RIGHT(returned, 2 * LIMIT))
)
{
	return *(const uint64_t *) ((const uint8_t *) pairs + (place & 8 * (PAIRS - 1)));
}

/* Write eight literals as four pairs, or return NULL if these are too long. Each 16 bits
 * of `at` are the place of a pair, in bytes. */
INLINE uint8_t *
append_pairs(uint8_t *to, uint64_t at, const uint64_t *pairs, uint64_t *bits, unsigned *count RECORD_PAIRS(PairRead *read))
PROMISE(
	needs(object(to, 8) && object(pairs, 8 * PAIRS) && object(bits, 8) && object(count, 4) && *count <= 7)
	needs(ENTRIES_RIGHT(pairs, PAIRS, 2 * LIMIT) && NEXT_LITERALS(written.literal, 8))
	needs(object(read, sizeof(PairRead)))
	writes(whole(to), *bits, *count, written.literal, *read)
	gives(read->table == pairs && read->places == at)
	gives(*count <= 7 && (returned == NULL || within(to, returned, to + 7)))
	gives(written.literal == before(written.literal) + (returned ? 8 : 0))
)
{
	only_proof(read->table = pairs; read->places = at;)
	const uint64_t code1 = pair_at(pairs, at), code2 = pair_at(pairs, at >> 16), code3 = pair_at(pairs, at >> 32), code4 = pair_at(pairs, at >> 48);
	const unsigned length1 = (unsigned) (code1 + code2), length2 = (unsigned) (code3 + code4);
	if (length1 + length2 > MOST_BITS)
		return NULL;
	WORD_CHECK(*count + length1 + length2 <= 58, "room for four pairs at once");
	only_proof(written_literals(8);)
	const uint64_t first = code1 >> (code2 & 63) | code2, second = code3 >> (code4 & 63) | code4;
	*bits = *bits >> (length1 + length2) | first >> (length2 & 63) | second;
	*count += length1 + length2;
	WRITE_BITS(to, *bits, *count);
	return to;
}

/* Write up to three literals. */
INLINE uint8_t *
append_few(uint8_t *to, const uint8_t *from AND_PLACE, size_t n, const uint64_t *literals, uint64_t *bits, unsigned *count)
PROMISE(
	needs(n <= 3 && object(to, 24) && object(from, n) && object(literals, 8 * LITERALS) && object(bits, 8) && object(count, 4) && *count <= 7)
	needs(ENTRIES_RIGHT(literals, LITERALS, LIMIT) && NEXT_LITERALS(place, n))
	writes(whole(to), *bits, *count, written.literal)
	gives(within(to, returned, to + 21) && *count <= 7 && written.literal == before(written.literal) + n)
)
{
	only_proof(written_literals(n);)
	switch (n) {
	case 3: to = append_code(to, LITERAL(literals, *from++), bits, count); /* fall through */
	case 2: to = append_code(to, LITERAL(literals, *from++), bits, count); /* fall through */
	case 1: to = append_code(to, LITERAL(literals, *from), bits, count);
	}
	return to;
}

/* In promises: the code of a length with its extra bits, that of a distance, and the extra bits
 * for its gap */
#define MATCH_RIGHT(s, c) (SEQUENCE_RIGHT(s) && TOP_RIGHT((c)->lengths[(s).length], LIMIT + 5) && \
	GAP_RIGHT((c)->distances[(s).distance], (s).distance))
#define MATCHES_RIGHT(b, c) whichever(any_sequence, (b)->count, any_sequence < (b)->first || MATCH_RIGHT((b)->list[any_sequence], c))

/* Write a match. */
INLINE uint8_t *
append_match(uint8_t *to, const Sequence *s AND_PLACE, const Codes *c, uint64_t *bits, unsigned *count)
PROMISE(
	needs(object(to, 8) && object(s, sizeof(Sequence)) && object(c, sizeof(Codes)) && object(bits, 8) && object(count, 4) && *count <= 7)
	needs(MATCH_RIGHT(*s, c) && NEXT_MATCH(place))
	writes(whole(to), *bits, *count, written.sequence)
	gives(within(to, returned, to + 7) && *count <= 7 && written.sequence == before(written.sequence) + 1)
)
{
	only_proof(written_match();)
	ADD_CODE(*bits, *count, c->lengths[s->length]);
	const uint64_t distance = c->distances[s->distance % (DISTANCES + 2)] | (uint64_t) s->more << 32;
	return append_code(to, distance, bits, count);
}

#ifdef CBMC

/* What these four functions write is one code after the other. The promises read the
 * symbols and the tables themselves, and nothing that the writer has found.
 * Proof: inline append_four append_code entry_at */
uint8_t *
deflate_four(uint8_t *to, const uint8_t *from, const uint64_t *literals, uint64_t *bits, unsigned *count)
PROMISE(
	needs(object(to, 32) && object(from, 4) && object(literals, 8 * LITERALS) && object(bits, 8) && object(count, 4) && *count <= 7)
	needs(FOUR_RIGHT(LITERAL_AT(0), LITERAL_AT(1), LITERAL_AT(2), LITERAL_AT(3), LIMIT))
	writes(bytes(to, 32), *bits, *count, written.literal)
	gives(FOUR_BITS_IN_ORDER(LITERAL_AT(0), LITERAL_AT(1), LITERAL_AT(2), LITERAL_AT(3)))
)
{
	return append_four(to, AT_NEXT(from, written.literal), literals, bits, count);
}

#ifndef SHORT_COUNT
#define SHORT_COUNT n
#endif
/* Proof: inline append_few append_code entry_at; cases SHORT_COUNT:4; z3 */
uint8_t *
deflate_few(uint8_t *to, const uint8_t *from, size_t n, const uint64_t *literals, uint64_t *bits, unsigned *count)
PROMISE(
	needs(n == SHORT_COUNT && n <= 3 && object(to, 24) && object(from, SHORT_COUNT) && object(literals, 8 * LITERALS))
	needs(object(bits, 8) && object(count, 4) && *count <= 7 && FOUR_RIGHT(SHORT_AT(0), SHORT_AT(1), SHORT_AT(2), 0ull, LIMIT))
	writes(bytes(to, 24), *bits, *count, written.literal)
	gives(FOUR_BITS_IN_ORDER(SHORT_AT(0), SHORT_AT(1), SHORT_AT(2), 0ull))
)
{
	return append_few(to, AT_NEXT(from, written.literal), SHORT_COUNT, literals, bits, count);
}

/* Proof: inline append_pairs pair_at */
uint8_t *
deflate_pairs(uint8_t *to, uint64_t at, const uint64_t *pairs, uint64_t *bits, unsigned *count)
PROMISE(
	needs(object(to, 8) && object(pairs, 8 * PAIRS) && object(bits, 8) && object(count, 4) && *count <= 7)
	needs(FOUR_RIGHT(PAIR_AT(0), PAIR_AT(1), PAIR_AT(2), PAIR_AT(3), 2 * LIMIT))
	writes(bytes(to, 8), *bits, *count, written.literal)
	gives(FOURTH_END(PAIR_AT(0), PAIR_AT(1), PAIR_AT(2), PAIR_AT(3)) - HELD_BITS > MOST_BITS ?
		returned == NULL && *count == HELD_BITS && *bits == before(*bits) :
		FOUR_BITS_IN_ORDER(PAIR_AT(0), PAIR_AT(1), PAIR_AT(2), PAIR_AT(3)))
	gives(returned != NULL || (to[0] == before(to[0]) && to[1] == before(to[1]) && to[2] == before(to[2]) && to[3] == before(to[3]) &&
		to[4] == before(to[4]) && to[5] == before(to[5]) && to[6] == before(to[6]) && to[7] == before(to[7])))
)
{
	return append_pairs(to, at, pairs, bits, count, &(PairRead){ 0 });
}

/* Proof: inline append_match append_code */
uint8_t *
deflate_match(uint8_t *to, const Sequence *s, const Codes *c, uint64_t *bits, unsigned *count)
PROMISE(
	needs(object(to, 8) && object(s, sizeof(Sequence)) && object(c, sizeof(Codes)) && object(bits, 8) && object(count, 4) && *count <= 7)
	needs(MATCH_RIGHT(*s, c))
	writes(bytes(to, 8), *bits, *count, written.sequence)
	gives(MATCH_BITS_IN_ORDER)
)
{
	return append_match(to, AT_NEXT(s, written.sequence), c, bits, count);
}
#endif

/* Write groups of eight literals until fewer are left or the buffer is full. Returns how
 * many it wrote.
 * Proof: values; bytewise; z3 */
STEP size_t
write_pairs(const uint8_t *from AND_PLACE, size_t n, const Codes *c, const uint64_t *pairs, Bits *o)
PROMISE(
	needs(NEXT_LITERALS(place, n) && place <= LITERAL_ROOM)
	needs(n >= LONG_RUN && n <= LITERAL_ROOM && object(from, n) && object(c, sizeof(Codes)) && object(pairs, 8 * PAIRS))
	needs(ENTRIES_RIGHT(c->literals, LITERALS, LIMIT) && ENTRIES_RIGHT(pairs, PAIRS, 2 * LIMIT))
	needs(PAIRS_OF(pairs, c->literals, PAIRS))
	needs(object(o, sizeof(Bits)) && BITS(o, PACKED + SPARE / 2))
	writes(NEW_BITS(o), written.literal)
	gives(written.literal == before(written.literal) + returned)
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
		writes(from, to, bits, count, whole(o->packed), written.literal)
		keeps(together(from, start) && moved(from, start) <= n && moved(from, start) % 8 == 0)
		keeps(written.literal == place + moved(from, start))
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
			PairRead read;
#endif
			uint8_t *const behind = append_pairs(to, at, pairs, &bits, &count RECORD_PAIRS(&read));
			only_proof(
				__CPROVER_assert(read.table == pairs && read.places == at && PAIRS_OF(pairs, c->literals, PAIRS),
					"the four pairs still use the literal codes of this block");
			)
			if (behind) {
				to = behind;
				continue;
			}
		}
		to = append_four(to, AT_PLACE(from, start), c->literals, &bits, &count);
		to = append_four(to, AT_PLACE(from + 4, start), c->literals, &bits, &count);
	}
	o->size = to - o->packed;
	o->bits = bits;
	o->count = count;
	return from - start;
}

/* A fact for a proof: this match is right if all of them are.
 * Proof: choose */
INLINE void
match_known(const Block *b, const Codes *c, size_t i)
PROMISE(
	needs(object(b, sizeof(Block)) && object(b->list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && object(c, sizeof(Codes)))
	needs(i >= b->first && i < b->count && b->count <= SEQUENCES + MORE_SEQUENCES && MATCHES_RIGHT(b, c) && choose(any_sequence, i))
	writes()
	gives(MATCH_RIGHT(b->list[i], c))
)
{
	(void) b, (void) c, (void) i;
}

/* Write literals and matches until the buffer is full, or everything is done.
 * Proof: z3 */
STEP void
write_some(Block *b, const Codes *c, const uint64_t *pairs, Progress *p)
PROMISE(
	needs(object(b, sizeof(Block)) && BLOCK(b) && BITS(&b->bits, PACKED) && object(c, sizeof(Codes)) && object(p, sizeof(Progress)))
	needs(pairs == NULL || (object(pairs, 8 * PAIRS) && ENTRIES_RIGHT(pairs, PAIRS, 2 * LIMIT)))
	needs(pairs == NULL || PAIRS_OF(pairs, c->literals, PAIRS))
	needs(ENTRIES_RIGHT(c->literals, LITERALS, LIMIT) && MATCHES_RIGHT(b, c))
	needs(p->literal <= b->literal_count && p->run <= b->literal_count - p->literal && p->sequence >= b->first && p->sequence <= b->count)
	needs(WRITTEN_UP_TO(p))
	writes(*p, NEW_BITS(&b->bits), written)
	gives(WRITTEN_UP_TO(p))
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
		writes(to, from, s, bits, count, run, NEW_BITS(o), written)
		keeps(moved(from, b->literals) == written.literal && moved(s, b->list) == sizeof(Sequence) * written.sequence)
		keeps(written.until == written.literal + run && written.sequence <= b->count)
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
			const size_t n = write_pairs(AT(from, b->literals), run, c, pairs, o);
			to = o->packed + o->size;
			bits = o->bits;
			count = o->count;
			from += n;
			run -= n;
		}
		for (; run >= 4 && to < full; run -= 4, from += 4)
		LOOP(
			writes(run, from, to, bits, count, whole(o->packed), written.literal)
			keeps(moved(from, b->literals) == written.literal && written.until == written.literal + run)
			keeps(together(from, b->literals) && moved(from, b->literals) + run <= b->literal_count)
			keeps(moved(from, b->literals) >= p->literal && run <= entered(run))
			keeps(run == entered(run) ? to == entered(to) && from == entered(from) : moved(from, b->literals) > p->literal)
			keeps(count <= 7 && together(to, o->packed) && moved(to, o->packed) <= PACKED + SPARE / 2)
			lessens(run)
		) {
			remember(from, b->literals);
			remember(to, o->packed);
			to = append_four(to, AT(from, b->literals), c->literals, &bits, &count);
		}
		remember(from, b->literals);
		remember(to, o->packed);
		if (to >= full)
			break;
		to = append_few(to, AT(from, b->literals), run, c->literals, &bits, &count);
		from += run;
		run = 0;
		if (s == end)
			break;
		match_known(b, c, s - b->list);
		to = append_match(to, AT(s, b->list), c, &bits, &count);
		s++;
		only_proof(written_run(b);)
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
 * needs the exact count as well. Its prefix sums start with the first
 * literal and each step uses the original list, including the distance symbol.
 * There may be a final run with no match after it. */
typedef struct {
	size_t sum[SEQUENCES + MORE_SEQUENCES + 1], bad;
} RunRecord;

#define RUN_PREFIX(b, r, n) ((r)->sum[(b)->first] == (b)->first_literal && (r)->sum[n] <= ((n) + 1) * LITERAL_ROOM && \
	(r)->bad <= (b)->count && ((r)->bad == (b)->count || ((r)->bad < (n) && (b)->list[(r)->bad].distance >= DISTANCES)) && \
	whichever(writer_input, n, writer_input < (b)->first || ((r)->sum[writer_input] <= (writer_input + 1) * LITERAL_ROOM && \
		(r)->sum[writer_input + 1] == (r)->sum[writer_input] + (b)->list[writer_input].literals && \
		((r)->bad < (b)->count || (b)->list[writer_input].distance < DISTANCES))))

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
	r->sum[b->first] = b->first_literal;
	for (size_t i = b->first; i < b->count; i++)
	LOOP(
		writes(i, *r)
		keeps(i >= b->first && i <= b->count && RUN_PREFIX(b, r, i))
		lessens(b->count - i)
	) {
		if (b->list[i].distance >= DISTANCES)
			r->bad = i;
		r->sum[i + 1] = r->sum[i] + b->list[i].literals;
	}
	return r->bad == b->count && r->sum[b->count] + b->run == b->literal_count;
}
#endif

/* The symbol of any sequence, for "choose" */
#define ANY_LENGTH(b) (any_sequence >= 0 && any_sequence < (b)->count ? (b)->list[any_sequence].length : any_symbol)
#define ANY_DISTANCE(b) (any_sequence >= 0 && any_sequence < (b)->count ? (b)->list[any_sequence].distance : any_symbol)
/* The distance of each sequence that will be written has a code. */
#define DISTANCES_CODED(b, lengths) whichever(any_sequence, (b)->count, any_sequence < (b)->first || (lengths)[(b)->list[any_sequence].distance] % (LIMIT + 1) != 0)

/* Facts for a proof: what is true for all symbols of a table is so for those of all
 * sequences. */

/* Proof: choose */
INLINE void
lengths_known(const Block *b, const Codes *c)
PROMISE(
	needs(object(b, sizeof(Block)) && BLOCK(b) && object(c, sizeof(Codes)))
	needs(ENTRIES_RIGHT(c->lengths, LITERALS, LIMIT + 5) && choose(any_symbol, ANY_LENGTH(b)))
	writes()
	gives(whichever(any_sequence, b->count, TOP_RIGHT(c->lengths[b->list[any_sequence].length], LIMIT + 5)))
)
{
	(void) b, (void) c;
}

/* Proof: choose */
INLINE void
distances_known(const Block *b, const Codes *c, const Lengths *l)
PROMISE(
	needs(object(b, sizeof(Block)) && BLOCK(b) && object(c, sizeof(Codes)) && object(l, sizeof(Lengths)))
	needs(DISTANCES_CODED(b, l->distances) && DISTANCES_RIGHT(c, l, DISTANCES) && choose(any_symbol, ANY_DISTANCE(b)))
	writes()
	gives(whichever(any_sequence, b->count, any_sequence < b->first || GAP_RIGHT(c->distances[b->list[any_sequence].distance], b->list[any_sequence].distance)))
)
{
	(void) b, (void) c, (void) l;
}

/* A distance that occurs in the block has a code.
 * Proof: choose */
INLINE void
distances_coded(const Block *b, const uint8_t *lengths)
PROMISE(
	needs(object(b, sizeof(Block)) && COUNTED_BLOCK(b) && b->listed == b->count && object(lengths, DISTANCES))
	needs(whichever(any_symbol, DISTANCES, lengths[any_symbol] <= LIMIT && (!b->uses.distances[any_symbol] || lengths[any_symbol])))
	needs(choose(any_symbol, ANY_DISTANCE(b)))
	writes()
	gives(DISTANCES_CODED(b, lengths))
)
{
	(void) b, (void) lengths;
}

/* A block ends with this code, when all others are there. */
INLINE void
append_end(Bits *b, const Codes *c)
PROMISE(
	needs(object(b, sizeof(Bits)) && BITS(b, PACKED + SPARE - 8) && object(c, sizeof(Codes)) && c->stop_length <= LIMIT && IN_BITS(c->stop, c->stop_length))
	needs(written.literal == written.until)
	writes(NEW_BITS(b), written.ended)
	gives(b->count <= 7 && b->size <= before(b->size) + 4 && written.ended)
)
{
	only_proof(written_end();)
	add_bits(b, c->stop, c->stop_length);
}

/* Proof: z3 */
static int
write_sequences(Block *b, const Lengths *l)
PROMISE(
	needs(object(b, sizeof(Block)) && BLOCK(b) && BITS(&b->bits, PACKED) && object(b->bits.to, sizeof(Output)) && object(l, sizeof(Lengths)))
	needs(DISTANCES_CODED(b, l->distances))
	writes(NEW_FILE(&b->bits), written)
	gives(!returned || (b->bits.count <= 7 && b->bits.size <= PACKED + SPARE / 2 + 4))
	/* All literals and matches, in their order, and then the end */
	gives(!returned || (WRITTEN_ALL(b) && written.ended))
)
{
#ifdef WRITER_SAYS
	RunRecord runs;
	NUMBER_CHECK(block_runs(b, &runs), "every literal and a legal distance for every match");
#endif
	Bits *const to = &b->bits;
	Codes codes;
	make_entries(&codes, l NUMBER_PROOF(, &(NumberWatch){ 0 }, &(NumberWatch){ 0 }));
	lengths_known(b, &codes);
	distances_known(b, &codes, l);
	uint64_t pairs[PAIRS];
	uint32_t near = 0, all = 0;
	const size_t literals = b->literal_count - b->first_literal;
	if (literals > 4 * PAIRS)
		for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, near, all) {
			all += b->uses.literals[i];
			near += i < NEAR || i >= LITERALS - NEAR ? b->uses.literals[i] : 0;
		}
	const int many = literals > 4 * PAIRS && all - near < all / 8;
	if (many)
		make_pairs(pairs, codes.literals);
	const size_t first = b->first < b->count ? b->list[b->first].literals : b->run;
	Progress p = { b->first_literal, b->first, first < literals ? first : literals };
	only_proof(written_begin(b);)
	write_some(b, &codes, many ? pairs : NULL, &p);
	while (p.sequence < b->count || p.run)
	LOOP(
		writes(p, NEW_FILE(to), written)
		keeps(WRITTEN_UP_TO(&p))
		keeps(!many || PAIRS_OF(pairs, codes.literals, PAIRS))
		keeps(p.literal <= b->literal_count && p.run <= b->literal_count - p.literal && p.sequence >= b->first && p.sequence <= b->count)
		keeps(to->count <= 7 && to->size <= PACKED + SPARE / 2)
		lessens(b->count - p.sequence + b->literal_count - p.literal)
	) {
		if (!flush_bits(to))
			return 0;
		write_some(b, &codes, many ? pairs : NULL, &p);
	}
	append_end(to, &codes);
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

/* Proof: separate */
int
write_block(Block *b, const uint8_t *from, size_t n, int last RECORD_BLOCK(BlockCall *sent))
{
	only_proof(
		sent->calls++;
		sent->bytes += n;
		sent->input = from;
		sent->size = n;
		sent->last = last;
		sent->list = b->list;
		sent->literals = b->literals;
		sent->first = b->first;
		sent->first_literal = b->first_literal;
		sent->sequence = b->count;
		sent->literal = b->literal_count;
		sent->run = b->run;
		sent->opening = b->first < b->count ? b->list[b->first].literals : b->run;
	)
	Bits *const to = &b->bits;
	uint32_t symbols[SYMBOLS];
	Lengths fixed, best;
	Header header;
	if (b->first == b->count) {
		from = b->literals + b->first_literal;
		n = b->literal_count - b->first_literal;
	}
	count_uses(b);
	if (!b->sampled)
		memcpy(symbols, b->uses.literals, sizeof(b->uses.literals));
	else
		/* Those which were not among the counted ones may exist as well. */
		for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, whole(symbols))
			symbols[i] = b->uses.literals[i] + !b->uses.literals[i];
	memset(symbols + LITERALS, 0, sizeof(symbols) - LITERALS * sizeof(*symbols));
	symbols[STOP] = 1;
	/* A short list has fewer matches than there are possible lengths. */
	if (b->count - b->first < LITERALS)
		for (size_t i = b->first; i < b->count; i++) COUNTS(i, b->count, whole(symbols)) {
			int more;
			symbols[length_symbol(b->list[i].length, &more)]++;
		}
	else
		for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, whole(symbols)) {
			int more;
			symbols[length_symbol(i, &more)] += b->uses.lengths[i];
		}
	memset(fixed.symbols, 8, 144);
	memset(fixed.symbols + 144, 9, 112);
	memset(fixed.symbols + 256, 7, 24);
	memset(fixed.symbols + 280, 8, 8);
	memset(fixed.distances, 5, DISTANCES);
	code_lengths(symbols, USED_SYMBOLS, LIMIT, best.symbols);
	best.symbols[USED_SYMBOLS] = best.symbols[USED_SYMBOLS + 1] = 0;
	code_lengths(b->uses.distances, DISTANCES, LIMIT, best.distances);
	distances_coded(b, best.distances);
	make_header(&header, &best);
	const size_t usual = block_size(symbols, b->uses.distances, &fixed), smallest = header.size + block_size(symbols, b->uses.distances, &best);
	const size_t stored = from ? 8 * n + (n / MOST_STORED + 1) * (3 + 7 + 32) : SIZE_MAX;
	if (to->measures) {
		const size_t least = usual < smallest ? usual : smallest;
		const int only = last && !to->measured;
		to->measured += 3 + (stored < least ? stored : least);
		/* All of it is still here. Keep the sequences and codes if this way wins. */
		if (!only || to->measures == SIZE_MAX || to->measured / 8 > to->measures)
			return 1;
		to->measures = 0;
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
