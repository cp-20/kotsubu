#include "vp8l-codes.h"

enum {
	CODE_LENGTHS = 19,
	/* The table of a prefix code with all its symbols, and this many bits at
	 * most: 7 for the code of the lengths, 15 for all others */
	WIDEST = 15,
	/* Numbers of uses differ by their number of bits, and the next four. */
	SIZES = 32 << 4,
};

/* ---- The lengths of codes ---- */

INLINE unsigned
size_of(uint32_t uses)
{
	const int zeros = __builtin_clz(uses);
	return (31 - zeros) << 4 | (uses << zeros >> 27 & 15);
}

/* Put the symbols in order by their uses. If there are many, those which
 * differ by less than a sixteenth stay as they are: this is enough for a code,
 * and much faster. */
STEP void
sort(const uint16_t *symbols, int n, const uint32_t *uses, uint16_t *order)
{
	if (n <= 24) {
		for (int i = 0; i < n; i++) {
			const unsigned symbol = symbols[i];
			int k = i;
			for (; k > 0 && uses[order[k - 1]] > uses[symbol]; k--)
				order[k] = order[k - 1];
			order[k] = symbol;
		}
		return;
	}
	uint16_t place[SIZES] = { 0 };
	unsigned most = 0;
	for (int i = 0; i < n; i++) {
		const unsigned size = size_of(uses[symbols[i]]);
		place[size]++;
		most = size > most ? size : most;
	}
	for (unsigned size = 0, next = 0; size <= most; size++) {
		const unsigned here = place[size];
		place[size] = next;
		next += here;
	}
	for (int i = 0; i < n; i++)
		order[place[size_of(uses[symbols[i]])]++ % 2048] = symbols[i];
}

/* Build the tree of the best code for two or more symbols, and count how many
 * codes there are with each length up to the limit. */
STEP void
count_lengths(const uint16_t *order, int n, const uint32_t *uses, int limit, uint32_t *counts)
{
	uint32_t leaves[ALPHABET + 1], nodes[ALPHABET + 1];
	uint16_t parent[ALPHABET + 1];
	uint8_t depth[ALPHABET + 1];
	uint32_t inner[WIDEST + 2] = { 0 };
	const int root = n - 2;

	for (int i = 0; i < n; i++)
		leaves[i] = uses[order[i]];
	leaves[n] = nodes[0] = UINT32_MAX;
	/* Join the two lightest leaves or nodes. The new nodes are in order as
	 * well. An end which is heavier than everything saves a check. */
	for (int next = 0, leaf = 0, node = 0; next <= root; next++) {
		uint32_t sum = 0;
		for (int i = 0; i < 2; i++) {
			const uint32_t a = leaves[leaf], b = nodes[node];
			const int is_node = b < a;
			sum += is_node ? b : a;
			parent[node] = next;
			node += is_node;
			leaf += !is_node;
		}
		nodes[next] = sum;
		nodes[next + 1] = UINT32_MAX;
	}
	depth[root] = 0;
	inner[0] = 1;
	for (int i = root - 1; i >= 0; i--) {
		const int d = depth[parent[i]] + 1;
		depth[i] = d < limit ? d : limit;
		inner[depth[i]]++;
	}
	/* Each node has two children. */
	uint32_t left = n;
	counts[0] = 0;
	for (int i = 1; i < limit; i++) {
		counts[i] = 2 * inner[i - 1] - inner[i];
		left -= counts[i];
	}
	counts[limit] = left;
	/* Codes which were too long took too much space. Shorter ones give
	 * some of theirs. There always is one with more than one bit then. */
	uint32_t space = 0;
	for (int i = 1; i <= limit; i++)
		space += counts[i] << (limit - i);
	for (; space > 1u << limit; space--) {
		int i = limit - 1;
		while (i > 1 && !counts[i])
			i--;
		counts[limit]--;
		counts[i]--;
		counts[i + 1] += 2;
	}
}

/* Find the codes of these symbols, and their lengths. The result is the number
 * of bits for all uses. */
STEP size_t
make_codes(const uint16_t *symbols, int n, const uint32_t *uses, int limit, uint8_t *lengths, uint32_t *codes)
{
	uint16_t order[ALPHABET];
	uint32_t counts[WIDEST + 1], next[WIDEST + 1] = { 0 };
	size_t bits = 0;
	sort(symbols, n, uses, order);
	count_lengths(order, n, uses, limit, counts);
	/* The lightest symbols get the longest codes. */
	for (int length = limit, i = 0; length > 0; length--)
		for (const int end = i + counts[length]; i < end; i++) {
			lengths[order[i]] = length;
			bits += (size_t) uses[order[i]] * length;
		}
	for (int i = 2; i <= limit; i++)
		next[i] = (next[i - 1] + counts[i - 1]) << 1;
	for (int i = 0; i < n; i++) {
		const unsigned length = lengths[symbols[i]];
		codes[symbols[i]] = ordered(next[length]++, length);
	}
	return bits;
}

/* ---- Codes in the file ---- */

/* The lengths in a row, as the symbols of the format: a length, 16 to repeat
 * the last one, 17 and 18 for zeros. */
typedef struct {
	uint8_t symbol[ALPHABET], extra[ALPHABET];
	int n;
} Runs;

static void
add_run(Runs *r, int symbol, int extra)
{
	r->symbol[r->n] = symbol;
	r->extra[r->n++] = extra;
}

/* Add a length up to two times. */
static void
add_length(Runs *r, int length, int times)
{
	if (times > 0)
		add_run(r, length, 0);
	if (times > 1)
		add_run(r, length, 0);
}

static void
add_zeros(Runs *r, int n)
{
	while (n > 10) {
		const int part = n > 138 ? 138 : n;
		add_run(r, 18, part - 11);
		n -= part;
	}
	if (n > 2)
		add_run(r, 17, n - 3);
	else
		add_length(r, 0, n);
}

static void
add_lengths(Runs *r, const uint16_t *symbols, int n, const uint8_t *lengths)
{
	int end = 0, last = 8;
	for (int i = 0; i < n;) {
		const int first = symbols[i];
		/* The symbols are in order, so they never end here. */
		if (first < end || first >= ALPHABET)
			break;
		const int length = lengths[first];
		int run = 1;
		while (i + run < n && symbols[i + run] == first + run && first + run < ALPHABET && lengths[first + run] == length)
			run++;
		add_zeros(r, first - end);
		end = first + run;
		i += run;
		if (length != last) {
			add_run(r, length, 0);
			run--;
		}
		last = length;
		while (run > 2) {
			const int part = run > 6 ? 6 : run;
			add_run(r, 16, part - 3);
			run -= part;
		}
		add_length(r, length, run);
	}
}

/* The order of the symbols in the file, and how many extra bits they have */
static const uint8_t length_order[CODE_LENGTHS] = { 17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
static const uint8_t length_extra[32] = { [16] = 2, [17] = 3, [18] = 7 };

STEP void
write_lengths(Bits *b, const uint16_t *symbols, int n, const uint8_t *lengths)
{
	Runs r;
	r.n = 0;
	add_lengths(&r, symbols, n, lengths);

	/* The lengths have a prefix code themselves. */
	uint32_t uses[32] = { 0 }, codes[32] = { 0 };
	uint16_t used[CODE_LENGTHS] = { 0 };
	uint8_t bits[32] = { 0 };
	int m = 0, listed = CODE_LENGTHS;
	for (int i = 0; i < r.n; i++)
		uses[r.symbol[i] & 31]++;
	for (int i = 0; i < CODE_LENGTHS; i++)
		if (uses[i])
			used[m++] = i;
	if (m > 1)
		make_codes(used, m, uses, 7, bits, codes);
	else                               /* takes no bits */
		bits[used[0] % 32] = 1;
	while (listed > 4 && !bits[length_order[listed - 1]])
		listed--;
	Bits t = *b;
	put(&t, (listed - 4) << 1, 5);
	for (int i = 0; i < listed; i++) {
		put(&t, bits[length_order[i]], 3);
		spill(&t);
	}
	/* The number of runs, which are at least two. All other symbols are
	 * not used. */
	const unsigned more = r.n > 2 ? r.n - 2 : 0, wide = (31 - __builtin_clz(more | 1)) / 2;
	put(&t, 1 | wide << 1, 4);
	put(&t, more, 2 + 2 * wide);
	for (int i = 0; i < r.n; i++) {
		const int symbol = r.symbol[i] & 31;
		spill(&t);
		put(&t, codes[symbol] & 0xffff, codes[symbol] >> 16);
		put(&t, r.extra[i], length_extra[symbol]);
	}
	spill(&t);
	*b = t;
}

/* The symbols that are used, in order. Returns how many there are. */
INLINE int
find_symbols(const uint32_t *uses, int size, uint16_t *symbols)
{
	int n = 0;
	for (int i = 0; i < size; i += 4) {
		const vec zero = wasm_i32x4_const_splat(0);
		unsigned some = wasm_i32x4_bitmask(wasm_i32x4_ne(wasm_v128_load(uses + i), zero));
		for (; some; some &= some - 1)
			symbols[n++] = i + __builtin_ctz(some);
	}
	return n;
}

size_t
write_code(Bits *b, const uint32_t *uses, int size, uint32_t *codes)
{
	uint16_t symbols[ALPHABET + 1];
	uint8_t lengths[ALPHABET];
	int n = find_symbols(uses, size, symbols);
	if (!n) {
		PUT_ZERO(b);
		spill(b);
		return 0;
	}
	if ((n == 1 || n == 2) && symbols[n - 1] < LITERALS) {
		/* One symbol takes no bits. */
		const unsigned first = symbols[0], wide = first > 1;
		put(b, 1 | (n - 1) << 1 | wide << 2, 3);
		put(b, first, wide ? 8 : 1);
		codes[first] = (n - 1) << 16;
		if (n == 2) {
			put(b, symbols[1], 8);
			codes[symbols[1]] = 1 | 1 << 16;
		}
		spill(b);
		return n == 2 ? (size_t) uses[first] + uses[symbols[1]] : 0;
	}
	if (n == 1) {
		/* This way is only for bytes. Another symbol without any use makes
		 * a code of the other kind. */
		symbols[1] = symbols[0];
		symbols[0] = 0;
		n = 2;
	}
	const size_t bits = make_codes(symbols, n, uses, WIDEST, lengths, codes);
	write_lengths(b, symbols, n, lengths);
	return bits;
}

/* ---- Copies ---- */

/* The format has short codes for the distances to near pixels: 1 for the one
 * above, 2 for the left one, then the others by how far away they are. Rows
 * are for the lines above, columns for pixels from 8 to -7 to the left. */
static const uint8_t near_codes[128] = {
	96, 73, 55, 39, 23, 13, 5, 1, 255, 255, 255, 255, 255, 255, 255, 255,
	101, 78, 58, 42, 26, 16, 8, 2, 0, 3, 9, 17, 27, 43, 59, 79,
	102, 86, 62, 46, 32, 20, 10, 6, 4, 7, 11, 21, 33, 47, 63, 87,
	105, 90, 70, 52, 37, 28, 18, 14, 12, 15, 19, 29, 38, 53, 71, 91,
	110, 99, 82, 66, 48, 35, 30, 24, 22, 25, 31, 36, 49, 67, 83, 100,
	115, 108, 94, 76, 64, 50, 44, 40, 34, 41, 45, 51, 65, 77, 95, 109,
	118, 113, 103, 92, 80, 68, 60, 56, 54, 57, 61, 69, 81, 93, 104, 114,
	119, 116, 111, 106, 97, 88, 84, 74, 72, 75, 85, 89, 98, 107, 112, 117,
};

unsigned
distance_code(size_t distance, size_t w)
{
	const size_t y = distance / w, x = distance % w;
	if (x <= 8 && y < 8)
		return near_codes[16 * y + 8 - x] + 1;
	if (x + 8 > w && y < 7)
		return near_codes[16 * (y + 1) + 8 + w - x] + 1;
	return distance + NEAR_CODES;
}

/* ---- Masks of equal pixels ---- */

#define COMPARISON(name, type, EQUAL16) \
void \
name(const type *p, size_t n, size_t d, uint8_t *mask) \
{ \
	const size_t begin = (d + 15) & ~(size_t) 15, end = n & ~(size_t) 15; \
	memset(mask, 0, begin / 8); \
	for (size_t i = begin; i < end; i += 16) \
	LOOP( \
		writes(i, whole(mask)) \
		keeps(i % 16 == 0 && i >= begin && i <= VP8L_AREA + 16) \
		lessens(VP8L_AREA + 16 - i) \
	) \
	{ \
		const uint16_t bits = wasm_i8x16_bitmask(EQUAL16(p + i, p + i - d)); \
		memcpy(mask + i / 8, &bits, 2); \
	} \
	memset(mask + (begin > end ? begin : end) / 8, 0, 10); \
	for (size_t i = d; i < begin && i < n; i++) \
	LOOP(writes(i, whole(mask)) keeps(i >= d && i <= n) lessens(n - i)) \
		mask[i / 8] |= (p[i] == p[i - d]) << i % 8; \
	for (size_t i = begin > end ? begin : end; i < n; i++) \
	LOOP(writes(i, whole(mask)) keeps(i >= begin && i <= n + 16) lessens(n + 16 - i)) \
		mask[i / 8] |= (p[i] == p[i - d]) << i % 8; \
}

#define EQUAL_BYTES(a, b) wasm_i8x16_eq(wasm_v128_load(a), wasm_v128_load(b))
#define EQUAL4(a, b, i) wasm_i32x4_eq(wasm_v128_load((a) + (i)), wasm_v128_load((b) + (i)))
#define EQUAL_PIXELS(a, b) wasm_i8x16_narrow_i16x8( \
	wasm_i16x8_narrow_i32x4(EQUAL4(a, b, 0), EQUAL4(a, b, 4)), \
	wasm_i16x8_narrow_i32x4(EQUAL4(a, b, 8), EQUAL4(a, b, 12)))

COMPARISON(compare_bytes, uint8_t, EQUAL_BYTES)
COMPARISON(compare_pixels, uint32_t, EQUAL_PIXELS)

unsigned
long_run(const uint8_t *mask, size_t i)
{
	unsigned n = 0;
	for (unsigned more = 64; more > 56 && n < LENGTH_MAX; n += more)
	LOOP(
		writes(n, more)
		keeps(n <= LENGTH_MAX + 64 && more <= 64)
		lessens(more > 56 ? LENGTH_MAX + 65 - n : 0)
	)
		more = run_at(mask, i + n);
	return n < LENGTH_MAX ? n : LENGTH_MAX;
}
