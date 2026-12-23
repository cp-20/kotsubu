#include "vp8l.h"
#include <stdlib.h>
#include <string.h>
#include "simd.h"

enum {
	LITERALS = 256,
	GREENS = LITERALS + 24,    /* and the prefixes of the lengths */
	DISTANCES = 40,            /* the prefixes of the distances */
	CODE_LENGTHS = 19,
	LENGTH_MAX = 4096,
	/* A color table with more than 16 entries has one byte per index. This
	 * is smaller than several indices in a byte without a search. */
	COLORS_MIN = 17,
	SLOTS = 1024,
	/* The prefix codes and the colors take less than this. */
	HEAD = 4096,
	HASH_BITS = 12,
	SLACK = 32,                /* readable bytes behind a plane */
	/* The tokens for this many pixels of an alpha plane are kept. If there
	 * are more pixels, their tokens are found twice. */
	GROUP = 1 << 18,
};

struct Vp8l {
	uint32_t *tokens;
	size_t tokens_room;
	uint8_t *scratch;
	size_t scratch_room;
	/* A bit for each pixel which equals the one above, or the left one. */
	uint8_t *above, *left;
	size_t masks_room;
	/* The colors of a picture by their first use. A slot has the number of
	 * the picture, a color, and its index. */
	uint32_t picture;
	int count;
	uint32_t colors[LITERALS];
	uint64_t slots[SLOTS];
	int32_t recent[1 << HASH_BITS]; /* where the same four bytes were last */
};

int
buffer_reserve(Buffer *b, size_t more)
{
	if (b->size + more <= b->room)
		return 1;
	size_t room = b->room + b->room / 2;
	if (room < b->size + more)
		room = b->size + more;
	uint8_t *data = realloc(b->data, room);
	if (!data)
		return 0;
	b->data = data;
	b->room = room;
	return 1;
}

Vp8l *
vp8l_new(void)
{
	return calloc(1, sizeof(Vp8l));
}

void
vp8l_trim(Vp8l *v)
{
	free(v->tokens);
	free(v->scratch);
	free(v->above);
	free(v->left);
	v->tokens = NULL;
	v->scratch = v->above = v->left = NULL;
	v->tokens_room = v->scratch_room = v->masks_room = 0;
}

void
vp8l_free(Vp8l *v)
{
	if (!v)
		return;
	vp8l_trim(v);
	free(v);
}

/* ---- Bits ---- */

typedef struct {
	uint8_t *out;
	uint64_t bits;
	unsigned used;
} Bits;

/* At most 56 bits fit between two calls of spill. */
INLINE void
put(Bits *b, uint64_t x, unsigned n)
{
	b->bits |= x << b->used;
	b->used += n;
}

INLINE void
spill(Bits *b)
{
	memcpy(b->out, &b->bits, 8);
	b->out += b->used / 8;
	b->bits >>= b->used & 56;
	b->used &= 7;
}

/* ---- Prefix codes ---- */

STEP void
sort(uint64_t *a, int n)
{
	static const uint8_t gaps[] = { 132, 57, 23, 10, 4, 1 };
	for (int g = 0; g < 6; g++)
		for (int gap = gaps[g], i = gap; i < n; i++) {
			const uint64_t x = a[i];
			int j = i;
			for (; j >= gap && a[j - gap] > x; j -= gap)
				a[j] = a[j - gap];
			a[j] = x;
		}
}

/* Find the lengths of the codes for two or more symbols. Each key is the
 * number of uses in the upper half, and the symbol. The keys get sorted. */
STEP void
make_lengths(uint64_t *keys, int n, int limit, uint8_t *lengths)
{
	uint32_t weight[2 * GREENS];
	uint16_t parent[2 * GREENS];
	uint8_t depth[2 * GREENS];
	int counts[16] = { 0 };
	const int root = 2 * n - 2;

	sort(keys, n);
	for (int i = 0; i < n; i++)
		weight[i] = keys[i] >> 32;
	/* Join the two lightest nodes. The new ones are in order as well. */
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
			counts[depth[i] > limit ? limit : depth[i]]++;
	}
	/* Codes which were too long took too much space. Shorter ones give
	 * some of theirs. */
	uint32_t space = 0;
	for (int i = 1; i <= limit; i++)
		space += (uint32_t) counts[i] << (limit - i);
	for (; space > 1u << limit; space--) {
		int i = limit - 1;
		while (!counts[i])
			i--;
		counts[limit]--;
		counts[i]--;
		counts[i + 1] += 2;
	}
	for (int length = limit, i = 0; i < n; length--)
		for (int k = counts[length]; k; k--)
			lengths[(uint32_t) keys[i++]] = length;
}

/* A code has its bits in the order of the output, and its length from bit
 * 16. */
STEP void
make_codes(const uint16_t *symbols, int n, const uint8_t *lengths, uint32_t *codes)
{
	uint32_t next[17] = { 0 };
	for (int i = 0; i < n; i++)
		next[lengths[symbols[i]] + 1]++;
	for (int i = 2; i < 17; i++)
		next[i] = (next[i] + next[i - 1]) << 1;
	for (int i = 0; i < n; i++) {
		const unsigned length = lengths[symbols[i]];
		uint32_t x = next[length]++ << (16 - length);
		x = (x & 0x5555) << 1 | (x >> 1 & 0x5555);
		x = (x & 0x3333) << 2 | (x >> 2 & 0x3333);
		x = (x & 0x0f0f) << 4 | (x >> 4 & 0x0f0f);
		x = (x & 0x00ff) << 8 | x >> 8;
		codes[symbols[i]] = x | length << 16;
	}
}

/* The lengths in a row, as the symbols of the format: a length, 16 to repeat
 * the last one, 17 and 18 for zeros. */
typedef struct {
	uint8_t symbol[GREENS], extra[GREENS];
	int n;
} Runs;

static void
add_run(Runs *r, int symbol, int extra)
{
	r->symbol[r->n] = symbol;
	r->extra[r->n++] = extra;
}

static void
add_zeros(Runs *r, int n)
{
	for (int part; n > 10; n -= part) {
		part = n > 138 ? 138 : n;
		add_run(r, 18, part - 11);
	}
	if (n > 2)
		add_run(r, 17, n - 3);
	else
		while (n--)
			add_run(r, 0, 0);
}

static void
add_lengths(Runs *r, const uint16_t *symbols, int n, const uint8_t *lengths)
{
	int end = 0, last = 8;
	for (int i = 0; i < n;) {
		const int first = symbols[i], length = lengths[first];
		int run = 1;
		while (i + run < n && symbols[i + run] == first + run && lengths[first + run] == length)
			run++;
		add_zeros(r, first - end);
		end = first + run;
		i += run;
		if (length != last) {
			add_run(r, length, 0);
			run--;
		}
		last = length;
		for (int part; run > 2; run -= part) {
			part = run > 6 ? 6 : run;
			add_run(r, 16, part - 3);
		}
		while (run--)
			add_run(r, length, 0);
	}
}

STEP void
write_lengths(Bits *b, const uint16_t *symbols, int n, const uint8_t *lengths)
{
	static const uint8_t order[CODE_LENGTHS] = { 17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
	static const uint8_t extra[CODE_LENGTHS] = { [16] = 2, [17] = 3, [18] = 7 };
	Runs r;
	r.n = 0;
	add_lengths(&r, symbols, n, lengths);

	/* The lengths have a prefix code themselves. */
	uint64_t keys[CODE_LENGTHS];
	uint32_t uses[CODE_LENGTHS] = { 0 }, codes[CODE_LENGTHS] = { 0 };
	uint16_t used[CODE_LENGTHS];
	uint8_t bits[CODE_LENGTHS] = { 0 };
	int m = 0, listed = CODE_LENGTHS, wide = 0;
	for (int i = 0; i < r.n; i++)
		uses[r.symbol[i]]++;
	for (int i = 0; i < CODE_LENGTHS; i++)
		if (uses[i]) {
			used[m] = i;
			keys[m++] = (uint64_t) uses[i] << 32 | i;
		}
	if (m > 1) {
		make_lengths(keys, m, 7, bits);
		make_codes(used, m, bits, codes);
	}
	else                               /* takes no bits */
		bits[used[0]] = 1;
	while (listed > 4 && !bits[order[listed - 1]])
		listed--;
	put(b, (listed - 4) << 1, 5);
	for (int i = 0; i < listed; i++) {
		put(b, bits[order[i]], 3);
		spill(b);
	}
	/* The number of runs. All other symbols are not used. */
	while ((r.n - 2) >> (2 + 2 * wide))
		wide++;
	put(b, 1 | wide << 1, 4);
	put(b, r.n - 2, 2 + 2 * wide);
	for (int i = 0; i < r.n; i++) {
		const int symbol = r.symbol[i];
		spill(b);
		put(b, codes[symbol] & 0xffff, codes[symbol] >> 16);
		put(b, r.extra[i], extra[symbol]);
	}
	spill(b);
}

/* The code for a zero, or for nothing */
#define PUT_ZERO(b) put(b, 1, 4)

/* Write a prefix code for symbols with these numbers of uses, and return it
 * in codes. */
STEP void
write_code(Bits *b, const uint32_t *uses, int size, uint32_t *codes)
{
	uint64_t keys[GREENS];
	uint16_t symbols[GREENS];
	uint8_t lengths[GREENS];
	int n = 0;
	for (int i = 0; i < size; i += 4) {
		const vec zero = wasm_i32x4_const_splat(0);
		unsigned some = wasm_i32x4_bitmask(wasm_i32x4_ne(wasm_v128_load(uses + i), zero));
		for (; some; some &= some - 1) {
			const int symbol = i + __builtin_ctz(some);
			symbols[n] = symbol;
			keys[n++] = (uint64_t) uses[symbol] << 32 | symbol;
		}
	}
	if (!n) {
		PUT_ZERO(b);
		spill(b);
		return;
	}
	if (n == 1 || (n == 2 && symbols[1] < LITERALS)) {
		/* One symbol takes no bits. */
		const int first = symbols[0], wide = first > 1;
		put(b, 1 | (n - 1) << 1 | wide << 2, 3);
		put(b, first, wide ? 8 : 1);
		codes[first] = (n - 1) << 16;
		if (n == 2) {
			put(b, symbols[1], 8);
			codes[symbols[1]] = 1 | 1 << 16;
		}
		spill(b);
		return;
	}
	make_lengths(keys, n, 15, lengths);
	make_codes(symbols, n, lengths, codes);
	write_lengths(b, symbols, n, lengths);
}

/* ---- Matches ---- */

/* Set a bit for each of n elements which equals the one d before it, where d
 * is at most n. The mask is followed by zeros. */
#define COMPARE(name, type, EQUAL16) \
STEP void \
name(const type *p, size_t n, size_t d, uint8_t *mask) \
{ \
	const size_t begin = (d + 15) & ~(size_t) 15, end = n & ~(size_t) 15; \
	memset(mask, 0, begin / 8); \
	for (size_t i = begin; i < end; i += 16) { \
		const uint16_t bits = wasm_i8x16_bitmask(EQUAL16(p + i, p + i - d)); \
		memcpy(mask + i / 8, &bits, 2); \
	} \
	memset(mask + (begin > end ? begin : end) / 8, 0, 10); \
	for (size_t i = d; i < begin && i < n; i++) \
		mask[i / 8] |= (p[i] == p[i - d]) << i % 8; \
	for (size_t i = begin > end ? begin : end; i < n; i++) \
		mask[i / 8] |= (p[i] == p[i - d]) << i % 8; \
}

#define EQUAL_BYTES(a, b) wasm_i8x16_eq(wasm_v128_load(a), wasm_v128_load(b))
#define EQUAL4(a, b, i) wasm_i32x4_eq(wasm_v128_load((a) + (i)), wasm_v128_load((b) + (i)))
#define EQUAL_PIXELS(a, b) wasm_i8x16_narrow_i16x8( \
	wasm_i16x8_narrow_i32x4(EQUAL4(a, b, 0), EQUAL4(a, b, 4)), \
	wasm_i16x8_narrow_i32x4(EQUAL4(a, b, 8), EQUAL4(a, b, 12)))

COMPARE(compare_bytes, uint8_t, EQUAL_BYTES)
COMPARE(compare_pixels, uint32_t, EQUAL_PIXELS)

/* The number of bits which are set from bit i. There may be more if the
 * result is at least 57. */
INLINE unsigned
run_at(const uint8_t *mask, size_t i)
{
	uint64_t x;
	memcpy(&x, mask + i / 8, 8);
	x = ~(x >> i % 8);
	return x ? __builtin_ctzll(x) : 64;
}

static __attribute__((noinline)) unsigned
long_run(const uint8_t *mask, size_t i)
{
	unsigned n = 0, more;
	do {
		more = run_at(mask, i + n);
		n += more;
	} while (more > 56 && n < LENGTH_MAX);
	return n < LENGTH_MAX ? n : LENGTH_MAX;
}

/* A token has its symbol in the first bits, then the number of the bits
 * after the code, and these: the rest of the length, and the distance. */
enum { TOKEN_MORE = 9, TOKEN_BITS = 13 };

typedef struct {
	size_t tokens;
	size_t more;               /* all the bits after the codes */
	uint32_t uses[GREENS];
} Parsed;

/* The index of a color in this picture. Returns -1 for one too many. */
INLINE int
find_color(Vp8l *v, uint32_t color)
{
	const uint64_t key = (uint64_t) v->picture << 32 | color;
	for (uint32_t i = color * 0x9e3779b1u >> 22;; i = (i + 1) % SLOTS) {
		const uint64_t slot = v->slots[i];
		if (slot >> 8 == key)
			return slot & 255;
		if (slot >> 40 != v->picture) {
			if (v->count == LITERALS)
				return -1;
			v->slots[i] = key << 8 | v->count;
			v->colors[v->count] = color;
			return v->count++;
		}
	}
}

/* Find the tokens for a part of a plane, or of pixels if it is NULL. */
INLINE int
parse(Vp8l *v, const uint8_t *plane, const uint32_t *pixels, size_t from, size_t to, Parsed *result)
{
	const uint8_t *const above = v->above, *const left = v->left;
	uint32_t *token = v->tokens;
	uint32_t *const uses = result->uses;
	size_t more = 0;
	for (size_t i = from; i < to;) {
		unsigned a = run_at(above, i), b = run_at(left, i);
		if (__builtin_expect(a > 56, 0))
			a = long_run(above, i);
		if (__builtin_expect(b > 56, 0))
			b = long_run(left, i);
		const unsigned length = a > b ? a : b;
		if (length < 3) {
			const int symbol = plane ? plane[i] : find_color(v, pixels[i]);
			if (!plane && symbol < 0)
				return 415;
			uses[symbol]++;
			*token++ = symbol;
			i++;
			continue;
		}
		/* The prefix has the position of the first bit, and the second. */
		const unsigned x = length - 1, bits = 30 - __builtin_clz(x);
		const unsigned symbol = LITERALS + 2 * bits + (x >> bits);
		const unsigned rest = (x & ((1u << bits) - 1)) | (unsigned) (b > a) << bits;
		uses[symbol]++;
		*token++ = symbol | (bits + 1) << TOKEN_MORE | rest << TOKEN_BITS;
		more += bits + 1;
		i += length;
	}
	result->tokens = token - v->tokens;
	result->more += more;
	return 0;
}

static __attribute__((noinline)) int
parse_plane(Vp8l *v, const uint8_t *plane, size_t from, size_t to, Parsed *result)
{
	return parse(v, plane, NULL, from, to, result);
}

static __attribute__((noinline)) int
parse_pixels(Vp8l *v, const uint32_t *pixels, size_t n, Parsed *result)
{
	return parse(v, NULL, pixels, 0, n, result);
}

/* ---- Search ---- */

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
enum {
	NEAR_CODES = 120,
	FARTHEST = 1 << 17,        /* so that the bits of a distance fit into its token */
};

static unsigned
distance_code(size_t distance, size_t w)
{
	const size_t y = distance / w, x = distance % w;
	if (x <= 8 && y < 8)
		return near_codes[16 * y + 8 - x] + 1;
	if (x + 8 > w && y < 7)
		return near_codes[16 * (y + 1) + 8 + w - x] + 1;
	return distance + NEAR_CODES;
}

/* The number of equal bytes, up to most */
INLINE unsigned
equal_bytes(const uint8_t *a, const uint8_t *b, unsigned most)
{
	unsigned n = 0;
	do {
		const unsigned other = wasm_i8x16_bitmask(wasm_i8x16_ne(wasm_v128_load(a + n), wasm_v128_load(b + n)));
		if (other) {
			n += __builtin_ctz(other);
			break;
		}
		n += 16;
	} while (n < most);
	return n < most ? n : most;
}

/* The number of a prefix, then the count and the value of the bits after it */
INLINE uint32_t
prefix_token(unsigned x, unsigned first)
{
	if (--x < 2)
		return first + x;
	const unsigned bits = 30 - __builtin_clz(x);
	return (first + 2 * bits + (x >> bits)) | bits << TOKEN_MORE | (x & ((1u << bits) - 1)) << TOKEN_BITS;
}

/* Find the tokens for a plane with matches at any distance. The token of the
 * distance follows that of the length. */
STEP void
find_matches(Vp8l *v, const uint8_t *plane, int w, size_t n, Parsed *result, uint32_t *distances)
{
	const uint8_t *const above = v->above, *const left = v->left;
	uint32_t *token = v->tokens;
	uint32_t *const uses = result->uses;
	int32_t *const recent = v->recent;
	size_t more = 0;
	memset(recent, 0xff, sizeof(v->recent));
#define SLOT(at) ({ uint32_t x_; memcpy(&x_, at, 4); x_ * 0x9e3779b1u >> (32 - HASH_BITS); })
	for (size_t i = 0; i < n;) {
		unsigned length = run_at(above, i), other = run_at(left, i), code = 1;
		if (length > 56)
			length = long_run(above, i);
		if (other > 56)
			other = long_run(left, i);
		if (other > length) {
			length = other;
			code = 2;
		}
		const uint8_t *const p = plane + i;
		const size_t rest = n - i;
		if (length < 32 && rest >= 4) {
			const unsigned most = rest < LENGTH_MAX ? rest : LENGTH_MAX;
			const vec bytes = wasm_v128_load32_splat(p);
			/* Compare four bytes with those around the pixels above. */
			if (w > 4 && i >= 2 * (size_t) w + 2) {
				static const int8_t dx[8] = { 1, -1, 2, -2, 0, 1, -1, 0 }, code_of[8] = { 3, 4, 9, 10, 5, 7, 8, 0 };
				const vec first = wasm_v128_load(p - w - 2), second = wasm_v128_load(p - 2 * w - 2);
				unsigned hits = wasm_i32x4_bitmask(wasm_i32x4_eq(bytes,
					pick8(first, 1, 2, 3, 4, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 7)));
				hits |= wasm_i32x4_bitmask(wasm_i32x4_eq(bytes,
					pick8(second, 2, 3, 4, 5, 1, 2, 3, 4, 3, 4, 5, 6, 3, 4, 5, 6))) << 4 & 0x70;
				for (; hits; hits &= hits - 1) {
					const int k = __builtin_ctz(hits);
					other = equal_bytes(p, p - (k < 4 ? w : 2 * w) - dx[k], most);
					if (other > length + 1) {
						length = other;
						code = code_of[k];
					}
				}
			}
			const uint32_t slot = SLOT(p);
			const int32_t last = recent[slot];
			recent[slot] = i;
			if (last >= 0 && length < 8) {
				other = equal_bytes(p, plane + last, most);
				/* A distance without a short code takes more bits. */
				if (other > length + 1 && other > 2) {
					const unsigned far = distance_code(i - last, w);
					if (far <= NEAR_CODES || (far <= FARTHEST && other > length + 2 && other > 5)) {
						length = other;
						code = far;
					}
				}
			}
		}
		if (length < 3) {
			uses[*p]++;
			*token++ = *p;
			i++;
			continue;
		}
		token[0] = prefix_token(length, LITERALS);
		token[1] = prefix_token(code, 0);
		uses[token[0] & 511]++;
		distances[token[1] & 511]++;
		more += (token[0] >> TOKEN_MORE & 15) + (token[1] >> TOKEN_MORE & 15);
		token += 2;
		for (size_t k = i + 1; k < i + length && k + 4 <= n; k++)
			recent[SLOT(plane + k)] = k;
		i += length;
	}
#undef SLOT
	result->tokens = token - v->tokens;
	result->more = more;
}

/* Memory for a picture of n pixels, and this many tokens. */
static int
prepare(Vp8l *v, size_t n, size_t tokens)
{
	if (tokens > v->tokens_room) {
		free(v->tokens);
		v->tokens = malloc(tokens * sizeof(*v->tokens));
		v->tokens_room = v->tokens ? tokens : 0;
	}
	const size_t bytes = n / 8 + 16;
	if (bytes > v->masks_room) {
		free(v->above);
		free(v->left);
		v->above = malloc(bytes);
		v->left = malloc(bytes);
		v->masks_room = v->above && v->left ? bytes : 0;
	}
	return v->tokens_room && v->masks_room;
}

static void *
scratch(Vp8l *v, size_t bytes)
{
	if (bytes > v->scratch_room) {
		free(v->scratch);
		v->scratch = malloc(bytes);
		v->scratch_room = v->scratch ? bytes : 0;
	}
	return v->scratch;
}

/* ---- Pictures ---- */

/* The bits of all codes. Only those of the symbols in use are set. */
static size_t
count_bits(const uint32_t *uses, int n, const uint32_t *codes)
{
	size_t bits = 0;
	for (int i = 0; i < n; i++)
		bits += uses[i] ? uses[i] * (codes[i] >> 16) : 0;
	return bits;
}

/* The codes of the other channels, which are always zero */
static void
put_zeros(Bits *b)
{
	PUT_ZERO(b);
	PUT_ZERO(b);
	PUT_ZERO(b);
}

/* The same, and a code for two distances: 0 is the pixel above, and 1 the
 * left one. */
static void
put_near_codes(Bits *b)
{
	put_zeros(b);
	put(b, 3 | 1 << 4, 12);
	spill(b);
}

STEP void
write_tokens(Bits *b, const uint32_t *tokens, size_t n, const uint32_t *codes)
{
	uint8_t *out = b->out;
	uint64_t bits = b->bits;
	unsigned used = b->used;
	for (size_t i = 0; i < n; i++) {
		const uint32_t token = tokens[i];
		const uint32_t code = codes[token & ((1 << TOKEN_MORE) - 1)];
		const uint32_t x = (code & 0xffff) | token >> TOKEN_BITS << (code >> 16);
		bits |= (uint64_t) x << used;
		used += (code >> 16) + (token >> TOKEN_MORE & 15);
		memcpy(out, &bits, 8);
		out += used / 8;
		bits >>= used & 56;
		used &= 7;
	}
	*b = (Bits) { out, bits, used };
}

/* The same for the tokens of find_matches(). */
STEP void
write_searched(Bits *b, const uint32_t *tokens, size_t n, const uint32_t *codes, const uint32_t *distances)
{
	Bits t = *b;
	for (const uint32_t *const end = tokens + n; tokens < end;) {
		const unsigned symbol = *tokens & ((1 << TOKEN_MORE) - 1);
		const uint32_t code = codes[symbol];
		put(&t, code & 0xffff, code >> 16);
		put(&t, *tokens >> TOKEN_BITS, *tokens >> TOKEN_MORE & 15);
		tokens++;
		if (symbol >= LITERALS) {
			spill(&t);
			const uint32_t distance = distances[*tokens & ((1 << TOKEN_MORE) - 1)];
			put(&t, distance & 0xffff, distance >> 16);
			put(&t, *tokens >> TOKEN_BITS, *tokens >> TOKEN_MORE & 15);
			tokens++;
		}
		spill(&t);
	}
	*b = t;
}

/* Write the tokens behind the head. The distances have codes after a search.
 * Returns 0 if memory runs out. */
static int
finish(const Vp8l *v, const Parsed *p, size_t bits, const uint32_t *codes, const uint32_t *distances,
	Bits *b, Buffer *out)
{
	const size_t head = b->out - (out->data + out->size);
	if (!buffer_reserve(out, head + bits / 8 + 16))
		return 0;
	b->out = out->data + out->size + head;
	if (distances)
		write_searched(b, v->tokens, p->tokens, codes, distances);
	else
		write_tokens(b, v->tokens, p->tokens, codes);
	out->size = b->out - out->data + (b->used > 0);
	return 1;
}

/* ---- Alpha planes ---- */

enum { NO_FILTER = 0, GRADIENT = 3 };

/* Append a plane, unless this takes more than `most` bytes. */
static int
add_plane(Vp8l *v, const uint8_t *plane, int w, size_t n, int filter, size_t most, Buffer *out)
{
	Parsed p = { 0 };
	uint32_t codes[GREENS];
	uint8_t head[HEAD];
	compare_bytes(plane, n, w, v->above);
	compare_bytes(plane, n, 1, v->left);
	for (size_t i = 0; i < n; i += GROUP) {
		/* A run ends with its group. */
		v->above[i / 8] &= ~1;
		v->left[i / 8] &= ~1;
	}
	for (size_t i = 0; i < n; i += GROUP)
		parse_plane(v, plane, i, n - i < GROUP ? n : i + GROUP, &p);

	/* Compressed. Then no transform, no color cache and no groups of codes. */
	Bits b = { head, 0, 0 };
	put(&b, 1 | filter << 2, 8 + 3);
	write_code(&b, p.uses, GREENS, codes);
	put_near_codes(&b);
	const size_t bits = p.more + count_bits(p.uses, GREENS, codes), start = b.out - head;
	const size_t size = start + (b.used + bits + 7) / 8, stored = n + 1;
	if ((size < stored ? size : stored) > most)
		return 0;
	if (!buffer_reserve(out, size < stored ? size + 16 : stored))
		return 413;
	uint8_t *const to = out->data + out->size;
	if (size >= stored) {
		to[0] = filter << 2;
		memcpy(to + 1, plane, n);
		out->size += stored;
		return 0;
	}
	memcpy(to, head, start);
	b.out = to + start;
	for (size_t i = 0; i < n; i += GROUP) {
		if (n > GROUP)
			parse_plane(v, plane, i, n - i < GROUP ? n : i + GROUP, &p);
		write_tokens(&b, v->tokens, p.tokens, codes);
	}
	out->size += size;
	return 0;
}

/* Replace each value by the difference to the one that continues the
 * gradient. line has the original row meanwhile. */
STEP void
filter_gradient(uint8_t *plane, int w, int h, uint8_t *line)
{
	for (int y = h - 1; y >= 0; y--) {
		uint8_t *const out = plane + (size_t) y * w;
		const uint8_t *const above = out - w;
		memcpy(line, out, w);
		if (y)
			out[0] = line[0] - above[0];
		for (int x = 1; x < w; x++) {
			const int guess = y ? line[x - 1] + above[x] - above[x - 1] : line[x - 1];
			out[x] = line[x] - (guess < 0 ? 0 : guess > 255 ? 255 : guess);
		}
	}
}

int
vp8l_alpha(Vp8l *v, uint8_t *plane, int w, int h, int search, Buffer *out)
{
	const size_t n = (size_t) w * h, start = out->size;
	if (!prepare(v, n, n < GROUP ? n : GROUP))
		return 413;
	int status = add_plane(v, plane, w, n, NO_FILTER, n + 1, out);
	const size_t size = out->size - start;
	/* Edges are smaller without a filter, but smooth transitions are not. */
	if (status || !search || 16 * size < 5 * n)
		return status;
	uint8_t *const line = scratch(v, w);
	if (!line)
		return 413;
	filter_gradient(plane, w, h, line);
	/* A smaller one takes the place of the first. */
	out->size = start;
	status = add_plane(v, plane, w, n, GRADIENT, size - 1, out);
	if (out->size == start)
		out->size += size;
	return status;
}

/* ---- Pictures with few colors ---- */

/* Green, red, blue and alpha of a pixel, in the order of their codes */
static const uint8_t channel_shift[4] = { 8, 16, 0, 24 };

/* Write the colors as the differences to the one before. */
STEP void
write_colors(Bits *b, const uint32_t *colors, int n)
{
	uint32_t uses[4][GREENS] = { { 0 } }, codes[4][GREENS];
	for (int c = 0; c < 4; c++) {
		uint32_t last = 0;
		for (int i = 0; i < n; i++) {
			const uint32_t x = colors[i] >> channel_shift[c];
			uses[c][(x - last) & 255]++;
			last = x;
		}
		write_code(b, uses[c], c ? LITERALS : GREENS, codes[c]);
	}
	PUT_ZERO(b);
	uint32_t last = 0;
	for (int i = 0; i < n; i++) {
		for (int c = 0; c < 4; c++) {
			const uint32_t code = codes[c][((colors[i] >> channel_shift[c]) - (last >> channel_shift[c])) & 255];
			spill(b);
			put(b, code & 0xffff, code >> 16);
		}
		last = colors[i];
	}
	spill(b);
}

static const uint32_t *
remove_padding(Vp8l *v, const uint32_t *pixels, int stride, int w, int h)
{
	uint32_t *const copy = scratch(v, (size_t) w * h * sizeof(*copy));
	for (int y = 0; copy && y < h; y++)
		memcpy(copy + (size_t) y * w, pixels + (size_t) y * stride, w * sizeof(*copy));
	return copy;
}

/* Replace the pixels by the indices of their colors. Returns 0 if there are
 * too many. */
STEP int
index_pixels(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, uint8_t *plane)
{
	uint32_t last = pixels[0];
	int index = find_color(v, last);
	for (int y = 0; y < h; y++, pixels += stride, plane += w)
		for (int x = 0; x < w;) {
			if (x + 16 <= w) {
				const vec color = wasm_i32x4_splat(last);
#define OTHER(i) wasm_v128_xor(wasm_v128_load(pixels + x + (i)), color)
				if (!wasm_v128_any_true(wasm_v128_or(wasm_v128_or(OTHER(0), OTHER(4)), wasm_v128_or(OTHER(8), OTHER(12))))) {
					wasm_v128_store(plane + x, wasm_i8x16_splat(index));
					x += 16;
					continue;
				}
#undef OTHER
			}
			for (const int end = x + 16 < w ? x + 16 : w; x < end; x++) {
				if (pixels[x] != last) {
					last = pixels[x];
					index = find_color(v, last);
					if (index < 0)
						return 0;
				}
				plane[x] = index;
			}
		}
	return 1;
}

/* Join each two neighbors of a row in one byte. The left one gets the lower
 * bits. What follows the last row can have any value. */
STEP void
join_indices(const uint8_t *in, int w, int h, int bits, uint8_t *out)
{
	const vec low = SPLAT16(0xff);
	for (int y = 0; y < h; y++) {
		for (int x = 0; x < w; x += 16) {
			const vec v = wasm_v128_load(in + x);
			const vec both = wasm_v128_and(wasm_v128_or(v, wasm_u16x8_shr(v, 8 - bits)), low);
			wasm_v128_store64_lane(out + x / 2, wasm_u8x16_narrow_i16x8(both, both), 0);
		}
		in += w;
		out += (w + 1) / 2;
		if (w & 1)
			out[-1] &= (1 << bits) - 1;
	}
}

/* The same symbol after sorting the colors. It has several indices of a few
 * bits, or one of 8 bits. */
INLINE unsigned
sorted_symbol(unsigned symbol, const uint8_t *ranks, int bits)
{
	unsigned x = 0;
	for (int i = 0; i < 8; i += bits)
		x |= ranks[symbol >> i & ((1 << bits) - 1)] << i;
	return x;
}

int
vp8l_colors(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, int search, Buffer *out)
{
	const size_t n = (size_t) w * h;
	Parsed p = { 0 };
	uint32_t distances[DISTANCES] = { 0 };
	int bits = 8;                /* per index */
	/* The numbers in the slots have 24 bits. */
	if (++v->picture >> 24) {
		memset(v->slots, 0, sizeof(v->slots));
		v->picture = 1;
	}
	v->count = 0;
	if (!prepare(v, n, n + SLACK / 4) || !buffer_reserve(out, HEAD))
		return 413;
	if (search) {
		/* There are no tokens yet, so their memory is free. */
		uint8_t *plane = scratch(v, n + SLACK), *other = (uint8_t *) v->tokens;
		if (!plane)
			return 413;
		if (!index_pixels(v, pixels, stride, w, h, plane))
			return 415;
		bits = v->count <= 2 ? 1 : v->count <= 4 ? 2 : v->count <= 16 ? 4 : 8;
		int row = w;
		for (int b = bits; b < 8; b *= 2) {
			join_indices(plane, row, h, b, other);
			uint8_t *const joined = other;
			other = plane;
			plane = joined;
			row = (row + 1) / 2;
		}
		const size_t bytes = (size_t) row * h;
		if (plane != v->scratch)
			plane = memcpy(v->scratch, plane, bytes);
		compare_bytes(plane, bytes, row, v->above);
		compare_bytes(plane, bytes, 1, v->left);
		find_matches(v, plane, row, bytes, &p, distances);
	}
	else {
		if (stride != w)
			pixels = remove_padding(v, pixels, stride, w, h);
		if (!pixels)
			return 413;
		compare_pixels(pixels, n, w, v->above);
		compare_pixels(pixels, n, 1, v->left);
		if (parse_pixels(v, pixels, n, &p))
			return 415;
	}

	/* Colors in order have small differences. The tokens keep the indices
	 * by the first use. Only their codes are different ones. */
	uint64_t order[LITERALS];
	uint32_t colors[LITERALS], uses[GREENS] = { 0 }, sorted[GREENS], codes[GREENS], distance_codes[DISTANCES], opaque = 255;
	uint8_t ranks[LITERALS];
	int count = v->count;
	for (int i = 0; i < count; i++)
		order[i] = (uint64_t) v->colors[i] << 32 | i;
	sort(order, count);
	for (int i = 0; i < count; i++) {
		colors[i] = order[i] >> 32;
		opaque &= colors[i] >> 24;
		ranks[(uint32_t) order[i]] = i;
	}
	for (; !search && count < COLORS_MIN; count++)
		colors[count] = colors[count - 1];
	for (int i = 0; i < GREENS; i++)
		if (p.uses[i])
			uses[i < LITERALS ? sorted_symbol(i, ranks, bits) : i] = p.uses[i];

	Bits b = { out->data + out->size, 0, 0 };
	put(&b, 0x2f, 8);
	put(&b, w - 1, 14);
	put(&b, h - 1, 14);
	put(&b, opaque != 255, 4);
	spill(&b);
	/* A color table, and no color cache in it. */
	put(&b, 1 | 3 << 1 | (count - 1) << 3, 12);
	spill(&b);
	write_colors(&b, colors, count);
	/* No other transform, no color cache and no groups of codes. */
	put(&b, 0, 3);
	write_code(&b, uses, GREENS, sorted);
	size_t size = p.more + count_bits(uses, GREENS, sorted);
	if (search) {
		put_zeros(&b);
		write_code(&b, distances, DISTANCES, distance_codes);
		size += count_bits(distances, DISTANCES, distance_codes);
	}
	else
		put_near_codes(&b);
	for (int i = 0; i < GREENS; i++)
		if (p.uses[i])
			codes[i] = sorted[i < LITERALS ? sorted_symbol(i, ranks, bits) : i];
	return finish(v, &p, size, codes, search ? distance_codes : NULL, &b, out) ? 0 : 413;
}

/* ---- Any picture, in a simple way ---- */

/* The difference of each channel */
INLINE uint32_t
subtract(uint32_t a, uint32_t b)
{
	const uint32_t high = (a | 0x00ff00ff) - (b & 0xff00ff00), low = (a | 0xff00ff00) - (b & 0x00ff00ff);
	return (high & 0xff00ff00) | (low & 0x00ff00ff);
}

/* A pixel after the transform that subtracts its green from red and blue */
INLINE uint32_t
less_green(uint32_t pixel)
{
	return subtract(pixel, (pixel >> 8 & 255) * 0x00010001);
}

/* The difference to the average of the left pixel and the one above */
INLINE uint32_t
less_near(const uint32_t *p, int stride, int x, int y)
{
	const uint32_t left = x ? less_green(p[-1]) : 0, above = y ? less_green(p[-stride]) : 0;
	const uint32_t near = !x && !y ? 0xff000000 : !y ? left : !x ? above :
		((left ^ above) >> 1 & 0x7f7f7f7f) + (left & above);
	return subtract(less_green(*p), near);
}

_Static_assert(sizeof(((Plain *) 0)->codes[0]) == GREENS * 4 && sizeof(((Plain *) 0)->head) == HEAD, "");

void
vp8l_plan_plain(Plain *p, const uint32_t *pixels, int stride, int w, int h)
{
	enum { AVERAGE = 7, BLOCK = 9 };
	uint32_t uses[4][GREENS] = { { 0 } }, opaque = 255;
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			const uint32_t *const from = pixels + (size_t) y * stride + x, rest = less_near(from, stride, x, y);
			opaque &= *from >> 24;
			for (int c = 0; c < 4; c++)
				uses[c][rest >> channel_shift[c] & 255]++;
		}
	Bits b = { p->head, 0, 0 };
	put(&b, 0x2f, 8);
	put(&b, w - 1, 14);
	put(&b, h - 1, 14);
	put(&b, opaque != 255, 4);
	spill(&b);
	/* Subtract green, then predict. The picture with the predictors has the
	 * same one everywhere. */
	put(&b, 1 | 2 << 1, 3);
	put(&b, 1 | 0 << 1 | (BLOCK - 2) << 3, 6);
	put(&b, 0, 1);
	put(&b, 1 | 1 << 2 | AVERAGE << 3, 11);
	put_zeros(&b);
	PUT_ZERO(&b);
	spill(&b);
	/* No other transform, no color cache and no groups of codes */
	put(&b, 0, 3);
	size_t bits = 0;
	for (int c = 0; c < 4; c++) {
		write_code(&b, uses[c], c ? LITERALS : GREENS, p->codes[c]);
		bits += count_bits(uses[c], LITERALS, p->codes[c]);
	}
	PUT_ZERO(&b);
	spill(&b);
	p->alpha = opaque != 255;
	p->start = b.out - p->head;
	p->bits = b.bits;
	p->used = b.used;
	p->size = p->start + (b.used + bits + 7) / 8;
}

int
vp8l_write_plain(const Plain *p, const uint32_t *pixels, int stride, int w, int h, Output *out)
{
	/* A pixel has at most 60 bits. The last bits of a piece stay unused. */
	enum { PIXELS = 128 };
	Bits b = { NULL, p->bits, p->used };
	if (!output_write(out, p->head, p->start))
		return 0;
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w;) {
			size_t room;
			uint8_t *const to = output_space(out, 8 * PIXELS + 8, &room);
			if (!to)
				return 0;
			b.out = to;
			for (const int end = w - x < PIXELS ? w : x + PIXELS; x < end; x++) {
				const uint32_t rest = less_near(pixels + (size_t) y * stride + x, stride, x, y);
				for (int c = 0; c < 4; c++) {
					const uint32_t code = p->codes[c][rest >> channel_shift[c] & 255];
					put(&b, code & 0xffff, code >> 16);
					if (c & 1)
						spill(&b);
				}
			}
			output_used(out, b.out - to);
		}
	return output_write(out, (const uint8_t[]) { b.bits }, b.used > 0);
}
