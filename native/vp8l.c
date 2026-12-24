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
	/* A token has nine bits for its symbol. Tables for tokens have an entry
	 * for each value of them. */
	SYMBOLS = 512,
	/* The tree for a code has two nodes for each symbol. This is more, so that
	 * a number can be limited quickly. */
	NODES = 1024,
	/* A prefix code takes less than this, with the bytes that spill() writes
	 * behind it. */
	CODE_ROOM = 512,
	/* A color table with more than 16 entries has one byte per index. This
	 * is smaller than several indices in a byte without a search. */
	COLORS_MIN = 17,
	/* The colors take less than this, and everything before the tokens. */
	COLORS_ROOM = 4096,
	HEAD = 5120,
	/* More room than the tokens need, so that many of them surely fit until
	 * the end */
	SPARE = 256,
	SLACK = 32,                /* readable bytes behind a plane */
	/* The tokens for this many pixels of an alpha plane are kept. If there
	 * are more pixels, their tokens are found twice. */
	GROUP = 1 << 18,
};

int
buffer_reserve(Buffer *b, size_t more)
{
	if (more <= b->room - b->size)
		return 1;
	if (more > MOST_BUFFER - b->size)
		return 0;
	size_t room = b->room + b->room / 2;
	if (room < b->size + more)
		room = b->size + more;
	if (room > MOST_BUFFER)
		room = MOST_BUFFER;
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
	v->tokens_room = v->scratch_room = v->mask_size = 0;
}

void
vp8l_free(Vp8l *v)
{
	if (!v)
		return;
	vp8l_trim(v);
	free(v);
}

/* The copies whose size isn't constant. Next to calls that return new memory,
 * a proof about them would take very long. */
INLINE void
copy_data(void *to, const void *from, size_t n)
PROMISE(
	needs(object(to, n) && object(from, n))
	writes(whole(to))
)
{
	memcpy(to, from, n);
}

/* ---- Bits ---- */

typedef struct {
	uint8_t *out;
	uint64_t bits;
	unsigned used;
} Bits;

/* In promises: there is room for n bytes, with those behind the end, */
#define BITS(b, n) (object(b, sizeof(Bits)) && object((b)->out, n) && (b)->used <= 24)
/* and at most n bytes became complete. */
#define WROTE(b, n) (within(before((b)->out), (b)->out, before((b)->out) + (n)) && (b)->used <= 7)
/* In loops: since b wrote at `start`, it got at most n bits. */
#define GOT(b, start, n) (together((b).out, start) && moved((b).out, start) <= (n) / 8 && \
	8 * moved((b).out, start) + (b).used <= (n))

/* At most 56 bits fit between two calls of spill. */
INLINE void
put(Bits *b, uint64_t x, unsigned n)
{
	b->bits |= x << b->used;
	b->used += n;
}

/* Write the complete bytes, and up to seven more. */
INLINE void
spill(Bits *b)
{
	memcpy(b->out, &b->bits, 8);
	b->out += b->used / 8;
	b->bits >>= b->used & 56;
	b->used &= 7;
}

/* ---- Prefix codes ---- */

/* Move a[i] in front of the larger ones, in steps of `gap`. */
INLINE void
insert(uint64_t *a, int i, int gap)
PROMISE(
	needs(object(a, sizeof(*a) * ((size_t) i + 1)) && gap >= 1 && i >= gap && i < GREENS)
	writes(whole(a))
)
{
	const uint64_t x = a[i];
	for (; i >= gap && a[i - gap] > x; i -= gap)
	LOOP(
		writes(i, whole(a))
		keeps(i >= 0 && i <= entered(i))
		lessens(i)
	)
		a[i] = a[i - gap];
	a[i] = x;
}

static const uint8_t gaps[] = { 132, 57, 23, 10, 4, 1 };

STEP void
sort(uint64_t *a, int n)
PROMISE(
	needs(object(a, sizeof(*a) * n) && n >= 0 && n <= GREENS)
	writes(whole(a))
)
{
	for (int g = 0; g < 6; g++)
	COUNTS(g, 6, whole(a))
		for (int gap = gaps[g], i = gap; i < n; i++)
		LOOP(
			writes(i, whole(a))
			keeps(i >= gap)
			lessens(n - i)
		)
			insert(a, i, gap);
}

/* Take the lightest node without a parent, and give it this one. Leaves come
 * before other nodes of the same weight. */
INLINE uint32_t
take(const uint32_t *weight, uint16_t *parent, int n, int *leaf, int *node, int next)
{
	const int from = *leaf < n && (*node == next || weight[*leaf] <= weight[*node]) ? (*leaf)++ : (*node)++;
	parent[from] = next;
	return weight[from];
}

/* In promises: how many entries the tables for codes can have */
#define TABLE_SIZE(size) ((size) == 32 || (size) == LITERALS || (size) == SYMBOLS)

/* Find the lengths of the codes for two or more symbols, and the number of
 * codes with each length. Each key is the number of uses in the upper half,
 * and the symbol, which is below `size`. The keys get sorted. */
STEP void
make_lengths(uint64_t *keys, int n, int limit, uint8_t *lengths, int size, uint32_t *counts)
PROMISE(
	needs(TABLE_SIZE(size) && object(keys, sizeof(*keys) * n) && object(lengths, size) && object(counts, sizeof(*counts) * 16))
	needs(n >= 2 && n <= GREENS && (limit == 7 || limit == 15))
	writes(whole(keys), whole(lengths), whole(counts))
)
{
	uint32_t weight[NODES];
	uint16_t parent[NODES];
	uint8_t depth[NODES];
	const int root = 2 * n - 2;

	sort(keys, n);
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(weight))
		weight[i] = keys[i] >> 32;
	/* Join the two lightest nodes. The new ones are in order as well. */
	for (int next = n, leaf = 0, node = n; next <= root; next++)
	LOOP(
		writes(next, leaf, node, whole(weight), whole(parent))
		keeps(next <= root + 1 && leaf >= 0 && leaf <= n && node >= n && node <= next && leaf + node == 2 * next - n)
		lessens(root + 1 - next)
	)
	{
		const uint32_t first = take(weight, parent, n, &leaf, &node, next);
		weight[next] = first + take(weight, parent, n, &leaf, &node, next);
	}
	memset(counts, 0, sizeof(*counts) * 16);
	depth[root] = 0;
	for (int i = root - 1; i >= 0; i--)
	LOOP(
		writes(i, whole(depth), whole(counts))
		keeps(i >= -1 && i < root)
		lessens(i + 1)
	)
	{
		depth[i] = depth[parent[i] % NODES] + 1;
		if (i < n)
			counts[depth[i] > limit ? limit : depth[i]]++;
	}
	/* Codes which were too long took too much space. Shorter ones give
	 * some of theirs. There always is one with more than one bit then. */
	uint32_t space = 0;
	for (int i = 1; i <= limit; i++)
	COUNTS(i, limit + 1, space)
		space += counts[i] << (limit - i);
	for (; space > 1u << limit; space--)
	LOOP(
		writes(space, whole(counts))
		keeps(1)
		lessens(space)
	)
	{
		int i = limit - 1;
		while (i > 1 && !counts[i])
		LOOP(
			writes(i)
			keeps(i >= 1 && i < limit)
			lessens(i)
		)
			i--;
		counts[limit]--;
		counts[i]--;
		counts[i + 1] += 2;
	}
	/* The lightest symbols get the longest codes. */
	uint32_t left = counts[limit];
	for (int i = 0, length = limit; i < n; i++)
	LOOP(
		writes(i, length, left, whole(lengths))
		keeps(i >= 0 && i <= n && length >= 1 && length <= limit)
		lessens(n - i)
	)
	{
		while (!left && length > 1)
		LOOP(
			writes(length, left)
			keeps(length >= 1 && length <= limit)
			lessens(length)
		)
			left = counts[--length];
		left--;
		lengths[keys[i] & (size - 1)] = length;
	}
}

/* In promises: a table with this many codes, which have at most this many bits.
 * Each table of a promise needs another name for k. */
#define CODES(k, codes, size, limit) every(k, SYMBOLS, k >= (size) || (codes)[k] >> 16 <= (limit))

/* A code of this length, as put() needs it: its bits in the order of the
 * output, and the length from bit 16 */
INLINE uint32_t
ordered(uint32_t x, unsigned length)
{
	x <<= 16 - length;
	x = (x & 0x5555) << 1 | (x >> 1 & 0x5555);
	x = (x & 0x3333) << 2 | (x >> 2 & 0x3333);
	x = (x & 0x0f0f) << 4 | (x >> 4 & 0x0f0f);
	x = (x & 0x00ff) << 8 | x >> 8;
	return x | length << 16;
}

/* Find the codes of these symbols from their lengths. */
STEP void
make_codes(const uint16_t *symbols, int n, const uint8_t *lengths, int limit, const uint32_t *counts, uint32_t *codes, int size)
PROMISE(
	needs(TABLE_SIZE(size) && object(symbols, sizeof(*symbols) * n) && object(lengths, size) && object(counts, sizeof(*counts) * 16))
	needs(object(codes, sizeof(*codes) * size) && CODES(k_, codes, size, limit))
	needs(n >= 1 && n <= GREENS && (limit == 7 || limit == 15))
	writes(bytes(codes, sizeof(*codes) * size))
	gives(CODES(k_, codes, size, limit))
)
{
	uint32_t next[16] = { 0 };
	for (int i = 2; i < 16; i++)
	COUNTS(i, 16, whole(next))
		next[i] = (next[i - 1] + counts[i - 1]) << 1;
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, whole(next), bytes(codes, sizeof(*codes) * size))
		keeps(i >= 0 && i <= n && CODES(k_, codes, size, limit))
		lessens(n - i)
	)
	{
		const unsigned symbol = symbols[i] & (size - 1), length = lengths[symbol] & limit;
		codes[symbol] = ordered(next[length]++, length);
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
PROMISE(
	needs(object(r, sizeof(Runs)) && n >= 0 && n <= GREENS && r->n >= 0 && r->n <= GREENS - n)
	writes(*r)
	gives(r->n >= before(r->n) && r->n <= before(r->n) + n)
)
{
	while (n > 10)
	LOOP(
		writes(n, *r)
		keeps(n >= 0 && n <= entered(n) && r->n >= entered(r->n) && r->n <= entered(r->n) + entered(n) - n)
		lessens(n)
	)
	{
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
PROMISE(
	needs(object(r, sizeof(Runs)) && object(symbols, sizeof(*symbols) * n) && object(lengths, SYMBOLS))
	needs(r->n == 0 && n >= 1 && n <= GREENS)
	writes(*r)
	gives(r->n >= 0 && r->n <= GREENS)
)
{
	int end = 0, last = 8;
	for (int i = 0; i < n;)
	LOOP(
		writes(i, end, last, *r)
		keeps(i >= 0 && i <= n && end >= 0 && end <= GREENS && r->n >= 0 && r->n <= end)
		lessens(n - i)
	)
	{
		const int first = symbols[i];
		/* The symbols are in order, so they never end here. */
		if (first < end || first >= GREENS)
			break;
		const int length = lengths[first];
		int run = 1;
		while (i + run < n && symbols[i + run] == first + run && first + run < GREENS && lengths[first + run] == length)
		LOOP(
			writes(run)
			keeps(run >= 1 && run <= n - i && run <= GREENS - first)
			lessens(n - run)
		)
			run++;
		add_zeros(r, first - end);
		end = first + run;
		i += run;
		if (length != last) {
			add_run(r, length, 0);
			run--;
		}
		last = length;
		while (run > 2)
		LOOP(
			writes(run, *r)
			keeps(run >= 0 && r->n >= 0 && r->n <= end - run)
			lessens(run)
		)
		{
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
PROMISE(
	needs(BITS(b, CODE_ROOM))
	needs(object(symbols, sizeof(*symbols) * n) && object(lengths, SYMBOLS) && n >= 1 && n <= GREENS)
	writes(*b, whole(b->out))
	gives(WROTE(b, CODE_ROOM - 8))
)
{
	Runs r;
	r.n = 0;
	add_lengths(&r, symbols, n, lengths);

	/* The lengths have a prefix code themselves. */
	uint64_t keys[CODE_LENGTHS];
	uint32_t uses[32] = { 0 }, codes[32] = { 0 };
	uint16_t used[CODE_LENGTHS] = { 0 };
	uint8_t bits[32] = { 0 };
	uint32_t counts[16];
	int m = 0, listed = CODE_LENGTHS;
	for (int i = 0; i < r.n; i++)
	COUNTS(i, r.n, whole(uses))
		uses[r.symbol[i] & 31]++;
	for (int i = 0; i < CODE_LENGTHS; i++)
	LOOP(
		writes(i, m, whole(used), whole(keys))
		keeps(i >= 0 && i <= CODE_LENGTHS && m >= 0 && m <= i)
		lessens(CODE_LENGTHS - i)
	)
		if (uses[i]) {
			used[m] = i;
			keys[m++] = (uint64_t) uses[i] << 32 | i;
		}
	if (m > 1) {
		make_lengths(keys, m, 7, bits, 32, counts);
		make_codes(used, m, bits, 7, counts, codes, 32);
	}
	else                               /* takes no bits */
		bits[used[0] % 32] = 1;
	while (listed > 4 && !bits[length_order[listed - 1]])
	LOOP(
		writes(listed)
		keeps(listed >= 4 && listed <= CODE_LENGTHS)
		lessens(listed)
	)
		listed--;
	Bits t = *b;
	put(&t, (listed - 4) << 1, 5);
	for (int i = 0; i < listed; i++)
	LOOP(
		writes(i, t, whole(b->out))
		keeps(i >= 0 && i <= listed && t.used <= 29 && GOT(t, b->out, 29 + 3 * (unsigned) i))
		lessens(listed - i)
	)
	{
		remember(t.out, b->out);
		put(&t, bits[length_order[i]], 3);
		spill(&t);
	}
	/* The number of runs, which are at least two. All other symbols are
	 * not used. */
	const unsigned more = r.n > 2 ? r.n - 2 : 0, wide = (31 - __builtin_clz(more | 1)) / 2;
	put(&t, 1 | wide << 1, 4);
	put(&t, more, 2 + 2 * wide);
	for (int i = 0; i < r.n; i++)
	LOOP(
		writes(i, t, whole(b->out))
		keeps(i >= 0 && i <= r.n && t.used <= 43 && GOT(t, b->out, 100 + 14 * (unsigned) i))
		lessens(r.n - i)
	)
	{
		const int symbol = r.symbol[i] & 31;
		remember(t.out, b->out);
		spill(&t);
		put(&t, codes[symbol] & 0xffff, codes[symbol] >> 16);
		put(&t, r.extra[i], length_extra[symbol]);
	}
	remember(t.out, b->out);
	spill(&t);
	*b = t;
}

/* The code for a zero, or for nothing */
#define PUT_ZERO(b) put(b, 1, 4)
/* In loops: how many of the first four bits are set */
#define BITS_OF(x) (((x) & 1) + ((x) >> 1 & 1) + ((x) >> 2 & 1) + ((x) >> 3))

/* The table for the codes of bytes has an entry for each of them. All others
 * are for tokens, with twice as many. (writes() accepts no "?".) */
#define ENTRIES(symbols) (LITERALS << ((symbols) != LITERALS))
_Static_assert(ENTRIES(LITERALS) == LITERALS && ENTRIES(GREENS) == SYMBOLS && ENTRIES(DISTANCES) == SYMBOLS, "");

/* Write a prefix code for symbols with these numbers of uses, and return it
 * in codes. Those of the other symbols stay the same. */
STEP void
write_code(Bits *b, const uint32_t *uses, int size, uint32_t *codes)
PROMISE(
	needs(BITS(b, CODE_ROOM))
	needs(object(uses, sizeof(*uses) * size) && size >= 4 && size <= GREENS && size % 4 == 0)
	needs(object(codes, sizeof(*codes) * ENTRIES(size)) && CODES(k_, codes, ENTRIES(size), 15))
	writes(*b, whole(b->out), bytes(codes, sizeof(*codes) * ENTRIES(size)))
	gives(WROTE(b, CODE_ROOM - 8) && CODES(k_, codes, ENTRIES(size), 15))
)
{
	const int entries = ENTRIES(size);
	uint64_t keys[GREENS];
	uint16_t symbols[GREENS];
	uint8_t lengths[SYMBOLS];
	uint32_t counts[16];
	int n = 0;
	for (int i = 0; i < size; i += 4)
	LOOP(
		writes(i, n, whole(keys), whole(symbols))
		keeps(i >= 0 && i <= size && i % 4 == 0 && n >= 0 && n <= i)
		lessens(size - i)
	)
	{
		const vec zero = wasm_i32x4_const_splat(0);
		unsigned some = wasm_i32x4_bitmask(wasm_i32x4_ne(wasm_v128_load(uses + i), zero));
		for (; some; some &= some - 1)
		LOOP(
			writes(some, n, whole(keys), whole(symbols))
			keeps(some < 16 && n >= 0 && n <= i + 4 - (int) BITS_OF(some))
			lessens(some)
		)
		{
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
		codes[first & (entries - 1)] = (n - 1) << 16;
		if (n == 2) {
			put(b, symbols[1], 8);
			codes[symbols[1] & (entries - 1)] = 1 | 1 << 16;
		}
		spill(b);
		return;
	}
	make_lengths(keys, n, 15, lengths, entries, counts);
	make_codes(symbols, n, lengths, 15, counts, codes, entries);
	write_lengths(b, symbols, n, lengths);
}

/* ---- Matches ---- */

/* The bytes of a mask for n elements. Reading a run of them goes on behind
 * the last one. */
#define MASK(n) ((n) / 8 + LENGTH_MAX / 8 + 16)

/* Set a bit for each of n elements which equals the one d before it. The mask
 * is followed by zeros. */
#define COMPARISON(name, type, EQUAL16) \
STEP void \
name(const type *p, size_t n, size_t d, uint8_t *mask) \
PROMISE( \
	needs(object(p, sizeof(type) * n) && object(mask, MASK(n)) && d >= 1 && d <= n && n <= VP8L_AREA) \
	writes(whole(mask)) \
) \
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
PROMISE(
	needs(object(mask, MASK(i)) && i < VP8L_AREA)
	writes()
	gives(returned <= LENGTH_MAX)
)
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

/* A token has its symbol in the first bits, then the number of the bits
 * after the code, and these: the rest of the length, and the distance. */
enum { TOKEN_MORE = 9, TOKEN_BITS = 13 };

typedef struct {
	size_t tokens;
	size_t more;               /* all the bits after the codes */
	uint32_t uses[GREENS];
} Parsed;

/* In promises: v has the masks for n elements, and there is room for this
 * many tokens. */
#define MASKED(v, n) (object((v)->above, (v)->mask_size) && object((v)->left, (v)->mask_size) && \
	(v)->mask_size >= MASK(n) && (v)->mask_size <= VP8L_AREA)
#define TOKENS(v, n) (object((v)->tokens, sizeof(uint32_t) * (v)->tokens_room) && \
	(v)->tokens_room >= (n) && (v)->tokens_room <= VP8L_AREA + 9)
#define READY(v, n, tokens) needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v)) needs(MASKED(v, n)) needs(TOKENS(v, tokens))

/* In writes(): what find_color() changes, and as its last part, the same for
 * scratch() with everything in this memory */
#define FOUND(v) (v)->count, bytes((v)->colors, sizeof((v)->colors)), bytes((v)->slots, sizeof((v)->slots))
#define SCRATCH(v) pointer((v)->scratch), (v)->scratch_room; (v)->scratch != NULL: whole((v)->scratch)

/* The index of a color in this picture. Returns -1 for one too many. */
INLINE int
find_color(Vp8l *v, uint32_t color)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v))
	writes(FOUND(v))
	gives(VP8L_COUNT(v) && returned >= -1 && returned < LITERALS)
)
{
	const uint64_t key = (uint64_t) v->picture << 32 | color;
	int again = 0;             /* did it go on with the first slot? */
	for (uint32_t i = color * 0x9e3779b1u >> 22;;)
	LOOP(
		writes(i, again)
		keeps(i < VP8L_SLOTS && (again == 0 || again == 1))
		lessens((again ? 1 : 2) * VP8L_SLOTS - i)
	)
	{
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
		if (++i == VP8L_SLOTS) {
			if (again)               /* never, since most slots are free */
				return -1;
			again = 1;
			i = 0;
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
	for (size_t i = from; i < to;)
	LOOP(
		writes(i, token, more, whole(v->tokens), bytes(result->uses, sizeof(result->uses)), FOUND(v))
		keeps(i >= from && i <= to + LENGTH_MAX && VP8L_COUNT(v))
		keeps(together(token, v->tokens) && moved(token, v->tokens) <= sizeof(uint32_t) * ((i < to ? i : to) - from))
		lessens(to + LENGTH_MAX - i)
	)
	{
		remember(token, v->tokens);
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
PROMISE(
	READY(v, to, to - from)
	needs(object(plane, to) && object(result, sizeof(Parsed)) && from < to && to <= VP8L_AREA)
	writes(whole(v->tokens), FOUND(v), *result)
	gives(returned == 0 && result->tokens <= to - from && VP8L_COUNT(v))
)
{
	return parse(v, plane, NULL, from, to, result);
}

static __attribute__((noinline)) int
parse_pixels(Vp8l *v, const uint32_t *pixels, size_t n, Parsed *result)
PROMISE(
	READY(v, n, n)
	needs(object(pixels, sizeof(uint32_t) * n) && object(result, sizeof(Parsed)) && n >= 1 && n <= VP8L_AREA)
	writes(whole(v->tokens), FOUND(v), *result)
	gives(VP8L_COUNT(v) && ((returned == 0 && result->tokens <= n) || returned == 415))
)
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
PROMISE(
	needs(distance >= 1 && distance <= VP8L_AREA && w >= 1 && w <= 8192)
	writes()
	gives(returned >= 1)
)
{
	const size_t y = distance / w, x = distance % w;
	if (x <= 8 && y < 8)
		return near_codes[16 * y + 8 - x] + 1;
	if (x + 8 > w && y < 7)
		return near_codes[16 * (y + 1) + 8 + w - x] + 1;
	return distance + NEAR_CODES;
}

/* How many bytes from i equal those from j, which is before it: up to most.
 * It reads up to 15 bytes more. */
INLINE unsigned
equal_bytes(const uint8_t *plane, size_t i, size_t j, unsigned most)
PROMISE(
	needs(object(plane, i + most + 15) && j < i && i < VP8L_AREA && most >= 1 && most <= LENGTH_MAX)
	writes()
	gives(returned <= most)
)
{
	const uint8_t *const a = plane + i, *const b = plane + j;
	unsigned n = 0;
	for (;;)
	LOOP(
		writes(n)
		keeps(n % 16 == 0 && n < most)
		lessens(most - n)
	)
	{
		const unsigned other = wasm_i8x16_bitmask(wasm_i8x16_ne(wasm_v128_load(a + n), wasm_v128_load(b + n)));
		if (other) {
			n += __builtin_ctz(other);
			break;
		}
		n += 16;
		if (n >= most)
			break;
	}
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

/* How many bytes are equal, and the code for their distance */
typedef struct {
	unsigned length, code;
} Match;

/* How far to the left the pixels around those above are: four in the line above,
 * and three in the one before it. Then the codes of their distances */
static const int8_t near_dx[7] = { 1, -1, 2, -2, 0, 1, -1 };
static const uint8_t near_code[7] = { 3, 4, 9, 10, 5, 7, 8 };

/* Compare four bytes with those around the pixels above. */
INLINE Match
match_near(const uint8_t *plane, size_t i, int w, unsigned most, Match m)
PROMISE(
	needs(object(plane, i + most + 15) && i >= 2 * (size_t) w + 2 && i < VP8L_AREA && most >= 4 && most <= LENGTH_MAX)
	needs(w > 4 && w <= 8192 && m.length <= LENGTH_MAX && m.code >= 1 && m.code <= NEAR_CODES)
	writes()
	gives(returned.length <= LENGTH_MAX && returned.code >= 1 && returned.code <= NEAR_CODES)
)
{
	const uint8_t *const p = plane + i;
	const vec bytes = wasm_v128_load32_splat(p);
	const vec first = wasm_v128_load(p - w - 2), second = wasm_v128_load(p - 2 * w - 2);
	unsigned hits = wasm_i32x4_bitmask(wasm_i32x4_eq(bytes,
		pick8(first, 1, 2, 3, 4, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 7)));
	hits |= wasm_i32x4_bitmask(wasm_i32x4_eq(bytes,
		pick8(second, 2, 3, 4, 5, 1, 2, 3, 4, 3, 4, 5, 6, 3, 4, 5, 6))) << 4 & 0x70;
	for (; hits; hits &= hits - 1)
	LOOP(
		writes(hits, m)
		keeps(hits < 0x80 && m.length <= LENGTH_MAX && m.code >= 1 && m.code <= NEAR_CODES)
		lessens(hits)
	)
	{
		const int k = __builtin_ctz(hits);
		const unsigned other = equal_bytes(plane, i, i - (k < 4 ? w : 2 * w) - near_dx[k], most);
		if (other > m.length + 1) {
			m.length = other;
			m.code = near_code[k];
		}
	}
	return m;
}

/* The entry of v->recent for four bytes */
INLINE uint32_t
slot_of(const uint8_t *p)
{
	uint32_t x;
	memcpy(&x, p, 4);
	return x * 0x9e3779b1u >> 20;
}

/* Compare with the last place that had the same four bytes. */
INLINE Match
match_far(int32_t *recent, const uint8_t *plane, size_t i, int w, unsigned most, Match m)
PROMISE(
	needs(object(recent, sizeof(int32_t) * VP8L_PLACES) && object(plane, i + most + 15))
	needs(i < VP8L_AREA && most >= 4 && most <= LENGTH_MAX)
	needs(w >= 1 && w <= 8192 && m.length <= LENGTH_MAX && m.code >= 1 && m.code <= FARTHEST)
	writes(bytes(recent, sizeof(int32_t) * VP8L_PLACES))
	gives(returned.length <= LENGTH_MAX && returned.code >= 1 && returned.code <= FARTHEST)
)
{
	const uint32_t slot = slot_of(plane + i);
	const size_t last = recent[slot];
	recent[slot] = i;
	/* There is none if it is -1. */
	if (last < i && m.length < 8) {
		const unsigned other = equal_bytes(plane, i, last, most);
		/* A distance without a short code takes more bits. */
		if (other > m.length + 1 && other > 2) {
			const unsigned far = distance_code(i - last, w);
			if (far <= NEAR_CODES || (far <= FARTHEST && other > m.length + 2 && other > 5)) {
				m.length = other;
				m.code = far;
			}
		}
	}
	return m;
}

/* The places inside of a match, after its first one */
INLINE void
skip_match(int32_t *recent, const uint8_t *plane, size_t i, unsigned length, size_t n)
PROMISE(
	needs(object(recent, sizeof(int32_t) * VP8L_PLACES) && object(plane, n) && i < n && n <= VP8L_AREA && length <= LENGTH_MAX)
	writes(bytes(recent, sizeof(int32_t) * VP8L_PLACES))
)
{
	for (size_t k = i + 1; k < i + length && k + 4 <= n; k++)
	LOOP(
		writes(k, bytes(recent, sizeof(int32_t) * VP8L_PLACES))
		keeps(k > i && k <= i + LENGTH_MAX + 1)
		lessens(i + LENGTH_MAX + 1 - k)
	)
		recent[slot_of(plane + k)] = k;
}

/* Find the tokens for a plane with matches at any distance. The token of the
 * distance follows that of the length. */
STEP void
find_matches(Vp8l *v, const uint8_t *plane, int w, size_t n, Parsed *result, uint32_t *distances)
PROMISE(
	READY(v, n, n + 1)
	needs(object(plane, n + SLACK) && object(result, sizeof(Parsed)) && object(distances, sizeof(uint32_t) * DISTANCES))
	needs(w >= 1 && w <= 8192 && n >= 1 && n <= VP8L_AREA)
	writes(whole(v->tokens), bytes(v->recent, sizeof(v->recent)), *result, whole(distances))
	gives(result->tokens <= n + 1)
)
{
	const uint8_t *const above = v->above, *const left = v->left;
	uint32_t *token = v->tokens;
	uint32_t *const uses = result->uses;
	int32_t *const recent = v->recent;
	size_t more = 0;
	memset(recent, 0xff, sizeof(v->recent));
	for (size_t i = 0; i < n;)
	LOOP(
		writes(i, token, more, whole(v->tokens), bytes(v->recent, sizeof(v->recent)), bytes(result->uses, sizeof(result->uses)), whole(distances))
		keeps(i <= n + LENGTH_MAX && together(token, v->tokens) && moved(token, v->tokens) <= sizeof(uint32_t) * (i <= n ? i : n + 1))
		lessens(n + LENGTH_MAX - i)
	)
	{
		remember(token, v->tokens);
		Match m = { run_at(above, i), 1 };
		unsigned other = run_at(left, i);
		if (m.length > 56)
			m.length = long_run(above, i);
		if (other > 56)
			other = long_run(left, i);
		if (other > m.length)
			m = (Match) { other, 2 };
		const size_t rest = n - i;
		if (m.length < 32 && rest >= 4) {
			const unsigned most = rest < LENGTH_MAX ? rest : LENGTH_MAX;
			if (w > 4 && i >= 2 * (size_t) w + 2)
				m = match_near(plane, i, w, most, m);
			m = match_far(recent, plane, i, w, most, m);
		}
		if (m.length < 3) {
			uses[plane[i]]++;
			*token++ = plane[i];
			i++;
			continue;
		}
		token[0] = prefix_token(m.length, LITERALS);
		token[1] = prefix_token(m.code, 0);
		uses[token[0] & 511]++;
		distances[token[1] & 511]++;
		more += (token[0] >> TOKEN_MORE & 15) + (token[1] >> TOKEN_MORE & 15);
		token += 2;
		skip_match(recent, plane, i, m.length, n);
		i += m.length;
	}
	result->tokens = token - v->tokens;
	result->more = more;
}

/* Memory for a picture of n pixels, and this many tokens. */
static int
make_tables(Vp8l *v, size_t n, size_t tokens)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && n >= 1 && n <= VP8L_AREA && tokens >= 1 && tokens <= VP8L_AREA + 9)
	needs(VP8L_TOKENS(v))
	needs(VP8L_MASK(v, above))
	needs(VP8L_MASK(v, left))
	writes(pointer(v->tokens), v->tokens_room, pointer(v->above), pointer(v->left), v->mask_size, heap)
	frees(v->tokens, v->above, v->left)
	gives(VP8L_TOKENS_THEN(v))
	gives(VP8L_MASK_THEN(v, above))
	gives(VP8L_MASK_THEN(v, left))
	gives(!returned || (v->tokens_room >= tokens && v->mask_size >= MASK(n)))
)
{
	if (tokens > v->tokens_room) {
		free(v->tokens);
		v->tokens = malloc(tokens * sizeof(*v->tokens));
		v->tokens_room = v->tokens ? tokens : 0;
	}
	const size_t bytes = MASK(n);
	if (bytes > v->mask_size) {
		free(v->above);
		free(v->left);
		v->above = malloc(bytes);
		v->left = v->above ? malloc(bytes) : NULL;
		if (!v->left) {
			free(v->above);
			v->above = NULL;
		}
		v->mask_size = v->left ? bytes : 0;
	}
	return v->tokens_room >= tokens && v->mask_size >= bytes;
}

static void *
scratch(Vp8l *v, size_t bytes)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && bytes >= 1 && bytes <= 4 * VP8L_AREA)
	needs(VP8L_SCRATCH(v))
	writes(pointer(v->scratch), v->scratch_room, heap)
	frees(v->scratch)
	gives(VP8L_SCRATCH_THEN(v))
	gives(points(returned, v->scratch) && (returned == NULL || v->scratch_room >= bytes))
)
{
	if (bytes > v->scratch_room) {
		free(v->scratch);
		v->scratch = malloc(bytes);
		v->scratch_room = v->scratch ? bytes : 0;
	}
	return v->scratch;
}

/* ---- Tokens ---- */

/* The bits of all codes */
static size_t
count_bits(const uint32_t *uses, int n, const uint32_t *codes)
PROMISE(
	needs(object(uses, sizeof(*uses) * n) && object(codes, sizeof(*codes) * n) && n >= 0 && n <= GREENS)
	writes()
)
{
	size_t bits = 0;
	for (int i = 0; i < n; i++)
	COUNTS(i, n, bits)
		bits += uses[i] * (codes[i] >> 16);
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

/* A token has at most 30 bits. So it completes at most four bytes. */
STEP void
write_tokens(Bits *b, const uint32_t *tokens, size_t n, const uint32_t *codes)
PROMISE(
	needs(object(b, sizeof(Bits)) && object(b->out, 4 * n + 8) && b->used <= 7 && n >= 1 && n <= VP8L_AREA + 1)
	needs(object(tokens, sizeof(*tokens) * n) && object(codes, sizeof(*codes) * SYMBOLS) && CODES(k_, codes, SYMBOLS, 15))
	writes(*b, whole(b->out))
	gives(WROTE(b, 4 * n))
)
{
	uint8_t *out = b->out;
	uint64_t bits = b->bits;
	unsigned used = b->used;
	for (size_t i = 0; i < n; i++)
	LOOP(
		writes(i, out, bits, used, whole(b->out))
		keeps(i <= n && used <= 7 && together(out, b->out) && moved(out, b->out) <= 4 * i)
		lessens(n - i)
	)
	{
		remember(out, b->out);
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

/* The same for the tokens of find_matches(). If the last one is a length, the
 * token of its distance follows. Returns the number of all of them. */
STEP size_t
write_searched(Bits *b, const uint32_t *tokens, size_t n, const uint32_t *codes, const uint32_t *distances)
PROMISE(
	needs(object(b, sizeof(Bits)) && object(b->out, 4 * n + 12) && b->used <= 7 && n >= 1 && n <= VP8L_AREA + 1)
	needs(object(tokens, sizeof(*tokens) * (n + 1)) && object(codes, sizeof(*codes) * SYMBOLS) && CODES(k_, codes, SYMBOLS, 15))
	needs(object(distances, sizeof(*distances) * SYMBOLS) && CODES(d_, distances, SYMBOLS, 15))
	writes(*b, whole(b->out))
	gives(WROTE(b, 4 * n + 4) && returned >= n && returned <= n + 1)
)
{
	Bits t = *b;
	const uint32_t *token = tokens;
	for (const uint32_t *const end = tokens + n; token < end;)
	LOOP(
		writes(token, t, whole(b->out))
		keeps(together(token, tokens) && moved(token, tokens) % sizeof(*token) == 0 && moved(token, tokens) <= sizeof(*token) * (n + 1))
		keeps(t.used <= 7 && together(t.out, b->out) && moved(t.out, b->out) <= moved(token, tokens))
		lessens(sizeof(*token) * (n + 1) - moved(token, tokens))
	)
	{
		remember(token, tokens);
		remember(t.out, b->out);
		const unsigned symbol = *token & ((1 << TOKEN_MORE) - 1);
		const uint32_t code = codes[symbol];
		put(&t, code & 0xffff, code >> 16);
		put(&t, *token >> TOKEN_BITS, *token >> TOKEN_MORE & 15);
		token++;
		if (symbol >= LITERALS) {
			spill(&t);
			const uint32_t distance = distances[*token & ((1 << TOKEN_MORE) - 1)];
			put(&t, distance & 0xffff, distance >> 16);
			put(&t, *token >> TOKEN_BITS, *token >> TOKEN_MORE & 15);
			token++;
		}
		spill(&t);
	}
	*b = t;
	return token - tokens;
}

/* Write all tokens to a place with this much room, with codes for the
 * distances after a search. count_bits() made sure that they fit. But a proof
 * can't know this, so each step only gets as many as fit in any case.
 * Returns 0 if some are left, which never happens. */
static int
write_all(Bits *b, size_t room, const uint32_t *tokens, size_t n, const uint32_t *codes, const uint32_t *distances)
PROMISE(
	needs(object(b, sizeof(Bits)) && object(b->out, room) && b->used <= 7 && room >= 8 && room <= MOST_BUFFER)
	needs(object(tokens, sizeof(*tokens) * (n + 1)) && n <= VP8L_AREA + 1)
	needs(object(codes, sizeof(*codes) * SYMBOLS) && CODES(k_, codes, SYMBOLS, 15))
	needs(missing(distances) || (object(distances, sizeof(*distances) * SYMBOLS) && CODES(d_, distances, SYMBOLS, 15)))
	writes(*b, whole(b->out))
	gives(WROTE(b, room - 8))
)
{
	uint8_t *const start = b->out;
	for (size_t i = 0; i < n;)
	LOOP(
		writes(i, *b, whole(start))
		keeps(i <= n + 1 && b->used <= 7 && together(b->out, start) && moved(b->out, start) <= room - 8)
		lessens(n + 1 - i)
	)
	{
		remember(b->out, start);
		const size_t left = room - (b->out - start);
		if (left < 16)
			return 0;
		const size_t fit = left / 4 - 3, now = fit < n - i ? fit : n - i;
		if (distances)
			i += write_searched(b, tokens + i, now, codes, distances);
		else {
			write_tokens(b, tokens + i, now, codes);
			i += now;
		}
	}
	return 1;
}

/* Append the bytes before b, and all tokens. They have this number of bits.
 * The distances have codes after a search. Returns 0 if memory runs out. */
static int
append_tokens(const Vp8l *v, const Parsed *p, size_t bits, const uint32_t *codes, const uint32_t *distances,
	const uint8_t *head, Bits b, Buffer *out)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && object(p, sizeof(Parsed)) && TOKENS(v, p->tokens + 1) && p->tokens <= VP8L_AREA + 1)
	needs(object(codes, sizeof(*codes) * SYMBOLS) && CODES(k_, codes, SYMBOLS, 15))
	needs(missing(distances) || (object(distances, sizeof(*distances) * SYMBOLS) && CODES(d_, distances, SYMBOLS, 15)))
	needs(object(head, HEAD) && within(head, b.out, head + HEAD) && b.used <= 7)
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(heap, BUFFER_ALL(out))
	frees(out->data)
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
)
{
	const size_t start = b.out - head;
	if (!buffer_reserve(out, start + bits / 8 + SPARE))
		return 0;
	uint8_t *const to = out->data + out->size;
	copy_data(to, head, start);
	b.out = to + start;
	if (!write_all(&b, out->room - out->size - start, v->tokens, p->tokens, codes, distances))
		return 0;
	out->size = b.out - out->data + (b.used > 0);
	return 1;
}

/* ---- Alpha planes ---- */

enum { NO_FILTER = 0, GRADIENT = 3 };

/* The end of the group that begins at i */
#define GROUP_END(i, n) ((n) - (i) < GROUP ? (n) : (i) + GROUP)

/* Find the runs of a plane. They end with their group. */
static void
mark_runs(Vp8l *v, const uint8_t *plane, int w, size_t n)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && MASKED(v, n))
	needs(object(plane, n) && w >= 1 && w <= n && n <= VP8L_AREA)
	writes(whole(v->above), whole(v->left))
)
{
	uint8_t *const above = v->above, *const left = v->left;
	compare_bytes(plane, n, w, above);
	compare_bytes(plane, n, 1, left);
	for (size_t i = 0; i < n; i += GROUP)
	LOOP(
		writes(i, whole(v->above), whole(v->left))
		keeps(i <= n + GROUP)
		lessens(n + GROUP - i)
	)
	{
		above[i / 8] &= ~1;
		left[i / 8] &= ~1;
	}
}

/* Find the tokens of one group after the other. Those of the last one stay,
 * and p gets the uses from all of them. */
static void
parse_groups(Vp8l *v, const uint8_t *plane, size_t n, Parsed *p)
PROMISE(
	READY(v, n, GROUP_END(0, n) + 1)
	needs(object(plane, n) && object(p, sizeof(Parsed)) && n >= 1 && n <= VP8L_AREA && p->tokens <= GROUP_END(0, n))
	writes(whole(v->tokens), FOUND(v), *p)
	gives(VP8L_COUNT(v) && p->tokens <= GROUP_END(0, n))
)
{
	for (size_t i = 0; i < n; i += GROUP)
	LOOP(
		writes(i, whole(v->tokens), FOUND(v), *p)
		keeps(i <= n + GROUP && VP8L_COUNT(v) && p->tokens <= GROUP_END(0, n))
		lessens(n + GROUP - i)
	)
		parse_plane(v, plane, i, GROUP_END(i, n), p);
}

/* Write the tokens of all groups to a place with this much room. If there are
 * several groups, they are found again. Returns 0 if some are left, which
 * never happens. */
static int
write_groups(Vp8l *v, const uint8_t *plane, size_t n, Parsed *p, const uint32_t *codes, Bits *b, size_t room)
PROMISE(
	READY(v, n, GROUP_END(0, n) + 1)
	needs(object(plane, n) && object(p, sizeof(Parsed)) && n >= 1 && n <= VP8L_AREA && p->tokens <= GROUP_END(0, n))
	needs(object(codes, sizeof(*codes) * SYMBOLS) && CODES(k_, codes, SYMBOLS, 15))
	needs(object(b, sizeof(Bits)) && object(b->out, room) && b->used <= 7 && room >= 8 && room <= MOST_BUFFER)
	writes(whole(v->tokens), FOUND(v), *p, *b, whole(b->out))
	gives(VP8L_COUNT(v))
)
{
	uint8_t *const start = b->out;
	for (size_t i = 0; i < n; i += GROUP)
	LOOP(
		writes(i, whole(v->tokens), FOUND(v), *p, *b, whole(start))
		keeps(i <= n + GROUP && VP8L_COUNT(v) && p->tokens <= GROUP_END(0, n))
		keeps(b->used <= 7 && together(b->out, start) && moved(b->out, start) <= room - 8)
		lessens(n + GROUP - i)
	)
	{
		remember(b->out, start);
		if (n > GROUP)
			parse_plane(v, plane, i, GROUP_END(i, n), p);
		if (!write_all(b, room - (b->out - start), v->tokens, p->tokens, codes, NULL))
			return 0;
	}
	return 1;
}

/* Append a plane, unless this takes more than `most` bytes. */
static int
add_plane(Vp8l *v, const uint8_t *plane, int w, size_t n, int filter, size_t most, Buffer *out)
PROMISE(
	READY(v, n, GROUP_END(0, n) + 1)
	needs(object(plane, n) && w >= 1 && w <= n && n <= VP8L_AREA && (filter == NO_FILTER || filter == GRADIENT))
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(whole(v->above), whole(v->left), whole(v->tokens), FOUND(v), heap, BUFFER_ALL(out))
	frees(out->data)
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
	gives(VP8L_COUNT(v) && (returned == 0 || returned == 413))
)
{
	Parsed p = { 0 };
	uint32_t codes[SYMBOLS] = { 0 };
	uint8_t head[CODE_ROOM + 16];
	mark_runs(v, plane, w, n);
	parse_groups(v, plane, n, &p);

	/* Compressed. Then no transform, no color cache and no groups of codes. */
	Bits b = { head, 0, 0 };
	put(&b, 1 | filter << 2, 8 + 3);
	write_code(&b, p.uses, GREENS, codes);
	put_near_codes(&b);
	const size_t bits = p.more + count_bits(p.uses, GREENS, codes), start = b.out - head;
	const size_t size = start + (b.used + bits + 7) / 8, stored = n + 1;
	if ((size < stored ? size : stored) > most)
		return 0;
	if (!buffer_reserve(out, size < stored ? size + SPARE : stored))
		return 413;
	uint8_t *const to = out->data + out->size;
	if (size >= stored) {
		to[0] = filter << 2;
		copy_data(to + 1, plane, n);
		out->size += stored;
		return 0;
	}
	copy_data(to, head, start);
	b.out = to + start;
	if (!write_groups(v, plane, n, &p, codes, &b, out->room - out->size - start))
		return 413;
	out->size += size;
	return 0;
}

/* Replace the values of a row by the differences to those which continue the
 * gradient. The first row has none above it. */
INLINE void
filter_row(const uint8_t *row, const uint8_t *above, int w, uint8_t *out)
PROMISE(
	needs(object(row, w) && object(out, w) && w >= 1 && w <= 8192)
	needs(missing(above) || object(above, w))
	writes(whole(out))
)
{
	if (above)
		out[0] = row[0] - above[0];
	for (int x = 1; x < w; x++)
	COUNTS(x, w, whole(out))
	{
		const int guess = above ? row[x - 1] + above[x] - above[x - 1] : row[x - 1];
		out[x] = row[x] - (guess < 0 ? 0 : guess > 255 ? 255 : guess);
	}
}

/* The same for all rows. line has the original one meanwhile. */
STEP void
filter_gradient(uint8_t *plane, int w, int h, uint8_t *line)
PROMISE(
	needs(object(plane, (size_t) w * h) && object(line, w) && VP8L_SIDES(w, h))
	writes(whole(plane), whole(line))
)
{
	/* From the last row to the first */
	for (size_t at = (size_t) w * h; at >= (size_t) w;)
	LOOP(
		writes(at, whole(plane), whole(line))
		keeps(at <= (size_t) w * h)
		lessens(at)
	)
	{
		at -= w;
		uint8_t *const out = plane + at;
		copy_data(line, out, w);
		filter_row(line, at >= (size_t) w ? out - w : NULL, w, out);
	}
}

int
vp8l_alpha(Vp8l *v, uint8_t *plane, int w, int h, int search, Buffer *out)
{
	const size_t n = (size_t) w * h, start = out->size;
	if (!make_tables(v, n, GROUP_END(0, n) + 1))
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

/* Write the codes for the differences of colors, one for each channel.
 * Proof: unwind write_color_codes.1:5 */
static void
write_color_codes(Bits *b, const uint32_t *colors, int n, uint32_t codes[4][LITERALS])
PROMISE(
	needs(BITS(b, 4 * CODE_ROOM))
	needs(object(colors, sizeof(*colors) * n) && object(codes, 4 * sizeof(codes[0])) && n >= 0 && n <= LITERALS)
	writes(*b, whole(b->out), whole(codes))
	gives(WROTE(b, 4 * (CODE_ROOM - 8)))
)
{
	uint32_t uses[4][LITERALS] = { { 0 } };
	memset(codes, 0, 4 * sizeof(codes[0]));
	for (int c = 0; c < 4; c++) {
		uint32_t last = 0;
		for (int i = 0; i < n; i++)
		COUNTS(i, n, last, whole(uses))
		{
			const uint32_t x = colors[i] >> channel_shift[c];
			uses[c][(x - last) & 255]++;
			last = x;
		}
		write_code(b, uses[c], LITERALS, codes[c]);
	}
}

/* Write the colors as the differences to the one before. */
STEP void
write_colors(Bits *b, const uint32_t *colors, int n)
PROMISE(
	needs(BITS(b, COLORS_ROOM))
	needs(object(colors, sizeof(*colors) * n) && n >= 0 && n <= LITERALS)
	writes(*b, whole(b->out))
	gives(WROTE(b, COLORS_ROOM - 8))
)
{
	uint32_t codes[4][LITERALS];
	write_color_codes(b, colors, n, codes);
	PUT_ZERO(b);
	Bits t = *b;
	uint32_t last = 0;
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, t, last, whole(b->out))
		keeps(i >= 0 && i <= n && t.used <= 7 + 15 && GOT(t, b->out, 7 + 4 + 60 * (unsigned) i))
		lessens(n - i)
	)
	{
		for (int c = 0; c < 4; c++)
		LOOP(
			writes(c, t, whole(b->out))
			keeps(c >= 0 && c <= 4 && t.used <= 7 + 15 && GOT(t, b->out, 7 + 4 + 60 * (unsigned) i + 15 * (unsigned) c))
			lessens(4 - c)
		)
		{
			const uint32_t code = codes[c][((colors[i] >> channel_shift[c]) - (last >> channel_shift[c])) & 255];
			remember(t.out, b->out);
			spill(&t);
			put(&t, code & 0xffff, code >> 16 & 15);
		}
		last = colors[i];
	}
	remember(t.out, b->out);
	spill(&t);
	*b = t;
}

/* In promises of functions that go through all rows. Only the first one of them
 * has to find out how large this product can be. */
#define ROWS(pixels, stride, w, h) (VP8L_PICTURE(pixels, stride, w, h) && VP8L_REACH(stride, w, h) <= VP8L_AREA)
/* The same without a product: how far the rows reach is an argument. */
#define REACHING(pixels, reach, stride, w) (object(pixels, sizeof(uint32_t) * (reach)) && \
	(w) >= 1 && (w) <= (stride) && (stride) <= 8192 && (reach) >= (w) && (reach) <= VP8L_AREA)

/* Copy the rows of a picture without what is between them. */
static void
join_rows(const uint32_t *pixels, int stride, int w, int h, uint32_t *copy)
PROMISE(
	needs(object(copy, sizeof(*copy) * ((size_t) w * h)) && ROWS(pixels, stride, w, h))
	writes(whole(copy))
)
{
	const size_t n = (size_t) w * h, last = VP8L_REACH(stride, w, h) - w;
	/* All rows are within n pixels, but a proof can't know this. */
	for (size_t from = 0, to = 0; from <= last && to <= n - w; from += stride, to += w)
	LOOP(
		writes(from, to, whole(copy))
		keeps(from <= last + stride && to <= n)
		lessens(n - to)
	)
		copy_data(copy + to, pixels + from, w * sizeof(*copy));
}

static const uint32_t *
remove_padding(Vp8l *v, const uint32_t *pixels, int stride, int w, int h)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && VP8L_SCRATCH(v))
	needs(ROWS(pixels, stride, w, h))
	writes(heap, SCRATCH(v))
	frees(v->scratch)
	gives(VP8L_SCRATCH_THEN(v))
	gives(points(returned, (uint32_t *) v->scratch) && (returned == NULL || v->scratch_room >= sizeof(uint32_t) * ((size_t) w * h)))
)
{
	uint32_t *const copy = scratch(v, sizeof(*copy) * ((size_t) w * h));
	if (copy)
		join_rows(pixels, stride, w, h, copy);
	return copy;
}

/* Replace the pixels of a row by the indices of their colors. It begins and
 * ends with the last color and its index. Returns 0 for one color too many. */
INLINE int
index_row(Vp8l *v, const uint32_t *pixels, int w, uint8_t *plane, uint32_t *last, int *index)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v) && w >= 1 && w <= 8192)
	needs(object(pixels, sizeof(*pixels) * w) && object(plane, w) && object(last, sizeof(*last)) && object(index, sizeof(*index)))
	writes(FOUND(v), whole(plane), *last, *index)
	gives(VP8L_COUNT(v))
)
{
	for (int x = 0; x < w;)
	LOOP(
		writes(x, FOUND(v), whole(plane), *last, *index)
		keeps(x >= 0 && x <= w && VP8L_COUNT(v))
		lessens(w - x)
	)
	{
		if (x + 16 <= w) {
			const vec color = wasm_i32x4_splat(*last);
#define OTHER(i) wasm_v128_xor(wasm_v128_load(pixels + x + (i)), color)
			if (!wasm_v128_any_true(wasm_v128_or(wasm_v128_or(OTHER(0), OTHER(4)), wasm_v128_or(OTHER(8), OTHER(12))))) {
				wasm_v128_store(plane + x, wasm_i8x16_splat(*index));
				x += 16;
				continue;
			}
#undef OTHER
		}
		for (const int end = x + 16 < w ? x + 16 : w; x < end; x++)
		LOOP(
			writes(x, FOUND(v), whole(plane), *last, *index)
			keeps(x >= entered(x) && x <= end && VP8L_COUNT(v))
			lessens(end - x)
		)
		{
			if (pixels[x] != *last) {
				*last = pixels[x];
				*index = find_color(v, *last);
				if (*index < 0)
					return 0;
			}
			plane[x] = *index;
		}
	}
	return 1;
}

/* The same for all pixels */
STEP int
index_pixels(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, uint8_t *plane)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && object(plane, (size_t) w * h) && VP8L_COUNT(v))
	needs(ROWS(pixels, stride, w, h))
	writes(FOUND(v), whole(plane))
	gives(VP8L_COUNT(v))
)
{
	uint32_t last = pixels[0];
	int index = find_color(v, last);
	const size_t n = (size_t) w * h, end = VP8L_REACH(stride, w, h) - w;
	for (size_t from = 0, to = 0; from <= end && to <= n - w; from += stride, to += w)
	LOOP(
		writes(from, to, last, index, FOUND(v), whole(plane))
		keeps(from <= end + stride && to <= n && VP8L_COUNT(v))
		lessens(n - to)
	)
		if (!index_row(v, pixels + from, w, plane + to, &last, &index))
			return 0;
	return 1;
}

/* Join each two neighbors of a row in one byte. The left one gets the lower
 * bits. What follows the last row can have any value. Returns the size of
 * the result, which is at most n. */
STEP size_t
join_indices(const uint8_t *in, int w, int h, int bits, uint8_t *out, size_t n)
PROMISE(
	needs(object(in, n + SLACK) && object(out, n + SLACK) && w <= n && n <= VP8L_AREA)
	needs(VP8L_SIDES(w, h) && (bits == 1 || bits == 2 || bits == 4))
	writes(whole(out))
	gives(returned >= ((size_t) w + 1) / 2 && returned <= n)
)
{
	const vec low = SPLAT16(0xff);
	const size_t half = ((size_t) w + 1) / 2;
	size_t from = 0, to = 0;
	/* All rows are within n bytes, but a proof can't know this. */
	for (int y = 0; y < h && from <= n - w && to <= n - half; y++)
	LOOP(
		writes(y, from, to, whole(out))
		keeps(y >= 0 && y <= h && from <= n && to <= n && (y == 0 ? from == 0 && to == 0 : to >= half))
		lessens(h - y)
	)
	{
		for (int x = 0; x < w; x += 16)
		LOOP(
			writes(x, whole(out))
			keeps(x >= 0 && x <= w + 15 && x % 16 == 0)
			lessens(w + 15 - x)
		)
		{
			const vec v = wasm_v128_load(in + from + x);
			const vec both = wasm_v128_and(wasm_v128_or(v, wasm_u16x8_shr(v, 8 - bits)), low);
			wasm_v128_store64_lane(out + to + x / 2, wasm_u8x16_narrow_i16x8(both, both), 0);
		}
		from += w;
		to += half;
		if (w & 1)
			out[to - 1] &= (1 << bits) - 1;
	}
	return to;
}

/* Join the indices of a picture until their bytes are full. `other` has as much
 * room as the plane. *row becomes the number of bytes in a row, and the result
 * is that of all rows. */
static size_t
pack_indices(uint8_t *plane, uint8_t *other, int *row, int h, int bits, size_t n)
PROMISE(
	needs(object(plane, n + SLACK) && object(other, n + SLACK) && object(row, sizeof(*row)))
	needs(VP8L_SIDES(*row, h) && *row <= n && n <= VP8L_AREA && (bits == 1 || bits == 2 || bits == 4 || bits == 8))
	writes(whole(plane), whole(other), *row)
	gives(*row >= 1 && *row <= 8192 && *row <= returned && returned <= n)
)
{
	size_t size = n;
	int joined = 0;              /* are they in the other plane? */
	for (; bits < 8; bits *= 2)
	LOOP(
		writes(bits, size, joined, *row, whole(plane), whole(other))
		keeps((bits == 1 || bits == 2 || bits == 4 || bits == 8) && *row >= 1 && *row <= 8192 && *row <= size && size <= n)
		lessens(8 - bits)
	)
	{
		size = join_indices(joined ? other : plane, *row, h, bits, joined ? plane : other, n);
		joined = !joined;
		*row = (*row + 1) / 2;
	}
	if (joined)
		copy_data(plane, other, size);
	return size;
}

/* Find the tokens of a picture with a search, and the bits per index. */
static int
search_colors(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, Parsed *p, uint32_t *distances, int *bits)
PROMISE(
	READY(v, (size_t) w * h, (size_t) w * h + SLACK / 4)
	needs(VP8L_SCRATCH(v))
	needs(ROWS(pixels, stride, w, h))
	needs(object(p, sizeof(Parsed)) && object(distances, sizeof(uint32_t) * DISTANCES) && object(bits, sizeof(int)))
	writes(FOUND(v), bytes(v->recent, sizeof(v->recent)), whole(v->tokens), whole(v->above), whole(v->left))
	writes(*p, whole(distances), *bits, heap, SCRATCH(v))
	frees(v->scratch)
	gives(VP8L_SCRATCH_THEN(v))
	gives(VP8L_COUNT(v) && (returned == 0 || returned == 413 || returned == 415))
	gives(returned || (p->tokens <= (size_t) w * h + 1 && (*bits == 1 || *bits == 2 || *bits == 4 || *bits == 8)))
)
{
	const size_t n = (size_t) w * h;
	uint8_t *const plane = scratch(v, n + SLACK);
	if (!plane)
		return 413;
	if (!index_pixels(v, pixels, stride, w, h, plane))
		return 415;
	*bits = v->count <= 2 ? 1 : v->count <= 4 ? 2 : v->count <= 16 ? 4 : 8;
	int row = w;
	/* There are no tokens yet, so their memory is free. */
	const size_t size = pack_indices(plane, (uint8_t *) v->tokens, &row, h, *bits, n);
	compare_bytes(plane, size, row, v->above);
	compare_bytes(plane, size, 1, v->left);
	find_matches(v, plane, row, size, p, distances);
	return 0;
}

/* Find the tokens of a picture in one pass. */
static int
parse_colors(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, Parsed *p)
PROMISE(
	READY(v, (size_t) w * h, (size_t) w * h)
	needs(VP8L_SCRATCH(v))
	needs(ROWS(pixels, stride, w, h))
	needs(object(p, sizeof(Parsed)))
	writes(FOUND(v), whole(v->tokens), whole(v->above), whole(v->left), *p, heap, SCRATCH(v))
	frees(v->scratch)
	gives(VP8L_SCRATCH_THEN(v))
	gives(VP8L_COUNT(v) && (returned == 0 || returned == 413 || returned == 415))
	gives(returned || p->tokens <= (size_t) w * h)
)
{
	const size_t n = (size_t) w * h;
	if (stride != w)
		pixels = remove_padding(v, pixels, stride, w, h);
	if (!pixels)
		return 413;
	compare_pixels(pixels, n, w, v->above);
	compare_pixels(pixels, n, 1, v->left);
	return parse_pixels(v, pixels, n, p);
}

/* Sort the colors of a picture, and find the rank of each one. Returns 255
 * if all of them are opaque. */
static uint32_t
sort_colors(const Vp8l *v, uint32_t *colors, uint8_t *ranks)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && object(colors, sizeof(*colors) * LITERALS) && object(ranks, LITERALS) && VP8L_COUNT(v))
	writes(whole(colors), whole(ranks))
)
{
	uint64_t order[LITERALS];
	uint32_t opaque = 255;
	const int count = v->count;
	for (int i = 0; i < count; i++)
	COUNTS(i, count, whole(order))
		order[i] = (uint64_t) v->colors[i] << 32 | i;
	sort(order, count);
	for (int i = 0; i < count; i++)
	COUNTS(i, count, opaque, whole(colors), whole(ranks))
	{
		colors[i] = order[i] >> 32;
		opaque &= colors[i] >> 24;
		ranks[(uint32_t) order[i] % LITERALS] = i;
	}
	return opaque;
}

/* The same symbol after sorting the colors. It has several indices of a few
 * bits, or one of 8 bits. */
INLINE unsigned
sorted_symbol(unsigned symbol, const uint8_t *ranks, int bits)
PROMISE(
	needs(object(ranks, LITERALS) && symbol < GREENS && (bits == 1 || bits == 2 || bits == 4 || bits == 8))
	writes()
	gives(returned < GREENS)
)
{
	if (symbol >= LITERALS)
		return symbol;
	unsigned x = 0;
	for (int i = 0; i < 8; i += bits)
	LOOP(
		writes(i, x)
		keeps(i >= 0 && i <= 8 && i % bits == 0)
		lessens(8 - i)
	)
		x |= ranks[symbol >> i & ((1 << bits) - 1)] << i;
	return x % LITERALS;
}

/* Write everything before the tokens, and find the codes for these. There are
 * distances after a search. The result is the bits of all codes. */
static size_t
write_start(Bits *b, const Vp8l *v, int w, int h, int bits, const uint32_t *uses, const uint32_t *distances,
	uint32_t *codes, uint32_t *distance_codes)
PROMISE(
	needs(BITS(b, HEAD))
	needs(object(v, sizeof(Vp8l)) && object(uses, sizeof(*uses) * GREENS) && VP8L_COUNT(v))
	needs(missing(distances) || object(distances, sizeof(*distances) * DISTANCES))
	needs(object(codes, sizeof(*codes) * SYMBOLS) && CODES(k_, codes, SYMBOLS, 15))
	needs(object(distance_codes, sizeof(*distance_codes) * SYMBOLS) && CODES(d_, distance_codes, SYMBOLS, 15))
	needs(VP8L_SIDES(w, h) && (bits == 1 || bits == 2 || bits == 4 || bits == 8))
	writes(*b, whole(b->out), whole(codes), whole(distance_codes))
	gives(WROTE(b, HEAD - 8) && CODES(k_, codes, SYMBOLS, 15) && CODES(d_, distance_codes, SYMBOLS, 15))
)
{
	/* Colors in order have small differences. The tokens keep the indices
	 * by the first use. Only their codes are different ones. */
	uint32_t colors[LITERALS], sorted_uses[GREENS] = { 0 }, sorted_codes[SYMBOLS] = { 0 };
	uint8_t ranks[LITERALS];
	const uint32_t opaque = sort_colors(v, colors, ranks);
	int count = v->count;
	for (const uint32_t last = colors[count ? count - 1 : 0]; !distances && count < COLORS_MIN; count++)
	LOOP(
		writes(count, whole(colors))
		keeps(count >= 0 && (count <= COLORS_MIN || count == v->count))
		lessens(LITERALS - count)
	)
		colors[count] = last;
	for (int i = 0; i < GREENS; i++)
	COUNTS(i, GREENS, whole(sorted_uses))
		if (uses[i])
			sorted_uses[sorted_symbol(i, ranks, bits)] = uses[i];

	put(b, 0x2f, 8);
	put(b, w - 1, 14);
	put(b, h - 1, 14);
	put(b, opaque != 255, 4);
	spill(b);
	/* A color table, and no color cache in it. */
	put(b, 1 | 3 << 1 | (count - 1u) << 3, 12);
	spill(b);
	write_colors(b, colors, count);
	/* No other transform, no color cache and no groups of codes. */
	put(b, 0, 3);
	write_code(b, sorted_uses, GREENS, sorted_codes);
	size_t size = count_bits(sorted_uses, GREENS, sorted_codes);
	if (distances) {
		put_zeros(b);
		write_code(b, distances, DISTANCES, distance_codes);
		size += count_bits(distances, DISTANCES, distance_codes);
	}
	else
		put_near_codes(b);
	for (int i = 0; i < GREENS; i++)
	LOOP(
		writes(i, whole(codes))
		keeps(i >= 0 && i <= GREENS && CODES(k_, codes, SYMBOLS, 15))
		lessens(GREENS - i)
	)
		if (uses[i])
			codes[i] = sorted_codes[sorted_symbol(i, ranks, bits)];
	return size;
}

int
vp8l_colors(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, int search, Buffer *out)
{
	const size_t n = (size_t) w * h;
	Parsed p = { 0 };
	uint32_t distances[DISTANCES] = { 0 }, codes[SYMBOLS] = { 0 }, distance_codes[SYMBOLS] = { 0 };
	int bits = 8;                /* per index */
	/* The numbers in the slots have 24 bits. */
	if (++v->picture >> 24) {
		memset(v->slots, 0, sizeof(v->slots));
		v->picture = 1;
	}
	v->count = 0;
	/* Room for a small file comes before the memory of scratch(), so that
	 * everything behind it is free afterwards. */
	if (!make_tables(v, n, n + SLACK / 4) || !buffer_reserve(out, COLORS_ROOM))
		return 413;
	const int status = search ? search_colors(v, pixels, stride, w, h, &p, distances, &bits)
		: parse_colors(v, pixels, stride, w, h, &p);
	if (status)
		return status;
	uint8_t head[HEAD];
	Bits b = { head, 0, 0 };
	const size_t size = p.more + write_start(&b, v, w, h, bits, p.uses, search ? distances : NULL, codes, distance_codes);
	return append_tokens(v, &p, size, codes, search ? distance_codes : NULL, head, b, out) ? 0 : 413;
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

_Static_assert(sizeof(((Plain *) 0)->codes[0]) == sizeof(uint32_t) * ENTRIES(LITERALS), "write_code() needs a table of this size");

/* Count the values of a row. It begins with this pixel. */
INLINE void
count_row(const uint32_t *pixels, size_t at, int stride, int w, uint32_t uses[4][LITERALS], uint32_t *opaque)
PROMISE(
	needs(object(pixels, sizeof(*pixels) * (at + w)) && object(uses, 4 * sizeof(uses[0])) && object(opaque, sizeof(*opaque)))
	needs(w >= 1 && w <= stride && stride <= 8192 && at <= VP8L_AREA && (at == 0 || at >= stride))
	writes(whole(uses), *opaque)
)
{
	const uint32_t *const row = pixels + at;
	for (int x = 0; x < w; x++)
	COUNTS(x, w, whole(uses), *opaque)
	{
		const uint32_t rest = less_near(row + x, stride, x, at > 0);
		*opaque &= row[x] >> 24;
		uses[0][rest >> channel_shift[0] & 255]++;
		uses[1][rest >> channel_shift[1] & 255]++;
		uses[2][rest >> channel_shift[2] & 255]++;
		uses[3][rest >> channel_shift[3] & 255]++;
	}
}

/* The same for all rows. Returns 255 if all pixels are opaque. */
static uint32_t
count_rows(const uint32_t *pixels, size_t reach, int stride, int w, uint32_t uses[4][LITERALS])
PROMISE(
	needs(object(uses, 4 * sizeof(uses[0])) && REACHING(pixels, reach, stride, w))
	writes(whole(uses))
)
{
	uint32_t opaque = 255;
	for (size_t at = 0; at <= reach - w; at += stride)
	LOOP(
		writes(at, opaque, whole(uses))
		keeps(at <= reach - w + stride && (at == 0 || at >= stride))
		lessens(reach - w + stride - at)
	)
		count_row(pixels, at, stride, w, uses, &opaque);
	return opaque;
}

/* The bits that write_flat_code() writes, for green or another channel */
#define FLAT_BITS(green) ((green) ? 53 : 42)

/* The same as write_code() for bytes that all have a code with 8 bits. This has
 * the shortest description: the code for their lengths has a single symbol,
 * which takes no bits. */
static void
write_flat_code(Bits *b, int green, uint32_t *codes)
PROMISE(
	needs(BITS(b, 16) && object(codes, sizeof(*codes) * LITERALS))
	writes(*b, whole(b->out), bytes(codes, sizeof(*codes) * LITERALS))
	gives(WROTE(b, 9) && 8 * moved(b->out, before(b->out)) + b->used == before(b->used) + FLAT_BITS(green))
	gives(CODES(k_, codes, LITERALS, 8))
)
{
	spill(b);
	/* Of the lengths in length_order, the twelfth is for the symbol 8. */
	put(b, (12 - 4) << 1, 5);
	put(b, (uint64_t) 1 << 33, 36);
	/* The green channel has more symbols, but only these are used. */
	put(b, green ? 1 | 3 << 1 | (LITERALS - 2) << 4 : 0, green ? 12 : 1);
	spill(b);
	for (int i = 0; i < LITERALS; i++)
	LOOP(
		writes(i, bytes(codes, sizeof(*codes) * LITERALS))
		keeps(i >= 0 && i <= LITERALS && CODES(k_, codes, i, 8))
		lessens(LITERALS - i)
	)
		codes[i] = ordered(i, 8);
}

/* The head ends behind these bits, and so many follow for the pixels. */
INLINE void
end_head(Plain *p, const uint8_t *head, Bits b, size_t pixels)
{
	PUT_ZERO(&b);
	spill(&b);
	p->start = b.out - head;
	p->bits = b.bits;
	p->used = b.used;
	p->size = p->start + (b.used + pixels + 7) / 8;
}

/* Proof: unwind vp8l_plan_plain.0:5; unwind vp8l_plan_plain.1:5 */
void
vp8l_plan_plain(Plain *p, const uint32_t *pixels, int stride, int w, int h)
{
	enum { AVERAGE = 7, BLOCK = 9 };
	uint32_t uses[4][LITERALS] = { { 0 } };
	const uint32_t opaque = count_rows(pixels, VP8L_REACH(stride, w, h), stride, w, uses);

	uint8_t head[sizeof(p->head)] = { 0 };
	Bits b = { head, 0, 0 };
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
	const Bits before_codes = b;
	const size_t raw = 4 * ((size_t) w * h);
	size_t bits = 0;
	memset(p->codes, 0, sizeof(p->codes));
	for (int c = 0; c < 4; c++) {
		write_code(&b, uses[c], LITERALS, p->codes[c]);
		bits += count_bits(uses[c], LITERALS, p->codes[c]);
	}
	end_head(p, head, b, bits);
	if (p->size > raw + VP8L_MORE) {
		/* The codes for noise take more space than they save. */
		b = before_codes;
		for (int c = 0; c < 4; c++)
			write_flat_code(&b, !c, p->codes[c]);
		end_head(p, head, b, 8 * raw);
	}
	p->alpha = opaque != 255;
	memcpy(p->head, head, sizeof(head));
}

/* Write the pixels of a row from x to end. Each of them has at most 60 bits.
 * The row begins with the pixel `at`. Returns the number of complete bytes. */
INLINE size_t
write_pixels(Bits *b, const Plain *p, const uint32_t *pixels, size_t at, int stride, int x, int end)
PROMISE(
	needs(object(b, sizeof(Bits)) && object(b->out, 8 * ((size_t) end - x) + 8) && b->used <= 7)
	needs(object(p, sizeof(Plain)) && object(pixels, sizeof(*pixels) * (at + end)) && PLAIN(p))
	needs(x >= 0 && x < end && end <= stride && stride <= 8192 && at <= VP8L_AREA && (at == 0 || at >= stride))
	writes(*b, whole(b->out))
	gives(b->used <= 7 && returned <= 8 * ((size_t) end - x))
)
{
	const uint32_t *const row = pixels + at;
	uint8_t *const start = b->out;
	for (; x < end; x++)
	LOOP(
		writes(x, *b, whole(start))
		keeps(x >= entered(x) && x <= end && b->used <= 7 && together(b->out, start) && moved(b->out, start) <= 8 * (unsigned) (x - entered(x)))
		lessens(end - x)
	)
	{
		remember(b->out, start);
		const uint32_t rest = less_near(row + x, stride, x, at > 0);
		const uint32_t green = p->codes[0][rest >> channel_shift[0] & 255], red = p->codes[1][rest >> channel_shift[1] & 255];
		const uint32_t blue = p->codes[2][rest >> channel_shift[2] & 255], alpha = p->codes[3][rest >> channel_shift[3] & 255];
		put(b, green & 0xffff, green >> 16);
		put(b, red & 0xffff, red >> 16);
		spill(b);
		put(b, blue & 0xffff, blue >> 16);
		put(b, alpha & 0xffff, alpha >> 16);
		spill(b);
	}
	return b->out - start;
}

/* Append a row, which begins with this pixel. Returns 0 if memory runs out. */
static int
write_row(Output *out, Bits *b, const Plain *p, const uint32_t *pixels, size_t at, int stride, int w)
PROMISE(
	needs(object(out, sizeof(Output)) && object(b, sizeof(Bits)) && object(p, sizeof(Plain)) && b->used <= 7 && PLAIN(p))
	needs(object(pixels, sizeof(*pixels) * (at + w)) && w >= 1 && w <= stride && stride <= 8192)
	needs(at <= VP8L_AREA && (at == 0 || at >= stride))
	writes(*out, *b, heap)
	gives(b->used <= 7)
)
{
	/* The last bits of a piece stay unused. */
	enum { PIECE = 128 };
	for (int x = 0; x < w;)
	LOOP(
		writes(x, *out, *b, heap)
		keeps(x >= 0 && x <= w && b->used <= 7)
		lessens(w - x)
	)
	{
		size_t room;
		b->out = output_space(out, 8 * PIECE + 8, &room);
		if (!b->out)
			return 0;
		const int end = w - x < PIECE ? w : x + PIECE;
		output_used(out, write_pixels(b, p, pixels, at, stride, x, end));
		x = end;
	}
	return 1;
}

/* The same for all rows */
static int
write_rows(Output *out, Bits *b, const Plain *p, const uint32_t *pixels, size_t reach, int stride, int w)
PROMISE(
	needs(object(out, sizeof(Output)) && object(b, sizeof(Bits)) && object(p, sizeof(Plain)) && b->used <= 7 && PLAIN(p))
	needs(REACHING(pixels, reach, stride, w))
	writes(*out, *b, heap)
	gives(b->used <= 7)
)
{
	for (size_t at = 0; at <= reach - w; at += stride)
	LOOP(
		writes(at, *out, *b, heap)
		keeps(at <= reach - w + stride && (at == 0 || at >= stride) && b->used <= 7)
		lessens(reach - w + stride - at)
	)
		if (!write_row(out, b, p, pixels, at, stride, w))
			return 0;
	return 1;
}

int
vp8l_write_plain(const Plain *p, const uint32_t *pixels, int stride, int w, int h, Output *out)
{
	Bits b = { NULL, p->bits, p->used };
	const size_t start = out->size;
	if (!output_write(out, p->head, p->start) || !write_rows(out, &b, p, pixels, VP8L_REACH(stride, w, h), stride, w))
		return 0;
	const uint8_t rest = b.bits;
	return output_write(out, &rest, b.used > 0) && out->size - start == p->size;
}
