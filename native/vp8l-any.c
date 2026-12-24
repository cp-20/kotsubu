/* Lossless WebP pictures with any number of colors. There are two ways:
 *
 * - Drawings are written as they are: as copies of what came before, and with
 *   a cache of the last colors.
 * - Photos are predicted from the pixels on the left and above, in a way that
 *   fits to each tile. What is left has small numbers, for which there are
 *   several groups of prefix codes: by how much is left of a tile. Calm tiles
 *   also have runs of zeros and the cache. */
#include "vp8l.h"
#include <stdlib.h>
#include <string.h>
#include "simd.h"
#include "vp8l-codes.h"

#define load(p) wasm_v128_load(p)
#define store(p, x) wasm_v128_store(p, x)

enum {
	TILE_BITS = 4,
	TILE = 1 << TILE_BITS,
	MODES = 6,                 /* ways to predict */
	NOISY = 4,                 /* groups of noisy tiles, behind that of the calm ones, */
	GROUP = 150,               /* and how many tiles are worth the codes of another one */
	/* Every 5th row of a tile tells how to write it, and every 8th one which
	 * values to expect. */
	SURVEY_STEP = 5,
	SAMPLE = 4,                /* a part of the rows of tiles tells which way is better */
	COUNT_STEP = 8,
	/* A copy has at least this many pixels: in a drawing, or of zeros */
	LEAST_COPY = 2,
	LEAST_RUN = 8,
	PLACE_BITS = 14,           /* of the numbers for four pixels */
	FAR = (1 << 20) - NEAR_CODES,
	HEAD_ROOM = 64,
	TRIAL = 4 * TILE,          /* rows to compare both ways */
	CHUNK = 4096,              /* pixels, before there has to be more room for items */
};

/* ---- Bits ---- */

/* The entries of the tables for writing have the bits of a code at the top,
 * and their number in the lowest bits. */
INLINE uint64_t
entry(uint32_t code)
{
	const unsigned length = code >> 16;
	return length ? (uint64_t) (code & 0xffff) << (64 - length) | length : 0;
}

/* The last bits of the output are at the top, so that all variable shifts are
 * to the right. */
typedef struct {
	uint8_t *out;
	uint64_t bits;
	uint64_t used;
} Top;

/* So many bits can be added at once: there are up to 7 already, and the number
 * of bits in the last entry must not reach them. */
enum { MOST_BITS = 64 - 7 - 6 };

INLINE uint64_t down(uint64_t x, uint64_t n) { return x >> (n & 63); }

/* Add an entry to the local variables of a loop. */
#define APPEND(entry) (bits = down(bits, entry) | (entry), used += (entry) & 63)
#define FLUSH() ({ const uint64_t x_ = __builtin_rotateleft64(bits, used); memcpy(out, &x_, 8); out += used >> 3; used &= 7; })

/* Offsets of entries have 16 bits, so a table with this many has all of them. */
enum { TABLE = (1 << 16) / 8 + 1 };
#define AT(table, offset) (*(const uint64_t *) ((const uint8_t *) (table) + (offset)))

/* No entry has more than MOST_BITS, so its lowest byte only has their number,
 * and that of a sum of four entries the number for all four. */
#define LENGTHS(sum) ((sum) & 255)
_Static_assert(4 * MOST_BITS < 256 && MOST_BITS <= 64 - 8, "");

/* Append four entries, whose offsets are in `k`. Nearly always, they fit
 * together. */
#define FOUR(table, k) ({ \
	const uint64_t k_ = (k), a_ = AT(table, k_ & 0xffff), b_ = AT(table, k_ >> 16 & 0xffff), c_ = AT(table, k_ >> 32 & 0xffff), d_ = AT(table, k_ >> 48); \
	const uint64_t sum_ = LENGTHS(a_ + b_ + c_ + d_); \
	if (__builtin_expect(sum_ <= MOST_BITS, 1)) { \
		bits = down(down(down(down(bits, a_) | a_, b_) | b_, c_) | c_, d_) | d_; \
		used += sum_; \
		FLUSH(); \
	} \
	else { \
		APPEND(a_); FLUSH(); APPEND(b_); FLUSH(); APPEND(c_); FLUSH(); APPEND(d_); FLUSH(); \
	} \
})

/* ---- Tokens ---- */

/* A token is a pixel or a copy. It has up to seven items, one after the other:
 * symbols of the five prefix codes, or up to RAW_BITS bits as they are. They
 * have one table for their entries. */
enum {
	RAW_BITS = 6,
	REDS = ALPHABET,
	BLUES = REDS + LITERALS,
	ALPHAS = BLUES + LITERALS,
	FARS = ALPHAS + LITERALS,  /* the prefixes of the distances */
	RAW = FARS + DISTANCES,    /* 1 << n | the value of n bits */
	ITEMS = RAW + (2 << RAW_BITS),
	COUNTS = 1 << 12,
	COPY_ITEMS = 7,
	SLACK = 8,                 /* items that can be written or read behind the end */
};
_Static_assert(ITEMS <= COUNTS && COUNTS < TABLE, "");

/* Eight times its number, which is the offset of its entry */
typedef uint16_t Item;
#define ITEM(number) ((number) * 8)

typedef struct {
	const uint32_t *values;    /* the pixels after all transforms */
	Item *items;
	size_t count, room;
	int each;                  /* items of a pixel, without alpha if that is always the same */
	int shift;                 /* 32 - the bits of the cache */
	uint32_t cache[1 << CACHE_BITS];
	uint32_t uses[COUNTS];     /* of each number */
} Tokens;

/* Make sure that there is room for more items. Returns 0 if memory runs out. */
static int
reserve_items(Tokens *t, size_t more)
{
	const size_t need = t->count + more + SLACK;
	if (need <= t->room)
		return 1;
	const size_t room = need > t->room + t->room / 2 ? need : t->room + t->room / 2;
	Item *const items = realloc(t->items, room * sizeof(Item));
	if (!items)
		return 0;
	t->items = items;
	t->room = room;
	return 1;
}

/* As the format defines it, for a cache with 2^(32 - shift) entries */
INLINE uint32_t cache_entry(uint32_t value, int shift) { return value * 0x1e35a7bdu >> shift; }

/* The items of a new pixel: green, red, blue, alpha */
INLINE uint64_t
spread(uint32_t value)
{
	const vec x = wasm_u16x8_extend_low_u8x16(wasm_i32x4_splat(value)), first = wasm_i64x2_splat((uint64_t) REDS << 16 | (uint64_t) BLUES << 32 | (uint64_t) ALPHAS << 48);
	return wasm_i64x2_extract_lane(wasm_i16x8_shl(wasm_i16x8_add(wasm_i16x8_shuffle(x, x, 1, 2, 0, 3, 4, 5, 6, 7), first), 3), 0);
}

/* Add the items of a pixel: its entry in the cache, or all of them. */
INLINE Item *
add_pixel(Item *to, uint32_t value, uint32_t *cache, int shift, int each)
{
	const uint32_t place = cache_entry(value, shift);
	const int known = cache[place] == value;
	const uint64_t items = known ? ITEM(GREENS + place) : spread(value);
	cache[place] = value;
	memcpy(to, &items, 8);
	return to + (known ? 1 : each);
}

/* Add a length or the code of a distance: a prefix, and the bits after it. */
INLINE Item *
add_number(Item *to, unsigned x, unsigned first)
{
	if (--x < 2) {
		*to++ = ITEM(first + x);
		return to;
	}
	int bits = 30 - __builtin_clz(x);
	*to++ = ITEM(first + 2 * bits + (x >> bits));
	x &= (1u << bits) - 1;
	for (; bits > RAW_BITS; bits -= RAW_BITS, x >>= RAW_BITS)
		*to++ = ITEM(RAW + (1 << RAW_BITS) + (x & ((1 << RAW_BITS) - 1)));
	if (bits)
		*to++ = ITEM(RAW + (1 << bits) + x);
	return to;
}

INLINE Item *
add_copy(Item *to, unsigned length, unsigned code)
{
	return add_number(add_number(to, length, LITERALS), code, FARS);
}

/* The cache of a decoder also gets the pixels of copies. Those which equal the
 * left one are in it already. */
INLINE void
see_copy(uint32_t *cache, int shift, const uint32_t *values, const uint8_t *left, size_t i, size_t end)
{
	enum { STEP_BITS = 56 };
	for (; i < end; i += STEP_BITS) {
		uint64_t others;
		memcpy(&others, left + i / 8, 8);
		others = ~(others >> i % 8) & (((uint64_t) 1 << (end - i < STEP_BITS ? end - i : STEP_BITS)) - 1);
		for (; others; others &= others - 1) {
			const uint32_t value = values[i + __builtin_ctzll(others)];
			cache[cache_entry(value, shift)] = value;
		}
	}
}

STEP void
count_items(const Item *items, size_t n, uint32_t *uses)
{
	for (; n >= 4; n -= 4, items += 4) {
		uint64_t k;
		memcpy(&k, items, 8);
		uses[k >> 3 & (COUNTS - 1)]++;
		uses[k >> 19 & (COUNTS - 1)]++;
		uses[k >> 35 & (COUNTS - 1)]++;
		uses[k >> 51 & (COUNTS - 1)]++;
	}
	for (; n > 0; n--)
		uses[*items++ >> 3 & (COUNTS - 1)]++;
}

STEP void
write_items(Top *to, const uint64_t *table, const Item *items, size_t n)
{
	uint8_t *out = to->out;
	uint64_t bits = to->bits, used = to->used, k;
	for (; n >= 4; n -= 4, items += 4) {
		memcpy(&k, items, 8);
		FOUR(table, k);
	}
	if (n) {
		/* Those behind the end become items without any bits. */
		const uint64_t some = ((uint64_t) 1 << 16 * n) - 1, nothing = ITEM(RAW + 1) * (uint64_t) 0x0001000100010001;
		memcpy(&k, items, 8);
		FOUR(table, (k & some) | (nothing & ~some));
	}
	*to = (Top) { out, bits, used };
}

/* ---- Predictions ---- */

/* They are for four pixels, from the left ones, those above, and those between
 * these two. All but the first two are as the format defines them. */
INLINE vec
average(vec a, vec b)
{
	return wasm_i8x16_sub(wasm_u8x16_avgr(a, b), wasm_v128_and(wasm_v128_xor(a, b), SPLAT8(1)));
}

INLINE vec halved(vec x) { return wasm_i8x16_sub(x, wasm_u8x16_avgr(x, wasm_i32x4_splat(0))); }

/* left + above - between, limited to a byte */
INLINE vec
gradient(vec left, vec above, vec between)
{
	return wasm_u8x16_sub_sat(wasm_u8x16_add_sat(left, wasm_u8x16_sub_sat(above, between)), wasm_u8x16_sub_sat(between, above));
}

/* The average of both, and half of its distance from the one between them */
INLINE vec
half_gradient(vec both, vec between)
{
	return wasm_u8x16_sub_sat(wasm_u8x16_add_sat(both, halved(wasm_u8x16_sub_sat(both, between))),
		halved(wasm_u8x16_sub_sat(between, both)));
}

INLINE vec difference(vec a, vec b) { return wasm_v128_or(wasm_u8x16_sub_sat(a, b), wasm_u8x16_sub_sat(b, a)); }

/* The left pixel if the one above is closer to that between them, otherwise
 * the one above */
INLINE vec
nearer(vec left, vec above, vec between)
{
	const vec d = wasm_i16x8_sub(wasm_u16x8_extadd_pairwise_u8x16(difference(above, between)),
		wasm_u16x8_extadd_pairwise_u8x16(difference(left, between)));
	return wasm_v128_bitselect(left, above, wasm_i32x4_shr(wasm_i32x4_dot_i16x8(d, SPLAT16(1)), 31));
}

/* Subtract green from red and blue. */
INLINE vec
less_green(vec x)
{
	const vec green = wasm_u16x8_shr(x, 8);
	return wasm_i8x16_sub(x, wasm_i16x8_shuffle(green, green, 0, 0, 2, 2, 4, 4, 6, 6));
}

INLINE vec rest(vec x, vec prediction) { return less_green(wasm_i8x16_sub(x, prediction)); }

static const uint8_t mode_numbers[MODES] = { 1, 2, 7, 11, 12, 13 };    /* in the format */

typedef struct {
	const uint32_t *pixels;
	int stride, w, h;
	int across, down;          /* tiles */
	uint8_t *modes, *groups;   /* of each tile */
	uint16_t *energies;        /* what is left of 64 pixels */
	uint8_t *flat;             /* how many of 64 pixels equal the left one or the one above */
	int opaque;                /* are they, as far as we know? */
	int calm;                  /* is group 0 for calm tiles? */
	int count;                 /* of groups */
} Photo;

/* The pixels of a tile, from its first row that has one above it. There are at
 * least four on its left, of which only the last one counts. Tiles at an edge
 * are in a copy with enough room. */
enum { VIEW = 4 + TILE };
typedef struct {
	const uint32_t *p;
	int stride, rows;
} View;

INLINE View
view(const Photo *s, int tx, int ty, uint32_t *copy)
{
	const int x = tx * TILE, y = ty ? ty * TILE : 1, end = ty * TILE + TILE < s->h ? ty * TILE + TILE : s->h;
	const uint32_t *const p = s->pixels + (size_t) y * s->stride + x;
	if (x + TILE <= s->w && x + y > 1)
		return (View) { p, s->stride, end - y };
	const int cols = s->w - x < TILE ? s->w - x : TILE;
	for (int row = 0; row <= end - y; row++) {
		uint32_t *const to = copy + row * VIEW + 4;
		const uint32_t *const from = p + (row - 1) * s->stride;
		to[-1] = x ? from[-1] : from[0];
		for (int i = 0; i < TILE; i++)
			to[i] = from[i < cols ? i : cols - 1];
	}
	return (View) { copy + VIEW + 4, VIEW, end - y };
}

/* The pixels on the left of `b`, with `a` in front of it */
INLINE vec beside(vec a, vec b) { return wasm_i32x4_shuffle(a, b, 3, 4, 5, 6); }

/* Each way has its own loop, so that V8 finds registers for its values. */
#define PREDICT(x, PREDICTION) ({ \
	const vec now = load(p + (x)), above = load(p - stride + (x)), left = beside(last, now), between = beside(top, above); \
	(void) left, (void) between; \
	store(to + (x), rest(now, PREDICTION)); \
	last = now, top = above, all = wasm_v128_and(all, now); \
})
#define TILE_LOOP(PREDICTION) \
	for (; rows > 0; rows--, p += step, to += room) { \
		vec last = load(p - 4), top = load(p - stride - 4); \
		PREDICT(0, PREDICTION); PREDICT(4, PREDICTION); PREDICT(8, PREDICTION); PREDICT(12, PREDICTION); \
	}

INLINE int is_opaque(vec all) { return wasm_i8x16_bitmask(wasm_i32x4_eq(wasm_v128_or(all, SPLAT32(0xffffff)), wasm_i32x4_splat(-1))) == 0xffff; }

/* What is left of the rows of a tile, or of some of them. The result is their
 * alpha: whether all of them are opaque. */
STEP int
predict_tile(int mode, const uint32_t *p, int stride, int step, int rows, uint32_t *to, int room)
{
	vec all = wasm_i32x4_splat(-1);
	switch (mode) {
	case 0: TILE_LOOP(left); break;
	case 1: TILE_LOOP(above); break;
	case 2: TILE_LOOP(average(left, above)); break;
	case 3: TILE_LOOP(nearer(left, above, between)); break;
	case 4: TILE_LOOP(gradient(left, above, between)); break;
	default: TILE_LOOP(half_gradient(average(left, above), between));
	}
	return is_opaque(all);
}

/* Large differences cost about the same, so they are limited. */
INLINE vec
limited(vec x)
{
	return wasm_u16x8_extadd_pairwise_u8x16(wasm_u8x16_min(wasm_i8x16_abs(x), SPLAT8(16)));
}

INLINE unsigned
sum16(vec x)
{
	x = wasm_i32x4_dot_i16x8(x, SPLAT16(1));
	x = wasm_i32x4_add(x, swap_halves(x));
	return wasm_i32x4_extract_lane(x, 0) + wasm_i32x4_extract_lane(x, 1);
}

/* Choose the prediction for a row of tiles from some rows of their pixels. */
STEP void
survey_row(Photo *s, int ty)
{
	uint32_t copy[(TILE + 1) * VIEW];
	vec all = wasm_i32x4_splat(-1);
	for (int tx = 0, k = ty * s->across; tx < s->across; tx++, k++) {
		const View v = view(s, tx, ty, copy);
		const uint32_t *p = v.p;
		vec a = wasm_i32x4_splat(0), b = a, c = a, d = a, e = a, f = a, equal = a;
		int n = 0;
		for (int y = 0; y < v.rows; y += SURVEY_STEP, p += SURVEY_STEP * v.stride, n++) {
			const uint32_t *const up = p - v.stride;
			vec last = load(p - 4), top = load(up - 4);
			for (int x = 0; x < TILE; x += 4) {
				const vec now = load(p + x), above = load(up + x), left = beside(last, now), between = beside(top, above);
				const vec both = average(left, above);
				last = now, top = above, all = wasm_v128_and(all, now);
				a = wasm_i16x8_add(a, limited(rest(now, left)));
				b = wasm_i16x8_add(b, limited(rest(now, above)));
				c = wasm_i16x8_add(c, limited(rest(now, both)));
				d = wasm_i16x8_add(d, limited(rest(now, nearer(left, above, between))));
				e = wasm_i16x8_add(e, limited(rest(now, gradient(left, above, between))));
				f = wasm_i16x8_add(f, limited(rest(now, half_gradient(both, between))));
				equal = wasm_i32x4_sub(equal, wasm_v128_or(wasm_i32x4_eq(now, left), wasm_i32x4_eq(now, above)));
			}
		}
		unsigned least = sum16(f);
		int mode = 5;
		const unsigned sums[5] = { sum16(a), sum16(b), sum16(c), sum16(d), sum16(e) };
		for (int i = 4; i >= 0; i--) {
			mode = sums[i] < least ? i : mode;
			least = sums[i] < least ? sums[i] : least;
		}
		s->modes[k] = mode;
		s->energies[k] = n ? least * 4 / n : 0;
		equal = wasm_i32x4_add(equal, swap_halves(equal));
		s->flat[k] = n ? (wasm_i32x4_extract_lane(equal, 0) + wasm_i32x4_extract_lane(equal, 1)) * 4 / n : 0;
	}
	s->opaque &= is_opaque(all);
}

/* Every fourth row of tiles belongs to the first part, if there are many. */
INLINE int is_first(const Photo *s, int ty) { return s->down <= 2 * SAMPLE || ty % SAMPLE == SAMPLE / 2; }

static void
survey(Photo *s, int first)
{
	for (int ty = 0; ty < s->down; ty++)
		if (is_first(s, ty) == first)
			survey_row(s, ty);
}

/* ---- Groups of tiles ---- */

enum { KEYS = 128 };

/* A number for an energy: its number of bits, and the next three */
INLINE unsigned
key_of(unsigned energy)
{
	const unsigned e = energy + 8, top = 31 - __builtin_clz(e), key = (top - 3) << 3 | (e >> (top - 3) & 7);
	return key < KEYS ? key : KEYS - 1;
}

/* Tiles are calm if at least a quarter of their pixels equal a neighbor. They
 * get group 0 if there are enough of them. All others are in groups with about
 * the same number of tiles, by what is left of them. */
static void
classify(Photo *s)
{
	uint32_t uses[KEYS] = { 0 };
	const unsigned tiles = s->across * s->down;
	uint8_t group[KEYS];
	unsigned calm = 0;
	for (unsigned i = 0; i < tiles; i++) {
		s->groups[i] = s->flat[i] < 24;
		calm += !s->groups[i];
	}
	s->calm = calm * 16 > tiles;
	if (!s->calm)
		calm = 0;
	for (unsigned i = 0; i < tiles; i++)
		if (!s->calm || s->groups[i])
			uses[key_of(s->energies[i])]++;
	const unsigned noisy = tiles - calm, most = noisy < GROUP * NOISY ? noisy / GROUP + 1 : NOISY;
	unsigned n = 0, sum = 0, done = 0;
	for (unsigned i = 0; i < KEYS; i++) {
		/* The next group begins when this one has its share. */
		if (sum > done && (sum - done) * (most - n) >= noisy - done && n < most - 1) {
			n++;
			done = sum;
		}
		group[i] = s->calm + n;
		sum += uses[i];
	}
	for (unsigned i = 0; i < tiles; i++)
		s->groups[i] = !s->calm || s->groups[i] ? group[key_of(s->energies[i])] : 0;
	s->count = s->calm + (noisy ? n + 1 : 0);
	/* Without anything behind the last border, there is no last group. */
	if (noisy && sum == done)
		s->count--;
}

/* ---- Noisy tiles ---- */

/* A joint entry for two values, one after the other */
INLINE uint64_t
join(uint64_t first, uint64_t second)
{
	const uint64_t length = 63;
	return (first & ~length) >> (second & length) | (second & ~length) | ((first & length) + (second & length));
}

/* Entries for the values of a group. Those with small numbers have joint ones,
 * which end with an alpha of zero. */
typedef struct {
	uint64_t green[LITERALS], red[LITERALS], blue[LITERALS], alpha[LITERALS];
	uint64_t pair[32 * 32];        /* red and blue from -16 to 15 */
	uint64_t *all;                 /* the same from -8 to 7, and green from -16 to 15: a TABLE */
	int transparent;
	int joined;                    /* are there joint entries? */
} Tables;
_Static_assert(32 * 16 * 16 < TABLE, "");

STEP void
fill_tables(Tables *t)
{
	const uint64_t opaque = t->alpha[0];
	/* Three codes have at most 45 bits. */
	t->joined = (opaque & 63) <= MOST_BITS - 45;
	if (!t->joined)
		return;
	uint64_t last[LITERALS];
	for (int i = 0; i < LITERALS; i++)
		last[i] = join(t->blue[i], opaque);
	for (int r = 0; r < 32; r++)
		for (int b = 0; b < 32; b++)
			t->pair[r * 32 + b] = join(t->red[(r - 16) & 255], last[(b - 16) & 255]);
	if (!t->all)
		return;
	for (int g = 0; g < 32; g++)
		for (int r = 0; r < 16; r++) {
			uint64_t *const to = t->all + (g * 16 + r) * 16;
			const uint64_t green = t->green[(g - 16) & 255], *const pair = t->pair + (r + 8) * 32 + 8;
			for (int b = 0; b < 16; b++)
				to[b] = join(green, pair[b]);
		}
}

/* The same for two pixels. Each has the offset of its pair, then that of its
 * green. */
#define TWO(k) ({ \
	const uint64_t k_ = (k), a_ = AT(t->pair, k_ & 0xffff), b_ = AT(t->green, k_ >> 16 & 0xffff), c_ = AT(t->pair, k_ >> 32 & 0xffff), d_ = AT(t->green, k_ >> 48); \
	const uint64_t sum_ = LENGTHS(a_ + b_ + c_ + d_); \
	if (__builtin_expect(sum_ <= MOST_BITS, 1)) { \
		bits = down(down(down(down(bits, b_) | b_, a_) | a_, d_) | d_, c_) | c_; \
		used += sum_; \
		FLUSH(); \
	} \
	else { \
		APPEND(b_); APPEND(a_); FLUSH(); APPEND(d_); APPEND(c_); FLUSH(); \
	} \
})

INLINE int none(vec x) { return !wasm_v128_any_true(x); }

/* Write the pixels from x to end of a row. */
STEP void
write_noisy(Top *to, const Tables *tables, const uint8_t *groups, const uint32_t *p, int x, int end)
{
	uint8_t *out = to->out;
	uint64_t bits = to->bits, used = to->used;
	while (x < end) {
		const Tables *const t = tables + groups[x >> TILE_BITS];
		const int border = (x | (TILE - 1)) + 1, stop = border < end ? border : end;
		const uint64_t *const all = t->all;
		if (t->joined)
			for (; x + 4 <= stop; x += 4) {
				const vec now = load(p + x);
				if (all) {
					const vec k = wasm_i8x16_add(now, SPLAT32(0x081008));
					if (__builtin_expect(none(wasm_v128_and(k, SPLAT32(0xfff0e0f0))), 1)) {
						const vec offsets = wasm_i32x4_dot_i16x8(k, PAIR16(8, 128));
						FOUR(all, wasm_i64x2_extract_lane(wasm_u16x8_narrow_i32x4(offsets, offsets), 0));
						continue;
					}
				}
				const vec k = wasm_i8x16_add(now, SPLAT32(0x100010));
				if (__builtin_expect(!none(wasm_v128_and(k, SPLAT32(0xffe000e0))), 0))
					break;
				/* the pair in the lower half, green in the upper one */
				const vec offsets = wasm_v128_or(wasm_i32x4_dot_i16x8(pick8(k, 0, -1, 2, -1, 4, -1, 6, -1, 8, -1, 10, -1, 12, -1, 14, -1), PAIR16(8, 256)),
					wasm_i32x4_shl(wasm_v128_and(k, SPLAT32(0xff00)), 11));
				TWO(wasm_i64x2_extract_lane(offsets, 0));
				TWO(wasm_i64x2_extract_lane(offsets, 1));
			}
		/* One by one: a large value, or the edge of the picture */
		for (const int few = x + 4 < stop ? x + 4 : stop; x < few; x++) {
			const uint32_t value = p[x];
			const uint64_t green = t->green[value >> 8 & 255], red = t->red[value >> 16 & 255], blue = t->blue[value & 255];
			APPEND(green);
			APPEND(red);
			APPEND(blue);
			FLUSH();
			if (t->transparent) {
				const uint64_t alpha = t->alpha[value >> 24];
				APPEND(alpha);
				FLUSH();
			}
		}
	}
	*to = (Top) { out, bits, used };
}

typedef uint32_t Uses[4][GREENS];    /* green, red, blue and alpha */

STEP void
count_tile(const uint32_t *p, int n, int transparent, Uses uses)
{
	for (int i = 0; i < n; i++) {
		const uint32_t value = p[i];
		uses[0][value >> 8 & 255]++;
		uses[1][value >> 16 & 255]++;
		uses[2][value & 255]++;
	}
	if (transparent)
		for (int i = 0; i < n; i++)
			uses[3][p[i] >> 24]++;
	else
		uses[3][0] += n;
}

/* ---- Parts of the file ---- */

static void
write_size(Bits *b, int w, int h, int opaque)
{
	put(b, 0x2f, 8);
	put(b, w - 1, 14);
	put(b, h - 1, 14);
	put(b, !opaque, 4);
	spill(b);
}

/* An image with one value for each tile, or its number in the format */
static void
write_image(Bits *b, const uint8_t *values, const uint8_t *numbers, int n)
{
	uint32_t uses[GREENS] = { 0 }, codes[SYMBOLS] = { 0 };
	put(b, 0, 1);              /* no cache */
	for (int i = 0; i < n; i++)
		uses[numbers ? numbers[values[i]] : values[i]]++;
	write_code(b, uses, GREENS, codes);
	put_zeros(b);
	PUT_ZERO(b);
	spill(b);
	for (int i = 0; i < n; i++) {
		const uint32_t code = codes[numbers ? numbers[values[i]] : values[i]];
		put(b, code & 0xffff, code >> 16);
		spill(b);
	}
}

static void
fill_entries(uint64_t *entries, const uint32_t *codes, int n)
{
	for (int i = 0; i < n; i++)
		entries[i] = entry(codes[i]);
}

/* Write the codes for the items, and fill their table. The result is the number
 * of all their bits. */
static size_t
write_item_codes(Bits *b, const uint32_t *uses, int greens, uint64_t *table)
{
	const int firsts[5] = { 0, REDS, BLUES, ALPHAS, FARS }, sizes[5] = { greens, LITERALS, LITERALS, LITERALS, DISTANCES };
	size_t bits = 0;
	for (int i = 0; i < 5; i++) {
		uint32_t codes[ENTRIES(ALPHABET)];
		memset(codes, 0, sizeof(*codes) * sizes[i]);
		bits += write_code(b, uses + firsts[i], sizes[i], codes);
		fill_entries(table + firsts[i], codes, sizes[i]);
	}
	for (int n = 0; n <= RAW_BITS; n++)
		for (int x = 0; x < 1 << n; x++) {
			const int k = RAW + (1 << n) + x;
			table[k] = entry(n << 16 | x);
			bits += (size_t) uses[k] * n;
		}
	return bits;
}

/* Write the codes for a noisy group. There are only uses for some rows, so
 * every value gets a code. The result is about PRIOR times the bits for these
 * uses. */
enum { PRIOR = 4 };
static size_t
write_noisy_codes(Bits *b, Uses uses, int transparent, Tables *t)
{
	uint64_t *const entries[4] = { t->green, t->red, t->blue, t->alpha };
	size_t bits = 0;
	for (int i = 0; i < 4; i++) {
		uint32_t codes[SYMBOLS] = { 0 };
		if (i < 3 || transparent)
			for (int k = 0; k < LITERALS; k++)
				uses[i][k] = uses[i][k] * PRIOR + 1;
		bits += write_code(b, uses[i], i ? LITERALS : GREENS, codes);
		fill_entries(entries[i], codes, LITERALS);
	}
	PUT_ZERO(b);               /* no distances */
	spill(b);
	t->transparent = transparent;
	return bits;
}

/* The items of a picture, whose values and masks are in `v`. There is room for
 * some at first. */
static Tokens *
tokens_new(Vp8l *v, size_t n, size_t some, int cache_bits)
{
	if (!make_tables(v, n, n + 8))
		return NULL;
	Tokens *t = calloc(1, sizeof(Tokens));
	if (t) {
		t->values = v->tokens;
		t->shift = 32 - cache_bits;
	}
	if (t && !reserve_items(t, some)) {
		free(t);
		return NULL;
	}
	return t;
}

static void
tokens_free(Tokens *t)
{
	if (t)
		free(t->items);
	free(t);
}

/* ---- Drawings ---- */

/* Up to four equal pixels at a time. It reads three more than `most`. */
INLINE unsigned
equal_pixels(const uint32_t *a, const uint32_t *b, unsigned most)
{
	unsigned n = 0;
	do {
		const unsigned other = wasm_i32x4_bitmask(wasm_i32x4_ne(load(a + n), load(b + n)));
		if (other) {
			n += __builtin_ctz(other);
			break;
		}
		n += 4;
	} while (n < most);
	return n < most ? n : most;
}

typedef struct {
	unsigned length, distance;
	int gain;                  /* the bits that it saves */
} Copy;

/* A pixel takes about six bits, and a length these. */
INLINE int
gain_of(unsigned length, int distance_bits)
{
	return 6 * (int) length - 5 - (32 - __builtin_clz(length)) / 2 - distance_bits;
}

/* A number for four pixels */
INLINE unsigned
number_of(vec x)
{
	return ((uint64_t) wasm_i64x2_extract_lane(x, 0) * 0x9e3779b97f4a7c15u + (uint64_t) wasm_i64x2_extract_lane(x, 1) * 0xc2b2ae3d27d4eb4fu) >> (64 - PLACE_BITS);
}

INLINE unsigned
run_of(const uint8_t *mask, size_t i)
{
	const unsigned n = run_at(mask, i);
	return __builtin_expect(n > 56, 0) ? long_run(mask, i) : n;
}

/* The best copy for the pixels from i on: from the row above, the left pixel,
 * or from the last place that began with the same four pixels. This one doesn't
 * matter if it has the distance `known`. */
INLINE Copy
find_copy(const Vp8l *v, uint32_t *places, const uint32_t *p, size_t i, size_t n, unsigned w, unsigned known)
{
	const unsigned above = run_of(v->above, i), left = run_of(v->left, i);
	Copy best = above >= left ? (Copy) { above, w, 0 } : (Copy) { left, 1, 0 };
	best.gain = best.length >= LEAST_COPY ? gain_of(best.length, 3) : 0;
	if (best.length >= 8 || i + 8 > n)
		return best;
	const vec now = load(p + i);
	uint32_t *const place = places + number_of(now);
	const unsigned distance = i - *place;
	*place = i;
	if (distance <= FAR && distance != known && wasm_i32x4_all_true(wasm_i32x4_eq(now, load(p + i - distance)))) {
		const unsigned most = n - i < LENGTH_MAX ? n - i : LENGTH_MAX, length = 4 + equal_pixels(p + i + 4, p + i + 4 - distance, most - 4);
		const int gain = gain_of(length, 5 + 31 - __builtin_clz(distance + NEAR_CODES));
		if (gain > best.gain)
			best = (Copy) { length, distance, gain };
	}
	return best;
}

/* Find the tokens of a drawing for the pixels from i on, until `end` or the
 * end of a copy behind it. The result is where the next ones begin. */
STEP size_t
find_copies(const Vp8l *v, Tokens *t, uint32_t *places, size_t i, size_t end, size_t n, unsigned w)
{
	const uint32_t *const values = t->values;
	uint32_t *const cache = t->cache;
	const int shift = t->shift, each = t->each;
	Item *to = t->items + t->count;
	Copy c = find_copy(v, places, values, i, n, w, 0);
	while (i < end) {
		if (c.gain > 0 && c.length < 16 && i + 1 < n) {
			/* Is there a better one from the next pixel on? */
			const Copy next = find_copy(v, places, values, i + 1, n, w, c.distance);
			if (next.gain > c.gain + 4) {
				to = add_pixel(to, values[i++], cache, shift, each);
				c = next;
				continue;
			}
		}
		if (c.gain <= 0)
			to = add_pixel(to, values[i++], cache, shift, each);
		else {
			to = add_copy(to, c.length, c.distance == w ? 1 : c.distance == 1 ? 2 : distance_code(c.distance, w));
			if (c.distance > 1)
				see_copy(cache, shift, values, v->left, i, i + c.length);
			i += c.length;
		}
		if (i < n)
			c = find_copy(v, places, values, i, n, w, 0);
	}
	t->count = to - t->items;
	return i;
}

/* The result is whether all pixels are opaque. */
STEP int
less_green_all(const uint32_t *pixels, int stride, int w, int h, uint32_t *to)
{
	vec all = wasm_i32x4_splat(-1);
	for (int y = 0; y < h; y++, pixels += stride, to += w) {
		int x = 0;
		for (; x + 4 <= w; x += 4) {
			const vec now = load(pixels + x);
			all = wasm_v128_and(all, now);
			store(to + x, less_green(now));
		}
		for (; x < w; x++) {
			const vec now = wasm_v128_load32_splat(pixels + x);
			all = wasm_v128_and(all, now);
			to[x] = wasm_i32x4_extract_lane(less_green(now), 0);
		}
	}
	return is_opaque(all);
}

static int
write_drawing(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, int cache_bits, Buffer *out)
{
	const size_t n = (size_t) w * h;
	int status = 413;
	Tokens *const t = tokens_new(v, n, n / 4, cache_bits);
	uint64_t *const table = malloc(sizeof(uint64_t) * TABLE);
	uint32_t *const places = malloc(sizeof(uint32_t) << PLACE_BITS);
	if (!t || !table || !places || !buffer_reserve(out, HEAD_ROOM + WIDE_CODE_ROOM + 4 * CODE_ROOM))
		goto done;
	const int opaque = less_green_all(pixels, stride, w, h, v->tokens);
	compare_pixels(t->values, n, w, v->above);
	compare_pixels(t->values, n, 1, v->left);
	/* These are too far away from every pixel. */
	memset(places, 128, sizeof(uint32_t) << PLACE_BITS);
	t->each = 4 - opaque;
	t->uses[ALPHAS + 255] = opaque;
	for (size_t i = 0; i < n;) {
		const size_t end = n - i < CHUNK ? n : i + CHUNK, start = t->count;
		/* Every token has at most four items for each of its pixels. */
		if (!reserve_items(t, 4 * (end - i) + COPY_ITEMS))
			goto done;
		i = find_copies(v, t, places, i, end, n, w);
		count_items(t->items + start, t->count - start, t->uses);
	}

	Bits b = { out->data + out->size, 0, 0 };
	write_size(&b, w, h, opaque);
	/* Subtract green, no other transform, a cache, and no groups of codes. */
	put(&b, 1 | 2 << 1, 4);
	put(&b, 1 | cache_bits << 1, 6);
	spill(&b);
	const size_t bits = write_item_codes(&b, t->uses, GREENS + (1 << cache_bits), table), head = b.out - out->data - out->size, size = head + (b.used + bits + 7) / 8;
	status = 415;
	if (size > 4 * n + VP8L_MORE)
		goto done;
	status = 413;
	if (!buffer_reserve(out, size + 16))
		goto done;
	Top to = { out->data + out->size + head, b.used ? b.bits << (64 - b.used) : 0, b.used };
	write_items(&to, table, t->items, t->count);
	out->size = to.out - out->data + (to.used > 0);
	status = 0;
done:
	free(places);
	free(table);
	tokens_free(t);
	return status;
}

/* ---- Photos ---- */

INLINE uint32_t
rest_of(uint32_t x, uint32_t prediction)
{
	return wasm_i32x4_extract_lane(rest(wasm_i32x4_splat(x), wasm_i32x4_splat(prediction)), 0);
}

/* What is left of a row of tiles. The result is whether they are opaque. */
STEP int
predict_band(const Photo *s, int ty, uint32_t *to)
{
	int opaque = 1;
	uint32_t copy[(TILE + 1) * VIEW], tile[TILE * TILE];
	const uint8_t *const modes = s->modes + ty * s->across;
	for (int tx = 0; tx < s->across; tx++) {
		const View v = view(s, tx, ty, copy);
		uint32_t *const place = to + (ty ? 0 : s->w) + tx * TILE;
		const int cols = s->w - tx * TILE;
		if (cols >= TILE) {
			opaque &= predict_tile(modes[tx], v.p, v.stride, v.stride, v.rows, place, s->w);
			continue;
		}
		opaque &= predict_tile(modes[tx], v.p, v.stride, v.stride, v.rows, tile, TILE);
		for (int y = 0; y < v.rows; y++)
			for (int x = 0; x < cols; x++)
				place[y * s->w + x] = tile[y * TILE + x];
	}
	/* The first row is predicted from the left, the first pixel of the others
	 * from above. */
	const int top = ty * TILE;
	for (int y = 0; y < TILE && top + y < s->h; y++) {
		const uint32_t *const p = s->pixels + (size_t) (top + y) * s->stride;
		if (!(top + y))
			for (int x = 1; x < s->w; x++) {
				to[x] = rest_of(p[x], p[x - 1]);
				opaque &= p[x] >> 24 == 255;
			}
		to[y * s->w] = rest_of(p[0], top + y ? p[-s->stride] : 0xff000000);
	}
	return opaque;
}

/* How many pixels there are from i to a run of at least LEAST_RUN equal ones,
 * or 49 */
INLINE unsigned
until_run(const uint8_t *above, const uint8_t *left, size_t i)
{
	uint64_t a, b;
	memcpy(&a, above + i / 8, 8);
	memcpy(&b, left + i / 8, 8);
	a >>= i % 8;
	b >>= i % 8;
	a &= a >> 1, b &= b >> 1;
	a &= a >> 2, b &= b >> 2;
	a &= a >> 4, b &= b >> 4;
	_Static_assert(LEAST_RUN == 8, "");
	return __builtin_ctzll(a | b | (uint64_t) 1 << 49);
}

/* Find the tokens for calm pixels from i to end: only runs that equal the row
 * above or the left pixel. Others are rare in what is left. The result is
 * larger than the end if the last run is. */
STEP size_t
find_runs(const Vp8l *v, Tokens *t, size_t i, size_t end)
{
	const uint8_t *const above = v->above, *const left = v->left;
	const uint32_t *const values = t->values;
	uint32_t *const cache = t->cache;
	const int each = t->each;
	Item *to = t->items + t->count;
	while (i < end) {
		const unsigned pixels = until_run(above, left, i);
		const size_t stop = pixels < end - i ? i + pixels : end;
		for (; i < stop; i++)
			to = add_pixel(to, values[i], cache, 32 - CACHE_BITS, each);
		if (i == end || pixels == 49)
			continue;
		const unsigned a = run_of(above, i), b = run_of(left, i), length = a >= b ? a : b;
		to = add_copy(to, length, a >= b ? 1 : 2);
		if (a >= b)
			see_copy(cache, 32 - CACHE_BITS, values, left, i, i + length);
		i += length;
	}
	t->count = to - t->items;
	return i;
}

/* The cache of a decoder also gets the noisy pixels. */
STEP void
see_pixels(Tokens *t, size_t i, size_t end)
{
	for (; i < end; i++)
		t->cache[cache_entry(t->values[i], 32 - CACHE_BITS)] = t->values[i];
}

/* The first tile behind x of the other kind, calm or noisy */
INLINE int
span_end(const Photo *s, const uint8_t *groups, int x)
{
	int tx = x >> TILE_BITS;
	const int calm = !groups[tx];
	while (tx < s->across && calm == !groups[tx])
		tx++;
	return tx * TILE < s->w ? tx * TILE : s->w;
}

/* Find the tokens of all calm tiles. Those for the calm tiles next to each other
 * in a row of pixels come behind two numbers: how many items there are, and
 * how far the last run goes on behind these tiles. */
static int
find_photo_tokens(const Vp8l *v, const Photo *s, Tokens *t)
{
	size_t i = 0;
	for (int y = 0; y < s->h; y++) {
		const uint8_t *const groups = s->groups + (y >> TILE_BITS) * s->across;
		const size_t row = (size_t) y * s->w;
		if (!reserve_items(t, 4 * (size_t) s->w + s->across + 2 + COPY_ITEMS))
			return 0;
		while (i < row + s->w) {
			const int x = i - row, end = span_end(s, groups, x);
			if (groups[x >> TILE_BITS]) {
				see_pixels(t, i, row + end);
				i = row + end;
				continue;
			}
			const size_t start = t->count;
			t->count += 2;
			i = find_runs(v, t, i, row + end);
			t->items[start] = t->count - start - 2;
			t->items[start + 1] = i - (row + end);
			count_items(t->items + start + 2, t->count - start - 2, t->uses);
		}
	}
	return 1;
}

/* Count the values of the noisy tiles in some rows. The result is how many
 * pixels each of these stands for, times 256. */
STEP unsigned
count_noisy(const Photo *s, int transparent, Uses *uses)
{
	uint32_t copy[(TILE + 1) * VIEW], tile[TILE * TILE];
	size_t all = 0, counted = 0;
	for (int ty = 0, k = 0; ty < s->down; ty++)
		for (int tx = 0; tx < s->across; tx++, k++)
			if (s->groups[k] || !s->calm) {
				const View v = view(s, tx, ty, copy);
				const int rows = (v.rows + COUNT_STEP - 1) / COUNT_STEP;
				predict_tile(s->modes[k], v.p, v.stride, COUNT_STEP * v.stride, rows, tile, TILE);
				count_tile(tile, rows * TILE, transparent, uses[s->groups[k] - s->calm]);
				all += v.rows;
				counted += rows;
			}
	return counted ? all * 256 / counted : 256;
}

/* Are nearly all values of a group small enough for its table of all? */
static int
is_small(Uses uses)
{
	uint32_t all = 0, green = 0, red = 0, blue = 0;
	for (int i = 0; i < LITERALS; i++)
		all += uses[0][i];
	for (int i = -16; i < 16; i++)
		green += uses[0][i & 255];
	for (int i = -8; i < 8; i++)
		red += uses[1][i & 255], blue += uses[2][i & 255];
	return all > 1024 && (all - green) + (all - red) + (all - blue) < all / 4;
}

enum { NOT_OPAQUE = 1 };

/* Write a photo as if it were opaque, or not. */
static int
write_photo_as(Vp8l *v, const Photo *s, int opaque, Buffer *out)
{
	const int w = s->w, h = s->h, tiles = s->across * s->down, noisy = s->count - s->calm;
	const size_t n = (size_t) w * h, start = out->size, most = 4 * n + VP8L_MORE;
	int status = 413;
	Tokens *t = NULL;
	uint32_t *band = NULL;
	Uses *const uses = calloc(noisy + 1, sizeof(Uses));
	Tables *const tables = calloc(noisy + 1, sizeof(Tables));
	/* The first one is for the items of calm tiles. */
	uint64_t *const all = malloc((noisy + 1) * TABLE * sizeof(uint64_t));
	if (!uses || !tables || !all)
		goto done;
	if (s->calm) {
		t = tokens_new(v, n, n / 4, CACHE_BITS);
		if (!t)
			goto done;
		int all_opaque = 1;
		for (int ty = 0; ty < s->down; ty++)
			all_opaque &= predict_band(s, ty, v->tokens + (size_t) ty * TILE * w);
		status = NOT_OPAQUE;
		if (opaque && !all_opaque)
			goto done;
		status = 413;
		compare_pixels(t->values, n, w, v->above);
		compare_pixels(t->values, n, 1, v->left);
		t->each = 4 - opaque;
		t->uses[ALPHAS] = opaque;
		if (!find_photo_tokens(v, s, t))
			goto done;
	}
	else if (!(band = malloc(sizeof(uint32_t) * TILE * w)))
		goto done;
	const unsigned weight = count_noisy(s, !opaque, uses);

	if (!buffer_reserve(out, HEAD_ROOM + 2 * CODE_ROOM + 4 * tiles + WIDE_CODE_ROOM + 4 * CODE_ROOM * s->count))
		goto done;
	Bits b = { out->data + start, 0, 0 };
	write_size(&b, w, h, opaque);
	put(&b, 1 | 0 << 1 | (TILE_BITS - 2) << 3, 6);
	spill(&b);
	write_image(&b, s->modes, mode_numbers, tiles);
	/* Subtract green, no other transform. */
	put(&b, 1 | 2 << 1, 4);
	if (s->calm)
		put(&b, 1 | CACHE_BITS << 1, 5);
	else
		put(&b, 0, 1);
	put(&b, s->count > 1, 1);
	if (s->count > 1) {
		put(&b, TILE_BITS - 2, 3);
		spill(&b);
		write_image(&b, s->groups, NULL, tiles);
	}
	size_t bits = s->calm ? write_item_codes(&b, t->uses, ALPHABET, all) : 0, size;
	for (int k = 0; k < noisy; k++) {
		tables[k].all = is_small(uses[k]) ? all + (k + 1) * TABLE : NULL;
		size = write_noisy_codes(&b, uses[k], !opaque, tables + k);
		bits += size / PRIOR * weight / 256;
		fill_tables(tables + k);
	}
	size = b.out - (out->data + start);
	status = 415;
	if (size + bits / 8 > most)
		goto done;
	status = 413;
	/* Behind the expected size, there is enough room for each row of tiles. */
	if (!buffer_reserve(out, size + bits / 8 + bits / 256 + (size_t) TILE * w * 8 + 64))
		goto done;
	Top to = { out->data + start + size, b.used ? b.bits << (64 - b.used) : 0, b.used };
	const Item *next = s->calm ? t->items : NULL;
	size_t i = 0;
	for (int ty = 0; ty < s->down; ty++) {
		const uint8_t *const groups = s->groups + ty * s->across;
		const int rows = h - ty * TILE < TILE ? h - ty * TILE : TILE;
		/* A pixel has at most 60 bits. */
		size = to.out - (out->data + start);
		out->size = start + size;
		if (size > most) {
			status = 415;
			goto done;
		}
		if (!buffer_reserve(out, (size_t) rows * w * 8 + 64))
			goto done;
		to.out = out->data + start + size;
		if (!s->calm && !predict_band(s, ty, band) && opaque) {
			status = NOT_OPAQUE;
			goto done;
		}
		for (int y = 0; y < rows; y++) {
			if (!s->calm) {
				write_noisy(&to, tables, groups, band + (size_t) y * w, 0, w);
				continue;
			}
			const size_t row = (size_t) (ty * TILE + y) * w;
			while (i < row + w) {
				const int x = i - row, end = span_end(s, groups, x);
				if (groups[x >> TILE_BITS]) {
					write_noisy(&to, tables - 1, groups, t->values + row, x, end);
					i = row + end;
				}
				else {
					write_items(&to, all, next + 2, next[0]);
					i = row + end + next[1];
					next += 2 + next[0];
				}
			}
		}
	}
	out->size = to.out - out->data + (to.used > 0);
	status = out->size - start > most ? 415 : 0;
done:
	free(band);
	free(all);
	free(tables);
	free(uses);
	tokens_free(t);
	if (status)
		out->size = start;
	return status;
}

/* The sampled rows can lack the only pixels which are not opaque. */
static int
write_photo(Vp8l *v, const Photo *s, Buffer *out)
{
	const int status = write_photo_as(v, s, s->opaque, out);
	return status == NOT_OPAQUE ? write_photo_as(v, s, 0, out) : status;
}

/* ---- The choice ---- */

/* Pixels of some rows which differ from the left one and the one above, and
 * how many of them would be in a cache */
typedef struct {
	size_t all, fresh, known;
} Look;
enum { LOOKS = 32 };           /* rows, or a few more */

STEP Look
look_at(const uint32_t *pixels, int stride, int w, int h)
{
	uint32_t cache[1 << CACHE_BITS] = { 0 };
	Look l = { 0 };
	for (int y = 1; y < h; y += h / LOOKS + 1, l.all += w - 1) {
		const uint32_t *const p = pixels + (size_t) y * stride, *const up = p - stride;
		uint32_t left = p[0];
		for (int x = 1; x < w; x++) {
			const uint32_t now = p[x], place = cache_entry(now, 32 - CACHE_BITS);
			const unsigned fresh = (now != left) & (now != up[x]);
			l.fresh += fresh;
			l.known += fresh & (cache[place] == now);
			cache[place] = now;
			left = now;
		}
	}
	return l;
}

/* About how many bits a photo takes for each 1024 pixels, from the first part
 * of the survey. 64 of them with an
 * energy of e take 192 log2(1 + e / 96) bits. */
static size_t
photo_bits(const Photo *s)
{
	size_t tiles = 0;
	uint64_t sum = 0;
	for (int ty = 0; ty < s->down; ty++) {
		if (!is_first(s, ty))
			continue;
		for (int tx = 0; tx < s->across; tx++) {
			const unsigned x = 256 + s->energies[ty * s->across + tx] * 8 / 3, top = 31 - __builtin_clz(x);
			/* a logarithm in steps of 1/256, linear between powers of two */
			sum += (top - 8) * 256 + ((x << 8 >> top) - 256);
		}
		tiles += s->across;
	}
	return sum * 12 / tiles;
}

static int
photo_new(Photo *s, const uint32_t *pixels, int stride, int w, int h)
{
	*s = (Photo) { .pixels = pixels, .stride = stride, .w = w, .h = h, .across = (w + TILE - 1) / TILE, .down = (h + TILE - 1) / TILE };
	const size_t tiles = (size_t) s->across * s->down;
	s->energies = malloc(5 * tiles);
	if (!s->energies)
		return 0;
	s->modes = (uint8_t *) (s->energies + tiles);
	s->groups = s->modes + tiles;
	s->flat = s->groups + tiles;
	s->opaque = pixels[0] >> 24 == 255;
	survey(s, 1);
	return 1;
}

/* Write a picture in both ways, and keep the smaller one. */
static int
write_smaller(Vp8l *v, Photo *s, int cache_bits, int *is_photo, Buffer *out)
{
	const size_t start = out->size;
	const int first = write_drawing(v, s->pixels, s->stride, s->w, s->h, cache_bits, out);
	const size_t middle = out->size;
	survey(s, 0);
	classify(s);
	const int second = write_photo(v, s, out);
	*is_photo = !second && (first || out->size - middle < middle - start);
	if (*is_photo)
		memmove(out->data + start, out->data + middle, out->size - middle);
	out->size = *is_photo ? start + (out->size - middle) : middle;
	return first && second ? second : 0;
}

/* The same for some of the rows, to find out which way is better */
static int
try_both(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, int cache_bits, int *is_photo, Buffer *out)
{
	const size_t start = out->size;
	uint32_t *const some = malloc(sizeof(uint32_t) * w * TRIAL);
	Photo s = { 0 };
	int status = 413;
	if (some) {
		for (int i = 0; i < TRIAL; i++) {
			const int part = i / TILE, y = (h - TILE) * (2 * part + 1) / (2 * TRIAL / TILE) + i % TILE;
			memcpy(some + (size_t) i * w, pixels + (size_t) y * stride, sizeof(uint32_t) * w);
		}
		if (photo_new(&s, some, w, w, TRIAL))
			status = write_smaller(v, &s, cache_bits, is_photo, out);
	}
	free(s.energies);
	free(some);
	out->size = start;
	return status;
}

int
vp8l_any(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, Buffer *out)
{
	Photo s;
	if (!photo_new(&s, pixels, stride, w, h))
		return 413;
	const Look l = look_at(pixels, stride, w, h);
	const size_t photo = photo_bits(&s), drawing = l.all ? (9 * l.fresh + 9 * (l.fresh - l.known)) * 1024 / l.all : 0;
	/* A small cache is enough for a few colors. */
	const int top = 63 - __builtin_clzll(l.fresh * (h / LOOKS + 1) | 1), cache_bits = top < 10 ? 7 : top > 13 ? CACHE_BITS : top - 3;
	int is_photo = drawing > 2 * photo || (drawing * 2 > photo * 3 && l.known * 5 < l.fresh * 3), status = 0;
	if (!is_photo && drawing * 5 > photo * 4) {
		if (h <= 2 * TRIAL) {
			status = write_smaller(v, &s, cache_bits, &is_photo, out);
			free(s.energies);
			return status;
		}
		status = try_both(v, pixels, stride, w, h, cache_bits, &is_photo, out);
	}
	if (!status || status == 415) {
		if (is_photo) {
			survey(&s, 0);
			classify(&s);
			status = write_photo(v, &s, out);
		}
		else
			status = write_drawing(v, pixels, stride, w, h, cache_bits, out);
	}
	free(s.energies);
	return status;
}
