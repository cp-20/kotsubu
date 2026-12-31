/* Lossless WebP pictures with any number of colors. There are two ways:
 *
 * - Drawings use copies of what came before, and a cache of the last colors.
 *   For gradients the copies are of the errors of a prediction. Tiles with
 *   other things in them, such as text and pictures, get their own codes.
 * - Photos are predicted from the pixels on the left and above, in a way that
 *   fits to each tile. What is left has small numbers, for which there are
 *   several groups of prefix codes: by how much is left of a tile. Calm tiles
 *   also have runs of zeros and the cache.
 *
 * A table of colors comes from vp8l.c, but its indices are written here, in the
 * same way as a drawing. */
#include "vp8l.h"
#include <stdlib.h>
#include <string.h>
#include "changes.h"
#include "simd.h"
#include "vp8l-writer.h"

#define load(p) wasm_v128_load(p)
#define store(p, x) wasm_v128_store(p, x)

enum {
	TILE_BITS = 4,
	TILE = 1 << TILE_BITS,
	MODES = 6,                 /* ways to predict */
	NOISY = 4,                 /* groups of noisy tiles, behind that of the calm ones, */
	GROUP = 150,               /* and how many tiles are worth the codes of another one */
	/* Every 2nd row of a tile tells how to write it, or every 5th one of a large
	 * picture. How often to expect each value is counted in every 8th one, or in
	 * so many that there are enough pixels, if its values are kept. */
	SAMPLE = 4,                /* a part of the rows of tiles tells which way is better */
	COUNT_STEP = 8,
	COUNTED = 1 << 13,
	/* In a result with up to so many pixels, everything is tried that makes
	 * the file smaller. In larger ones this would take too long. */
	CAREFUL = 400 * 400,
	SAMPLED_ROWS = 2,          /* one of so many rows tells the best codes for the tiles of a drawing */
	NEARLY_ALL = 31,           /* 32nds: if so many of the new pixels are in the cache, there are few colors */
	/* A copy has at least this many pixels: in a drawing, or of zeros */
	LEAST_COPY = 2,
	LEAST_RUN = 8,
	PLACE_BITS = 14,           /* of the numbers for four pixels */
	FAR = (1 << 20) - NEAR_CODES,
	HEAD_ROOM = 64,
	TRIAL = 4 * TILE,          /* rows to compare both ways */
	SMALL = 1 << 16,           /* pixels: such a picture is written in both ways if none is clearly better */
	TINY = 1 << 14,            /* and such a one also as a photo if that isn't likely */
	CHUNK = 4096,              /* pixels, before there has to be more room for items */
	MOST_TILES = (8192 / TILE) * (8192 / TILE),
};

/* ---- Bits ---- */

/* The entries of the tables for writing have the bits of a code at the top,
 * and their number in the lowest bits. */
INLINE uint64_t
entry(uint32_t code)
{
	const unsigned length = code >> 16 & 15;
	return length ? (uint64_t) (code & 0xffff) << (64 - length) | length : 0;
}

/* The last bits of the output are at the top, so that all variable shifts are
 * to the right. */
typedef struct {
	uint8_t *out;
	uint64_t bits;
	uint64_t used;
} Top;

/* In promises: there is room for n bytes, and at most n became complete. */
#define TOP(t, n) (object(t, sizeof(Top)) && object((t)->out, n) && (t)->used <= 7)
#define MOVED(t, n) (within(before((t)->out), (t)->out, before((t)->out) + (n)) && (t)->used <= 7)

/* So many bits can be added at once: there are up to 7 already, and the number
 * of bits in the last entry must not reach them. */
enum { MOST_BITS = 64 - 7 - 6 };

INLINE uint64_t down(uint64_t x, uint64_t n) { return x >> (n & 63); }

/* Only in tests, there is no proof of this: an entry has zeros between its bits and their number,
 * and this number never reaches the bits that aren't written yet. */
#ifdef WRITER_SAYS
#define ENTRY_CHECK(entry, before) assert(TOP_RIGHT(entry, MOST_BITS) && (before) + WIDTH_OF(entry) <= 64 - 6 && "a clean entry, and room for it")
#else
#define ENTRY_CHECK(entry, before) ((void) 0)
#endif

/* vp8l-groups.c proves more about some functions, with a program that follows a reader. */
#ifdef GROUPS_SAYS
#include "proofs/memory/vp8l-steps.h"
#define GROUPS_MEANS(...) __VA_ARGS__
#define GROUPS_ALSO(...) , __VA_ARGS__
#else
#define GROUPS_MEANS(...)
#define GROUPS_ALSO(...)
#endif

/* vp8l-copies.c proves that copies have the same pixels as the place that they come from. */
#ifdef COPIES_SAYS
/* The pixels from i on are the same as those at this distance before. It's enough to look at any_pixel. */
#define IS_COPY(p, i, length, distance) (any_pixel < 0 || (size_t) any_pixel < (i) || (size_t) any_pixel - (i) >= (length) || SAME_AS(p, distance, (size_t) any_pixel))
/* Which one of the items of a new pixel is any_part? */
#define PART_OF(value, k) ((k) == 0 ? (value) >> 8 & 255 : (k) == 1 ? REDS + ((value) >> 16 & 255) : (k) == 2 ? BLUES + ((value) & 255) : ALPHAS + ((value) >> 24))
#endif

/* Add an entry to the local variables of a loop. */
#define APPEND(entry) (ENTRY_CHECK(entry, used), bits = down(bits, entry) | (entry), used += (entry) & 63)
#define FLUSH() (put_eight(out, __builtin_rotateleft64(bits, used)), out += used >> 3, used &= 7)

INLINE void
put_eight(uint8_t *out, uint64_t x)
PROMISE(
	needs(object(out, 8))
	writes(bytes(out, 8))
)
{
	memcpy(out, &x, 8);
}

/* Offsets of entries have 16 bits, so a table with this many has all of them. */
enum { TABLE = (1 << 16) / 8 + 1 };

INLINE uint64_t
at_offset(const uint64_t *table, unsigned offset)
PROMISE(
	needs(offset <= 0xffff && object(table, offset + sizeof(uint64_t)))
	writes()
)
{
	return *(const uint64_t *) ((const uint8_t *) table + offset);
}

/* No entry has more than MOST_BITS, so its lowest byte only has their number,
 * and that of a sum of four entries the number for all four. */
#define LENGTHS(sum) ((sum) & 255)
_Static_assert(4 * MOST_BITS < 256 && MOST_BITS <= 64 - 8, "");

/* Append four entries, whose offsets are in `k`. Nearly always, they fit
 * together. */
#define FOUR(table, k) ({ \
	const uint64_t k_ = (k), a_ = at_offset(table, k_ & 0xffff), b_ = at_offset(table, k_ >> 16 & 0xffff), c_ = at_offset(table, k_ >> 32 & 0xffff), d_ = at_offset(table, k_ >> 48); \
	const uint64_t sum_ = LENGTHS(a_ + b_ + c_ + d_); \
	if (__builtin_expect(sum_ <= MOST_BITS, 1)) { \
		ENTRY_CHECK(a_, used); ENTRY_CHECK(b_, used + WIDTH_OF(a_)); ENTRY_CHECK(c_, used + WIDTH_OF(a_ + b_)); ENTRY_CHECK(d_, used + WIDTH_OF(a_ + b_ + c_)); \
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
	RAWS = 2 << RAW_BITS,
	COUNTS_ALL = 1 << 12,
	COPY_ITEMS = 7,
	SLACK = 8,                 /* items that can be written or read behind the end */
	WRITE_ROOM = 40,           /* bytes for four items of any length, and what is written behind them */
};
_Static_assert(RAW + RAWS <= COUNTS_ALL && COUNTS_ALL < TABLE, "");

/* Eight times its number, which is the offset of its entry. Those of a picture
 * are in a buffer. */
typedef uint16_t Item;
#define ITEM(number) ((number) * 8)

typedef struct {
	int each;                  /* items of a pixel: 3 if alpha is always the same, and 1 for an index, without a cache */
	int shift;                 /* 32 - the bits of the cache */
	uint32_t cache[1 << CACHE_BITS];
	uint32_t uses[COUNTS_ALL]; /* of each number */
} Tokens;

/* In promises */
#define TOKENS(t) (object(t, sizeof(Tokens)) && ((t)->each == 1 || (t)->each == 3 || (t)->each == 4) && (t)->shift >= 32 - CACHE_BITS && (t)->shift <= 25)
/* n values with a few more behind them, and their masks */
#define HAS_VALUES(values, n) (object(values, sizeof(uint32_t) * ((n) + 8)) && (n) >= 1 && (n) <= VP8L_AREA)
#define BOTH_MASKS(above, left, n) (object(above, MASK(n)) && object(left, MASK(n)))
/* Room for the items of n pixels, and another copy. None has more items than
 * four for each of its pixels, if it has two or more. */
#define ITEMS_ROOM(n) (sizeof(Item) * (4 * (size_t) (n) + COPY_ITEMS + SLACK))
#define MOST_ITEMS(n) (4 * (size_t) (n) + COPY_ITEMS)

/* As the format defines it, for a cache with 2^(32 - shift) entries */
INLINE uint32_t cache_entry(uint32_t value, int shift) { return value * 0x1e35a7bdu >> shift; }

/* any_at() for a number that vp8l-copies.c has to know */
#ifdef COPIES_SAYS
#define surely_at(p) (*(p))
#else
#define surely_at(p) any_at(p)
#endif

/* The items of a new pixel: green, red, blue, alpha
 * Meaning: values */
INLINE uint64_t
spread(uint32_t value)
COPIES_MEANS(PROMISE(
	needs(1)
	writes()
	gives(any_part < 0 || any_part >= 4 || (returned >> 16 * (any_part & 3) & 0xffff) == ITEM(PART_OF(value, any_part & 3)))
))
{
	const vec x = wasm_u16x8_extend_low_u8x16(wasm_i32x4_splat(value)), first = wasm_i64x2_splat((uint64_t) REDS << 16 | (uint64_t) BLUES << 32 | (uint64_t) ALPHAS << 48);
	return wasm_i64x2_extract_lane(wasm_i16x8_shl(wasm_i16x8_add(wasm_i16x8_shuffle(x, x, 1, 2, 0, 3, 4, 5, 6, 7), first), 3), 0);
}

/* An index is always an explicit green item. For a color in the cache
 * even the three-item form takes just one item. */
#ifdef COPIES_SAYS
#define PIXEL_SLOT ((value) * 0x1e35a7bdu >> ((shift) & 31))
#define PIXEL_HIT ((each) != 1 && before(cache[PIXEL_SLOT]) == (value))
#define PIXEL_ITEMS (PIXEL_HIT ? 1 : (each))
#define PIXEL_ITEM(k) (PIXEL_HIT ? GREENS + PIXEL_SLOT : PART_OF(value, (k)))
#endif

/* Add the items of a pixel: its entry in the cache, or all of them. */
INLINE Item *
add_pixel(Item *to, uint32_t value, uint32_t *cache, int shift, int each)
COPIES_MEANS(PROMISE(
	needs(object(to, 8) && object(cache, sizeof(uint32_t) << CACHE_BITS) && shift >= 32 - CACHE_BITS && shift <= 25 && (each == 1 || each == 3 || each == 4))
	writes(bytes(to, 8), bytes(cache, sizeof(uint32_t) << CACHE_BITS))
	gives(returned == before(to) + PIXEL_ITEMS)
	gives(any_part < 0 || any_part >= PIXEL_ITEMS || before(to)[any_part] == ITEM(PIXEL_ITEM(any_part)))
	gives(cache[PIXEL_SLOT] == value && ((unsigned) any_item >= 1u << CACHE_BITS || (unsigned) any_item == PIXEL_SLOT || cache[any_item] == before(cache[any_item])))
))
{
	const uint32_t place = cache_entry(value, shift);
	const int known = (cache[place] == value) & (each != 1);
	const uint64_t items = known ? ITEM(GREENS + place) : spread(value);
	cache[place] = value;
	memcpy(to, &items, 8);
	return to + (known ? 1 : each);
}

/* vp8l-items.c proves which items a number has. It is a program of its own, since the proofs of the searches take much
 * longer if they know this. */
#if defined GROUPS_SAYS || defined COPIES_SAYS
#include "proofs/memory/vp8l-items.h"
#define ITEMS_MEANS(...) __VA_ARGS__
#else
#define ITEMS_MEANS(...)
#endif

/* Add a length or the code of a distance: a prefix, and the up to 18 bits
 * after it. */
INLINE Item *
add_number(Item *to, unsigned x, unsigned first)
ITEMS_MEANS(PROMISE(
	needs(object(to, 4 * sizeof(Item)) && x >= 1 && x <= 1 << 20 && (first == LITERALS || first == FARS))
	writes(bytes(to, 4 * sizeof(Item)))
	gives(returned == before(to) + NUMBER_ITEMS(x))
	gives(before(to)[0] == ITEM(NUMBER_ITEM(x, first, 0)) && (NUMBER_ITEMS(x) < 2 || before(to)[1] == ITEM(NUMBER_ITEM(x, first, 1))))
	gives((NUMBER_ITEMS(x) < 3 || before(to)[2] == ITEM(NUMBER_ITEM(x, first, 2))) && (NUMBER_ITEMS(x) < 4 || before(to)[3] == ITEM(NUMBER_ITEM(x, first, 3))))
))
{
	if (--x < 2) {
		*to++ = ITEM(first + x);
		return to;
	}
	int bits = 30 - __builtin_clz(x);
	*to++ = ITEM(first + 2 * bits + (x >> bits));
	x &= (1u << bits) - 1;
#define ADD_FULL() (*to++ = ITEM(RAW + (1 << RAW_BITS) + (x & ((1 << RAW_BITS) - 1))), bits -= RAW_BITS, x >>= RAW_BITS)
	if (bits > RAW_BITS)
		ADD_FULL();
	if (bits > RAW_BITS)
		ADD_FULL();
#undef ADD_FULL
	if (bits)
		*to++ = ITEM(RAW + (1 << bits) + x);
	return to;
}

#ifdef COPIES_SAYS
/* How many items a copy has, and which ones */
#define COPY_COUNT(length, code) (NUMBER_ITEMS(length) + NUMBER_ITEMS(code))
#define COPY_ITEM(length, code, k) ((k) < NUMBER_ITEMS(length) ? NUMBER_ITEM(length, LITERALS, k) : NUMBER_ITEM(code, FARS, (k) - NUMBER_ITEMS(length)))
#endif

INLINE Item *
add_copy(Item *to, unsigned length, unsigned code)
COPIES_MEANS(PROMISE(
	needs(object(to, 8 * sizeof(Item)) && length >= 1 && length <= LENGTH_MAX && code >= 1 && code <= 1 << 20)
	writes(bytes(to, 8 * sizeof(Item)))
	gives(returned == before(to) + COPY_COUNT(length, code) && COPY_COUNT(length, code) <= COPY_ITEMS)
	gives(any_part < 0 || any_part >= COPY_COUNT(length, code) || before(to)[any_part] == ITEM(COPY_ITEM(length, code, any_part)))
))
{
	return add_number(add_number(to, length, LITERALS), code, FARS);
}

/* The cache of a decoder also gets the pixels of copies. Those which equal the
 * left one are in it already. */
INLINE void
see_copy(uint32_t *cache, int shift, const uint32_t *values, const uint8_t *left, size_t i, size_t end)
PROMISE(
	needs(object(cache, sizeof(uint32_t) << CACHE_BITS) && shift >= 32 - CACHE_BITS && shift <= 25)
	needs(end <= VP8L_AREA && object(values, sizeof(uint32_t) * end) && object(left, MASK(end)))
	writes(bytes(cache, sizeof(uint32_t) << CACHE_BITS))
)
{
	enum { STEP_BITS = 56 };
	for (; i < end; i += STEP_BITS)
	LOOP(
		writes(i, bytes(cache, sizeof(uint32_t) << CACHE_BITS))
		keeps(i <= end + STEP_BITS || i == entered(i))
		lessens(i < end ? end - i : 0)
	)
	{
		const unsigned most = end - i < STEP_BITS ? end - i : STEP_BITS;
		uint64_t others;
		memcpy(&others, left + i / 8, 8);
		others = ~(others >> i % 8) & (((uint64_t) 1 << most) - 1);
		for (; others; others &= others - 1)
		LOOP(
			writes(others, bytes(cache, sizeof(uint32_t) << CACHE_BITS))
			keeps(others >> most == 0)
			lessens(others)
		)
		{
			const uint32_t value = values[i + __builtin_ctzll(others)];
			cache[cache_entry(value, shift)] = value;
		}
	}
}

#ifdef COPIES_SAYS
#define COPIES_ALSO(...) , __VA_ARGS__
#else
#define COPIES_ALSO(...)
#endif
#ifdef COPIES_SAYS
/* Any number of an item, how many of the items so far have it, and how many had it before and behind any one of them. For each number, no
 * statement of the program looks at any_symbol and any_counted, except for these notes. So the count in front of an item is the one behind the
 * item before it. */
anything(any_symbol);
static size_t counted;
static uint32_t times, times_before, times_behind, counted_item;
extern _Bool counts_say;
#define COUNT_NOTES counted, times, times_before, times_behind, counted_item ALSO(counts_say)
#define HAS_NUMBER(item) (any_symbol >= 0 && ((item) >> 3 & (COUNTS_ALL - 1)) == (uint32_t) any_symbol)
#define WAS_COUNTED (any_counted >= 0 && (size_t) any_counted < counted)
#define COUNTS_RIGHT(uses) (times <= counted && (any_symbol < 0 || any_symbol >= COUNTS_ALL || (uses)[any_symbol] == times) && (counted || !times) && \
	(!WAS_COUNTED || (times_behind == times_before + HAS_NUMBER(counted_item) && (any_counted || !times_before) && ((size_t) any_counted + 1 != counted || times_behind == times))))
#define COUNTS_SAY(uses, all) (counted == (all) && CLOSED(counts_say, COUNTS_RIGHT(uses)))
/* These items, the first of which has the number `first`, have the one that was counted. */
#define COUNTED_KEPT(items, first) (!WAS_COUNTED || (size_t) any_counted < (first) || (items)[(size_t) any_counted - (first)] == counted_item)

/* Nothing is counted yet. */
static void
begin_counting(const uint32_t *uses)
PROMISE(
	needs(object(uses, sizeof(uint32_t) * COUNTS_ALL) && (any_symbol < 0 || any_symbol >= COUNTS_ALL || uses[any_symbol] == 0))
	writes(COUNT_NOTES)
	gives(COUNTS_SAY(uses, 0))
)
{
	(void) uses;
	counted = 0, times = 0;
}

/* The next item is counted. */
static void
say_counted(uint32_t item)
{
	if (any_counted >= 0 && counted == (size_t) any_counted)
		times_before = times, times_behind = times + HAS_NUMBER(item), counted_item = item;
	times += HAS_NUMBER(item);
	counted++;
}
#endif

/* Meaning: separate; z3 */
STEP void
count_items(const Item *items, size_t n, uint32_t *uses)
PROMISE(
	needs(object(items, sizeof(Item) * n) && n <= MOST_BUFFER / sizeof(Item) && object(uses, sizeof(uint32_t) * COUNTS_ALL))
	writes(bytes(uses, sizeof(uint32_t) * COUNTS_ALL) COPIES_ALSO(COUNT_NOTES))
	COPIES_MEANS(needs(counted <= MOST_BUFFER && COUNTS_SAY(uses, counted)))
	COPIES_MEANS(gives(COUNTS_SAY(uses, before(counted) + n) && COUNTED_KEPT(items, before(counted)) && (!WAS_COUNTED || (size_t) any_counted >= before(counted) || counted_item == before(counted_item))))
)
{
	size_t i = 0;
	COPIES_MEANS(const size_t first = counted; const uint32_t old = counted_item;)
	for (; i + 4 <= n; i += 4)
	LOOP(
		writes(i, bytes(uses, sizeof(uint32_t) * COUNTS_ALL) COPIES_ALSO(COUNT_NOTES))
		keeps(i <= n)
		COPIES_MEANS(keeps(COUNTS_SAY(uses, first + i) && COUNTED_KEPT(items, first) && (!WAS_COUNTED || (size_t) any_counted >= first || counted_item == old)))
		lessens(n - i)
	)
	{
		uint64_t k;
		memcpy(&k, items + i, 8);
		uses[k >> 3 & (COUNTS_ALL - 1)]++;
		uses[k >> 19 & (COUNTS_ALL - 1)]++;
		uses[k >> 35 & (COUNTS_ALL - 1)]++;
		uses[k >> 51 & (COUNTS_ALL - 1)]++;
		COPIES_MEANS(say_counted(items[i]); say_counted(items[i + 1]); say_counted(items[i + 2]); say_counted(items[i + 3]);)
	}
	for (; i < n; i++)
	LOOP(
		writes(i, bytes(uses, sizeof(uint32_t) * COUNTS_ALL) COPIES_ALSO(COUNT_NOTES))
		keeps(i <= n)
		COPIES_MEANS(keeps(COUNTS_SAY(uses, first + i) && COUNTED_KEPT(items, first) && (!WAS_COUNTED || (size_t) any_counted >= first || counted_item == old)))
		lessens(n - i)
	)
	{
		uses[items[i] >> 3 & (COUNTS_ALL - 1)]++;
		COPIES_MEANS(say_counted(items[i]);)
	}
}

/* Write items to a place with this much room. The sum of their bits made sure
 * that they fit. But a proof can't know this, so it stops if four more might
 * be too long. Returns whether all of them are written, which always is so. */
STEP int
write_items(Top *to, size_t room, const uint64_t *table, const Item *items, size_t n)
PROMISE(
	needs(room >= WRITE_ROOM && room <= MOST_BUFFER && TOP(to, room))
	needs(object(table, sizeof(uint64_t) * TABLE) && object(items, sizeof(Item) * (n + 4)) && n <= MOST_BUFFER / sizeof(Item))
	writes(*to, whole(to->out))
	gives(MOVED(to, room - 8))
)
{
	uint8_t *out = to->out;
	const uint8_t *const last = out + (room - WRITE_ROOM);
	uint64_t bits = to->bits, used = to->used, k;
	size_t i = 0;
	for (; i + 4 <= n && out <= last; i += 4)
	LOOP(
		writes(i, out, bits, used, k, whole(to->out))
		keeps(i <= n && used <= 7 && together(out, to->out) && moved(out, to->out) <= room - 8)
		lessens(n - i)
	)
	{
		remember(out, to->out);
		memcpy(&k, items + i, 8);
		FOUR(table, k);
	}
	remember(out, to->out);
	const int done = n - i < 4 && out <= last;
	if (done && i < n) {
		/* Those behind the end become items without any bits. */
		const uint64_t some = ((uint64_t) 1 << 16 * (n - i)) - 1, nothing = ITEM(RAW + 1) * (uint64_t) 0x0001000100010001;
		memcpy(&k, items + i, 8);
		FOUR(table, (k & some) | (nothing & ~some));
	}
	*to = (Top) { out, bits, used };
	return done;
}

/* ---- Predictions ---- */

/* They are for four pixels, from the left ones, those above, and those between
 * these two. All but the first two are as the format defines them. */
INLINE vec
average(vec a, vec b)
{
	return wasm_i8x16_sub(wasm_u8x16_avgr(a, b), wasm_v128_and(wasm_v128_xor(a, b), SPLAT8(1)));
}

INLINE vec
halved(vec x)
{
	return wasm_i8x16_sub(x, wasm_u8x16_avgr(x, wasm_i32x4_splat(0)));
}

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

INLINE vec
difference(vec a, vec b)
{
	return wasm_v128_or(wasm_u8x16_sub_sat(a, b), wasm_u8x16_sub_sat(b, a));
}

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

INLINE vec
rest(vec x, vec prediction)
{
	return less_green(wasm_i8x16_sub(x, prediction));
}

typedef struct {
	uint16_t energy;           /* what is left of 64 pixels */
	uint8_t flat;              /* how many of 64 pixels equal the left one or the one above */
	uint8_t mode, group;
	int8_t green_red, green_blue, red_blue;    /* factors, see less_related() */
} Tile;

typedef struct {
	const uint32_t *pixels;
	size_t reach;              /* pixels from the first to the last one */
	int stride, w, h;
	int across, down, all;     /* tiles */
	Tile *tiles;
	int careful;               /* the whole picture has not more than CAREFUL pixels */
	int moves;                 /* it is a frame of an animation */
	int few;                   /* small, and with few new colors: don't write it as a photo */
	int related;               /* does each tile have factors between its colors? */
	int single;                /* the first tile gives the prediction for all */
	int opaque;                /* are the pixels opaque, as far as we know? */
	int calm;                  /* is group 0 for calm tiles? */
	int count;                 /* of groups */
} Photo;

/* In promises */
#define SIZES_OF(s) ((s)->w >= 1 && (s)->w <= 8192 && (s)->h >= 1 && (s)->h <= 8192 && (s)->stride >= (s)->w && (s)->stride <= 8192 && \
	(s)->reach >= (size_t) (s)->w && (s)->reach <= VP8L_AREA && (s)->across == ((s)->w + TILE - 1) / TILE && \
	(s)->down == ((s)->h + TILE - 1) / TILE && (s)->all >= (s)->across && (s)->all <= MOST_TILES)
#define PHOTO(s) needs(object(s, sizeof(Photo)) && SIZES_OF(s)) needs(object((s)->pixels, sizeof(uint32_t) * (s)->reach)) \
	needs(object((s)->tiles, sizeof(Tile) * (s)->all))
#define GROUPS(s) ((s)->calm >= 0 && (s)->calm <= 1 && (s)->count >= (s)->calm && (s)->count <= (s)->calm + NOISY)

/* The pixels of a tile, from the row above its first one, and from four pixels
 * on its left, of which only the last one counts. The first row of the picture
 * has none above it, so it isn't a part of its tiles. Tiles at an edge are in a
 * copy with enough room. */
enum { VIEW = 4 + TILE, VIEW_SIZE = (TILE + 1) * VIEW };
typedef struct {
	const uint32_t *block;
	int stride, rows;
} View;

/* In promises: a block for so many rows, whose distance is `step` */
#define BLOCK(block, stride, step, rows) ((rows) >= 1 && (rows) <= TILE && (stride) >= 1 && (stride) <= 8192 && \
	(step) >= 1 && (step) <= COUNT_STEP * 8192 && object(block, sizeof(uint32_t) * ((size_t) (stride) + ((rows) - 1) * (size_t) (step) + VIEW)))

STEP void
copy_view(const Photo *s, int x, int y, int rows, uint32_t *copy)
PROMISE(
	needs(object(s, sizeof(Photo)) && SIZES_OF(s))
	needs(object(s->pixels, sizeof(uint32_t) * s->reach) && object(copy, sizeof(uint32_t) * VIEW_SIZE))
	needs(x >= 0 && x < s->w && y >= 1 && y <= 8192 && rows >= 0 && rows <= TILE)
	writes(whole(copy))
)
{
	size_t at = (size_t) (y - 1) * s->stride;
	for (int row = 0; row <= rows; row++, at += s->stride)
	COUNTS(row, rows + 1, at, whole(copy))
		for (int i = -1; i < TILE; i++)
		LOOP(
			writes(i, whole(copy))
			keeps(i >= -1 && i <= TILE)
			lessens(TILE - i)
		)
		{
			const int near = x + i < s->w ? x + i : s->w - 1;
			const size_t from = at + (near > 0 ? near : 0);
			copy[row * VIEW + 4 + i] = from < s->reach ? s->pixels[from] : 0;
		}
}

INLINE View
view(const Photo *s, int tx, int ty, uint32_t *copy)
{
	const int x = tx * TILE, y = ty ? ty * TILE : 1, end = ty * TILE + TILE < s->h ? ty * TILE + TILE : s->h, rows = end - y;
	const size_t first = (size_t) (y - 1) * s->stride + x;
	if (x + TILE <= s->w && first >= 4 && first + (size_t) rows * s->stride + TILE <= s->reach)
		return (View) { s->pixels + first - 4, s->stride, rows };
	copy_view(s, x, y, rows, copy);
	return (View) { copy, VIEW, rows };
}

/* The pixels on the left of `b`, with `a` in front of it */
INLINE vec
beside(vec a, vec b)
{
	return wasm_i32x4_shuffle(a, b, 3, 4, 5, 6);
}

/* Each way has its own loop, so that V8 finds registers for its values. */
#define PREDICT(x, PREDICTION) ({ \
	const vec now = load(p + 4 + (x)), above = load(p - stride + 4 + (x)), left = beside(last, now), between = beside(top, above); \
	(void) left, (void) between; \
	store(to + put + (x), rest(now, PREDICTION)); \
	last = now, top = above, all = wasm_v128_and(all, now); \
})
#define PREDICT_ROWS(PREDICTION) \
	vec all = wasm_i32x4_splat(-1); \
	size_t at = stride, put = 0; \
	int y = 0; \
	for (; y < rows; y++, at += step, put += room) \
	LOOP( \
		writes(y, at, put, all, whole(to)) \
		keeps(y >= 0 && y <= rows && at == stride + (size_t) y * step && put == (size_t) y * room) \
		lessens(rows - y) \
	) \
	{ \
		const uint32_t *const p = block + at; \
		vec last = load(p), top = load(p - stride); \
		PREDICT(0, PREDICTION); PREDICT(4, PREDICTION); PREDICT(8, PREDICTION); PREDICT(12, PREDICTION); \
	} \
	return is_opaque(all)

INLINE int
is_opaque(vec all)
{
	return wasm_i8x16_bitmask(wasm_i32x4_eq(wasm_v128_or(all, SPLAT32(0xffffff)), wasm_i32x4_splat(-1))) == 0xffff;
}

/* In promises: they write to places in rows with so much room. */
#define TILE_TO(to, rows, room) ((room) >= TILE && (room) <= 8192 && object(to, sizeof(uint32_t) * (((rows) - 1) * (size_t) (room) + TILE)))

INLINE int
predict_left(const uint32_t *block, int stride, int step, int rows, uint32_t *to, int room)
PROMISE(needs(BLOCK(block, stride, step, rows)) needs(TILE_TO(to, rows, room)) writes(whole(to)) gives(returned == 0 || returned == 1))
{
	PREDICT_ROWS(left);
}

INLINE int
predict_above(const uint32_t *block, int stride, int step, int rows, uint32_t *to, int room)
PROMISE(needs(BLOCK(block, stride, step, rows)) needs(TILE_TO(to, rows, room)) writes(whole(to)) gives(returned == 0 || returned == 1))
{
	PREDICT_ROWS(above);
}

INLINE int
predict_average(const uint32_t *block, int stride, int step, int rows, uint32_t *to, int room)
PROMISE(needs(BLOCK(block, stride, step, rows)) needs(TILE_TO(to, rows, room)) writes(whole(to)) gives(returned == 0 || returned == 1))
{
	PREDICT_ROWS(average(left, above));
}

INLINE int
predict_nearer(const uint32_t *block, int stride, int step, int rows, uint32_t *to, int room)
PROMISE(needs(BLOCK(block, stride, step, rows)) needs(TILE_TO(to, rows, room)) writes(whole(to)) gives(returned == 0 || returned == 1))
{
	PREDICT_ROWS(nearer(left, above, between));
}

INLINE int
predict_gradient(const uint32_t *block, int stride, int step, int rows, uint32_t *to, int room)
PROMISE(needs(BLOCK(block, stride, step, rows)) needs(TILE_TO(to, rows, room)) writes(whole(to)) gives(returned == 0 || returned == 1))
{
	PREDICT_ROWS(gradient(left, above, between));
}

INLINE int
predict_half(const uint32_t *block, int stride, int step, int rows, uint32_t *to, int room)
PROMISE(needs(BLOCK(block, stride, step, rows)) needs(TILE_TO(to, rows, room)) writes(whole(to)) gives(returned == 0 || returned == 1))
{
	PREDICT_ROWS(half_gradient(average(left, above), between));
}

/* What is left of the rows of a tile, or of some of them. The result is their
 * alpha: whether all of them are opaque. */
STEP int
predict_tile(int mode, const uint32_t *block, int stride, int step, int rows, uint32_t *to, int room)
PROMISE(
	needs(BLOCK(block, stride, step, rows))
	needs(TILE_TO(to, rows, room))
	writes(whole(to))
	gives(returned == 0 || returned == 1)
)
{
	switch (mode) {
	case 0: return predict_left(block, stride, step, rows, to, room);
	case 1: return predict_above(block, stride, step, rows, to, room);
	case 2: return predict_average(block, stride, step, rows, to, room);
	case 3: return predict_nearer(block, stride, step, rows, to, room);
	case 4: return predict_gradient(block, stride, step, rows, to, room);
	default: return predict_half(block, stride, step, rows, to, room);
	}
}

/* What is left of red also depends on what is left of green, and blue on both.
 * Such a part is a 32nd of the product with a factor. */
INLINE vec
less_related(vec v, Tile t)
{
	const vec by_green = wasm_i32x4_splat((uint32_t) (uint16_t) t.green_red << 16 | (uint16_t) t.green_blue), by_red = wasm_i32x4_splat((uint16_t) t.red_blue);
	const vec green = wasm_i16x8_shr(wasm_i8x16_shuffle(v, v, 0, 1, 0, 1, 4, 5, 4, 5, 8, 9, 8, 9, 12, 13, 12, 13), 8);
	const vec red = wasm_i16x8_shr(wasm_i8x16_shuffle(v, v, 1, 2, 0, 0, 5, 6, 0, 0, 9, 10, 0, 0, 13, 14, 0, 0), 8);
	const vec parts = wasm_i16x8_add(wasm_i16x8_shr(wasm_i16x8_mul(green, by_green), 5), wasm_i16x8_shr(wasm_i16x8_mul(red, by_red), 5));
	return wasm_i8x16_sub(v, wasm_v128_and(parts, SPLAT16(255)));
}

/* The same for a tile. The rows have this distance. */
static void
relate_tile(uint32_t *to, int rows, int cols, int distance, Tile t)
PROMISE(
	needs(rows >= 1 && rows <= TILE && cols >= 1 && cols <= TILE && distance >= cols && distance <= 8192)
	needs(object(to, sizeof(uint32_t) * ((rows - 1) * (size_t) distance + cols)))
	writes(whole(to))
)
{
	size_t at = 0;
	for (int y = 0; y < rows; y++, at += distance)
	LOOP(
		writes(y, at, whole(to))
		keeps(y >= 0 && y <= rows && at == (size_t) y * distance)
		lessens(rows - y)
	)
	{
		int x = 0;
		for (; x + 4 <= cols; x += 4)
		COUNTS(x, cols, whole(to))
			store(to + at + x, less_related(load(to + at + x), t));
		for (; x < cols; x++)
		COUNTS(x, cols, whole(to))
			to[at + x] = wasm_i32x4_extract_lane(less_related(wasm_v128_load32_splat(to + at + x), t), 0);
	}
}

/* A factor in steps of 8, so that there are few of them. It isn't a number if
 * its divisor is 0, which never happens. */
INLINE int8_t
factor_of(double x)
{
	const double steps = x * 4;
	return 8 * ((int) ((steps > -12 ? steps < 12 ? steps : 12 : -12) + 12.5) - 12);
}

/* Choose the factors that leave the least of red and blue, by least squares
 * over the pixels without large differences. If hardly anything is left of
 * green or red, their factors stay small. */
STEP void
relate_colors(const uint32_t *p, int rows, Tile *t)
PROMISE(
	needs(rows >= 1 && rows <= TILE && object(p, sizeof(uint32_t) * (TILE * TILE)) && object(t, sizeof(Tile)))
	writes(t->green_red, t->green_blue, t->red_blue)
)
{
	enum { LARGE = 32, LITTLE = 400 };
	vec green2 = wasm_i32x4_splat(0), red2 = green2, green_red = green2, green_blue = green2, red_blue = green2;
	const int n = rows * TILE;
	for (int i = 0; i < n; i += 4)
	LOOP(
		writes(i, green2, red2, green_red, green_blue, red_blue)
		keeps(i >= 0 && i <= n && i % 4 == 0)
		lessens(n - i)
	)
	{
		const vec all = load(p + i), large = wasm_u8x16_gt(wasm_i8x16_abs(all), SPLAT8(LARGE));
		const vec v = wasm_v128_and(all, wasm_i32x4_eq(wasm_v128_and(large, SPLAT32(0xffffff)), wasm_i32x4_splat(0)));
		const vec green = wasm_i32x4_shr(wasm_i32x4_shl(v, 16), 24), red = wasm_i32x4_shr(wasm_i32x4_shl(v, 8), 24), blue = wasm_i32x4_shr(wasm_i32x4_shl(v, 24), 24);
		green2 = wasm_i32x4_add(green2, wasm_i32x4_mul(green, green));
		red2 = wasm_i32x4_add(red2, wasm_i32x4_mul(red, red));
		green_red = wasm_i32x4_add(green_red, wasm_i32x4_mul(green, red));
		green_blue = wasm_i32x4_add(green_blue, wasm_i32x4_mul(green, blue));
		red_blue = wasm_i32x4_add(red_blue, wasm_i32x4_mul(red, blue));
	}
#define SUM(x) ({ const vec y_ = wasm_i32x4_add(x, swap_halves(x)); (double) wasm_i32x4_extract_lane(y_, 0) + wasm_i32x4_extract_lane(y_, 1); })
	const double gg = SUM(green2) + LITTLE, rr = SUM(red2) + LITTLE, gr = SUM(green_red), gb = SUM(green_blue), rb = SUM(red_blue), divisor = gg * rr - gr * gr;
#undef SUM
	t->green_red = factor_of(gr / gg);
	t->green_blue = factor_of((gb * rr - rb * gr) / divisor);
	t->red_blue = factor_of((rb * gg - gb * gr) / divisor);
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
	return (unsigned) wasm_i32x4_extract_lane(x, 0) + wasm_i32x4_extract_lane(x, 1);
}

/* Choose the prediction for a tile from some rows of its pixels, which also
 * go into `all`. */
INLINE void
survey_tile(const uint32_t *block, int stride, int rows, int step, Tile *tile, vec *all)
PROMISE(
	needs(rows < 1 || BLOCK(block, stride, stride, rows))
	needs(rows <= TILE && step >= 1 && step <= 5 && stride >= 1 && stride <= 8192 && object(tile, sizeof(Tile)) && object(all, sizeof(vec)))
	writes(*tile, *all)
)
{
	vec a = wasm_i32x4_splat(0), b = a, c = a, d = a, e = a, f = a, equal = a, seen = *all;
	unsigned n = 0;
	size_t at = stride;
	for (int y = 0; y < rows; y += step, at += (size_t) step * stride, n++)
	LOOP(
		writes(y, at, n, a, b, c, d, e, f, equal, seen)
		keeps(y >= 0 && y < TILE + 5 && n <= (unsigned) y && at == stride + (size_t) y * stride)
		lessens(TILE + 5 - y)
	)
	{
		const uint32_t *const p = block + at, *const up = p - stride;
		vec last = load(p), top = load(up);
#define SURVEY(x) ({ \
		const vec now = load(p + 4 + (x)), above = load(up + 4 + (x)), left = beside(last, now), between = beside(top, above); \
		const vec both = average(left, above); \
		last = now, top = above, seen = wasm_v128_and(seen, now); \
		a = wasm_i16x8_add(a, limited(rest(now, left))); \
		b = wasm_i16x8_add(b, limited(rest(now, above))); \
		c = wasm_i16x8_add(c, limited(rest(now, both))); \
		d = wasm_i16x8_add(d, limited(rest(now, nearer(left, above, between)))); \
		e = wasm_i16x8_add(e, limited(rest(now, gradient(left, above, between)))); \
		f = wasm_i16x8_add(f, limited(rest(now, half_gradient(both, between)))); \
		equal = wasm_i32x4_sub(equal, wasm_v128_or(wasm_i32x4_eq(now, left), wasm_i32x4_eq(now, above))); \
	})
		SURVEY(0); SURVEY(4); SURVEY(8); SURVEY(12);
#undef SURVEY
	}
	unsigned least = sum16(f);
	int mode = 5;
#define COMPARE(number, sums) ({ const unsigned sum = sum16(sums); mode = sum < least ? number : mode; least = sum < least ? sum : least; })
	COMPARE(4, e); COMPARE(3, d); COMPARE(2, c); COMPARE(1, b); COMPARE(0, a);
#undef COMPARE
	equal = wasm_i32x4_add(equal, swap_halves(equal));
	const unsigned same = (unsigned) wasm_i32x4_extract_lane(equal, 0) + wasm_i32x4_extract_lane(equal, 1);
	*tile = (Tile) { .energy = n ? least * 4 / n : 0, .flat = n ? same * 4 / n : 0, .mode = mode };
	*all = seen;
}

/* The same for a row of tiles, which begins with this one */
STEP void
survey_row(Photo *s, int ty, int first)
PROMISE(
	PHOTO(s)
	needs(ty >= 0 && ty < s->down && first >= 0 && first <= s->all - s->across)
	writes(s->opaque, whole(s->tiles))
	gives(s->opaque == 0 || s->opaque == 1 || before(s->opaque) != 1)
)
{
	uint32_t copy[VIEW_SIZE];
	vec all = wasm_i32x4_splat(-1);
	for (int tx = 0; tx < s->across; tx++)
	COUNTS(tx, s->across, all, whole(copy), whole(s->tiles))
	{
		const View v = view(s, tx, ty, copy);
		survey_tile(v.block, v.stride, v.rows, s->careful ? 2 : 5, s->tiles + first + tx, &all);
	}
	s->opaque &= is_opaque(all);
}

/* Every fourth row of tiles belongs to the first part, if there are many. */
INLINE int is_first(const Photo *s, int ty) { return s->down <= 2 * SAMPLE || ty % SAMPLE == SAMPLE / 2; }

/* All tiles are within s->all, but a proof can't know this. So loops over rows
 * of them have one more condition. */
#define ROWS_OF_TILES(ty, first) (ty) < s->down && (first) <= s->all - s->across

static void
survey(Photo *s, int part)
PROMISE(
	PHOTO(s)
	writes(s->opaque, whole(s->tiles))
)
{
	for (int ty = 0, first = 0; ROWS_OF_TILES(ty, first); ty++, first += s->across)
	LOOP(
		writes(ty, first, s->opaque, whole(s->tiles))
		keeps(ty >= 0 && ty <= s->down && first >= 0 && first <= s->all)
		lessens(s->down - ty)
	)
		if (is_first(s, ty) == part)
			survey_row(s, ty, first);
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
PROMISE(
	needs(object(s, sizeof(Photo)) && s->all >= 1 && s->all <= MOST_TILES)
	needs(object(s->tiles, sizeof(Tile) * s->all))
	writes(s->calm, s->count, whole(s->tiles))
	gives(GROUPS(s))
)
{
	uint32_t uses[KEYS] = { 0 };
	uint8_t group[KEYS];
	Tile *const t = s->tiles;
	const unsigned tiles = s->all;
	unsigned calm = 0;
	for (unsigned i = 0; i < tiles; i++)
	LOOP(writes(i, calm, whole(s->tiles)) keeps(i <= tiles && calm <= i) lessens(tiles - i))
	{
		t[i].group = t[i].flat < 24;
		calm += !t[i].group;
	}
	const int some = calm * 16 > tiles;
	if (!some)
		calm = 0;
	for (unsigned i = 0; i < tiles; i++)
	COUNTS(i, tiles, whole(uses))
		if (!some || t[i].group)
			uses[key_of(t[i].energy)]++;
	const unsigned noisy = tiles - calm, most = noisy < GROUP * NOISY ? noisy / GROUP + 1 : NOISY;
	unsigned n = 0, sum = 0, done = 0;
	for (unsigned i = 0; i < KEYS; i++)
	LOOP(writes(i, n, sum, done, whole(group)) keeps(i <= KEYS && n < most) lessens(KEYS - i))
	{
		/* The next group begins when this one has its share. */
		if (sum > done && (sum - done) * (most - n) >= noisy - done && n < most - 1) {
			n++;
			done = sum;
		}
		group[i] = some + n;
		sum += uses[i];
	}
	for (unsigned i = 0; i < tiles; i++)
	COUNTS(i, tiles, whole(s->tiles))
		t[i].group = !some || t[i].group ? group[key_of(t[i].energy)] : 0;
	s->calm = some;
	s->count = some + (noisy ? n + 1 : 0);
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

typedef uint32_t Uses[4][GREENS];    /* green, red, blue and alpha */

/* A group: entries for its values. Those with small numbers have joint ones,
 * which end with an alpha of zero. */
typedef struct {
	uint64_t green[LITERALS], red[LITERALS], blue[LITERALS], alpha[LITERALS];
	uint64_t pair[32 * 32];        /* red and blue from -16 to 15 */
	uint64_t all[TABLE];           /* the same from -8 to 7, and green from -16 to 15 */
	Uses uses;
	int transparent;
	int joined;                    /* are there joint entries? */
	int small;                     /* also those for all values? */
} Noisy;
_Static_assert(32 * 16 * 16 < TABLE, "");

STEP void
fill_tables(Noisy *t)
PROMISE(
	needs(object(t, sizeof(Noisy)))
	writes(whole(t))
	gives(t->transparent == before(t->transparent))
)
{
	const uint64_t opaque = t->alpha[0];
	/* Three codes have at most 45 bits. */
	t->joined = (opaque & 63) <= MOST_BITS - 45;
	if (!t->joined)
		return;
	uint64_t last[LITERALS];
	for (int i = 0; i < LITERALS; i++)
	COUNTS(i, LITERALS, whole(last))
		last[i] = join(t->blue[i], opaque);
	for (int r = 0; r < 32; r++)
	COUNTS(r, 32, bytes(t->pair, sizeof(t->pair)))
		for (int b = 0; b < 32; b++)
		COUNTS(b, 32, bytes(t->pair, sizeof(t->pair)))
			t->pair[r * 32 + b] = join(t->red[(r - 16) & 255], last[(b - 16) & 255]);
	if (!t->small)
		return;
	for (int g = 0; g < 32; g++)
	COUNTS(g, 32, bytes(t->all, sizeof(t->all)))
		for (int r = 0; r < 16; r++)
		COUNTS(r, 16, bytes(t->all, sizeof(t->all)))
		{
			uint64_t *const to = t->all + (g * 16 + r) * 16;
			const uint64_t green = t->green[(g - 16) & 255], *const pair = t->pair + (r + 8) * 32 + 8;
			for (int b = 0; b < 16; b++)
			COUNTS(b, 16, bytes(t->all, sizeof(t->all)))
				to[b] = join(green, pair[b]);
		}
}

/* The same for two pixels. Each has the offset of its pair, then that of its
 * green. */
#define TWO(k) ({ \
	const uint64_t k_ = (k), a_ = at_offset(t->pair, k_ & 0x1ff8), b_ = at_offset(t->green, k_ >> 16 & 0x7f8), c_ = at_offset(t->pair, k_ >> 32 & 0x1ff8), d_ = at_offset(t->green, k_ >> 48 & 0x7f8); \
	const uint64_t sum_ = LENGTHS(a_ + b_ + c_ + d_); \
	if (__builtin_expect(sum_ <= MOST_BITS, 1)) { \
		ENTRY_CHECK(b_, used); ENTRY_CHECK(a_, used + WIDTH_OF(b_)); ENTRY_CHECK(d_, used + WIDTH_OF(a_ + b_)); ENTRY_CHECK(c_, used + WIDTH_OF(a_ + b_ + d_)); \
		bits = down(down(down(down(bits, b_) | b_, a_) | a_, d_) | d_, c_) | c_; \
		used += sum_; \
		FLUSH(); \
	} \
	else { \
		APPEND(b_); APPEND(a_); FLUSH(); APPEND(d_); APPEND(c_); FLUSH(); \
	} \
})

INLINE int
none(vec x)
{
	return !wasm_v128_any_true(x);
}

/* In promises: room for n pixels. Each entry can have 63 bits there. */
#define NOISY_ROOM(n) (32 * (size_t) (n) + 16)

/* Write the pixels from x on, four at a time, as long as there are joint entries
 * for them. The result is the next one. */
INLINE int
write_joined(Top *to, const Noisy *t, const uint32_t *p, int x, int stop)
PROMISE(
	needs(x >= 0 && x <= stop && stop <= 8192 && TOP(to, NOISY_ROOM(stop - x)))
	needs(object(t, sizeof(Noisy)) && object(p, sizeof(uint32_t) * stop))
	writes(*to, whole(to->out))
	gives(returned >= x && returned <= stop && MOVED(to, 32 * (size_t) (returned - x)))
)
{
	uint8_t *out = to->out;
	uint64_t bits = to->bits, used = to->used;
	const int from = x, small = t->small;
	(void) from;               /* It is only for the proof. */
	if (!t->joined)
		return x;
	for (; x + 4 <= stop; x += 4)
	LOOP(
		writes(x, out, bits, used, whole(to->out))
		keeps(x >= from && x <= stop && used <= 7 && together(out, to->out) && moved(out, to->out) <= 32 * (size_t) (x - from))
		lessens(stop - x)
	)
	{
		remember(out, to->out);
		const vec now = load(p + x);
		if (small) {
			const vec k = wasm_i8x16_add(now, SPLAT32(0x081008));
			if (__builtin_expect(none(wasm_v128_and(k, SPLAT32(0xfff0e0f0))), 1)) {
				const vec offsets = wasm_i32x4_dot_i16x8(k, PAIR16(8, 128));
				FOUR(t->all, wasm_i64x2_extract_lane(wasm_u16x8_narrow_i32x4(offsets, offsets), 0));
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
	*to = (Top) { out, bits, used };
	return x;
}

INLINE void
write_single(Top *to, const Noisy *t, uint32_t value)
PROMISE(
	needs(TOP(to, NOISY_ROOM(1)) && object(t, sizeof(Noisy)))
	writes(*to, whole(to->out))
	gives(MOVED(to, 32))
)
{
	uint8_t *out = to->out;
	uint64_t bits = to->bits, used = to->used;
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
	*to = (Top) { out, bits, used };
}

/* Write the pixels from x to end of a row, whose groups begin with number
 * `first`. */
STEP void
write_noisy(Top *to, const Noisy *tables, int count, int first, const Tile *tiles, const uint32_t *p, int x, int end)
PROMISE(
	needs(x >= 0 && x <= end && end >= 1 && end <= 8192 && count >= 1 && count <= NOISY && (first == 0 || first == 1))
	needs(TOP(to, NOISY_ROOM(end - x)) && object(tables, sizeof(Noisy) * count))
	needs(object(tiles, sizeof(Tile) * ((end - 1) / TILE + 1)) && object(p, sizeof(uint32_t) * end))
	writes(*to, whole(to->out))
	gives(MOVED(to, NOISY_ROOM(end - x) - 8))
)
{
	Top now = *to;
	const int from = x;
	(void) from;               /* It is only for the proof. */
#define WRITTEN(limit) LOOP( \
		writes(x, now, whole(to->out)) \
		keeps(x >= from && x <= (limit) && now.used <= 7 && together(now.out, to->out) && moved(now.out, to->out) <= 32 * (size_t) (x - from)) \
		lessens((limit) - x) \
	)
	while (x < end)
	WRITTEN(end)
	{
		const unsigned group = tiles[x >> TILE_BITS].group - first;
		const Noisy *const t = tables + (group < (unsigned) count ? group : 0);
		const int border = (x | (TILE - 1)) + 1, stop = border < end ? border : end;
		remember(now.out, to->out);
		x = write_joined(&now, t, p, x, stop);
		/* One by one: a large value, or the edge of the picture */
		for (const int few = x + 4 < stop ? x + 4 : stop; x < few; x++)
		WRITTEN(few)
		{
			remember(now.out, to->out);
			write_single(&now, t, p[x]);
		}
	}
#undef WRITTEN
	*to = now;
}

STEP void
count_tile(const uint32_t *p, int n, int transparent, uint32_t (*uses)[GREENS])
PROMISE(
	needs(object(p, sizeof(uint32_t) * n) && n >= 0 && n <= TILE * TILE && object(uses, sizeof(Uses)))
	writes(bytes(uses, sizeof(Uses)))
)
{
	for (int i = 0; i < n; i++)
	COUNTS(i, n, bytes(uses, sizeof(Uses)))
	{
		const uint32_t value = p[i];
		uses[0][value >> 8 & 255]++;
		uses[1][value >> 16 & 255]++;
		uses[2][value & 255]++;
	}
	if (!transparent)
		uses[3][0] += n;
	for (int i = 0; transparent && i < n; i++)
	COUNTS(i, n, bytes(uses, sizeof(Uses)))
		uses[3][p[i] >> 24]++;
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

/* In promises: the room for an image with a value of up to 15 bits for each
 * tile, and what its writer needs behind it */
#define IMAGE_ROOM(n) (2 * CODE_ROOM + 32 + 2 * (size_t) (n))

INLINE unsigned
value_of(Tile tile, int groups)
{
	/* The ways to predict have these numbers in the format. */
	static const uint8_t mode_numbers[8] = { 1, 2, 7, 11, 12, 13 };
	return groups ? tile.group : mode_numbers[tile.mode % 8];
}

/* An image with the group of each tile, or the way to predict it */
static void
write_image(Bits *b, const Tile *tiles, int n, int groups)
PROMISE(
	needs(n >= 1 && n <= MOST_TILES && BITS(b, IMAGE_ROOM(n)) && object(tiles, sizeof(Tile) * n))
	writes(*b, whole(b->out))
	gives(WROTE(b, IMAGE_ROOM(n) - 8))
)
{
	uint32_t uses[GREENS] = { 0 }, codes[SYMBOLS] = { 0 };
	put(b, 0, 1);              /* no cache */
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(uses))
		uses[value_of(tiles[i], groups)]++;
	spill(b);
	write_token_code(b, uses, GREENS, codes);
	put_zeros(b);
	PUT_ZERO(b);
	spill(b);
	Bits t = *b;
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, t, whole(b->out))
		keeps(i >= 0 && i <= n && t.used <= 7 && GOT(t, b->out, 7 + 15 * (unsigned) i))
		lessens(n - i)
	)
	{
		const uint32_t code = code_at(codes, value_of(tiles[i], groups), SYMBOLS, 15);
		remember(t.out, b->out);
		put(&t, code & 0xffff, code >> 16 & 15);
		spill(&t);
	}
	*b = t;
}

#define FACTORS_ROOM(n) (3 * CODE_ROOM + 32 + 6 * (size_t) (n))

/* An image with the factors between the colors of each tile */
static void
write_factors(Bits *b, const Tile *tiles, int n)
PROMISE(
	needs(n >= 1 && n <= MOST_TILES && BITS(b, FACTORS_ROOM(n)) && object(tiles, sizeof(Tile) * n))
	writes(*b, whole(b->out))
	gives(WROTE(b, FACTORS_ROOM(n) - 8))
)
{
	uint32_t uses[3][GREENS] = { { 0 } }, codes[3][SYMBOLS] = { { 0 } };
	put(b, 0, 1);              /* no cache */
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(uses))
	{
		uses[0][(uint8_t) tiles[i].green_blue]++;
		uses[1][(uint8_t) tiles[i].red_blue]++;
		uses[2][(uint8_t) tiles[i].green_red]++;
	}
	spill(b);
	write_token_code(b, uses[0], GREENS, codes[0]);
	write_byte_code(b, uses[1], codes[1]);
	write_byte_code(b, uses[2], codes[2]);
	PUT_ZERO(b);
	PUT_ZERO(b);
	spill(b);
	Bits t = *b;
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, t, whole(b->out))
		keeps(i >= 0 && i <= n && t.used <= 7 && GOT(t, b->out, 7 + 45 * (unsigned) i))
		lessens(n - i)
	)
	{
		const uint32_t blue = code_at(codes[0], (uint8_t) tiles[i].green_blue, SYMBOLS, 15);
		const uint32_t red = code_at(codes[1], (uint8_t) tiles[i].red_blue, LITERALS, 15), green = code_at(codes[2], (uint8_t) tiles[i].green_red, LITERALS, 15);
		remember(t.out, b->out);
		put(&t, blue & 0xffff, blue >> 16 & 15);
		put(&t, red & 0xffff, red >> 16 & 15);
		put(&t, green & 0xffff, green >> 16 & 15);
		spill(&t);
	}
	*b = t;
}

/* The entries for the first codes of a table */
INLINE void
fill_entries(const uint32_t *codes, int n, uint64_t *entries)
PROMISE(
	needs(n >= 1 && n <= ALPHABET && object(codes, sizeof(*codes) * n) && object(entries, sizeof(*entries) * n))
	writes(bytes(entries, sizeof(*entries) * n))
)
{
	for (int i = 0; i < n; i++)
	COUNTS(i, n, bytes(entries, sizeof(*entries) * n))
		entries[i] = entry(codes[i]);
}

/* Write a code of bytes, or for green, and fill its entries. The result is the
 * number of bits for all uses. */
INLINE size_t
write_any_values(Bits *b, uint32_t *uses, int size, uint64_t *entries)
{
	uint32_t codes[SYMBOLS] = { 0 };
	size_t bits;
	if (size == LITERALS)
		bits = write_byte_code(b, uses, codes);
	else
		bits = write_token_code(b, uses, size, codes);
	fill_entries(codes, LITERALS, entries);
	return bits;
}

static size_t
write_values(Bits *b, uint32_t *uses, uint64_t *entries)
PROMISE(
	needs(BITS(b, CODE_ROOM) && object(uses, sizeof(*uses) * LITERALS) && object(entries, sizeof(*entries) * LITERALS))
	writes(*b, whole(b->out), bytes(uses, sizeof(*uses) * LITERALS), bytes(entries, sizeof(*entries) * LITERALS))
	gives(WROTE(b, CODE_ROOM - 8))
)
{
	return write_any_values(b, uses, LITERALS, entries);
}

static size_t
write_greens(Bits *b, uint32_t *uses, uint64_t *entries)
PROMISE(
	needs(BITS(b, CODE_ROOM) && object(uses, sizeof(*uses) * GREENS) && object(entries, sizeof(*entries) * LITERALS))
	writes(*b, whole(b->out), bytes(uses, sizeof(*uses) * GREENS), bytes(entries, sizeof(*entries) * LITERALS))
	gives(WROTE(b, CODE_ROOM - 8))
)
{
	return write_any_values(b, uses, GREENS, entries);
}

/* The same for the distances */
static size_t
write_distances(Bits *b, const uint32_t *uses, uint64_t *entries)
PROMISE(
	needs(BITS(b, CODE_ROOM))
	needs(object(uses, sizeof(*uses) * DISTANCES) && object(entries, sizeof(*entries) * DISTANCES))
	writes(*b, whole(b->out), bytes(entries, sizeof(*entries) * DISTANCES))
	gives(WROTE(b, CODE_ROOM - 8))
)
{
	uint32_t codes[SYMBOLS] = { 0 };
	const size_t bits = write_token_code(b, uses, DISTANCES, codes);
	fill_entries(codes, DISTANCES, entries);
	return bits;
}

/* The same for the code with a color cache */
static size_t
write_wide_entries(Bits *b, const uint32_t *uses, int size, uint64_t *entries)
PROMISE(
	needs(BITS(b, WIDE_CODE_ROOM) && size > GREENS && size <= ALPHABET && size % 4 == 0)
	needs(object(uses, sizeof(*uses) * ALPHABET) && object(entries, sizeof(*entries) * ALPHABET))
	writes(*b, whole(b->out), bytes(entries, sizeof(*entries) * ALPHABET))
	gives(WROTE(b, WIDE_CODE_ROOM - 8))
)
{
	uint32_t codes[WIDE_SYMBOLS] = { 0 };
	const size_t bits = write_wide_code(b, uses, size, codes);
	fill_entries(codes, ALPHABET, entries);
	return bits;
}

#define ITEM_CODES (WIDE_CODE_ROOM + 4 * CODE_ROOM)
/* In front of the items of a drawing with this many tiles, and of indices */
#define DRAWING_HEAD(tiles) (HEAD_ROOM + 2 * IMAGE_ROOM(tiles) + FACTORS_ROOM(tiles) + SEVERAL * ITEM_CODES)
#define INDEX_CODES (2 * CODE_ROOM)
#define INDEX_HEAD (HEAD_ROOM + INDEX_CODES)
#define DIRECT_HEAD (HEAD_ROOM + 5 * CODE_ROOM)    /* the same without a table, */
#define GROUPS_HEAD(tiles) (HEAD_ROOM + IMAGE_ROOM(tiles) + SEVERAL * INDEX_CODES)    /* and behind the table with groups */

/* The entries for bits without a code. The result is how many there are. */
INLINE size_t
fill_raw(const uint32_t *uses, uint64_t *table)
PROMISE(
	needs(object(uses, sizeof(*uses) * COUNTS_ALL) && object(table, sizeof(*table) * TABLE))
	writes(whole(table))
)
{
	size_t bits = 0;
	for (unsigned x = 1; x < RAWS; x++)
	COUNTS(x, RAWS, bits, whole(table))
	{
		const unsigned n = 31 - __builtin_clz(x);
		table[RAW + x] = entry(n << 16 | (x - (1u << n)));
		bits += (size_t) uses[RAW + x] * n;
	}
	return bits;
}

/* Write the codes for the items, and fill their table. The result is the number
 * of all their bits. */
static size_t
write_item_codes(Bits *b, uint32_t *uses, int cache_bits, uint64_t *table)
PROMISE(
	needs(BITS(b, ITEM_CODES) && cache_bits >= 7 && cache_bits <= CACHE_BITS)
	needs(object(uses, sizeof(*uses) * COUNTS_ALL) && object(table, sizeof(*table) * TABLE))
	writes(*b, whole(b->out), bytes(uses, sizeof(*uses) * COUNTS_ALL), whole(table))
	gives(WROTE(b, ITEM_CODES - 8))
)
{
	size_t bits = write_wide_entries(b, uses, GREENS + (1 << cache_bits), table);
	bits += write_values(b, uses + REDS, table + REDS);
	bits += write_values(b, uses + BLUES, table + BLUES);
	bits += write_values(b, uses + ALPHAS, table + ALPHAS);
	bits += write_distances(b, uses + FARS, table + FARS);
	return bits + fill_raw(uses, table);
}

#define NOISY_CODES (4 * CODE_ROOM + 16)

/* Write the codes for a noisy group. The result is the number of bits for its uses. */
static size_t
write_noisy_codes(Bits *b, Noisy *t, int transparent)
PROMISE(
	needs(BITS(b, NOISY_CODES) && object(t, sizeof(Noisy)))
	writes(*b, whole(b->out), whole(t))
	gives(WROTE(b, NOISY_CODES - 8))
)
{
	size_t bits = write_greens(b, t->uses[0], t->green);
	bits += write_values(b, t->uses[1], t->red);
	bits += write_values(b, t->uses[2], t->blue);
	bits += write_values(b, t->uses[3], t->alpha);
	PUT_ZERO(b);               /* no distances */
	spill(b);
	t->transparent = transparent;
	return bits;
}

/* ---- Drawings ---- */

/* How many pixels from i equal those from j, which is before it: up to most.
 * It reads up to three pixels more.
 * Meaning: values */
INLINE unsigned
equal_pixels(const uint32_t *p, size_t i, size_t j, unsigned most)
PROMISE(
	needs(object(p, sizeof(uint32_t) * (i + most + 3)) && j < i && i < VP8L_AREA + LENGTH_MAX && most >= 1 && most <= LENGTH_MAX)
	writes()
	gives(returned <= most)
	COPIES_MEANS(gives(IS_COPY(p, i, returned, i - j) && (!returned || p[i + returned - 1] == p[j + returned - 1])))
)
{
	unsigned n = 0;
	for (;;)
	LOOP(
		writes(n)
		keeps(n % 4 == 0 && n < most)
		COPIES_MEANS(keeps(IS_COPY(p, i, n, i - j) && (!n || p[i + n - 1] == p[j + n - 1])))
		lessens(most - n)
	)
	{
		const unsigned other = wasm_i32x4_bitmask(wasm_i32x4_ne(load(p + i + n), load(p + j + n)));
		if (other) {
			n += __builtin_ctz(other);
			break;
		}
		n += 4;
		if (n >= most)
			break;
	}
	return n < most ? n : most;
}

typedef struct {
	unsigned length, distance;
	int gain;                  /* the bits that it saves */
} Copy;

/* In promises */
#define COPY(c, w) ((c).length <= LENGTH_MAX && ((c).gain <= 0 || (c).length >= LEAST_COPY) && (c).gain <= 6 * LENGTH_MAX && \
	(c).distance >= 1 && ((c).distance == (w) || (c).distance <= FAR))

/* And if it saves something, it is right for the pixels from i on. */
#define COPY_RIGHT(p, i, n, c) ((c).gain <= 0 || ((c).length <= (n) - (i) && IS_COPY(p, i, (c).length, (c).distance)))

/* A pixel takes about six bits, and a length these. */
INLINE int
gain_of(unsigned length, int distance_bits)
{
	return 6 * (int) length - 5 - (32 - __builtin_clz(length)) / 2 - distance_bits;
}

/* A number for four pixels */
INLINE unsigned
number_of(vec x, int bits)
{
	return ((uint64_t) wasm_i64x2_extract_lane(x, 0) * 0x9e3779b97f4a7c15u + (uint64_t) wasm_i64x2_extract_lane(x, 1) * 0xc2b2ae3d27d4eb4fu) >> (64 - bits);
}

/* The same for LONG values, which belong together: in a drawing, the last
 * place with the same four is often not the one that goes on for long. */
enum { LONG = 16, LONG_BITS = 12 };
INLINE unsigned
long_number(const uint32_t *p)
PROMISE(
	needs(object(p, sizeof(uint32_t) * LONG))
	writes()
	gives(returned >> LONG_BITS == 0)
)
{
	const vec odd = wasm_i32x4_splat(0x01000193);
	const vec a = wasm_i32x4_add(wasm_i32x4_mul(load(p), odd), load(p + 4)), b = wasm_i32x4_add(wasm_i32x4_mul(a, odd), load(p + 8));
	return number_of(wasm_i32x4_add(wasm_i32x4_mul(b, odd), load(p + 12)), LONG_BITS);
}

/* How far away is the last place with this number, if it began with the same
 * four pixels? 0 if there is none. Proof: any-loads
 * Meaning: values */
INLINE uint32_t
look_up(const uint32_t *values, uint32_t *places, unsigned key, size_t at, size_t n)
PROMISE(
	needs(HAS_VALUES(values, n) && at < n && key < 1 << 16 && object(places, sizeof(uint32_t) * (key + 1)))
	writes(places[key])
	gives(returned <= FAR && returned <= at)
	COPIES_MEANS(gives(!returned || (at + 4 <= n && IS_COPY(values, at, 4, returned))))
)
{
	/* The first pixel is also what a place says that never had one. */
	const uint32_t last = any_at(&places[key]), place = last < at ? last : at, distance = at - place;
	places[key] = at;
	const unsigned same = wasm_i32x4_all_true(wasm_i32x4_eq(load(values + at), load(values + place))) & (distance - 1 < FAR) & (at + 4 <= n);
	return same ? distance : 0;
}

/* Several indices share a value, so slanted lines and curves repeat a bit
 * farther or nearer than in the rows above. These distances have short codes.
 * In shorter rows, the pixels there are the same ones. */
enum { SLANTED = 16 };
static const int8_t near_moves[7] = { 2, 1, -1, -2, 1, 0, -1 };
static const uint8_t near_codes[7] = { 9, 3, 4, 10, 7, 5, 8 };
INLINE unsigned near_distance(int k, unsigned w) { return (k < 4 ? w : 2 * w) + near_moves[k]; }

/* Which of these places have the same two values? A bit for each */
INLINE unsigned
find_near(const uint32_t *values, size_t i, unsigned w)
PROMISE(
	needs(w > SLANTED && w <= 8192 && i > 2 * w + 2 && i < VP8L_AREA && object(values, sizeof(uint32_t) * (i + 4)))
	writes()
	gives(returned >> 7 == 0)
)
{
	const uint32_t *const p = values + i, *const above = p - w, *const second = above - w;
	const vec a = wasm_v128_load32_splat(p), b = wasm_v128_load32_splat(p + 1);
	const unsigned one = wasm_i32x4_bitmask(wasm_v128_and(wasm_i32x4_eq(a, load(above - 2)), wasm_i32x4_eq(b, load(above - 1))));
	const unsigned two = wasm_i32x4_bitmask(wasm_v128_and(wasm_i32x4_eq(a, load(second - 1)), wasm_i32x4_eq(b, load(second))));
	return (one & 3) | (one >> 1 & 4) | (unsigned) ((above[2] == p[0]) & (above[3] == p[1])) << 3 | (two & 7) << 4;
}

INLINE unsigned
run_of(const uint8_t *mask, size_t i COLORS_MEANS(, size_t end))
COPIES_MEANS(PROMISE(
	needs(object(mask, MASK(i)) && i < VP8L_AREA)
	writes()
	gives(returned <= LENGTH_MAX)
	gives(RUN_SAYS(mask, i, returned, (size_t) any_pixel, any_pixel >= 0) && RUN_SAYS(mask, i, returned, end, 1))
))
{
	const unsigned n = run_at(mask, i);
	return __builtin_expect(n > 56, 0) ? long_run(mask, i COLORS_MEANS(, end)) : n;
}

/* ---- Tiles of tokens ---- */

/* The items of tokens that begin in one row of a tile. All tokens of a tile
 * get the same codes, so this tells which ones the items have. */
typedef struct {
	uint32_t end;              /* behind the last one */
	uint32_t tile;             /* and perhaps SAMPLED */
} Segment;
enum { SAMPLED = 1 << 30 };    /* This row helps to choose the codes. */

/* The row of a tile where the last token began */
typedef struct {
	uint32_t count, room;      /* of the list with the segments before */
	uint32_t w, across;        /* pixels and tiles in a row */
	uint32_t y, tile;
	size_t row, border;        /* its first pixel, and the first one behind the tile */
	int lost;                  /* are there tokens whose tile nobody knows? */
} Spot;

/* In promises */
#define LIST(p, list) ((p)->room >= 1 && (p)->room <= MOST_SEGMENTS && (p)->count <= (p)->room && (p)->w >= 1 && object(list, sizeof(Segment) * (p)->room))
#define PLACE(p, list) (object(p, sizeof(Spot)) && LIST(p, list))
#define PLACE_MOVES(p) (p)->count, (p)->y, (p)->tile, (p)->row, (p)->border, (p)->lost
enum { MOST_SEGMENTS = 8192 * (8192 / TILE) + 2 };

#ifdef COPIES_SAYS
/* Any item, and the token that begins with it, if there is one: its pixels, its number of items and one of them, and how far away the
 * pixels of a copy are, with the code for that. A new pixel has the distance 0. And does a token begin at another item, and with which pixel?
 * No statement of the program looks at any_item, any_behind and any_part except for these notes. So for each number, they are what the
 * one run of the writer gives, and each token leads to the next one. */
anything(any_behind);
static _Bool token_there, behind_there;
static size_t token_begin, token_end, behind_begin;
static uint32_t token_items, token_distance, token_code, token_word;
/* All tokens before this pixel are noted. They have so many items. */
static size_t said_begin, said_items;
/* and the pixels and the width of the picture that this is about */
static size_t said_n;
static unsigned said_w;
extern _Bool tokens_say;
#define TOKEN_NOTES token_there, behind_there, token_begin, token_end, behind_begin, token_items, token_distance, token_code, token_word, said_begin, said_items, said_n, said_w ALSO(tokens_say)
/* A number, or a place among the same items. With "=", prove.mjs would think that it could also lead to what the call gets. */
#define PUT_NUMBER(to, x) ((to) += (x) - (to))
#define TOKEN_LONG ((unsigned) (token_end - token_begin))
#define HAS_PART (any_part >= 0 && (uint32_t) any_part < token_items)
/* It is right for these values. Each pixel of a copy is behind the one that it repeats, so the first pixel tells that this is in the picture. */
#define TOKEN_RIGHT(values, n, w) (!token_there || (token_begin < token_end && token_end <= (n) && (token_distance == 0 ? \
	token_end == token_begin + 1 && token_items == 1 && (!HAS_PART || token_word == ITEM(PART_OF((values)[token_begin], 0))) : \
	token_end - token_begin <= LENGTH_MAX && token_code >= 1 && token_code <= 1 << 20 && DISTANCE_OF(token_code, w) == (int) token_distance && \
		IS_COPY(values, token_begin, token_end - token_begin, token_distance) && token_items == COPY_COUNT(TOKEN_LONG, token_code) && \
		(!HAS_PART || token_word == ITEM(COPY_ITEM(TOKEN_LONG, token_code, any_part))))))
/* and the next one begins behind it, or it is the last one so far. The first one begins with the first pixel. */
#define TOKEN_FOLLOWED ((!token_there || (token_end <= said_begin && ((size_t) any_item + token_items == said_items ? token_end == said_begin : \
	(size_t) any_behind != (size_t) any_item + token_items || (behind_there && behind_begin == token_end)))) && \
	(!behind_there || (any_behind >= 0 && (size_t) any_behind < said_items)) && (said_items ? any_item != 0 || (token_there && token_begin == 0) : said_begin == 0))
#define TOKENS_SAY(values, n, w) (said_n == (n) && said_w == (w) && CLOSED(tokens_say, TOKEN_RIGHT(values, said_n, said_w) && TOKEN_FOLLOWED))
#define SAID(begin, items) (said_begin == (begin) && said_items == (items) && (!token_there || (any_item >= 0 && token_items >= 1 && token_items <= COPY_ITEMS && (size_t) any_item + token_items <= said_items)))
/* These items, the first of which has the number `first`, have the one that is noted. */
#define WORD_KEPT(items, first) (!token_there || (size_t) any_item < (first) || !HAS_PART || (items)[(size_t) any_item - (first) + any_part] == token_word)
/* A token that is noted stays as it is. Others begin at this item or later. */
#define TOKEN_STAYS(first) (before(token_there) ? token_there && token_items == before(token_items) && token_word == before(token_word) : !token_there || (size_t) any_item >= (first))

/* There is no token yet. */
static void
begin_saying(const uint32_t *values, size_t n, unsigned w)
PROMISE(
	needs(HAS_VALUES(values, n) && w >= 1 && w <= 8192)
	writes(TOKEN_NOTES)
	gives(TOKENS_SAY(values, n, w) && SAID(0, 0) && !token_there)
)
{
	(void) values;
	token_there = behind_there = 0;
	said_n = n, said_w = w;
	said_begin = said_items = 0;
}

/* If one is noted now, it is the one that was just added. */
#define TOKEN_IS_NEW (before(token_there) || !token_there || (size_t) any_item == before(said_items))

/* A token with these items was added for the pixels from said_begin on. It is a new pixel, */
static void
say_pixel(const uint32_t *values, const Item *items, size_t n, unsigned w)
PROMISE(
	needs(HAS_VALUES(values, n) && w >= 1 && w <= 8192 && object(items, sizeof(Item)) && said_begin < n && said_items <= MOST_BUFFER)
	needs(TOKENS_SAY(values, n, w) && SAID(said_begin, said_items) && (any_part != 0 || items[0] == ITEM(PART_OF(values[said_begin], 0))))
	writes(TOKEN_NOTES)
	gives(TOKENS_SAY(values, n, w) && SAID(before(said_begin) + 1, before(said_items) + 1) && TOKEN_STAYS(before(said_items)))
	gives(TOKEN_IS_NEW && (!token_there || (size_t) any_item != before(said_items) || !HAS_PART || token_word == items[any_part]))
)
{
	if (any_behind >= 0 && (size_t) any_behind == said_items)
		behind_there = 1, behind_begin = said_begin;
	if (any_item >= 0 && (size_t) any_item == said_items) {
		token_there = 1, token_begin = said_begin, token_end = said_begin + 1, token_items = 1, token_distance = 0, token_code = 0;
		token_word = items[0];
	}
	said_begin++, said_items++;
}

/* or a copy. */
static void
say_copy(const uint32_t *values, const Item *items, size_t n, unsigned w, unsigned length, uint32_t distance, unsigned code)
PROMISE(
	needs(HAS_VALUES(values, n) && w >= 1 && w <= 8192 && object(items, 8 * sizeof(Item)) && said_begin < n && said_items <= MOST_BUFFER)
	needs(length >= 1 && length <= LENGTH_MAX && length <= n - said_begin && distance >= 1 && IS_COPY(values, said_begin, length, distance))
	needs(code >= 1 && code <= 1 << 20 && DISTANCE_OF(code, w) == (int) distance && COPY_COUNT(length, code) <= COPY_ITEMS)
	needs(any_part < 0 || any_part >= COPY_COUNT(length, code) || items[any_part] == ITEM(COPY_ITEM(length, code, any_part)))
	needs(TOKENS_SAY(values, n, w) && SAID(said_begin, said_items))
	writes(TOKEN_NOTES)
	gives(TOKENS_SAY(values, n, w) && SAID(before(said_begin) + length, before(said_items) + COPY_COUNT(length, code)) && TOKEN_STAYS(before(said_items)))
	gives(TOKEN_IS_NEW && (!token_there || (size_t) any_item != before(said_items) || !HAS_PART || token_word == items[any_part]))
)
{
	const unsigned count = COPY_COUNT(length, code);
	if (any_behind >= 0 && (size_t) any_behind == said_items)
		behind_there = 1, behind_begin = said_begin;
	if (any_item >= 0 && (size_t) any_item == said_items) {
		token_there = 1, token_begin = said_begin, token_end = said_begin + length, token_items = count, token_distance = distance, token_code = code;
		token_word = HAS_PART ? items[any_part] : 0;
	}
	said_begin += length, said_items += count;
}

/* Add the items of a pixel or of a copy, and say so. This is all that a search has to know about them. */
#define MORE_ITEMS(to, more) (returned == before(to) + (said_items - before(said_items)) && (more) && TOKEN_STAYS(before(said_items)) && TOKEN_IS_NEW && \
	(!token_there || (size_t) any_item != before(said_items) || !HAS_PART || token_word == before(to)[any_part]))
/* Meaning: closed-tables */
static Item *
add_said_pixel(Item *to, const uint32_t *values, size_t i, size_t n, unsigned w, uint32_t *cache, int shift, int each)
PROMISE(
	needs(object(to, 8) && object(cache, sizeof(uint32_t) << CACHE_BITS) && shift >= 32 - CACHE_BITS && shift <= 25 && each == 1)
	needs(HAS_VALUES(values, n) && w >= 1 && w <= 8192 && i == said_begin && i < n && said_items <= MOST_BUFFER)
	writes(bytes(to, 8), bytes(cache, sizeof(uint32_t) << CACHE_BITS), TOKEN_NOTES)
	COPIES_MEANS(needs(TOKENS_SAY(values, n, w) && SAID(said_begin, said_items)))
	gives(TOKENS_SAY(values, n, w) && SAID(before(said_begin) + 1, before(said_items) + 1) && MORE_ITEMS(to, 1))
)
{
	Item *const end = add_pixel(to, values[i], cache, shift, each);
	say_pixel(values, to, n, w);
	return end;
}

/* Meaning: closed-tables */
static Item *
add_said_copy(Item *to, unsigned length, unsigned code, const uint32_t *values, size_t n, unsigned w, uint32_t distance)
PROMISE(
	needs(object(to, 8 * sizeof(Item)) && HAS_VALUES(values, n) && w >= 1 && w <= 8192 && said_begin < n && said_items <= MOST_BUFFER)
	needs(length >= 1 && length <= LENGTH_MAX && length <= n - said_begin && distance >= 1 && IS_COPY(values, said_begin, length, distance))
	needs(code >= 1 && code <= 1 << 20 && DISTANCE_OF(code, w) == (int) distance)
	writes(bytes(to, 8 * sizeof(Item)), TOKEN_NOTES)
	COPIES_MEANS(needs(TOKENS_SAY(values, n, w) && SAID(said_begin, said_items)))
	gives(TOKENS_SAY(values, n, w) && SAID(before(said_begin) + length, said_items) && MORE_ITEMS(to, said_items > before(said_items) && said_items <= before(said_items) + COPY_ITEMS))
)
{
	Item *const end = add_copy(to, length, code);
	say_copy(values, to, n, w, length, distance, code);
	return end;
}
#define ADD_PIXEL(to, values, i, cache, shift, each) add_said_pixel(to, values, i, n, w, cache, shift, each)
#define ADD_COPY(to, length, distance, code) add_said_copy(to, length, code, values, n, w, distance)
#else
#define ADD_PIXEL(to, values, i, cache, shift, each) add_pixel(to, (values)[i], cache, shift, each)
#define ADD_COPY(to, length, distance, code) add_copy(to, length, code)
#define PUT_NUMBER(to, x) ((to) = (x))
#endif

/* A segment ends before this item. There is room for all of them, but a proof
 * can't know this. */
INLINE void
end_segment(Spot *p, Segment *list, size_t count)
PROMISE(
	needs(PLACE(p, list))
	writes(PLACE_MOVES(p), whole(list))
	gives(p->count <= p->room)
)
{
	if (p->count < p->room)
		list[p->count++] = (Segment) { count, p->tile };
	else
		p->lost = 1;
}

/* The next token begins at pixel `begin`, and has `count` items before it. */
INLINE void
note_token(Spot *p, Segment *list, size_t begin, size_t count)
PROMISE(
	needs(PLACE(p, list))
	writes(PLACE_MOVES(p), whole(list))
	gives(p->count <= p->room)
)
{
	if (__builtin_expect(begin < p->border, 1))
		return;
	if (p->border)
		end_segment(p, list, count);
	if (begin - p->row >= p->w) {
		const size_t rows = (begin - p->row) / p->w;
		p->row += rows * p->w;
		p->y += rows;
	}
	const unsigned x = (begin - p->row) / TILE;
	p->tile = (p->y / TILE * p->across + x) | (p->y % SAMPLED_ROWS == 0 ? SAMPLED : 0);
	p->border = p->row + ((x + 1) * TILE < p->w ? (x + 1) * TILE : p->w);
}

/* Is a copy from this distance better? */
INLINE Copy
longer_copy(const uint32_t *p, size_t i, size_t n, unsigned distance, int distance_bits, Copy best)
PROMISE(
	needs(HAS_VALUES(p, n) && i < n && distance >= 1 && distance <= i && distance <= FAR && distance_bits >= 3 && distance_bits <= 32)
	needs(best.length <= LENGTH_MAX && best.gain <= 6 * LENGTH_MAX && best.gain >= 0)
	writes()
	gives((returned.length == best.length && returned.distance == best.distance && returned.gain == best.gain) || \
		(returned.length >= LEAST_COPY && returned.length <= LENGTH_MAX && returned.distance == distance && returned.gain > 0 && returned.gain <= 6 * LENGTH_MAX))
	COPIES_MEANS(needs(COPY_RIGHT(p, i, n, best)) gives(COPY_RIGHT(p, i, n, returned)))
)
{
	const unsigned length = equal_pixels(p, i, i - distance, n - i < LENGTH_MAX ? n - i : LENGTH_MAX);
	/* Its first pixels were compared before, but a proof can't know this. */
	if (length < LEAST_COPY)
		return best;
	const int gain = gain_of(length, distance_bits);
	return gain > best.gain ? (Copy) { length, distance, gain } : best;
}

INLINE Copy
try_near(const uint32_t *p, size_t i, size_t n, unsigned w, Copy best)
PROMISE(
	needs(HAS_VALUES(p, n) && i < n && w > SLANTED && w <= 8192 && i > 2 * w + 2 && COPY(best, w) && best.gain >= 0)
	writes()
	gives(COPY(returned, w) && returned.gain >= 0)
	COPIES_MEANS(needs(COPY_RIGHT(p, i, n, best)) gives(COPY_RIGHT(p, i, n, returned)))
)
{
	for (unsigned places = find_near(p, i, w); places; places &= places - 1)
	LOOP(writes(places, best) keeps(places >> 7 == 0 && COPY(best, w) && best.gain >= 0) COPIES_MEANS(keeps(COPY_RIGHT(p, i, n, best))) lessens(places))
		best = longer_copy(p, i, n, near_distance(__builtin_ctz(places), w), 5, best);
	return best;
}

/* The best copy for the pixels from i on: from the row above, the left pixel,
 * or an earlier place that began with the same four pixels. In a gradient
 * the rounding often repeats at the same distance. In a drawing the next
 * pixel at distance `known` was already tried. With places for `longs`, the
 * values are indices.
 * Meaning: values */
INLINE Copy
find_copy(const uint32_t *p, const uint8_t *above, const uint8_t *left, uint32_t *places, uint32_t *longs, size_t i, size_t n, unsigned w, unsigned known, int predicted)
PROMISE(
	needs(HAS_VALUES(p, n) && BOTH_MASKS(above, left, n) && i < n && w >= 1 && w <= 8192)
	needs(object(places, sizeof(uint32_t) << PLACE_BITS) && (missing(longs) || object(longs, sizeof(uint32_t) << LONG_BITS)))
	writes(bytes(places, sizeof(uint32_t) << PLACE_BITS); longs != NULL: bytes(longs, sizeof(uint32_t) << LONG_BITS))
	gives(COPY(returned, w))
	COPIES_MEANS(needs(MASK_SAYS(above, p, n, w) && MASK_SAYS(left, p, n, 1)) gives(COPY_RIGHT(p, i, n, returned)))
)
{
	const unsigned a = run_of(above, i COLORS_MEANS(, n)), b = run_of(left, i COLORS_MEANS(, n));
	Copy best = a >= b ? (Copy) { a, w, 0 } : (Copy) { b, 1, 0 };
	const unsigned least = predicted ? LEAST_RUN : LEAST_COPY;
	best.gain = best.length >= least ? gain_of(best.length, 3) : 0;
	if (best.length >= 8 || i + 8 > n)
		return best;
	if (longs != NULL && w > SLANTED && i > 2 * w + 2)
		best = try_near(p, i, n, w, best);
	if (longs != NULL && i + LONG <= n) {
		const unsigned distance = look_up(p, longs, long_number(p + i), i, n);
		if (distance)
			best = longer_copy(p, i, n, distance, 5 + 31 - __builtin_clz(distance + NEAR_CODES), best);
	}
	const vec now = load(p + i);
	unsigned key = number_of(now, PLACE_BITS);
	if (predicted) {
		/* Four zeros are common. Include where the next 48 pixels
		 * change, skipping the comparison with the pixel before i. */
		uint64_t same;
		memcpy(&same, left + i / 8, 8);
		same = same >> (i % 8 + 1) & (((uint64_t) 1 << 47) - 1);
		key ^= same * 0x9e3779b97f4a7c15u >> (64 - PLACE_BITS);
	}
	uint32_t *const place = places + key;
	const unsigned far = i < FAR ? i : FAR;
	unsigned distance = i - *place;
	*place = i;
	if (predicted && known - 1 < far && wasm_i32x4_all_true(wasm_i32x4_eq(now, load(p + i - known))))
		distance = known;
	else if (distance - 1 >= far || distance == known || !wasm_i32x4_all_true(wasm_i32x4_eq(now, load(p + i - distance))))
		return best;
	const unsigned most = n - i < LENGTH_MAX ? n - i : LENGTH_MAX, length = 4 + equal_pixels(p, i + 4, i + 4 - distance, most - 4);
	const int gain = gain_of(length, 5 + 31 - __builtin_clz(distance + NEAR_CODES));
	if (gain > best.gain && length >= least)
		best = (Copy) { length, distance, gain };
	return best;
}

/* Find the tokens of a drawing for the pixels from i on, until `end` or the
 * end of a copy behind it. The result is where the next ones begin. There is
 * a loop of its own for what is left of a prediction.
 * Meaning: closed-tables; separate */
INLINE size_t
find_copies(const uint32_t *values, const uint8_t *above, const uint8_t *left, Tokens *t, uint32_t *places, uint32_t *longs,
	Item *items, size_t *count, size_t i, size_t end, size_t n, unsigned w, int predicted, Spot *place, Segment *list, size_t before_items)
PROMISE(
	needs(HAS_VALUES(values, n) && BOTH_MASKS(above, left, n) && w >= 1 && w <= 8192)
	needs(TOKENS(t) && object(places, sizeof(uint32_t) << PLACE_BITS) && (missing(longs) || object(longs, sizeof(uint32_t) << LONG_BITS)))
	needs(i < end && end <= n && object(items, ITEMS_ROOM(end - i)) && object(count, sizeof(size_t)) && PLACE(place, list))
	writes(bytes(t->cache, sizeof(t->cache)), bytes(places, sizeof(uint32_t) << PLACE_BITS), PLACE_MOVES(place), whole(list), bytes_from(items) COPIES_ALSO(TOKEN_NOTES), *count; longs != NULL: bytes(longs, sizeof(uint32_t) << LONG_BITS))
	gives(*count <= MOST_ITEMS(end - i) && returned >= end && returned <= n + LENGTH_MAX && place->count <= place->room)
	COPIES_MEANS(needs(t->each == 1 && !predicted && before_items <= MOST_BUFFER / 2 && MASK_SAYS(above, values, n, w) && MASK_SAYS(left, values, n, 1)))
	COPIES_MEANS(needs(TOKENS_SAY(values, n, w) && SAID(i, before_items)))
	COPIES_MEANS(gives(TOKENS_SAY(values, n, w) && SAID(returned, before_items + *count) && TOKEN_STAYS(before_items) && WORD_KEPT(items, before_items) && returned <= n))
)
{
	uint32_t *const cache = t->cache;
	const int shift = t->shift, each = t->each;
	const size_t from = i;
	(void) from;               /* It is only for the proof. */
	Item *to = items;
	unsigned previous = 0;
	while (i < end)
	LOOP(
		writes(i, to, previous, bytes(t->cache, sizeof(t->cache)), bytes(places, sizeof(uint32_t) << PLACE_BITS), PLACE_MOVES(place), whole(list), bytes_from(items) COPIES_ALSO(TOKEN_NOTES); longs != NULL: bytes(longs, sizeof(uint32_t) << LONG_BITS))
		keeps(place->count <= place->room)
		COPIES_MEANS(keeps(TOKENS_SAY(values, n, w) && SAID(i, before_items + moved(to, items) / sizeof(Item)) && WORD_KEPT(items, before_items) && i <= n))
		COPIES_MEANS(keeps(entered(token_there) ? token_there && token_items == entered(token_items) && token_word == entered(token_word) : !token_there || (size_t) any_item >= before_items))
		keeps(i >= from && i <= n + LENGTH_MAX && together(to, items) && moved(to, items) % sizeof(Item) == 0)
		keeps(moved(to, items) <= sizeof(Item) * (i < end ? 4 * (i - from) : MOST_ITEMS(end - from)))
		lessens(n + LENGTH_MAX - i)
	)
	{
		const size_t at = i;
		(void) at;         /* It is only for the proof. */
		Copy c = find_copy(values, above, left, places, longs, i, n, w, previous, predicted);
		/* Is there a better one from the next pixel on? Comparing takes time in
		 * proportion to the pixels in all. No copy that is tried here saves
		 * much more than the one that is taken, so it is only a few pixels
		 * longer. And that one is passed over, or it has less than 16 pixels. */
		while (!predicted && c.gain > 0 && c.length < 16 && i + 1 < end)
		LOOP(
			writes(i, to, c, bytes(t->cache, sizeof(t->cache)), bytes(places, sizeof(uint32_t) << PLACE_BITS), PLACE_MOVES(place), whole(list), bytes_from(items) COPIES_ALSO(TOKEN_NOTES); longs != NULL: bytes(longs, sizeof(uint32_t) << LONG_BITS))
			keeps(place->count <= place->room)
		COPIES_MEANS(keeps(TOKENS_SAY(values, n, w) && SAID(i, before_items + moved(to, items) / sizeof(Item)) && WORD_KEPT(items, before_items) && i <= n))
		COPIES_MEANS(keeps(entered(token_there) ? token_there && token_items == entered(token_items) && token_word == entered(token_word) : !token_there || (size_t) any_item >= before_items))
			COPIES_MEANS(keeps(COPY_RIGHT(values, i, n, c)))
			keeps(i >= at && i < end && COPY(c, w) && together(to, items) && moved(to, items) % sizeof(Item) == 0)
			keeps(moved(to, items) <= sizeof(Item) * 4 * (i - from))
			lessens(end - i)
		)
		{
			remember(to, items);
			const Copy next = find_copy(values, above, left, places, longs, i + 1, n, w, c.distance, 0);
			if (next.gain <= c.gain + 4)
				break;
			note_token(place, list, i, before_items + (to - items));
			PUT_NUMBER(to, ADD_PIXEL(to, values, i++, cache, shift, each));
			c = next;
		}
		remember(to, items);
		note_token(place, list, i, before_items + (to - items));
		if (c.gain <= 0) {
			PUT_NUMBER(to, ADD_PIXEL(to, values, i++, cache, shift, each));
		}
		else {
			if (predicted && c.distance != 1 && c.distance != w)
				previous = c.distance;
			PUT_NUMBER(to, ADD_COPY(to, c.length, c.distance, c.distance == w ? 1 : c.distance == 1 ? 2 : distance_code(c.distance, w)));
			const size_t stop = i + c.length;
			if (c.distance > 1)
				see_copy(cache, shift, values, left, i, stop < n ? stop : n);
			i = stop;
		}
	}
	*count = to - items;
	return i;
}

/* Subtract green from a row, and add its pixels to `all`. */
INLINE void
less_green_row(const uint32_t *pixels, int w, uint32_t *to, vec *all)
PROMISE(
	needs(w >= 1 && w <= 8192 && object(pixels, sizeof(uint32_t) * w) && object(to, sizeof(uint32_t) * w) && object(all, sizeof(vec)))
	writes(whole(to), *all)
)
{
	vec seen = *all;
	int x = 0;
	for (; x + 4 <= w; x += 4)
	COUNTS(x, w, seen, whole(to))
	{
		const vec now = load(pixels + x);
		seen = wasm_v128_and(seen, now);
		store(to + x, less_green(now));
	}
	for (; x < w; x++)
	COUNTS(x, w, seen, whole(to))
	{
		const vec now = wasm_v128_load32_splat(pixels + x);
		seen = wasm_v128_and(seen, now);
		to[x] = wasm_i32x4_extract_lane(less_green(now), 0);
	}
	*all = seen;
}

/* The same for a picture. The result is whether all pixels are opaque. */
STEP int
less_green_all(const uint32_t *pixels, size_t reach, int stride, int w, uint32_t *to, size_t n)
PROMISE(
	needs(object(pixels, sizeof(uint32_t) * reach) && w >= 1 && w <= stride && stride <= 8192 && reach >= w && reach <= VP8L_AREA)
	needs(object(to, sizeof(uint32_t) * n) && n >= w && n <= VP8L_AREA)
	writes(whole(to))
	gives(returned == 0 || returned == 1)
)
{
	vec all = wasm_i32x4_splat(-1);
	/* All rows are within n pixels, but a proof can't know this. */
	for (size_t at = 0, i = 0; at <= reach - w && i <= n - w; at += stride, i += w)
	LOOP(
		writes(at, i, all, whole(to))
		keeps(at <= reach + stride && i <= n)
		lessens(n - i)
	)
		less_green_row(pixels + at, w, to + i, &all);
	return is_opaque(all);
}

/* What writing a drawing needs */
typedef struct {
	Tokens t;
	uint64_t table[TABLE];
	uint32_t places[1 << PLACE_BITS];    /* the last ones with this number */
	uint32_t longs[1 << LONG_BITS];      /* and with that of more pixels */
	Spot place;
} Drawing;

/* In promises: of the tokens in a larger structure */
#define EACH_AND_SHIFT(t) (((t).each == 1 || (t).each == 3 || (t).each == 4) && (t).shift >= 32 - CACHE_BITS && (t).shift <= 25)

static size_t find_runs(const uint32_t *, const uint8_t *, const uint8_t *, Tokens *, Item *, size_t *, size_t, size_t, size_t);

enum { NEED = 4 * CHUNK + COPY_ITEMS + SLACK };    /* the room for a part of the pixels */

/* Add the items for the pixels from i on until `stop`, as long as there surely
 * is room. The result is where the next ones begin.
 * Meaning: closed-tables */
STEP size_t
find_some_copies(const uint32_t *values, const uint8_t *above, const uint8_t *left, Drawing *d, Segment *list, Item *items, size_t room,
	size_t *count, size_t i, size_t stop, size_t n, int w, int predicted)
PROMISE(
	needs(HAS_VALUES(values, n) && BOTH_MASKS(above, left, n) && w >= 1 && w <= 8192 && i <= n + LENGTH_MAX && stop <= n)
	needs(object(d, sizeof(Drawing)) && EACH_AND_SHIFT(d->t) && LIST(&d->place, list))
	needs(room <= MOST_BUFFER / sizeof(Item) && object(items, sizeof(Item) * room) && object(count, sizeof(size_t)) && *count <= room)
	writes(bytes(d->t.cache, sizeof(d->t.cache)), bytes(d->t.uses, sizeof(d->t.uses)), bytes(d->places, sizeof(d->places)), bytes(d->longs, sizeof(d->longs)), PLACE_MOVES(&d->place), whole(list), whole(items) COPIES_ALSO(TOKEN_NOTES) COPIES_ALSO(COUNT_NOTES), *count)
	gives(*count <= room && returned <= n + LENGTH_MAX && d->place.count <= d->place.room)
	gives(returned > i || (returned == i && (i >= stop || room - before(*count) < NEED)))
	COPIES_MEANS(needs(d->t.each == 1 && !predicted && MASK_SAYS(above, values, n, (unsigned) w) && MASK_SAYS(left, values, n, 1)))
	COPIES_MEANS(needs(TOKENS_SAY(values, n, (unsigned) w) && SAID(i, *count) && WORD_KEPT(items, 0) && i <= n && COUNTS_SAY(d->t.uses, *count) && COUNTED_KEPT(items, 0)))
	COPIES_MEANS(gives(TOKENS_SAY(values, n, (unsigned) w) && SAID(returned, *count) && WORD_KEPT(items, 0) && returned <= n && COUNTS_SAY(d->t.uses, *count) && COUNTED_KEPT(items, 0)))
)
{
	size_t all = *count;
	const size_t from = i;
	(void) from;               /* It is only for the proof. */
	while (i < stop && room - all >= NEED)
	LOOP(
		writes(i, all, bytes(d->t.cache, sizeof(d->t.cache)), bytes(d->t.uses, sizeof(d->t.uses)), bytes(d->places, sizeof(d->places)), bytes(d->longs, sizeof(d->longs)), PLACE_MOVES(&d->place), whole(list), whole(items) COPIES_ALSO(TOKEN_NOTES) COPIES_ALSO(COUNT_NOTES))
		keeps(i <= n + LENGTH_MAX && all <= room && d->place.count <= d->place.room && (i > from || (i == from && all == *count)))
		COPIES_MEANS(keeps(TOKENS_SAY(values, n, (unsigned) w) && SAID(i, all) && WORD_KEPT(items, 0) && i <= n && COUNTS_SAY(d->t.uses, all) && COUNTED_KEPT(items, 0)))
		lessens(n + LENGTH_MAX - i)
	)
	{
		size_t more;
		const size_t end = stop - i < CHUNK ? stop : i + CHUNK;
		/* If most indices need an item, looking at more places is in vain. */
		if (!predicted)
			i = find_copies(values, above, left, &d->t, d->places, d->t.each == 1 && all <= i / 2 ? d->longs : NULL, items + all, &more, i, end, n, w, 0, &d->place, list, all);
		/* With random dither nearly every pixel still needs an item.
		 * Keep the cache and the two near runs, and skip the search. */
		else if (d->t.shift == 32 - CACHE_BITS && all > 7 * i / 8) {
			i = find_runs(values, above, left, &d->t, items + all, &more, i, end, n);
			d->place.lost = 1;
		}
		else
			i = find_copies(values, above, left, &d->t, d->places, NULL, items + all, &more, i, end, n, w, 1, &d->place, list, all);
		count_items(items + all, more, d->t.uses);
		all += more;
	}
	*count = all;
	return i;
}

/* The most items of a picture, and how many it gets room for at first: hardly
 * any picture needs more. */
#define ALL_ITEMS(n) (4 * (n) + 4 * CHUNK + 2 * (COPY_ITEMS + SLACK))
#define FIRST_ITEMS(n) ((n) / 4 + 4 * CHUNK + 2 * (COPY_ITEMS + SLACK))
#define SECOND_ITEMS(n) ((n) + 4 * CHUNK + 2 * (COPY_ITEMS + SLACK))

/* Make sure that there is room for so many items in all. */
static int
reserve_items(Buffer *items, size_t count, size_t room)
PROMISE(
	needs(object(items, sizeof(Buffer)) && BUFFER(items) && count <= items->room / sizeof(Item) && room <= MOST_BUFFER)
	writes(pointer(items->data), items->room, items->size, heap)
	frees(items->data)
	gives(BUFFER_THEN(items) && items->size == count * sizeof(Item) && (!returned || items->room / sizeof(Item) >= room))
	COPIES_MEANS(needs(SAID(said_begin, count) && WORD_KEPT((const Item *) items->data, 0) && counted == count && COUNTED_KEPT((const Item *) items->data, 0)) gives(WORD_KEPT((const Item *) items->data, 0) && COUNTED_KEPT((const Item *) items->data, 0)))
)
{
	items->size = count * sizeof(Item);
	return room <= items->room / sizeof(Item) || buffer_reserve(items, room * sizeof(Item) - items->size);
}

/* ---- The cheapest way through a drawing ---- */

/* find_copies() takes what looks best at each place. In a drawing or a table
 * of indices, a copy often ends inside of another one, and which one is better
 * depends on what comes behind. So this finds the way with the fewest bits
 * through a block of pixels: from each pixel, a step is that pixel alone, or a
 * whole copy. What each step costs is guessed before, and seen in no second
 * pass, since that hardly saves anything.
 *
 * This takes longer, so there is a limit for the work. For indices it's about
 * the same for all large pictures: where it isn't enough for all blocks, each
 * one looks at fewer places, or some are searched in the quick way. That saves
 * much more than searching only the first blocks with all places. */
enum {
	WORD = 48,                 /* pixels whose bits in a mask are looked at together */
	WORD_BITS = 56,            /* the same for only one mask */
	MANY_CHANGES = 8,          /* With more of them, comparing all pixels is faster. */
	BLOCK = 170 * WORD,
	WAYS = 1 << 14,            /* more than the pixels of a block and a copy behind it */
	NEVER = -1,
	WHOLE_RUN = 5,             /* pixels: such a run is never left before its end */
	NEAR_RUN = 8,              /* and no copy from near rows is tried where such a run begins */
	/* Work is counted in pixels that are compared to find the end of a copy. More
	 * than this for each pixel of the picture isn't worth it. */
	COMPARED = 64,
	/* A run, and a copy that begins behind it: is that one copy from the same
	 * place? This has a limit of its own for each pixel of a block, because it
	 * must not take the work from the other places. Looking at one counts too, and
	 * it is a little dearer than it seems: new distances make all others longer. */
	JOIN_RUN = 4,
	JOINED = 4,
	JOIN_TRY = 32,
	JOIN_COST = 32,            /* sixteenths of a bit */
	/* The same for indices, where trying a copy and an index by itself count,
	 * too, and two pixels that are compared count as one. The most for a picture
	 * takes about 2.5 ms on an EPYC 9V74. */
	TRY = 96,
	INDEX_HALVES = 5,
	WORK_EACH = 320,
	WORK = 13000000,
	/* So many indices, or fewer, have the time to look at near places, and for the numbers
	 * of 16 pixels. For more, the numbers with their changes do nearly the same: the files
	 * of drawings with 360 x 360 pixels are 0.2 % larger, and take 8 % less time. */
	FEW_INDICES = 1 << 15,
	/* Pixels that equal neither neighbor. With more of them, near places save
	 * less than 1 % for a tenth of the time, */
	FEW_FRESH = 10000,
	/* and the whole search is worth less and less, until it isn't at all. */
	MANY_FRESH = 30000,
	TOO_MANY_FRESH = 40000,
	/* The rest of a conversion takes longer with more pixels, and with more of those
	 * new ones: they are edges, which somebody has to draw, and tokens to write. In a
	 * large picture, the search only gets what the rest leaves of the 10 ms that Workers
	 * have, with a small margin. This is in the same unit, about 0.3 ms for a million on an EPYC 9V74. */
	LARGE_PICTURE = 250000,    /* pixels. Smaller pictures have enough time. */
	WORK_FOR_ALL = 8600000,
	PIXEL_WORK = 3,
	FRESH_WORK = 600,
	/* From here on they hardly have the time even for the quick search, so then a smaller file is worth more. */
	TOO_MUCH_WORK = 9500000,
	NEAR_LENGTHS = 128,        /* there is a table for the costs of shorter ones */
	BEGINS = 1 << 30,          /* a run begins at this pixel */
	STEP_BITS = 20,            /* in `step`: a distance, then the length minus 1 */
	LAST_BITS = 16,            /* of the numbers for four pixels, at most: here all pixels have a place */
	GUESSES = RAW,
};
_Static_assert(BLOCK + LENGTH_MAX + 8 <= WAYS && FAR < 1 << STEP_BITS, "");

/* Costs are in sixteenths of a bit. */
typedef struct {
	uint16_t length[NEAR_LENGTHS], cost_of[GUESSES];
	uint32_t uses[GUESSES];
	uint32_t places[1 << LAST_BITS];  /* the last ones with this number */
	uint32_t longs[1 << LONG_BITS];   /* and with that of more pixels */
	uint32_t candidate[BLOCK + 4];    /* a distance, and perhaps BEGINS */
	uint32_t cost[WAYS];
	uint32_t step[WAYS];       /* the last one of the cheapest way to a pixel */
	uint32_t route[BLOCK + 2]; /* the ends of its steps, the last one first */
} Ways;

/* What the careful search has done, and may still do. This isn't a part of the
 * tables, because a proof needs much more memory for that. */
typedef struct {
	unsigned left_over;        /* the work that may still be done */
	int gave_up;               /* The quick search does the rest. */
	/* For indices */
	int most;                  /* the highest effort for this picture */
	int outside;               /* Look for other copies only where one begins or ends, not inside of one. */
	int quick;                 /* The quick search was prepared. */
	size_t fresh;              /* about how many pixels that equal neither neighbor are to come */
	size_t seen;               /* how many were in the blocks before, */
	uint64_t spent;            /* and the work that those took, or would have taken with all places */
} Work;

/* How hard to search a block of indices: in the quick way, or with only the last
 * place with the same four pixels, also with that of more pixels, or also with the
 * near ones. The numbers tell which part of the work each one takes. */
enum { QUICK, LAST_PLACES, LONG_PLACES, ALL_PLACES };
static const uint8_t parts[4] = { 0, 7, 12, 16 };
/* In promises: which pixels are in the cache of a decoder, a bit for each */
#define KNOWN_BITS(known, n) object(known, (n) / 8 + 16)

INLINE uint64_t
word_at(const uint8_t *mask, size_t i)
{
	uint64_t x;
	memcpy(&x, mask + i / 8, 8);
	return x;
}

#ifdef COPIES_SAYS
/* A mask says which of the pixels before `end` equal the left one. */
#define LEFT_SAYS(left, p, end) (any_pixel < 0 || (size_t) any_pixel >= (end) || MASK_BIT(left, (size_t) any_pixel) == SAME_AS(p, 1, (size_t) any_pixel))
/* The same as word_at(), since a promise can't call it */
#define WORD_OF(m, i) ((uint64_t) (m)[(i) / 8] | (uint64_t) (m)[(i) / 8 + 1] << 8 | (uint64_t) (m)[(i) / 8 + 2] << 16 | (uint64_t) (m)[(i) / 8 + 3] << 24 | \
	(uint64_t) (m)[(i) / 8 + 4] << 32 | (uint64_t) (m)[(i) / 8 + 5] << 40 | (uint64_t) (m)[(i) / 8 + 6] << 48 | (uint64_t) (m)[(i) / 8 + 7] << 56)
/* Each of these pixels that changes has the same value in both places. */
anything(any_change);
#define CHANGES_SAY(p, i, j, changed, left_over) whichever(any_change, WORD_BITS, !((changed) >> any_change & 1) || ((uint64_t) (left_over) >> any_change & 1) || (p)[(i) + any_change] == (p)[(j) + any_change])

/* Proof: choose */
static void
left_at(const uint32_t *p, const uint8_t *left, size_t end, size_t x)
PROMISE(
	needs(x < end && end <= VP8L_AREA && object(p, sizeof(uint32_t) * end) && object(left, MASK(end)))
	needs(LEFT_SAYS(left, p, end) && choose(any_pixel, x))
	writes()
	gives(MASK_BIT(left, x) == SAME_AS(p, 1, x))
)
{
	(void) p, (void) left, (void) end, (void) x;
}

/* Proof: choose */
static void
change_at(const uint32_t *p, size_t i, size_t j, uint64_t changed, unsigned k)
PROMISE(
	needs(k < WORD_BITS && j < i && i < VP8L_AREA && object(p, sizeof(uint32_t) * (i + k + 1)))
	needs(CHANGES_SAY(p, i, j, changed, 0) && choose(any_change, k))
	writes()
	gives(!(changed >> k & 1) || p[i + k] == p[j + k])
)
{
	(void) p, (void) i, (void) j, (void) changed, (void) k;
}

/* Two places with the same pixel before them, and which change at the same ones of the next `same`, to the same values */
static void
same_places(const uint32_t *p, const uint8_t *left, size_t i, size_t j, unsigned same, uint64_t changed)
PROMISE(
	needs(same <= WORD_BITS && j >= 1 && j < i && i < VP8L_AREA && i + same <= VP8L_AREA && object(p, sizeof(uint32_t) * (i + same)) && object(left, MASK(i + same)))
	needs(LEFT_SAYS(left, p, i + same) && CHANGES_SAY(p, i, j, changed, 0) && p[i - 1] == p[j - 1])
	needs(((WORD_OF(left, i) >> i % 8 ^ WORD_OF(left, j) >> j % 8) & (((uint64_t) 1 << same) - 1)) == 0 && changed == (~(WORD_OF(left, i) >> i % 8) & (((uint64_t) 1 << same) - 1)))
	writes()
	gives(IS_COPY(p, i, same, i - j) && p[i + same - 1] == p[j + same - 1])
)
{
	for (unsigned k = 0; k < same; k++)
	LOOP(
		writes(k)
		keeps(k <= same && p[i + k - 1] == p[j + k - 1] && IS_COPY(p, i, k, i - j))
		lessens(same - k)
	)
	{
		left_at(p, left, i + same, i + k);
		left_at(p, left, i + same, j + k);
		change_at(p, i, j, changed, k);
	}
}
#endif

/* The same as equal_pixels(), also with the mask that tells which pixels equal the left one. Behind equal
 * pixels, two places go on in the same way if they change at the same pixels, and to the same values. */
INLINE unsigned
equal_places(const uint32_t *p, const uint8_t *left, size_t i, size_t j, unsigned most)
PROMISE(
	needs(object(p, sizeof(uint32_t) * (i + most + 3)) && object(left, MASK(i + most)) && j < i && i < VP8L_AREA && most >= 1 && most <= LENGTH_MAX)
	writes()
	gives(returned <= most)
	COPIES_MEANS(needs(i + most <= VP8L_AREA && LEFT_SAYS(left, p, i + most)) gives(IS_COPY(p, i, returned, i - j)))
)
{
	unsigned n = equal_pixels(p, i, j, most < 4 ? most : 4);
	if (n < 4)
		return n;
	while (n < most)
	LOOP(
		writes(n)
		keeps(n >= 4 && n <= most)
		COPIES_MEANS(keeps(IS_COPY(p, i, n, i - j) && p[i + n - 1] == p[j + n - 1]))
		lessens(most - n)
	)
	{
		const unsigned some = most - n < WORD_BITS ? most - n : WORD_BITS;
		const uint64_t a = word_at(left, i + n) >> (i + n) % 8, b = word_at(left, j + n) >> (j + n) % 8;
		const unsigned same = __builtin_ctzll((a ^ b) | (uint64_t) 1 << some);
		uint64_t changed = ~a & (((uint64_t) 1 << same) - 1);
		COPIES_MEANS(const uint64_t all_changes = changed; int compared = 0;)
		if (__builtin_popcountll(changed) > MANY_CHANGES) {
			const unsigned equal = equal_pixels(p, i + n, j + n, same);
			if (equal < same)
				return n + equal;
			changed = 0;
			COPIES_MEANS(compared = 1;)
		}
		for (; changed; changed &= changed - 1)
		LOOP(
			writes(changed)
			keeps(changed >> same == 0)
			COPIES_MEANS(keeps(compared || CHANGES_SAY(p, i + n, j + n, all_changes, changed)))
			lessens(changed)
		)
		{
			const unsigned k = __builtin_ctzll(changed);
			if (p[i + n + k] != p[j + n + k]) {
				COPIES_MEANS(same_places(p, left, i + n, j + n, k, all_changes & (((uint64_t) 1 << k) - 1));)
				return n + k;
			}
		}
		COPIES_MEANS(if (!compared) same_places(p, left, i + n, j + n, same, all_changes);)
		n += same;
		if (same < some)
			break;
	}
	return n;
}

/* A number for a pixel, and for where the next AHEAD ones change. A place with the same one
 * often goes on for long. */
enum { AHEAD = 48 };
INLINE unsigned
change_number(const uint32_t *p, const uint8_t *left, size_t i)
PROMISE(
	needs(object(p, sizeof(uint32_t) * (i + 1)) && object(left, MASK(i)) && i < VP8L_AREA)
	writes()
	gives(returned >> LONG_BITS == 0)
)
{
	const uint64_t next = word_at(left, i) >> i % 8 >> 1 & (((uint64_t) 1 << AHEAD) - 1);
	return (next * 0x9e3779b97f4a7c15u ^ p[i] * (uint64_t) 0xc2b2ae3d27d4eb4fu) >> (64 - LONG_BITS);
}

/* Find the pixels that are in the cache when a decoder comes to them, however
 * the picture is written. And count the symbols of all that equal neither the
 * left one nor the one above. Without a cache, only green counts. The result
 * is how many they are. */
STEP size_t
count_fresh(const uint32_t *values, const uint8_t *above, const uint8_t *left, size_t n, int cached, uint32_t *cache, uint8_t *known, uint32_t *uses)
PROMISE(
	needs(HAS_VALUES(values, n) && BOTH_MASKS(above, left, n) && KNOWN_BITS(known, n))
	needs(object(cache, sizeof(uint32_t) << CACHE_BITS) && object(uses, sizeof(uint32_t) * GUESSES))
	needs(cached == 0 || (cached >= 7 && cached <= CACHE_BITS))
	writes(bytes(cache, sizeof(uint32_t) << CACHE_BITS), whole(known), bytes(uses, sizeof(uint32_t) * GUESSES))
	gives(returned <= n)
)
{
	size_t fresh = 0;
	for (size_t i = 0; i < n; i += WORD_BITS)
	LOOP(
		writes(i, fresh, bytes(cache, sizeof(uint32_t) << CACHE_BITS), whole(known), bytes(uses, sizeof(uint32_t) * GUESSES))
		keeps(i % WORD_BITS == 0 && i <= n + WORD_BITS)
		lessens(i < n ? n - i : 0)
	)
	{
		const unsigned most = n - i < WORD_BITS ? n - i : WORD_BITS;
		const uint64_t valid = ((uint64_t) 1 << most) - 1, a = word_at(above, i), l = word_at(left, i);
		uint64_t hits = l & valid, others = valid & ~l & (cached ? ~(uint64_t) 0 : ~a);
		for (; others; others &= others - 1)
		LOOP(
			writes(others, hits, fresh, bytes(cache, sizeof(uint32_t) << CACHE_BITS), bytes(uses, sizeof(uint32_t) * GUESSES))
			keeps(others >> most == 0)
			lessens(others)
		)
		{
			/* Nothing here is easy to predict, so there are no branches. */
			const unsigned k = __builtin_ctzll(others), new = ~(a >> k) & 1;
			const uint32_t v = values[i + k];
			fresh += new;
			if (!cached) {
				uses[v >> 8 & 255] += new;
				continue;
			}
			const uint32_t place = cache_entry(v, 32 - cached);
			const unsigned hit = cache[place] == v, pixel = new & ~hit;
			cache[place] = v;
			hits |= (uint64_t) hit << k;
			uses[GREENS + place] += new & hit;
			uses[v >> 8 & 255] += pixel;
			uses[REDS + (v >> 16 & 255)] += pixel;
			uses[BLUES + (v & 255)] += pixel;
			uses[ALPHAS + (v >> 24)] += pixel;
		}
		memcpy(known + i / 8, &hits, 8);
	}
	return fresh < n ? fresh : n;    /* always the first one, but a proof can't know this */
}

/* About 16 log2(x), linear between powers of two, and 0 for 0 */
INLINE unsigned
bits_of(uint32_t x)
{
	const unsigned top = 31 - __builtin_clz(x | 1);
	return top * 16 + (unsigned) ((uint64_t) (x | 1) * 16 >> top) - 16;
}

/* What the symbols of a code cost, if they are used so often */
STEP void
costs_of(const uint32_t *uses, int n, uint16_t *costs)
PROMISE(
	needs(n >= 1 && n <= ALPHABET && object(uses, sizeof(*uses) * n) && object(costs, sizeof(*costs) * n))
	writes(bytes(costs, sizeof(*costs) * n))
)
{
	uint32_t all = 1;
	for (int i = 0; i < n; i++)
	COUNTS(i, n, all)
		all += uses[i];
	const unsigned top = bits_of(4 * all);
	for (int i = 0; i < n; i++)
	COUNTS(i, n, bytes(costs, sizeof(*costs) * n))
		costs[i] = top - bits_of(4 * uses[i] + 1);
}

/* A length or the code of a distance begins with a prefix, and has `more` bits
 * behind it. */
INLINE unsigned
prefix_of(unsigned x, unsigned *more)
{
	x -= 1;
	const unsigned bits = x < 2 ? 0 : 30 - __builtin_clz(x);
	*more = bits;
	return x < 2 ? x : 2 * bits + (x >> bits);
}

/* Guess the costs of all symbols. The pixels that equal neither neighbor tell
 * how often values are written. Most of the others are copies, and the numbers
 * of their lengths and distances are what drawings have on average. */
STEP void
guess_costs(Ways *ways, size_t fresh)
PROMISE(
	needs(object(ways, sizeof(Ways)) && fresh <= VP8L_AREA)
	writes(bytes(ways->length, sizeof(ways->length)), bytes(ways->cost_of, sizeof(ways->cost_of)), bytes(ways->uses, sizeof(ways->uses)))
)
{
	static const uint8_t lengths[GREENS - LITERALS] = { 5, 26, 28, 26, 26, 20, 26, 20, 18, 13, 13, 10, 8, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 5 };
	static const uint8_t distances[6] = { 115, 51, 8, 8, 8, 8 };
	const uint64_t copies = (uint64_t) fresh * 7 / 10 + 8;
	uint32_t *const uses = ways->uses;
	uint16_t *const costs = ways->cost_of;
	for (int i = LITERALS; i < GREENS; i++)
	COUNTS(i, GREENS, bytes(ways->uses, sizeof(ways->uses)))
		uses[i] = copies * lengths[i - LITERALS] / 256 + 1;
	for (int i = 0; i < DISTANCES; i++)
	COUNTS(i, DISTANCES, bytes(ways->uses, sizeof(ways->uses)))
		uses[FARS + i] = copies * (i < 6 ? distances[i] : 3) / 256 + 1;
	costs_of(uses, ALPHABET, costs);
	costs_of(uses + REDS, LITERALS, costs + REDS);
	costs_of(uses + BLUES, LITERALS, costs + BLUES);
	costs_of(uses + ALPHAS, LITERALS, costs + ALPHAS);
	costs_of(uses + FARS, DISTANCES, costs + FARS);
	for (unsigned i = 1; i < NEAR_LENGTHS; i++)
	COUNTS(i, NEAR_LENGTHS, bytes(ways->length, sizeof(ways->length)))
	{
		unsigned more;
		const unsigned symbol = prefix_of(i, &more);
		ways->length[i] = costs[LITERALS + symbol] + 16 * more;
	}
}

INLINE unsigned
length_cost(const Ways *ways, unsigned length)
{
	if (__builtin_expect(length < NEAR_LENGTHS, 1))
		return any_at(&ways->length[length]);
	unsigned more;
	const unsigned symbol = prefix_of(length, &more);
	return any_at(&ways->cost_of[LITERALS + symbol % (GREENS - LITERALS)]) + 16 * more;
}

/* A small picture doesn't need the whole table of places. */
INLINE int
bits_for(size_t n)
{
	const int bits = 32 - __builtin_clz(n | 1);
	return bits < LAST_BITS ? bits : LAST_BITS;
}

#ifdef COPIES_SAYS
/* Any of the places of a block, from the first one on: it began with the same four pixels as the last place with them. */
anything(any_candidate);
static size_t candidates_from, candidates_to, candidates_n;
extern _Bool candidates_say;
#define CANDIDATE_NOTES candidates_from, candidates_to, candidates_n ALSO(candidates_say)
#define CANDIDATE_RIGHT(values, candidate, k) (!((candidate)[k] & (BEGINS - 1)) || \
	(candidates_from + (k) + 4 <= candidates_n && IS_COPY(values, candidates_from + (k), 4, (candidate)[k] & (BEGINS - 1))))
#define CANDIDATES_RIGHT(values, candidate) whichever(any_candidate, candidates_to - candidates_from, CANDIDATE_RIGHT(values, candidate, any_candidate))
#define CANDIDATES_SAY(values, candidate, from, to, n) (CLOSED(candidates_say, CANDIDATES_RIGHT(values, candidate)) && \
	candidates_from == (from) && candidates_to == (to) && candidates_n == (n))

/* Proof: choose */
static void
candidate_at(const uint32_t *values, const uint32_t *candidate, size_t from, size_t to, size_t n, size_t k)
PROMISE(
	needs(HAS_VALUES(values, n) && object(candidate, sizeof(uint32_t) * (BLOCK + 4)) && from < to && to <= n && to - from <= BLOCK && k < to - from)
	needs(CANDIDATES_SAY(values, candidate, from, to, n) && choose(any_candidate, k))
	writes()
	gives(CANDIDATE_RIGHT(values, candidate, k))
)
{
	(void) values, (void) candidate, (void) from, (void) to, (void) n, (void) k;
}

/* The step to a place is that of a new pixel, or of a copy from this distance. That is so for all pixels of a block, which has ways_m of them
 * from ways_start on, and for each place behind it that a step has reached. */
anything(any_end);
static size_t ways_start, ways_n;
static unsigned ways_m, ways_w;
/* The chosen goal is the end of the block, or the end of a
 * cheaper step beyond it. Keep its index with the table so the
 * large search only needs to compare the two positions. */
static unsigned ways_goal;
extern _Bool ways_say, route_says, goal_says;
#define WAY_NOTES ways_start, ways_n, ways_m, ways_w, ways_goal ALSO(ways_say) ALSO(goal_says) ALSO(route_says)
#define STEP_LONG(ways, at) (((ways)->step[at] >> STEP_BITS) + 1)
#define STEP_FAR(ways, at) ((ways)->step[at] & ((1 << STEP_BITS) - 1))
#define STEP_IS(values, at, length, distance) ((length) >= 1 && (length) <= LENGTH_MAX && (length) <= (at) && (at) - (length) < ways_m && ways_start + (at) <= ways_n && \
	((distance) ? ((distance) <= FAR || (distance) == ways_w) && IS_COPY(values, ways_start + (at) - (length), length, distance) : (length) == 1))
#define WAY_TO(ways, values, at) STEP_IS(values, at, STEP_LONG(ways, at), STEP_FAR(ways, at))
#define REACHED(ways, at) ((at) == ways_m || ((at) > ways_m && (at) <= ways_m + LENGTH_MAX && ways_start + (at) <= ways_n && (ways)->cost[at] != (uint32_t) NEVER))
#define WAYS_RIGHT(ways, values) whichever(any_end, ways_m + LENGTH_MAX + 1, any_end == 0 || ways_start + any_end > ways_n || \
	((unsigned) any_end > ways_m && (ways)->cost[any_end] == (uint32_t) NEVER) || WAY_TO(ways, values, (unsigned) any_end))
#define WAYS_SAY(ways, values) CLOSED(ways_say, WAYS_RIGHT(ways, values))
#define GOAL_SAYS(ways) CLOSED(goal_says, REACHED(ways, ways_goal))
#define WAYS_FOR(start, n, m, w) (ways_start == (start) && ways_n == (n) && ways_m == (m) && ways_w == (w))
#define BLOCK_IS (ways_m >= 1 && ways_m <= BLOCK && ways_start < ways_n && ways_m <= ways_n - ways_start && ways_w >= 1 && ways_w <= 8192)
#define BLOCK_RIGHT(values) (HAS_VALUES(values, ways_n) && BLOCK_IS)

/* Proof: choose */
static void
way_to(const Ways *ways, const uint32_t *values, unsigned at)
PROMISE(
	needs(object(ways, sizeof(Ways)) && BLOCK_RIGHT(values) && at >= 1 && at <= BLOCK + LENGTH_MAX && at <= ways_m + LENGTH_MAX && (at <= ways_m || REACHED(ways, at)))
	needs(WAYS_SAY(ways, values) && choose(any_end, at))
	writes()
	gives(WAY_TO(ways, values, at))
)
{
	(void) ways, (void) values, (void) at;
}
/* A copy that was found before still goes on until this place. */
#define GOES_ON(values, start, at, end, distance) ((at) >= (end) || IS_COPY(values, (start) + (at), (end) - (at), distance))

/* Each of seven distances has its own end. Keep one arbitrary
 * distance in the loop and open the fact for the one just selected. */
anything(any_near);
#define NEAR_FROM(k, w) (((k) < 4 ? (w) : 2 * (w)) + near_moves[k])
#define NEAR_STAYS(values, start, at, ends, w) whichever(any_near, 7, \
	GOES_ON(values, start, at, (ends)[any_near], NEAR_FROM(any_near, w)))

/* Proof: choose */
static void
near_known(const uint32_t *values, const unsigned *ends, size_t n, size_t start, unsigned at, unsigned w, int k, uint32_t distance)
PROMISE(
	needs(HAS_VALUES(values, n) && object(ends, 7 * sizeof(*ends)) && start < n && at < n - start)
	needs(w > SLANTED && w <= 8192 && k >= 0 && k < 7 && distance == NEAR_FROM(k, w))
	needs(every(j_, 7, ends[j_] <= n - start))
	needs(NEAR_STAYS(values, start, at, ends, w) && choose(any_near, k))
	writes()
	gives(GOES_ON(values, start, at, ends[k], distance))
)
{
	(void) values, (void) ends, (void) n, (void) start, (void) at, (void) w, (void) k, (void) distance;
}
#endif

/* For the pixels of a block: where do runs begin, and which is the last place
 * that began with the same four pixels? Nobody asks inside of longer runs. */
STEP void
find_candidates(const uint32_t *values, const uint8_t *above, const uint8_t *left, uint32_t *places, uint32_t *candidate, size_t from, size_t to, size_t n)
PROMISE(
	needs(HAS_VALUES(values, n) && BOTH_MASKS(above, left, n) && from % WORD == 0 && from < to && to <= n && to - from <= BLOCK)
	needs(object(places, sizeof(uint32_t) << LAST_BITS) && object(candidate, sizeof(uint32_t) * (BLOCK + 4)))
	writes(bytes(places, sizeof(uint32_t) << LAST_BITS), whole(candidate) COPIES_ALSO(CANDIDATE_NOTES))
	COPIES_MEANS(gives(CANDIDATES_SAY(values, candidate, from, to, n)))
)
{
	COPIES_MEANS(candidates_from = from, candidates_to = to, candidates_n = n;)
	memset(candidate, 0, sizeof(uint32_t) * (to - from + 4));
	/* The bits for the pixels before the first ones */
	uint64_t last_a = from ? above[(from - 1) / 8] >> 7 : 0, last_l = from ? left[(from - 1) / 8] >> 7 : 0;
	for (size_t i = from; i < to; i += WORD)
	LOOP(
		writes(i, last_a, last_l, bytes(places, sizeof(uint32_t) << LAST_BITS), whole(candidate))
		keeps(i >= from && i <= to + WORD && i % WORD == 0 && last_a <= 1 && last_l <= 1)
		COPIES_MEANS(keeps(CANDIDATES_RIGHT(values, candidate) && (any_candidate < 0 || from + any_candidate < i || any_candidate >= to - from || candidate[any_candidate] == 0)))
		lessens(i < to ? to - i : 0)
	)
	{
		const unsigned most = to - i < WORD ? to - i : WORD;
		const uint64_t valid = ((uint64_t) 1 << most) - 1, a = word_at(above, i), l = word_at(left, i);
		const uint64_t first_a = a & ~(a << 1 | last_a), first_l = l & ~(l << 1 | last_l);
		const uint64_t long_a = a & a >> 1 & a >> 2 & a >> 3, long_l = l & l >> 1 & l >> 2 & l >> 3;
		last_a = a >> (WORD - 1) & 1, last_l = l >> (WORD - 1) & 1;
		uint64_t begins = ((first_a & a >> 1) | (first_l & l >> 1)) & valid;
		for (; begins; begins &= begins - 1)
		LOOP(
			writes(begins, whole(candidate))
			keeps(begins >> most == 0)
			COPIES_MEANS(keeps(CANDIDATES_RIGHT(values, candidate) && (any_candidate < 0 || from + any_candidate < i || any_candidate >= to - from || (candidate[any_candidate] & (BEGINS - 1)) == 0)))
			COPIES_MEANS(keeps(any_candidate < 0 || from + any_candidate < i + most || any_candidate >= to - from || candidate[any_candidate] == 0))
			lessens(begins)
		)
			candidate[i - from + __builtin_ctzll(begins)] = BEGINS;
		uint64_t others = (~(long_a | long_l) | (long_a & first_a) | (long_l & first_l)) & valid;
		for (; others; others &= others - 1)
		LOOP(
			writes(others, bytes(places, sizeof(uint32_t) << LAST_BITS), whole(candidate))
			keeps(others >> most == 0)
			COPIES_MEANS(keeps(CANDIDATES_RIGHT(values, candidate)))
			COPIES_MEANS(keeps(any_candidate < 0 || from + any_candidate < i || from + any_candidate >= i + most || !(others >> (from + any_candidate - i) & 1) || (candidate[any_candidate] & (BEGINS - 1)) == 0))
			COPIES_MEANS(keeps(any_candidate < 0 || from + any_candidate < i + most || any_candidate >= to - from || candidate[any_candidate] == 0))
			lessens(others)
		)
		{
			const size_t at = i + __builtin_ctzll(others);
			candidate[at - from] |= look_up(values, places, number_of(load(values + at), bits_for(n)), at, n);
		}
	}
}

/* What a new pixel costs: its entry in the cache, or all of its values
 * Proof: any-loads */
INLINE unsigned
pixel_cost(const Ways *ways, uint32_t v, int cached, unsigned known)
PROMISE(
	needs(object(ways, sizeof(Ways)) && (cached == 0 || (cached >= 7 && cached <= CACHE_BITS)))
	writes()
)
{
	const uint16_t *const cost_of = ways->cost_of;
	unsigned price = any_at(&cost_of[v >> 8 & 255]);
	if (cached) {
		const unsigned entry = any_at(&cost_of[GREENS + cache_entry(v, 32 - cached)]), hit = -(known & 1);
		price += any_at(&cost_of[REDS + (v >> 16 & 255)]) + any_at(&cost_of[BLUES + (v & 255)]) + any_at(&cost_of[ALPHAS + (v >> 24)]);
		price ^= (price ^ entry) & hit;
	}
	return price;
}

/* What a distance costs, from its code. Proof: any-loads */
INLINE unsigned
far_cost(const Ways *ways, unsigned code)
PROMISE(
	needs(object(ways, sizeof(Ways)) && code >= 1 && code <= VP8L_AREA + NEAR_CODES)
	writes()
	gives(returned <= 65535 + 16 * 32)
)
{
	unsigned more;
	const unsigned symbol = prefix_of(code, &more);
	return any_at(&ways->cost_of[FARS + symbol % DISTANCES]) + 16 * more;
}

/* A step of this length to a pixel, if that is cheaper than what is known */
INLINE int
step_to(Ways *ways, unsigned to, unsigned length, unsigned price, uint32_t distance COPIES_MEANS(, const uint32_t *values, int64_t limit))
PROMISE(
	needs(object(ways, sizeof(Ways)) && to < WAYS)
	writes(ways->cost[to], ways->step[to] COPIES_ALSO(WAY_NOTES))
	COPIES_MEANS(needs(BLOCK_RIGHT(values) && WAYS_SAY(ways, values) && GOAL_SAYS(ways) && STEP_IS(values, to, length, distance)))
	COPIES_MEANS(gives(WAYS_SAY(ways, values) && GOAL_SAYS(ways) && WAYS_FOR(before(ways_start), before(ways_n), before(ways_m), before(ways_w))))
	COPIES_MEANS(gives(ways_goal == (returned && to >= ways_m && (int64_t) price - 16 * (int64_t) (to - ways_m) < limit ? to : before(ways_goal))))
)
{
	const unsigned old = ways->cost[to];
	const int less = price < old;
	ways->cost[to] = less ? price : old;
	ways->step[to] = less ? (length - 1) << STEP_BITS | distance : ways->step[to];
	COPIES_MEANS(
		__CPROVER_assert(ways->cost[to] <= old && (!less || ways->cost[to] != (uint32_t) NEVER),
			"a cheaper step has a finite cost and replaces the old one");
		if (less && to >= ways_m && (int64_t) price - 16 * (int64_t) (to - ways_m) < limit)
			ways_goal = to;
	)
	return less;
}

/* Did no step reach any of these four places? */
INLINE int
all_never(const uint32_t *cost)
PROMISE(
	needs(object(cost, 4 * sizeof(uint32_t)))
	writes()
)
{
	return wasm_i32x4_all_true(wasm_i32x4_eq(load(cost), wasm_i32x4_splat(NEVER)));
}

/* Fill a list with 0, or with NEVER. */
INLINE void
fill_words(uint32_t *p, int byte, size_t n)
PROMISE(
	needs(object(p, sizeof(uint32_t) * n) && n >= 1 && n <= WAYS && (byte == 0 || byte == 255))
	writes(bytes(p, sizeof(uint32_t) * n))
	COPIES_MEANS(gives(any_end < 0 || (size_t) any_end >= n || p[any_end] == (byte ? (uint32_t) NEVER : 0)))
)
{
	memset(p, byte, sizeof(*p) * n);
}

/* A fixed frame is small in CBMC. Check one arbitrary word past
 * the requested prefix so that the rest of the array survives. */
#ifdef COPIES_SAYS
#define WAY_WATCH ((unsigned) any_end & (WAYS - 1))
#define KEPT_AFTER(p, n) (WAY_WATCH < (n) || (p)[WAY_WATCH] == before((p)[WAY_WATCH]))
#endif

/* The same at the beginning of a list for all ways. Its size is constant, which makes proofs much smaller. */
INLINE void
fill_first(uint32_t *p, int byte, size_t n)
PROMISE(
	needs(object(p, sizeof(uint32_t) * WAYS) && n >= 1 && n <= WAYS && (byte == 0 || byte == 255))
	writes(bytes(p, sizeof(uint32_t) * WAYS))
	COPIES_MEANS(gives(KEPT_AFTER(p, n)))
	COPIES_MEANS(gives(any_end < 0 || (size_t) any_end >= n || p[any_end] == (byte ? (uint32_t) NEVER : 0)))
)
{
	fill_words(p, byte, n);
}

/* No place of a block is reached yet. So many pixels behind it can be the end of a copy.
 * The table of candidates is in the same allocation as the search. Check
 * that initializing the two prefixes preserves every possible candidate.
 * Meaning: separate; parts 3; batch 24 */
INLINE void
begin_ways(Ways *ways, unsigned m, size_t behind COPIES_MEANS(, const uint32_t *values, size_t start, size_t n, unsigned w))
PROMISE(
	needs(object(ways, sizeof(Ways)) && m >= 1 && m <= BLOCK && behind <= LENGTH_MAX)
	writes(bytes(ways->cost, sizeof(ways->cost)), bytes(ways->step, sizeof(ways->step)) COPIES_ALSO(WAY_NOTES ALSO(candidates_say)))
	COPIES_MEANS(needs(HAS_VALUES(values, n) && start < n && m <= n - start && w >= 1 && w <= 8192 && behind == (n - start - m < LENGTH_MAX ? n - start - m : LENGTH_MAX)))
	COPIES_MEANS(needs(candidates_from <= start && start + m - candidates_from <= BLOCK && CANDIDATES_SAY(values, ways->candidate, candidates_from, start + m, n)))
	COPIES_MEANS(gives(CANDIDATES_SAY(values, ways->candidate, candidates_from, start + m, n)))
	COPIES_MEANS(gives(KEPT_AFTER(ways->step, m + 1) && KEPT_AFTER(ways->cost, m + behind + 4)))
	COPIES_MEANS(gives(WAYS_SAY(ways, values) && GOAL_SAYS(ways) && WAYS_FOR(start, n, m, w) && ways_goal == m))
)
{
	COPIES_MEANS(ways_start = start, ways_n = n, ways_m = m, ways_w = w, ways_goal = m;)
	fill_first(ways->cost, 255, m + behind + 4);
	fill_first(ways->step, 0, m + 1);
}

/* All ways lead through this pixel of the block, or begin here. */
INLINE void
pass_on(Ways *ways, unsigned to, uint32_t price COPIES_MEANS(, const uint32_t *values))
PROMISE(
	needs(object(ways, sizeof(Ways)) && to < WAYS)
	writes(ways->cost[to] COPIES_ALSO(WAY_NOTES))
	COPIES_MEANS(needs(BLOCK_RIGHT(values) && WAYS_SAY(ways, values) && GOAL_SAYS(ways) && to <= ways_m))
	COPIES_MEANS(gives(WAYS_SAY(ways, values) && GOAL_SAYS(ways) && WAYS_FOR(before(ways_start), before(ways_n), before(ways_m), before(ways_w)) && ways_goal == before(ways_goal)))
)
{
	ways->cost[to] = price;
}

/* Find the cheapest way through the pixels from `start` to `end`, which are in
 * the block that begins at `base`. The result is how far it goes, or 0 if
 * nothing is left over for more comparisons. The last
 * copy can end behind them, and then each pixel there counts as one bit.
 * Proof: any-loads
 * Meaning: any-loads; closed-tables; separate; tables; parts 6; batch 18 */
STEP unsigned
cheapest_way(Ways *ways, const uint32_t *values, const uint8_t *above, const uint8_t *left, const uint8_t *known, int cached,
	size_t base, size_t start, size_t end, size_t n, unsigned w, int effort, int outside, unsigned *may_compare)
PROMISE(
	needs(object(may_compare, sizeof(unsigned)))
	needs(object(ways, sizeof(Ways)) && HAS_VALUES(values, n) && BOTH_MASKS(above, left, n) && KNOWN_BITS(known, n))
	needs(cached == 0 || (cached >= 7 && cached <= CACHE_BITS))
	needs(base <= start && start < end && end <= n && end - base <= BLOCK && w >= 1 && w <= 8192)
	writes(*may_compare, bytes(ways->cost, sizeof(ways->cost)), bytes(ways->step, sizeof(ways->step)), bytes(ways->longs, sizeof(ways->longs)) COPIES_ALSO(WAY_NOTES))
	gives(!returned || (returned >= end - start && returned <= BLOCK + LENGTH_MAX))
	COPIES_MEANS(needs(MASK_SAYS(above, values, n, w) && MASK_SAYS(left, values, n, 1) && CANDIDATES_SAY(values, ways->candidate, base, end, n)))
	COPIES_MEANS(gives(WAYS_SAY(ways, values) && GOAL_SAYS(ways) && WAYS_FOR(start, n, end - start, w) && (!returned || returned == ways_m || returned == ways_goal)))
)
{
	const unsigned m = end - start;
	const uint32_t *const candidate = ways->candidate + (start - base);
	const uint16_t *const cost_of = ways->cost_of;
	const uint32_t *const cost = ways->cost, *const step = ways->step;
	const size_t behind_block = n - end < LENGTH_MAX ? n - end : LENGTH_MAX;
	begin_ways(ways, m, behind_block COPIES_MEANS(, values, start, n, w));
	unsigned farthest = 0, goal = m;    /* the end of any copy so far, and of the best way */
	/* In a pattern, all pixels have the same distance. So where a copy with it
	 * ends is known: for the last candidates, and for the near distances.
	 * And a later one with the same end is only of interest behind a copy.
	 * If several distances take turns, their ends are forgotten, and pixels are
	 * compared again and again. That is rare, so there only is a limit. */
	uint32_t same = 0, longer = 0, joined = 0;
	unsigned same_end = 0, longer_end = 0, joined_end = 0, may_join = JOINED * m + LENGTH_MAX, near_end[7] = { 0 }, left_over = *may_compare, tries = 0;
	const int few = n <= FEW_INDICES, near_places = !cached && effort >= ALL_PLACES && w > SLANTED, long_places = !cached && effort >= LONG_PLACES;
	int64_t least = INT64_MAX;
	pass_on(ways, 0, 0 COPIES_MEANS(, values));
	for (unsigned at = 0; at < m; at++)
	LOOP(
		writes(at, farthest, goal, least, left_over, tries, same, same_end, longer, longer_end, joined, joined_end, may_join, whole(near_end), bytes(ways->longs, sizeof(ways->longs)), bytes(ways->cost, sizeof(ways->cost)), bytes(ways->step, sizeof(ways->step)) COPIES_ALSO(WAY_NOTES))
		keeps(at <= m && farthest <= BLOCK + LENGTH_MAX && goal >= m && goal <= BLOCK + LENGTH_MAX)
		keeps(same_end <= n - start && same_end <= BLOCK + LENGTH_MAX)
		keeps(longer_end <= n - start && longer_end <= BLOCK + LENGTH_MAX)
		keeps(joined_end <= n - start && joined_end <= BLOCK + LENGTH_MAX)
		keeps(every(k_, 7, near_end[k_] <= n - start && near_end[k_] <= BLOCK + LENGTH_MAX))
		COPIES_MEANS(keeps(WAYS_SAY(ways, values) && GOAL_SAYS(ways) && WAYS_FOR(start, n, m, w) && ways_goal == goal))
		COPIES_MEANS(keeps(GOES_ON(values, start, at, same_end, same) && GOES_ON(values, start, at, longer_end, longer) && GOES_ON(values, start, at, joined_end, joined)))
		COPIES_MEANS(keeps(NEAR_STAYS(values, start, at, near_end, w)))
		lessens(m - at)
	)
	{
		const uint32_t now = any_at(&cost[at]);
		if (now == (uint32_t) NEVER) {
			while (at + 5 < m && all_never(cost + at + 1))
			LOOP(writes(at) keeps(at >= entered(at) && at < m) lessens(m - at))
				at += 4;
			continue;
		}
		/* Runs are only of interest where they begin, or behind a copy. */
		const int arrived = !at || any_at(&step[at]);
		const uint32_t mark = surely_at(&candidate[at]) | (arrived ? BEGINS : 0);
		if (!mark && at >= farthest) {
			/* All ways come here, so what the next pixels cost doesn't matter. */
			unsigned next = at + 1;
			while (next + 4 <= m && !wasm_v128_any_true(load(candidate + next)))
			LOOP(writes(next) keeps(next > at && next <= m) lessens(m - next))
				next += 4;
			while (next < m && !any_at(&candidate[next]))
			LOOP(writes(next) keeps(next > at && next <= m) lessens(m - next))
				next++;
			pass_on(ways, next, now COPIES_MEANS(, values));
			at = next - 1;
			continue;
		}
		const size_t i = start + at;
		const uint32_t v = any_at(&values[i]);
		const unsigned price = now + pixel_cost(ways, v, cached, any_at(&known[i / 8]) >> i % 8);
		if (!mark || (outside && !(mark & BEGINS) && at < farthest)) {
			step_to(ways, at + 1, 1, price, 0 COPIES_MEANS(, values, INT64_MIN));
			continue;
		}
		tries++;
		const unsigned a = run_of(above, i COLORS_MEANS(, n)), l = run_of(left, i COLORS_MEANS(, n)), run = a >= l ? a : l;
		if (run < WHOLE_RUN)
			step_to(ways, at + 1, 1, price, 0 COPIES_MEANS(, values, INT64_MIN));
#define COMPARE(from, distance, most) ({ \
		const unsigned most_ = (most) < left_over ? (most) : left_over, equal_ = most_ ? equal_places(values, left, from, (from) - (distance), most_) : 0; \
		left_over -= cached ? equal_ : equal_ / 2; \
		equal_; \
	})
#define COPY_TO(pixels, price, distance) ({ \
		const unsigned pixels_ = (pixels), to = at + pixels_; \
		const unsigned sum = now + (price) + length_cost(ways, pixels_); \
		const int less = step_to(ways, to, pixels_, sum, distance COPIES_MEANS(, values, least)); \
		farthest = to > farthest ? to : farthest; \
		if (__builtin_expect(to >= m, 0) && less && (int64_t) sum - 16 * (int64_t) (to - m) < least) \
			least = (int64_t) sum - 16 * (int64_t) (to - m), goal = to; \
	})
		if (run >= 2)
			COPY_TO(run, any_at(&cost_of[a >= l ? FARS : FARS + 1]), a >= l ? w : 1);
		const unsigned most = n - i < LENGTH_MAX ? n - i : LENGTH_MAX;
		if (run >= JOIN_RUN && at + run < m) {
			const uint32_t distance = any_at(&candidate[at + run]) & (BEGINS - 1);
			if (distance > 1 && distance != w && distance <= i) {
				const int known_end = distance == joined && at + run < joined_end;
				int longer_than_run = known_end && arrived;
				if (!known_end && may_join >= LENGTH_MAX + JOIN_TRY && v == any_at(&values[i - distance]) && any_at(&values[i + run]) == any_at(&values[i + run - distance])) {
					const unsigned equal = equal_places(values, left, i, i - distance, most);
					may_join -= equal + JOIN_TRY;
					joined = distance, joined_end = at + equal;
					longer_than_run = equal > run;
				}
				if (longer_than_run)
					COPY_TO(joined_end - at, far_cost(ways, distance_code(distance, w)) + JOIN_COST, distance);
			}
		}
		if (near_places && run < NEAR_RUN && i > 2 * w + 2) {
			tries++;
			for (unsigned places = find_near(values, i, w); places; places &= places - 1)
			LOOP(
				writes(places, farthest, goal, least, left_over, whole(near_end), bytes(ways->cost, sizeof(ways->cost)), bytes(ways->step, sizeof(ways->step)) COPIES_ALSO(WAY_NOTES))
				keeps(places >> 7 == 0 && farthest <= BLOCK + LENGTH_MAX && goal >= m && goal <= BLOCK + LENGTH_MAX)
				keeps(every(k_, 7, near_end[k_] <= n - start && near_end[k_] <= BLOCK + LENGTH_MAX))
				COPIES_MEANS(keeps(WAYS_SAY(ways, values) && GOAL_SAYS(ways) && WAYS_FOR(start, n, m, w) && ways_goal == goal))
				COPIES_MEANS(keeps(NEAR_STAYS(values, start, at, near_end, w)))
				lessens(places)
			)
			{
				const int k = __builtin_ctz(places);
				const uint32_t near = near_distance(k, w);
				COPIES_MEANS(near_known(values, near_end, n, start, at, w, k, near);)
				const int known_end = at + 2 <= near_end[k];
				if (known_end && !arrived)
					continue;
				if (!known_end)
					PUT_NUMBER(near_end[k], at + COMPARE(i, near, most));
				if (near_end[k] > at + run)
					COPY_TO(near_end[k] - at, far_cost(ways, near_codes[k]), near);
			}
		}
		if (long_places && run < LONG && i + LONG <= n) {
			tries++;
			const uint32_t distance = look_up(values, ways->longs, few ? long_number(values + i) : change_number(values, left, i), i, n);
			const int known_end = distance == longer && at + 4 <= longer_end;
			if (distance && (!known_end || arrived)) {
				if (!known_end)
					longer = distance, longer_end = at + COMPARE(i, distance, most);
				if (longer_end > at + run)
					COPY_TO(longer_end - at, far_cost(ways, distance_code(distance, w)), distance);
			}
		}
		const uint32_t distance = mark & (BEGINS - 1);
		if (!distance || distance > i || i + 4 > n)
			continue;
		const int known_end = distance == same && at + 4 <= same_end;
		if (known_end && !arrived)
			continue;
		/* A copy that isn't longer than another one hardly ever helps, unless a third one ends here. */
		const size_t behind = start + farthest;
		if (at < farthest && !arrived && (behind >= n || distance > behind || any_at(&values[behind]) != any_at(&values[behind - distance])))
			continue;
		COPIES_MEANS(candidate_at(values, ways->candidate, base, end, n, start - base + at);)
		if (!known_end)
			same = distance, same_end = at + 4 + COMPARE(i + 4, distance, most - 4);
		const unsigned length = same_end - at;
		if (length > run)
			COPY_TO(length, far_cost(ways, distance_code(distance, w)), distance);
#undef COPY_TO
#undef COMPARE
	}
	/* With a cache, only the comparisons count. */
	const unsigned work = cached ? 0 : tries * TRY;
	left_over = left_over > work ? left_over - work : 0;
	*may_compare = left_over;
	if (!left_over)
		return 0;
	/* A way of pixels ends there, too. */
	const uint32_t last = any_at(&cost[m]);
	return last != (uint32_t) NEVER && last <= least ? m : goal;
}

#ifdef COPIES_SAYS
/* Each step ends behind the one before, which has a larger number. */
anything(any_step);
/* It begins there, and is a new pixel or a copy. These steps go to route_goal. */
static unsigned route_steps, route_goal;
/* A returned position is either the end of the block, or a step with
 * a finite cost beyond it. Open that fact once, before walking back.
 * The route can then be read without the state of the cost search. */
static void
goal_ready(const Ways *ways, unsigned goal)
PROMISE(
	needs(object(ways, sizeof(Ways)) && BLOCK_IS && GOAL_SAYS(ways))
	needs(goal == ways_m || goal == ways_goal)
	writes()
	gives(REACHED(ways, goal))
)
{
	(void) ways, (void) goal;
}

/* For any one step, keep both ends while building the route backwards. */
static unsigned route_end, route_begin, route_length;
#define ROUTE_NOTES route_steps, route_goal, route_end, route_begin, route_length ALSO(route_says)
#define ROUTE_FROM(ways, k) ((k) + 1 < (int) route_steps ? (ways)->route[(k) + 1] : 0)
#define STEP_SAYS(ways, values, from, end) ((from) < (end) && (end) < WAYS && (end) - (from) == STEP_LONG(ways, end) && WAY_TO(ways, values, end))
/* Walking backwards needs the positions and the lengths. The table
 * still says what each step copies. route_step selects that fact for
 * the step the caller is about to emit. Only the goal can lie beyond
 * the block. Its cost was checked before the walk. */
#define STEP_ENDS(ways, count, next, goal) (route_end == (ways)->route[any_step] && route_end < WAYS && \
	route_begin == (any_step + 1 < (int) (count) ? (ways)->route[any_step + 1] : (next)) && route_begin < route_end && \
	route_length == STEP_LONG(ways, route_end) && route_begin == route_end - route_length && \
	(route_end <= ways_m || route_end == (goal)))
#define ROUTE_RIGHT(ways) ((ways)->route[0] == route_goal && route_goal < WAYS && REACHED(ways, route_goal) && \
	whichever(any_step, (int) route_steps, STEP_ENDS(ways, route_steps, 0, route_goal)))
#define ROUTE_SAYS(ways, values, steps, goal) (WAYS_SAY(ways, values) && CLOSED(route_says, ROUTE_RIGHT(ways)) && route_steps == (steps) && route_goal == (goal))

/* Proof: choose */
static void
route_step(const Ways *ways, unsigned steps, unsigned k, const uint32_t *values)
PROMISE(
	needs(object(ways, sizeof(Ways)) && steps >= 1 && steps <= BLOCK + 2 && k < steps && BLOCK_RIGHT(values))
	needs(ROUTE_SAYS(ways, values, steps, route_goal) && choose(any_step, k))
	writes()
	gives(STEP_SAYS(ways, values, ROUTE_FROM(ways, (int) k), ways->route[k]) && (k || ways->route[k] == route_goal))
)
{
	(void) steps;
	way_to(ways, values, ways->route[k]);
}
#endif

/* Find the ends of the steps to this pixel. The result is their number. Meaning: separate; z3 */
STEP unsigned
find_route(Ways *ways, unsigned goal COPIES_MEANS(, const uint32_t *values))
PROMISE(
	needs(object(ways, sizeof(Ways)) && goal >= 1 && goal < WAYS)
	writes(bytes(ways->route, sizeof(ways->route)) COPIES_ALSO(ROUTE_NOTES))
	gives(returned >= 1 && returned <= BLOCK + 2)
	COPIES_MEANS(needs(BLOCK_RIGHT(values) && WAYS_SAY(ways, values) && REACHED(ways, goal)))
	COPIES_MEANS(gives(ROUTE_SAYS(ways, values, returned, goal)))
)
{
	unsigned found = 0, at = goal;
	/* A block has room for all of them, but a proof can't know this. */
	do
	LOOP(
		writes(found, at, bytes(ways->route, sizeof(ways->route)) COPIES_ALSO(route_begin, route_end, route_length))
		keeps(found < BLOCK + 2 && at >= 1 && at < WAYS)
		COPIES_MEANS(keeps(found ? found + at <= ways_m && ways->route[0] == goal : at == goal))
		COPIES_MEANS(keeps(whichever(any_step, (int) found, STEP_ENDS(ways, found, at, goal))))
		lessens(BLOCK + 2 - found)
	)
	{
		COPIES_MEANS(way_to(ways, values, at); if (any_step == (int) found) route_end = at;)
		ways->route[found++] = at;
		const unsigned length = (ways->step[at] >> STEP_BITS) + 1;
		at = length < at ? at - length : 0;
		COPIES_MEANS(if (any_step == (int) found - 1) route_begin = at, route_length = length;)
	} while (at && found < BLOCK + 2);
	COPIES_MEANS(route_steps = found, route_goal = goal;)
	return found;
}

/* Add the items for these steps from pixel `start` on. The result is how many
 * they are: up to seven for each.
 * Meaning: closed-tables */
STEP size_t
add_route(const Ways *ways, unsigned steps, const uint32_t *values, const uint8_t *known, const Tokens *t, Spot *place, Segment *list,
	Item *items, size_t count, size_t start, size_t n, unsigned w)
PROMISE(
	needs(object(ways, sizeof(Ways)) && steps >= 1 && steps <= BLOCK + 2 && HAS_VALUES(values, n) && KNOWN_BITS(known, n) && w >= 1 && w <= 8192)
	needs(TOKENS(t) && PLACE(place, list) && start < n)
	needs(object(items, sizeof(Item) * (COPY_ITEMS * (size_t) steps + SLACK)))
	writes(PLACE_MOVES(place), whole(list), bytes_from(items) COPIES_ALSO(TOKEN_NOTES))
	gives(returned <= COPY_ITEMS * (size_t) steps && place->count <= place->room)
	COPIES_MEANS(needs(t->each == 1 && count <= MOST_BUFFER / 2 && BLOCK_IS && WAYS_FOR(start, n, ways_m, w) && ROUTE_SAYS(ways, values, steps, route_goal)))
	COPIES_MEANS(needs(TOKENS_SAY(values, n, w) && SAID(start, count)))
	COPIES_MEANS(gives(TOKENS_SAY(values, n, w) && SAID(start + route_goal, count + returned) && TOKEN_STAYS(count) && WORD_KEPT(items, count)))
)
{
	const int each = t->each, shift = t->shift;
	Item *to = items;
	unsigned last = 0, left = steps;
	while (left)
	LOOP(
		writes(left, last, to, PLACE_MOVES(place), whole(list), bytes_from(items) COPIES_ALSO(TOKEN_NOTES))
		keeps(left <= steps && last < WAYS && place->count <= place->room)
		keeps(together(to, items) && moved(to, items) % sizeof(Item) == 0 && moved(to, items) <= sizeof(Item) * COPY_ITEMS * (size_t) (steps - left))
		COPIES_MEANS(keeps(TOKENS_SAY(values, n, w) && SAID(start + last, count + moved(to, items) / sizeof(Item)) && WORD_KEPT(items, count) && last == (left < steps ? ways->route[left] : 0) && (left || last == route_goal)))
		COPIES_MEANS(keeps(entered(token_there) ? token_there && token_items == entered(token_items) && token_word == entered(token_word) : !token_there || (size_t) any_item >= count))
		lessens(left)
	)
	{
		remember(to, items);
		left--;
		COPIES_MEANS(route_step(ways, steps, left, values);)
		COPIES_MEANS(const Item *const token = to;)
		const unsigned end = ways->route[left] % WAYS;
		const uint32_t distance = ways->step[end] & ((1 << STEP_BITS) - 1);
		const size_t i = start + last;
		note_token(place, list, i, count + (to - items));
		if (distance) {
			PUT_NUMBER(to, ADD_COPY(to, 1 + (end - last - 1) % LENGTH_MAX, distance, distance == w ? 1 : distance == 1 ? 2 : distance_code(distance, w)));
		}
		else if (i < n) {
			const uint32_t v = values[i];
			const uint64_t hit = each == 1 ? 0 : -(uint64_t) (known[i / 8] >> i % 8 & 1), pixel = spread(v);
			const uint64_t some = pixel ^ ((pixel ^ ITEM(GREENS + cache_entry(v, shift))) & hit);
			memcpy(to, &some, 8);
			to += hit ? 1 : each;
			COPIES_MEANS(say_pixel(values, token, n, w);)
		}
		last = end;
	}
	return to - items;
}

/* From pixel i on, the quick search takes the place of the careful one. It
 * knows no places yet, and needs the cache that a decoder has there. */
STEP void
search_quickly(Drawing *d, const uint32_t *values, const uint8_t *left, size_t i)
PROMISE(
	needs(object(d, sizeof(Drawing)) && EACH_AND_SHIFT(d->t) && HAS_VALUES(values, i + 1) && object(left, MASK(i)))
	writes(bytes(d->t.cache, sizeof(d->t.cache)), bytes(d->places, sizeof(d->places)), bytes(d->longs, sizeof(d->longs)) COPIES_MEANS(ALSO(counts_say)))
	/* The decoder cache changes, but the frequencies of the earlier tokens stay. */
	COPIES_MEANS(needs(CLOSED(counts_say, COUNTS_RIGHT(d->t.uses))) gives(CLOSED(counts_say, COUNTS_RIGHT(d->t.uses))))
)
{
	see_copy(d->t.cache, d->t.shift, values, left, 0, i);
	memset(d->places, 0, sizeof(d->places));
	memset(d->longs, 0, sizeof(d->longs));
}

/* How many pixels equal neither neighbor, up to 55 more or less */
STEP size_t
fresh_from(const uint8_t *above, const uint8_t *left, size_t from, size_t to)
PROMISE(
	needs(from < to && to <= VP8L_AREA && BOTH_MASKS(above, left, to))
	writes()
	gives(returned <= to - from + WORD_BITS)
)
{
	size_t fresh = 0;
	const size_t begin = from / 8 * 8;
	for (size_t i = begin; i + WORD_BITS <= to; i += WORD_BITS)
	LOOP(writes(i, fresh) keeps(i >= begin && i <= to && i % 8 == 0 && fresh <= i - begin) lessens(to - i))
		fresh += __builtin_popcountll(~(word_at(above, i) | word_at(left, i)) & (((uint64_t) 1 << WORD_BITS) - 1));
	return fresh;
}

/* The highest effort for which the work that is left is enough for all blocks to
 * come, if they take as much for each new pixel as those before */
INLINE int
effort_for(const Work *work)
PROMISE(
	needs(object(work, sizeof(Work)))
	writes()
	gives(returned >= QUICK && returned <= ALL_PLACES)
)
{
	int effort = work->most & ALL_PLACES;
	while (effort > QUICK && (uint64_t) work->left_over * 16 * work->seen < work->spent * parts[effort] * (work->fresh + 1))
	LOOP(writes(effort) keeps(effort >= QUICK && effort <= ALL_PLACES) lessens(effort))
		effort--;
	return effort;
}

/* Remember what a block took. */
INLINE void
note_work(Work *work, int effort, unsigned done, size_t fresh)
PROMISE(
	needs(object(work, sizeof(Work)) && effort > QUICK && effort <= ALL_PLACES)
	writes(work->spent, work->seen)
)
{
	work->spent += done * 16ull / parts[effort];
	work->seen += fresh;
}

#define ROUTE_ITEMS (COPY_ITEMS * (size_t) (BLOCK + 2) + SLACK)
/* The same as find_some_copies() with the cheapest way for each block. It can
 * give up, and then it ends early.
 * Meaning: closed-tables */
STEP size_t
find_cheapest_copies(Ways *ways, Work *work, const uint32_t *values, const uint8_t *above, const uint8_t *left, const uint8_t *known, Drawing *d, Segment *list,
	Item *items, size_t room, size_t *count, size_t i, size_t n, int w)
PROMISE(
	needs(object(ways, sizeof(Ways)) && object(work, sizeof(Work)) && HAS_VALUES(values, n) && BOTH_MASKS(above, left, n) && KNOWN_BITS(known, n) && w >= 1 && w <= 8192 && i <= n + LENGTH_MAX)
	needs(object(d, sizeof(Drawing)) && EACH_AND_SHIFT(d->t) && LIST(&d->place, list))
	needs(room <= MOST_BUFFER / sizeof(Item) && object(items, sizeof(Item) * room) && object(count, sizeof(size_t)) && *count <= room)
	writes(whole(ways), *work, bytes(d->t.cache, sizeof(d->t.cache)), bytes(d->t.uses, sizeof(d->t.uses)), bytes(d->places, sizeof(d->places)), bytes(d->longs, sizeof(d->longs)), PLACE_MOVES(&d->place), whole(list), whole(items) COPIES_ALSO(TOKEN_NOTES) COPIES_ALSO(COUNT_NOTES) COPIES_ALSO(CANDIDATE_NOTES) COPIES_ALSO(WAY_NOTES) COPIES_ALSO(ROUTE_NOTES), *count)
	gives(*count <= room && returned <= n + LENGTH_MAX && d->place.count <= d->place.room)
	COPIES_MEANS(needs(d->t.each == 1 && MASK_SAYS(above, values, n, (unsigned) w) && MASK_SAYS(left, values, n, 1)))
	COPIES_MEANS(needs(TOKENS_SAY(values, n, (unsigned) w) && SAID(i, *count) && WORD_KEPT(items, 0) && i <= n && COUNTS_SAY(d->t.uses, *count) && COUNTED_KEPT(items, 0)))
	COPIES_MEANS(gives(TOKENS_SAY(values, n, (unsigned) w) && SAID(returned, *count) && WORD_KEPT(items, 0) && returned <= n && COUNTS_SAY(d->t.uses, *count) && COUNTED_KEPT(items, 0)))
)
{
	const int cached = d->t.each == 1 ? 0 : 32 - d->t.shift;
	size_t all = *count;
	while (i < n && room - all >= ROUTE_ITEMS)
	LOOP(
		writes(i, all, *work, whole(ways), bytes(d->t.cache, sizeof(d->t.cache)), bytes(d->t.uses, sizeof(d->t.uses)), bytes(d->places, sizeof(d->places)), bytes(d->longs, sizeof(d->longs)), PLACE_MOVES(&d->place), whole(list), whole(items) COPIES_ALSO(TOKEN_NOTES) COPIES_ALSO(COUNT_NOTES) COPIES_ALSO(CANDIDATE_NOTES) COPIES_ALSO(WAY_NOTES) COPIES_ALSO(ROUTE_NOTES))
		keeps(i <= n + LENGTH_MAX && all <= room && d->place.count <= d->place.room)
		COPIES_MEANS(keeps(TOKENS_SAY(values, n, (unsigned) w) && SAID(i, all) && WORD_KEPT(items, 0) && i <= n && COUNTS_SAY(d->t.uses, all) && COUNTED_KEPT(items, 0)))
		lessens(n + LENGTH_MAX - i)
	)
	{
		const size_t base = i / BLOCK * BLOCK, end = n - base < BLOCK ? n : base + BLOCK;
		size_t fresh = 0;
		int effort = ALL_PLACES;
		if (!cached) {
			effort = effort_for(work);
			fresh = fresh_from(above, left, i, end);
			work->fresh -= fresh < work->fresh ? fresh : work->fresh;
			if (effort == QUICK) {
				if (!work->quick)
					search_quickly(d, values, left, i);
				work->quick = 1;
				i = find_some_copies(values, above, left, d, list, items, room, &all, i, end, n, w, 0);
				continue;
			}
		}
		const unsigned before = work->left_over;
		find_candidates(values, above, left, ways->places, ways->candidate, base, end, n);
		const unsigned goal = cheapest_way(ways, values, above, left, known, cached, base, i, end, n, w, effort, work->outside, &work->left_over);
		if (!goal) {
			search_quickly(d, values, left, i);
			work->gave_up = 1;
			break;
		}
		if (!cached)
			note_work(work, effort, before - work->left_over, fresh);
		COPIES_MEANS(goal_ready(ways, goal);)
		const unsigned ends = find_route(ways, goal COPIES_MEANS(, values));
		const size_t more = add_route(ways, ends, values, known, &d->t, &d->place, list, items + all, all, i, n, w);
		count_items(items + all, more, d->t.uses);
		all += more;
		i = i + goal < n + LENGTH_MAX ? i + goal : n + LENGTH_MAX;
	}
	*count = all;
	return i;
}

/* The most work for a picture of indices */
INLINE unsigned
work_for(size_t n, size_t fresh, enum Effort effort)
{
	const size_t most = n < WORK / WORK_EACH ? n * WORK_EACH : WORK, flat = n * INDEX_HALVES / 2;
	if (most <= flat || fresh >= TOO_MANY_FRESH)
		return 0;
	unsigned work = most - flat;
	const size_t others = n * PIXEL_WORK + fresh * FRESH_WORK;
	if (effort != EFFORT_SMALL && n > LARGE_PICTURE && others < TOO_MUCH_WORK) {
		const unsigned rest = others < WORK_FOR_ALL ? WORK_FOR_ALL - others : 0;
		work = work < rest ? work : rest;
	}
	return fresh <= MANY_FRESH ? work : work / (TOO_MANY_FRESH - MANY_FRESH) * (TOO_MANY_FRESH - fresh);
}

/* Prepare the careful search. The result is whether it is worth its time. */
STEP int
search_carefully(Ways *ways, Work *work, const uint32_t *values, const uint8_t *above, const uint8_t *left, uint8_t *known, Drawing *d, size_t n, enum Effort effort)
PROMISE(
	needs(object(ways, sizeof(Ways)) && object(work, sizeof(Work)) && HAS_VALUES(values, n) && BOTH_MASKS(above, left, n) && KNOWN_BITS(known, n))
	needs(object(d, sizeof(Drawing)) && EACH_AND_SHIFT(d->t))
	writes(whole(ways), *work, whole(known), bytes(d->t.cache, sizeof(d->t.cache)))
)
{
	memset(ways->uses, 0, sizeof(ways->uses));
	const size_t fresh = count_fresh(values, above, left, n, d->t.each == 1 ? 0 : 32 - d->t.shift, d->t.cache, known, ways->uses);
	guess_costs(ways, fresh);
	memset(d->t.cache, 0, sizeof(d->t.cache));
	/* Between many new pixels there are few copies to choose from. But indices
	 * take few bits, so there the short ones matter as well. */
	if (fresh * 3 > (d->t.each == 1 ? 2 * n : n))
		return 0;
	memset(ways->places, 0, sizeof(uint32_t) << bits_for(n));
	memset(ways->longs, 0, sizeof(ways->longs));
	*work = (Work) {
		/* With a cache, the picture isn't large. */
		.left_over = d->t.each == 1 ? work_for(n, fresh, effort) : COMPARED * (unsigned) (n < CAREFUL ? n : CAREFUL),
		.most = n <= FEW_INDICES && fresh <= FEW_FRESH ? ALL_PLACES : LONG_PLACES, .fresh = fresh,
		.outside = effort == EFFORT_FAST && d->t.each == 1,
		/* This is about what drawings take. The first blocks soon outweigh it. */
		.seen = 1000, .spent = 650 * 1000,
	};
	return work->left_over > 0;
}

/* Find more tokens from pixel i on, with room for so many items in all. With
 * `ways` this is the careful search. The result is where the next ones begin.
 * Meaning: closed-tables */
STEP size_t
find_more_tokens(Ways *ways, Work *work, const uint32_t *values, const uint8_t *above, const uint8_t *left, const uint8_t *known, Drawing *d, Segment *list,
	Buffer *items, size_t most, size_t *count, size_t i, size_t n, int w, int predicted)
PROMISE(
	needs(HAS_VALUES(values, n) && BOTH_MASKS(above, left, n) && w >= 1 && w <= 8192 && i <= n + LENGTH_MAX)
	needs(missing(ways) || (object(ways, sizeof(Ways)) && KNOWN_BITS(known, n)))
	needs(object(work, sizeof(Work)))
	needs(object(d, sizeof(Drawing)) && EACH_AND_SHIFT(d->t) && LIST(&d->place, list))
	needs(object(items, sizeof(Buffer)) && BUFFER(items) && object(count, sizeof(size_t)) && *count <= items->room / sizeof(Item) && most >= 1 && most <= ALL_ITEMS((size_t) VP8L_AREA))
	writes(bytes(d->t.cache, sizeof(d->t.cache)), bytes(d->t.uses, sizeof(d->t.uses)), bytes(d->places, sizeof(d->places)), bytes(d->longs, sizeof(d->longs)))
	writes(PLACE_MOVES(&d->place), whole(list), *count COPIES_ALSO(TOKEN_NOTES) COPIES_ALSO(COUNT_NOTES) COPIES_ALSO(CANDIDATE_NOTES) COPIES_ALSO(WAY_NOTES) COPIES_ALSO(ROUTE_NOTES), heap, BUFFER_ALL(items); ways != NULL: whole(ways), *work)
	frees(items->data)
	gives(BUFFER_THEN(items) && *count <= items->room / sizeof(Item) && returned <= n + LENGTH_MAX && d->place.count <= d->place.room)
	gives(items->size % sizeof(Item) == 0 || (i >= n && items->size == before(items->size)))
	COPIES_MEANS(needs(d->t.each == 1 && !predicted && MASK_SAYS(above, values, n, (unsigned) w) && MASK_SAYS(left, values, n, 1)))
	COPIES_MEANS(needs(TOKENS_SAY(values, n, (unsigned) w) && SAID(i, *count) && WORD_KEPT((const Item *) items->data, 0) && i <= n && COUNTS_SAY(d->t.uses, *count) && COUNTED_KEPT((const Item *) items->data, 0)))
	COPIES_MEANS(gives(TOKENS_SAY(values, n, (unsigned) w) && SAID(returned, *count) && WORD_KEPT((const Item *) items->data, 0) && returned <= n && COUNTS_SAY(d->t.uses, *count) && COUNTED_KEPT((const Item *) items->data, 0)))
)
{
	if (i >= n || !reserve_items(items, *count, most + (ways ? ROUTE_ITEMS : 0)))
		return i;
	Item *const to = (Item *) items->data;
	const size_t room = items->room / sizeof(Item);
	return ways ? find_cheapest_copies(ways, work, values, above, left, known, d, list, to, room, count, i, n, w)
		: find_some_copies(values, above, left, d, list, to, room, count, i, n, n, w, predicted);
}

/* Find all tokens of a drawing. Without a list, nobody asks for their tiles.
 * With `careful`, it takes the time for the cheapest way, more or less by the
 * effort. Returns 0 if memory runs out.
 * Meaning: z3 */
static int
find_drawing_tokens(const uint32_t *values, const uint8_t *above, const uint8_t *left, Drawing *d, Segment *list, size_t n, int w, int predicted, int careful, enum Effort effort, Buffer *items)
PROMISE(
	needs(HAS_VALUES(values, n) && BOTH_MASKS(above, left, n) && w >= 1 && w <= 8192)
	needs(object(d, sizeof(Drawing)) && EACH_AND_SHIFT(d->t) && LIST(&d->place, list))
	needs(object(items, sizeof(Buffer)) && BUFFER(items))
	writes(whole(d), whole(list) COPIES_ALSO(TOKEN_NOTES) COPIES_ALSO(COUNT_NOTES) COPIES_ALSO(CANDIDATE_NOTES) COPIES_ALSO(WAY_NOTES) COPIES_ALSO(ROUTE_NOTES), heap, BUFFER_ALL(items))
	frees(items->data)
	gives(BUFFER_THEN(items) && items->size % sizeof(Item) == 0 && (!returned || items->room - items->size >= SLACK * sizeof(Item)))
	gives(d->place.room == before(d->place.room) && d->place.count <= d->place.room)
	COPIES_MEANS(needs(any_symbol < 0 || any_symbol >= COUNTS_ALL || d->t.uses[any_symbol] == 0))
	COPIES_MEANS(needs(d->t.each == 1 && !predicted && MASK_SAYS(above, values, n, (unsigned) w) && MASK_SAYS(left, values, n, 1)))
	COPIES_MEANS(gives(!returned || (TOKENS_SAY(values, n, (unsigned) w) && SAID(n, items->size / sizeof(Item)) && WORD_KEPT((const Item *) items->data, 0) && COUNTS_SAY(d->t.uses, items->size / sizeof(Item)) && COUNTED_KEPT((const Item *) items->data, 0))))
)
{
	size_t count = 0, i = 0;
	COPIES_MEANS(begin_saying(values, n, w); begin_counting(d->t.uses);)
	Ways *ways = NULL;
	uint8_t *known = NULL;
	Work work;
	/* What is left of a prediction has fewer copies that compete. */
	if (!predicted && careful) {
		ways = malloc(sizeof(Ways));
		known = malloc(n / 8 + 16);
	}
	careful = ways && known && search_carefully(ways, &work, values, above, left, known, d, n, effort);
	if (!careful)
		memset(d->places, 0, sizeof(d->places) + sizeof(d->longs));
#define FIND(most) (i = find_more_tokens(careful ? ways : NULL, &work, values, above, left, known, d, list, items, most, &count, i, n, w, predicted), careful = careful && !work.gave_up)
	FIND(FIRST_ITEMS(n));
	FIND(SECOND_ITEMS(n));
	FIND(ALL_ITEMS(n));
	/* The careful search can give up at any time. */
	FIND(ALL_ITEMS(n));
#undef FIND
	free(known);
	free(ways);
	end_segment(&d->place, list, count);
	/* A few can be read behind the end. */
	return i >= n && reserve_items(items, count, count + SLACK);
}

/* In promises: v can have other blocks afterwards, and out has more bytes. */
#define PIXELS_OF(pixels, reach, stride, w, h, n) (object(pixels, sizeof(uint32_t) * (reach)) && VP8L_SIDES(w, h) && \
	(stride) >= (w) && (stride) <= 8192 && (reach) >= (size_t) (w) && (reach) <= VP8L_AREA && (n) >= (size_t) (w) && (n) <= VP8L_AREA)
#define APPENDS(v, out) \
	writes(heap, VP8L_ALL(v); BUFFER_ALL(out)) \
	frees(v->tokens, v->scratch, v->above, v->left, out->data) \
	VP8L_GIVES(v) \
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
#define TILES(tiles, n) (object(tiles, sizeof(Tile) * (n)) && (n) >= 1 && (n) <= MOST_TILES)

/* What is too large isn't better than the simple way. */
#define AT_MOST(out, n) ((out)->size - before((out)->size) <= 4 * (n) + VP8L_MORE)

#ifdef GROUPS_SAYS
/* This is true for any tile of a run that isn't done yet. */
anything(any_tile);
#define SAME_GROUP(tiles, t, distance) ((t) >= (distance) && (tiles)[t].group == (tiles)[(t) - (distance)].group)
#define RUN_RIGHT(tiles, i, end, n, distance) whichever(any_tile, n, any_tile < (i) || any_tile >= (end) || SAME_GROUP(tiles, any_tile, distance))
/* The picture with the groups has the number of a tile in green and red. The reader has done all tiles before i. */
#define GROUP_COLOR(tile) ((uint32_t) (tile).group << 8)
#define GROUPS_READ(i, n, across) (!steps.wrong && steps.part == STEP_GREEN && steps.cache_bits == 0 && steps.done == (uint32_t) (i) && \
	steps.all == (uint32_t) (n) && steps.w == (uint32_t) (across))

/* The same as steps_number(), since a promise can't call it */
#define NUMBER_EXTRA(x) ((x) < 4 ? 0 : ((x) - 2) >> 1)
#define NUMBER_READ(x, bits) (((x) < 4 ? (x) + 1 : ((2 + ((x) & 1)) << NUMBER_EXTRA(x)) + 1) + ((bits) & ((1u << NUMBER_EXTRA(x)) - 1)))

/* Any tile of a run, and the one that it comes from
 * Meaning: choose */
static void
copied_group(const Tile *tiles, int t, int i, int end, int n, int distance)
PROMISE(
	needs(TILES(tiles, n) && t >= i && t < end && end <= n && i >= 0 && distance >= 1)
	GROUPS_MEANS(needs(RUN_RIGHT(tiles, i, end, n, distance) && choose(any_tile, t)))
	writes()
	GROUPS_MEANS(gives(SAME_GROUP(tiles, t, distance)))
)
{
	(void) tiles, (void) t, (void) i, (void) end, (void) n, (void) distance;
}

/* What a reader does with the symbols of a single tile: green, red, blue and alpha */
static void
read_group(uint32_t symbol, uint32_t there)
PROMISE(
	needs(1)
	writes(steps, steps_cache)
	GROUPS_MEANS(
		needs(!steps.wrong && steps.part == STEP_GREEN && steps.cache_bits == 0 && steps.done < steps.all && symbol < LITERALS && there == symbol << 8)
		gives(!steps.wrong && steps.part == STEP_GREEN && steps.cache_bits == 0 && steps.done == before(steps.done) + 1 && steps.all == before(steps.all) && steps.w == before(steps.w))
	)
)
{
	steps_symbol(symbol, 0, 0, there, 0);
	steps_symbol(0, 0, 0, there, 0);
	steps_symbol(0, 0, 0, there, 0);
	steps_symbol(0, 0, 0, there, 0);
}

/* And with those of a copy. The first distances of the format are the tile above and the left one. */
static void
read_groups(uint32_t symbol, uint32_t behind, int far, const Tile *tiles, int i, int run, int n, int across)
PROMISE(
	needs(TILES(tiles, n) && i >= 0 && run >= 1 && run <= n - i && across >= 1 && (far == 0 || far == 1))
	writes(steps, steps_cache)
	GROUPS_MEANS(
		needs(GROUPS_READ(i, n, across) && symbol >= LITERALS && symbol < STEP_CACHED && NUMBER_READ(symbol - LITERALS, behind) == (uint32_t) run)
		needs(i >= (far ? 1 : across) && RUN_RIGHT(tiles, i, i + run, n, far ? 1 : across))
		gives(GROUPS_READ(i + run, n, across))
	)
)
{
	steps_symbol(symbol, 0, behind, 0, 0);
	const uint32_t number = steps_number(far, 0);
	steps_symbol(far, 0, 0, 0, number == 1 ? across : 1);
	for (int k = 0; k < run; k++)
	LOOP(
		writes(k, steps, steps_cache)
		keeps(k >= 0 && k <= run && !steps.wrong && steps.part == (k < run ? STEP_COPY : STEP_GREEN) && steps.cache_bits == 0 && steps.done == (uint32_t) (i + k) && steps.copied == (uint32_t) k)
		keeps(steps.count == (uint32_t) run && steps.all == (uint32_t) n && steps.w == (uint32_t) across && steps.distance == (uint32_t) (far ? 1 : across))
		lessens(run - k)
	)
	{
		copied_group(tiles, i + k, i, i + run, n, far ? 1 : across);
		steps_copy(GROUP_COLOR(tiles[steps.done - steps.distance]), GROUP_COLOR(tiles[steps.done]));
	}
}
#endif

/* The next tiles from i on that all have the group of their left neighbor, or of the one above. `end` is
 * where the last such run ends, so that no tile of it is compared again. */
INLINE int
same_groups(const Tile *tiles, int i, int n, int distance, int *end)
PROMISE(
	needs(TILES(tiles, n) && i >= 0 && i < n && distance >= 1 && object(end, sizeof(int)) && *end >= 0 && *end <= n)
	writes(*end)
	gives(returned >= 0 && returned <= n - i && returned <= LENGTH_MAX && *end >= 0 && *end <= n)
	GROUPS_MEANS(needs(RUN_RIGHT(tiles, i, *end, n, distance)) gives(RUN_RIGHT(tiles, i, *end, n, distance) && (returned == 0 || (i >= distance && returned <= *end - i))))
)
{
	if (i < distance)
		return 0;
	if (*end < i)
		*end = i;
	if (*end == i)
		while (*end < n && tiles[*end].group == tiles[*end - distance].group)
		LOOP(writes(*end) keeps(*end >= i && *end <= n) GROUPS_MEANS(keeps(RUN_RIGHT(tiles, i, *end, n, distance))) lessens(n - *end))
			++*end;
	return *end - i < LENGTH_MAX ? *end - i : LENGTH_MAX;
}

enum { LEAST_GROUPS = 8 };     /* shorter runs take less space tile by tile */

/* The longest run from i on, or 0 if it isn't worth a copy, and whether it is
 * one of left neighbors. */
INLINE int
run_of_groups(const Tile *tiles, int i, int n, int across, int ends[2], int *far)
{
	const int above = same_groups(tiles, i, n, across, &ends[0]), left = same_groups(tiles, i, n, 1, &ends[1]), run = above < left ? left : above;
	*far = above < left;
	return run >= LEAST_GROUPS ? run : 0;
}

/* Count the symbols and distances of the image with the groups. */
static void
count_group_image(const Tile *tiles, int n, int across, uint32_t *uses, uint32_t *fars)
PROMISE(
	needs(TILES(tiles, n) && across >= 1 && object(uses, sizeof(uint32_t) * GREENS) && object(fars, sizeof(uint32_t) * DISTANCES))
	writes(whole(uses), whole(fars))
)
{
	int ends[2] = { 0 };
	for (int i = 0; i < n;)
	LOOP(
		writes(i, whole(ends), whole(uses), whole(fars))
		keeps(i >= 0 && i <= n && ends[0] >= 0 && ends[0] <= n && ends[1] >= 0 && ends[1] <= n)
		lessens(n - i)
	)
	{
		int far = 0;
		unsigned more = 0;
		const int run = run_of_groups(tiles, i, n, across, ends, &far);
		uses[run ? LITERALS + prefix_of(run, &more) : tiles[i].group]++;
		fars[far] += run > 0;
		i += run ? run : 1;
	}
}

/* An image with the group of each tile, of which so many are in a row. Mostly,
 * neighbors have the same one, so runs of them are copies. */
static void
write_group_image(Bits *b, const Tile *tiles, int n, int across)
PROMISE(
	needs(TILES(tiles, n) && across >= 1 && BITS(b, IMAGE_ROOM(n)))
	writes(*b, whole(b->out))
	gives(WROTE(b, IMAGE_ROOM(n) - 8))
	GROUPS_MEANS(writes(steps, steps_cache) gives(GROUPS_READ(n, n, across)))
)
{
	uint32_t uses[GREENS] = { 0 }, fars[DISTANCES] = { 0 }, codes[SYMBOLS] = { 0 }, far_codes[SYMBOLS] = { 0 };
	int ends[2] = { 0 };
	count_group_image(tiles, n, across, uses, fars);
	put(b, 0, 1);              /* no cache */
	spill(b);
	write_token_code(b, uses, GREENS, codes);
	put_zeros(b);
	spill(b);
	if (fars[0] + fars[1])
		write_token_code(b, fars, DISTANCES, far_codes);
	else
		PUT_ZERO(b);
	spill(b);
	Bits t = *b;
	GROUPS_MEANS(steps_begin(0, across, n, 0);)
	/* A copy takes up to 40 bits, but at least the place of eight tiles. */
	for (int i = 0; i < n;)
	LOOP(
		writes(i, t, whole(ends), whole(b->out) GROUPS_ALSO(steps, steps_cache))
		keeps(i >= 0 && i <= n && ends[0] >= 0 && ends[0] <= n && ends[1] >= 0 && ends[1] <= n)
		keeps(i >= 0 && i <= n && t.used <= 7 && GOT(t, b->out, 7 + 15 * (unsigned) i))
		GROUPS_MEANS(keeps(GROUPS_READ(i, n, across) && RUN_RIGHT(tiles, i, ends[0], n, across) && RUN_RIGHT(tiles, i, ends[1], n, 1)))
		lessens(n - i)
	)
	{
		int far = 0;
		unsigned more = 0;
		const int run = run_of_groups(tiles, i, n, across, ends, &far);
		const unsigned symbol = run ? LITERALS + prefix_of(run, &more) : tiles[i].group;
		const uint32_t code = code_at(codes, symbol, SYMBOLS, 15);
		remember(t.out, b->out);
		put(&t, code & 0xffff, code >> 16 & 15);
		if (run) {
			const uint32_t distance = code_at(far_codes, far, SYMBOLS, 15), behind = (run - 1) & ((1u << more) - 1);
			put(&t, behind, more);
			put(&t, distance & 0xffff, distance >> 16 & 15);
			GROUPS_MEANS(read_groups(symbol, behind, far, tiles, i, run, n, across);)
		}
		GROUPS_MEANS(else read_group(symbol, GROUP_COLOR(tiles[i]));)
		spill(&t);
		i += run ? run : 1;
	}
	*b = t;
}

/* ---- Groups of codes for a drawing ---- */

/* Text, icons and smooth areas use other colors and lengths. So the tiles of a
 * drawing can have up to SEVERAL groups of codes. */
enum {
	SEVERAL = 4,
	SEVERAL_TILES = 12,        /* as many are worth another group */
	ROUNDS = 2,                /* how often each tile moves to its best group */
	LEVELS = 128,
	MOST_COST = 224,           /* sixteenths of a bit, for symbols that a group doesn't have yet */
	/* About how much the lengths of the codes take, in the same unit */
	CODE_COST = 16 * 50,
	SYMBOL_COST = 112,
};
typedef struct {
	uint32_t uses[SEVERAL][COUNTS_ALL];
	uint64_t costs[TABLE];     /* of each number: 16 bits for each group */
	uint64_t table[SEVERAL][TABLE];
} Groups;
/* What a tile costs with each group */
typedef struct {
	uint32_t cost[SEVERAL];
} Sum;

/* The first symbols of the five codes, and the end */
static const uint16_t code_starts[6] = { 0, REDS, BLUES, ALPHAS, FARS, RAW };
_Static_assert(REDS % 4 == 0 && BLUES % 4 == 0 && ALPHAS % 4 == 0 && FARS % 4 == 0 && RAW % 4 == 0, "");

/* In promises: the items of a drawing, and their segments */
#define SEGMENTS(items, count, list, segments) (object(items, sizeof(Item) * ((count) + 4)) && (count) <= MOST_BUFFER / sizeof(Item) && \
	object(list, sizeof(Segment) * (segments)) && (segments) <= MOST_SEGMENTS)

/* The number of a tile is right, and the end of a segment not behind that of
 * the items, but a proof can't know this. */
INLINE unsigned tile_of(Segment s, int n) { return (s.tile & (SAMPLED - 1)) % (unsigned) n; }
INLINE size_t end_of(Segment s, size_t count) { return s.end < count ? s.end : count; }

INLINE uint32_t
sum4(vec x)
{
	x = wasm_i32x4_add(x, swap_halves(x));
	return (uint32_t) wasm_i32x4_extract_lane(x, 0) + wasm_i32x4_extract_lane(x, 1);
}

/* Fill the costs of the symbols of one code in a group. */
INLINE void
fill_code(const uint32_t *uses, int size, int group, uint64_t *costs)
PROMISE(
	needs(size >= 4 && size <= GREENS && size % 4 == 0 && group >= 0 && group < SEVERAL)
	needs(object(uses, sizeof(uint32_t) * size) && object(costs, sizeof(uint64_t) * size))
	writes(bytes(costs, sizeof(uint64_t) * size))
)
{
	const vec none = wasm_i32x4_splat(0);
	vec all = none;
	for (int i = 0; i < size; i += 4)
	LOOP(writes(i, all) keeps(i >= 0 && i <= size && i % 4 == 0) lessens(size - i))
		all = wasm_i32x4_add(all, load(uses + i));
	const vec top = wasm_i32x4_splat(bits_of(4 * sum4(all) + 4) + 127 * 16);
	for (int i = 0; i < size; i += 4)
	LOOP(writes(i, bytes(costs, sizeof(uint64_t) * size)) keeps(i >= 0 && i <= size && i % 4 == 0) lessens(size - i))
	{
		/* The bits of a float are its logarithm, linear between powers of two. */
		const vec x = wasm_f32x4_convert_i32x4(wasm_i32x4_add(wasm_i32x4_shl(load(uses + i), 2), wasm_i32x4_splat(1)));
		const vec cost = wasm_i32x4_min(wasm_i32x4_sub(top, wasm_u32x4_shr(x, 19)), wasm_i32x4_splat(MOST_COST));
		store(costs + i, wasm_v128_or(load(costs + i), wasm_i64x2_shl(wasm_i32x4_shuffle(cost, none, 0, 4, 1, 5), 16 * group)));
		store(costs + i + 2, wasm_v128_or(load(costs + i + 2), wasm_i64x2_shl(wasm_i32x4_shuffle(cost, none, 2, 6, 3, 7), 16 * group)));
	}
}

/* Fill the costs of all symbols in one group. */
STEP void
fill_costs(const uint32_t *uses, int group, uint64_t *costs)
PROMISE(
	needs(object(uses, sizeof(uint32_t) * COUNTS_ALL) && object(costs, sizeof(uint64_t) * TABLE) && group >= 0 && group < SEVERAL)
	writes(bytes(costs, sizeof(uint64_t) * TABLE))
)
{
	const vec none = wasm_i32x4_splat(0);
	for (int k = 0; k < 5; k++)
	COUNTS(k, 5, bytes(costs, sizeof(uint64_t) * TABLE))
	{
		const int from = code_starts[k], to = code_starts[k + 1];
		vec all = wasm_i32x4_splat(0);
		for (int i = from; i < to; i += 4)
		LOOP(writes(i, all) keeps(i >= from && i <= to && i % 4 == 0) lessens(to - i))
			all = wasm_i32x4_add(all, load(uses + i));
		const vec top = wasm_i32x4_splat(bits_of(4 * sum4(all) + 4) + 127 * 16);
		for (int i = from; i < to; i += 4)
		LOOP(writes(i, bytes(costs, sizeof(uint64_t) * TABLE)) keeps(i >= from && i <= to && i % 4 == 0) lessens(to - i))
		{
			/* The bits of a float are its logarithm, linear between powers of two. */
			const vec x = wasm_f32x4_convert_i32x4(wasm_i32x4_add(wasm_i32x4_shl(load(uses + i), 2), wasm_i32x4_splat(1)));
			const vec cost = wasm_i32x4_min(wasm_i32x4_sub(top, wasm_u32x4_shr(x, 19)), wasm_i32x4_splat(MOST_COST));
			store(costs + i, wasm_v128_or(load(costs + i), wasm_i64x2_shl(wasm_i32x4_shuffle(cost, none, 0, 4, 1, 5), 16 * group)));
			store(costs + i + 2, wasm_v128_or(load(costs + i + 2), wasm_i64x2_shl(wasm_i32x4_shuffle(cost, none, 2, 6, 3, 7), 16 * group)));
		}
	}
}

/* Add the costs of the items in some rows of each tile. */
STEP void
sum_costs(const uint64_t *costs, const Item *items, size_t count, const Segment *list, size_t segments, Sum *sums, int n)
PROMISE(
	needs(object(costs, sizeof(uint64_t) * TABLE) && SEGMENTS(items, count, list, segments))
	needs(n >= 1 && n <= MOST_TILES && object(sums, sizeof(Sum) * n))
	writes(whole(sums))
)
{
	size_t i = 0;
	for (size_t k = 0; k < segments; k++)
	LOOP(writes(k, i, whole(sums)) keeps(k <= segments && i <= count) lessens(segments - k))
	{
		const size_t end = end_of(list[k], count);
		if (!(list[k].tile & SAMPLED)) {
			i = end;
			continue;
		}
		/* A row of a tile has at most 16 tokens with up to seven items, so no part of the sum gets too large. */
		uint64_t sum = 0;
		for (; i < end; i++)
		COUNTS(i, count, sum)
			sum += at_offset(costs, items[i]);
		uint32_t *const to = sums[tile_of(list[k], n)].cost;
		to[0] += sum & 0xffff, to[1] += sum >> 16 & 0xffff, to[2] += sum >> 32 & 0xffff, to[3] += sum >> 48;
	}
}

/* Count the symbols of each group, in all rows or in some of them. */
STEP void
count_groups(uint32_t (*uses)[COUNTS_ALL], const Item *items, size_t count, const Segment *list, size_t segments, const Tile *tiles, int n, int all)
PROMISE(
	needs(object(uses, sizeof(uint32_t) * SEVERAL * COUNTS_ALL) && SEGMENTS(items, count, list, segments) && TILES(tiles, n))
	writes(bytes(uses, sizeof(uint32_t) * SEVERAL * COUNTS_ALL))
)
{
	memset(uses, 0, sizeof(uint32_t) * SEVERAL * COUNTS_ALL);
	size_t i = 0;
	for (size_t k = 0; k < segments; k++)
	LOOP(writes(k, i, bytes(uses, sizeof(uint32_t) * SEVERAL * COUNTS_ALL)) keeps(k <= segments && i <= count) lessens(segments - k))
	{
		const size_t end = end_of(list[k], count);
		if (!all && !(list[k].tile & SAMPLED)) {
			i = end;
			continue;
		}
		uint32_t *const to = uses[tiles[tile_of(list[k], n)].group % SEVERAL];
		for (; i < end; i++)
		COUNTS(i, count, bytes(uses, sizeof(uint32_t) * SEVERAL * COUNTS_ALL))
			to[items[i] >> 3 & (COUNTS_ALL - 1)]++;
	}
}

/* Begin with groups of the same size, by what a token costs with the same
 * codes for all. In `sums`, that is the first number, and the second one tells
 * how many items there are. */
STEP void
first_groups(const Sum *sums, Tile *tiles, int n, int groups)
PROMISE(
	needs(TILES(tiles, n) && object(sums, sizeof(Sum) * n) && groups >= 2 && groups <= SEVERAL)
	writes(whole(tiles))
)
{
	uint32_t uses[LEVELS] = { 0 }, some = 0;
	uint8_t group[LEVELS];
#define LEVEL(sum) ({ const unsigned level_ = (sum)[0] / (sum)[1] / 2; level_ < LEVELS ? level_ : LEVELS - 1; })
	for (int k = 0; k < n; k++)
	COUNTS(k, n, some, whole(uses))
		if (sums[k].cost[1])
			uses[LEVEL(sums[k].cost)]++, some++;
	uint32_t before = 0;
	for (int k = 0; k < LEVELS; k++)
	COUNTS(k, LEVELS, before, whole(group))
	{
		const unsigned g = (uint64_t) before * groups / (some | 1);
		group[k] = g < (unsigned) groups ? g : groups - 1;
		before += uses[k];
	}
	unsigned last = 0;
	for (int k = 0; k < n; k++)
	COUNTS(k, n, last, whole(tiles))
		tiles[k].group = last = sums[k].cost[1] ? group[LEVEL(sums[k].cost)] : last;
#undef LEVEL
}

/* Move each tile to the group where it costs least. That of the last tile is
 * a bit cheaper, since this makes the picture with the groups smaller. */
STEP void
move_tiles(const Sum *sums, Tile *tiles, int n, int groups)
PROMISE(
	needs(TILES(tiles, n) && object(sums, sizeof(Sum) * n) && groups >= 2 && groups <= SEVERAL)
	writes(whole(tiles))
)
{
	unsigned last = SEVERAL;
	for (int k = 0; k < n; k++)
	COUNTS(k, n, last, whole(tiles))
	{
		unsigned best = tiles[k].group % SEVERAL;
#define PRICE(j) ((int64_t) sums[k].cost[(j) % SEVERAL] - (last == (unsigned) (j) ? 24 : 0))
		for (int j = 0; j < groups; j++)
		COUNTS(j, groups, best)
			best = PRICE(j) < PRICE(best) ? j : best;
#undef PRICE
		tiles[k].group = last = best % SEVERAL;
	}
}

INLINE int64_t whole_part(double x) { return x > 0 && x < 1e12 ? (int64_t) x : 0; }

/* The same as guessed_size() for one code */
static uint64_t
guessed_code(const uint32_t *uses, const uint32_t *more, int symbols)
PROMISE(
	needs(symbols >= 4 && symbols <= GREENS && symbols % 4 == 0 && object(uses, sizeof(uint32_t) * symbols))
	needs(missing(more) || object(more, sizeof(uint32_t) * symbols))
	writes()
)
{
	vec all = wasm_i32x4_splat(0), unused = all, bits = all;
	for (int i = 0; i < symbols; i += 4)
	LOOP(writes(i, all, unused, bits) keeps(i >= 0 && i <= symbols && i % 4 == 0) lessens(symbols - i))
	{
		const vec x = more ? wasm_i32x4_add(load(uses + i), load(more + i)) : load(uses + i), f = wasm_f32x4_convert_i32x4(x);
		all = wasm_i32x4_add(all, x);
		unused = wasm_i32x4_sub(unused, wasm_i32x4_eq(x, wasm_i32x4_splat(0)));
		/* x times its logarithm, as in fill_code() */
		bits = wasm_f32x4_add(bits, wasm_f32x4_mul(f, wasm_f32x4_convert_i32x4(wasm_i32x4_sub(f, wasm_i32x4_splat(127 << 23)))));
	}
	const uint32_t uses_all = sum4(all), used = (uint32_t) symbols - sum4(unused);
	const double logs = (double) wasm_f32x4_extract_lane(bits, 0) + wasm_f32x4_extract_lane(bits, 1) + wasm_f32x4_extract_lane(bits, 2) + wasm_f32x4_extract_lane(bits, 3);
	return whole_part((double) uses_all * bits_of(uses_all) - logs / (1 << 19)) + (used > 2 ? CODE_COST + (int64_t) used * SYMBOL_COST : used ? 16 * 4 : 0);
}

/* About how many sixteenths of a bit the symbols of a group take, or those of
 * two together, with the lengths of their codes */
STEP uint64_t
guessed_size(const uint32_t *uses, const uint32_t *more)
PROMISE(
	needs(object(uses, sizeof(uint32_t) * COUNTS_ALL))
	needs(missing(more) || object(more, sizeof(uint32_t) * COUNTS_ALL))
	writes()
)
{
	uint64_t size = 0;
	for (int k = 0; k < 5; k++)
	COUNTS(k, 5, size)
	{
		const int from = code_starts[k], to = code_starts[k + 1];
		vec all = wasm_i32x4_splat(0), unused = all, bits = all;
		for (int i = from; i < to; i += 4)
		LOOP(writes(i, all, unused, bits) keeps(i >= from && i <= to && i % 4 == 0) lessens(to - i))
		{
			const vec x = more ? wasm_i32x4_add(load(uses + i), load(more + i)) : load(uses + i), f = wasm_f32x4_convert_i32x4(x);
			all = wasm_i32x4_add(all, x);
			unused = wasm_i32x4_sub(unused, wasm_i32x4_eq(x, wasm_i32x4_splat(0)));
			/* x times its logarithm, as in fill_costs() */
			bits = wasm_f32x4_add(bits, wasm_f32x4_mul(f, wasm_f32x4_convert_i32x4(wasm_i32x4_sub(f, wasm_i32x4_splat(127 << 23)))));
		}
		const uint32_t uses_all = sum4(all), used = (uint32_t) (to - from) - sum4(unused);
		const double logs = (double) wasm_f32x4_extract_lane(bits, 0) + wasm_f32x4_extract_lane(bits, 1) + wasm_f32x4_extract_lane(bits, 2) + wasm_f32x4_extract_lane(bits, 3);
		size += whole_part((double) uses_all * bits_of(uses_all) - logs / (1 << 19)) + (used > 2 ? CODE_COST + (int64_t) used * SYMBOL_COST : used ? 16 * 4 : 0);
	}
	return size;
}

/* Join two groups while this saves something. The result is how many are left,
 * all with symbols. */
static int
join_groups(uint32_t (*uses)[COUNTS_ALL], Tile *tiles, int n, int groups)
PROMISE(
	needs(object(uses, sizeof(uint32_t) * SEVERAL * COUNTS_ALL) && TILES(tiles, n) && groups >= 2 && groups <= SEVERAL)
	writes(bytes(uses, sizeof(uint32_t) * SEVERAL * COUNTS_ALL), whole(tiles))
	gives(returned >= 1 && returned <= groups)
)
{
	uint8_t now[SEVERAL] = { 0, 1, 2, 3 };
	while (groups > 1)
	LOOP(
		writes(groups, whole(now), bytes(uses, sizeof(uint32_t) * SEVERAL * COUNTS_ALL))
		keeps(groups >= 1 && groups <= entered(groups))
		lessens(groups)
	)
	{
		uint64_t own[SEVERAL];
		int64_t least = INT64_MAX;
		int a = 0, b = 1;
		for (int x = 0; x < groups; x++)
		COUNTS(x, groups, whole(own))
			own[x] = guessed_size(uses[x], NULL);
		for (int x = 0; x < groups; x++)
		LOOP(writes(x, a, b, least) keeps(x >= 0 && x <= groups && a >= 0 && a < b && b < groups) lessens(groups - x))
			for (int y = x + 1; y < groups; y++)
			LOOP(writes(y, a, b, least) keeps(y > x && y <= groups && a >= 0 && a < b && b < groups) lessens(groups - y))
			{
				const int64_t loss = (int64_t) (guessed_size(uses[x], uses[y]) - own[x] - own[y]);
				if (loss < least)
					least = loss, a = x, b = y;
			}
		/* The picture with the groups takes about a bit for each tile. */
		if (least > (groups == 2 ? 16 * (int64_t) n : 0))
			break;
		groups--;
		for (int k = 0; k < COUNTS_ALL; k++)
		COUNTS(k, COUNTS_ALL, bytes(uses, sizeof(uint32_t) * SEVERAL * COUNTS_ALL))
		{
			uses[a][k] += uses[b][k];
			uses[b][k] = uses[groups][k];
		}
		for (int k = 0; k < SEVERAL; k++)
		COUNTS(k, SEVERAL, whole(now))
			now[k] = now[k] == b ? a : now[k] == groups ? b : now[k];
	}
	for (int k = 0; k < n; k++)
	COUNTS(k, n, whole(tiles))
		tiles[k].group = now[tiles[k].group % SEVERAL];
	return groups;
}

/* Give each tile a group, and count the symbols of each group. The result is
 * how many there are. */
static int
choose_groups(Groups *g, const uint32_t *uses, const Item *items, size_t count, const Segment *list, size_t segments, Tile *tiles, int n)
PROMISE(
	needs(object(g, sizeof(Groups)) && object(uses, sizeof(uint32_t) * COUNTS_ALL) && SEGMENTS(items, count, list, segments) && TILES(tiles, n) && n >= SEVERAL_TILES)
	writes(bytes(g->uses, sizeof(g->uses)), bytes(g->costs, sizeof(g->costs)), whole(tiles), heap)
	gives(returned >= 1 && returned <= SEVERAL)
)
{
	const int most = n / SEVERAL_TILES + 1, groups = most < SEVERAL ? most : SEVERAL;
	Sum *const sums = calloc(n, sizeof(Sum));
	if (!sums)
		return 1;
	memset(g->costs, 0, sizeof(g->costs));
	fill_costs(uses, 0, g->costs);
	for (int i = 0; i < TABLE; i++)
	COUNTS(i, TABLE, bytes(g->costs, sizeof(g->costs)))
		g->costs[i] += 1 << 16;
	sum_costs(g->costs, items, count, list, segments, sums, n);
	first_groups(sums, tiles, n, groups);
	for (int round = 0; round < ROUNDS; round++)
	COUNTS(round, ROUNDS, bytes(g->uses, sizeof(g->uses)), bytes(g->costs, sizeof(g->costs)), whole(sums), whole(tiles))
	{
		count_groups(g->uses, items, count, list, segments, tiles, n, 0);
		memset(g->costs, 0, sizeof(g->costs));
		for (int j = 0; j < SEVERAL; j++)
		COUNTS(j, SEVERAL, bytes(g->costs, sizeof(g->costs)))
			fill_costs(g->uses[j], j, g->costs);
		memset(sums, 0, sizeof(Sum) * n);
		sum_costs(g->costs, items, count, list, segments, sums, n);
		move_tiles(sums, tiles, n, groups);
	}
	free(sums);
	count_groups(g->uses, items, count, list, segments, tiles, n, 1);
	return join_groups(g->uses, tiles, n, groups);
}

/* The same as write_items() with the codes of the groups */
STEP int
write_segments(Top *to, size_t room, const uint64_t (*tables)[TABLE], const Item *items, size_t count, const Segment *list, size_t segments, const Tile *tiles, int n)
PROMISE(
	needs(room >= WRITE_ROOM && room <= MOST_BUFFER && TOP(to, room))
	needs(object(tables, sizeof(uint64_t) * SEVERAL * TABLE) && SEGMENTS(items, count, list, segments) && TILES(tiles, n))
	writes(*to, whole(to->out))
	gives(MOVED(to, room - 8))
)
{
	uint8_t *out = to->out;
	const uint8_t *const last = out + (room - WRITE_ROOM);
	uint64_t bits = to->bits, used = to->used, four;
	size_t i = 0;
	for (size_t k = 0; k < segments && out <= last; k++)
	LOOP(
		writes(k, i, out, bits, used, four, whole(to->out))
		keeps(k <= segments && i <= count && used <= 7 && together(out, to->out) && moved(out, to->out) <= room - 8)
		lessens(segments - k)
	)
	{
		const uint64_t *const table = tables[tiles[tile_of(list[k], n)].group % SEVERAL];
		const size_t end = end_of(list[k], count);
		for (; i < end && out <= last; i += 4)
		LOOP(
			writes(i, out, bits, used, four, whole(to->out))
			keeps(i <= count + 3 && used <= 7 && together(out, to->out) && moved(out, to->out) <= room - 8)
			lessens(count + 3 - i)
		)
		{
			remember(out, to->out);
			memcpy(&four, items + i, 8);
			/* Those behind the end become items without any bits. */
			const uint64_t some = end - i < 4 ? ((uint64_t) 1 << 16 * (end - i)) - 1 : ~(uint64_t) 0, nothing = ITEM(RAW + 1) * (uint64_t) 0x0001000100010001;
			four = (four & some) | (nothing & ~some);
			FOUR(table, four);
		}
		i = i < end ? i : end;
	}
	*to = (Top) { out, bits, used };
	return i >= count;
}

/* The last part of a file: all items behind the bits that wait, and zeros behind
 * the last one. The result is the number of its bytes. It can be 0, since the only
 * color of a picture takes no bits. If there might be too little room, it's UNWRITTEN. */
#define UNWRITTEN ((size_t) -1)
static size_t
write_last_items(uint8_t *to, size_t room, Bits b, const uint64_t *table, const Item *items, size_t n)
PROMISE(
	needs(room >= WRITE_ROOM && room <= MOST_BUFFER && object(to, room) && PENDING(&b, 7))
	needs(object(table, sizeof(uint64_t) * TABLE) && object(items, sizeof(Item) * (n + 4)) && n <= MOST_BUFFER / sizeof(Item))
	writes(whole(to))
	gives(returned == UNWRITTEN || returned <= room)
)
{
	Top t = { to, b.used ? b.bits << (64 - b.used) : 0, b.used };
	if (!write_items(&t, room, table, items, n))
		return UNWRITTEN;
	*t.out = *t.out & ((1 << t.used) - 1);
	return (size_t) (t.out - to) + (t.used > 0);
}

/* The same with the codes of the groups */
static size_t
write_last_segments(uint8_t *to, size_t room, Bits b, const uint64_t (*tables)[TABLE], const Item *items, size_t count, const Segment *list, size_t segments, const Tile *tiles, int n)
PROMISE(
	needs(room >= WRITE_ROOM && room <= MOST_BUFFER && object(to, room) && PENDING(&b, 7))
	needs(object(tables, sizeof(uint64_t) * SEVERAL * TABLE) && SEGMENTS(items, count, list, segments) && TILES(tiles, n))
	writes(whole(to))
	gives(returned == UNWRITTEN || returned <= room)
)
{
	Top t = { to, b.used ? b.bits << (64 - b.used) : 0, b.used };
	if (!write_segments(&t, room, tables, items, count, list, segments, tiles, n))
		return UNWRITTEN;
	*t.out = *t.out & ((1 << t.used) - 1);
	return (size_t) (t.out - to) + (t.used > 0);
}

/* Write a drawing whose tokens are known. The result is an HTTP status, or 0. */
static int
write_drawing_tokens(Drawing *d, const Segment *list, const Item *items, size_t count, const Photo *s, int predicted, int opaque, int cache_bits, size_t n, Buffer *out)
PROMISE(
	needs(object(s, sizeof(Photo)) && SIZES_OF(s) && object(s->tiles, sizeof(Tile) * s->all))
	needs(object(d, sizeof(Drawing)) && cache_bits >= 7 && cache_bits <= CACHE_BITS && n >= 1 && n <= VP8L_AREA)
	needs(d->place.room >= 1 && d->place.room <= MOST_SEGMENTS && d->place.count <= d->place.room && object(list, sizeof(Segment) * d->place.room))
	needs(count <= MOST_BUFFER / sizeof(Item) && object(items, sizeof(Item) * (count + 4)))
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(whole(d), whole(s->tiles), heap, BUFFER_ALL(out))
	frees(out->data)
	gives(BUFFER_THEN(out) && out->size >= before(out->size) && (returned == 0 || returned == 413 || returned == 415))
	gives((returned && out->size == before(out->size)) || (!returned && AT_MOST(out, n)))
)
{
	const size_t start = out->size, most = 4 * n + VP8L_MORE, segments = d->place.count;
	const int tiles = s->single ? 1 : s->all;
	/* One group is always possible, and doesn't need this memory. */
	Groups *const g = d->place.lost || s->all < SEVERAL_TILES ? NULL : malloc(sizeof(Groups));
	const int groups = g ? choose_groups(g, d->t.uses, items, count, list, segments, s->tiles, s->all) : 1;
	int status = 413;
	if (!buffer_reserve(out, DRAWING_HEAD(s->all)))
		goto end;
	uint8_t *const head = out->data + start;
	Bits b = { head, 0, 0 };
	write_size(&b, s->w, s->h, opaque);
	if (predicted) {
		put(&b, 1 | (TILE_BITS - 2) << 3, 6);
		/* With only one symbol, all its repetitions take zero bits. */
		write_image(&b, s->tiles, tiles, 0);
	}
	/* Subtract green. */
	put(&b, 1 | 2 << 1, 3);
	if (predicted && s->related) {
		put(&b, 1 | 1 << 1 | (TILE_BITS - 2) << 3, 6);
		write_factors(&b, s->tiles, s->all);
	}
	put(&b, 0, 1);
	put(&b, 1 | cache_bits << 1, 5);
	put(&b, groups > 1, 1);
	if (groups > 1) {
		put(&b, TILE_BITS - 2, 3);
		spill(&b);
		write_group_image(&b, s->tiles, s->all, s->across);
	}
	spill(&b);
	size_t bits = 0;
	if (groups == 1)
		bits = write_item_codes(&b, d->t.uses, cache_bits, d->table);
	for (int k = 0; groups > 1 && k < groups; k++)
	LOOP(
		writes(k, bits, b, whole(head); g != NULL: whole(g))
		keeps(k >= 0 && k <= groups && PENDING(&b, 7) && together(b.out, head))
		keeps(moved(b.out, head) <= DRAWING_HEAD(s->all) - ITEM_CODES * (size_t) (SEVERAL - k) - 8)
		lessens(groups - k)
	)
	{
		remember(b.out, head);
		if (opaque)
			g->uses[k][ALPHAS + (predicted ? 0 : 255)] = 1;
		bits += write_item_codes(&b, g->uses[k], cache_bits, g->table[k]);
	}
	const size_t size = b.out - head;
	status = 415;
	if (bits > 8 * most || size + (b.used + bits + 7) / 8 > most)
		goto end;
	status = 413;
	if (!buffer_reserve(out, size + bits / 8 + WRITE_ROOM + 8))
		goto end;
	uint8_t *const to = out->data + start + size;
	const size_t room = out->room - start - size;
	const size_t more = groups == 1 ? write_last_items(to, room, b, d->table, items, count) : write_last_segments(to, room, b, g->table, items, count, list, segments, s->tiles, s->all);
	if (more == UNWRITTEN)
		goto end;
	const size_t all = size + more;
	status = 415;
	if (all > most)
		goto end;
	out->size = start + all;
	status = 0;
end:
	free(g);
	return status;
}

static int predict_all(const Photo *s, uint32_t *to, size_t n);

/* Begin with the tokens of a drawing. */
INLINE void
start_drawing(Drawing *d, int each, int shift, uint32_t room, int w)
{
	memset(&d->t, 0, sizeof(d->t));
	d->t.each = each;
	d->t.shift = shift;
	d->place = (Spot) { .room = room, .w = w, .across = (w + TILE - 1) / TILE };
}

/* Don't look at the tiles of its n pixels. */
INLINE void
one_group(Drawing *d, size_t n)
{
	d->place.border = n;
	d->place.lost = 1;
}

static int
write_drawing(Vp8l *v, const Photo *s, size_t n, int cache_bits, int predicted, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	PHOTO(s)
	needs(n >= (size_t) s->w && n <= VP8L_AREA && cache_bits >= 7 && cache_bits <= CACHE_BITS)
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(whole(s->tiles))
	APPENDS(v, out)
	gives((returned == 413 || returned == 415) && out->size == before(out->size) || returned == 0 && AT_MOST(out, n))
)
{
	if (!make_tables(v, n, n + 8))
		return 413;
	/* An animation has many frames, and most of their pixels are transparent. The careful search would
	 * take a third of the time for a few percent of the bytes. */
	const int careful = s->careful && !s->moves;
	/* One group of codes needs no list. */
	const uint32_t room = careful ? (uint32_t) s->h * s->across + 2 : 1;
	Drawing *const d = malloc(sizeof(Drawing));
	Segment *const list = malloc(sizeof(Segment) * room);
	Buffer items = { 0 };
	int status = 413;
	if (d && list) {
		const int opaque = predicted ? predict_all(s, v->tokens, n) : less_green_all(s->pixels, s->reach, s->stride, s->w, v->tokens, n);
		compare_pixels(v->tokens, n, s->w, v->above);
		compare_pixels(v->tokens, n, 1, v->left);
		start_drawing(d, 4 - opaque, 32 - cache_bits, room, s->w);
		d->t.uses[ALPHAS + (predicted ? 0 : 255)] = opaque;
		if (!careful)
			one_group(d, n);
		if (find_drawing_tokens(v->tokens, v->above, v->left, d, list, n, s->w, predicted, careful, EFFORT_BALANCED, &items))
			status = write_drawing_tokens(d, list, (const Item *) items.data, items.size / sizeof(Item), s, predicted, opaque, cache_bits, n, out);
	}
	free(items.data);
	free(list);
	free(d);
	return status;
}

/* ---- Photos ---- */

INLINE uint32_t
rest_of(uint32_t x, uint32_t prediction)
{
	return wasm_i32x4_extract_lane(rest(wasm_i32x4_splat(x), wasm_i32x4_splat(prediction)), 0);
}

/* Tiles at the right edge can have fewer columns. */
static void
copy_columns(const uint32_t *tile, int rows, int cols, uint32_t *to, int w)
PROMISE(
	needs(object(tile, sizeof(uint32_t) * (TILE * TILE)) && rows >= 1 && rows <= TILE && cols >= 1 && cols < TILE && w >= 1 && w <= 8192)
	needs(object(to, sizeof(uint32_t) * ((rows - 1) * (size_t) w + cols)))
	writes(whole(to))
)
{
	size_t at = 0;
	for (int y = 0; y < rows; y++, at += w)
	LOOP(
		writes(y, at, whole(to))
		keeps(y >= 0 && y <= rows && at == (size_t) y * w)
		lessens(rows - y)
	)
		for (int x = 0; x < cols; x++)
		COUNTS(x, cols, whole(to))
			to[at + x] = tile[y * TILE + x];
}

/* How many rows a row of tiles has */
INLINE int rows_at(const Photo *s, int ty) { return s->h - ty * TILE < TILE ? s->h - ty * TILE : TILE; }

/* Any pixel of the first row */
anything(any_first);

/* The first row is predicted from the left, the first pixel of the others from
 * above. The result is whether the pixels of the first row are opaque. */
static int
predict_edge(const Photo *s, int ty, int rows, uint32_t *to)
PROMISE(
	needs(object(s, sizeof(Photo)) && SIZES_OF(s) && object(s->pixels, sizeof(uint32_t) * s->reach))
	needs(ty >= 0 && ty < s->down && rows >= 1 && rows <= TILE && object(to, sizeof(uint32_t) * (rows * (size_t) s->w)))
	writes(whole(to))
	gives(returned == 0 || returned == 1)
	gives(!returned || ty || whichever(any_first, s->w, s->pixels[any_first] >> 24 == 255))
)
{
	const uint32_t *const p = s->pixels;
	const int w = s->w;
	/* No tile has the first row, so all of its pixels count here. */
	int opaque = ty || p[0] >> 24 == 255;
	for (int x = 1; !ty && x < w; x++)
	LOOP(
		writes(x, opaque, whole(to))
		keeps(x >= 1 && x <= w && (opaque == 0 || opaque == 1))
		keeps(!opaque || whichever(any_first, x, p[any_first] >> 24 == 255))
		lessens(w - x)
	)
	{
		to[x] = rest_of(p[x], p[x - 1]);
		opaque &= p[x] >> 24 == 255;
	}
	size_t at = (size_t) ty * TILE * s->stride, i = 0;
	for (int y = 0; y < rows && at < s->reach; y++, at += s->stride, i += w)
	LOOP(
		writes(y, at, i, whole(to))
		keeps(y >= 0 && y <= rows && i == (size_t) y * w)
		lessens(rows - y)
	)
		to[i] = rest_of(p[at], at >= (size_t) s->stride ? p[at - s->stride] : 0xff000000);
	return opaque;
}

/* What is left of a row of tiles, which begins with this one. The result is
 * whether they are opaque. Proof: parts 2 */
STEP int
predict_band(const Photo *s, int ty, int first, int rows, uint32_t *to)
PROMISE(
	PHOTO(s)
	needs(ty >= 0 && ty < s->down && first >= 0 && first <= s->all - s->across)
	needs(rows == (s->h - ty * TILE < TILE ? s->h - ty * TILE : TILE) && object(to, sizeof(uint32_t) * (rows * (size_t) s->w)))
	writes(whole(to))
	gives(returned == 0 || returned == 1)
)
{
	int opaque = 1;
	uint32_t copy[VIEW_SIZE], tile[TILE * TILE];
	const int w = s->w;
	uint32_t *const place = to + (ty ? 0 : w);
	for (int tx = 0; tx < s->across; tx++)
	LOOP(
		writes(tx, opaque, whole(copy), whole(tile), whole(to))
		keeps(tx >= 0 && tx <= s->across && (opaque == 0 || opaque == 1))
		lessens(s->across - tx)
	)
	{
		const View v = view(s, tx, ty, copy);
		const int cols = w - tx * TILE, mode = s->tiles[s->single ? 0 : first + tx].mode;
		if (v.rows < 1)
			break;
		if (cols >= TILE)
			opaque &= predict_tile(mode, v.block, v.stride, v.stride, v.rows, place + tx * TILE, w);
		else {
			opaque &= predict_tile(mode, v.block, v.stride, v.stride, v.rows, tile, TILE);
			copy_columns(tile, v.rows, cols, place + tx * TILE, w);
		}
	}
	opaque &= predict_edge(s, ty, rows, to);
	for (int tx = 0; s->related && tx < s->across; tx++)
	COUNTS(tx, s->across, whole(to))
		relate_tile(to + tx * TILE, rows, w - tx * TILE < TILE ? w - tx * TILE : TILE, w, s->tiles[first + tx]);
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
 * larger than the end if the last run is. Meaning: separate; z3 */
STEP size_t
find_runs(const uint32_t *values, const uint8_t *above, const uint8_t *left, Tokens *t, Item *items, size_t *count, size_t i, size_t end, size_t n)
PROMISE(
	needs(HAS_VALUES(values, n) && BOTH_MASKS(above, left, n) && TOKENS(t))
	needs(i < end && end <= n && object(items, ITEMS_ROOM(end - i)) && object(count, sizeof(size_t)))
	writes(bytes(t->cache, sizeof(t->cache)), whole(items), *count)
	gives(*count <= MOST_ITEMS(end - i) && returned >= end && returned <= end + LENGTH_MAX)
)
{
	uint32_t *const cache = t->cache;
	const int each = t->each;
	const size_t from = i;
	(void) from;               /* It is only for the proof. */
	Item *to = items;
#define FOUND(limit) LOOP( \
		writes(i, to, bytes(t->cache, sizeof(t->cache)), whole(items)) \
		keeps(i >= from && i <= (limit) && together(to, items) && moved(to, items) % sizeof(Item) == 0) \
		keeps(moved(to, items) <= sizeof(Item) * (i < end ? 4 * (i - from) : MOST_ITEMS(end - from))) \
		lessens((limit) - i) \
	)
	while (i < end)
	FOUND(end + LENGTH_MAX)
	{
		const unsigned pixels = until_run(above, left, i);
		const size_t stop = pixels < end - i ? i + pixels : end;
		for (; i < stop; i++)
		FOUND(stop)
		{
			remember(to, items);
			to = add_pixel(to, values[i], cache, 32 - CACHE_BITS, each);
		}
		if (i == end || pixels == 49)
			continue;
		/* It always has LEAST_RUN pixels, but a proof can't know this. */
		const unsigned a = run_of(above, i COLORS_MEANS(, n)), b = run_of(left, i COLORS_MEANS(, n)), run = a >= b ? a : b, length = run > LEAST_COPY ? run : LEAST_COPY;
		remember(to, items);
		to = add_copy(to, length, a >= b ? 1 : 2);
		const size_t next = i + length;
		if (a >= b)
			see_copy(cache, 32 - CACHE_BITS, values, left, i, next < n ? next : n);
		i = next;
	}
#undef FOUND
	*count = to - items;
	return i;
}

/* The cache of a decoder also gets the noisy pixels. */
STEP void
see_pixels(uint32_t *cache, const uint32_t *values, size_t i, size_t end)
PROMISE(
	needs(object(cache, sizeof(uint32_t) << CACHE_BITS) && end <= VP8L_AREA && object(values, sizeof(uint32_t) * end) && i <= end)
	writes(bytes(cache, sizeof(uint32_t) << CACHE_BITS))
)
{
	for (; i < end; i++)
	COUNTS(i, end, bytes(cache, sizeof(uint32_t) << CACHE_BITS))
		cache[cache_entry(values[i], 32 - CACHE_BITS)] = values[i];
}

/* The end of the tiles from x on which are all calm, or all noisy */
INLINE int
span_end(const Tile *tiles, int across, int w, int x)
PROMISE(
	needs(w >= 1 && w <= 8192 && across == (w + TILE - 1) / TILE && x >= 0 && x < w && object(tiles, sizeof(Tile) * across))
	writes()
	gives(returned > x && returned <= w)
)
{
	int tx = x >> TILE_BITS;
	const int calm = !tiles[tx].group;
	for (tx++; tx < across && calm == !tiles[tx].group; tx++)
	LOOP(
		writes(tx)
		keeps(tx > x >> TILE_BITS && tx <= across)
		lessens(across - tx)
	)
		;
	return tx * TILE < w ? tx * TILE : w;
}

/* What writing calm tiles needs */
typedef struct {
	Tokens t;
	uint64_t table[TABLE];
} Calm;

/* A place in a picture: a row, its first pixel, and the first of its tiles */
typedef struct {
	int y;
	size_t row;
	int first;
} Line;

/* In promises. All rows are within n pixels, and all of their tiles within
 * s->all, but a proof can't know this. So loops have more conditions. */
#define LINE(p, s, n) ((p).y >= 0 && (p).y <= (s)->h && (p).row <= (n) && (p).first >= 0 && (p).first <= (s)->all)
#define IS_INSIDE(p, s, n) ((p).y < (s)->h && (p).row <= (n) - (s)->w && (p).first <= (s)->all - (s)->across)

INLINE Line
next_row(Line p, const Photo *s)
{
	return (Line) { p.y + 1, p.row + s->w, p.first + ((p.y + 1) % TILE ? 0 : s->across) };
}

/* Two numbers come before the items of the calm tiles next to each other in a
 * row of pixels: how many items there are, and how far the last run goes on
 * behind these tiles. */
enum { BEFORE = 2 };
_Static_assert(4 * 8192 + COPY_ITEMS <= UINT16_MAX, "");
/* So a row has at most this many items. */
#define ROW_ITEMS(s) (4 * (size_t) (s)->w + (BEFORE + COPY_ITEMS) * (size_t) (s)->across + SLACK)

/* Find the tokens of all calm tiles from pixel *i on, as long as there surely
 * is room for a row. The result is where to go on. */
static Line
find_some_runs(const Photo *s, const uint32_t *values, const uint8_t *above, const uint8_t *left, Tokens *t, Item *items, size_t room,
	size_t *count, size_t *next, Line p, size_t n)
PROMISE(
	PHOTO(s)
	needs(HAS_VALUES(values, n) && BOTH_MASKS(above, left, n) && n >= (size_t) s->w && TOKENS(t) && LINE(p, s, n))
	needs(room <= MOST_BUFFER / sizeof(Item) && object(items, sizeof(Item) * room) && object(count, sizeof(size_t)) && *count <= room)
	needs(object(next, sizeof(size_t)) && *next <= n + LENGTH_MAX)
	writes(bytes(t->cache, sizeof(t->cache)), bytes(t->uses, sizeof(t->uses)), whole(items), *count, *next)
	gives(*count <= room && *next <= n + LENGTH_MAX && LINE(returned, s, n))
)
{
	const int w = s->w;
	const size_t need = ROW_ITEMS(s);
	size_t all = *count, i = *next;
#define FOUND(...) LOOP( \
		writes(i, all, bytes(t->cache, sizeof(t->cache)), bytes(t->uses, sizeof(t->uses)), whole(items), ##__VA_ARGS__) \
		keeps(all <= room && i <= n + LENGTH_MAX && LINE(p, s, n))
	for (; IS_INSIDE(p, s, n) && room - all >= need; p = next_row(p, s))
	FOUND(p) lessens(s->h - p.y))
	{
		const Tile *const tiles = s->tiles + p.first;
		const size_t row = p.row, stop = row + w;
		while (i >= row && i < stop)
		FOUND() keeps(stop == p.row + w) lessens(n + LENGTH_MAX - i))
		{
			const int x = i - row;
			const size_t end = row + span_end(tiles, s->across, w, x);
			if (tiles[x >> TILE_BITS].group) {
				see_pixels(t->cache, values, i, end);
				i = end;
				continue;
			}
			if (room - all < ITEMS_ROOM(end - i) / sizeof(Item) + BEFORE)
				break;
			Item *const to = items + all;
			size_t more;
			i = find_runs(values, above, left, t, to + BEFORE, &more, i, end, n);
			to[0] = more;
			to[1] = i - end;
			count_items(to + BEFORE, more, t->uses);
			all += BEFORE + more;
		}
	}
#undef FOUND
	*count = all;
	*next = i;
	return p;
}

enum { NOT_OPAQUE = 1, NO_ROOM = 2 };

/* Predict all pixels. The result is whether they are opaque. */
static int
predict_all(const Photo *s, uint32_t *to, size_t n)
PROMISE(
	PHOTO(s)
	needs(n >= (size_t) s->w && n <= VP8L_AREA && object(to, sizeof(uint32_t) * n))
	writes(whole(to))
	gives(returned == 0 || returned == 1)
)
{
	int opaque = 1;
	size_t row = 0;
	for (int ty = 0, first = 0; ROWS_OF_TILES(ty, first); ty++, first += s->across)
	LOOP(
		writes(ty, first, row, opaque, whole(to))
		keeps(ty >= 0 && ty <= s->down && first >= 0 && first <= s->all && row <= n && (opaque == 0 || opaque == 1))
		lessens(s->down - ty)
	)
	{
		const int rows = rows_at(s, ty);
		const size_t size = rows * (size_t) s->w;
		if (size > n - row)
			break;
		opaque &= predict_band(s, ty, first, rows, to + row);
		row += size;
	}
	return opaque;
}

/* Find the tokens of the calm tiles of a photo that is already predicted. The
 * result is 0 or 413. */
static int
find_photo_tokens(const Photo *s, const uint32_t *values, uint8_t *above, uint8_t *left, int opaque, Calm *c, size_t n, Buffer *items)
PROMISE(
	PHOTO(s)
	needs(HAS_VALUES(values, n) && BOTH_MASKS(above, left, n) && n >= (size_t) s->w && (opaque == 0 || opaque == 1))
	needs(object(c, sizeof(Calm)) && object(items, sizeof(Buffer)) && BUFFER(items))
	writes(whole(above), whole(left), whole(c), heap, BUFFER_ALL(items))
	frees(items->data)
	gives(BUFFER_THEN(items) && items->size % sizeof(Item) == 0 && (returned == 0 || returned == 413))
	gives(returned || items->room - items->size >= SLACK * sizeof(Item))
)
{
	items->size = 0;
	compare_pixels(values, n, s->w, above);
	compare_pixels(values, n, 1, left);
	memset(&c->t, 0, sizeof(c->t));
	c->t.each = 4 - opaque;
	c->t.shift = 32 - CACHE_BITS;
	c->t.uses[ALPHAS] = opaque;
	size_t count = 0, i = 0;
	Line p = { 0 };
#define FIND(most) \
	if (IS_INSIDE(p, s, n)) { \
		if (!reserve_items(items, count, (most) + need)) \
			return 413; \
		p = find_some_runs(s, values, above, left, &c->t, (Item *) items->data, items->room / sizeof(Item), &count, &i, p, n); \
	}
	const size_t need = ROW_ITEMS(s);
	FIND(n / 4);
	FIND(n);
	/* A pixel has at most four items, and a row those of ROW_ITEMS(). */
	FIND(5 * n + (BEFORE + COPY_ITEMS) * (size_t) s->h);
#undef FIND
	return !IS_INSIDE(p, s, n) && reserve_items(items, count, count + SLACK) ? 0 : 413;
}

/* There are tables for this many groups, also if all tiles are calm. */
#define NOISY_COUNT(s) ((s)->count > (s)->calm ? (s)->count - (s)->calm : 1)

STEP void
clear_uses(Noisy *tables, int count)
PROMISE(
	needs(count >= 1 && count <= NOISY && object(tables, sizeof(Noisy) * count))
	writes(whole(tables))
)
{
	for (int k = 0; k < count; k++)
	COUNTS(k, count, whole(tables))
		memset(tables[k].uses, 0, sizeof(tables[k].uses));
}

/* Find the least and the greatest value of each color in a tile. */
STEP void
note_range(const uint32_t *p, int w, int rows, int cols, vec *low, vec *high)
PROMISE(
	needs(w >= 1 && w <= 8192 && rows >= 1 && rows <= TILE && cols >= 1 && cols <= TILE && cols <= w)
	needs(object(p, sizeof(uint32_t) * ((rows - 1) * (size_t) w + cols)) && object(low, 16) && object(high, 16))
	writes(*low, *high)
)
{
	vec least = *low, most = *high;
	for (int y = 0; y < rows; y++)
	COUNTS(y, rows, least, most)
	{
		const uint32_t *const row = p + y * (size_t) w;
		int x = 0;
		if (cols == TILE) {
			const vec a = load(row), b = load(row + 4), c = load(row + 8), d = load(row + 12);
			least = wasm_i8x16_min(wasm_i8x16_min(wasm_i8x16_min(wasm_i8x16_min(least, a), b), c), d);
			most = wasm_i8x16_max(wasm_i8x16_max(wasm_i8x16_max(wasm_i8x16_max(most, a), b), c), d);
			continue;
		}
		for (; x + 4 <= cols; x += 4)
		LOOP(writes(x, least, most) keeps(x >= 0 && x <= cols) lessens(cols - x))
		{
			const vec now = load(row + x);
			least = wasm_i8x16_min(least, now);
			most = wasm_i8x16_max(most, now);
		}
		for (; x < cols; x++)
		LOOP(writes(x, least, most) keeps(x >= 0 && x <= cols) lessens(cols - x))
		{
			const vec now = wasm_i32x4_splat(row[x]);
			least = wasm_i8x16_min(least, now);
			most = wasm_i8x16_max(most, now);
		}
	}
	*low = least;
	*high = most;
}

/* Turn the uses in some rows into a guess for all rows. Only values from low to
 * high are there. Each of them gets a code, and what was rarely seen is probably
 * about as frequent as its neighbors. A use counts as WEIGHT. */
enum { WEIGHT = 8 };
static void
weigh_uses(uint32_t *uses, int low, int high)
PROMISE(
	needs(object(uses, sizeof(uint32_t) * LITERALS))
	writes(whole(uses))
)
{
	uint32_t old[LITERALS];
	memcpy(old, uses, sizeof(old));
	for (int i = 0; i < LITERALS; i++)
	COUNTS(i, LITERALS, whole(uses))
	{
		const int value = (int8_t) i;
		const uint32_t now = old[i], beside = old[(i + 1) & 255] + old[(i - 1) & 255];
		uses[i] = value < low || value > high ? 0 : 1 + (now < 16 ? 4 * now + 2 * beside : WEIGHT * now);
	}
}

STEP void
weigh_group(uint32_t (*uses)[GREENS], int transparent, vec low, vec high)
PROMISE(
	needs(object(uses, sizeof(Uses)))
	writes(bytes(uses, sizeof(Uses)))
)
{
	int8_t least[16], most[16];
	/* four pixels, then two, then one */
	low = wasm_i8x16_min(low, wasm_i32x4_shuffle(low, low, 2, 3, 0, 1));
	high = wasm_i8x16_max(high, wasm_i32x4_shuffle(high, high, 2, 3, 0, 1));
	store(least, wasm_i8x16_min(low, wasm_i32x4_shuffle(low, low, 1, 0, 3, 2)));
	store(most, wasm_i8x16_max(high, wasm_i32x4_shuffle(high, high, 1, 0, 3, 2)));
	weigh_uses(uses[0], least[1], most[1]);
	weigh_uses(uses[1], least[2], most[2]);
	weigh_uses(uses[2], least[0], most[0]);
	if (transparent)
		weigh_uses(uses[3], least[3], most[3]);
}

/* One of how many rows of each tile is counted, so that there are at least
 * COUNTED pixels if possible? */
INLINE int
count_step(size_t n)
{
	int step = TILE;
	while (step > 1 && n < (size_t) step * COUNTED)
	LOOP(writes(step) keeps(step >= 1 && step <= TILE) lessens(step))
		step /= 2;
	return step;
}

/* Count the values of a tile in one of `step` rows. */
STEP void
count_rows(const uint32_t *p, int w, int rows, int cols, int first, int step, int transparent, uint32_t (*uses)[GREENS])
PROMISE(
	needs(w >= 1 && w <= 8192 && rows >= 1 && rows <= TILE && cols >= 1 && cols <= TILE && cols <= w)
	needs(first >= 0 && first < rows && step >= 1 && step <= TILE)
	needs(object(p, sizeof(uint32_t) * ((rows - 1) * (size_t) w + cols)) && object(uses, sizeof(Uses)))
	writes(bytes(uses, sizeof(Uses)))
)
{
	for (int y = first; y < rows; y += step)
	LOOP(
		writes(y, bytes(uses, sizeof(Uses)))
		keeps(y >= first && y < rows + step)
		lessens(rows + step - y)
	)
		count_tile(p + y * (size_t) w, cols, transparent, uses);
}

/* Predict all pixels, and count the values of the noisy tiles in some rows. The
 * result is whether the pixels are opaque. */
static int
predict_and_count(const Photo *s, uint32_t *to, size_t n, int transparent, Noisy *tables, int count, int step)
PROMISE(
	PHOTO(s)
	needs(n >= (size_t) s->w && n <= VP8L_AREA && object(to, sizeof(uint32_t) * n))
	needs((s->calm == 0 || s->calm == 1) && count >= 1 && count <= NOISY && object(tables, sizeof(Noisy) * count))
	needs(step >= 1 && step <= TILE)
	writes(whole(to), whole(tables))
	gives(returned == 0 || returned == 1)
)
{
	const int w = s->w;
	vec low[NOISY], high[NOISY];
	int opaque = 1;
	size_t row = 0;
	clear_uses(tables, count);
	for (int k = 0; k < NOISY; k++)
	COUNTS(k, NOISY, whole(low), whole(high))
		low[k] = high[k] = SPLAT32(0);
	for (int ty = 0, first = 0; ROWS_OF_TILES(ty, first); ty++, first += s->across)
	LOOP(
		writes(ty, first, row, opaque, whole(to), whole(tables), whole(low), whole(high))
		keeps(ty >= 0 && ty <= s->down && first >= 0 && first <= s->all && row <= n && (opaque == 0 || opaque == 1))
		lessens(s->down - ty)
	)
	{
		const int rows = rows_at(s, ty);
		const size_t size = rows * (size_t) w;
		if (size > n - row)
			break;
		uint32_t *const band = to + row;
		opaque &= predict_band(s, ty, first, rows, band);
		for (int tx = 0; tx < s->across; tx++)
		COUNTS(tx, s->across, whole(tables), whole(low), whole(high))
		{
			const unsigned group = s->tiles[first + tx].group - s->calm;
			const int x = tx * TILE, cols = w - x < TILE ? w - x : TILE;
			if (group >= (unsigned) count)
				continue;
			note_range(band + x, w, rows, cols, &low[group], &high[group]);
			/* A JPEG file has its edges in the same row of all blocks. */
			const int start = (tx * 5 + ty * 3) % step;
			count_rows(band + x, w, rows, cols, start < rows ? start : 0, step, transparent, tables[group].uses);
		}
		row += size;
	}
	for (int k = 0; k < count; k++)
	COUNTS(k, count, whole(tables))
		weigh_group(tables[k].uses, transparent, low[k], high[k]);
	return opaque;
}

/* The same for a picture whose values aren't kept, because it's too large. The
 * other rows can have any value. */
STEP unsigned
count_noisy(const Photo *s, int transparent, Noisy *tables, int count)
PROMISE(
	PHOTO(s)
	needs((s->calm == 0 || s->calm == 1) && count >= 1 && count <= NOISY && object(tables, sizeof(Noisy) * count))
	needs(transparent == 0 || transparent == 1)
	writes(whole(tables))
	gives(returned >= 1)
)
{
	uint32_t copy[VIEW_SIZE], tile[TILE * TILE];
	size_t all = 0, counted = 0;
	clear_uses(tables, count);
	for (int ty = 0, first = 0; ROWS_OF_TILES(ty, first); ty++, first += s->across)
	LOOP(
		writes(ty, first, all, counted, whole(copy), whole(tile), whole(tables))
		keeps(ty >= 0 && ty <= s->down && first >= 0 && first <= s->all)
		lessens(s->down - ty)
	)
		for (int tx = 0; tx < s->across; tx++)
		COUNTS(tx, s->across, all, counted, whole(copy), whole(tile), whole(tables))
		{
			const Tile now = s->tiles[first + tx];
			const unsigned group = now.group - s->calm;
			if (group >= (unsigned) count)
				continue;
			const View v = view(s, tx, ty, copy);
			if (v.rows < 1)
				continue;
			const int rows = (v.rows + COUNT_STEP - 1) / COUNT_STEP;
			predict_tile(now.mode, v.block, v.stride, COUNT_STEP * v.stride, rows, tile, TILE);
			if (s->related)
				relate_tile(tile, rows, TILE, TILE, now);
			count_tile(tile, rows * TILE, transparent, tables[group].uses);
			all += v.rows;
			counted += rows;
		}
	for (int k = 0; k < count; k++)
	COUNTS(k, count, whole(tables))
		for (int color = 0; color < 3 + transparent; color++)
		COUNTS(color, 3 + transparent, whole(tables))
			for (int i = 0; i < LITERALS; i++)
			COUNTS(i, LITERALS, whole(tables))
				tables[k].uses[color][i] = tables[k].uses[color][i] * WEIGHT + 2;
	const unsigned weight = counted ? all * 256 / counted : 256;
	return weight ? weight : 256;
}

/* Are nearly all values of a group small enough for its table of all? There have
 * to be more than `least` uses. */
static int
is_small(const uint32_t (*uses)[GREENS], uint32_t least)
PROMISE(
	needs(object(uses, sizeof(Uses)))
	writes()
)
{
	uint32_t all = 0, green = 0, red = 0, blue = 0;
	for (int i = 0; i < LITERALS; i++)
	COUNTS(i, LITERALS, all)
		all += uses[0][i];
	for (int i = -16; i < 16; i++)
	COUNTS(i, 16, green)
		green += uses[0][i & 255];
	for (int i = -8; i < 8; i++)
	COUNTS(i, 8, red, blue)
		red += uses[1][i & 255], blue += uses[2][i & 255];
	return all > least && (all - green) + (all - red) + (all - blue) < all / 4;
}

#define PHOTO_HEAD(tiles) (HEAD_ROOM + 2 * IMAGE_ROOM(tiles) + FACTORS_ROOM(tiles) + ITEM_CODES + NOISY * NOISY_CODES)

/* Write everything before the pixels of a photo, and fill the tables. Each use
 * in a noisy group stands for `weight` / 256 pixels. The result is about how
 * many bits the pixels take. */
static size_t
write_photo_head(Bits *b, const Photo *s, int opaque, Calm *c, Noisy *tables, unsigned weight)
PROMISE(
	needs(object(s, sizeof(Photo)) && SIZES_OF(s) && GROUPS(s) && object(s->tiles, sizeof(Tile) * s->all))
	needs(BITS(b, PHOTO_HEAD(s->all)) && b->used == 0 && weight >= 1)
	needs(s->calm ? object(c, sizeof(Calm)) : missing(c))
	needs(object(tables, sizeof(Noisy) * NOISY_COUNT(s)))
	writes(*b, whole(b->out), whole(tables); c != NULL: whole(c))
	gives(WROTE(b, PHOTO_HEAD(s->all) - 8))
)
{
	const int noisy = s->count - s->calm;
	uint8_t *const start = b->out;
	(void) start;              /* It is only for the proof. */
	write_size(b, s->w, s->h, opaque);
	put(b, 1 | 0 << 1 | (TILE_BITS - 2) << 3, 6);
	write_image(b, s->tiles, s->all, 0);
	/* Subtract green. */
	put(b, 1 | 2 << 1, 3);
	if (s->related) {
		put(b, 1 | 1 << 1 | (TILE_BITS - 2) << 3, 6);
		write_factors(b, s->tiles, s->all);
	}
	put(b, 0, 1);
	if (s->calm)
		put(b, 1 | CACHE_BITS << 1, 5);
	else
		put(b, 0, 1);
	put(b, s->count > 1, 1);
	if (s->count > 1) {
		put(b, TILE_BITS - 2, 3);
		spill(b);
		/* The groups of a photo without flat parts have hardly any runs. */
		if (s->calm)
			write_group_image(b, s->tiles, s->all, s->across);
		else
			write_image(b, s->tiles, s->all, 1);
	}
	spill(b);
	size_t bits = s->calm ? write_item_codes(b, c->t.uses, CACHE_BITS, c->table) : 0;
	for (int k = 0; k < noisy; k++)
	LOOP(
		writes(k, bits, *b, whole(start), whole(tables))
		keeps(k >= 0 && k <= noisy && PENDING(b, 7) && together(b->out, start))
		keeps(moved(b->out, start) <= HEAD_ROOM + 2 * IMAGE_ROOM(s->all) + FACTORS_ROOM(s->all) + ITEM_CODES + (size_t) k * NOISY_CODES - 8)
		lessens(noisy - k)
	)
	{
		remember(b->out, start);
		tables[k].small = is_small(tables[k].uses, 8192 * 256 * WEIGHT / weight);
		bits += write_noisy_codes(b, tables + k, !opaque) / WEIGHT * weight / 256;
		fill_tables(tables + k);
	}
	return bits;
}

/* How far writing the pixels has come */
typedef struct {
	Line p;                    /* the row */
	size_t i, item, size;      /* the next pixel and item, and complete bytes */
	uint64_t bits, used;
} Progress;
#define PROGRESS(g, s, n, count, all) (LINE((g)->p, s, n) && (g)->i <= (n) + LENGTH_MAX && (g)->item <= (count) && \
	(g)->size <= (all) - 8 && (g)->used <= 7)

/* Room for a row: twice as much as it can need, so that there is enough for
 * each part of it */
#define ROW_ROOM(s) (2 * NOISY_ROOM((s)->w) + WRITE_ROOM)

/* Write the rows of a photo, as long as there surely is room. If its values
 * aren't kept, they are predicted here again, in bands. The result is
 * 0, NO_ROOM, NOT_OPAQUE, or an HTTP status.
 * Proof: parts 2 */
static int
write_photo_rows(const Photo *s, int opaque, const uint32_t *values, uint32_t *band, const uint64_t *table, const Item *items, size_t count,
	const Noisy *tables, size_t n, uint8_t *out, size_t room, Progress *g)
PROMISE(
	PHOTO(s)
	needs(GROUPS(s) && n >= (size_t) s->w && n <= VP8L_AREA)
	needs((values != NULL || !s->calm) && (values != NULL ? object(values, sizeof(uint32_t) * n) : missing(values)))
	needs(s->calm ? object(table, sizeof(uint64_t) * TABLE) : missing(table))
	needs(count <= MOST_BUFFER / sizeof(Item) && (s->calm ? object(items, sizeof(Item) * (count + 4)) : missing(items)))
	needs(values != NULL ? missing(band) : object(band, sizeof(uint32_t) * (TILE * (size_t) s->w)))
	needs(object(tables, sizeof(Noisy) * NOISY_COUNT(s)))
	needs(room >= 8 && room <= MOST_BUFFER && object(out, room) && object(g, sizeof(Progress)) && PROGRESS(g, s, n, count, room))
	writes(whole(out), *g; band != NULL: whole(band))
	gives(PROGRESS(g, s, n, count, room) && (returned == 0 || returned == NOT_OPAQUE || returned == NO_ROOM || returned == 415))
)
{
	const int w = s->w, noisy = NOISY_COUNT(s);
	const size_t most = 4 * n + VP8L_MORE;
	int predicted = -1, status = 0;
	Progress now = *g;
	for (; IS_INSIDE(now.p, s, n); now.p = next_row(now.p, s))
	LOOP(
		writes(now, predicted, status, whole(out); band != NULL: whole(band))
		keeps(PROGRESS(&now, s, n, count, room) && status == 0)
		lessens(s->h - now.p.y)
	)
	{
		const int ty = now.p.y >> TILE_BITS;
		const size_t row = now.p.row, stop = row + w;
		if (now.size > most)
			status = 415;
		else if (room - now.size < ROW_ROOM(s))
			status = NO_ROOM;
		else if (!values && ty != predicted) {
			predicted = ty;
			if (!predict_band(s, ty, now.p.first, rows_at(s, ty), band) && opaque)
				status = NOT_OPAQUE;
		}
		if (status)
			break;
		const uint32_t *const line = values ? values + row : band + now.p.y % TILE * (size_t) w;
		const Tile *const tiles = s->tiles + now.p.first;
		while (now.i >= row && now.i < stop)
		LOOP(
			writes(now.i, now.item, now.size, now.bits, now.used, whole(out))
			keeps(PROGRESS(&now, s, n, count, room))
			lessens(n + LENGTH_MAX - now.i)
		)
		{
			const int x = now.i - row, end = s->calm ? span_end(tiles, s->across, w, x) : w;
			Top to = { out + now.size, now.bits, now.used };
			if (room - now.size < NOISY_ROOM(w) + WRITE_ROOM)
				break;
			if (!s->calm || tiles[x >> TILE_BITS].group) {
				write_noisy(&to, tables, noisy, s->calm, tiles, line, x, end);
				now.i = row + end;
			}
			else {
				if (count - now.item < BEFORE)
					break;
				const Item *const some = items + now.item;
				const size_t more = some[0];
				if (count - now.item - BEFORE < more || !write_items(&to, room - now.size, table, some + BEFORE, more))
					break;
				now.i = row + end + some[1] % (LENGTH_MAX + 1);
				now.item += BEFORE + more;
			}
			now.size = to.out - out;
			now.bits = to.bits;
			now.used = to.used;
		}
	}
	*g = now;
	return status;
}

/* Write a photo whose tokens and uses are known, after `size` bytes */
static int
write_photo_file(const Photo *s, int opaque, const uint32_t *values, uint32_t *band, Calm *c, const Item *items, size_t count,
	Noisy *tables, unsigned weight, size_t n, Buffer *out)
PROMISE(
	PHOTO(s)
	needs(GROUPS(s) && n >= (size_t) s->w && n <= VP8L_AREA)
	needs((values != NULL || !s->calm) && (values != NULL ? object(values, sizeof(uint32_t) * n) : missing(values)))
	needs(s->calm ? object(c, sizeof(Calm)) : missing(c))
	needs(count <= MOST_BUFFER / sizeof(Item) && (s->calm ? object(items, sizeof(Item) * (count + 4)) : missing(items)))
	needs(values != NULL ? missing(band) : object(band, sizeof(uint32_t) * (TILE * (size_t) s->w)))
	needs(object(tables, sizeof(Noisy) * NOISY_COUNT(s)) && weight >= 1)
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(heap, whole(tables), *out; band != NULL: whole(band); c != NULL: whole(c); out->data != NULL: whole(out->data))
	frees(out->data)
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
	gives(((returned == 413 || returned == 415 || returned == NOT_OPAQUE) && out->size == before(out->size)) || (!returned && AT_MOST(out, n)))
)
{
	const size_t start = out->size, most = 4 * n + VP8L_MORE, slack = (size_t) TILE * s->w * 8 + ROW_ROOM(s);
	if (!buffer_reserve(out, PHOTO_HEAD(s->all)))
		return 413;
	Bits b = { out->data + start, 0, 0 };
	const size_t bits = write_photo_head(&b, s, opaque, c, tables, weight);
	const size_t head = b.out - (out->data + start);
	if (head > most || bits / 8 > most - head)
		return 415;
	Progress g = { .size = head, .bits = b.used ? b.bits << (64 - b.used) : 0, .used = b.used };
	const uint64_t *const table = c ? c->table : NULL;
	/* The bits are only counted for some of the pixels. Hardly any photo needs
	 * more room, and none gets larger than the simple way. */
	if (!buffer_reserve(out, head + bits / 8 + bits / 256 + slack))
		return 413;
	int status = write_photo_rows(s, opaque, values, band, table, items, count, tables, n, out->data + start, out->room - start, &g);
	if (status == NO_ROOM) {
		out->size = start + g.size;
		const int more = buffer_reserve(out, most + 2 * slack - g.size);
		out->size = start;
		if (!more)
			return 413;
		status = write_photo_rows(s, opaque, values, band, table, items, count, tables, n, out->data + start, out->room - start, &g);
	}
	if (status)
		return status == NO_ROOM ? 413 : status;
	uint8_t *const last = out->data + start + g.size;
	if (g.used)
		*last &= (1 << g.used) - 1;
	const size_t size = g.size + (g.used > 0);
	if (size > most)
		return 415;
	out->size = start + size;
	return 0;
}

/* Write a photo as if it were opaque, or not. */
static int
write_photo_as(Vp8l *v, const Photo *s, int opaque, size_t n, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	PHOTO(s)
	needs(GROUPS(s) && n >= (size_t) s->w && n <= VP8L_AREA && (opaque == 0 || opaque == 1))
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	APPENDS(v, out)
	gives(((returned == 413 || returned == 415 || returned == NOT_OPAQUE) && out->size == before(out->size)) || (!returned && AT_MOST(out, n)))
)
{
	/* The values of a large picture are only kept if copies need them: the
	 * way to the memory and back takes too long. */
	const int kept = s->calm || s->careful, count = NOISY_COUNT(s), step = count_step(n);
	if (kept && !make_tables(v, n, n + 8))
		return 413;
	Noisy *const tables = malloc(sizeof(Noisy) * count);
	Calm *const c = s->calm ? malloc(sizeof(Calm)) : NULL;
	uint32_t *const band = kept ? NULL : malloc(sizeof(uint32_t) * (TILE * (size_t) s->w));
	Buffer items = { 0 };
	int status = tables && (c || !s->calm) && (band || kept) ? 0 : 413;
	if (!status && kept && !predict_and_count(s, v->tokens, n, !opaque, tables, count, step) && opaque)
		status = NOT_OPAQUE;
	if (!status && s->calm)
		status = find_photo_tokens(s, v->tokens, v->above, v->left, opaque, c, n, &items);
	if (!status) {
		const unsigned weight = kept ? 256u * step : count_noisy(s, !opaque, tables, count);
		status = write_photo_file(s, opaque, kept ? v->tokens : NULL, band, c, (const Item *) items.data, items.size / sizeof(Item),
			tables, weight, n, out);
	}
	free(items.data);
	free(band);
	free(c);
	free(tables);
	return status;
}

/* Choose the factors of all tiles, by every 2nd row. */
static void
relate_all(Photo *s)
PROMISE(
	PHOTO(s)
	needs(s->calm == 0 || s->calm == 1)
	writes(s->related, whole(s->tiles))
	gives(s->related == 1)
)
{
	enum { STEP_OF_ROWS = 2 };
	uint32_t copy[VIEW_SIZE], tile[TILE * TILE];
	for (int ty = 0, first = 0; ROWS_OF_TILES(ty, first); ty++, first += s->across)
	LOOP(
		writes(ty, first, whole(copy), whole(tile), whole(s->tiles))
		keeps(ty >= 0 && ty <= s->down && first >= 0 && first <= s->all)
		lessens(s->down - ty)
	)
		for (int tx = 0; tx < s->across; tx++)
		COUNTS(tx, s->across, whole(copy), whole(tile), whole(s->tiles))
		{
			Tile *const t = s->tiles + first + tx;
			const View v = view(s, tx, ty, copy);
			/* Where most pixels are zeros, they should stay so. */
			if (v.rows < 1 || (s->calm && !t->group && t->flat > 40))
				continue;
			const int rows = (v.rows + STEP_OF_ROWS - 1) / STEP_OF_ROWS;
			predict_tile(t->mode, v.block, v.stride, STEP_OF_ROWS * v.stride, rows, tile, TILE);
			relate_colors(tile, rows, t);
		}
	s->related = 1;
}

/* The sampled rows can lack the only pixels which are not opaque. */
static int
write_photo(Vp8l *v, Photo *s, size_t n, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	PHOTO(s)
	needs(n >= (size_t) s->w && n <= VP8L_AREA)
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(heap, s->opaque, s->calm, s->count, s->related, whole(s->tiles), VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
	gives(((returned == 413 || returned == 415) && out->size == before(out->size)) || (!returned && AT_MOST(out, n)))
)
{
	survey(s, 0);
	classify(s);
	if (s->careful)
		relate_all(s);
	const int status = write_photo_as(v, s, s->opaque == 1, n, out);
	if (status != NOT_OPAQUE)
		return status;
	/* This time, it can't have the same reason. */
	const int again = write_photo_as(v, s, 0, n, out);
	return again == NOT_OPAQUE ? 413 : again;
}

/* ---- The choice ---- */

/* Pixels of some rows which differ from the left one and the one above, how
 * many of them would be in a cache, and how many end four runs of equal pixels
 * that were there before, with the same colors and lengths. A few pixels alone
 * are no sign of a pattern: most smooth edges of a shape are the same, but the
 * space between them isn't. */
typedef struct {
	size_t all, fresh, known, again;
} Look;
enum { LOOKS = 32, SEEN_BITS = 12, RUNS = 4 };    /* rows, or a few more */

/* Without `runs`, nothing is said about them, which takes less time. */
STEP Look
look_at(const uint32_t *pixels, size_t reach, int stride, int w, int h, int runs)
PROMISE(
	needs(PIXELS_OF(pixels, reach, stride, w, h, (size_t) w))
	writes()
)
{
	uint32_t cache[1 << CACHE_BITS] = { 0 }, seen[1 << SEEN_BITS] = { 0 }, last = 0;
	Look l = { 0 };
	const int step = h / LOOKS + 1;
	size_t at = stride;
	for (int y = 1; y < h && at <= reach - w; y += step, at += (size_t) step * stride)
	LOOP(
		writes(y, at, l, last, whole(cache), whole(seen))
		keeps(y >= 1 && y <= h + step && at >= (size_t) stride && at <= reach + (size_t) step * stride)
		lessens(h + step - y)
	)
	{
		const uint32_t *const p = pixels + at, *const up = p - stride;
		int from = 0;          /* where the last run began */
		if (w > 1 && p[1] == p[0])
			cache[cache_entry(p[0], 32 - CACHE_BITS)] = p[0];
		for (int x = 1; x < w; x += 16)
		LOOP(
			writes(x, from, last, l.fresh, l.known, l.again, whole(cache), whole(seen))
			keeps(x >= 1 && x <= w + 15 && from >= 0 && from < w)
			lessens(w + 15 - x)
		)
			for (uint32_t others = last_changes(p + x, p[x - 1], w - x); others; others &= others - 1)
			LOOP(
				writes(others, from, last, l.fresh, l.known, l.again, whole(cache), whole(seen))
				keeps(others >> 16 == 0 && (w - x >= 16 || others >> (w - x) == 0) && from >= 0 && from < w)
				lessens(others)
			)
			{
				const int at = x + __builtin_ctz(others);
				const uint32_t now = p[at], place = cache_entry(now, 32 - CACHE_BITS);
				const unsigned fresh = now != up[at];
				l.fresh += fresh;
				l.known += fresh & (cache[place] == now);
				cache[place] = now;
				if (runs) {
					/* A number for the last runs: each one shifts it. */
					last = last * (0x9e3779b1u << 32 / RUNS) + (now + (uint32_t) (at - from - 1) * 0x85ebca6bu) * 0x1e35a7bdu;
					const uint32_t slot = (last ^ last >> 15) * 0x2c1b3c6du >> (32 - SEEN_BITS);
					l.again += fresh & (seen[slot] == last);
					seen[slot] = last;
				}
				from = at;
			}
		l.all += w - 1;
	}
	return l;
}

/* The difference of each channel */
INLINE uint32_t
step_from(uint32_t a, uint32_t b)
{
	const uint32_t high = (a | 0x00ff00ff) - (b & 0xff00ff00), low = (a | 0xff00ff00) - (b & 0x00ff00ff);
	return (high & 0xff00ff00) | (low & 0x00ff00ff);
}

/* Do nearly all pixels differ from their left ones by a few values? Then what is
 * left of a prediction repeats, however many colors there are. `fresh` is from
 * look_at(). In a photo, the first of its rows say no. */
STEP int
is_steady(const uint32_t *pixels, size_t reach, int stride, int w, int h, size_t fresh)
PROMISE(
	needs(PIXELS_OF(pixels, reach, stride, w, h, (size_t) w))
	writes()
)
{
	uint32_t cache[1 << CACHE_BITS] = { 0 };
	const int step = h / LOOKS + 1;
	size_t at = stride, others = 0;
	for (int y = 1; y < h && at <= reach - w && others * 16 < fresh; y += step, at += (size_t) step * stride)
	LOOP(
		writes(y, at, others, whole(cache))
		keeps(y >= 1 && y <= h + step && at >= (size_t) stride && at <= reach + (size_t) step * stride)
		lessens(h + step - y)
	)
	{
		const uint32_t *const p = pixels + at, *const up = p - stride;
		uint32_t left = 0;
		for (int x = 1; x < w; x++)
		LOOP(writes(x, left, others, whole(cache)) keeps(x >= 1 && x <= w) lessens(w - x))
		{
			const uint32_t now = step_from(p[x], p[x - 1]), place = cache_entry(now, 32 - CACHE_BITS);
			others += (now != left) & (now != step_from(up[x], up[x - 1])) & (cache[place] != now);
			cache[place] = now;
			left = now;
		}
	}
	return others * 16 < fresh;
}

/* About how many bits a photo takes for each 1024 pixels, from the first part
 * of the survey. 64 of them with an energy of e take 192 log2(1 + e / 96)
 * bits. If it's gray, all of this is in one channel: 64 log2(1 + 7 e / 64). */
static size_t
photo_bits(const Photo *s, int gray)
PROMISE(
	needs(object(s, sizeof(Photo)) && SIZES_OF(s) && object(s->tiles, sizeof(Tile) * s->all))
	writes()
)
{
	size_t tiles = 0;
	uint64_t sum = 0;
	for (int ty = 0, first = 0; ROWS_OF_TILES(ty, first); ty++, first += s->across)
	LOOP(
		writes(ty, first, tiles, sum)
		keeps(ty >= 0 && ty <= s->down && first >= 0 && first <= s->all)
		lessens(s->down - ty)
	)
	{
		if (!is_first(s, ty))
			continue;
		for (int tx = 0; tx < s->across; tx++)
		COUNTS(tx, s->across, sum)
		{
			const unsigned e = s->tiles[first + tx].energy, x = 256 + (gray ? 28 * e : e * 8 / 3), top = 31 - __builtin_clz(x);
			/* a logarithm in steps of 1/256, linear between powers of two */
			sum += (top - 8) * 256 + ((x << 8 >> top) - 256);
		}
		tiles += s->across;
	}
	return tiles ? sum * (gray ? 4 : 12) / tiles : 0;
}

/* A photo before its survey. Returns 0 if memory runs out. */
INLINE int
photo_begin(Photo *s, const uint32_t *pixels, size_t reach, int stride, int w, int h, size_t whole)
{
	*s = (Photo) { .pixels = pixels, .reach = reach, .stride = stride, .w = w, .h = h, .across = (w + TILE - 1) / TILE, .down = (h + TILE - 1) / TILE, .careful = whole <= CAREFUL };
	s->all = s->across * s->down;
	s->tiles = malloc(sizeof(Tile) * s->all);
	return s->tiles != NULL;
}

/* Begin with a photo, and survey some of its tiles. Returns 0 if memory runs
 * out. */
INLINE int
photo_new(Photo *s, const uint32_t *pixels, size_t reach, int stride, int w, int h, size_t whole)
{
	if (!photo_begin(s, pixels, reach, stride, w, h, whole))
		return 0;
	s->opaque = pixels[0] >> 24 == 255;
	survey(s, 1);
	return 1;
}

/* Predict all pixels, and write copies of what is left. */
static int
write_gradient(Vp8l *v, Photo *s, size_t n, int cache_bits, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	PHOTO(s)
	needs(n >= (size_t) s->w && n <= VP8L_AREA && cache_bits >= 7 && cache_bits <= CACHE_BITS)
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(heap, s->opaque, s->calm, s->related, whole(s->tiles), VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
	gives(((returned == 413 || returned == 415) && out->size == before(out->size)) || (!returned && AT_MOST(out, n)))
)
{
	survey(s, 0);
	s->calm = 0;
	if (s->careful && !s->few)
		relate_all(s);
	return write_drawing(v, s, n, cache_bits, 1, out);
}

/* The other way, if a picture isn't a drawing */
INLINE int
write_predicted(Vp8l *v, Photo *s, size_t n, int cache_bits, Buffer *out)
{
	return s->few ? write_gradient(v, s, n, cache_bits, out) : write_photo(v, s, n, out);
}

/* Behind `start` there is a file with this size and then another one, unless
 * writing them failed. Keep the smaller one. The result is whether that's the
 * second one. */
static int
keep_smaller(Buffer *out, size_t start, size_t one, int first, int second)
PROMISE(
	needs(object(out, sizeof(Buffer)) && BUFFER(out) && start <= out->size && one <= out->size - start)
	writes(out->size; out->data != NULL: whole(out->data))
	gives((returned == 0 && out->size == start + one) || (returned == 1 && !second && out->size == before(out->size) - one))
	gives(!returned || first || out->size - start < one)
)
{
	const size_t two = out->size - start - one;
	const int better = !second && (first || two < one);
	if (better && one)
		memmove(out->data + start, out->data + start + one, two);
	out->size = start + (better ? two : one);
	return better;
}

/* Write a picture in both ways, and keep the smaller one. */
static int
write_smaller(Vp8l *v, Photo *s, size_t n, int cache_bits, int *is_photo, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	PHOTO(s)
	needs(n >= (size_t) s->w && n <= VP8L_AREA && cache_bits >= 7 && cache_bits <= CACHE_BITS && object(is_photo, sizeof(int)))
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(heap, *is_photo, s->opaque, s->calm, s->count, s->related, whole(s->tiles), VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
	gives(((returned == 413 || returned == 415) && out->size == before(out->size)) || (!returned && AT_MOST(out, n)))
)
{
	const size_t start = out->size;
	const int first = write_drawing(v, s, n, cache_bits, 0, out);
	const size_t drawing = out->size - start;
	const int second = write_predicted(v, s, n, cache_bits, out);
	*is_photo = keep_smaller(out, start, drawing, first, second);
	return first && second ? second : 0;
}

/* A copy whose size isn't constant. Next to calls that return new memory, a
 * proof about it would take very long. */
INLINE void
copy_line(uint32_t *to, const uint32_t *from, int w)
PROMISE(
	needs(w >= 1 && w <= 8192 && object(to, sizeof(uint32_t) * w) && object(from, sizeof(uint32_t) * w))
	writes(whole(to))
)
{
	memcpy(to, from, sizeof(uint32_t) * w);
}

/* Write it with one prediction for all pixels, from the left. */
static int
write_from_left(Vp8l *v, Photo *s, size_t n, int cache_bits, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	PHOTO(s)
	needs(n >= (size_t) s->w && n <= VP8L_AREA && cache_bits >= 7 && cache_bits <= CACHE_BITS)
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(heap, s->single, s->related, whole(s->tiles), VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
	gives(((returned == 413 || returned == 415) && out->size == before(out->size)) || (!returned && AT_MOST(out, n)))
)
{
	s->single = 1;
	s->related = 0;
	s->tiles[0] = (Tile) { .mode = 0 };
	return write_drawing(v, s, n, cache_bits, 1, out);
}

enum { DRAWING, PHOTOGRAPH, TRY_BOTH, GRADIENT, ROW_GRADIENT, TRY_STEADY };
/* `others` counts the pixels of 2048 that are in no cache, for TRY_STEADY. */
typedef struct { int cache_bits, way, few; unsigned others; } Choice;

/* Write a picture in the ways that find copies: of what two kinds of predictions
 * leave, or of the pixels. Keep the smallest one. If this was only a part of the
 * picture, `way` is the best one for all. */
static int
write_steady(Vp8l *v, Photo *s, size_t n, Choice c, int *way, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	PHOTO(s)
	needs(n >= (size_t) s->w && n <= VP8L_AREA && c.cache_bits >= 7 && c.cache_bits <= CACHE_BITS && object(way, sizeof(int)))
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(heap, *way, s->opaque, s->calm, s->single, s->related, whole(s->tiles), VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
	gives(((returned == 413 || returned == 415) && out->size == before(out->size)) || (!returned && AT_MOST(out, n)))
)
{
	const size_t start = out->size;
	const int first = write_gradient(v, s, n, c.cache_bits, out);
	const size_t one = out->size - start;
	const int second = write_from_left(v, s, n, c.cache_bits, out);
	*way = keep_smaller(out, start, one, first, second) ? ROW_GRADIENT : GRADIENT;
	const size_t best = out->size - start;
	const int failed = first && second;
	/* A color that is in no cache takes at least half a byte in a drawing. Finding
	 * no copies takes the longest. */
	if (!failed && (uint64_t) n * c.others / 4096 > best)
		return 0;
	const int third = write_drawing(v, s, n, c.cache_bits, 0, out);
	/* A small part doesn't show how much a drawing can copy from the others, for
	 * example along the rings of a circle. */
	const size_t drawing = out->size - start - best;
	const int close = !third && drawing / 9 * 5 < best;
	if (keep_smaller(out, start, best, failed, third) || close)
		*way = DRAWING;
	return failed && third ? third : 0;
}

INLINE int
write_best(Vp8l *v, Photo *s, size_t n, Choice c, int *way, Buffer *out)
{
	if (c.way == TRY_STEADY)
		return write_steady(v, s, n, c, way, out);
	int photo = 0;
	const int status = write_smaller(v, s, n, c.cache_bits, &photo, out);
	*way = photo ? PHOTOGRAPH : DRAWING;
	return status;
}

/* Which part of a picture tells the best way for all of it: bands of so many
 * rows, and some of their columns */
typedef struct {
	int bands, rows, w;
} Part;
#define PART(t, width, height) ((t).bands >= 1 && (t).bands <= TRIAL / TILE && (t).rows >= 1 && (t).rows <= TILE && (t).rows <= (height) && (t).w >= 1 && (t).w <= (width))

/* Steady pictures are written three times, so their part is small. */
static Part
part_for(Choice c, int w, int h)
PROMISE(
	needs(VP8L_SIDES(w, h))
	writes()
	gives(PART(returned, w, h))
)
{
	enum { SHARE = 8, LEAST = 64, MOST = 1 << 15 };
	if (c.way != TRY_STEADY)
		return (Part) { TRIAL / TILE, h < TILE ? h : TILE, w };
	const int rows = h < TILE ? h : TILE, bands = h / rows < TRIAL / TILE ? h / rows : TRIAL / TILE;
	const size_t all = (size_t) w * h / SHARE, most = (all < MOST ? all : MOST) / (bands * rows), some = most < LEAST ? LEAST : most;
	return (Part) { bands, rows, (size_t) w < some ? w : (int) some };
}

/* The same for a part of the picture, to find out which way is better */
static int
try_part(Vp8l *v, const uint32_t *pixels, size_t reach, int stride, int w, int h, int moves, Choice c, int *way, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	needs(PIXELS_OF(pixels, reach, stride, w, h, (size_t) w) && c.cache_bits >= 7 && c.cache_bits <= CACHE_BITS)
	needs(object(way, sizeof(int)) && object(out, sizeof(Buffer)) && BUFFER(out))
	writes(heap, *way, VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size == before(out->size) && (returned == 0 || returned == 413 || returned == 415))
)
{
	const Part part = part_for(c, w, h);
	const int rows = part.bands * part.rows;
	const size_t start = out->size, n = (size_t) rows * part.w;
	uint32_t *const some = malloc(sizeof(uint32_t) * n);
	Photo s = { 0 };
	int status = 413;
	if (some) {
		size_t to = 0;
		for (int i = 0; i < rows; i++, to += part.w)
		LOOP(
			writes(i, to, whole(some))
			keeps(i >= 0 && i <= rows && to == (size_t) i * part.w)
			lessens(rows - i)
		)
		{
			const int band = i / part.rows, y = (h - part.rows) * (2 * band + 1) / (2 * part.bands) + i % part.rows;
			const int x = (w - part.w) * (2 * band + 1) / (2 * part.bands);
			const size_t from = (size_t) y * stride + x;
			if (from <= reach - part.w)
				copy_line(some + to, pixels + from, part.w);
		}
		if (photo_new(&s, some, n, part.w, part.w, rows, (size_t) w * h)) {
			s.few = c.few;
			s.moves = moves;
			status = write_best(v, &s, n, c, way, out);
		}
	}
	free(s.tiles);
	free(some);
	out->size = start;
	return status;
}

/* A small cache is enough for a few colors, and its codes are short. */
static inline int
cache_for(size_t colors)
{
	const int top = 63 - __builtin_clzll(colors | 1);
	return top < 9 ? 7 : top > 11 ? CACHE_BITS : top - 2;
}

/* What to do with a photo after the first part of its survey */
static Choice
choose_way(const Photo *s)
PROMISE(
	PHOTO(s)
	writes()
	gives(returned.cache_bits >= 7 && returned.cache_bits <= CACHE_BITS)
)
{
	const Look l = look_at(s->pixels, s->reach, s->stride, s->w, s->h, 0);
	const size_t n = (size_t) s->w * s->h, photo = photo_bits(s, 0);
	const size_t drawing = l.all ? (9 * l.fresh + 9 * (l.fresh - l.known)) * 1024ull / l.all : 0;
	const int noisy = photo > 800;
	/* In a small picture, the codes of a photo take much space. With few colors
	 * or few new pixels, what is left of a prediction repeats often, unless
	 * factors between the colors change it. */
	const int few = n <= SMALL && (l.known * 10 >= l.fresh * 3 || l.fresh * 4 < l.all);
	/* Where the errors of a prediction repeat, they can take nearly nothing, or
	 * as much as in a photo. No estimate here knows, so try it. With few colors
	 * there are also few differences between them. That's no sign. */
	if (n > VP8L_COLORS && l.all && l.fresh * 64 > l.all && l.known * 32 <= l.fresh * NEARLY_ALL
		&& is_steady(s->pixels, s->reach, s->stride, s->w, s->h, l.fresh))
		return (Choice) { CACHE_BITS, TRY_STEADY, few, (l.fresh - l.known) * 2048ull / l.all };
	/* Many new colors, yet very little left after prediction. Even when
	 * rounding leaves a pattern instead of zeros, the errors repeat. On
	 * a steady slope, the differences along whole rows repeat too. */
	if (n > VP8L_COLORS && l.all) {
		if (!l.fresh && photo <= 100)
			return (Choice) { CACHE_BITS, ROW_GRADIENT, few, 0 };
		/* Along a circle the color changes often, but is usually
		 * already in the cache from another part of the same ring. */
		if (l.fresh * 2 > l.all && l.known * 4 > l.fresh * 3 && drawing > 2 * photo)
			return (Choice) { CACHE_BITS, ROW_GRADIENT, few, 0 };
		/* A strip of new colors on an otherwise quiet background
		 * can take most of the file even when it covers little area. */
		if ((!noisy || drawing > 4 * photo) && l.fresh * 16 > l.all && l.known * 3 < l.fresh)
			return (Choice) { CACHE_BITS, l.fresh == l.all ? ROW_GRADIENT : GRADIENT, few, 0 };
	}
	const int cache_bits = cache_for(l.fresh * (s->h / LOOKS + 1));
	/* There are few colors, so rounding makes many of the differences equal.
	 * But copies of the pixels themselves are better for a pattern. */
	if (noisy && l.known * 32 > l.fresh * NEARLY_ALL && l.fresh * 8 > l.all
		&& look_at(s->pixels, s->reach, s->stride, s->w, s->h, 1).again * 2 < l.fresh)
		return (Choice) { cache_bits, GRADIENT, few, 0 };
	/* The estimate for a photo is too low if most tiles are calm. */
	if (noisy && (drawing > 2 * photo || (n > SMALL && drawing * 2 > photo * 3 && l.known * 5 < l.fresh * 3)))
		return (Choice) { cache_bits, PHOTOGRAPH, few, 0 };
	return (Choice) { cache_bits, drawing * 5 <= photo * 4 ? DRAWING : TRY_BOTH, few, 0 };
}

/* Write a picture in one way. */
static int
write_as(Vp8l *v, Photo *s, size_t n, Choice c, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	PHOTO(s)
	needs(n >= (size_t) s->w && n <= VP8L_AREA && c.cache_bits >= 7 && c.cache_bits <= CACHE_BITS)
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(heap, s->opaque, s->calm, s->count, s->single, s->related, whole(s->tiles), VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
	gives(((returned == 413 || returned == 415) && out->size == before(out->size)) || (!returned && AT_MOST(out, n)))
)
{
	/* write_predicted() would do the same with one more call, but its proof needs too much memory here. */
	if (c.way == GRADIENT || (c.way == PHOTOGRAPH && s->few))
		return write_gradient(v, s, n, c.cache_bits, out);
	if (c.way == PHOTOGRAPH)
		return write_photo(v, s, n, out);
	if (c.way == ROW_GRADIENT)
		return write_from_left(v, s, n, c.cache_bits, out);
	return write_drawing(v, s, n, c.cache_bits, 0, out);
}

static int
write_chosen(Vp8l *v, Photo *s, size_t n, Choice c, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	PHOTO(s)
	needs(n >= (size_t) s->w && n <= VP8L_AREA && c.cache_bits >= 7 && c.cache_bits <= CACHE_BITS)
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(heap, s->opaque, s->calm, s->count, s->single, s->related, s->few, whole(s->tiles), VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
	gives(((returned == 413 || returned == 415) && out->size == before(out->size)) || (!returned && AT_MOST(out, n)))
)
{
	s->few = c.few;
	if (c.way == TRY_BOTH || c.way == TRY_STEADY) {
		int way = DRAWING;
		if (c.way == TRY_STEADY ? n <= TINY : s->h <= 2 * TRIAL || n <= SMALL)
			return write_best(v, s, n, c, &way, out);
		const int status = try_part(v, s->pixels, s->reach, s->stride, s->w, s->h, s->moves, c, &way, out);
		if (status == 413)
			return status;
		c.way = way;
	}
	return write_as(v, s, n, c, out);
}

/* A tiny picture has few pixels to look at, so the signs for these ways are
 * less sure. Then try the usual way for a photo, too. */
static int
write_checked(Vp8l *v, Photo *s, size_t n, Choice c, Buffer *out)
PROMISE(
	VP8L_NEEDS(v)
	PHOTO(s)
	needs(n >= (size_t) s->w && n <= VP8L_AREA && c.cache_bits >= 7 && c.cache_bits <= CACHE_BITS)
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(heap, s->opaque, s->calm, s->count, s->single, s->related, s->few, whole(s->tiles), VP8L_ALL(v); BUFFER_ALL(out))
	frees(v->tokens, v->scratch, v->above, v->left, out->data)
	VP8L_GIVES(v)
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
	gives(((returned == 413 || returned == 415) && out->size == before(out->size)) || (!returned && AT_MOST(out, n)))
)
{
	const size_t start = out->size;
	const int first = write_chosen(v, s, n, c, out);
	if (n > TINY || first == 413 || !(c.few || c.way == GRADIENT || c.way == ROW_GRADIENT))
		return first;
	const size_t one = out->size - start;
	s->single = 0;
	const int second = write_photo(v, s, n, out);
	keep_smaller(out, start, one, first, second);
	return first && second ? second : 0;
}

int
vp8l_any(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, int moves, Buffer *out)
{
	Photo s;
	if (!photo_new(&s, pixels, VP8L_REACH(stride, w, h), stride, w, h, (size_t) w * h))
		return 413;
	s.moves = moves;
	const int status = write_checked(v, &s, (size_t) w * h, choose_way(&s), out);
	free(s.tiles);
	return status;
}

/* ---- Tables of colors ---- */

/* Write the codes for indices and distances. The symbols of the indices have
 * another order in the file. Fill the table for them. The result is the number
 * of their bits. */
static size_t
write_index_codes(Bits *b, const uint32_t *uses, const uint32_t *fars, const uint8_t *symbols, uint64_t *table)
PROMISE(
	needs(BITS(b, INDEX_CODES) && object(uses, sizeof(uint32_t) * GREENS) && object(fars, sizeof(uint32_t) * DISTANCES) && object(symbols, LITERALS) && object(table, sizeof(uint64_t) * TABLE))
	writes(*b, whole(b->out), whole(table))
	gives(WROTE(b, INDEX_CODES - 8))
)
{
	uint32_t sorted[GREENS] = { 0 }, codes[SYMBOLS] = { 0 };
	for (int i = 0; i < LITERALS; i++)
	COUNTS(i, LITERALS, whole(sorted))
		sorted[symbols[i]] += uses[i];
	memcpy(sorted + LITERALS, uses + LITERALS, sizeof(uint32_t) * (GREENS - LITERALS));
	size_t bits = write_token_code(b, sorted, GREENS, codes);
	for (int i = 0; i < LITERALS; i++)
	COUNTS(i, LITERALS, whole(table))
		table[i] = entry(codes[symbols[i]]);
	fill_entries(codes + LITERALS, GREENS - LITERALS, table + LITERALS);
	/* Red, blue and alpha are always 0. */
	put_zeros(b);
	spill(b);
	return bits + write_distances(b, fars, table + FARS);
}

/* All that is between the head of a file and its items, and the whole table for
 * these. The result is the number of their bits. */
static size_t
write_index_start(Bits *b, const uint32_t *uses, const uint8_t *symbols, uint64_t *table)
PROMISE(
	needs(BITS(b, INDEX_HEAD) && PENDING(b, 7) && object(uses, sizeof(uint32_t) * COUNTS_ALL) && object(symbols, LITERALS) && object(table, sizeof(uint64_t) * TABLE))
	writes(*b, whole(b->out), whole(table))
	gives(WROTE(b, INDEX_CODES - 8))
)
{
	put(b, 0, 1);              /* no groups of codes */
	const size_t bits = write_index_codes(b, uses, uses + FARS, symbols, table);
	return bits + fill_raw(uses, table);
}

/* ---- Groups of codes for indices ---- */

/* Indices use only two codes, so their groups have fewer symbols than those of
 * a drawing. This is fast enough to look at all rows, and to move the tiles
 * more often. */
enum {
	INDEX_SYMBOLS = GREENS + DISTANCES,
	INDEX_ROOM = 512,          /* a power of two, so that a symbol is surely inside */
	INDEX_ROUNDS = 5,
	INDEX_TILES = 1 << 13,     /* more of them take too much memory */
	SUMMED = 256,              /* so many costs surely fit into 16 bits */
};
typedef struct {
	uint32_t uses[SEVERAL][INDEX_ROOM];
	uint64_t costs[INDEX_ROOM];   /* 16 bits for each group */
	uint64_t table[SEVERAL][TABLE];
} IndexGroups;
_Static_assert(SUMMED * MOST_COST <= 0xffff && GREENS % 4 == 0 && DISTANCES % 4 == 0, "");
/* The symbols of a tile are next to each other. */
typedef struct { uint32_t start, count; } Share;

/* The symbols of a tile are among all of them, but a proof can't know this. */
INLINE Share
share_of(Share x, uint32_t all)
{
	const uint32_t start = x.start < all ? x.start : all, left = all - start;
	return (Share) { start, x.count < left ? x.count : left };
}

#define SYMBOLS_OF(symbols, all) (object(symbols, sizeof(uint16_t) * ((size_t) (all) + 1)) && (all) <= MOST_BUFFER / sizeof(Item))

/* Sort the symbols of all items by their tiles, without the bits that have no code. */
static void
sort_symbols(const Item *items, size_t count, const Segment *list, size_t segments, Share *parts, int n, uint16_t *symbols)
PROMISE(
	needs(SEGMENTS(items, count, list, segments) && n >= 1 && n <= MOST_TILES && object(parts, sizeof(Share) * n) && SYMBOLS_OF(symbols, count))
	writes(whole(parts), whole(symbols))
)
{
	size_t i = 0;
	for (size_t k = 0; k < segments; k++)
	LOOP(writes(k, i, whole(parts)) keeps(k <= segments && i <= count) lessens(segments - k))
	{
		const size_t end = end_of(list[k], count);
		parts[tile_of(list[k], n)].count += end - i;
		i = end;
	}
	uint32_t all = 0;
	for (int k = 0; k < n; k++)
	COUNTS(k, n, all, whole(parts))
	{
		const uint32_t more = parts[k].count;
		parts[k] = (Share) { all, 0 };
		all += more;
	}
	i = 0;
	for (size_t k = 0; k < segments; k++)
	LOOP(writes(k, i, whole(parts), whole(symbols)) keeps(k <= segments && i <= count) lessens(segments - k))
	{
		Share *const to = &parts[tile_of(list[k], n)];
		const Share now = share_of(*to, count);
		const size_t end = end_of(list[k], count);
		uint32_t at = now.start + now.count;
		/* There is room for all of them, since the first loop has counted them. */
		if (end - i > count - at)
			break;
		for (; i < end; i++)
		LOOP(writes(i, at, whole(symbols)) keeps(i <= end && at <= count - (end - i)) lessens(end - i))
		{
			const unsigned x = items[i] / ITEM(1);
			symbols[at] = x < GREENS ? x : x - (FARS - GREENS);
			at += x < RAW;
		}
		to->count = at - now.start;
	}
}

/* What the symbols of a tile cost with each group */
INLINE Sum
cost_of_tile(const uint64_t *costs, const uint16_t *symbols, uint32_t all, Share part)
PROMISE(
	needs(object(costs, sizeof(uint64_t) * INDEX_ROOM) && SYMBOLS_OF(symbols, all))
	writes()
)
{
	const Share x = share_of(part, all);
	const uint32_t behind = x.start + x.count;
	Sum total = { { 0 } };
	for (uint32_t i = x.start; i < behind;)
	LOOP(writes(i, total) keeps(i >= x.start && i <= behind) lessens(behind - i))
	{
		const uint32_t end = behind - i < SUMMED ? behind : i + SUMMED;
		uint64_t sum = 0;
		for (; i < end; i++)
		COUNTS(i, end, sum)
			sum += costs[symbols[i] % INDEX_ROOM];
		total.cost[0] += sum & 0xffff, total.cost[1] += sum >> 16 & 0xffff, total.cost[2] += sum >> 32 & 0xffff, total.cost[3] += sum >> 48;
	}
	return total;
}

/* Count the symbols of a tile for its group, or with -1 for one that it leaves. */
INLINE void
count_symbols(uint32_t *uses, const uint16_t *symbols, uint32_t all, Share part, uint32_t by)
PROMISE(
	needs(object(uses, sizeof(uint32_t) * INDEX_ROOM) && SYMBOLS_OF(symbols, all))
	writes(bytes(uses, sizeof(uint32_t) * INDEX_ROOM))
)
{
	const Share x = share_of(part, all);
	const uint32_t behind = x.start + x.count;
	for (uint32_t i = x.start; i < behind; i++)
	COUNTS(i, behind, bytes(uses, sizeof(uint32_t) * INDEX_ROOM))
		uses[symbols[i] % INDEX_ROOM] += by;
}

/* About how many sixteenths of a bit the symbols of a group take, or those of two together, with their codes */
static uint64_t
index_size(const uint32_t *uses, const uint32_t *more)
PROMISE(
	needs(object(uses, sizeof(uint32_t) * INDEX_ROOM))
	needs(missing(more) || object(more, sizeof(uint32_t) * INDEX_ROOM))
	writes()
)
{
	return guessed_code(uses, more, GREENS) + guessed_code(uses + GREENS, more ? more + GREENS : NULL, DISTANCES);
}

/* Join two groups while this saves something, as in join_groups(). */
static int
join_index_groups(uint32_t (*uses)[INDEX_ROOM], Tile *tiles, int n, int groups)
PROMISE(
	needs(object(uses, sizeof(uint32_t) * SEVERAL * INDEX_ROOM) && TILES(tiles, n) && groups >= 2 && groups <= SEVERAL)
	writes(bytes(uses, sizeof(uint32_t) * SEVERAL * INDEX_ROOM), whole(tiles))
	gives(returned >= 1 && returned <= groups)
)
{
	uint8_t now[SEVERAL] = { 0, 1, 2, 3 };
	while (groups > 1)
	LOOP(
		writes(groups, whole(now), bytes(uses, sizeof(uint32_t) * SEVERAL * INDEX_ROOM))
		keeps(groups >= 1 && groups <= entered(groups))
		lessens(groups)
	)
	{
		uint64_t own[SEVERAL];
		int64_t least = INT64_MAX;
		int a = 0, b = 1;
		for (int x = 0; x < groups; x++)
		COUNTS(x, groups, whole(own))
			own[x] = index_size(uses[x], NULL);
		for (int x = 0; x < groups; x++)
		LOOP(writes(x, a, b, least) keeps(x >= 0 && x <= groups && a >= 0 && a < b && b < groups) lessens(groups - x))
			for (int y = x + 1; y < groups; y++)
			LOOP(writes(y, a, b, least) keeps(y > x && y <= groups && a >= 0 && a < b && b < groups) lessens(groups - y))
			{
				const int64_t loss = (int64_t) (index_size(uses[x], uses[y]) - own[x] - own[y]);
				if (loss < least)
					least = loss, a = x, b = y;
			}
		if (least > 0)
			break;
		groups--;
		for (int k = 0; k < INDEX_SYMBOLS; k++)
		COUNTS(k, INDEX_SYMBOLS, bytes(uses, sizeof(uint32_t) * SEVERAL * INDEX_ROOM))
		{
			uses[a][k] += uses[b][k];
			uses[b][k] = uses[groups][k];
		}
		for (int k = 0; k < SEVERAL; k++)
		COUNTS(k, SEVERAL, whole(now))
			now[k] = now[k] == b ? a : now[k] == groups ? b : now[k];
	}
	for (int k = 0; k < n; k++)
	COUNTS(k, n, whole(tiles))
		tiles[k].group = now[tiles[k].group % SEVERAL];
	return groups;
}

#define SHARES(parts, n) object(parts, sizeof(Share) * (n))

/* Move each tile to its cheapest group. That of the last tile is a bit cheaper, since this makes the picture with the
 * groups smaller. The result is whether one has moved. */
static int
move_index_tiles(IndexGroups *g, const uint16_t *symbols, uint32_t all, const Share *parts, Tile *tiles, int n, int groups)
PROMISE(
	needs(object(g, sizeof(IndexGroups)) && SYMBOLS_OF(symbols, all) && TILES(tiles, n) && SHARES(parts, n) && groups >= 2 && groups <= SEVERAL)
	writes(bytes(g->uses, sizeof(g->uses)), whole(tiles))
)
{
	unsigned last = SEVERAL;
	int moved = 0;
	for (int k = 0; k < n; k++)
	COUNTS(k, n, last, moved, bytes(g->uses, sizeof(g->uses)), whole(tiles))
	{
		const Share part = parts[k];
		const Sum sum = cost_of_tile(g->costs, symbols, all, part);
		const unsigned from = tiles[k].group % SEVERAL;
		unsigned best = part.count ? from : last % SEVERAL;
#define PRICE(j) ((int64_t) sum.cost[(j) % SEVERAL] - (last == (unsigned) (j) ? 24 : 0))
		for (int j = 0; j < groups && part.count; j++)
		COUNTS(j, groups, best)
			best = PRICE(j) < PRICE(best) ? j : best;
#undef PRICE
		best %= SEVERAL;
		tiles[k].group = last = best;
		if (best == from)
			continue;
		moved = 1;
		count_symbols(g->uses[from], symbols, all, part, -1u);
		count_symbols(g->uses[best], symbols, all, part, 1);
	}
	return moved;
}

/* Find the groups of tiles whose symbols are sorted. They begin with what the tiles cost with a single group. */
static int
find_index_groups(IndexGroups *g, const uint32_t *uses, const uint16_t *symbols, uint32_t all, const Share *parts, Sum *sums, Tile *tiles, int n)
PROMISE(
	needs(object(g, sizeof(IndexGroups)) && object(uses, sizeof(uint32_t) * COUNTS_ALL) && SYMBOLS_OF(symbols, all) && TILES(tiles, n) && SHARES(parts, n))
	needs(object(sums, sizeof(Sum) * n) && n >= SEVERAL_TILES)
	writes(bytes(g->uses, sizeof(g->uses)), bytes(g->costs, sizeof(g->costs)), whole(sums), whole(tiles))
	gives(returned >= 1 && returned <= SEVERAL)
)
{
	const int most = n / SEVERAL_TILES + 1, groups = most < SEVERAL ? most : SEVERAL;
	memset(g->costs, 0, sizeof(g->costs));
	fill_code(uses, GREENS, 0, g->costs);
	fill_code(uses + FARS, DISTANCES, 0, g->costs + GREENS);
	for (int k = 0; k < n; k++)
	COUNTS(k, n, whole(sums))
		sums[k] = (Sum) { { cost_of_tile(g->costs, symbols, all, parts[k]).cost[0], parts[k].count } };
	first_groups(sums, tiles, n, groups);
	memset(g->uses, 0, sizeof(g->uses));
	for (int k = 0; k < n; k++)
	COUNTS(k, n, bytes(g->uses, sizeof(g->uses)))
		count_symbols(g->uses[tiles[k].group % SEVERAL], symbols, all, parts[k], 1);
	for (int round = 0, moved = 1; round < INDEX_ROUNDS && moved; round++)
	COUNTS(round, INDEX_ROUNDS, moved, bytes(g->uses, sizeof(g->uses)), bytes(g->costs, sizeof(g->costs)), whole(tiles))
	{
		memset(g->costs, 0, sizeof(g->costs));
		for (int j = 0; j < groups; j++)
		COUNTS(j, groups, bytes(g->costs, sizeof(g->costs)))
		{
			fill_code(g->uses[j], GREENS, j, g->costs);
			fill_code(g->uses[j] + GREENS, DISTANCES, j, g->costs + GREENS);
		}
		moved = move_index_tiles(g, symbols, all, parts, tiles, n, groups);
	}
	return join_index_groups(g->uses, tiles, n, groups);
}

/* Give each tile of indices a group, and count the symbols of each one. The
 * result is how many there are, or 1 if memory runs out. */
static int
group_indices(IndexGroups *g, const uint32_t *uses, const Item *items, size_t count, const Segment *list, size_t segments, Tile *tiles, int n)
PROMISE(
	needs(object(g, sizeof(IndexGroups)) && object(uses, sizeof(uint32_t) * COUNTS_ALL) && SEGMENTS(items, count, list, segments) && TILES(tiles, n) && n >= SEVERAL_TILES)
	writes(bytes(g->uses, sizeof(g->uses)), bytes(g->costs, sizeof(g->costs)), whole(tiles), heap)
	gives(returned >= 1 && returned <= SEVERAL)
)
{
	uint16_t *const symbols = malloc(sizeof(uint16_t) * (count + 1));
	Share *const parts = calloc(n, sizeof(Share));
	Sum *const sums = malloc(sizeof(Sum) * n);
	int left = 1;
	if (symbols && parts && sums) {
		sort_symbols(items, count, list, segments, parts, n, symbols);
		left = find_index_groups(g, uses, symbols, count, parts, sums, tiles, n);
	}
	free(symbols);
	free(parts);
	free(sums);
	return left;
}

/* The values of a color in a file, perhaps after the transform that subtracts
 * its green from red and blue */
INLINE uint32_t
color_values(uint32_t color, int less)
{
	const uint32_t green = color >> 8 & 255;
	return less ? (color & 0xff00ff00) | (((color >> 16) - green) & 255) << 16 | ((color - green) & 255) : color;
}

/* Write the codes for the colors of the indices, and fill the entries for their
 * literals and for lengths. The result is the number of all their bits, or
 * SIZE_MAX if the codes of a color are too long for an entry. */
static size_t
write_direct_codes(Bits *b, const Vp8l *v, const uint32_t *uses, int less, uint64_t *entries)
PROMISE(
	needs(BITS(b, 4 * CODE_ROOM) && object(v, sizeof(Vp8l)) && VP8L_COUNT(v))
	needs(object(uses, sizeof(uint32_t) * GREENS) && object(entries, sizeof(uint64_t) * GREENS))
	writes(*b, whole(b->out), whole(entries))
	gives(WROTE(b, 4 * CODE_ROOM - 8))
)
{
	Uses counts = { { 0 } };
	uint64_t red[LITERALS], blue[LITERALS], alpha[LITERALS];
	uint32_t codes[SYMBOLS] = { 0 };
	for (int i = 0; i < v->count; i++)
	COUNTS(i, v->count, whole(counts))
	{
		const uint32_t x = color_values(v->colors[i], less);
		counts[0][x >> 8 & 255] += uses[i];
		counts[1][x >> 16 & 255] += uses[i];
		counts[2][x & 255] += uses[i];
		counts[3][x >> 24] += uses[i];
	}
	memcpy(counts[0] + LITERALS, uses + LITERALS, sizeof(uint32_t) * (GREENS - LITERALS));
	size_t bits = write_token_code(b, counts[0], GREENS, codes);
	fill_entries(codes + LITERALS, GREENS - LITERALS, entries + LITERALS);
	bits += write_values(b, counts[1], red);
	bits += write_values(b, counts[2], blue);
	bits += write_values(b, counts[3], alpha);
	unsigned longest = 0;
	for (int i = 0; i < v->count; i++)
	COUNTS(i, v->count, longest, bytes(entries, sizeof(uint64_t) * LITERALS))
	{
		if (!uses[i])
			continue;
		const uint32_t x = color_values(v->colors[i], less);
		const uint64_t first = join(entry(codes[x >> 8 & 255]), red[x >> 16 & 255]), second = join(blue[x & 255], alpha[x >> 24]);
		const unsigned length = (first & 63) + (second & 63);
		longest = length > longest ? length : longest;
		entries[i] = join(first, second);
	}
	return longest <= MOST_BITS ? bits : SIZE_MAX;
}

/* What is in front of the items: its bytes and the bits behind them. `bits` is
 * what the items take. */
typedef struct {
	size_t size, bits;
	Bits rest;
} Front;

/* The colors can also take the place of their indices. These are equal for
 * the same pixels, so there is no need for another search. In a picture with
 * few pixels, the codes for colors take less space than the table. If the file
 * gets shorter, change its front, which begins at `start`, and the entries. */
static void
try_direct(const Vp8l *v, const uint32_t *uses, int w, int h, int less, size_t start, Front *f, uint64_t *table, Buffer *out)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v) && VP8L_SIDES(w, h))
	needs(object(uses, sizeof(uint32_t) * COUNTS_ALL) && object(table, sizeof(uint64_t) * TABLE))
	needs(object(out, sizeof(Buffer)) && BUFFER(out) && object(f, sizeof(Front)) && PENDING(&f->rest, 7))
	needs(start <= out->room && f->size <= out->room - start && DIRECT_HEAD <= out->room - start - f->size)
	writes(*f, whole(table), whole(out->data))
	gives(PENDING(&f->rest, 7) && (f->size <= before(f->size) || f->size <= DIRECT_HEAD))
)
{
	uint8_t *const to = out->data + start + f->size;
	uint64_t entries[GREENS];
	uint32_t opaque = 255;
	for (int i = 0; i < v->count; i++)
	COUNTS(i, v->count, opaque)
		opaque &= v->colors[i] >> 24;
	Bits b = { to, 0, 0 };
	write_size(&b, w, h, opaque == 255);
	/* Perhaps the transform for green. No other one, no cache, and no groups of codes. */
	if (less)
		put(&b, 1 | 2 << 1, 3);
	put(&b, 0, 3);
	spill(&b);
	const size_t literals = write_direct_codes(&b, v, uses, less, entries);
	const size_t bits = literals + write_distances(&b, uses + FARS, table + FARS) + fill_raw(uses, table), size = b.out - to;
	if (literals == SIZE_MAX || 8 * size + b.used + bits >= 8 * f->size + f->rest.used + f->bits)
		return;
	*f = (Front) { size, bits, b };
	memmove(out->data + start, to, size);
	memcpy(table, entries, sizeof(entries));
}

/* Write what is in front of the items if there are several groups. The result is how many bits the items take. */
static size_t
write_index_groups(Bits *b, IndexGroups *g, int groups, const uint32_t *uses, const uint8_t *symbols, const Tile *tiles, int n, int across)
PROMISE(
	needs(TILES(tiles, n) && across >= 1 && groups >= 1 && groups <= SEVERAL && BITS(b, GROUPS_HEAD(n)) && PENDING(b, 7))
	needs(object(g, sizeof(IndexGroups)) && object(uses, sizeof(uint32_t) * COUNTS_ALL) && object(symbols, LITERALS))
	writes(*b, whole(b->out), whole(g))
	gives(WROTE(b, GROUPS_HEAD(n) - 8))
)
{
	uint8_t *const start = b->out;
	(void) start;              /* It is only for the proof. */
	put(b, 1 | (TILE_BITS - 2) << 1, 4);
	spill(b);
	write_group_image(b, tiles, n, across);
	size_t bits = 0;
	for (int k = 0; k < groups; k++)
	LOOP(
		writes(k, bits, *b, whole(b->out), whole(g))
		keeps(k >= 0 && k <= groups && together(b->out, start) && moved(b->out, start) <= IMAGE_ROOM(n) + (unsigned) k * INDEX_CODES && PENDING(b, 7))
		lessens(groups - k)
	)
	{
		bits += write_index_codes(b, g->uses[k], g->uses[k] + GREENS, symbols, g->table[k]);
		/* These are the same for all. */
		const size_t raw = fill_raw(uses, g->table[k]);
		bits += k ? 0 : raw;
	}
	return bits;
}

/* Several groups of codes can take the place of one, as the colors do in
 * try_direct(). The result is how many the file has then. */
static int
try_groups(const uint32_t *uses, const uint8_t *symbols, const Item *items, size_t count, const Segment *list, size_t segments, Tile *tiles, int n, int across,
	Bits head, size_t front, size_t start, Front *f, IndexGroups *g, Buffer *out)
PROMISE(
	needs(object(uses, sizeof(uint32_t) * COUNTS_ALL) && object(symbols, LITERALS) && SEGMENTS(items, count, list, segments) && TILES(tiles, n) && n >= SEVERAL_TILES)
	needs(across >= 1 && PENDING(&head, 7) && object(f, sizeof(Front)) && PENDING(&f->rest, 7) && object(g, sizeof(IndexGroups)))
	needs(object(out, sizeof(Buffer)) && BUFFER(out) && start <= out->size && front == out->size - start && front <= f->size && f->size <= out->room - start)
	writes(whole(tiles), *f, whole(g), heap, BUFFER_ALL(out))
	frees(out->data)
	gives(BUFFER_THEN(out) && out->size == before(out->size) && PENDING(&f->rest, 7) && f->size <= out->room - start && returned >= 1 && returned <= SEVERAL)
)
{
	const int groups = group_indices(g, uses, items, count, list, segments, tiles, n);
	if (groups == 1 || !buffer_reserve(out, f->size + front + GROUPS_HEAD(n)))
		return 1;
	uint8_t *const to = out->data + start + f->size;
	memcpy(to, out->data + start, front);
	Bits b = { to + front, head.bits, head.used };
	const size_t bits = write_index_groups(&b, g, groups, uses, symbols, tiles, n, across), size = b.out - to;
	/* What the one group has of its own is already in the file, so `rest` begins behind it. */
	if (8 * size + b.used + bits >= 8 * f->size + f->rest.used + f->bits)
		return 1;
	memmove(out->data + start, to, size);
	b.out = out->data + start + size;
	*f = (Front) { size, bits, b };
	return groups;
}

enum {
	WITH_CARE = 1, WITH_GROUPS = 2,
	FRESH_IN_GROUPS = 1 << 17, /* with more new pixels, groups of codes take too long for what they save */
};

#define TILES_OF(rows, across) ((across) * (((rows) + TILE - 1) / TILE))

/* Are there enough tiles for several groups, but not too many? */
static int
some_tiles(int rows, int across)
PROMISE(
	needs(rows >= 1 && rows <= VP8L_AREA && across >= 1 && across <= 512)
	writes()
	gives(!returned || (rows <= INDEX_TILES * TILE && TILES_OF(rows, across) >= SEVERAL_TILES && TILES_OF(rows, across) <= INDEX_TILES && rows * across + 2 <= MOST_SEGMENTS))
)
{
	return rows <= INDEX_TILES * TILE && TILES_OF(rows, across) >= SEVERAL_TILES && TILES_OF(rows, across) <= INDEX_TILES && rows * across + 2 <= MOST_SEGMENTS;
}

/* What is worth its time for these indices? In a pattern the quick search finds
 * the same copies as the careful one, which comes back to each of its pixels.
 * And where there surely are too many new pixels, even counting them takes
 * long. */
static int
worth_trying(const uint32_t *values, size_t n, int w)
PROMISE(
	needs(n >= 1 && n <= VP8L_AREA && w >= 1 && w <= 8192 && (size_t) w <= n && HAS_VALUES(values, n))
	writes()
)
{
	const Look l = look_at(values, n, w, w, n / w < 8192 ? n / w : 8192, 1);
	const uint64_t fresh = (uint64_t) l.fresh * n;
	return (l.again * 10 <= l.fresh * 7 && fresh <= (uint64_t) 2 * TOO_MANY_FRESH * l.all ? WITH_CARE : 0) | (fresh <= (uint64_t) FRESH_IN_GROUPS * l.all ? WITH_GROUPS : 0);
}

#ifdef COPIES_SAYS
#include "proofs/memory/index-file.h"
#endif

/* Write indices with the careful search or the quick one. Meaning: separate; parts 6 */
static int
write_with_care(Vp8l *v, size_t n, int w, int h, const uint8_t *symbols, Bits head, size_t front, size_t most, int ways, Buffer *out)
PROMISE(
	needs(n >= 1 && n <= VP8L_AREA && w >= 1 && w <= 8192 && (size_t) w <= n && h >= 0 && h <= 8192 && PENDING(&head, 7) && most <= 5 * (size_t) VP8L_AREA)
	needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v) && object(v->tokens, sizeof(uint32_t) * (n + 8)) && object(v->above, MASK(n)) && object(v->left, MASK(n)))
	needs(object(symbols, LITERALS) && object(out, sizeof(Buffer)) && BUFFER(out) && front <= out->size)
	writes(whole(v->above), whole(v->left) COPIES_ALSO(TOKEN_NOTES) COPIES_ALSO(COUNT_NOTES)
		COPIES_ALSO(CANDIDATE_NOTES) COPIES_ALSO(WAY_NOTES) COPIES_ALSO(ROUTE_NOTES), heap, BUFFER_ALL(out))
	frees(out->data)
	gives(BUFFER_THEN(out) && out->size >= before(out->size) - front && (returned == 0 || returned == 413 || returned == 415))
	gives(returned ? out->size == before(out->size) : out->size - (before(out->size) - front) <= most)
)
{
	/* What the file has already, and where it begins */
	const size_t begun = out->size, start = begun - front;
	COPIES_MEANS(const uint8_t earlier = INDEX_SAVED(out, begun);)
	Drawing *const d = malloc(sizeof(Drawing));
	Buffer items = { 0 };
	int status = 413;
	if (!d)
		return 413;
	compare_pixels(v->tokens, n, w, v->above);
	compare_pixels(v->tokens, n, 1, v->left);
	/* There is no cache. The tiles of a tiny picture and of a very large one have the same codes. */
	const int rows = n / w, across = (w + TILE - 1) / TILE, several = ways & WITH_GROUPS && some_tiles(rows, across), all_tiles = several ? TILES_OF(rows, across) : 0;
	const uint32_t room = several ? (uint32_t) rows * across + 2 : 1;
	Segment *const list = malloc(sizeof(Segment) * room);
	Tile *const tiles = several ? malloc(sizeof(Tile) * all_tiles) : NULL;
	IndexGroups *const g = several ? malloc(sizeof(IndexGroups)) : NULL;
	int groups = 1;
	if (!list)
		goto end;
	start_drawing(d, 1, 32 - CACHE_BITS, room, w);
	if (!tiles || !g)
		one_group(d, n);
	if (!find_drawing_tokens(v->tokens, v->above, v->left, d, list, n, w, 0, ways & WITH_CARE, v->effort, &items) || !buffer_reserve(out, INDEX_HEAD + 2 * DIRECT_HEAD))
		goto end;
	/* The proofs only know these until something writes the table. */
	const size_t segments = d->place.lost ? 0 : d->place.count;
	Bits b = { out->data + begun, head.bits, head.used };
	Front f = { .bits = write_index_start(&b, d->t.uses, symbols, d->table) };
	f.rest = b;
	f.size = b.out - (out->data + start);
	const Item *const from = (const Item *) items.data;
	const size_t count = items.size / sizeof(Item);
	COPIES_MEANS(
		int single = !(tiles && g && segments);
		const size_t original = b.out - (out->data + start);
		const uint8_t saved = INDEX_SAVED(out, start + original);
		const uint64_t entry = d->table[INDEX_ENTRY], pending = b.bits;
		const unsigned used = b.used;
	)
	if (tiles && g && segments)
		groups = try_groups(d->t.uses, symbols, from, count, list, segments, tiles, all_tiles, across, head, front, start, &f, g, out);
	/* Where a table doesn't fit, another way to write the picture can be better than its colors. */
	status = 415;
	if (f.bits > 8 * most || f.size + (b.used + f.bits + 7) / 8 > most)
		goto end;
	const size_t table_size = f.size, table_bits = f.bits;
	if (h && buffer_reserve(out, front + f.size + 2 * DIRECT_HEAD)) {
		COPIES_MEANS(single = 0;)
		try_direct(v, d->t.uses, w, h, 0, start, &f, d->table, out);
		try_direct(v, d->t.uses, w, h, 1, start, &f, d->table, out);
	}
	if (f.size != table_size || f.bits != table_bits)
		groups = 1;
	const size_t size = f.size, bits = f.bits;
	b = f.rest;
	status = 413;
	if (!buffer_reserve(out, size + bits / 8 + WRITE_ROOM + 8))
		goto end;
	uint8_t *const to = out->data + start + size;
	const size_t left = out->room - start - size;
	COPIES_MEANS(__CPROVER_assert(!single || groups == 1, "one group of index codes uses a single list");)
	const size_t more = groups == 1 ? write_last_items(to, left, b, d->table, from, count) : write_last_segments(to, left, b, g->table, from, count, list, segments, tiles, all_tiles);
	if (more == UNWRITTEN)
		goto end;
	const size_t all = size + more;
	status = 415;
	if (all > most)
		goto end;
	out->size = start + all;
	COPIES_MEANS(__CPROVER_assert(out->size - start == f.size + more, "the result ends after the last item byte");)
	status = 0;
end:
	free(items.data);
	free(g);
	free(tiles);
	free(list);
	free(d);
	return status;
}

#undef write_index_start
#undef write_last_items

int
vp8l_indices(Vp8l *v, size_t n, int w, int h, const uint8_t *symbols, Bits head, size_t front, size_t most, Buffer *out)
{
	/* Groups of codes save 2 % for 5 to 7 % of the time. */
	const int ways = worth_trying(v->tokens, n, w) & (v->effort == EFFORT_FAST ? ~WITH_GROUPS : ~0) & (v->smooth ? ~WITH_CARE : ~0);
	return write_with_care(v, n, w, h, symbols, head, front, most, ways, out);
}

/* Does a picture with a table of colors take less space with predictions? */
int
vp8l_is_photo(const uint32_t *pixels, int stride, int w, int h, int gray)
{
	const size_t reach = VP8L_REACH(stride, w, h);
	const Look l = look_at(pixels, reach, stride, w, h, 1);
	if (!l.all || l.fresh * 8 < l.all || l.again * 2 >= l.fresh)
		return 0;
	Photo s;
	if (!photo_new(&s, pixels, reach, stride, w, h, (size_t) w * h))
		return 0;
	/* Where little is left of a prediction, the estimate for colors is right for gray, too. */
	const size_t colors = photo_bits(&s, 0), grays = gray ? photo_bits(&s, 1) : colors, photo = grays < colors ? grays : colors;
	free(s.tiles);
	/* An index takes about eight bits. */
	return 8 * l.fresh * 1024ull / l.all > photo + photo / 8;
}

int
vp8l_repeats(const uint32_t *pixels, int stride, int w, int h)
{
	const Look l = look_at(pixels, VP8L_REACH(stride, w, h), stride, w, h, 1);
	return l.fresh * 32 > l.all && l.again * 10 > l.fresh * 7;
}

int
vp8l_drawing(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, int edges, Buffer *out)
{
	Photo s;
	if (!photo_begin(&s, pixels, VP8L_REACH(stride, w, h), stride, w, h, (size_t) w * h))
		return 413;
	s.careful = 0;
	const int status = write_drawing(v, &s, (size_t) w * h, cache_for(edges), 0, out);
	free(s.tiles);
	return status;
}

void
vp8l_without_table(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, size_t start, Buffer *out)
{
	Photo s;
	if (!photo_begin(&s, pixels, VP8L_REACH(stride, w, h), stride, w, h, (size_t) w * h))
		return;
	const size_t one = out->size - start;
	const int status = write_drawing(v, &s, (size_t) w * h, cache_for(v->count), 0, out);
	free(s.tiles);
	keep_smaller(out, start, one, 0, status);
}
