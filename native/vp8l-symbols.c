#include "vp8l-symbols.h"

/* ---- Tables ---- */

/* There are pairs of tables. The first one has a byte for each entry: how many bits
 * the codewords have together, and more from bit 5 on. Or it is SPECIAL: a length, or
 * something that a single look-up doesn't know. The second one has 32 bits: what the
 * loop has to write, or for SPECIAL the entry of build_first_table(). The first tables
 * of all pairs come before the second ones. These are the pairs:
 *
 * WHOLE_COLORS: one for each part of a color where a look-up can start. The second
 *   table has the next bytes, and from bit 5 on is where they end in the pixel, 1 to 4.
 * ONLY_GREEN, GREEN_AND_CACHE: up to three pixels, and from bit 5 on how many. These
 *   are bytes, or places in the cache, which start with 1.
 * COLORS_AND_CACHE: the same for places in the cache, and a table for all parts of a
 *   color which come after the green one. */
enum { SPECIAL = 16, PLACE_BITS = 11 };

/* 32 bits at any address */
typedef struct {
	uint32_t v;
} __attribute__((packed, may_alias)) AnyWord;

INLINE uint32_t
load32(const uint8_t *p)
{
	return any_at((const AnyWord *) p).v;
}

INLINE void
store32(uint8_t *p, uint32_t v)
{
	((AnyWord *) p)->v = v;
}

/* In promises: tables with entries for so many bits, and codes from build_first_table() */
#define TABLE_BITS(bits) ((bits) == 8 || (bits) == MOST_LOOP_BITS)

/* The tables for a part of a color. The codes for it are in `own`. The next part comes
 * from the tables behind these, if all of the rest of the pixel fits. */
static void
merge_parts(uint8_t *tables, const uint16_t *own, int part, uint32_t bits)
PROMISE(
	needs(TABLE_BITS(bits) && part >= GREEN && part <= ALPHA && object(tables, 20 << bits) && object(own, 2 << bits))
	writes(bytes(tables, 20 << bits))
)
{
	const uint32_t count = 1u << bits;
	uint8_t *const sizes = tables + part * count, *const values = tables + 4 * count + 4 * part * count;
	for (uint32_t i = 0; i < count; i++)
	LOOP(writes(i, bytes(tables, 20 << bits)) keeps(i <= count) lessens(count - i))
	{
		const uint32_t entry = own[i], size = entry & 15, symbol = entry >> 4;
		const int special = size == TOO_LONG || symbol >= LITERALS;
		uint32_t all = size | (part + 1) << 5, value = symbol;
		if (part < ALPHA) {
			const uint32_t rest = i >> size, more = sizes[count + rest], both = size + (more & 15);
			if (more >> 5 == 4 && both <= bits) {
				all = both | 4 << 5;
				value |= load32(values + 4 * (count + rest)) << 8;
			}
		}
		sizes[i] = special ? SPECIAL : all;
		store32(values + 4 * i, special ? entry : value);
	}
}

/* Pixels with a single symbol, which are those from `first` on. This one becomes the
 * number `least`, and all of them have `width` bits. */
static void
merge_pixels(uint8_t *tables, uint32_t pairs, const uint16_t *own, uint32_t bits, uint32_t first, uint32_t least, uint32_t width)
PROMISE(
	needs(TABLE_BITS(bits) && pairs >= 1 && pairs <= 2 && width >= 1 && width <= 16 && object(tables, 5 * pairs << bits) && object(own, 2 << bits))
	writes(bytes(tables, 5 * pairs << bits))
)
{
	const uint32_t count = 1u << bits;
	uint8_t *const sizes = tables, *const values = tables + pairs * count;
	for (uint32_t i = 0; i < count; i++)
	LOOP(writes(i, bytes(tables, 5 * pairs << bits)) keeps(i <= count) lessens(count - i))
	{
		const uint32_t entry = own[i], size = entry & 15, symbol = entry >> 4, number = symbol - first + least;
		const int special = size == TOO_LONG || symbol < first || number >> width;
		sizes[i] = special ? SPECIAL : size | 1 << 5;
		store32(values + 4 * i, special ? entry : number);
	}
	/* Put another one in front of those which have n already. These are in front of
	 * the entry, so they are still the old ones. */
	for (uint32_t n = 1; n < 3; n++)
	LOOP(writes(n, bytes(tables, 5 * pairs << bits)) keeps(n >= 1 && n <= 3) lessens(3 - n))
		for (uint32_t i = count; i--;)
		LOOP(writes(i, bytes(tables, 5 * pairs << bits)) keeps(i <= count) lessens(i))
		{
			const uint32_t entry = own[i], size = entry & 15, rest = i >> size, more = sizes[rest];
			const uint32_t value = load32(values + 4 * rest), both = size + (more & 15);
			if (sizes[i] != SPECIAL && more >> 5 == n && both <= bits && !(value >> (32 - width))) {
				sizes[i] = both | (n + 1) << 5;
				store32(values + 4 * i, ((entry >> 4) - first + least) | value << width);
			}
		}
}

/* Put a part of a color in front of those in the second pair, if all of them fit.
 * Nothing is there before the last one. */
static void
merge_other(uint8_t *tables, const uint16_t *own, uint32_t bits, int shift, int last)
PROMISE(
	needs(TABLE_BITS(bits) && shift >= 0 && shift <= 24 && object(tables, 10 << bits) && object(own, 2 << bits))
	writes(bytes(tables, 10 << bits))
)
{
	const uint32_t count = 1u << bits;
	uint8_t *const sizes = tables + count, *const values = tables + 6 * count;
	/* The rest is in front of the entry, so it is still the old one. */
	for (uint32_t i = count; i--;)
	LOOP(writes(i, bytes(tables, 10 << bits)) keeps(i <= count) lessens(i))
	{
		const uint32_t entry = own[i], size = entry & 15, rest = i >> size, more = last ? 0 : sizes[rest];
		const int special = size == TOO_LONG || more == SPECIAL || size + more > bits;
		sizes[i] = special ? SPECIAL : size + more;
		store32(values + 4 * i, entry >> 4 << shift | (last ? 0 : load32(values + 4 * rest)));
	}
}

/* Proof: unwind build_loop_tables.0:5 */
void
build_loop_tables(uint8_t *tables, Style style, int bits, const PrefixCode codes[CODES])
{
	uint16_t own[1 << MOST_LOOP_BITS];
	if (style == WHOLE_COLORS) {
		for (int part = ALPHA; part >= GREEN; part--) {
			build_first_table(own, bits, &codes[part]);
			merge_parts(tables, own, part, bits);
		}
		return;
	}
	build_first_table(own, bits, &codes[GREEN]);
	if (style == ONLY_GREEN)
		merge_pixels(tables, 1, own, bits, 0, 0, 8);
	else
		merge_pixels(tables, PAIRS_OF(style), own, bits, LITERALS + LENGTHS, 1, PLACE_BITS);
	if (style == COLORS_AND_CACHE) {
		build_first_table(own, bits, &codes[ALPHA]);
		merge_other(tables, own, bits, 24, 1);
		build_first_table(own, bits, &codes[BLUE]);
		merge_other(tables, own, bits, 0, 0);
		build_first_table(own, bits, &codes[RED]);
		merge_other(tables, own, bits, 16, 0);
	}
}

/* ---- Copies ---- */

/* Numbers of lengths and distances: the extra bits, and from bit 5 on the smallest one.
 * There are 24 for lengths, and 40 for distances. The other entries are never used, but each
 * copy has at least one pixel, whatever a table says. */
#define TWO(extra) (2u << (extra) | 1) << 5 | (extra), (3u << (extra) | 1) << 5 | (extra)
#define LENGTH_NUMBERS 1 << 5, 2 << 5, 3 << 5, 4 << 5, TWO(1), TWO(2), TWO(3), TWO(4), TWO(5), TWO(6), TWO(7), TWO(8), TWO(9), TWO(10)
static const uint32_t lengths[32] = { LENGTH_NUMBERS, 1 << 5, 1 << 5, 1 << 5, 1 << 5, 1 << 5, 1 << 5, 1 << 5, 1 << 5 };
static const uint32_t distances[64] = { LENGTH_NUMBERS, TWO(11), TWO(12), TWO(13), TWO(14), TWO(15), TWO(16), TWO(17), TWO(18) };
#undef LENGTH_NUMBERS
#undef TWO

/* A vector that repeats its first d bytes, and how many bytes later it's the same */
#define ROW(d) { 0, 1 % d, 2 % d, 3 % d, 4 % d, 5 % d, 6 % d, 7 % d, 8 % d, 9 % d, 10 % d, 11 % d, 12 % d, 13 % d, 14 % d, 15 % d }
static const uint8_t repeats[16][16] __attribute__((aligned(16))) = { { 0 }, ROW(1), ROW(2), ROW(3), ROW(4), ROW(5),
	ROW(6), ROW(7), ROW(8), ROW(9), ROW(10), ROW(11), ROW(12), ROW(13), ROW(14), ROW(15) };
#undef ROW
static const uint8_t periods[16] = { 16, 16, 16, 15, 16, 15, 12, 14, 16, 9, 10, 11, 12, 13, 14, 15 };

/* Up to 31 bytes more are read and can change. */
INLINE void
repeat_part(uint8_t *pixels, uint32_t out, uint32_t from, uint32_t count, uint32_t distance)
PROMISE(
	needs(out <= 1 << 28 && from <= 1 << 28 && count >= 1 && count <= 4 * LONGEST_COPY && object(pixels, (out > from ? out : from) + count + 31))
	writes(whole(pixels))
)
{
	uint8_t *const to = pixels + out;
	const uint8_t *const source = pixels + from;
	if (distance < 16) {
		const uint32_t period = periods[distance];
		const vec v = wasm_i8x16_swizzle(wasm_v128_load(source), wasm_v128_load(repeats[distance]));
		for (uint32_t i = 0; i < count; i += period)
		LOOP(writes(i, whole(pixels)) keeps(i < count + 16) lessens(count + 16 - i))
			wasm_v128_store(to + i, v);
		return;
	}
	wasm_v128_store(to, wasm_v128_load(source));
	wasm_v128_store(to + 16, wasm_v128_load(source + 16));
	for (uint32_t i = 32; i < count; i += 16)
	LOOP(writes(i, whole(pixels)) keeps(i >= 32 && (i == 32 || i < count + 16)) lessens(count + 32 - i))
		wasm_v128_store(to + i, wasm_v128_load(source + i));
}

/* ---- The cache ---- */

/* Each color has its own place, but others share it. The first one is 1. Returns 1 if
 * this replaces another color. */
INLINE int
remember_color(uint32_t *cache, uint32_t color, int shift)
{
	uint32_t *const place = &cache[(color * 0x1e35a7bdu >> shift) + 1];
	const uint32_t old = any_at(place);
	*place = color;
	return old != color && old != UNWRITTEN;
}

/* ---- Pixels ---- */

INLINE void
put_color(uint8_t *to, uint32_t color, int green)
{
	if (green)
		*to = color >> 8;
	else
		store32(to, color);
}

/* Which of 16 green pixels differ from the one on their left? */
INLINE uint32_t
changes(const uint8_t *p)
{
	return wasm_i8x16_bitmask(wasm_i8x16_eq(wasm_v128_load(p), wasm_v128_load(p - 1))) ^ 0xffff;
}

/* Which of four colors aren't in the cache, or won't be when the others are? */
INLINE uint32_t
not_cached(const uint32_t *cache, const uint8_t *p, int shift)
{
	cache++;
	const vec colors = wasm_v128_load(p);
	const vec places = wasm_u32x4_shr(wasm_i32x4_mul(colors, SPLAT32(0x1e35a7bd)), shift);
	const uint64_t a = wasm_i64x2_extract_lane(places, 0) & 0x7ff000007ff, b = wasm_i64x2_extract_lane(places, 1) & 0x7ff000007ff;
	vec there = wasm_v128_load32_zero(&cache[(uint32_t) a]);
	there = wasm_v128_load32_lane(&cache[a >> 32], there, 1);
	there = wasm_v128_load32_lane(&cache[(uint32_t) b], there, 2);
	there = wasm_v128_load32_lane(&cache[b >> 32], there, 3);
	const uint32_t mask = wasm_i32x4_bitmask(wasm_i32x4_eq(there, colors)) ^ 15;
	return (mask | -mask) & 15;
}

/* Put those pixels behind i into the cache whose bit is set, as far as they come before
 * `stop`. Returns where the last one was that replaced another color, or `fresh`. */
INLINE uint32_t
remember_some(uint32_t *cache, const uint8_t *pixels, uint32_t i, uint32_t mask, uint32_t stop, uint32_t fresh, uint32_t constant, int shift, int green)
PROMISE(
	needs(object(cache, 4 * CACHE_ENTRIES) && shift >= 32 - MOST_CACHE_BITS && shift < 32)
	needs(i < stop && stop <= 1 << 29 && mask <= 0xffff && object(pixels, stop + 3))
	writes(whole(cache))
)
{
	for (; mask; mask &= mask - 1)
	LOOP(writes(mask, fresh, whole(cache)) keeps(mask <= 0xffff) lessens(mask))
	{
		const uint32_t at = i + __builtin_ctz(mask) * (green ? 1 : 4);
		if (at >= stop)
			break;
		const uint32_t color = green ? constant | (uint32_t) any_at(&pixels[at]) << 8 : load32(pixels + at);
		fresh = remember_color(cache, color, shift) ? at : fresh;
	}
	return fresh;
}

/* The colors of a copy belong to the cache, too. Only its first pixels come from places
 * whose colors could be missing there. But if one of these replaces another color, that
 * one can be among the other pixels. Returns the new s->fresh. */
/* Proof: any-loads */
INLINE uint32_t
remember_copy(const Symbols *s, uint32_t *cache, const uint8_t *pixels, uint32_t out, uint32_t count, uint32_t distance, int green)
PROMISE(
	needs(object(s, sizeof(Symbols)) && s->cache_shift >= 32 - MOST_CACHE_BITS && s->cache_shift < 32)
	needs(out >= 1 && out <= 1 << 28 && count >= 1 && count <= 4 * LONGEST_COPY && distance > out - s->fresh)
	needs(object(cache, 4 * CACHE_ENTRIES) && object(pixels, out + count + 31))
	writes(whole(cache))
)
{
	const uint32_t end = out + count, before_ = s->fresh, most = distance - (out - before_), constant = s->constant;
	const int shift = s->cache_shift;
	uint32_t fresh = before_;
	for (uint32_t i = out, stop = count < most ? end : out + most, last = 0; last != end; i = last, stop = end)
	LOOP(
		writes(i, stop, last, fresh, whole(cache))
		keeps(last == end || (i >= out && i < stop && stop <= end))
		lessens(end - i)
	)
	{
		last = stop;
		for (; i < last; i += 16)
		LOOP(
			writes(i, fresh, whole(cache))
			keeps(i >= out && i < last + 16)
			lessens(last + 16 - i)
		)
		{
			/* Only 256 colors are green, so most of them are in the cache, and equal
			 * the one before. */
			const uint32_t mask = green ? changes(pixels + i) : not_cached(cache, pixels + i, shift);
			fresh = remember_some(cache, pixels, i, mask, last, fresh, constant, shift, green);
		}
		/* All others are there then. */
		if (fresh == before_)
			last = end;
	}
	return fresh;
}

/* ---- Loops ---- */

/* The entry of the second table for one of the first */
INLINE uint32_t
value_for(const uint8_t *tables, const uint8_t *place, uint32_t entries)
{
#if __has_feature(address_sanitizer)
	return load32(tables + entries + 4 * (size_t) (place - tables));
#else
	/* The same with fewer additions */
	return load32((const uint8_t *) (4 * (uintptr_t) place + (entries - 3 * (uintptr_t) tables)));
#endif
}

/* The start of the pixel where a byte is */
INLINE uint8_t *
start_of(uint8_t *p, uint8_t *pixels)
{
#if __has_feature(address_sanitizer)
	return pixels + ((size_t) (p - pixels) & ~(size_t) 3);
#else
	(void) pixels;
	return (uint8_t *) ((uintptr_t) p & ~(uintptr_t) 3);
#endif
}

/* Where a loop is */
typedef struct {
	uint32_t at;                 /* the next bit */
	/* Where the next byte belongs, where the segment ends, and where the loop does */
	uint32_t out, stop, until;
	uint32_t tables;             /* where those of the segment begin */
	uint32_t part;               /* of a color, if it has parts */
	/* The last look-up: where it was in the tables, and what was there */
	uint32_t place, entry;
	/* Each look-up and each segment gives something. So this never becomes 0, whatever
	 * the tables are. */
	uint32_t steps;
} Place;

/* A loop looks at the limit after four look-ups. Then there are so many more bits at the
 * latest, and so many when it does so again. */
enum { FOUR_LOOK_UPS = 120, MOST_BITS = 240 };
#define PARTS(style) ((style) == WHOLE_COLORS ? 4u : 1u)
#define EACH(style) ((style) == ONLY_GREEN || (style) == GREEN_AND_CACHE ? 1u : 4u)

/* In promises: everything that the parts of a loop need, and what stays true */
#define PLACE_NEEDS(s, b, l, style, bits) \
	needs(object(l, sizeof(Place))) \
	READS(needs, s, b, (l)->until, style, bits) \
	needs(CACHED(style) ? object((b)->cache, 4 * CACHE_ENTRIES) : missing((b)->cache)) \
	needs(PLACE_RIGHT(l, s, style))
#define PLACE_RIGHT(l, s, style) ((l)->at <= (s)->limit + MOST_BITS && (l)->part < PARTS(style) && (l)->stop <= (l)->until && \
	(l)->tables <= (s)->last_group && (l)->steps >= 1 && (l)->out >= BYTES_KEPT(style, (s)->out) && (l)->out <= (s)->end + 28 && \
	((style) != COLORS_AND_CACHE || (l)->out % 4 == 0))

/* Where the tables of the segment begin */
INLINE uint32_t
group_at(const Symbols *s, const Segment *segments)
{
	const uint32_t group = any_at(&segments[s->next]).group;
	return group <= s->last_group ? group : 0;
}

/* Find the segment of the next byte. Returns 0 if there are enough. */
/* Proof: any-loads */
INLINE int
enter_segment(Symbols *s, const Segment *segments, Place *l)
PROMISE(
	needs(object(s, sizeof(Symbols)) && s->count >= 1 && s->count <= 1 << 12 && s->next >= 0 && s->next < s->count)
	needs(object(segments, sizeof(Segment) * s->count) && object(l, sizeof(Place)) && l->stop <= l->until && l->steps >= 1 && l->tables <= s->last_group)
	writes(s->next, l->stop, l->tables, l->steps)
	gives(s->next >= 0 && s->next < s->count && l->stop <= l->until && l->tables <= s->last_group && l->steps <= before(l->steps))
	gives(!returned || (l->out < l->stop && l->steps >= 1))
	gives(returned || l->out >= l->until || !l->steps)
)
{
	while (l->out >= l->stop)
	LOOP(
		writes(s->next, l->stop, l->tables, l->steps)
		keeps(s->next >= 0 && s->next < s->count && l->steps >= 1 && l->steps <= entered(l->steps) && l->stop <= l->until && l->tables <= s->last_group)
		lessens(l->steps)
	)
	{
		if (l->out >= l->until || !--l->steps)
			return 0;
		if (++s->next == s->count)
			s->next = 0;
		const uint32_t length = any_at(&segments[s->next]).length;
		l->stop = length < l->until - l->stop ? l->stop + length : l->until;
		l->tables = group_at(s, segments);
	}
	return 1;
}

#define LOOK_UP_CHANGES(l) (l)->at, (l)->out, (l)->part, (l)->place, (l)->entry, (l)->steps
/* Read what look-ups know, until the segment ends or something else comes. */
/* Proof: any-loads */
INLINE int
look_up_symbols(Symbols *s, const Buffers *b, Place *l, Style style, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, style, wide)
	needs(l->out < l->stop)
	writes(LOOK_UP_CHANGES(l), s->fresh; CACHED(style): whole(b->cache); 1: whole(b->pixels))
	gives(returned == FINISHED || returned == DAMAGED || (returned == OUT_OF_BITS && l->at > s->limit))
	gives(returned != FINISHED || (PLACE_RIGHT(l, s, style) && l->steps < before(l->steps) && l->place < PARTS(style) << wide))
	gives(returned == FINISHED || (l->out >= BYTES_KEPT(style, s->out) && l->out < l->until && (style != COLORS_AND_CACHE || l->out % 4 == 0)))
	gives(returned != FINISHED || l->at <= s->limit + FOUR_LOOK_UPS)
	gives(returned != FINISHED || l->out <= l->stop || style == WHOLE_COLORS || \
		((l->entry >> 5) * EACH(style) <= l->out - BYTES_KEPT(style, s->out) && l->out - l->stop < 28 && l->entry <= 255 && l->at >= (l->entry & 15)))
	gives(returned != FINISHED || l->out <= l->stop + (style == WHOLE_COLORS ? 7 : 28))
)
{
	const int cached = CACHED(style), green = EACH(style) == 1;
	const uint32_t each = EACH(style), entries = PAIRS_OF(style) << wide, limit = s->limit;
	const uint8_t *const data = b->data, *const tables = b->tables + l->tables, *const stop = b->pixels + l->stop;
	uint8_t *const pixels = b->pixels, *to = pixels + l->out;
	uint32_t *const cache = b->cache;
	const int shift = s->cache_shift;
	uint32_t at = l->at, steps = l->steps, entry = 0;
	const uint8_t *place;
	int status = FINISHED;
	uint64_t bits = bits_at(data, at);
	/* The offset is ready before the bits are, so it comes first. */
#define LOOK(offset, next) { \
		const uint8_t *table_ = tables + (offset); \
		IN_ORDER(table_); \
		place = table_ + ((uint32_t) (next) & ((1u << wide) - 1)); \
	}
#define PUT() { \
		entry = any_at(place); \
		if (entry & SPECIAL) { \
			if (style != COLORS_AND_CACHE) \
				break; \
			/* Usually this is a color. It has more bits than a look-up, so the \
			 * next one starts with new ones. */ \
			const uint32_t green_ = value_for(tables, place, entries), first_ = green_ & 15; \
			const uint8_t *const others_ = tables + (1u << wide) + ((uint32_t) (bits >> first_) & ((1u << wide) - 1)); \
			const uint32_t more_ = any_at(others_), color_ = value_for(tables, others_, entries) | (green_ >> 4) << 8; \
			if (green_ >= LITERALS << 4 || first_ == TOO_LONG || more_ >= SPECIAL || color_ == UNWRITTEN) \
				break; \
			if (remember_color(cache, color_, shift)) \
				s->fresh = to - pixels; \
			store32(to, color_); \
			to += 4; \
			at += first_ + more_; \
			LOOK(0, bits >> first_ >> more_) \
			if (to >= stop) { \
				entry = 0; \
				break; \
			} \
			continue; \
		} \
		const uint32_t value_ = value_for(tables, place, entries), size_ = entry & 15; \
		if (cached) { \
			/* There are always three colors, but those from the place 0 don't count. */ \
			const uint32_t a_ = any_at(&cache[value_ & 2047]), b_ = any_at(&cache[value_ >> 11 & 2047]), c_ = any_at(&cache[value_ >> 22]); \
			if (a_ == UNWRITTEN || b_ == UNWRITTEN || c_ == UNWRITTEN) \
				break; \
			put_color(to, a_, green); \
			put_color(to + each, b_, green); \
			put_color(to + 2 * each, c_, green); \
		} \
		else \
			store32(to, value_); \
		if (style == WHOLE_COLORS) { \
			to = start_of(to, pixels) + (entry >> 5); \
			LOOK((entry >> 5 & 3) << wide, bits >> size_) \
		} \
		else { \
			to += (entry >> 5) * each; \
			LOOK(0, bits >> size_) \
		} \
		bits >>= size_; \
		at += size_; \
		if (to >= stop) \
			break; \
	}
	LOOK(l->part << wide, bits)
	for (;;)
	LOOP(
		writes(at, to, bits, place, entry, steps, status, s->fresh; cached: whole(cache); 1: whole(pixels))
		keeps(at <= limit + MOST_BITS && steps >= 1 && steps <= entered(steps) && status == FINISHED)
		keeps(together(to, pixels) && moved(to, pixels) >= BYTES_KEPT(style, s->out) && moved(to, pixels) < l->stop)
		keeps(style != COLORS_AND_CACHE || moved(to, pixels) % 4 == 0)
		keeps(together(place, tables) && moved(place, tables) < PARTS(style) << wide)
		lessens(steps)
	)
	{
		remember(to, pixels);
		remember(place, tables);
		if (at > limit || !--steps) {
			status = at > limit ? OUT_OF_BITS : DAMAGED;
			break;
		}
		bits = bits_at(data, at);
		PUT() PUT() PUT() PUT()
	}
#undef PUT
#undef LOOK
	l->at = at;
	l->out = to - pixels;
	l->part = 0;
	l->place = place - tables;
	l->entry = entry;
	l->steps = steps;
	return status;
}

/* The last look-up also gave pixels of the next segment. Read those which belong to this
 * one again, one after the other. */
/* Proof: any-loads */
INLINE void
finish_segment(const Symbols *s, const Buffers *b, Place *l, Style style, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, style, wide)
	needs(style != WHOLE_COLORS && l->out > l->stop && l->entry <= 255 && l->at <= s->limit + FOUR_LOOK_UPS && l->at >= (l->entry & 15))
	needs((l->entry >> 5) * EACH(style) <= l->out - BYTES_KEPT(style, s->out))
	writes(l->at, l->out, whole(b->pixels))
	gives(l->at <= s->limit + MOST_BITS && l->out >= BYTES_KEPT(style, s->out) && l->out >= l->stop && l->out <= s->end + 28)
	gives(style != COLORS_AND_CACHE || l->out % 4 == 0)
)
{
	const int cached = CACHED(style), green = EACH(style) == 1;
	const uint32_t each = EACH(style), stop = l->stop, first = l->out - (l->entry >> 5) * each;
	const uint8_t *const data = b->data;
	const uint16_t *const greens = (const uint16_t *) (b->tables + l->tables + 5 * (PAIRS_OF(style) << wide)) + places[GREEN];
	uint32_t at = l->at - (l->entry & 15), out = first, i = 0;
	for (; out < stop; out += each, i++)
	LOOP(
		writes(out, at, i, whole(b->pixels))
		keeps(i <= 7 && out == first + i * each && (i == 0 || out < stop + each) && at <= s->limit + FOUR_LOOK_UPS + 15 * i)
		lessens(stop + each - out)
	)
	{
		const uint32_t entry = find_entry(greens, s->green_room, bits_at(data, at));
		if (cached)
			put_color(b->pixels + out, any_at(&b->cache[1 + (((entry >> 4) - LITERALS - LENGTHS) & 2047)]), green);
		else
			b->pixels[out] = entry >> 4;
		at += entry & 15;
	}
	l->at = at;
	l->out = out;
}

/* Copy pixels. `symbol` is the one for their number, and l->at is behind it. */
/* Proof: any-loads */
INLINE int
read_copy(Symbols *s, const Buffers *b, Place *l, uint32_t symbol, Style style, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, style, wide)
	needs(l->out < l->stop && l->at <= s->limit + FOUR_LOOK_UPS + 15)
	writes(l->at, l->out, s->fresh; CACHED(style): whole(b->cache); 1: whole(b->pixels))
	gives(returned == FINISHED || returned == DAMAGED)
	gives(returned == DAMAGED || (l->at <= s->limit + MOST_BITS && l->out > before(l->out) && l->out <= s->end && (style != COLORS_AND_CACHE || l->out % 4 == 0)))
)
{
	const uint32_t each = EACH(style), length = lengths[(symbol - LITERALS) & 31], more = length & 31;
	const uint16_t *const codes = (const uint16_t *) (b->tables + l->tables + 5 * (PAIRS_OF(style) << wide));
	/* All of the extra bits and the code together have less than 57. */
	uint64_t bits = bits_at(b->data, l->at);
	const uint32_t count = ((length >> 5) + ((uint32_t) bits & ((1u << more) - 1))) * each;
	bits >>= more;
	const uint32_t far = find_entry(codes + places[DISTANCE], DISTANCE_ROOM, bits), base = distances[far >> 4 & 63];
	bits >>= far & 15;
	const uint32_t number = (base >> 5) + ((uint32_t) bits & ((1u << (base & 31)) - 1));
	const uint32_t distance = number <= 128 ? any_at(&s->near[number & 127]) : (number - 120) * each, out = l->out;
	if (count > s->end - out || distance > out + s->lap)
		return DAMAGED;
	repeat_part(b->pixels, out, distance > out ? out + s->lap - distance : out - distance, count, distance);
	if (CACHED(style) && distance > out - s->fresh)
		s->fresh = remember_copy(s, b->cache, b->pixels, out, count, distance, each == 1);
	l->at += more + (far & 15) + (base & 31);
	l->out = out + count;
	return FINISHED;
}

/* Read a symbol that look-ups don't know: a length, a long code, or a color for the cache. */
/* Proof: any-loads; unwind read_rare_symbol.0:4 */
INLINE int
read_rare_symbol(Symbols *s, const Buffers *b, Place *l, Style style, int wide)
PROMISE(
	PLACE_NEEDS(s, b, l, style, wide)
	needs(l->out < l->stop && l->at <= s->limit + FOUR_LOOK_UPS && l->place < PARTS(style) << wide)
	writes(l->at, l->out, l->part, s->fresh; CACHED(style): whole(b->cache); 1: whole(b->pixels))
	gives(returned == FINISHED || returned == DAMAGED || (returned == UNUSUAL && CACHED(style)))
	gives(returned == DAMAGED || PLACE_RIGHT(l, s, style))
	gives(returned != UNUSUAL || l->out == before(l->out))
)
{
	const int cached = CACHED(style), green = EACH(style) == 1;
	const uint32_t each = EACH(style), parts = PARTS(style), entries = PAIRS_OF(style) << wide, start = l->at, part = l->place >> wide;
	const uint8_t *const data = b->data, *const tables = b->tables + l->tables;
	const uint16_t *const codes = (const uint16_t *) (tables + 5 * entries);
	uint8_t *const to = b->pixels + l->out;
	uint32_t *const cache = b->cache;
	const uint64_t bits = bits_at(data, start);
	/* Unwritten places can be behind the segment, so look at a single symbol then. */
	uint32_t entry = !cached || l->entry & SPECIAL ? value_for(tables, tables + l->place, entries) : TOO_LONG;
	if ((entry & 15) == TOO_LONG)
		entry = find_entry(codes + places[part], part ? COLOR_ROOM : s->green_room, bits);
	const uint32_t symbol = entry >> 4, size = entry & 15;
	l->part = 0;
	if (!cached && symbol < LITERALS) {
		*to = symbol;
		l->part = (part + 1) & (parts - 1);
		l->at = start + size;
		l->out++;
		return FINISHED;
	}
	if (!cached || (symbol >= LITERALS && symbol < LITERALS + LENGTHS)) {
		l->at = start + size;
		return read_copy(s, b, l, symbol, style, wide);
	}
	uint32_t at = start + size, color;
	if (symbol >= LITERALS + LENGTHS)
		color = any_at(&cache[1 + ((symbol - LITERALS - LENGTHS) & 2047)]);
	else if (green)
		color = symbol << 8 | s->constant;
	else {
		const uint8_t *const others = tables + (1u << wide) + ((uint32_t) (bits >> size) & ((1u << wide) - 1));
		const uint32_t more = any_at(others);
		color = symbol << 8;
		if (more >= SPECIAL)
			for (int i = RED; i <= ALPHA; i++) {
				const uint32_t next = find_entry(codes + places[i], COLOR_ROOM, bits_at(data, at));
				at += next & 15;
				color |= next >> 4 << (i == RED ? 16 : i == BLUE ? 0 : 24);
			}
		else {
			at += more;
			color |= value_for(tables, others, entries);
		}
	}
	if (color == UNWRITTEN)
		return UNUSUAL;
	if (symbol < LITERALS && remember_color(cache, color, s->cache_shift))
		s->fresh = l->out;
	put_color(to, color, green);
	l->at = at;
	l->out += each;
	return FINISHED;
}

INLINE int
read_symbols(Symbols *s, const Buffers *buffers, uint32_t until, Style style, int wide)
{
	const Buffers own = *buffers, *const b = &own;
	Place place = { .at = s->at, .out = s->out, .stop = s->stop < until ? s->stop : until, .until = until, .part = s->out & (PARTS(style) - 1),
		.tables = group_at(s, b->segments), .steps = 2 * until + 2 }, *const l = &place;
	int status = FINISHED;
	while (status == FINISHED)
	LOOP(
		writes(place, status, s->next, s->fresh; CACHED(style): whole(own.cache); 1: whole(own.pixels))
		keeps(status >= FINISHED && status <= UNUSUAL && (status != UNUSUAL || CACHED(style)) && (status != OUT_OF_BITS || place.at > s->limit))
		keeps(status == DAMAGED || (place.out >= BYTES_KEPT(style, s->out) && place.out <= s->end + 28 && (style != COLORS_AND_CACHE || place.out % 4 == 0)))
		keeps(status != FINISHED || (PLACE_RIGHT(&place, s, style) && place.until == until))
		keeps(s->next >= 0 && s->next < s->count)
		lessens(status == FINISHED ? place.steps : 0)
	)
	{
		if (!enter_segment(s, b->segments, l)) {
			status = l->steps ? FINISHED : DAMAGED;
			break;
		}
		if ((status = look_up_symbols(s, b, l, style, wide)) != FINISHED)
			continue;
		if (style != WHOLE_COLORS && l->out > l->stop)
			finish_segment(s, b, l, style, wide);
		if (l->out < l->stop)
			status = read_rare_symbol(s, b, l, style, wide);
	}
	s->at = l->at;
	s->out = l->out;
	s->stop = l->stop;
	return s->out > s->end ? DAMAGED : status;
}

#define LOOPS(name, style) \
	STEP int \
	name##_8(Symbols *s, const Buffers *b, uint32_t until) \
	LOOP_PROMISE(s, b, until, style, 8) \
	{ \
		return read_symbols(s, b, until, style, 8); \
	} \
	STEP int \
	name##_10(Symbols *s, const Buffers *b, uint32_t until) \
	LOOP_PROMISE(s, b, until, style, 10) \
	{ \
		return read_symbols(s, b, until, style, 10); \
	}
LOOPS(whole_colors, WHOLE_COLORS)
LOOPS(only_green, ONLY_GREEN)
LOOPS(colors_and_cache, COLORS_AND_CACHE)
LOOPS(green_and_cache, GREEN_AND_CACHE)
#undef LOOPS

int
read_loop(Symbols *s, const Buffers *b, uint32_t until, Style style, int bits)
{
#define EITHER(name) (bits == 8 ? name##_8(s, b, until) : name##_10(s, b, until))
	return style == WHOLE_COLORS ? EITHER(whole_colors) : style == ONLY_GREEN ? EITHER(only_green) :
		style == COLORS_AND_CACHE ? EITHER(colors_and_cache) : EITHER(green_and_cache);
#undef EITHER
}
