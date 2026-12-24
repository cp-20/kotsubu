#include "deflate.h"
#include <stdlib.h>
#include <string.h>
#include "checksums.h"
#include "deflate-blocks.h"
#include "simd.h"


enum {
	/* How far back matches can start */
	HISTORY = 1 << 15,
	/* The data begins here. So the search never has to check whether it looks
	 * at something before the window. */
	BEGIN = HISTORY + VECTOR,
	/* The search also looks at so many bytes behind the end. */
	BEHIND = 2 * VECTOR,
	/* The window moves by so much. The tables have the low 16 bits of places
	 * in it, so they stay right. */
	MOVE = 1 << 16,
	WINDOW = BEGIN + MOVE + DEFLATE_ROOM,
	/* The sizes of the tables */
	ONE_BITS = 12, SERIES_BITS = 10, LONG_BITS = 12, MARK_BITS = 13,
	WAYS = 8,
	WIDEST = DEFLATE_ROOM - 1,     /* pixels in a row */
	REMEMBERED = 3,                /* pixels at the end of a match */
	/* What is expected in a new block counts as much as so many symbols. */
	EXPECTED = 2048,
	/* A block with less than this is not worth an end of its own. */
	LEAST_BLOCK = 1000,
};

/* About how many bits everything takes. Literals count in quarters of a bit,
 * matches in halves. */
typedef struct {
	/* Literals by their distance to one of two values which have short codes.
	 * The last entry is for all others. */
	vec first, second;             /* these values */
	vec by_first, by_second;
	vec lengths;                   /* for matches of 1 to 16 bytes */
	uint8_t distances[16];         /* by the highest bit of the distance - 1 */
} Costs;

typedef struct {
	/* Where the same bytes were seen last: one pixel, or four of them */
	uint16_t one[1 << ONE_BITS], four[1 << LONG_BITS];
	/* The last places of a series of two or four pixels, with 16 bits of their
	 * hashes. The newest one is the first. */
	uint16_t hashes[1 << SERIES_BITS][WAYS], places[1 << SERIES_BITS][WAYS];
	/* What scan() saw last: a place, and 16 bits of the hash above it */
	uint32_t marks[1 << MARK_BITS];
} Tables;

struct Deflater {
	uint8_t *window;               /* WINDOW + BEHIND bytes */
	Tables *tables;
	/* What scan() found in a row: the distances, and the places above them. There is
	 * room for WIDEST + 8. */
	uint32_t *found;
	Costs costs;
	size_t filled, at;             /* The window up to `at` was searched. */
	size_t oldest;                 /* where the data in the window starts */
	ptrdiff_t block_at;            /* where that of the block starts, even if this has left the window */
	size_t row, row_at;            /* bytes in a row, and where this one starts */
	size_t up;                     /* the distance to the pixels above */
	size_t first_end;              /* of the first row, until it is done */
	int unit;                      /* bytes in a pixel */
	int begun;
	enum Rows kind;                /* of the last rows */
	int copied;                    /* A good part of the last rows was a copy. */
	int repeated;                  /* The last match is a whole row that was there before. */
	uint32_t adler;
	Uses before;                   /* what to expect in a new block */
	Block block;
};

INLINE uint64_t
load64(const uint8_t *p)
{
	uint64_t x;
	memcpy(&x, p, 8);
	return x;
}

/* The number of the highest bit, or 0 */
INLINE int
highest_bit(uint32_t x)
{
	return 31 - __builtin_clz(x | 1);
}

/* ---- Costs ---- */

/* 4 * log2(x) for x > 0, rounded */
INLINE int
log_of(uint32_t x)
{
	static const uint8_t more[17] = { 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4 };
	const int zeros = __builtin_clz(x);
	return 4 * (31 - zeros) + more[(x << zeros >> 27 & 15) + (x << zeros >> 26 & 1)];
}

INLINE int
between(int least, int x, int most)
{
	return x < least ? least : x > most ? most : x;
}

/* The costs of literals with this distance to a common value, up or down */
static vec
costs_around(const uint32_t *literals, int value, int all, int usual)
{
	uint8_t cost[16];
	for (int i = 0; i < 15; i++) {
		const uint32_t n = literals[(value + i) & 255] + literals[(value - i) & 255];
		cost[i] = between(4, all + 4 - log_of(n + 1), 44);
	}
	cost[15] = usual;
	return wasm_v128_load(cost);
}

/* Use the numbers of the last block until there are more of this one. */
static void
expect(Deflater *d, const Uses *u)
{
	const uint32_t *const from = (const uint32_t *) u;
	uint32_t *const to = (uint32_t *) &d->before, all = 1;
	for (int i = 0; i < 2 * LITERALS; i++)
		all += from[i];
	for (size_t i = 0; i < sizeof(Uses) / 4; i++)
		to[i] = (uint64_t) from[i] * (16 * EXPECTED) / all + 1 + (i >= 2 * LITERALS);
}

/* The most common literal, except for one. Also tells how many literals there are, and
 * how many different ones. */
INLINE int
most_common(const uint32_t *literals, int except, uint32_t *all, uint32_t *kinds)
{
	const vec zero = wasm_i32x4_const_splat(0), hidden = wasm_i32x4_splat(except);
	vec numbers = wasm_i32x4_const(0, 1, 2, 3), best = zero, name = zero, sum = zero, used = zero;
	for (int i = 0; i < LITERALS; i += 4) {
		const vec n = wasm_v128_load(literals + i), seen = wasm_v128_andnot(n, wasm_i32x4_eq(numbers, hidden)), more = wasm_u32x4_gt(seen, best);
		best = wasm_v128_bitselect(seen, best, more);
		name = wasm_v128_bitselect(numbers, name, more);
		sum = wasm_i32x4_add(sum, n);
		used = wasm_i32x4_sub(used, wasm_i32x4_ne(n, zero));
		numbers = wasm_i32x4_add(numbers, wasm_i32x4_const_splat(4));
	}
	uint32_t counts[4], names[4], sums[4], uses[4];
	wasm_v128_store(counts, best);
	wasm_v128_store(names, name);
	wasm_v128_store(sums, sum);
	wasm_v128_store(uses, used);
	int top = 0;
	for (int i = 1; i < 4; i++)
		if (counts[i] > counts[top])
			top = i;
	*all = sums[0] + sums[1] + sums[2] + sums[3];
	*kinds = uses[0] + uses[1] + uses[2] + uses[3];
	return names[top];
}

/* Estimate how many bits literals and matches take in these new rows. */
STEP void
set_costs(Deflater *d, const uint8_t *rows, size_t n, int other)
{
	Uses assumed;
	uint32_t new[LITERALS] = { 0 }, *const from = d->before.literals, sum = 1;
	const int filtered = d->kind == FILTERED;
	if (filtered || other) {
		count_bytes(new, rows, n, 8);
		for (int i = 0; i < LITERALS; i++)
			sum += new[i];
	}
	/* What was in the last block says little about other rows. After a filter,
	 * it can even mislead: matches look cheap as long as there are many. */
	if (other || (filtered && !d->block.literal_count)) {
		for (int i = 0; i < LITERALS; i++) {
			from[i] = (uint64_t) new[i] * (16 * EXPECTED) / sum + 1;
			d->before.lengths[i] = i < 14 ? 9 : 1;
		}
		for (int i = 0; i < DISTANCES; i++)
			d->before.distances[i] = 3;
	}
	/* What to expect as long as little is known */
	const uint32_t *const now = (const uint32_t *) &d->block.uses, *const before = (const uint32_t *) &d->before;
	for (size_t i = 0; i < sizeof(Uses) / 4; i++)
		((uint32_t *) &assumed)[i] = 16 * now[i] + before[i];
	if (filtered) {
		/* As many literals as there are, but half of them like these rows */
		uint64_t usual = 0;
		for (int i = 0; i < LITERALS; i++)
			usual += assumed.literals[i];
		for (int i = 0; i < LITERALS; i++)
			assumed.literals[i] = (assumed.literals[i] + new[i] * usual / sum) / 2;
	}
	const Uses *const u = &assumed;
	uint32_t matches = 0, literals, classes[16] = { 0 }, kinds;
	const int first = most_common(u->literals, -1, &literals, &kinds), second = most_common(u->literals, first, &literals, &kinds);
	for (int i = 0; i < DISTANCES; i++) {
		matches += u->distances[i];
		classes[i / 2] += u->distances[i];
	}
	Costs *const c = &d->costs;
	const int all = log_of(literals + matches + 1);
	/* What the others take on average */
	uint32_t rare = literals;
	for (int i = -14; i < 15; i++) {
		const uint32_t a = u->literals[(first + i) & 255], b = u->literals[(second + i) & 255];
		const int twice = abs((int8_t) (second + i - first)) < 15;
		rare -= a + (twice ? 0 : b);
		kinds -= !!a + (!twice && b);
	}
	const int usual = between(4, all - log_of(rare / (kinds + !kinds) + 1), 44);
	c->first = wasm_i8x16_splat(first);
	c->second = wasm_i8x16_splat(second);
	c->by_first = costs_around(u->literals, first, all, usual);
	c->by_second = costs_around(u->literals, second, all, usual);
	uint8_t lengths[16];
	for (int i = 0; i < 16; i++) {
		/* Neighbours tell about the ones which are rare by chance. */
		const uint32_t n = i < 2 ? 0 : 2 * u->lengths[i - 2] + u->lengths[i - 1] + (i > 2 ? u->lengths[i - 3] : 0);
		lengths[i] = i < 2 ? 255 : between(4, all - log_of(n / 4 + 1), 44) / 2;
		c->distances[i] = (between(4, log_of(matches + 8) - log_of(classes[i] + 1) + 4, 32) + (i > 1 ? 4 * (i - 1) : 0)) / 2;
	}
	c->lengths = wasm_v128_load(lengths);
}

/* ---- Matches ---- */

/* How many of the next 16 bytes are the same as somewhere before */
INLINE unsigned
same_bytes(vec here, const uint8_t *p)
{
	return __builtin_ctz(~wasm_i8x16_bitmask(wasm_i8x16_eq(here, wasm_v128_load(p))));
}

INLINE size_t
extend(const uint8_t *p, size_t distance, size_t n, size_t most)
{
	for (; n < most; n += VECTOR) {
		const unsigned same = same_bytes(wasm_v128_load(p + n), p + n - distance);
		if (same < VECTOR) {
			n += same;
			break;
		}
	}
	return n < most ? n : most;
}

/* How much shorter the data gets without the next 1 to 16 bytes as literals, but
 * with the length of a match instead, in halves of a bit */
INLINE vec
gains_of(const Costs *c, vec here)
{
	const vec last = SPLAT8(15), zero = wasm_i32x4_const_splat(0);
	const vec a = wasm_i8x16_swizzle(c->by_first, wasm_u8x16_min(wasm_i8x16_abs(wasm_i8x16_sub(here, c->first)), last));
	const vec b = wasm_i8x16_swizzle(c->by_second, wasm_u8x16_min(wasm_i8x16_abs(wasm_i8x16_sub(here, c->second)), last));
	vec sum = wasm_u8x16_min(a, b);
	sum = wasm_i8x16_add(sum, wasm_i8x16_shuffle(zero, sum, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30));
	sum = wasm_i8x16_add(sum, wasm_i8x16_shuffle(zero, sum, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29));
	sum = wasm_u8x16_avgr(sum, wasm_i8x16_shuffle(zero, sum, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27));
	sum = wasm_u8x16_add_sat(sum, wasm_i8x16_shuffle(zero, sum, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23));
	return wasm_u8x16_sub_sat(sum, c->lengths);
}

typedef struct {
	size_t length, distance;
	int gain;
} Match;

/* The match with this distance, if it saves more than the best one so far. The
 * others follow each other from the nearest to the farthest. */
INLINE Match
better(Match best, const uint8_t *p, vec here, size_t distance, size_t most, const uint8_t *gains, const uint8_t *distances)
{
	size_t length = same_bytes(here, p - distance);
	if (length < SHORTEST)
		return best;
	int gain = gains[length - 1] - distances[highest_bit(distance - 1)];
	if (length == VECTOR) {
		/* What follows is worth at least half a bit for each byte. */
		length = extend(p, distance, VECTOR, most);
		gain += (length - VECTOR) / 2 - 2 * highest_bit(length / VECTOR);
	}
	return gain > best.gain ? (Match) { length, distance, gain } : best;
}

/* How many bytes before both places are the same as well, up to eight */
INLINE size_t
same_before(const uint8_t *p, size_t distance)
{
	return __builtin_clzll((load64(p - 8) ^ load64(p - 8 - distance)) | 1) >> 3;
}

/* A long match needs several sequences, and each of them has all bits of the
 * distance. If it goes on with repeated pixels, these have a short one. */
INLINE size_t
limited(const uint8_t *p, size_t length, size_t distance, int unit)
{
	const int long_one = length > LONGEST && distance != (size_t) unit;
	return long_one && same_bytes(wasm_v128_load(p + LONGEST), p + LONGEST - unit) == VECTOR ? LONGEST : length;
}

/* ---- Results ---- */

/* Add literals from the window. */
INLINE uint8_t *
copy_literals(uint8_t *to, const uint8_t *from, size_t n)
{
	for (size_t i = 0; i < n; i += VECTOR)
		wasm_v128_store(to + i, wasm_v128_load(from + i));
	return to + n;
}

/* Add a match. The symbols and the other bits are the same as in the output
 * already. */
INLINE Sequence *
add_match(Sequence *to, size_t literals, size_t length, unsigned distance)
{
	const uint32_t x = distance - 1, zeros = __builtin_clz(x | 1), top = x << zeros;
	const Sequence whole = { 0, LONGEST - SHORTEST, x < 2 ? x : 2 * (31 - zeros) + (top >> 30 & 1), x < 2 ? 0 : top << 2 };
	Sequence next = whole;
	next.literals = literals;
	while (length > LONGEST) {
		/* The last one can't have only one or two bytes. */
		const size_t now = length < LONGEST + SHORTEST ? length - SHORTEST : LONGEST;
		next.length = now - SHORTEST;
		length -= now;
		*to++ = next;
		next = whole;
	}
	next.length = length - SHORTEST;
	*to++ = next;
	return to;
}

/* Where the results of a search go */
typedef struct {
	Sequence *to;
	uint8_t *literals;
	size_t run;                    /* literals since the last match */
	size_t done;                   /* The window up to here is in the results. */
	size_t line;                   /* where the row starts in which that is */
	unsigned spare;                /* The last match could have so many more bytes. */
} Results;

INLINE Results
results_of(Deflater *d)
{
	Block *const b = &d->block;
	return (Results) { b->list + b->count, b->literals + b->literal_count, b->run, d->at, d->row_at, 0 };
}

/* Give the last match what it could have as well, if all of that is there. */
INLINE void
use_spare(Results *r, size_t until)
{
	if (r->spare && r->done + r->spare <= until && r->to[-1].length + r->spare <= LONGEST - SHORTEST) {
		r->to[-1].length += r->spare;
		r->done += r->spare;
	}
	r->spare = 0;
}

/* Add this match without the start of a pixel at its end. Returns 0 if it
 * is too short then. */
INLINE int
add_whole_pixels(Results *r, const Deflater *d, size_t at, size_t length, size_t distance, const int unit)
{
	const size_t stop = at + length;
	size_t line = r->line;
	while (stop >= line + d->row)
		line += d->row;
	const unsigned rest = stop > line ? (stop - line - 1) % unit : 0;
	if (length < rest + SHORTEST)
		return 0;
	use_spare(r, at);
	r->literals = copy_literals(r->literals, d->window + r->done, at - r->done);
	r->to = add_match(r->to, r->run + (at - r->done), length - rest, distance);
	r->run = 0;
	r->done = stop - rest;
	r->line = line;
	r->spare = rest;
	return 1;
}

INLINE void
end_results(Results *r, Deflater *d, size_t at)
{
	Block *const b = &d->block;
	use_spare(r, at);
	copy_literals(r->literals, d->window + r->done, at - r->done);
	b->literal_count = r->literals + (at - r->done) - b->literals;
	b->run = r->run + (at - r->done);
	b->count = r->to - b->list;
	while (at >= r->line + d->row)
		r->line += d->row;
	d->at = at;
	d->row_at = r->line;
}

/* ---- Thorough search ---- */

/* Where the next pixels are in the tables. If a pixel has three bytes, two of
 * them are 6, and four of them are 12. */
typedef struct {
	uint32_t one, four, series, hash;
} Slots;

INLINE Slots
slots_of(const uint8_t *p, vec here, int unit)
{
	const uint64_t mix = 0x9e3779b97f4a7c15;
	const int rgb = unit == 3;
	const uint64_t start = load64(p), rest = load64(p + (rgb ? 4 : 8)), four = (start * mix ^ rest) * mix;
	/* Tiny differences repeat so often that only a longer series says much. */
	const vec large = wasm_v128_and(wasm_i8x16_gt(wasm_i8x16_abs(here), SPLAT8(1)), rgb ? wasm_i64x2_const(0xffffffffffff, 0) : wasm_i64x2_const(-1, 0));
	const uint64_t series = wasm_v128_any_true(large) ? (start << (rgb ? 16 : 0)) * mix : four ^ 0x5555;
	return (Slots) { (start << (rgb ? 40 : 32)) * mix >> (64 - ONE_BITS), four >> (64 - LONG_BITS),
		series >> (64 - SERIES_BITS), series >> (48 - SERIES_BITS) & 0xffff };
}

/* Remember that these pixels are here. */
INLINE void
remember_place(Deflater *d, const Slots *s, size_t at)
{
	uint16_t *const hashes = d->tables->hashes[s->series], *const places = d->tables->places[s->series];
	d->tables->one[s->one] = d->tables->four[s->four] = at;
#define PUT_FIRST(x, all) wasm_i8x16_shuffle(wasm_i16x8_splat(x), all, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29)
	wasm_v128_store(hashes, PUT_FIRST(s->hash, wasm_v128_load(hashes)));
	wasm_v128_store(places, PUT_FIRST(at, wasm_v128_load(places)));
#undef PUT_FIRST
}

/* Find what is a copy of something before, up to `end`. */
INLINE void
search(Deflater *d, size_t end, unsigned up, const int unit)
{
	const uint8_t *const w = d->window;
	const size_t row = d->row, oldest = d->oldest;
	const uint8_t *const distances = d->costs.distances;
	const Sequence *const full = d->block.list + SEQUENCES;
	Results r = results_of(d);
	size_t at = d->at, start = d->row_at;
	while (at < end && r.to < full) {
		const uint8_t *const p = w + at;
		const vec here = wasm_v128_load(p);
		const unsigned along = same_bytes(here, p - unit), above = same_bytes(here, p - up);
		const size_t most = end - at;
		Match best = { 0, unit, 0 };
		size_t back = 0;
		if (along == VECTOR || above == VECTOR) {
			const size_t a = along == VECTOR ? extend(p, unit, VECTOR, most) : along;
			const size_t b = above == VECTOR ? extend(p, up, VECTOR, most) : above;
			best = b <= a || a >= LONGEST ? (Match) { a, unit, 1 } : (Match) { b, up, 1 };
		}
		else {
			const Slots s = slots_of(p, here, unit);
			uint8_t gains[VECTOR];
			wasm_v128_store(gains, gains_of(&d->costs, here));
			const size_t reach = at - oldest < HISTORY ? at - oldest : HISTORY;
			if (along)
				best = (Match) { along, unit, gains[along - 1] - distances[highest_bit(unit - 1)] };
			if (above && gains[above - 1] - distances[highest_bit(up - 1)] > best.gain)
				best = (Match) { above, up, gains[above - 1] - distances[highest_bit(up - 1)] };
			size_t distance = (at - d->tables->one[s.one]) & 0xffff;
			if (distance - 1 < reach)
				best = better(best, p, here, distance, most, gains, distances);
			uint32_t hits = wasm_i8x16_bitmask(wasm_i16x8_eq(wasm_v128_load(d->tables->hashes[s.series]), wasm_i16x8_splat(s.hash))) & 0x5555;
			for (; hits; hits &= hits - 1) {
				distance = (at - d->tables->places[s.series][__builtin_ctz(hits) / 2]) & 0xffff;
				if (distance - 1 < reach)
					best = better(best, p, here, distance, most, gains, distances);
			}
			distance = (at - d->tables->four[s.four]) & 0xffff;
			if (best.length < VECTOR && distance - 1 < reach)
				best = better(best, p, here, distance, most, gains, distances);
			remember_place(d, &s, at);
			if (best.gain > 0) {
				back = same_before(p, best.distance);
				back = back < at - r.done ? back : at - r.done;
				back = back < at - best.distance - oldest ? back : at - best.distance - oldest;
			}
		}
		const size_t length = limited(p, best.length < most ? best.length : most, best.distance, unit);
		if (best.gain > 0 && add_whole_pixels(&r, d, at - back, length + back, best.distance, unit)) {
			const size_t from = at;
			at = r.done;
			start = r.line;
			for (int i = REMEMBERED; i && best.distance != (size_t) unit; i--) {
				const size_t place = at - unit * i;
				if (place > from && place <= at) {
					const Slots s = slots_of(w + place, wasm_v128_load(w + place), unit);
					remember_place(d, &s, place);
				}
			}
			continue;
		}
		/* It is a new pixel, or the filter of a row. */
		at += at == start ? 1 : unit;
		if (at >= start + row)
			start += row;
	}
	end_results(&r, d, at);
}

STEP void search_1(Deflater *d, size_t end, unsigned up) { search(d, end, up, 1); }
STEP void search_2(Deflater *d, size_t end, unsigned up) { search(d, end, up, 2); }
STEP void search_3(Deflater *d, size_t end, unsigned up) { search(d, end, up, 3); }
STEP void search_4(Deflater *d, size_t end, unsigned up) { search(d, end, up, 4); }

/* ---- Fast search for photos ---- */

/* What scan() needs for four pixels */
typedef struct {
	vec order;                     /* a pixel in each lane, or four bytes from each place */
	vec small, tiny, a, b, c, slots;
} Pattern;

INLINE Pattern
pattern_for(int unit)
{
	Pattern p;
	p.order = unit == 1 ? KEPT8(0, 1, 2, 3, 1, 2, 3, 4, 2, 3, 4, 5, 3, 4, 5, 6) :
		unit == 2 ? KEPT8(0, 1, 2, 3, 2, 3, 4, 5, 4, 5, 6, 7, 6, 7, 8, 9) : KEPT8(0, 1, 2, -1, 3, 4, 5, -1, 6, 7, 8, -1, 9, 10, 11, -1);
	p.small = SPLAT8(8);
	p.tiny = SPLAT8(2);
	p.a = SPLAT32(0x9e3779b1);
	p.b = SPLAT32(0x85ebca77);
	p.c = SPLAT32(0xc2b2ae3d);
	p.slots = SPLAT32(((1 << MARK_BITS) - 1) << 2);
	return p;
}

/* The bytes of up to four results next to each other */
static const uint8_t together[16][16] __attribute__((aligned(16))) = {
#define FOUR(i) 4 * (i), 4 * (i) + 1, 4 * (i) + 2, 4 * (i) + 3
	{ 0 }, { FOUR(0) }, { FOUR(1) }, { FOUR(0), FOUR(1) },
	{ FOUR(2) }, { FOUR(0), FOUR(2) }, { FOUR(1), FOUR(2) }, { FOUR(0), FOUR(1), FOUR(2) },
	{ FOUR(3) }, { FOUR(0), FOUR(3) }, { FOUR(1), FOUR(3) }, { FOUR(0), FOUR(1), FOUR(3) },
	{ FOUR(2), FOUR(3) }, { FOUR(0), FOUR(2), FOUR(3) }, { FOUR(1), FOUR(2), FOUR(3) }, { FOUR(0), FOUR(1), FOUR(2), FOUR(3) },
#undef FOUR
};

/* Compare each pixel with the last one that has the same hash, and list what could be a match.
 * A pixel with large differences is worth a match alone. Smaller ones need another
 * one, and tiny ones two of them. */
INLINE size_t
scan(Deflater *d, size_t at, size_t stop, const int unit)
{
	const uint8_t *p = d->window + at, *const last = d->window + stop;
	uint8_t *const table = (uint8_t *) d->tables->marks;
	uint32_t *to = d->found;
	const Pattern with = pattern_for(unit);
	const vec zero = wasm_i32x4_const_splat(0), limit = wasm_i32x4_splat(HISTORY);
	const int lane = unit == 3 ? 3 : 4;
	vec next_places = wasm_i32x4_splat(4 * unit);
	IN_ORDER(next_places);
	vec places = wasm_i32x4_add(wasm_i32x4_splat(at), wasm_i32x4_make(0, unit, 2 * unit, 3 * unit));
	for (; p < last; p += 4 * unit, places = wasm_i32x4_add(places, next_places)) {
		vec c = wasm_v128_load(p + 2 * lane);
		IN_ORDER(c);
		vec b = wasm_v128_load(p + lane), a = wasm_v128_load(p);
		if (unit != 4) {
			a = wasm_i8x16_swizzle(a, with.order);
			b = wasm_i8x16_swizzle(b, with.order);
			c = wasm_i8x16_swizzle(c, with.order);
		}
		const vec size = wasm_i8x16_abs(a), sizes = wasm_u8x16_max(size, wasm_i8x16_abs(b));
		const vec two = wasm_i32x4_eq(wasm_i8x16_gt(size, with.small), zero);
		const vec three = wasm_i32x4_eq(wasm_i8x16_gt(sizes, with.tiny), zero);
		const vec hash = wasm_i32x4_add(wasm_i32x4_add(wasm_i32x4_mul(a, with.a), wasm_i32x4_mul(wasm_v128_and(b, two), with.b)), wasm_i32x4_mul(wasm_v128_and(c, three), with.c));
		const vec slots = wasm_v128_and(wasm_u32x4_shr(hash, 30 - MARK_BITS), with.slots);
		const vec marks = wasm_i16x8_shuffle(places, wasm_i32x4_shl(hash, MARK_BITS), 0, 9, 2, 11, 4, 13, 6, 15);
		vec old = zero;
#define SWAP(lane, load) do { \
	uint8_t *const q = table + wasm_u32x4_extract_lane(slots, lane); \
	old = load; \
	wasm_v128_store32_lane(q, marks, lane); \
} while (0)
		SWAP(0, wasm_v128_load32_zero(q));
		SWAP(1, wasm_v128_load32_lane(q, old, 1));
		SWAP(2, wasm_v128_load32_lane(q, old, 2));
		SWAP(3, wasm_v128_load32_lane(q, old, 3));
#undef SWAP
		/* The distance below, and 0 above it if the hash is the same */
		const vec away = wasm_i16x8_sub(marks, old);
		const uint32_t hits = wasm_i32x4_bitmask(wasm_i32x4_eq(wasm_u16x8_sub_sat(away, limit), zero));
		wasm_v128_store(to, wasm_i8x16_swizzle(wasm_i16x8_shuffle(away, wasm_i32x4_shl(places, 16), 0, 9, 2, 11, 4, 13, 6, 15), wasm_v128_load(together[hits])));
		to += __builtin_popcount(hits);
	}
	return to - d->found;
}

STEP size_t scan_1(Deflater *d, size_t at, size_t stop) { return scan(d, at, stop, 1); }
STEP size_t scan_2(Deflater *d, size_t at, size_t stop) { return scan(d, at, stop, 2); }
STEP size_t scan_3(Deflater *d, size_t at, size_t stop) { return scan(d, at, stop, 3); }
STEP size_t scan_4(Deflater *d, size_t at, size_t stop) { return scan(d, at, stop, 4); }

/* Take those of the listed matches which save something. */
INLINE void
choose_matches(Deflater *d, size_t count, size_t stop, size_t end, const int unit)
{
	const uint8_t *const w = d->window;
	const size_t start = d->at < d->row_at ? d->row_at : d->at, oldest = d->oldest;
	const uint8_t *const distances = d->costs.distances;
	const Costs costs = d->costs;
	Results r = results_of(d);
	for (const uint32_t *next = d->found, *const last = next + count; next < last; next++) {
		const size_t place = start + ((*next >> 16) - start & 0xffff), distance = *next & 0xffff, most = end - place;
		/* The last pixels of a group can be in the next row. They find themselves there. */
		if (place < r.done || place >= stop || distance - 1 >= place - oldest)
			continue;
		const uint8_t *const p = w + place;
		const vec here = wasm_v128_load(p);
		uint8_t gains[VECTOR];
		wasm_v128_store(gains, gains_of(&costs, here));
		const Match best = better((Match) { 0, unit, 0 }, p, here, distance, most, gains, distances);
		if (!best.length)
			continue;
		size_t back = same_before(p, distance);
		back = back < place - r.done ? back : place - r.done;
		back = back < place - distance - oldest ? back : place - distance - oldest;
		const size_t length = limited(p, best.length < most ? best.length : most, distance, unit);
		add_whole_pixels(&r, d, place - back, length + back, distance, unit);
	}
	end_results(&r, d, r.done > stop ? r.done : stop);
}

STEP void choose_1(Deflater *d, size_t count, size_t stop, size_t end) { choose_matches(d, count, stop, end, 1); }
STEP void choose_2(Deflater *d, size_t count, size_t stop, size_t end) { choose_matches(d, count, stop, end, 2); }
STEP void choose_3(Deflater *d, size_t count, size_t stop, size_t end) { choose_matches(d, count, stop, end, 3); }
STEP void choose_4(Deflater *d, size_t count, size_t stop, size_t end) { choose_matches(d, count, stop, end, 4); }

/* ---- Interface ---- */

Deflater *
deflate_new(void)
{
	Deflater *const d = calloc(1, sizeof(Deflater));
	if (!d)
		return NULL;
	d->window = malloc(WINDOW + BEHIND);
	d->tables = malloc(sizeof(Tables));
	d->found = malloc((WIDEST + 8) * sizeof(*d->found));
	d->block.literals = malloc(LITERAL_ROOM + VECTOR);
	d->block.list = malloc((SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence));
	d->block.bits.packed = malloc(PACKED + SPARE);
	if (d->window && d->tables && d->found && d->block.literals && d->block.list && d->block.bits.packed)
		return d;
	deflate_free(d);
	return NULL;
}

void
deflate_free(Deflater *d)
{
	if (!d)
		return;
	free(d->window);
	free(d->tables);
	free(d->found);
	free(d->block.literals);
	free(d->block.list);
	free(d->block.bits.packed);
	free(d);
}

void
deflate_start(Deflater *d, size_t row, int unit, uint32_t crc, Output *out)
{
	d->filled = d->at = d->row_at = d->oldest = d->block_at = BEGIN;
	d->row = d->up = row;
	d->unit = unit;
	d->first_end = BEGIN + row;
	d->begun = 0;
	d->copied = 1;
	d->repeated = 0;
	d->adler = 1;
	clear_block(&d->block);
	/* No place is as old as this one. */
	memset(d->tables, 0, sizeof(Tables));
	d->block.bits.bits = d->block.bits.count = 0;
	d->block.bits.crc = crc;
	d->block.bits.to = out;
	/* The kind of compression, and a checksum for it */
	d->block.bits.packed[0] = 0x78;
	d->block.bits.packed[1] = 0x5e;
	d->block.bits.size = 2;
}

/* The size of a block with matches is only an estimate while they are chosen. So the
 * window helps if they turn out to be longer than the data. It always has the last
 * 32 KB. */
static int
end_block(Deflater *d, int last)
{
	const int there = d->block_at >= (ptrdiff_t) d->oldest;
	if (!write_block(&d->block, there ? d->window + d->block_at : NULL, there ? d->at - d->block_at : 0, last))
		return 0;
	d->repeated = 0;
	d->block_at = d->at;
	expect(d, &d->block.uses);
	clear_block(&d->block);
	return 1;
}

uint8_t *
deflate_room(Deflater *d, size_t n)
{
	if (d->filled + n > WINDOW) {
		memmove(d->window + VECTOR, d->window + VECTOR + MOVE, d->filled - MOVE - VECTOR);
		d->filled -= MOVE;
		d->at -= MOVE;
		d->block_at -= MOVE;
		d->row_at -= MOVE;
		d->oldest = VECTOR;
	}
	return d->window + d->filled;
}

/* Search in one row of a photo. */
static int
search_photo(Deflater *d, size_t end)
{
	const int unit = d->unit;
	const size_t stop = d->row_at + d->row < end ? d->row_at + d->row : end, at = d->at + (d->at == d->row_at);
	const size_t count = unit == 1 ? scan_1(d, at, stop) : unit == 2 ? scan_2(d, at, stop) : unit == 3 ? scan_3(d, at, stop) : scan_4(d, at, stop);
	if (d->block.count + count >= SEQUENCES && !end_block(d, 0))
		return 0;
	switch (unit) {
	case 1: choose_1(d, count, stop, end); break;
	case 2: choose_2(d, count, stop, end); break;
	case 3: choose_3(d, count, stop, end); break;
	default: choose_4(d, count, stop, end);
	}
	return 1;
}

static void
search_part(Deflater *d, size_t end, unsigned up)
{
	switch (d->unit) {
	case 1: search_1(d, end, up); break;
	case 2: search_2(d, end, up); break;
	case 3: search_3(d, end, up); break;
	default: search_4(d, end, up);
	}
}

int
deflate_push(Deflater *d, size_t n, enum Rows kind)
{
	const size_t tokens = d->block.count + d->block.literal_count;
	const int other = !d->begun || kind != d->kind, split = other && tokens > LEAST_BLOCK;
	d->kind = kind;
	d->repeated = 0;
	if ((split || d->block.literal_count + n > LITERAL_ROOM) && !end_block(d, 0))
		return 0;
	d->adler = adler_of(d->adler, d->window + d->filled, n);
	d->filled += n;
	const size_t end = d->filled;
	set_costs(d, d->window + end - n, n, other);
	memset(d->window + end, 0, BEHIND);
	if (!d->begun) {
		/* The first pixel has nothing before it. */
		const size_t start = n < 1 + (size_t) d->unit ? n : 1 + (size_t) d->unit;
		copy_literals(d->block.literals, d->window + d->at, start);
		d->block.literal_count = d->block.run = start;
		d->at += start;
		if (start == d->row)
			d->row_at += d->row;
		d->begun = 1;
	}
	size_t literals = d->block.literal_count, new_ones = 0;
	while (d->at < end) {
		if (d->block.count >= SEQUENCES) {
			new_ones += d->block.literal_count - literals;
			literals = 0;
			if (!end_block(d, 0))
				return 0;
		}
		if (kind == FILTERED && !d->copied) {
			const size_t before = d->block.literal_count;
			if (!search_photo(d, end))
				return 0;
			if (d->block.literal_count < before) {
				new_ones += before - literals;
				literals = 0;
			}
			d->first_end = 0;
		}
		else if (d->at < d->first_end)
			/* The first row has nothing above it. */
			search_part(d, d->first_end < end ? d->first_end : end, d->unit);
		else {
			d->first_end = 0;
			search_part(d, end, d->up <= HISTORY ? d->up : (unsigned) d->unit);
		}
	}
	new_ones += d->block.literal_count - literals;
	if (kind == FILTERED)
		/* The thorough search only pays where it finds a lot. */
		d->copied = 8 * (n - new_ones) > n * (d->copied ? 4 : 5);
	d->up = d->row;
	count_uses(&d->block);
	return 1;
}

int
deflate_same_row(Deflater *d, uint8_t first)
{
	const size_t row = d->row, unit = d->unit;
	if (d->up == row)
		d->repeated = 0;
	if ((d->block.literal_count + row > LITERAL_ROOM || d->block.count >= SEQUENCES) && !end_block(d, 0))
		return 0;
	uint8_t *const to = deflate_room(d, row);
	to[0] = first;
	memset(to + 1, 0, row - 1);
	d->adler = adler_of(d->adler, to, row);
	d->filled += row;
	Block *const b = &d->block;
	size_t done = 0;
	if (d->up > row && row >= SHORTEST && row <= HISTORY) {
		/* The row before was the same. Short rows continue its match. */
		const int more = d->repeated && row < LONGEST && !b->run && b->count;
		size_t length = row < LONGEST ? row : LONGEST;
		done = length;
		if (more)
			length += b->list[--b->count].length + SHORTEST;
		b->count = add_match(b->list + b->count, more ? b->list[b->count].literals : b->run, length, row) - b->list;
		b->run = 0;
		d->repeated = 1;
	}
	else {
		done = row < 1 + unit ? row : 1 + unit;
		copy_literals(b->literals + b->literal_count, to, done);
		b->literal_count += done;
		b->run += done;
	}
	if (row - done >= SHORTEST) {
		b->count = add_match(b->list + b->count, b->run, row - done, unit) - b->list;
		b->run = 0;
	}
	else {
		copy_literals(b->literals + b->literal_count, to + done, row - done);
		b->literal_count += row - done;
		b->run += row - done;
	}
	d->at = d->row_at = d->filled;
	d->up += row;
	return 1;
}

int
deflate_end(Deflater *d)
{
	if (!end_block(d, 1))
		return 0;
	if (d->block.bits.count)
		add_bits(&d->block.bits, 0, 8 - d->block.bits.count);
	add_bits(&d->block.bits, __builtin_bswap32(d->adler), 32);
	return flush_bits(&d->block.bits);
}

uint32_t
deflate_crc(const Deflater *d)
{
	return d->block.bits.crc;
}
