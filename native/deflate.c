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
	/* The window moves by so much. The tables have the low 16 bits of places
	 * in it, so they stay right. */
	MOVE = 1 << 16,
	WINDOW = BEGIN + MOVE + DEFLATE_ROOM,
	SIZES = 3, PLACE_BITS = 12,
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
	vec distances;                 /* by the highest bit of the distance - 1 */
} Costs;

struct Deflater {
	uint8_t window[WINDOW + VECTOR];
	/* Where the same pixels were seen last: one of them, two, or four */
	uint16_t places[SIZES][1 << PLACE_BITS];
	Costs costs;
	size_t filled, at;             /* The window up to `at` was searched. */
	size_t oldest;                 /* where the data in the window starts */
	size_t row, row_at;            /* bytes in a row, and where this one starts */
	size_t up;                     /* the distance to the pixels above */
	size_t first_end;              /* of the first row, until it is done */
	int unit;                      /* bytes in a pixel */
	int begun;
	enum Rows kind;                /* of the last rows */
	int repeated;                  /* The last match is a whole row that was there before. */
	uint32_t adler;
	Uses before;                   /* what to expect in a new block */
	Block block;
	Bits bits;
};

INLINE uint64_t
load64(const uint8_t *p)
{
	uint64_t x;
	memcpy(&x, p, 8);
	return x;
}

INLINE uint32_t
load32(const uint8_t *p)
{
	uint32_t x;
	memcpy(&x, p, 4);
	return x;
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

/* Before a block with other data: only literals, so far */
static void
expect_literals(Deflater *d, const uint8_t *data, size_t n)
{
	Uses u = { 0 };
	for (size_t i = 0; i < n; i++)
		u.literals[data[i]]++;
	for (int i = 0; i < DISTANCES; i++)
		u.distances[i] = 1;
	for (int i = 0; i < 14; i++)
		u.lengths[i] = n >> 12;
	expect(d, &u);
}

/* Estimate how many bits literals and matches take from here on. */
STEP void
set_costs(Deflater *d)
{
	/* What to expect as long as little is known */
	Uses assumed;
	const uint32_t *const now = (const uint32_t *) &d->block.uses, *const before = (const uint32_t *) &d->before;
	for (size_t i = 0; i < sizeof(Uses) / 4; i++)
		((uint32_t *) &assumed)[i] = 16 * now[i] + before[i];
	const Uses *const u = &assumed;
	uint32_t literals = 0, matches = 0, classes[16] = { 0 };
	int first = 0, second = 1;
	for (int i = 0; i < LITERALS; i++) {
		const uint32_t n = u->literals[i];
		literals += n;
		if (n > u->literals[first]) {
			second = first;
			first = i;
		}
		else if (i != first && n > u->literals[second])
			second = i;
	}
	for (int i = 0; i < DISTANCES; i++) {
		matches += u->distances[i];
		classes[i / 2] += u->distances[i];
	}
	Costs *const c = &d->costs;
	const int all = log_of(literals + matches + 1);
	uint32_t rare = 0, kinds = 0;
	for (int i = 0; i < LITERALS; i++)
		if (abs((int8_t) (i - first)) >= 15 && abs((int8_t) (i - second)) >= 15 && u->literals[i]) {
			rare += u->literals[i];
			kinds++;
		}
	const int usual = between(4, all - log_of(rare / (kinds + !kinds) + 1), 44);
	c->first = wasm_i8x16_splat(first);
	c->second = wasm_i8x16_splat(second);
	c->by_first = costs_around(u->literals, first, all, usual);
	c->by_second = costs_around(u->literals, second, all, usual);
	uint8_t lengths[16], distances[16];
	for (int i = 0; i < 16; i++) {
		/* Neighbours tell about the ones which are rare by chance. */
		const uint32_t n = i < 2 ? 0 : 2 * u->lengths[i - 2] + u->lengths[i - 1] + (i > 2 ? u->lengths[i - 3] : 0);
		lengths[i] = i < 2 ? 255 : between(4, all - log_of(n / 4 + 1), 44) / 2;
		distances[i] = (between(4, log_of(matches + 8) - log_of(classes[i] + 1) + 4, 32) + (i > 1 ? 4 * (i - 1) : 0)) / 2;
	}
	c->lengths = wasm_v128_load(lengths);
	c->distances = wasm_v128_load(distances);
}

/* ---- Search ---- */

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

/* Where the next pixels are in the tables: 4, 8 and 16 bytes, or a bit less if
 * a pixel has three of them. */
INLINE void
find_slots(uint32_t *slots, const uint8_t *p, int unit)
{
	const uint64_t mix = 0x9e3779b97f4a7c15;
	const int rgb = unit == 3;
	const uint64_t start = load64(p), rest = load64(p + (rgb ? 4 : 8));
	slots[0] = (start << (rgb ? 40 : 32)) * mix >> (64 - PLACE_BITS);
	slots[1] = (start << (rgb ? 16 : 0)) * mix >> (64 - PLACE_BITS);
	slots[2] = (start * mix ^ rest) * mix >> (64 - PLACE_BITS);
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

/* Find what is a copy of something before, up to `end`. */
INLINE void
search(Deflater *d, size_t end, unsigned up, const int unit)
{
	const uint8_t *const w = d->window;
	const Costs costs = d->costs;
	const size_t row = d->row, oldest = d->oldest;
	const vec one = SPLAT32(1), bias = SPLAT8(127), minus = SPLAT8(-1), zero = wasm_i32x4_const_splat(0);
	const vec names = KEPT8(0, 1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0, 0);
	uint8_t up_costs[16] = { 0 };
	wasm_v128_store(up_costs, costs.distances);
	const vec up_cost = wasm_i64x2_make((uint64_t) up_costs[31 - __builtin_clz((up - 1) | 1)] << 32, 0);
	Sequence *to = d->block.list + d->block.count;
	const Sequence *const full = d->block.list + SEQUENCES;
	uint8_t *literals = d->block.literals + d->block.literal_count;
	size_t run = d->block.run;
	size_t at = d->at, from = at, start = d->row_at;
	unsigned spare = 0;
	while (at < end && to < full) {
		const uint8_t *const p = w + at;
		const vec here = wasm_v128_load(p);
		const unsigned along = same_bytes(here, p - unit), above = same_bytes(here, p - up);
		const size_t most = end - at;
		size_t length = 0, distance = unit, back = 0;
		if (along == VECTOR || above == VECTOR) {
			const size_t a = along == VECTOR ? extend(p, unit, VECTOR, most) : along;
			length = above == VECTOR ? extend(p, up, VECTOR, most) : above;
			distance = up;
			if (length <= a || a >= LONGEST) {
				length = a;
				distance = unit;
			}
		}
		else {
			uint32_t slots[SIZES], x[SIZES], same[SIZES];
			find_slots(slots, p, unit);
			for (int i = 0; i < SIZES; i++) {
				uint16_t *const place = d->places[i] + slots[i];
				x[i] = (at - *place - 1) & (HISTORY - 1);
				*place = at;
			}
			for (int i = 0; i < SIZES; i++)
				same[i] = same_bytes(here, p - 1 - x[i]);
			/* All five at once: the three from the tables, the pixel before,
			 * and the one above */
			const uint64_t away = x[0] | x[1] << 16 | (uint64_t) x[2] << 32 | (uint64_t) (unit - 1) << 48;
			const uint64_t lengths = same[0] | same[1] << 8 | same[2] << 16 | along << 24 | (uint64_t) above << 32;
			vec highest = wasm_u32x4_shr(wasm_f32x4_convert_i32x4(wasm_u32x4_extend_low_u16x8(wasm_i64x2_splat(away)) | one), 23);
			highest = wasm_i16x8_narrow_i32x4(highest, zero);
			highest = wasm_i8x16_sub(wasm_u8x16_narrow_i16x8(highest, zero), bias);
			const vec cost = wasm_i8x16_swizzle(costs.distances, highest) | up_cost;
			const vec gains = wasm_i8x16_swizzle(gains_of(&costs, here), wasm_i8x16_add(wasm_i64x2_splat(lengths), minus));
			vec best = zip_low8(names, wasm_u8x16_sub_sat(gains, cost));
			best = wasm_u16x8_max(best, wasm_i64x2_shuffle(best, best, 1, 1));
			best = wasm_u16x8_max(best, wasm_i32x4_shuffle(best, best, 1, 1, 1, 1));
			best = wasm_u16x8_max(best, wasm_u32x4_shr(best, 16));
			const uint32_t found = wasm_u16x8_extract_lane(best, 0), name = found & 255;
			if (found >= 256) {
				length = lengths >> 8 * name & 255;
				distance = name == 4 ? up : (away >> 16 * name & 0xffff) + 1;
				if (length == VECTOR)
					length = extend(p, distance, VECTOR, most);
				/* Begin up to three bytes earlier. */
				back = __builtin_clz((load32(p - 4) ^ load32(p - 4 - distance)) | 1) >> 3;
				back = back < at - from ? back : at - from;
				back = back < at - distance - oldest ? back : at - distance - oldest;
			}
		}
		length = length < most ? length : most;
		/* A long match needs several sequences, and each of them has all bits of
		 * the distance. Repeated pixels have a short one. */
		if (length > LONGEST && distance != (size_t) unit && same_bytes(wasm_v128_load(p + LONGEST), p + LONGEST - unit) == VECTOR)
			length = LONGEST;
		/* End with a whole pixel. */
		const size_t stop = at + length;
		size_t line = start;
		while (stop >= line + row)
			line += row;
		const unsigned rest = stop > line ? (stop - line - 1) % unit : 0;
		if (length + back < rest + SHORTEST) {
			/* It is a new pixel. If the last match ends in the middle of it, it
			 * can have these bytes after all. */
			if (at == from && spare && to[-1].length + spare <= LONGEST - SHORTEST) {
				to[-1].length += spare;
				from += spare;
			}
			spare = 0;
			at += at == start ? 1 : unit;
			if (at >= start + row)
				start += row;
			continue;
		}
		at -= back;
		length += back - rest;
		literals = copy_literals(literals, w + from, at - from);
		to = add_match(to, run + (at - from), length, distance);
		run = 0;
		spare = rest;
		for (int i = 0; i < REMEMBERED && length > (size_t) unit * (i + 1) && distance != (size_t) unit; i++) {
			uint32_t slots[SIZES];
			const size_t place = at + length - unit * (i + 1);
			find_slots(slots, w + place, unit);
			for (int k = 0; k < SIZES; k++)
				d->places[k][slots[k]] = place;
		}
		from = at += length;
		start = line;
	}
	copy_literals(literals, w + from, at - from);
	d->block.literal_count = literals + (at - from) - d->block.literals;
	d->block.run = run + (at - from);
	d->block.count = to - d->block.list;
	d->at = at;
	d->row_at = start;
}

STEP void search_1(Deflater *d, size_t end, unsigned up) { search(d, end, up, 1); }
STEP void search_2(Deflater *d, size_t end, unsigned up) { search(d, end, up, 2); }
STEP void search_3(Deflater *d, size_t end, unsigned up) { search(d, end, up, 3); }
STEP void search_4(Deflater *d, size_t end, unsigned up) { search(d, end, up, 4); }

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

/* ---- Interface ---- */

Deflater *
deflate_new(void)
{
	return malloc(sizeof(Deflater));
}

void
deflate_free(Deflater *d)
{
	free(d);
}

void
deflate_start(Deflater *d, size_t row, int unit, uint32_t crc, Output *out)
{
	d->filled = d->at = d->row_at = d->oldest = BEGIN;
	d->row = d->up = row;
	d->unit = unit;
	d->first_end = BEGIN + row;
	d->begun = 0;
	d->repeated = 0;
	d->adler = 1;
	clear_block(&d->block);
	/* All places are the start of the data. */
	for (int i = 0; i < SIZES; i++)
		for (int k = 0; k < 1 << PLACE_BITS; k++)
			d->places[i][k] = BEGIN;
	d->bits.bits = d->bits.count = 0;
	d->bits.crc = crc;
	d->bits.to = out;
	/* The kind of compression, and a checksum for it */
	d->bits.packed[0] = 0x78;
	d->bits.packed[1] = 0x5e;
	d->bits.size = 2;
}

static int
end_block(Deflater *d, int last)
{
	d->repeated = 0;
	if (!write_block(&d->block, last, &d->bits))
		return 0;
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
		d->row_at -= MOVE;
		d->oldest = VECTOR;
	}
	return d->window + d->filled;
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
	/* What was in the last block says little about other rows. After a filter,
	 * it can even mislead: matches look cheap as long as there are many. */
	if (other || (kind == FILTERED && !d->block.literal_count)) {
		expect_literals(d, d->window + d->filled - n, n);
		set_costs(d);
	}
	/* The search looks at what is behind the end. */
	wasm_v128_store(d->window + end, wasm_i32x4_const_splat(0));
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
	while (d->at < end) {
		if (d->block.count >= SEQUENCES && !end_block(d, 0))
			return 0;
		if (d->at < d->first_end)
			/* The first row has nothing above it. */
			search_part(d, d->first_end < end ? d->first_end : end, d->unit);
		else {
			d->first_end = 0;
			search_part(d, end, d->up <= HISTORY ? d->up : (unsigned) d->unit);
		}
	}
	d->up = d->row;
	count_uses(&d->block, 1);
	set_costs(d);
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
	if (!write_block(&d->block, 1, &d->bits))
		return 0;
	if (d->bits.count)
		put_bits(&d->bits, 0, 8 - d->bits.count);
	put_bits(&d->bits, __builtin_bswap32(d->adler), 32);
	return flush_bits(&d->bits);
}

uint32_t
deflate_crc(const Deflater *d)
{
	return d->bits.crc;
}
