#include "effects.h"
#include <math.h>
#include <stdlib.h>
#include <wasm_simd128.h>

static inline int
least(int a, int b)
{
	return a < b ? a : b;
}

static inline int
most(int a, int b)
{
	return a > b ? a : b;
}

static inline int
width_of(const Canvas *c)
{
	return c->all.right - c->all.left;
}

/* In a loop over the rows of a canvas */
#define EACH_ROW(y, c, ...) LOOP( \
	writes(y, ##__VA_ARGS__; CANVAS_STATE(c)) \
	keeps(y >= (c)->all.top && y <= (c)->all.bottom) \
	lessens((c)->all.bottom - y) \
)

/* Copy pixels of one row from this place on. */
static void
read_canvas(const Canvas *c, int64_t left, int64_t y, int count, uint32_t *to)
PROMISE(
	needs(CANVAS(c) && count >= 0 && count <= MOST_AREA && PIXELS(to, count))
	needs(left >= -(1ll << 40) && left <= 1ll << 40)
	writes(bytes(to, sizeof(uint32_t) * count))
)
{
	const Area all = c->all;
	const int64_t end = left + count, first = left > all.left ? left : all.left, last = end < all.right ? end : all.right;
	if (y < all.top || y >= all.bottom || first >= last) {
		memset(to, 0, sizeof(uint32_t) * (size_t) count);
		return;
	}
	const int before = (int) (first - left), copied = (int) (last - first);
	memset(to, 0, sizeof(uint32_t) * (size_t) before);
	memcpy(to + before, row_at(c, (int) first, (int) y, copied), sizeof(uint32_t) * (size_t) copied);
	memset(to + before + copied, 0, sizeof(uint32_t) * (size_t) (count - before - copied));
}

/* ---- Pixels one by one ---- */

void
move_pixels(Canvas *to, const Canvas *from, int x, int y)
{
	const int left = to->all.left, count = width_of(to);
	for (int row = to->all.top; row < to->all.bottom; row++)
	EACH_ROW(row, to)
		read_canvas(from, (int64_t) left - x, (int64_t) row - y, count, row_at(to, left, row, count));
}

/* Where something is in the first one of many repetitions */
static inline int64_t
wrapped(int64_t at, int64_t from, int64_t size)
PROMISE(
	needs(size >= 1 && size <= 1ll << 32 && from >= -(1ll << 32) && from <= 1ll << 32 && at >= -(1ll << 32) && at <= 1ll << 32)
	writes()
	gives(returned >= from && returned < from + size)
)
{
	const int64_t rest = (at - from) % size;
	return from + (rest < 0 ? rest + size : rest);
}

typedef struct {
	int from, to;               /* `to` is behind the last one. */
} Span;

/* One row of repeated pixels. `from` has those at some places, and the cell
 * takes others. The first pixel is the one at `column`. */
static void
tile_row(uint32_t *to, int count, const uint32_t *from, Span places, Span cell, int column)
PROMISE(
	needs(count >= 0 && count <= MOST_LAYER && PIXELS(to, count))
	needs(places.from >= -FARTHEST && places.to <= FARTHEST && places.from <= places.to)
	needs(places.to - places.from <= MOST_LAYER && PIXELS(from, places.to - places.from))
	needs(cell.from >= -FARTHEST && cell.to <= FARTHEST && column >= cell.from && column < cell.to)
	writes(bytes(to, sizeof(uint32_t) * count))
)
{
	for (int x = 0; x < count; x++)
	LOOP(
		writes(x, column, whole(to))
		keeps(x >= 0 && x <= count && column >= cell.from && column < cell.to)
		lessens(count - x)
	)
	{
		if (column >= places.from && column < places.to)
			to[x] = from[column - places.from];
		column = column + 1 < cell.to ? column + 1 : cell.from;
	}
}

void
tile_pixels(Canvas *to, const Canvas *from, Area cell)
{
	cell = wider_area(cell, 0, 0);
	if (no_area(cell))
		return;
	const Area all = to->all, there = from->all;
	const int column = (int) wrapped(all.left, cell.left, cell.right - cell.left);
	for (int y = all.top; y < all.bottom; y++)
	EACH_ROW(y, to)
	{
		const int row = (int) wrapped(y, cell.top, cell.bottom - cell.top);
		if (row >= there.top && row < there.bottom)
			tile_row(row_at(to, all.left, y, width_of(to)), width_of(to), row_at(from, there.left, row, width_of(from)),
				(Span) { there.left, there.right }, (Span) { cell.left, cell.right }, column);
	}
}

void
fill_pixels(Canvas *to, uint32_t color)
{
	for (int i = 0; i < to->count; i++)
	LOOP(writes(i; CANVAS_STATE(to)) keeps(i >= 0 && i <= to->count) lessens(to->count - i))
		to->pixels[i] = color;
}

void
darken_pixels(Canvas *to, const Canvas *from)
{
	move_pixels(to, from, 0, 0);
	for (int i = 0; i < to->count; i++)
	LOOP(writes(i; CANVAS_STATE(to)) keeps(i >= 0 && i <= to->count) lessens(to->count - i))
		to->pixels[i] &= 255u << 24;
}

/* ---- Colors ---- */

/* A pixel as four numbers from 0 to 255 */
static inline v128_t
parts_of(uint32_t pixel)
{
	const v128_t bytes = wasm_i32x4_make((int32_t) pixel, 0, 0, 0);
	return wasm_f32x4_convert_i32x4(wasm_u32x4_extend_low_u16x8(wasm_u16x8_extend_low_u8x16(bytes)));
}

/* Numbers from 0 to 255 as a pixel */
static inline uint32_t
pixel_of(v128_t parts)
{
	const v128_t whole = wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(parts, wasm_f32x4_const_splat(0.5f)));
	const v128_t bytes = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(whole, whole), whole);
	return (uint32_t) wasm_i32x4_extract_lane(bytes, 0);
}

static inline v128_t
between(v128_t v, v128_t low, v128_t high)
{
	/* A number which is none becomes the lower one. */
	return wasm_f32x4_pmin(high, wasm_f32x4_pmax(low, v));
}

/* A color with straight parts from 0 to 1 as a pixel */
static inline uint32_t
solid(v128_t color)
{
	color = between(color, wasm_f32x4_const_splat(0), wasm_f32x4_const_splat(1));
	const float alpha = wasm_f32x4_extract_lane(color, 3) * 255;
	return pixel_of(wasm_f32x4_mul(wasm_f32x4_replace_lane(color, 3, 1), wasm_f32x4_splat(alpha)));
}

/* The straight parts of a pixel from 0 to 1. Its alpha isn't 0. */
static inline v128_t
straight_parts(uint32_t pixel)
{
	const float alpha = (float) (pixel >> 24);
	const v128_t color = wasm_f32x4_mul(parts_of(pixel), wasm_f32x4_splat(1 / alpha));
	return wasm_f32x4_replace_lane(color, 3, alpha * (1 / 255.f));
}

static void
mix_row(uint32_t *row, int count, const float m[20])
PROMISE(
	needs(count >= 0 && count <= MOST_LAYER && PIXELS(row, count) && object(m, sizeof(float) * 20))
	writes(bytes(row, sizeof(uint32_t) * count))
)
{
	/* The matrix begins with red, and a pixel with blue. */
	v128_t columns[5];
	for (int i = 0; i < 5; i++)
	COUNTS(i, 5, whole(columns))
		columns[i] = wasm_f32x4_make(m[i + 10], m[i + 5], m[i], m[i + 15]);
	const uint32_t none = solid(columns[4]);
	uint32_t last = 0, result = none;
	for (int x = 0; x < count; x++)
	COUNTS(x, count, last, result, whole(row))
	{
		const uint32_t pixel = row[x];
		if (pixel != last) {
			last = pixel;
			result = none;
			if (pixel >> 24) {
				const v128_t color = straight_parts(pixel);
				v128_t sum = columns[4];
				sum = wasm_f32x4_add(sum, wasm_f32x4_mul(columns[0], wasm_i32x4_shuffle(color, color, 2, 2, 2, 2)));
				sum = wasm_f32x4_add(sum, wasm_f32x4_mul(columns[1], wasm_i32x4_shuffle(color, color, 1, 1, 1, 1)));
				sum = wasm_f32x4_add(sum, wasm_f32x4_mul(columns[2], wasm_i32x4_shuffle(color, color, 0, 0, 0, 0)));
				sum = wasm_f32x4_add(sum, wasm_f32x4_mul(columns[3], wasm_i32x4_shuffle(color, color, 3, 3, 3, 3)));
				result = solid(sum);
			}
		}
		row[x] = result;
	}
}

/* Look up colors which only depend on alpha. */
static void
look_up(uint32_t *row, int count, const uint32_t table[256])
PROMISE(
	needs(count >= 0 && count <= MOST_LAYER && PIXELS(row, count) && PIXELS(table, 256))
	writes(bytes(row, sizeof(uint32_t) * count))
)
{
	for (int x = 0; x < count; x++)
	COUNTS(x, count, whole(row))
		row[x] = table[row[x] >> 24];
}

void
mix_pixels(Canvas *to, const Canvas *from, const float m[20])
{
	/* The color of a shadow only depends on alpha. */
	int plain = 1;
	for (int i = 0; i < 20; i++)
	COUNTS(i, 20, plain)
		plain &= i % 5 > 2 || m[i] == 0;
	uint32_t table[256];
	if (plain) {
		for (int i = 0; i < 256; i++)
		COUNTS(i, 256, whole(table))
			table[i] = (uint32_t) i << 24;
		mix_row(table, 256, m);
	}
	move_pixels(to, from, 0, 0);
	for (int y = to->all.top; y < to->all.bottom; y++)
	EACH_ROW(y, to)
	{
		uint32_t *row = row_at(to, to->all.left, y, width_of(to));
		if (plain)
			look_up(row, width_of(to), table);
		else
			mix_row(row, width_of(to), m);
	}
}

static void
map_row(uint32_t *row, int count, const float tables[4][256])
PROMISE(
	needs(count >= 0 && count <= MOST_LAYER && PIXELS(row, count) && object(tables, sizeof(float) * 4 * 256))
	writes(bytes(row, sizeof(uint32_t) * count))
)
{
	uint32_t last = 0, result = 0;
	int known = 0;
	for (int x = 0; x < count; x++)
	COUNTS(x, count, last, result, known, whole(row))
	{
		const uint32_t pixel = row[x], alpha = pixel >> 24;
		if (pixel != last || !known) {
			uint32_t parts[3];
			for (int i = 0; i < 3; i++)
			COUNTS(i, 3, whole(parts))
				parts[i] = alpha ? ((pixel >> 8 * i & 255) * 255 + alpha / 2) / alpha : 0;
			result = solid(wasm_f32x4_make(tables[2][parts[0] & 255], tables[1][parts[1] & 255], tables[0][parts[2] & 255], tables[3][alpha]));
			last = pixel;
			known = 1;
		}
		row[x] = result;
	}
}

void
map_pixels(Canvas *to, const Canvas *from, const float tables[4][256])
{
	move_pixels(to, from, 0, 0);
	for (int y = to->all.top; y < to->all.bottom; y++)
	EACH_ROW(y, to)
		map_row(row_at(to, to->all.left, y, width_of(to)), width_of(to), tables);
}

/* ---- Blur ---- */

/* The picture is halved with the weights 1, 3, 3, 1 until only a small blur is
 * left. Then come its weights, and the picture is doubled again, with the
 * weights 1, 3 and 3, 1. Halving and doubling are blurs with a variance of 3/4
 * each, and variances of blurs one after another add up. */
enum { MOST_HALVINGS = 15, MOST_RADIUS = 6, DEVIATION_LIMIT = 1 << 14 };
enum { KEEP, HALVE, DOUBLE, SUM };

typedef struct {
	int halvings;
	int radius;                 /* 0 if there is no blur at all */
	int16_t weights[MOST_RADIUS + 1];   /* in units of 1/32768, from the middle on */
} Blur;

#define BLUR(b) ((b).halvings >= 0 && (b).halvings <= MOST_HALVINGS && (b).radius >= 0 && (b).radius <= MOST_RADIUS)

static Blur
find_blur(double deviation)
PROMISE(writes() gives(BLUR(returned)))
{
	Blur b = { 0 };
	if (!(deviation > 0))
		return b;
	deviation = fmin(deviation, DEVIATION_LIMIT);
	double variance = deviation * deviation;
	while (variance > 4 && b.halvings < MOST_HALVINGS)
	COUNTS(b.halvings, MOST_HALVINGS, variance)
	{
		variance = (variance - 1.5) / 4;
		b.halvings++;
	}
	b.radius = limited(ceil(3 * sqrt(variance)), MOST_RADIUS);
	b.radius += !b.radius;
	double exact[MOST_RADIUS + 1], total = 0;
	for (int i = 0; i <= b.radius; i++)
	COUNTS(i, b.radius + 1, total, whole(exact))
	{
		exact[i] = exp(-i * i / (2 * variance));
		total += i ? 2 * exact[i] : exact[i];
	}
	int rest = 32768;
	for (int i = 1; i <= b.radius; i++)
	LOOP(
		writes(i, rest, bytes(b.weights, sizeof(b.weights)))
		keeps(i >= 1 && i <= b.radius + 1 && rest <= 32768 && rest >= 32768 - 2 * INT16_MAX * (i - 1))
		lessens(b.radius + 1 - i)
	)
	{
		b.weights[i] = (int16_t) limited(exact[i] / total * 32768 + 0.5, INT16_MAX);
		rest -= 2 * b.weights[i];
	}
	b.weights[0] = (int16_t) most(0, least(rest, INT16_MAX));
	return b;
}

/* The pixels which are read for these ones */
static inline Span
span_read(int how, int radius, Span s)
{
	if (s.from >= s.to)
		return (Span) { 0, 0 };
	switch (how) {
	case HALVE:
		return (Span) { 2 * s.from - 1, 2 * s.to + 1 };
	case DOUBLE:
		return (Span) { (s.from >> 1) - 1, ((s.to - 1) >> 1) + 2 };
	case SUM:
		return (Span) { s.from - radius, s.to + radius };
	default:
		return s;
	}
}

/* The pixels for which these ones are read */
static inline Span
span_filled(int how, int radius, Span s)
{
	if (s.from >= s.to)
		return (Span) { 0, 0 };
	switch (how) {
	case HALVE:
		return (Span) { (s.from - 1) >> 1, (s.to >> 1) + 1 };
	case DOUBLE:
		return (Span) { 2 * s.from - 1, 2 * s.to + 1 };
	case SUM:
		return (Span) { s.from - radius, s.to + radius };
	default:
		return s;
	}
}

/* Both directions at once. `how` has a step for each. */
typedef struct {
	Blur x, y;
	int levels;                 /* the larger number of halvings */
} Blurs;

#define BLURS(b) (BLUR((b).x) && BLUR((b).y) && (b).levels >= 0 && (b).levels <= MOST_HALVINGS)

static Blurs
find_blurs(double x, double y)
PROMISE(writes() gives(BLURS(returned)))
{
	Blurs b = { find_blur(x), find_blur(y), 0 };
	b.levels = most(b.x.halvings, b.y.halvings);
	return b;
}

/* What happens in one direction at a level: SUM in the last one, and otherwise
 * HALVE or DOUBLE */
static inline int
step_at(const Blur *b, int level, int levels, int how)
{
	return level == levels ? b->radius ? SUM : KEEP : level < b->halvings ? how : KEEP;
}

static Area
area_read(const Blurs *b, int level, int how, Area a)
PROMISE(needs(object(b, sizeof(Blurs)) && BLURS(*b)) writes())
{
	a = wider_area(a, 0, 0);
	const Span x = span_read(step_at(&b->x, level, b->levels, how), b->x.radius, (Span) { a.left, a.right });
	const Span y = span_read(step_at(&b->y, level, b->levels, how), b->y.radius, (Span) { a.top, a.bottom });
	return (Area) { x.from, y.from, x.to, y.to };
}

static Area
area_filled(const Blurs *b, int level, int how, Area a)
PROMISE(needs(object(b, sizeof(Blurs)) && BLURS(*b)) writes())
{
	a = wider_area(a, 0, 0);
	const Span x = span_filled(step_at(&b->x, level, b->levels, how), b->x.radius, (Span) { a.left, a.right });
	const Span y = span_filled(step_at(&b->y, level, b->levels, how), b->y.radius, (Span) { a.top, a.bottom });
	return (Area) { x.from, y.from, x.to, y.to };
}

Area
blur_reads(Area a, double x, double y)
{
	const Blurs b = find_blurs(x, y);
	for (int level = 0; level <= b.levels; level++)
	COUNTS(level, b.levels + 1, a)
		a = area_read(&b, level, DOUBLE, a);
	for (int level = b.levels - 1; level >= 0; level--)
	LOOP(writes(level, a) keeps(level >= -1 && level < b.levels) lessens(level + 1))
		a = area_read(&b, level, HALVE, a);
	return wider_area(a, 0, 0);
}

Area
blur_fills(Area a, double x, double y)
{
	const Blurs b = find_blurs(x, y);
	for (int level = 0; level <= b.levels; level++)
	COUNTS(level, b.levels + 1, a)
		a = area_filled(&b, level, HALVE, a);
	for (int level = b.levels - 1; level >= 0; level--)
	LOOP(writes(level, a) keeps(level >= -1 && level < b.levels) lessens(level + 1))
		a = area_filled(&b, level, DOUBLE, a);
	return wider_area(a, 0, 0);
}

/* Sums across a row have this many more bits than its pixels. */
enum { MORE_BITS = 5 };

/* Two pixels as eight numbers */
static inline v128_t
two_pixels(const uint32_t *from)
{
	return wasm_u16x8_load8x8(from);
}

static inline v128_t
three_times(v128_t v)
{
	return wasm_i16x8_add(v, wasm_i16x8_add(v, v));
}

/* How many pixels of the source are read for `count` ones, which is a multiple
 * of four */
#define READ_BY(how, radius, count) ((how) == HALVE ? 2 * (count) + 2 : (how) == DOUBLE ? (count) / 2 + 2 : \
	(how) == SUM ? (count) + 2 * (radius) : (count))

/* Steps by some pixels up to a count which is a multiple of that */
#define IN_STEPS(x, step, count, ...) LOOP( \
	writes(x, ##__VA_ARGS__) \
	keeps(x >= 0 && x <= count && x % step == 0) \
	lessens(count - x) \
)

/* The first direction, for two pixels at a time. `from` begins with the first
 * one that is read. A pixel becomes eight bytes. */
static void
sum_across(uint8_t *to, const uint32_t *from, int count, int how, const Blur *b)
PROMISE(
	needs(object(b, sizeof(Blur)) && BLUR(*b) && count >= 4 && count <= MOST_LAYER + 4 && count % 4 == 0 && how >= KEEP && how <= SUM)
	needs(PIXELS(from, READ_BY(how, b->radius, count) + 4) && object(to, 8 * count))
	writes(bytes(to, 8 * count))
)
{
	if (how == KEEP) {
		for (int x = 0; x < count; x += 2)
		IN_STEPS(x, 2, count, whole(to))
			wasm_v128_store(to + 8 * x, wasm_i16x8_shl(two_pixels(from + x), MORE_BITS));
	} else if (how == HALVE) {
		for (int x = 0; x < count; x += 2)
		IN_STEPS(x, 2, count, whole(to))
		{
			const uint32_t *p = from + 2 * x;
			const v128_t left = wasm_v128_load(p), right = wasm_v128_load(p + 2);
			const v128_t ab = wasm_i32x4_shuffle(left, left, 0, 2, 1, 3), cd = wasm_i32x4_shuffle(right, right, 0, 2, 1, 3);
			const v128_t outer = wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(ab), wasm_u16x8_extend_high_u8x16(cd));
			const v128_t inner = wasm_i16x8_add(wasm_u16x8_extend_high_u8x16(ab), wasm_u16x8_extend_low_u8x16(cd));
			wasm_v128_store(to + 8 * x, wasm_i16x8_shl(wasm_i16x8_add(outer, three_times(inner)), MORE_BITS - 3));
		}
	} else if (how == DOUBLE) {
		for (int x = 0; x < count; x += 2)
		IN_STEPS(x, 2, count, whole(to))
		{
			/* This pixel becomes two. Each also gets a part of the one next to it. */
			const uint32_t *p = from + x / 2;
			const v128_t three = wasm_v128_load(p);
			const v128_t middle = wasm_i32x4_shuffle(three, three, 1, 1, 0, 2);
			const v128_t sum = wasm_i16x8_add(three_times(wasm_u16x8_extend_low_u8x16(middle)), wasm_u16x8_extend_high_u8x16(middle));
			wasm_v128_store(to + 8 * x, wasm_i16x8_shl(sum, MORE_BITS - 2));
		}
	} else {
		const int radius = b->radius;
		v128_t weights[MOST_RADIUS + 1];
		for (int i = 0; i <= MOST_RADIUS; i++)
		COUNTS(i, MOST_RADIUS + 1, whole(weights))
			weights[i] = wasm_i16x8_splat(b->weights[i]);
		for (int x = 0; x < count; x += 2)
		IN_STEPS(x, 2, count, whole(to))
		{
			const uint32_t *p = from + x + radius;
			v128_t sum = wasm_i16x8_q15mulr_sat(wasm_i16x8_shl(two_pixels(p), MORE_BITS), weights[0]);
			for (int i = 1; i <= radius; i++)
			COUNTS(i, radius + 1, sum)
			{
				const v128_t pair = wasm_i16x8_add(two_pixels(p - i), two_pixels(p + i));
				sum = wasm_i16x8_add(sum, wasm_i16x8_q15mulr_sat(wasm_i16x8_shl(pair, MORE_BITS), weights[i]));
			}
			wasm_v128_store(to + 8 * x, sum);
		}
	}
}

enum { MOST_ROWS = 2 * MOST_RADIUS + 1 };

/* The sums of some rows of a canvas. A row stays at its place among them until
 * another one needs this place. */
typedef struct {
	uint8_t *sums;
	int size;                   /* of all of them, in bytes */
	int count;                  /* the pixels of a row */
	int rows;                   /* how many there are */
	int which[MOST_ROWS];       /* their numbers in the canvas */
} Held;

#define HELD(h) (object(h, sizeof(Held)) && (h)->count >= 4 && (h)->count <= MOST_LAYER + 4 && (h)->count % 4 == 0 && \
	(h)->size >= 8 * (h)->count && (h)->size <= 8 * (MOST_LAYER + 4) * MOST_ROWS && object((h)->sums, (h)->size))
/* Where each of these rows begins among the sums */
#define STARTS(at, h) (START(at, 0, h) && START(at, 1, h) && START(at, 2, h) && START(at, 3, h) && START(at, 4, h) && START(at, 5, h) && \
	START(at, 6, h) && START(at, 7, h) && START(at, 8, h) && START(at, 9, h) && START(at, 10, h) && START(at, 11, h) && START(at, 12, h))
#define START(at, i, h) ((at)[i] >= 0 && (at)[i] <= (h)->size - 8 * (h)->count)
/* What the four ways to add rows need */
#define ADDS_ROWS(to, h, starts) HELD(h) && object(starts, sizeof(int) * MOST_ROWS) && STARTS(starts, h) && PIXELS(to, (h)->count)

/* The other direction, for four pixels at a time */
static inline void
keep_row(uint32_t *to, const Held *h, const int starts[MOST_ROWS])
PROMISE(needs(ADDS_ROWS(to, h, starts)) writes(bytes(to, sizeof(uint32_t) * h->count)))
{
	const v128_t half = wasm_i16x8_const_splat(1 << (MORE_BITS - 1));
	const uint8_t *row = h->sums + starts[0];
	const int count = h->count;
	for (int x = 0; x < count; x += 4)
	IN_STEPS(x, 4, count, whole(to))
	{
		const uint8_t *p = row + 8 * x;
		const v128_t a = wasm_u16x8_shr(wasm_i16x8_add(wasm_v128_load(p), half), MORE_BITS);
		const v128_t c = wasm_u16x8_shr(wasm_i16x8_add(wasm_v128_load(p + 16), half), MORE_BITS);
		wasm_v128_store(to + x, wasm_u8x16_narrow_i16x8(a, c));
	}
}

static inline void
halve_rows(uint32_t *to, const Held *h, const int starts[MOST_ROWS])
PROMISE(needs(ADDS_ROWS(to, h, starts)) writes(bytes(to, sizeof(uint32_t) * h->count)))
{
	const v128_t half = wasm_i16x8_const_splat(1 << (MORE_BITS + 2));
	const uint8_t *sums = h->sums;
	const int count = h->count;
	for (int x = 0; x < count; x += 4)
	IN_STEPS(x, 4, count, whole(to))
	{
		v128_t sum[2];
		for (int k = 0; k < 2; k++)
		COUNTS(k, 2, whole(sum))
		{
			const uint8_t *p = sums + 8 * x + 16 * k;
			const v128_t outer = wasm_i16x8_add(wasm_v128_load(p + starts[0]), wasm_v128_load(p + starts[3]));
			const v128_t inner = wasm_i16x8_add(wasm_v128_load(p + starts[1]), wasm_v128_load(p + starts[2]));
			sum[k] = wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_add(outer, three_times(inner)), half), MORE_BITS + 3);
		}
		wasm_v128_store(to + x, wasm_u8x16_narrow_i16x8(sum[0], sum[1]));
	}
}

static inline void
double_rows(uint32_t *to, const Held *h, const int starts[MOST_ROWS])
PROMISE(needs(ADDS_ROWS(to, h, starts)) writes(bytes(to, sizeof(uint32_t) * h->count)))
{
	const v128_t half = wasm_i16x8_const_splat(1 << (MORE_BITS + 1));
	const uint8_t *sums = h->sums;
	const int count = h->count;
	for (int x = 0; x < count; x += 4)
	IN_STEPS(x, 4, count, whole(to))
	{
		v128_t sum[2];
		for (int k = 0; k < 2; k++)
		COUNTS(k, 2, whole(sum))
		{
			const uint8_t *p = sums + 8 * x + 16 * k;
			const v128_t both = wasm_i16x8_add(three_times(wasm_v128_load(p + starts[1])), wasm_v128_load(p + starts[0]));
			sum[k] = wasm_u16x8_shr(wasm_i16x8_add(both, half), MORE_BITS + 2);
		}
		wasm_v128_store(to + x, wasm_u8x16_narrow_i16x8(sum[0], sum[1]));
	}
}

static inline void
weigh_rows(uint32_t *to, const Held *h, const int starts[MOST_ROWS], const Blur *b)
PROMISE(
	needs(ADDS_ROWS(to, h, starts) && object(b, sizeof(Blur)) && BLUR(*b))
	writes(bytes(to, sizeof(uint32_t) * h->count))
)
{
	const v128_t half = wasm_i16x8_const_splat(1 << (MORE_BITS - 1));
	const uint8_t *sums = h->sums;
	const int count = h->count, radius = b->radius;
	v128_t weights[MOST_RADIUS + 1];
	for (int i = 0; i <= MOST_RADIUS; i++)
	COUNTS(i, MOST_RADIUS + 1, whole(weights))
		weights[i] = wasm_i16x8_splat(b->weights[i]);
	for (int x = 0; x < count; x += 4)
	IN_STEPS(x, 4, count, whole(to))
	{
		v128_t sum[2];
		for (int k = 0; k < 2; k++)
		COUNTS(k, 2, whole(sum))
		{
			const uint8_t *p = sums + 8 * x + 16 * k;
			v128_t all = wasm_i16x8_q15mulr_sat(wasm_v128_load(p + starts[radius]), weights[0]);
			for (int i = 1; i <= radius; i++)
			COUNTS(i, radius + 1, all)
			{
				const v128_t pair = wasm_i16x8_add(wasm_v128_load(p + starts[radius - i]), wasm_v128_load(p + starts[radius + i]));
				all = wasm_i16x8_add(all, wasm_i16x8_q15mulr_sat(pair, weights[i]));
			}
			sum[k] = wasm_u16x8_shr(wasm_i16x8_add(all, half), MORE_BITS);
		}
		wasm_v128_store(to + x, wasm_u8x16_narrow_i16x8(sum[0], sum[1]));
	}
}

static inline void
sum_down(uint32_t *to, const Held *h, const int starts[MOST_ROWS], int how, const Blur *b)
PROMISE(
	needs(ADDS_ROWS(to, h, starts) && object(b, sizeof(Blur)) && BLUR(*b))
	writes(bytes(to, sizeof(uint32_t) * h->count))
)
{
	if (how == KEEP)
		keep_row(to, h, starts);
	else if (how == HALVE)
		halve_rows(to, h, starts);
	else if (how == DOUBLE)
		double_rows(to, h, starts);
	else
		weigh_rows(to, h, starts, b);
}

/* Make sure that the sums of a row are there. Returns where they begin. `line`
 * has room for the pixels at `columns`, and four more. */
static int
hold_row(Held *h, const Canvas *from, int row, Span columns, uint32_t *line, int how, const Blur *b)
PROMISE(
	needs(HELD(h) && h->rows >= 1 && h->rows <= MOST_ROWS && h->size == 8 * h->count * h->rows)
	needs(CANVAS(from) && object(b, sizeof(Blur)) && BLUR(*b) && how >= KEEP && how <= SUM)
	needs(row >= -(1 << 30) - 8 && row <= (1 << 30) + 8 && columns.from >= -(1 << 30) - 8 && columns.from <= (1 << 30) + 8)
	needs(columns.to == columns.from + READ_BY(how, b->radius, h->count) && PIXELS(line, READ_BY(how, b->radius, h->count) + 4))
	writes(bytes(h->which, sizeof(h->which)), whole(h->sums), whole(line))
	gives(returned >= 0 && returned <= h->size - 8 * h->count)
)
{
	const int place = (int) wrapped(row, 0, h->rows), start = 8 * h->count * place;
	if (h->which[place] == row)
		return start;
	h->which[place] = row;
	if (row < from->all.top || row >= from->all.bottom) {
		memset(h->sums + start, 0, 8 * (size_t) h->count);
	} else {
		read_canvas(from, columns.from, row, columns.to - columns.from + 4, line);
		sum_across(h->sums + start, line, h->count, how, b);
	}
	return start;
}

/* One step of a blur, for the pixels in to->open */
static int
blur_step(Canvas *to, const Canvas *from, const Blurs *b, int level, int how)
PROMISE(
	needs(CANVAS(to) && CANVAS(from) && object(b, sizeof(Blurs)) && BLURS(*b) && (how == HALVE || how == DOUBLE))
	writes(heap; CANVAS_STATE(to))
)
{
	const Area area = to->open;
	if (no_area(area))
		return 1;
	const int across = step_at(&b->x, level, b->levels, how), down = step_at(&b->y, level, b->levels, how);
	/* Doubling makes two pixels at once, from an even column on. */
	const int left = across == DOUBLE ? area.left & ~1 : area.left, width = area.right - area.left;
	const int count = (area.right - left + 3) & ~3, skipped = area.left - left;
	const Span columns = span_read(across, b->x.radius, (Span) { left, left + count });
	const Span first = span_read(down, b->y.radius, (Span) { area.top, area.top + 1 });
	const int wide = columns.to - columns.from + 4;
	Held h = { .count = count, .rows = first.to - first.from };
	h.size = 8 * h.count * h.rows;
	for (int i = 0; i < MOST_ROWS; i++)
	COUNTS(i, MOST_ROWS, bytes(h.which, sizeof(h.which)))
		h.which[i] = INT32_MIN;
	uint32_t *line = malloc(sizeof(uint32_t) * (size_t) (wide + count));
	h.sums = malloc((size_t) h.size);
	if (!line || !h.sums) {
		free(line);
		free(h.sums);
		return 0;
	}
	for (int y = area.top; y < area.bottom; y++)
	LOOP(
		writes(y, bytes(h.which, sizeof(h.which)), whole(h.sums), whole(line), whole(to->pixels))
		keeps(y >= area.top && y <= area.bottom)
		lessens(area.bottom - y)
	)
	{
		const Span wanted = span_read(down, b->y.radius, (Span) { y, y + 1 });
		int starts[MOST_ROWS] = { 0 };
		for (int i = 0; i < h.rows; i++)
		LOOP(
			writes(i, whole(starts), bytes(h.which, sizeof(h.which)), whole(h.sums), whole(line))
			keeps(i >= 0 && i <= h.rows && STARTS(starts, &h))
			lessens(h.rows - i)
		)
			starts[i] = hold_row(&h, from, wanted.from + i, columns, line, across, &b->x);
		/* An odd row is closer to the next one. */
		if (down == DOUBLE && y & 1)
			starts[0] = starts[2];
		sum_down(line + wide, &h, starts, down, &b->y);
		memcpy(row_at(to, area.left, y, width), line + wide + skipped, sizeof(uint32_t) * (size_t) width);
	}
	free(line);
	free(h.sums);
	return 1;
}

/* The steps of a blur: what is needed of each level while the picture gets
 * smaller, and while it gets larger again */
typedef struct {
	Blurs blurs;
	Area smaller[MOST_HALVINGS + 1], larger[MOST_HALVINGS + 1];
} Steps;

static void
plan_blur(Steps *s, Area from, Area to)
PROMISE(
	needs(object(s, sizeof(Steps)) && BLURS(s->blurs))
	writes(bytes(s->smaller, sizeof(s->smaller)), bytes(s->larger, sizeof(s->larger)))
)
{
	const Blurs *b = &s->blurs;
	/* What can be visible at each level, and what the result depends on */
	Area filled[MOST_HALVINGS + 1], needed[MOST_HALVINGS + 1];
	filled[0] = from;
	needed[0] = to;
	for (int level = 0; level < b->levels; level++)
	COUNTS(level, b->levels, whole(filled), whole(needed))
	{
		filled[level + 1] = area_filled(b, level, HALVE, filled[level]);
		needed[level + 1] = area_read(b, level, DOUBLE, needed[level]);
	}
	const int most = b->levels;
	s->larger[most] = common_area(needed[most], area_filled(b, most, SUM, filled[most]));
	s->smaller[most] = common_area(filled[most], area_read(b, most, SUM, s->larger[most]));
	for (int level = most - 1; level >= 0; level--)
	LOOP(
		writes(level, bytes(s->smaller, sizeof(s->smaller)), bytes(s->larger, sizeof(s->larger)))
		keeps(level >= -1 && level < most)
		lessens(level + 1)
	)
	{
		s->smaller[level] = common_area(filled[level], area_read(b, level, HALVE, s->smaller[level + 1]));
		s->larger[level] = common_area(needed[level], area_filled(b, level, DOUBLE, s->larger[level + 1]));
	}
}

/* Put the result of a step into the place of the canvas which it reads. */
static int
blur_on(Canvas *c, Area area, const Blurs *b, int level, int how)
PROMISE(
	needs(CANVAS(c) && object(b, sizeof(Blurs)) && BLURS(*b) && (how == HALVE || how == DOUBLE))
	writes(*c, heap)
	frees(c->pixels)
	gives(CANVAS_PLACE(c) && CANVAS_MEMORY(c))
)
{
	Canvas next;
	const int ok = open_canvas(&next, area) && blur_step(&next, c, b, level, how);
	close_canvas(c);
	*c = next;
	return ok;
}

/* Blur a canvas with the pixels of a level, by making it even smaller. */
static int
blur_level(Canvas *c, const Steps *s, int level)
PROMISE(
	needs(CANVAS(c) && object(s, sizeof(Steps)) && BLURS(s->blurs) && level >= 0 && level <= s->blurs.levels)
	writes(*c, heap)
	frees(c->pixels)
	gives(CANVAS_PLACE(c) && CANVAS_MEMORY(c))
)
{
	const Blurs *b = &s->blurs;
	return (level == b->levels || (blur_on(c, s->smaller[level + 1], b, level, HALVE) && blur_level(c, s, level + 1))) &&
		blur_on(c, s->larger[level], b, level, DOUBLE);
}

int
blur_pixels(Canvas *to, const Canvas *from, double x, double y)
{
	Steps s = { .blurs = find_blurs(x, y) };
	const Blurs *b = &s.blurs;
	plan_blur(&s, from->all, to->all);
	/* The first step doesn't change `from`, and the last one ends in `to`. */
	Canvas last = *to;
	last.open = common_area(s.larger[0], to->all);
	if (no_area(last.open))
		return 1;
	if (!b->levels)
		return blur_step(&last, from, b, 0, DOUBLE);
	Canvas now;
	const int ok = open_canvas(&now, s.smaller[1]) && blur_step(&now, from, b, 0, HALVE) && blur_level(&now, &s, 1) &&
		blur_step(&last, &now, b, 0, DOUBLE);
	close_canvas(&now);
	return ok;
}

/* ---- Neighbors ---- */

/* Combine each pixel with one that comes `step` pixels later. */
static void
spread_row(uint32_t *to, int step, int count, int largest)
PROMISE(
	needs(step >= 0 && step <= MOST_LAYER && count >= 0 && count <= MOST_LAYER && PIXELS(to, step + count))
	writes(bytes(to, sizeof(uint32_t) * count))
)
{
	const uint32_t *other = to + step;
	int x = 0;
	for (; x + 4 <= count; x += 4)
	LOOP(writes(x, bytes(to, sizeof(uint32_t) * count)) keeps(x >= 0 && x <= count) lessens(count - x))
	{
		const v128_t a = wasm_v128_load(to + x), b = wasm_v128_load(other + x);
		wasm_v128_store(to + x, largest ? wasm_u8x16_max(a, b) : wasm_u8x16_min(a, b));
	}
	for (; x < count; x++)
	COUNTS(x, count, bytes(to, sizeof(uint32_t) * count))
	{
		const v128_t a = wasm_v128_load32_zero(to + x), b = wasm_v128_load32_zero(other + x);
		to[x] = (uint32_t) wasm_i32x4_extract_lane(largest ? wasm_u8x16_max(a, b) : wasm_u8x16_min(a, b), 0);
	}
}

/* Combine each row of a canvas with those up to `reach` pixels behind it, that
 * is with 2, 4, 8, ... rows, and in the end with two such groups which overlap.
 * The result is in the first one of these rows. */
static void
spread_down(Canvas *c, int wide, int reach, int largest)
PROMISE(
	needs(CANVAS(c) && wide >= 1 && wide <= MOST_LAYER && reach >= 0 && reach <= MOST_LAYER)
	writes(CANVAS_STATE(c))
)
{
	for (int done = wide, step; done < reach; done += step)
	LOOP(
		writes(done, step; CANVAS_STATE(c))
		keeps(done >= wide && done <= (reach > wide ? reach : wide))
		lessens(reach - done)
	)
	{
		step = least(done, reach - done);
		for (int at = 0; at + done + step <= c->count; at += wide)
		LOOP(writes(at; CANVAS_STATE(c)) keeps(at >= 0 && at <= MOST_LAYER) lessens(c->count - at))
			spread_row(c->pixels + at, step, wide, largest);
	}
}

/* The same for each pixel of a row, and those behind it */
static void
spread_across(uint32_t *row, int wide, int reach, int largest)
PROMISE(
	needs(wide >= 1 && wide <= MOST_LAYER && reach >= 1 && reach <= wide && PIXELS(row, wide))
	writes(bytes(row, sizeof(uint32_t) * wide))
)
{
	for (int done = 1, step; done < reach; done += step)
	LOOP(writes(done, step, whole(row)) keeps(done >= 1 && done <= reach) lessens(reach - done))
	{
		step = least(done, reach - done);
		spread_row(row, step, wide - done - step + 1, largest);
	}
}

/* Proof: inline wider_area */
int
spread_pixels(Canvas *to, const Canvas *from, int x, int y, int largest)
{
	const Area t = to->all, f = from->all;
	if (!largest && (2 * (int64_t) x >= f.right - f.left || 2 * (int64_t) y >= f.bottom - f.top))
		return 1;
	/* No pixel is further away than this. */
	x = least(most(x, 0), most(t.right, f.right) - least(t.left, f.left));
	y = least(most(y, 0), most(t.bottom, f.bottom) - least(t.top, f.top));
	Canvas all;
	if (!open_canvas(&all, wider_area(t, x, y)))
		return 0;
	move_pixels(&all, from, 0, 0);
	const int width = width_of(to), wide = width_of(&all);
	const int64_t columns = 2 * (int64_t) x + 1, rows = 2 * (int64_t) y + 1;
	if (width)
		spread_down(&all, wide, rows * wide < all.count ? (int) (rows * wide) : all.count, largest);
	/* The first rows and columns that are combined for a pixel of the result
	 * are as far away from it as possible. */
	for (int row = t.top; row < t.bottom; row++)
	EACH_ROW(row, to, whole(all.pixels))
	{
		uint32_t *pixels = row_at(&all, all.all.left, all.all.top + (row - t.top), wide);
		spread_across(pixels, wide, columns < wide ? (int) columns : wide, largest);
		memcpy(row_at(to, t.left, row, width), pixels, sizeof(uint32_t) * (size_t) width);
	}
	close_canvas(&all);
	return 1;
}

/* The place of a pixel, or of what stands for it beyond the edge, or `to` */
static inline int
edge_place(int at, int from, int to, int edge)
PROMISE(
	needs(from >= -FARTHEST && from <= FARTHEST && to >= -FARTHEST && to <= FARTHEST && at >= -(1 << 30) && at <= 1 << 30)
	writes()
	gives(returned == to || (returned >= from && returned < to))
)
{
	const int size = to - from;
	if (at >= from && at < to)
		return at;
	if (edge == EDGE_NONE || size <= 0)
		return to;
	if (edge == EDGE_WRAP)
		return (int) wrapped(at, from, size);
	if (edge == EDGE_MIRROR) {
		const int64_t place = wrapped(at, from, 2 * (int64_t) size);
		return (int) (place < to ? place : 2 * (int64_t) to - 1 - place);
	}
	return at < from ? from : to - 1;
}

/* A row of a canvas from this place on, with what is beyond the limits */
static void
read_edges(const Canvas *c, int left, int y, int count, uint32_t *to, const Weights *w)
PROMISE(
	needs(CANVAS(c) && count >= 0 && count <= MOST_LAYER && PIXELS(to, count) && object(w, sizeof(Weights)))
	needs(left >= -FARTHEST && left <= FARTHEST && y >= -FARTHEST && y <= FARTHEST)
	writes(bytes(to, sizeof(uint32_t) * count))
)
{
	const Area limits = wider_area(w->limits, 0, 0), all = c->all;
	const int row = edge_place(y, limits.top, limits.bottom, w->edge);
	if (row < all.top || row >= all.bottom || row >= limits.bottom)
		return;
	const uint32_t *pixels = row_at(c, all.left, row, width_of(c));
	for (int x = 0; x < count; x++)
	COUNTS(x, count, whole(to))
	{
		const int column = edge_place(left + x, limits.left, limits.right, w->edge);
		if (column >= all.left && column < all.right && column < limits.right)
			to[x] = pixels[column - all.left];
	}
	if (w->keep_alpha)
		make_straight(to, (size_t) count);
}

/* The sum of the pixels under a matrix, times its weights. The first one is at
 * this place among those of a canvas whose rows have `wide` pixels. */
static inline v128_t
sum_matrix(const Canvas *c, int at, int wide, const Weights *w)
PROMISE(
	needs(CANVAS(c) && c->pixels && WEIGHTS(w) && wide >= w->width && wide <= c->count && at >= 0 && at < c->count)
	writes()
)
{
	const int width = w->width, count = width * w->height, last = c->count - width;
	v128_t sum = wasm_f32x4_const_splat(0);
	/* No row of the matrix is behind the end of the canvas. */
	for (int i = 0; i + width <= count && at <= last; i += width, at += wide)
	LOOP(writes(i, at, sum) keeps(i >= 0 && i <= count && at >= 0 && at <= 2 * MOST_LAYER) lessens(count - i))
		for (int k = 0; k < width; k++)
		COUNTS(k, width, sum)
			sum = wasm_f32x4_add(sum, wasm_f32x4_mul(parts_of(c->pixels[at + k]), wasm_f32x4_splat(w->weights[i + k])));
	return sum;
}

/* Such sums for the pixels of a row. The matrix begins at `first` in `c`, and
 * the pixels themselves at `middle`. */
static void
sum_row(uint32_t *to, int count, const Canvas *c, int first, int middle, int wide, const Weights *w)
PROMISE(
	needs(CANVAS(c) && c->pixels && WEIGHTS(w) && wide >= w->width && wide <= c->count)
	needs(count >= 1 && count <= wide && first >= 0 && first <= c->count - wide && middle >= 0 && middle <= c->count - count)
	needs(PIXELS(to, count))
	writes(bytes(to, sizeof(uint32_t) * count))
)
{
	const v128_t bias = wasm_f32x4_splat(w->bias * 255), none = wasm_f32x4_const_splat(0);
	for (int x = 0; x < count; x++)
	COUNTS(x, count, whole(to))
	{
		v128_t sum = sum_matrix(c, first + x, wide, w);
		if (w->keep_alpha) {
			const float alpha = (float) (c->pixels[middle + x] >> 24);
			sum = wasm_f32x4_mul(wasm_f32x4_add(sum, bias), wasm_f32x4_const_splat(1 / 255.f));
			to[x] = solid(wasm_f32x4_replace_lane(sum, 3, alpha * (1 / 255.f)));
			continue;
		}
		/* The bias is a color which is as visible as the result. */
		v128_t alpha = wasm_f32x4_add(wasm_i32x4_shuffle(sum, sum, 3, 3, 3, 3), bias);
		alpha = between(alpha, none, wasm_f32x4_const_splat(255));
		sum = wasm_f32x4_add(sum, wasm_f32x4_mul(alpha, wasm_f32x4_splat(w->bias)));
		sum = between(sum, none, alpha);
		to[x] = pixel_of(wasm_f32x4_replace_lane(sum, 3, wasm_f32x4_extract_lane(alpha, 0)));
	}
}

int
sum_pixels(Canvas *to, const Canvas *from, const Weights *w)
{
	/* A copy with what is beyond the edges */
	const Area t = to->all;
	Canvas all;
	if (!open_canvas(&all, (Area) { t.left - w->x, t.top - w->y, t.right + w->width - 1 - w->x, t.bottom + w->height - 1 - w->y }))
		return 0;
	const int width = width_of(to), wide = width_of(&all), left = all.all.left;
	for (int y = all.all.top; y < all.all.bottom; y++)
	EACH_ROW(y, &all)
		read_edges(from, left, y, wide, row_at(&all, left, y, wide), w);
	for (int y = t.top; y < t.bottom; y++)
	EACH_ROW(y, to)
	{
		const int64_t first = row_at(&all, left, y - w->y, wide) - all.pixels, middle = row_at(&all, t.left, y, width) - all.pixels;
		sum_row(row_at(to, t.left, y, width), width, &all, (int) first, (int) middle, wide, w);
	}
	close_canvas(&all);
	return 1;
}

/* ---- Two pictures ---- */

/* (a * f + b * g) / 255 for all parts of four pixels. The result is at most
 * 255. */
static inline v128_t
join_four(v128_t a, v128_t f, v128_t b, v128_t g)
{
	const v128_t half = wasm_i16x8_const_splat(128);
	v128_t low = wasm_i16x8_add(wasm_i16x8_add(wasm_u16x8_extmul_low_u8x16(a, f), wasm_u16x8_extmul_low_u8x16(b, g)), half);
	v128_t high = wasm_i16x8_add(wasm_i16x8_add(wasm_u16x8_extmul_high_u8x16(a, f), wasm_u16x8_extmul_high_u8x16(b, g)), half);
	low = wasm_u16x8_shr(wasm_i16x8_add(low, wasm_u16x8_shr(low, 8)), 8);
	high = wasm_u16x8_shr(wasm_i16x8_add(high, wasm_u16x8_shr(high, 8)), 8);
	return wasm_u8x16_narrow_i16x8(low, high);
}

static inline v128_t
alphas_of(v128_t pixels)
{
	return wasm_i8x16_shuffle(pixels, pixels, 3, 3, 3, 3, 7, 7, 7, 7, 11, 11, 11, 11, 15, 15, 15, 15);
}

static inline v128_t
join_pixel(v128_t top, v128_t under, int how)
{
	const v128_t a = alphas_of(top), b = alphas_of(under), none = wasm_i8x16_const_splat(0);
	switch (how) {
	case JOIN_IN:
		return join_four(top, b, none, none);
	case JOIN_OUT:
		return join_four(top, wasm_v128_not(b), none, none);
	case JOIN_ATOP:
		return join_four(top, b, under, wasm_v128_not(a));
	case JOIN_XOR:
		return join_four(top, wasm_v128_not(b), under, wasm_v128_not(a));
	case JOIN_LIGHTER:
		return wasm_u8x16_add_sat(top, under);
	default:
		return join_four(top, wasm_i8x16_const_splat(-1), under, wasm_v128_not(a));
	}
}

static void
join_row(uint32_t *top, const uint32_t *under, int count, int how)
PROMISE(
	needs(count >= 0 && count <= MOST_LAYER && PIXELS(top, count) && PIXELS(under, count))
	writes(bytes(top, sizeof(uint32_t) * count))
)
{
	int x = 0;
	for (; x + 4 <= count; x += 4)
	LOOP(writes(x, whole(top)) keeps(x >= 0 && x <= count) lessens(count - x))
		wasm_v128_store(top + x, join_pixel(wasm_v128_load(top + x), wasm_v128_load(under + x), how));
	for (; x < count; x++)
	COUNTS(x, count, whole(top))
		top[x] = (uint32_t) wasm_i32x4_extract_lane(join_pixel(wasm_v128_load32_zero(top + x), wasm_v128_load32_zero(under + x), how), 0);
}

static void
join_sums(uint32_t *top, const uint32_t *under, int count, const float k[4])
PROMISE(
	needs(count >= 0 && count <= MOST_LAYER && PIXELS(top, count) && PIXELS(under, count) && object(k, sizeof(float) * 4))
	writes(bytes(top, sizeof(uint32_t) * count))
)
{
	const v128_t none = wasm_f32x4_const_splat(0), more = wasm_f32x4_splat(k[3] * 255);
	const v128_t k1 = wasm_f32x4_splat(k[0] / 255), k2 = wasm_f32x4_splat(k[1]), k3 = wasm_f32x4_splat(k[2]);
	for (int x = 0; x < count; x++)
	COUNTS(x, count, whole(top))
	{
		const v128_t a = parts_of(top[x]), b = parts_of(under[x]);
		v128_t sum = wasm_f32x4_add(wasm_f32x4_mul(a, wasm_f32x4_add(wasm_f32x4_mul(k1, b), k2)), wasm_f32x4_add(wasm_f32x4_mul(k3, b), more));
		const v128_t alpha = between(wasm_i32x4_shuffle(sum, sum, 3, 3, 3, 3), none, wasm_f32x4_const_splat(255));
		top[x] = pixel_of(between(sum, none, alpha));
	}
}

int
join_pixels(Canvas *to, const Canvas *top, const Canvas *under, int how, const float k[4])
{
	const int count = width_of(to);
	uint32_t *row = malloc(sizeof(uint32_t) * (size_t) most(count, 1));
	if (!row)
		return 0;
	for (int y = to->all.top; y < to->all.bottom; y++)
	EACH_ROW(y, to, whole(row))
	{
		uint32_t *pixels = row_at(to, to->all.left, y, count);
		read_canvas(top, to->all.left, y, count, pixels);
		read_canvas(under, to->all.left, y, count, row);
		if (how == JOIN_SUM)
			join_sums(pixels, row, count, k);
		else
			join_row(pixels, row, count, how);
	}
	free(row);
	return 1;
}

/* An integer close to v, also for numbers which are too large */
static inline int
near(double v)
PROMISE(writes() gives(returned >= -FAR && returned <= FAR))
{
	return v > -FAR ? v < FAR ? (int) round(v) : FAR : -FAR;
}

/* A part of a pixel from 0 to 1, without alpha multiplied into it, or alpha */
static inline double
part_at(uint32_t pixel, int part)
{
	const uint32_t alpha = pixel >> 24;
	if (part < 0 || part > 2)
		return alpha / 255.;
	return alpha ? (pixel >> 8 * (2 - part) & 255) / (double) alpha : 0;
}

/* Replace each pixel of a map by the one from the place that it stands for. The
 * first one is at (left, y). */
static void
shift_row(uint32_t *row, int count, const Canvas *from, int left, int y, Point far, const int parts[2])
PROMISE(
	needs(count >= 0 && count <= MOST_LAYER && PIXELS(row, count) && CANVAS(from) && object(parts, sizeof(int) * 2))
	needs(left >= -FARTHEST && left <= FARTHEST && y >= -FARTHEST && y <= FARTHEST)
	writes(bytes(row, sizeof(uint32_t) * count))
)
{
	const Area a = from->all;
	const uint32_t width = (uint32_t) width_of(from), all = (uint32_t) from->count;
	for (int i = 0; i < count; i++)
	COUNTS(i, count, whole(row))
	{
		const uint32_t p = row[i];
		const int x = left + i + near(far.x * (part_at(p, parts[0]) - 0.5));
		const uint32_t column = (uint32_t) (x - a.left), line = (uint32_t) (y + near(far.y * (part_at(p, parts[1]) - 0.5)) - a.top);
		/* A place on the left or above is far behind the last pixel here. */
		const uint64_t at = (uint64_t) line * width + column;
		row[i] = column < width && at < all ? from->pixels[at] : 0;
	}
}

void
shift_pixels(Canvas *to, const Canvas *from, const Canvas *map, double x, double y, const int parts[2])
{
	const int left = to->all.left, count = width_of(to);
	for (int row = to->all.top; row < to->all.bottom; row++)
	EACH_ROW(row, to)
	{
		uint32_t *pixels = row_at(to, left, row, count);
		read_canvas(map, left, row, count, pixels);
		shift_row(pixels, count, from, left, row, (Point) { x, y }, parts);
	}
}

/* ---- Noise ---- */

/* The random numbers of the specification */
enum { NOISE_SIZE = 256, NOISE_START = 4096, MOST_OCTAVES = 24 };

typedef struct {
	uint8_t order[NOISE_SIZE];
	/* A direction for each of the four parts of a color: first all x */
	float slopes[NOISE_SIZE][8];
} Lattice;

#define SEED(s) ((s) >= 1 && (s) <= INT32_MAX)

static int64_t
next_random(int64_t *seed)
PROMISE(
	needs(object(seed, sizeof(int64_t)) && SEED(*seed))
	writes(*seed)
	gives(SEED(*seed) && returned == *seed)
)
{
	*seed = 16807 * (*seed % 127773) - 2836 * (*seed / 127773);
	if (*seed <= 0)
		*seed += INT32_MAX;
	return *seed;
}

static void
make_lattice(Lattice *l, int64_t seed)
PROMISE(needs(object(l, sizeof(Lattice))) writes(*l))
{
	if (seed <= 0)
		seed = -(seed % (INT32_MAX - 1)) + 1;
	if (seed > INT32_MAX - 1)
		seed = INT32_MAX - 1;
	for (int part = 0; part < 4; part++)
	LOOP(writes(part, seed, *l) keeps(part >= 0 && part <= 4 && SEED(seed)) lessens(4 - part))
	{
		for (int i = 0; i < NOISE_SIZE; i++)
		LOOP(writes(i, seed, *l) keeps(i >= 0 && i <= NOISE_SIZE && SEED(seed)) lessens(NOISE_SIZE - i))
		{
			const double x = (double) (next_random(&seed) % (2 * NOISE_SIZE) - NOISE_SIZE) / NOISE_SIZE;
			const double y = (double) (next_random(&seed) % (2 * NOISE_SIZE) - NOISE_SIZE) / NOISE_SIZE;
			const double length = sqrt(x * x + y * y);
			l->slopes[i][part] = (float) (length > 0 ? x / length : 0);
			l->slopes[i][part + 4] = (float) (length > 0 ? y / length : 0);
		}
	}
	for (int i = 0; i < NOISE_SIZE; i++)
	COUNTS(i, NOISE_SIZE, *l)
		l->order[i] = (uint8_t) i;
	for (int i = NOISE_SIZE - 1; i > 0; i--)
	LOOP(writes(i, seed, *l) keeps(i >= 0 && i < NOISE_SIZE && SEED(seed)) lessens(i))
	{
		const int other = (int) (next_random(&seed) % NOISE_SIZE);
		const uint8_t old = l->order[i];
		l->order[i] = l->order[other];
		l->order[other] = old;
	}
}

/* How often a pattern repeats in one direction, at one octave. A cell at or
 * behind `last` is the same as the one which is `count` cells before. */
typedef struct {
	double count, last;
} Stitch;

/* No cell is further away than this, and no pattern repeats after more cells.
 * So the numbers of all cells are integers with 64 bits. */
#define MOST_NOISE 1e15

/* A place in the pattern: the cells next to it, and how far it is from the
 * first one */
typedef struct {
	uint8_t cells[2];
	float rest;
} Cell;

static Cell
find_cell(double at, const Stitch *stitch)
PROMISE(needs(object(stitch, sizeof(Stitch))) writes())
{
	const double place = at + NOISE_START;
	if (!(fabs(place) < MOST_NOISE))
		return (Cell) { { 0, 0 }, 0 };
	const double cell = trunc(place);
	double first = cell, second = cell + 1;
	if (stitch->count > 0) {
		first -= first >= stitch->last ? stitch->count : 0;
		second -= second >= stitch->last ? stitch->count : 0;
	}
	return (Cell) { { (uint8_t) (int64_t) first, (uint8_t) (int64_t) second }, (float) (place - cell) };
}

/* A frequency close to this one with which the pattern repeats after `size` */
static double
stitched(double frequency, double size)
{
	if (!(frequency > 0 && size > 0))
		return frequency;
	const double low = floor(size * frequency) / size, high = ceil(size * frequency) / size;
	return frequency / low < high / frequency ? low : high;
}

static inline v128_t
corner(const Lattice *l, uint8_t column, uint8_t row, float x, float y)
{
	const float *slopes = l->slopes[l->order[(uint8_t) (column + row)]];
	return wasm_f32x4_add(wasm_f32x4_mul(wasm_v128_load(slopes), wasm_f32x4_splat(x)), wasm_f32x4_mul(wasm_v128_load(slopes + 4), wasm_f32x4_splat(y)));
}

static inline v128_t
mixed(v128_t a, v128_t b, float t)
{
	return wasm_f32x4_add(a, wasm_f32x4_mul(wasm_f32x4_sub(b, a), wasm_f32x4_splat(t)));
}

static inline float
smooth(float t)
{
	return t * t * (3 - 2 * t);
}

static v128_t
noise_at(const Lattice *l, const Cell *x, const Cell *y)
PROMISE(needs(object(l, sizeof(Lattice)) && object(x, sizeof(Cell)) && object(y, sizeof(Cell))) writes())
{
	const uint8_t left = l->order[x->cells[0]], right = l->order[x->cells[1]];
	const float u = x->rest, v = y->rest;
	const v128_t top = mixed(corner(l, left, y->cells[0], u, v), corner(l, right, y->cells[0], u - 1, v), smooth(u));
	const v128_t bottom = mixed(corner(l, left, y->cells[1], u, v - 1), corner(l, right, y->cells[1], u - 1, v - 1), smooth(u));
	return mixed(top, bottom, smooth(v));
}

/* How a pattern repeats in one direction, which starts at `start` and changes
 * `frequency` times per pixel. It repeats after so many pixels as there are
 * between two places. */
static void
find_stitches(Stitch stitches[MOST_OCTAVES], double *frequency, double start, int from, int to)
PROMISE(
	needs(object(stitches, sizeof(Stitch) * MOST_OCTAVES) && object(frequency, sizeof(double)))
	writes(bytes(stitches, sizeof(Stitch) * MOST_OCTAVES), *frequency)
)
{
	const double size = (double) to - from;
	*frequency = stitched(*frequency, size);
	Stitch s = { floor(size * *frequency + 0.5), 0 };
	s.last = trunc((from - start) * *frequency + NOISE_START + s.count);
	for (int i = 0; i < MOST_OCTAVES; i++)
	COUNTS(i, MOST_OCTAVES, s, bytes(stitches, sizeof(Stitch) * MOST_OCTAVES))
	{
		stitches[i] = s.count < MOST_NOISE ? s : (Stitch) { 0 };
		s = (Stitch) { 2 * s.count, 2 * s.last - NOISE_START };
	}
}

/* What is the same for all pixels of a row */
typedef struct {
	Lattice lattice;
	int octaves;
	Stitch columns[MOST_OCTAVES];
	Cell row[MOST_OCTAVES];
} Pattern;

static inline uint32_t
noise_pixel(const Pattern *p, double at, int fractal)
PROMISE(needs(object(p, sizeof(Pattern)) && p->octaves <= MOST_OCTAVES) writes())
{
	v128_t sum = wasm_f32x4_const_splat(0);
	for (int i = 0; i < p->octaves; i++)
	LOOP(writes(i, sum) keeps(i >= 0 && i <= MOST_OCTAVES) lessens(MOST_OCTAVES - i))
	{
		const Cell column = find_cell(at * (1 << i), &p->columns[i]);
		const v128_t value = noise_at(&p->lattice, &column, &p->row[i]);
		sum = wasm_f32x4_add(sum, wasm_f32x4_mul(fractal ? value : wasm_f32x4_abs(value), wasm_f32x4_splat(1.f / (float) (1 << i))));
	}
	if (fractal)
		sum = wasm_f32x4_mul(wasm_f32x4_add(sum, wasm_f32x4_const_splat(1)), wasm_f32x4_const_splat(0.5f));
	return solid(wasm_i32x4_shuffle(sum, sum, 2, 1, 0, 3));
}

void
make_noise(Canvas *to, const Noise *n)
{
	Pattern p = { .octaves = least(n->octaves, MOST_OCTAVES) };
	Stitch rows[MOST_OCTAVES] = { 0 };
	double across = n->across, down = n->down;
	make_lattice(&p.lattice, n->seed);
	if (n->stitched && !no_area(n->tile)) {
		find_stitches(p.columns, &across, n->left, n->tile.left, n->tile.right);
		find_stitches(rows, &down, n->top, n->tile.top, n->tile.bottom);
	}
	const int left = to->all.left, count = width_of(to);
	for (int y = to->all.top; y < to->all.bottom; y++)
	EACH_ROW(y, to, bytes(p.row, sizeof(p.row)))
	{
		for (int i = 0; i < p.octaves; i++)
		LOOP(writes(i, bytes(p.row, sizeof(p.row))) keeps(i >= 0 && i <= MOST_OCTAVES) lessens(MOST_OCTAVES - i))
			p.row[i] = find_cell((y - n->top) * down * (1 << i), &rows[i]);
		uint32_t *pixels = row_at(to, left, y, count);
		for (int x = 0; x < count; x++)
		COUNTS(x, count, whole(to->pixels))
			pixels[x] = noise_pixel(&p, (left + x - n->left) * across, n->fractal);
	}
}

/* ---- Light ---- */

/* The heights of a surface in the three rows around a pixel. A row stays at its
 * place among them until another one needs this place. */
typedef struct {
	float *heights;
	int wide;                   /* the pixels of a row */
	int which[3];               /* the rows at these places */
	/* Where the rows above, at and below the pixel begin, or -1 if they are
	 * beyond the limits */
	int rows[3];
} Surface;

#define SURFACE(s) (object(s, sizeof(Surface)) && (s)->wide >= 1 && (s)->wide <= MOST_LAYER + 2 && \
	object((s)->heights, sizeof(float) * 3 * (s)->wide))
#define AROUND(s) (HEIGHTS(s, 0) && HEIGHTS(s, 1) && HEIGHTS(s, 2))
#define HEIGHTS(s, i) ((s)->rows[i] >= -1 && (s)->rows[i] <= 2 * (s)->wide)

/* Make sure that the heights of a row are there. Returns where they begin, or
 * -1. `line` has room for its pixels. */
static int
hold_heights(Surface *s, const Canvas *from, int left, int row, Area limits, uint32_t *line)
PROMISE(
	needs(SURFACE(s) && CANVAS(from) && PIXELS(line, s->wide))
	needs(left >= -FARTHEST && left <= FARTHEST && row >= -FARTHEST - 1 && row <= FARTHEST + 1)
	writes(bytes(s->which, sizeof(s->which)), whole(s->heights), whole(line))
	gives(returned >= -1 && returned <= 2 * s->wide && (returned >= 0 || row < limits.top || row >= limits.bottom))
)
{
	if (row < limits.top || row >= limits.bottom)
		return -1;
	const int place = (int) wrapped(row, 0, 3), start = place * s->wide;
	if (s->which[place] == row)
		return start;
	s->which[place] = row;
	read_canvas(from, left, row, s->wide, line);
	float *heights = s->heights + start;
	for (int x = 0; x < s->wide; x++)
	COUNTS(x, s->wide, whole(s->heights))
		heights[x] = (float) (line[x] >> 24) * (1 / 255.f);
	return start;
}

/* How much the surface rises from the pixel before this one to the one behind
 * it, in the same row or in the same column. This also considers the rows or
 * columns next to it. A pixel beyond the edge doesn't count. */
static inline float
slope_across(const Surface *s, int x)
PROMISE(needs(SURFACE(s) && AROUND(s) && x >= 0 && x < s->wide) writes())
{
	const int before = x > 0 ? x - 1 : x, after = x + 1 < s->wide ? x + 1 : x;
	float sum = 0, weights = 0;
	for (int i = 0; i < 3; i++)
	COUNTS(i, 3, sum, weights)
	{
		if (s->rows[i] < 0)
			continue;
		const float *row = s->heights + s->rows[i];
		const float weight = i == 1 ? 2 : 1;
		sum += after > before ? weight * (row[after] - row[before]) * 2 / (float) (after - before) : 0;
		weights += weight;
	}
	return sum / weights;
}

static inline float
slope_down(const Surface *s, int x)
PROMISE(needs(SURFACE(s) && AROUND(s) && s->rows[1] >= 0 && x >= 0 && x < s->wide) writes())
{
	const int above = s->rows[0] >= 0, below = s->rows[2] >= 0;
	const float *before = s->heights + s->rows[above ? 0 : 1], *after = s->heights + s->rows[below ? 2 : 1];
	const float distance = (float) (above + below);
	float sum = 0, weights = 0;
	for (int i = x > 0 ? -1 : 0; i <= 1 && x + i < s->wide; i++)
	LOOP(writes(i, sum, weights) keeps(i >= -1 && i <= 2 && x + i >= 0) lessens(2 - i))
	{
		const float weight = i ? 1 : 2;
		sum += distance > 0 ? weight * (after[x + i] - before[x + i]) * 2 / distance : 0;
		weights += weight;
	}
	return sum / weights;
}

static inline float
turned_to(const float a[3], const float b[3])
{
	return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

/* Returns the old length. */
static inline float
shorten(float v[3])
{
	const float length = sqrtf(turned_to(v, v));
	for (int i = 0; i < 3; i++)
	COUNTS(i, 3, bytes(v, sizeof(float) * 3))
		v[i] = length > 0 ? v[i] / length : 0;
	return length;
}

/* The light which comes back from a place with this normal */
static uint32_t
light_at(const Light *l, float x, float y, float height, float normal[3])
PROMISE(
	needs(object(l, sizeof(Light)) && object(normal, sizeof(float) * 3))
	writes(whole(normal))
)
{
	float towards[3] = { l->place[0], l->place[1], l->place[2] }, share = 1;
	if (l->kind != LIGHT_DISTANT) {
		towards[0] -= x;
		towards[1] -= y;
		towards[2] -= height;
		const float distance = shorten(towards);
		if (l->kind == LIGHT_SPOT) {
			const float cosine = -turned_to(towards, l->direction);
			share = cosine > 0 ? powf(cosine, l->focus) : 0;
			if (l->cone > -2) {
				/* The edge is as wide as a pixel, over which the cosine changes by
				 * this much. */
				const float across = (l->direction[0] + cosine * towards[0]) / distance / (float) l->scale[0];
				const float down = (l->direction[1] + cosine * towards[1]) / distance / (float) l->scale[1];
				const float part = (cosine - l->cone) / sqrtf(across * across + down * down) + 0.5f;
				share *= part > 0 ? part < 1 ? part : 1 : 0;
			}
		}
	}
	shorten(normal);
	float strength;
	if (l->shiny) {
		/* The direction in the middle between those of the light and the eye */
		towards[2] += 1;
		shorten(towards);
		strength = powf(fmaxf(turned_to(normal, towards), 0), l->exponent) * share * l->strength;
	} else {
		strength = turned_to(normal, towards) * share * l->strength;
	}
	v128_t color = wasm_f32x4_mul(wasm_f32x4_make(l->color[0], l->color[1], l->color[2], 0), wasm_f32x4_splat(strength * 255));
	color = between(color, wasm_f32x4_const_splat(0), wasm_f32x4_const_splat(255));
	float alpha = 255;
	if (l->shiny)
		alpha = fmaxf(fmaxf(wasm_f32x4_extract_lane(color, 0), wasm_f32x4_extract_lane(color, 1)), wasm_f32x4_extract_lane(color, 2));
	return pixel_of(wasm_f32x4_replace_lane(color, 3, alpha));
}

/* The light from a row of pixels, which begins at `first` in the rows of the
 * surface and at (left, y) in the picture */
static void
light_row(uint32_t *to, int count, const Light *l, const Surface *s, int first, int left, int y)
PROMISE(
	needs(object(l, sizeof(Light)) && SURFACE(s) && AROUND(s) && s->rows[1] >= 0)
	needs(first >= 0 && count >= 1 && count <= s->wide - first && PIXELS(to, count))
	needs(left >= -FARTHEST && left <= FARTHEST)
	writes(bytes(to, sizeof(uint32_t) * count))
)
{
	const float *heights = s->heights + s->rows[1] + first;
	const float down = (float) ((y - l->origin[1]) / l->scale[1]);
	for (int x = 0; x < count; x++)
	COUNTS(x, count, whole(to))
	{
		float normal[3] = {
			-l->height * (float) l->scale[0] * slope_across(s, first + x),
			-l->height * (float) l->scale[1] * slope_down(s, first + x), 1,
		};
		const float across = (float) ((left + x - l->origin[0]) / l->scale[0]);
		to[x] = light_at(l, across, down, heights[x] * l->height, normal);
	}
}

int
light_pixels(Canvas *to, const Canvas *from, const Light *l)
{
	const Area limits = wider_area(l->limits, 0, 0), area = common_area(to->all, limits);
	if (no_area(area))
		return 1;
	/* The pixels around these are needed too, but not beyond the limits. */
	const int left = most(area.left - 1, limits.left), right = least(area.right + 1, limits.right);
	const int width = area.right - area.left;
	Surface s = { .wide = right - left, .which = { INT32_MIN, INT32_MIN, INT32_MIN } };
	uint32_t *line = malloc(sizeof(uint32_t) * (size_t) s.wide);
	s.heights = malloc(sizeof(float) * 3 * (size_t) s.wide);
	if (!line || !s.heights) {
		free(line);
		free(s.heights);
		return 0;
	}
	for (int y = area.top; y < area.bottom; y++)
	LOOP(
		writes(y, s.which, s.rows, whole(s.heights), whole(line), whole(to->pixels))
		keeps(y >= area.top && y <= area.bottom)
		lessens(area.bottom - y)
	)
	{
		s.rows[0] = hold_heights(&s, from, left, y - 1, limits, line);
		s.rows[1] = hold_heights(&s, from, left, y, limits, line);
		s.rows[2] = hold_heights(&s, from, left, y + 1, limits, line);
		light_row(row_at(to, area.left, y, width), width, l, &s, area.left - left, area.left, y);
	}
	free(line);
	free(s.heights);
	return 1;
}
