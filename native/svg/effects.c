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

/* Copy pixels of one row from this place on. */
static void
read_row(const Canvas *c, int left, int y, int count, uint32_t *to)
{
	const int first = most(left, c->all.left), last = least(left + count, c->all.right);
	if (y < c->all.top || y >= c->all.bottom || first >= last) {
		memset(to, 0, sizeof(uint32_t) * (size_t) count);
		return;
	}
	const int before = first - left, copied = last - first;
	memset(to, 0, sizeof(uint32_t) * (size_t) before);
	memcpy(to + before, pixel_at(c, first, y), sizeof(uint32_t) * (size_t) copied);
	memset(to + before + copied, 0, sizeof(uint32_t) * (size_t) (count - before - copied));
}

/* ---- Pixels one by one ---- */

void
move_pixels(Canvas *to, const Canvas *from, int x, int y)
{
	for (int row = to->all.top; row < to->all.bottom; row++)
		read_row(from, to->all.left - x, row - y, width_of(to), pixel_at(to, to->all.left, row));
}

/* Where something is in the first one of many repetitions */
static inline int
wrapped(int at, int from, int size)
{
	const int rest = (at - from) % size;
	return from + (rest < 0 ? rest + size : rest);
}

void
tile_pixels(Canvas *to, const Canvas *from, Area cell)
{
	if (no_area(cell))
		return;
	const int count = width_of(to), width = cell.right - cell.left;
	for (int y = to->all.top; y < to->all.bottom; y++) {
		const int row = wrapped(y, cell.top, cell.bottom - cell.top);
		if (row < from->all.top || row >= from->all.bottom)
			continue;
		uint32_t *pixels = pixel_at(to, to->all.left, y);
		int column = wrapped(to->all.left, cell.left, width);
		for (int x = 0; x < count; x++) {
			if (column >= from->all.left && column < from->all.right)
				pixels[x] = *pixel_at(from, column, row);
			column = column + 1 < cell.right ? column + 1 : cell.left;
		}
	}
}

void
fill_pixels(Canvas *to, uint32_t color)
{
	const size_t count = (size_t) width_of(to) * (size_t) (to->all.bottom - to->all.top);
	for (size_t i = 0; i < count; i++)
		to->pixels[i] = color;
}

void
darken_pixels(Canvas *to, const Canvas *from)
{
	move_pixels(to, from, 0, 0);
	const size_t count = (size_t) width_of(to) * (size_t) (to->all.bottom - to->all.top);
	for (size_t i = 0; i < count; i++)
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
{
	/* The matrix begins with red, and a pixel with blue. */
	v128_t columns[5];
	for (int i = 0; i < 5; i++)
		columns[i] = wasm_f32x4_make(m[i + 10], m[i + 5], m[i], m[i + 15]);
	const uint32_t none = solid(columns[4]);
	uint32_t last = 0, result = none;
	for (int x = 0; x < count; x++) {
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

void
mix_pixels(Canvas *to, const Canvas *from, const float m[20])
{
	const int count = width_of(to);
	/* The color of a shadow only depends on alpha. */
	int plain = 1;
	for (int i = 0; i < 20; i++)
		plain &= i % 5 > 2 || m[i] == 0;
	uint32_t table[256];
	if (plain) {
		for (uint32_t i = 0; i < 256; i++)
			table[i] = i << 24;
		mix_row(table, 256, m);
	}
	move_pixels(to, from, 0, 0);
	for (int y = to->all.top; y < to->all.bottom; y++) {
		uint32_t *row = pixel_at(to, to->all.left, y);
		if (plain)
			for (int x = 0; x < count; x++)
				row[x] = table[row[x] >> 24];
		else
			mix_row(row, count, m);
	}
}

static void
map_row(uint32_t *row, int count, const float tables[4][256])
{
	uint32_t last = 0, result = 0;
	int known = 0;
	for (int x = 0; x < count; x++) {
		const uint32_t pixel = row[x], alpha = pixel >> 24;
		if (pixel != last || !known) {
			uint32_t parts[3];
			for (int i = 0; i < 3; i++)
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
		map_row(pixel_at(to, to->all.left, y), width_of(to), tables);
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

static Blur
find_blur(double deviation)
{
	Blur b = { 0 };
	if (!(deviation > 0))
		return b;
	deviation = fmin(deviation, DEVIATION_LIMIT);
	double variance = deviation * deviation;
	while (variance > 4 && b.halvings < MOST_HALVINGS) {
		variance = (variance - 1.5) / 4;
		b.halvings++;
	}
	b.radius = limited(ceil(3 * sqrt(variance)), MOST_RADIUS);
	b.radius += !b.radius;
	double exact[MOST_RADIUS + 1], total = 0;
	for (int i = 0; i <= b.radius; i++) {
		exact[i] = exp(-i * i / (2 * variance));
		total += i ? 2 * exact[i] : exact[i];
	}
	int rest = 32768;
	for (int i = 1; i <= b.radius; i++) {
		b.weights[i] = (int16_t) limited(exact[i] / total * 32768 + 0.5, INT16_MAX);
		rest -= 2 * b.weights[i];
	}
	b.weights[0] = (int16_t) most(0, least(rest, INT16_MAX));
	return b;
}

typedef struct {
	int from, to;               /* `to` is behind the last one. */
} Span;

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

static Blurs
find_blurs(double x, double y)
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
{
	const Span x = span_read(step_at(&b->x, level, b->levels, how), b->x.radius, (Span) { a.left, a.right });
	const Span y = span_read(step_at(&b->y, level, b->levels, how), b->y.radius, (Span) { a.top, a.bottom });
	return (Area) { x.from, y.from, x.to, y.to };
}

static Area
area_filled(const Blurs *b, int level, int how, Area a)
{
	const Span x = span_filled(step_at(&b->x, level, b->levels, how), b->x.radius, (Span) { a.left, a.right });
	const Span y = span_filled(step_at(&b->y, level, b->levels, how), b->y.radius, (Span) { a.top, a.bottom });
	return (Area) { x.from, y.from, x.to, y.to };
}

Area
blur_reads(Area a, double x, double y)
{
	const Blurs b = find_blurs(x, y);
	for (int level = 0; level <= b.levels; level++)
		a = area_read(&b, level, DOUBLE, a);
	for (int level = b.levels - 1; level >= 0; level--)
		a = area_read(&b, level, HALVE, a);
	return a;
}

Area
blur_fills(Area a, double x, double y)
{
	const Blurs b = find_blurs(x, y);
	for (int level = 0; level <= b.levels; level++)
		a = area_filled(&b, level, HALVE, a);
	for (int level = b.levels - 1; level >= 0; level--)
		a = area_filled(&b, level, DOUBLE, a);
	return a;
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

/* The first direction, for two pixels at a time. `from` begins with the first
 * one that is read. */
static void
sum_across(uint16_t *to, const uint32_t *from, int count, int how, const Blur *b)
{
	if (how == KEEP) {
		for (int x = 0; x < count; x += 2)
			wasm_v128_store(to + 4 * x, wasm_i16x8_shl(two_pixels(from + x), MORE_BITS));
	} else if (how == HALVE) {
		for (int x = 0; x < count; x += 2) {
			const uint32_t *p = from + 2 * x;
			const v128_t left = wasm_v128_load(p), right = wasm_v128_load(p + 2);
			const v128_t ab = wasm_i32x4_shuffle(left, left, 0, 2, 1, 3), cd = wasm_i32x4_shuffle(right, right, 0, 2, 1, 3);
			const v128_t outer = wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(ab), wasm_u16x8_extend_high_u8x16(cd));
			const v128_t inner = wasm_i16x8_add(wasm_u16x8_extend_high_u8x16(ab), wasm_u16x8_extend_low_u8x16(cd));
			wasm_v128_store(to + 4 * x, wasm_i16x8_shl(wasm_i16x8_add(outer, three_times(inner)), MORE_BITS - 3));
		}
	} else if (how == DOUBLE) {
		for (int x = 0; x < count; x += 2) {
			/* This pixel becomes two. Each also gets a part of the one next to it. */
			const uint32_t *p = from + x / 2;
			const v128_t three = wasm_v128_load(p);
			const v128_t middle = wasm_i32x4_shuffle(three, three, 1, 1, 0, 2);
			const v128_t sum = wasm_i16x8_add(three_times(wasm_u16x8_extend_low_u8x16(middle)), wasm_u16x8_extend_high_u8x16(middle));
			wasm_v128_store(to + 4 * x, wasm_i16x8_shl(sum, MORE_BITS - 2));
		}
	} else {
		const int radius = b->radius;
		v128_t weights[MOST_RADIUS + 1];
		for (int i = 0; i <= MOST_RADIUS; i++)
			weights[i] = wasm_i16x8_splat(b->weights[i]);
		for (int x = 0; x < count; x += 2) {
			const uint32_t *p = from + x + radius;
			v128_t sum = wasm_i16x8_q15mulr_sat(wasm_i16x8_shl(two_pixels(p), MORE_BITS), weights[0]);
			for (int i = 1; i <= radius; i++) {
				const v128_t pair = wasm_i16x8_add(two_pixels(p - i), two_pixels(p + i));
				sum = wasm_i16x8_add(sum, wasm_i16x8_q15mulr_sat(wasm_i16x8_shl(pair, MORE_BITS), weights[i]));
			}
			wasm_v128_store(to + 4 * x, sum);
		}
	}
}

/* The other direction, for four pixels at a time. The sums of the rows that it
 * needs are in `rows`. */
static void
sum_down(uint32_t *to, uint16_t *const *rows, int count, int how, const Blur *b)
{
	if (how == KEEP) {
		const v128_t half = wasm_i16x8_const_splat(1 << (MORE_BITS - 1));
		for (int x = 0; x < count; x += 4) {
			v128_t sum[2];
			for (int k = 0; k < 2; k++)
				sum[k] = wasm_u16x8_shr(wasm_i16x8_add(wasm_v128_load(rows[0] + 4 * x + 8 * k), half), MORE_BITS);
			wasm_v128_store(to + x, wasm_u8x16_narrow_i16x8(sum[0], sum[1]));
		}
	} else if (how == HALVE) {
		const v128_t half = wasm_i16x8_const_splat(1 << (MORE_BITS + 2));
		for (int x = 0; x < count; x += 4) {
			v128_t sum[2];
			for (int k = 0; k < 2; k++) {
				const int at = 4 * x + 8 * k;
				const v128_t outer = wasm_i16x8_add(wasm_v128_load(rows[0] + at), wasm_v128_load(rows[3] + at));
				const v128_t inner = wasm_i16x8_add(wasm_v128_load(rows[1] + at), wasm_v128_load(rows[2] + at));
				sum[k] = wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_add(outer, three_times(inner)), half), MORE_BITS + 3);
			}
			wasm_v128_store(to + x, wasm_u8x16_narrow_i16x8(sum[0], sum[1]));
		}
	} else if (how == DOUBLE) {
		const v128_t half = wasm_i16x8_const_splat(1 << (MORE_BITS + 1));
		for (int x = 0; x < count; x += 4) {
			v128_t sum[2];
			for (int k = 0; k < 2; k++) {
				const int at = 4 * x + 8 * k;
				const v128_t both = wasm_i16x8_add(three_times(wasm_v128_load(rows[1] + at)), wasm_v128_load(rows[0] + at));
				sum[k] = wasm_u16x8_shr(wasm_i16x8_add(both, half), MORE_BITS + 2);
			}
			wasm_v128_store(to + x, wasm_u8x16_narrow_i16x8(sum[0], sum[1]));
		}
	} else {
		const v128_t half = wasm_i16x8_const_splat(1 << (MORE_BITS - 1));
		const int radius = b->radius;
		v128_t weights[MOST_RADIUS + 1];
		for (int i = 0; i <= MOST_RADIUS; i++)
			weights[i] = wasm_i16x8_splat(b->weights[i]);
		for (int x = 0; x < count; x += 4) {
			v128_t sum[2];
			for (int k = 0; k < 2; k++) {
				const int at = 4 * x + 8 * k;
				sum[k] = wasm_i16x8_q15mulr_sat(wasm_v128_load(rows[radius] + at), weights[0]);
				for (int i = 1; i <= radius; i++) {
					const v128_t pair = wasm_i16x8_add(wasm_v128_load(rows[radius - i] + at), wasm_v128_load(rows[radius + i] + at));
					sum[k] = wasm_i16x8_add(sum[k], wasm_i16x8_q15mulr_sat(pair, weights[i]));
				}
				sum[k] = wasm_u16x8_shr(wasm_i16x8_add(sum[k], half), MORE_BITS);
			}
			wasm_v128_store(to + x, wasm_u8x16_narrow_i16x8(sum[0], sum[1]));
		}
	}
}

enum { MOST_ROWS = 2 * MOST_RADIUS + 1 };

/* One step of a blur, for the pixels in to->open */
static int
blur_step(Canvas *to, const Canvas *from, const Blurs *b, int level, int how)
{
	const Area area = to->open;
	const int across = step_at(&b->x, level, b->levels, how), down = step_at(&b->y, level, b->levels, how);
	/* Doubling makes two pixels at once, from an even column on. */
	const int left = across == DOUBLE ? area.left & ~1 : area.left;
	const int count = (area.right - left + 3) & ~3, skipped = area.left - left;
	const Span columns = span_read(across, b->x.radius, (Span) { left, left + count });
	const Span first = span_read(down, b->y.radius, (Span) { area.top, area.top + 1 });
	const int held = first.to - first.from;
	uint32_t *line = malloc(sizeof(uint32_t) * (size_t) (columns.to - columns.from + 4 + count));
	uint16_t *sums = malloc(sizeof(uint16_t) * 4 * (size_t) count * (size_t) held);
	int which[MOST_ROWS], ok = line && sums;
	for (int i = 0; i < MOST_ROWS; i++)
		which[i] = INT32_MIN;
	uint32_t *result = line + (columns.to - columns.from + 4);
	for (int y = area.top; ok && y < area.bottom; y++) {
		const Span wanted = span_read(down, b->y.radius, (Span) { y, y + 1 });
		uint16_t *rows[MOST_ROWS];
		for (int i = 0; i < held; i++) {
			const int row = wanted.from + i, place = wrapped(row, 0, held);
			rows[i] = sums + 4 * (size_t) count * (size_t) place;
			if (which[place] == row)
				continue;
			which[place] = row;
			if (row < from->all.top || row >= from->all.bottom) {
				memset(rows[i], 0, sizeof(uint16_t) * 4 * (size_t) count);
				continue;
			}
			read_row(from, columns.from, row, columns.to - columns.from + 4, line);
			sum_across(rows[i], line, count, across, &b->x);
		}
		/* An odd row is closer to the next one. */
		if (down == DOUBLE && y & 1)
			rows[0] = rows[2];
		sum_down(result, rows, count, down, &b->y);
		memcpy(pixel_at(to, area.left, y), result + skipped, sizeof(uint32_t) * (size_t) (area.right - area.left));
	}
	free(line);
	free(sums);
	return ok;
}

int
blur_pixels(Canvas *to, const Canvas *from, double x, double y)
{
	const Blurs b = find_blurs(x, y);
	/* What can be visible at each level, what is needed, and what is computed
	 * while the picture gets smaller and larger */
	Area filled[MOST_HALVINGS + 1], needed[MOST_HALVINGS + 1], smaller[MOST_HALVINGS + 1], larger[MOST_HALVINGS + 1];
	filled[0] = from->all;
	needed[0] = to->all;
	for (int level = 0; level < b.levels; level++) {
		filled[level + 1] = area_filled(&b, level, HALVE, filled[level]);
		needed[level + 1] = area_read(&b, level, DOUBLE, needed[level]);
	}
	const Area last = common_area(needed[b.levels], area_filled(&b, b.levels, SUM, filled[b.levels]));
	smaller[b.levels] = common_area(filled[b.levels], area_read(&b, b.levels, SUM, last));
	larger[b.levels] = last;
	for (int level = b.levels - 1; level >= 0; level--) {
		smaller[level] = common_area(filled[level], area_read(&b, level, HALVE, smaller[level + 1]));
		larger[level] = common_area(needed[level], area_filled(&b, level, DOUBLE, larger[level + 1]));
	}
	Canvas now = { 0 }, next;
	int ok = 1;
	for (int step = 0; ok && step <= 2 * b.levels; step++) {
		const int down = step < b.levels, level = down ? step : 2 * b.levels - step;
		const Area area = down ? smaller[level + 1] : larger[level];
		if (no_area(area))
			break;
		if (step == 2 * b.levels) {
			next = *to;
			next.open = area;
		} else {
			ok = open_canvas(&next, area);
		}
		ok = ok && blur_step(&next, step ? &now : from, &b, level, down ? HALVE : DOUBLE);
		close_canvas(&now);
		now = next;
		if (step == 2 * b.levels)
			now.pixels = NULL;
	}
	close_canvas(&now);
	return ok;
}

/* ---- Neighbors ---- */

/* Combine each pixel with one that comes later. */
static void
spread_row(uint32_t *to, const uint32_t *other, int count, int largest)
{
	int x = 0;
	for (; x + 4 <= count; x += 4) {
		const v128_t a = wasm_v128_load(to + x), b = wasm_v128_load(other + x);
		wasm_v128_store(to + x, largest ? wasm_u8x16_max(a, b) : wasm_u8x16_min(a, b));
	}
	for (; x < count; x++) {
		const v128_t a = wasm_v128_load32_zero(to + x), b = wasm_v128_load32_zero(other + x);
		to[x] = (uint32_t) wasm_i32x4_extract_lane(largest ? wasm_u8x16_max(a, b) : wasm_u8x16_min(a, b), 0);
	}
}

int
spread_pixels(Canvas *to, const Canvas *from, int x, int y, int largest)
{
	const int width = from->all.right - from->all.left, height = from->all.bottom - from->all.top;
	if (!largest && (2 * (int64_t) x >= width || 2 * (int64_t) y >= height))
		return 1;
	/* No pixel is further away than this. */
	const Area both = { least(to->all.left, from->all.left), least(to->all.top, from->all.top),
		most(to->all.right, from->all.right), most(to->all.bottom, from->all.bottom) };
	x = least(x, both.right - both.left);
	y = least(y, both.bottom - both.top);
	Canvas all;
	if (!open_canvas(&all, wider_area(to->all, x, y)))
		return 0;
	move_pixels(&all, from, 0, 0);
	/* Combine 2, 4, 8, ... rows, and in the end two such groups which overlap.
	 * The result for a row is in the first one of its rows. */
	const int wide = width_of(&all), high = all.all.bottom - all.all.top;
	for (int done = 1, wanted = 2 * y + 1; done < wanted;) {
		const int step = least(done, wanted - done);
		for (int row = 0; row + done + step <= high; row++)
			spread_row(all.pixels + row * wide, all.pixels + (row + step) * wide, wide, largest);
		done += step;
	}
	for (int row = 0; row < to->all.bottom - to->all.top; row++) {
		uint32_t *pixels = all.pixels + row * wide;
		for (int done = 1, wanted = 2 * x + 1; done < wanted;) {
			const int step = least(done, wanted - done);
			spread_row(pixels, pixels + step, wide - done - step + 1, largest);
			done += step;
		}
		memcpy(pixel_at(to, to->all.left, to->all.top + row), pixels, sizeof(uint32_t) * (size_t) width_of(to));
	}
	close_canvas(&all);
	return 1;
}

/* The place of a pixel, or of what stands for it beyond the edge, or `to` */
static inline int
edge_place(int at, int from, int to, int edge)
{
	const int size = to - from;
	if (at >= from && at < to)
		return at;
	if (edge == EDGE_NONE || size <= 0)
		return to;
	if (edge == EDGE_WRAP)
		return wrapped(at, from, size);
	if (edge == EDGE_MIRROR) {
		const int place = wrapped(at, from, 2 * size);
		return place < to ? place : 2 * to - 1 - place;
	}
	return at < from ? from : to - 1;
}

int
sum_pixels(Canvas *to, const Canvas *from, const Weights *w)
{
	/* A copy with what is beyond the edges */
	const Area t = to->all;
	Canvas all;
	if (!open_canvas(&all, (Area) { t.left - w->x, t.top - w->y, t.right + w->width - 1 - w->x, t.bottom + w->height - 1 - w->y }))
		return 0;
	const int wide = width_of(&all);
	for (int y = all.all.top; y < all.all.bottom; y++) {
		const int row = edge_place(y, w->limits.top, w->limits.bottom, w->edge);
		if (row < from->all.top || row >= from->all.bottom || row >= w->limits.bottom)
			continue;
		uint32_t *pixels = pixel_at(&all, all.all.left, y);
		for (int x = 0; x < wide; x++) {
			const int column = edge_place(all.all.left + x, w->limits.left, w->limits.right, w->edge);
			if (column >= from->all.left && column < from->all.right && column < w->limits.right)
				pixels[x] = *pixel_at(from, column, row);
		}
		if (w->keep_alpha)
			make_straight(pixels, (size_t) wide);
	}
	const v128_t bias = wasm_f32x4_splat(w->bias * 255);
	for (int y = t.top; y < t.bottom; y++) {
		uint32_t *pixels = pixel_at(to, t.left, y);
		for (int x = 0; x < t.right - t.left; x++) {
			const uint32_t *first = pixel_at(&all, t.left + x - w->x, y - w->y);
			v128_t sum = wasm_f32x4_const_splat(0);
			for (int i = 0; i < w->height; i++)
				for (int k = 0; k < w->width; k++)
					sum = wasm_f32x4_add(sum, wasm_f32x4_mul(parts_of(first[i * wide + k]), wasm_f32x4_splat(w->weights[i * w->width + k])));
			if (w->keep_alpha) {
				const float alpha = (float) (first[w->y * wide + w->x] >> 24);
				sum = wasm_f32x4_mul(wasm_f32x4_add(sum, bias), wasm_f32x4_const_splat(1 / 255.f));
				pixels[x] = solid(wasm_f32x4_replace_lane(sum, 3, alpha * (1 / 255.f)));
				continue;
			}
			/* The bias is a color which is as visible as the result. */
			const v128_t none = wasm_f32x4_const_splat(0);
			v128_t alpha = wasm_f32x4_add(wasm_i32x4_shuffle(sum, sum, 3, 3, 3, 3), bias);
			alpha = between(alpha, none, wasm_f32x4_const_splat(255));
			sum = wasm_f32x4_add(sum, wasm_f32x4_mul(alpha, wasm_f32x4_splat(w->bias)));
			sum = between(sum, none, alpha);
			pixels[x] = pixel_of(wasm_f32x4_replace_lane(sum, 3, wasm_f32x4_extract_lane(alpha, 0)));
		}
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
{
	int x = 0;
	for (; x + 4 <= count; x += 4)
		wasm_v128_store(top + x, join_pixel(wasm_v128_load(top + x), wasm_v128_load(under + x), how));
	for (; x < count; x++)
		top[x] = (uint32_t) wasm_i32x4_extract_lane(join_pixel(wasm_v128_load32_zero(top + x), wasm_v128_load32_zero(under + x), how), 0);
}

static void
join_sums(uint32_t *top, const uint32_t *under, int count, const float k[4])
{
	const v128_t none = wasm_f32x4_const_splat(0), more = wasm_f32x4_splat(k[3] * 255);
	const v128_t k1 = wasm_f32x4_splat(k[0] / 255), k2 = wasm_f32x4_splat(k[1]), k3 = wasm_f32x4_splat(k[2]);
	for (int x = 0; x < count; x++) {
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
	for (int y = to->all.top; y < to->all.bottom; y++) {
		uint32_t *pixels = pixel_at(to, to->all.left, y);
		read_row(top, to->all.left, y, count, pixels);
		read_row(under, to->all.left, y, count, row);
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
whole(double v)
{
	return v > -FAR ? v < FAR ? (int) round(v) : FAR : -FAR;
}

void
shift_pixels(Canvas *to, const Canvas *from, const Canvas *map, double x, double y, const int parts[2])
{
	const int count = width_of(to);
	const Area a = from->all;
	for (int row = to->all.top; row < to->all.bottom; row++) {
		uint32_t *pixels = pixel_at(to, to->all.left, row);
		read_row(map, to->all.left, row, count, pixels);
		for (int i = 0; i < count; i++) {
			const uint32_t p = pixels[i], alpha = p >> 24;
			double v[2];
			for (int k = 0; k < 2; k++)
				v[k] = parts[k] == 3 ? alpha / 255. : alpha ? (p >> 8 * (2 - parts[k]) & 255) / (double) alpha : 0;
			const int column = to->all.left + i + whole(x * (v[0] - 0.5)), line = row + whole(y * (v[1] - 0.5));
			const int inside = column >= a.left && column < a.right && line >= a.top && line < a.bottom;
			pixels[i] = inside ? *pixel_at(from, column, line) : 0;
		}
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

static int64_t
next_random(int64_t *seed)
{
	*seed = 16807 * (*seed % 127773) - 2836 * (*seed / 127773);
	if (*seed <= 0)
		*seed += INT32_MAX;
	return *seed;
}

static void
make_lattice(Lattice *l, int64_t seed)
{
	if (seed <= 0)
		seed = -(seed % (INT32_MAX - 1)) + 1;
	if (seed > INT32_MAX - 1)
		seed = INT32_MAX - 1;
	for (int part = 0; part < 4; part++) {
		for (int i = 0; i < NOISE_SIZE; i++) {
			const double x = (double) (next_random(&seed) % (2 * NOISE_SIZE) - NOISE_SIZE) / NOISE_SIZE;
			const double y = (double) (next_random(&seed) % (2 * NOISE_SIZE) - NOISE_SIZE) / NOISE_SIZE;
			const double length = sqrt(x * x + y * y);
			l->slopes[i][part] = (float) (length > 0 ? x / length : 0);
			l->slopes[i][part + 4] = (float) (length > 0 ? y / length : 0);
		}
	}
	for (int i = 0; i < NOISE_SIZE; i++)
		l->order[i] = (uint8_t) i;
	for (int i = NOISE_SIZE - 1; i > 0; i--) {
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

/* A place in the pattern: the cells next to it, and how far it is from the
 * first one */
typedef struct {
	uint8_t cells[2];
	float rest;
} Cell;

static Cell
find_cell(double at, const Stitch *stitch)
{
	const double place = at + NOISE_START;
	if (!(fabs(place) < 1e15))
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
{
	const uint8_t left = l->order[x->cells[0]], right = l->order[x->cells[1]];
	const float u = x->rest, v = y->rest;
	const v128_t top = mixed(corner(l, left, y->cells[0], u, v), corner(l, right, y->cells[0], u - 1, v), smooth(u));
	const v128_t bottom = mixed(corner(l, left, y->cells[1], u, v - 1), corner(l, right, y->cells[1], u - 1, v - 1), smooth(u));
	return mixed(top, bottom, smooth(v));
}

void
make_noise(Canvas *to, const Noise *n)
{
	Lattice l;
	make_lattice(&l, n->seed);
	double across = n->across, down = n->down;
	Stitch columns[MOST_OCTAVES] = { 0 }, rows[MOST_OCTAVES] = { 0 };
	const int octaves = least(n->octaves, MOST_OCTAVES);
	if (n->stitched && !no_area(n->tile)) {
		const double width = n->tile.right - n->tile.left, height = n->tile.bottom - n->tile.top;
		across = stitched(across, width);
		down = stitched(down, height);
		Stitch x = { floor(width * across + 0.5), 0 }, y = { floor(height * down + 0.5), 0 };
		x.last = trunc((n->tile.left - n->left) * across + NOISE_START + x.count);
		y.last = trunc((n->tile.top - n->top) * down + NOISE_START + y.count);
		for (int i = 0; i < octaves; i++) {
			columns[i] = x;
			rows[i] = y;
			x = (Stitch) { 2 * x.count, 2 * x.last - NOISE_START };
			y = (Stitch) { 2 * y.count, 2 * y.last - NOISE_START };
		}
	}
	for (int y = to->all.top; y < to->all.bottom; y++) {
		uint32_t *pixels = pixel_at(to, to->all.left, y);
		Cell row[MOST_OCTAVES];
		for (int i = 0; i < octaves; i++)
			row[i] = find_cell((y - n->top) * down * (1 << i), &rows[i]);
		for (int x = 0; x < width_of(to); x++) {
			const double at = (to->all.left + x - n->left) * across;
			v128_t sum = wasm_f32x4_const_splat(0);
			for (int i = 0; i < octaves; i++) {
				const Cell column = find_cell(at * (1 << i), &columns[i]);
				const v128_t value = noise_at(&l, &column, &row[i]);
				sum = wasm_f32x4_add(sum, wasm_f32x4_mul(n->fractal ? value : wasm_f32x4_abs(value), wasm_f32x4_splat(1.f / (float) (1 << i))));
			}
			if (n->fractal)
				sum = wasm_f32x4_mul(wasm_f32x4_add(sum, wasm_f32x4_const_splat(1)), wasm_f32x4_const_splat(0.5f));
			pixels[x] = solid(wasm_i32x4_shuffle(sum, sum, 2, 1, 0, 3));
		}
	}
}

/* ---- Light ---- */

/* How much the surface rises from the pixel before this one to the one behind
 * it, also considering those next to them. A pixel beyond the edge doesn't
 * count. */
static float
slope_at(const float *rows[3], int x, int width, int down)
{
	float sum = 0, weights = 0;
	for (int side = -1; side <= 1; side++) {
		/* The two pixels in this row or column, which are next to each other at
		 * an edge */
		const float weight = side ? 1 : 2;
		if (down) {
			if (x + side < 0 || x + side >= width)
				continue;
			const float *before = rows[0] ? rows[0] : rows[1], *after = rows[2] ? rows[2] : rows[1];
			const float distance = (float) ((rows[0] != NULL) + (rows[2] != NULL));
			sum += distance > 0 ? weight * (after[x + side] - before[x + side]) * 2 / distance : 0;
		} else {
			const float *row = rows[side + 1];
			if (!row)
				continue;
			const int before = x > 0 ? x - 1 : x, after = x + 1 < width ? x + 1 : x;
			sum += after > before ? weight * (row[after] - row[before]) * 2 / (float) (after - before) : 0;
		}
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
		v[i] = length > 0 ? v[i] / length : 0;
	return length;
}

/* The light which comes back from a place with this normal */
static uint32_t
light_at(const Light *l, float x, float y, float height, float normal[3])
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

int
light_pixels(Canvas *to, const Canvas *from, const Light *l)
{
	/* Pixels on the left and on the right are needed too, but not beyond the
	 * limits. */
	const int left = most(to->all.left - 1, l->limits.left), right = least(to->all.right + 1, l->limits.right), wide = right - left;
	if (wide <= 0)
		return 1;
	uint32_t *line = malloc(sizeof(uint32_t) * (size_t) wide);
	float *heights = malloc(sizeof(float) * 3 * (size_t) wide);
	const int ok = line && heights;
	for (int y = to->all.top; ok && y < to->all.bottom; y++) {
		uint32_t *pixels = pixel_at(to, to->all.left, y);
		const float *rows[3];
		for (int i = 0; i < 3; i++) {
			const int row = y - 1 + i, place = wrapped(row, 0, 3);
			float *values = heights + place * wide;
			rows[i] = row >= l->limits.top && row < l->limits.bottom ? values : NULL;
			if (!rows[i] || (y > to->all.top && i < 2))
				continue;
			read_row(from, left, row, wide, line);
			for (int x = 0; x < wide; x++)
				values[x] = (float) (line[x] >> 24) * (1 / 255.f);
		}
		if (!rows[1])
			continue;
		const float down = (float) ((y - l->origin[1]) / l->scale[1]);
		for (int x = 0; x < width_of(to); x++) {
			const int at = to->all.left + x - left;
			float normal[3] = {
				-l->height * (float) l->scale[0] * slope_at(rows, at, wide, 0),
				-l->height * (float) l->scale[1] * slope_at(rows, at, wide, 1), 1,
			};
			const float across = (float) ((to->all.left + x - l->origin[0]) / l->scale[0]);
			pixels[x] = light_at(l, across, down, rows[1][at] * l->height, normal);
		}
	}
	free(line);
	free(heights);
	return ok;
}
