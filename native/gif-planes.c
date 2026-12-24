#include "gif-planes.h"
#include <stdlib.h>
#include <string.h>
#include "areas.h"
#include "geometry.h"
#include "marks.h"
#include "simd.h"

/* All sums are exact, except for two steps that round. Between both
 * directions, a sum has 15 bits. The last step makes a byte of it.
 *
 * A color that fills everything has to give the same values to all pixels,
 * but the weights of rows don't have the same sum everywhere. Such a color is
 * a multiple of 1/16 for the brightness, or of 1/4, and exactly between two
 * bytes if it isn't at least so far from there. The first step adds 1/32 or
 * 1/64, which is much more than what rounding changes, so this always goes up. */

enum {
	COLUMNS_MOST = 1 << 14, ROWS_MOST = 254,
	BLOCK = 16,                /* new pixels which are computed together, in two rows */
	UNITS = BLOCK / 2,         /* of two new pixels, with one color */
	/* The rows below two new ones. More of them have the weight zero, see
	 * areas_fit(). */
	MOST_ROWS = 2 * (64 + 2) + 2,
	LIGHT_SHIFT = 5, TINT_SHIFT = 9, /* between both directions */
	/* The weights of rows for the colors have this sum for each new row,
	 * but each of them is rounded. */
	TINT_SUM = 1 << 13,
	START = 16,                /* the least value of brightness and colors */
};

/* The weights of up to four samples for each of two new pixels, all of which
 * are among eight samples that follow each other */
typedef struct {
	uint8_t pick[16];          /* the samples: four for the first pixel, then four for the second */
	int16_t weight[8];
	int at;                    /* the first one of the eight */
	int unused[3];
} Term;

/* A source row, and its weights for two new rows and their colors */
typedef struct {
	int row;
	int16_t first, second;
} RowWeight;
typedef struct {
	RowWeight list[MOST_ROWS];
	int count;
} RowWeights;

struct Planes {
	int w, h, out_w, out_h;
	int copies;                /* there is no reduction */
	int blocks;                /* of a new row */
	uint8_t *y, *u, *v;
	uint16_t *marks;
	/* Each new row has row_pairs pairs, and each unit has `terms` terms. */
	Pair *rows;
	Term *units;
	int row_pairs, terms;
	float across;              /* the sum of the weights of columns */
	int16_t *sums;             /* of columns: two rows of brightness, then U and V */
};

/* ---- Sums of rows ---- */

/* A row of the canvas: the words of its pixels, or indices for a palette of
 * words */
typedef struct {
	const uint8_t *p;
	const uint32_t *palette;   /* or NULL */
} Source;

INLINE vec
four_words(const uint32_t *palette, uint32_t indices)
{
	vec v = wasm_v128_load32_zero(palette + (indices & 255));
	v = wasm_v128_load32_lane(palette + (indices >> 8 & 255), v, 1);
	v = wasm_v128_load32_lane(palette + (indices >> 16 & 255), v, 2);
	return wasm_v128_load32_lane(palette + (indices >> 24), v, 3);
}

/* The words of pixels x to x + 7 */
INLINE void
load_words(Source s, int x, const int indexed, vec out[2])
{
	if (indexed) {
		uint64_t n;
		memcpy(&n, s.p + x, 8);
		out[0] = four_words(s.palette, n);
		out[1] = four_words(s.palette, n >> 32);
	}
	else {
		out[0] = wasm_v128_load(s.p + 4 * x);
		out[1] = wasm_v128_load(s.p + 4 * x + 16);
	}
}

/* The weights of two source rows for the brightness of a new row */
typedef struct {
	vec one, other;            /* for both parts of the brightness, see video_color() */
	int any;                   /* is one of them not zero? */
} LightWeights;
typedef struct {
	LightWeights light[2];
	vec tint;                  /* for a color of one source row, and then of the other one */
	Source one, other;
} TwoRows;

/* All rows below two new ones, and the sums of their weights */
typedef struct {
	TwoRows rows[MOST_ROWS / 2];
	int count;
	int odd;                   /* the last ones are the same row, and only the first of them counts */
	int light[2], tint;
} Below;

/* What rounds a sum with this shift, and adds a bit more */
INLINE vec
round_up(int more, int shift)
{
	return wasm_i32x4_splat((1 << (shift - 1)) + more);
}

/* Add the brightness of eight pixels of two rows. */
INLINE void
add_light(vec sum[2], const vec p[2], const vec q[2], const LightWeights *k)
{
	if (!k->any)
		return;
	const vec one = k->one, other = k->other;
	sum[0] = wasm_i32x4_add(sum[0], wasm_i32x4_add(wasm_i32x4_dot_i16x8(p[0], one), wasm_i32x4_dot_i16x8(q[0], other)));
	sum[1] = wasm_i32x4_add(sum[1], wasm_i32x4_add(wasm_i32x4_dot_i16x8(p[1], one), wasm_i32x4_dot_i16x8(q[1], other)));
}

/* Weighted sums of pixels of all rows below two new ones. This goes through the
 * rows for the same eight columns, so the sums stay in registers. */
INLINE void
sum_rows(const Below *below, int from, int to, int16_t *sums, int distance, const int indexed)
{
	const vec tints = SPLAT32(0x03ff03ff), tint = round_up(4 * below->tint / 64, TINT_SHIFT);
	const vec first = round_up(16 * below->light[0] / 32, LIGHT_SHIFT), second = round_up(16 * below->light[1] / 32, LIGHT_SHIFT);
	const TwoRows *const end = below->rows + below->count;
	for (int x = from; x < to; x += 8) {
		vec a[2] = { first, first }, b[2] = { second, second }, c0 = tint, c1 = c0, c2 = c0, c3 = c0;
		for (const TwoRows *k = below->rows; k < end; k++) {
			vec p[2], q[2];
			load_words(k->one, x, indexed, p);
			if (k + 1 == end && below->odd)
				q[0] = q[1] = wasm_i32x4_const_splat(0);
			else
				load_words(k->other, x, indexed, q);
			const vec p0 = wasm_v128_and(p[0], tints), p1 = wasm_v128_and(p[1], tints);
			const vec q0 = wasm_v128_and(q[0], tints), q1 = wasm_v128_and(q[1], tints);
			c0 = wasm_i32x4_add(c0, wasm_i32x4_dot_i16x8(zip_low16(p0, q0), k->tint));
			c1 = wasm_i32x4_add(c1, wasm_i32x4_dot_i16x8(zip_high16(p0, q0), k->tint));
			c2 = wasm_i32x4_add(c2, wasm_i32x4_dot_i16x8(zip_low16(p1, q1), k->tint));
			c3 = wasm_i32x4_add(c3, wasm_i32x4_dot_i16x8(zip_high16(p1, q1), k->tint));
			for (int i = 0; i < 2; i++) {
				p[i] = wasm_u16x8_shr(p[i], 10);
				q[i] = wasm_u16x8_shr(q[i], 10);
			}
			add_light(a, p, q, &k->light[0]);
			add_light(b, p, q, &k->light[1]);
		}
		int16_t *const out = sums + x;
		wasm_v128_store(out, wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(a[0], LIGHT_SHIFT), wasm_i32x4_shr(a[1], LIGHT_SHIFT)));
		wasm_v128_store(out + distance, wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(b[0], LIGHT_SHIFT), wasm_i32x4_shr(b[1], LIGHT_SHIFT)));
		/* V and U take turns. */
		const vec t0 = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(c0, TINT_SHIFT), wasm_i32x4_shr(c1, TINT_SHIFT));
		const vec t1 = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(c2, TINT_SHIFT), wasm_i32x4_shr(c3, TINT_SHIFT));
		const vec e0 = pick8(t0, 2, 3, 6, 7, 10, 11, 14, 15, 0, 1, 4, 5, 8, 9, 12, 13);
		const vec e1 = pick8(t1, 2, 3, 6, 7, 10, 11, 14, 15, 0, 1, 4, 5, 8, 9, 12, 13);
		wasm_v128_store(out + 2 * distance, low_halves(e0, e1));
		wasm_v128_store(out + 3 * distance, high_halves(e0, e1));
	}
}

STEP void
sum_indices(const Below *below, int from, int to, int16_t *sums, int distance)
{
	sum_rows(below, from, to, sums, distance, 1);
}

STEP void
sum_words(const Below *below, int from, int to, int16_t *sums, int distance)
{
	sum_rows(below, from, to, sums, distance, 0);
}

/* ---- Sums of columns ---- */

/* The sums of the terms of a unit: two for each of its pixels */
INLINE vec
unit_sums(const int16_t *sums, const Term *t, const int terms)
{
	vec v = wasm_i32x4_const_splat(0);
	for (int i = 0; i < terms; i++) {
		const vec samples = wasm_i8x16_swizzle(wasm_v128_load(sums + t[i].at), wasm_v128_load(t[i].pick));
		const vec one = wasm_i32x4_dot_i16x8(samples, wasm_v128_load(t[i].weight));
		v = i ? wasm_i32x4_add(v, one) : one;
	}
	return v;
}

INLINE vec
add_pairs(vec a, vec b)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

/* The nearest whole numbers are in the lowest bytes, because no smaller bits
 * are left in a float of this size. */
INLINE vec
scaled(vec sums, vec scale)
{
	const vec x = wasm_f32x4_add(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(sums), scale), SPLATF((3 << 22) + START));
	return wasm_v128_and(x, SPLAT32(255));
}

/* Store the values of a block: two rows of brightness, and U and V in one
 * vector. Returns the marks of both rows. */
INLINE uint32_t
put_block(Planes *p, int row, int block, vec y0, vec y1, vec uv)
{
	const int stride = BLOCK * p->blocks;
	uint8_t *const y = p->y + row * stride + BLOCK * block;
	uint8_t *const u = p->u + (row * stride >> 2) + BLOCK / 2 * block, *const v = p->v + (row * stride >> 2) + BLOCK / 2 * block;
	const vec same = wasm_i8x16_eq(uv, wasm_v128_load64_lane(v, wasm_v128_load64_zero(u), 1));
	const vec both = wasm_v128_and(same, swap_halves(same)), tint = zip_low8(both, both);
	const unsigned first = wasm_i8x16_bitmask(wasm_v128_and(tint, wasm_i8x16_eq(y0, wasm_v128_load(y))));
	const unsigned second = wasm_i8x16_bitmask(wasm_v128_and(tint, wasm_i8x16_eq(y1, wasm_v128_load(y + stride))));
	wasm_v128_store(y, y0);
	wasm_v128_store(y + stride, y1);
	wasm_v128_store64_lane(u, uv, 0);
	wasm_v128_store64_lane(v, uv, 1);
	return ~(first | second << 16);
}

INLINE void
reduce_columns(Planes *p, const Below *below, int row, int from, int to, const int terms)
{
	const int distance = p->w + BLOCK;
	const int16_t *const a = p->sums, *const b = a + distance, *const u = b + distance, *const v = u + distance;
	const vec light0 = wasm_f32x4_splat((1 << LIGHT_SHIFT) / (16 * p->across * below->light[0]));
	const vec light1 = wasm_f32x4_splat((1 << LIGHT_SHIFT) / (16 * p->across * below->light[1]));
	/* Two columns share a color. */
	const vec tint = wasm_f32x4_splat((1 << TINT_SHIFT) / (4 * 2 * p->across * below->tint));
	uint16_t *const marks = p->marks + row * MARK_WORDS(p->out_w), *const next = marks + MARK_WORDS(p->out_w);
	for (int block = from; block < to; block++) {
		const Term *t = p->units + block * UNITS * terms;
		vec y0[4], y1[4], us[4], vs[4];
		for (int i = 0; i < UNITS / 2; i++, t += 2 * terms) {
			y0[i] = scaled(add_pairs(unit_sums(a, t, terms), unit_sums(a, t + terms, terms)), light0);
			y1[i] = scaled(add_pairs(unit_sums(b, t, terms), unit_sums(b, t + terms, terms)), light1);
			us[i] = add_pairs(unit_sums(u, t, terms), unit_sums(u, t + terms, terms));
			vs[i] = add_pairs(unit_sums(v, t, terms), unit_sums(v, t + terms, terms));
		}
		const vec u0 = scaled(add_pairs(us[0], us[1]), tint), u1 = scaled(add_pairs(us[2], us[3]), tint);
		const vec v0 = scaled(add_pairs(vs[0], vs[1]), tint), v1 = scaled(add_pairs(vs[2], vs[3]), tint);
#define BYTES(a, b, c, d) wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(a, b), wasm_i16x8_narrow_i32x4(c, d))
		const uint32_t changed = put_block(p, row, block, BYTES(y0[0], y0[1], y0[2], y0[3]), BYTES(y1[0], y1[1], y1[2], y1[3]), BYTES(u0, u1, v0, v1));
#undef BYTES
		marks[block] = changed;
		next[block] = changed >> 16;
	}
}

STEP void
reduce_near_columns(Planes *p, const Below *below, int row, int from, int to)
{
	reduce_columns(p, below, row, from, to, 1);
}

STEP void
reduce_far_columns(Planes *p, const Below *below, int row, int from, int to)
{
	reduce_columns(p, below, row, from, to, p->terms);
}

/* ---- Without a reduction ---- */

/* The brightness of four pixels */
INLINE vec
light_of(vec words)
{
	return wasm_i32x4_dot_i16x8(wasm_u16x8_shr(words, 10), PAIR16(1, 64));
}

/* Two rows of a block */
INLINE uint32_t
copy_block(Planes *p, int row, int block, Source a, Source b, int x, const int indexed)
{
	const vec tints = SPLAT32(0x03ff03ff), round = SPLAT16(16 * START + 8);
	vec y[2][4], t[4];
	for (int i = 0; i < 4; i += 2) {
		vec first[2], second[2];
		load_words(a, x + 4 * i, indexed, first);
		load_words(b, x + 4 * i, indexed, second);
		for (int k = 0; k < 2; k++) {
			y[0][i + k] = light_of(first[k]);
			y[1][i + k] = light_of(second[k]);
			t[i + k] = wasm_i16x8_add(wasm_v128_and(first[k], tints), wasm_v128_and(second[k], tints));
		}
	}
	vec bytes[2];
	for (int k = 0; k < 2; k++) {
		const vec low = wasm_i16x8_narrow_i32x4(y[k][0], y[k][1]), high = wasm_i16x8_narrow_i32x4(y[k][2], y[k][3]);
		bytes[k] = wasm_u8x16_narrow_i16x8(wasm_i16x8_shr(wasm_i16x8_add(low, round), 4), wasm_i16x8_shr(wasm_i16x8_add(high, round), 4));
	}
	/* V and U take turns. */
	const vec t0 = wasm_i16x8_shr(wasm_i16x8_add(wasm_i16x8_add(wasm_i32x4_shuffle(t[0], t[1], 0, 2, 4, 6), wasm_i32x4_shuffle(t[0], t[1], 1, 3, 5, 7)), round), 4);
	const vec t1 = wasm_i16x8_shr(wasm_i16x8_add(wasm_i16x8_add(wasm_i32x4_shuffle(t[2], t[3], 0, 2, 4, 6), wasm_i32x4_shuffle(t[2], t[3], 1, 3, 5, 7)), round), 4);
	return put_block(p, row, block, bytes[0], bytes[1],
		pick8(wasm_u8x16_narrow_i16x8(t0, t1), 1, 3, 5, 7, 9, 11, 13, 15, 0, 2, 4, 6, 8, 10, 12, 14));
}

/* The last pixels of a row, whose last one is repeated up to the end of the
 * block */
static Source
last_pixels(uint32_t out[BLOCK], Source s, int x, int count)
{
	const int size = s.palette ? 1 : 4;
	for (int i = 0; i < BLOCK; i++)
		memcpy((uint8_t *) out + size * i, s.p + size * (x + (i < count ? i : count - 1)), size);
	return (Source) { (const uint8_t *) out, s.palette };
}

INLINE void
copy_rows(Planes *p, Source a, Source b, int row, int from, int to, const int indexed)
{
	uint16_t *const marks = p->marks + row * MARK_WORDS(p->out_w), *const next = marks + MARK_WORDS(p->out_w);
	for (int block = from; block < to; block++) {
		int x = BLOCK * block;
		uint32_t first[BLOCK], second[BLOCK];
		if (p->w - x < BLOCK) {
			a = last_pixels(first, a, x, p->w - x);
			b = last_pixels(second, b, x, p->w - x);
			x = 0;
		}
		const uint32_t changed = copy_block(p, row, block, a, b, x, indexed);
		marks[block] = changed;
		next[block] = changed >> 16;
	}
}

STEP void
copy_indices(Planes *p, Source a, Source b, int row, int from, int to)
{
	copy_rows(p, a, b, row, from, to, 1);
}

STEP void
copy_words(Planes *p, Source a, Source b, int row, int from, int to)
{
	copy_rows(p, a, b, row, from, to, 0);
}

/* ---- Tables ---- */

/* The samples of a new pixel and their weights */
typedef struct {
	Window samples;
	const Areas *areas;
	int next, sum;
} Column;

/* Move up to four samples in front of `end` to a term, and return their number. */
static int
take_samples(Column *c, int i, int at, uint8_t *pick, int16_t *weight)
{
	int n = 0;
	for (; c->next < c->samples.end && c->next < at + 8 && n < 4; c->next++) {
		const int k = areas_weight(c->areas, i, c->next, c->sum);
		if (!k)
			continue;
		c->sum += k;
		pick[2 * n] = 2 * (c->next - at);
		pick[2 * n + 1] = 2 * (c->next - at) + 1;
		weight[n++] = k;
	}
	return n;
}

/* Skip samples which don't count. Returns the first one that does. */
static int
first_sample(Column *c, int i)
{
	while (c->next < c->samples.end && !areas_weight(c->areas, i, c->next, 0))
		c->next++;
	return c->next;
}

/* The terms of new pixels i and i + 1, and their number */
static int
unit_terms(const Planes *p, const Areas *a, int i, Term *out, int most)
{
	const int last = p->out_w - 1, first = i < last ? i : last, second = i + 1 < last ? i + 1 : last;
	Column c[2] = { { .samples = areas_window(a, first), .areas = a }, { .samples = areas_window(a, second), .areas = a } };
	c[0].next = c[0].samples.start;
	c[1].next = c[1].samples.start;
	int n = 0;
	for (;; n++) {
		const int x = first_sample(&c[0], first), y = first_sample(&c[1], second);
		const int none = x >= c[0].samples.end, done = y >= c[1].samples.end;
		if (none && done)
			break;
		Term t = { .at = none ? y : done || x < y ? x : y };
		memset(t.pick, 0x80, sizeof(t.pick));
		take_samples(&c[0], first, t.at, t.pick, t.weight);
		take_samples(&c[1], second, t.at, t.pick + 8, t.weight + 4);
		if (n < most)
			out[n] = t;
	}
	return n;
}

static int
make_units(Planes *p, const Areas *a)
{
	const int units = UNITS * p->blocks;
	p->terms = 1;
	for (int i = 0; i < units; i++) {
		const int n = unit_terms(p, a, 2 * i, NULL, 0);
		p->terms = n > p->terms ? n : p->terms;
	}
	p->units = aligned_alloc(16, units * p->terms * sizeof(*p->units));
	if (!p->units)
		return 0;
	memset(p->units, 0, units * p->terms * sizeof(*p->units));
	for (int i = 0; i < units; i++)
		unit_terms(p, a, 2 * i, p->units + i * p->terms, p->terms);
	return 1;
}

static int
reserve_planes(Planes *p)
{
	const int rows = (p->out_h + 1) & ~1, size = BLOCK * p->blocks * rows;
	p->y = calloc(size / 2, 3);
	p->marks = calloc(MARK_WORDS(p->out_w) * rows + 1, sizeof(*p->marks));
	if (!p->y || !p->marks)
		return 0;
	p->u = p->y + size;
	p->v = p->u + size / 4;
	return 1;
}

static int
make_tables(Planes *p, int grid)
{
	grid |= !areas_fit(p->h, p->out_h);
	const Areas x = areas_axis(p->w, p->out_w, grid, COLUMNS_MOST), y = areas_axis(p->h, p->out_h, grid, ROWS_MOST);
	p->across = areas_sum(&x);
	p->row_pairs = areas_table(&y, &p->rows);
	p->sums = calloc(4 * (p->w + BLOCK), sizeof(*p->sums));
	return p->rows && p->sums && make_units(p, &x);
}

Planes *
planes_new(int w, int h, int out_w, int out_h, int grid)
{
	if (!resizable(w, h, out_w, out_h, 1, 0, 0))
		return NULL;
	Planes *const p = calloc(1, sizeof(*p));
	if (!p)
		return NULL;
	*p = (Planes) { .w = w, .h = h, .out_w = out_w, .out_h = out_h, .copies = w == out_w && h == out_h,
		.blocks = (out_w + BLOCK - 1) / BLOCK };
	if (!reserve_planes(p) || (!p->copies && !make_tables(p, grid))) {
		planes_free(p);
		return NULL;
	}
	return p;
}

void
planes_free(Planes *p)
{
	if (!p)
		return;
	free(p->y);
	free(p->marks);
	free(p->rows);
	free(p->units);
	free(p->sums);
	free(p);
}

Vp8Planes
planes_view(const Planes *p)
{
	return (Vp8Planes) { p->y, p->u, p->v, BLOCK * p->blocks };
}

const uint16_t *
planes_marks(const Planes *p)
{
	return p->marks;
}

/* ---- Updates ---- */

static inline int
nearest(int a, int b)
{
	return (a + b / 2) / b;
}

/* The new samples of a side of `to` which are at least partly above source
 * samples from start to end, on a side of `from` */
static Window
samples_above(int start, int end, int from, int to)
{
	const int last = between(1, (end * to + from - 1) / from, to);
	return (Window) { between(0, start * to / from, last - 1), last };
}

/* Add the source rows of a new one. Those of the row before come first. */
static void
add_rows(const Planes *p, int y, int second, RowWeights *out)
{
	const Pair *const pairs = p->rows + y * p->row_pairs;
	for (int i = 0; i < 2 * p->row_pairs; i++) {
		const int k = pairs[i / 2].weight[i % 2], row = pairs[i / 2].offset + i % 2;
		if (!k)
			continue;
		RowWeight *const last = out->count ? &out->list[out->count - 1] : NULL;
		if (last && last->row == row) {
			last->first += second ? 0 : k;
			last->second += second ? k : 0;
		}
		else if (out->count < MOST_ROWS && row < p->h)
			out->list[out->count++] = (RowWeight) { row, second ? 0 : k, second ? k : 0 };
	}
}

/* The source rows of new rows y and y + 1. Behind the last one, this is that
 * one again. */
static RowWeights
rows_below(const Planes *p, int y)
{
	RowWeights r;
	r.count = 0;
	if (p->copies) {
		r.list[r.count++] = (RowWeight) { .row = y };
		if (y + 1 < p->h)
			r.list[r.count++] = (RowWeight) { .row = y + 1 };
		return r;
	}
	add_rows(p, y, 0, &r);
	if (y + 1 < p->out_h)
		add_rows(p, y + 1, 1, &r);
	else
		for (int i = 0; i < r.count; i++)
			r.list[i].second = r.list[i].first;
	return r;
}

/* Join the marks of some rows, but only of those in the rectangle. */
static void
join_rows(const RowWeights *r, const uint16_t *marks, int stride, Rect changed, Words words, uint16_t *out)
{
	for (int i = words.start; i < words.end; i++)
		out[i] = 0;
	for (int k = 0; k < r->count; k++) {
		const int row = r->list[k].row;
		if (row >= changed.y && row < changed.y + changed.h)
			for (int i = words.start; i < words.end; i++)
				out[i] |= marks[row * stride + i];
	}
}

static void
sum_weights(const RowWeights *r, int out[2])
{
	out[0] = out[1] = 0;
	for (int i = 0; i < r->count; i++) {
		out[0] += r->list[i].first;
		out[1] += r->list[i].second;
	}
}

static Source
source_row(const Planes *p, const uint8_t *canvas, const uint32_t *palette, int row)
{
	return (Source) { canvas + row * p->w * (palette ? 1 : 4), palette };
}

static LightWeights
light_weights(int one, int other)
{
	return (LightWeights) { wasm_i32x4_splat(one | one * 64 << 16), wasm_i32x4_splat(other | other * 64 << 16), one | other };
}

/* Prepare the rows for sum_rows(). */
static void
pair_rows(const Planes *p, const RowWeights *r, const uint8_t *canvas, const uint32_t *palette, Below *out)
{
	sum_weights(r, out->light);
	out->count = out->tint = 0;
	out->odd = r->count % 2;
	for (int i = 0; i < r->count; i += 2) {
		RowWeight k[2] = { r->list[i], { .row = r->list[i].row } };
		if (i + 1 < r->count)
			k[1] = r->list[i + 1];
		int tint[2];
		for (int j = 0; j < 2; j++) {
			tint[j] = nearest(k[j].first * TINT_SUM, out->light[0]) + nearest(k[j].second * TINT_SUM, out->light[1]);
			out->tint += tint[j];
		}
		out->rows[out->count++] = (TwoRows) {
			{ light_weights(k[0].first, k[1].first), light_weights(k[0].second, k[1].second) },
			wasm_i32x4_splat(tint[0] | tint[1] << 16),
			source_row(p, canvas, palette, k[0].row), source_row(p, canvas, palette, k[1].row),
		};
	}
}

/* Compute the blocks of new rows y and y + 1 above changed words. */
static void
update_rows(Planes *p, int y, const uint8_t *canvas, const uint32_t *palette, Rect changed, const uint16_t *marks)
{
	const Words words = words_of(changed.x, changed.x + changed.w);
	const RowWeights rows = rows_below(p, y);
	uint16_t line[MARK_WORDS(MOST_SAMPLES)];
	join_rows(&rows, marks, MARK_WORDS(p->w), changed, words, line);
	Below below;
	int done = 0;
	if (!p->copies)
		pair_rows(p, &rows, canvas, palette, &below);
	for (Words r = marked_words(line, words.start, words.end); r.start < r.end; r = marked_words(line, r.end, words.end)) {
		const Window columns = samples_above(16 * r.start, between(0, 16 * r.end, p->w), p->w, p->out_w);
		const int from = larger(columns.start / BLOCK, done), to = (columns.end + BLOCK - 1) / BLOCK;
		if (from >= to)
			continue;
		done = to;
		if (p->copies) {
			(palette ? copy_indices : copy_words)(p, source_row(p, canvas, palette, rows.list[0].row),
				source_row(p, canvas, palette, rows.list[rows.count - 1].row), y, from, to);
			continue;
		}
		const Term *const units = p->units;
		const int left = units[from * UNITS * p->terms].at & ~7;
		int right = 0;
		for (int i = (to - 1) * UNITS * p->terms; i < to * UNITS * p->terms; i++)
			right = larger(right, units[i].at + 8);
		(palette ? sum_indices : sum_words)(&below, left, between(0, right, p->w), p->sums, p->w + BLOCK);
		(p->terms == 1 ? reduce_near_columns : reduce_far_columns)(p, &below, y, from, to);
	}
}

Rect
planes_update(Planes *p, const uint8_t *canvas, const uint32_t *palette, Rect changed, const uint16_t *marks)
{
	if (rect_empty(changed))
		return (Rect) { 0 };
	const Window rows = samples_above(changed.y, changed.y + changed.h, p->h, p->out_h);
	const int start = rows.start & ~1, words = MARK_WORDS(p->out_w);
	for (int y = start; y < rows.end; y += 2) {
		memset(p->marks + y * words, 0, 4 * words);
		update_rows(p, y, canvas, palette, changed, marks);
	}
	/* The row and the columns behind an odd size don't count. */
	const int bottom = between(0, (rows.end + 1) & ~1, p->out_h), rest = p->out_w % 16;
	for (int y = start; rest && y < bottom; y++)
		p->marks[(y + 1) * words - 1] &= (1 << rest) - 1;
	return marked_rect(p->marks, words, (Rect) { 0, start, p->out_w, bottom - start });
}
