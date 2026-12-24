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
	BLOCK = 8,                 /* new pixels which are computed together, in two rows */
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

/* Two source rows, and their weights for two new rows and their colors. The
 * vectors repeat the weights for all pixels. */
typedef struct {
	vec light[2][2];           /* for each new row, and each source row: for both parts of the
	                            * brightness, see video_color() */
	vec tint;                  /* for a color of one source row, and then of the other one */
	int row[2];
	int any[2];                /* does a new row need one of them? */
} RowPair;

/* All rows below two new ones */
typedef struct {
	int pairs;
	int odd;                   /* only the first row of the last pair counts */
	int light[2], tint;        /* the sums of their weights */
} Below;

struct Planes {
	int w, h, out_w, out_h;
	int copies;                /* there is no reduction */
	int blocks;                /* of a new row */
	int stride;                /* of the brightness, a multiple of 16 */
	uint8_t *y, *u, *v;
	uint16_t *marks;
	/* Two new rows have a Below and room for row_pairs pairs. */
	Below *below;
	RowPair *rows;
	/* Each unit has `terms` terms. These need the samples in the span of a block. */
	Term *units;
	Window *spans;
	int row_pairs, terms;
	float across;              /* the sum of the weights of columns */
	int16_t *sums;             /* of columns: two rows of brightness, then U and V */
};

/* ---- Sums of rows ---- */

/* The words for the indices of the current canvas. Reading them needs less time
 * from a constant place. */
static uint32_t palette[256] __attribute__((aligned(16)));

/* The word for byte i of eight indices */
#define WORD(indices, i) ((const char *) palette + (((i) ? (indices) >> (8 * (i) - 2) : (indices) << 2) & 0x3fc))

INLINE vec
four_words(uint64_t indices, const int i)
{
	vec v = wasm_v128_load32_zero(WORD(indices, i));
	v = wasm_v128_load32_lane(WORD(indices, i + 1), v, 1);
	v = wasm_v128_load32_lane(WORD(indices, i + 2), v, 2);
	return wasm_v128_load32_lane(WORD(indices, i + 3), v, 3);
}

/* The words of pixels x to x + 7 of a row, which has them or indices */
INLINE void
load_words(const uint8_t *row, int x, const int indexed, vec out[2])
{
	if (indexed) {
		uint64_t n;
		memcpy(&n, row + x, 8);
		out[0] = four_words(n, 0);
		out[1] = four_words(n, 4);
	}
	else {
		out[0] = wasm_v128_load(row + 4 * x);
		out[1] = wasm_v128_load(row + 4 * x + 16);
	}
}

/* What rounds a sum with this shift, and adds a bit more */
INLINE vec
round_up(int more, int shift)
{
	return wasm_i32x4_splat((1 << (shift - 1)) + more);
}

/* Add the brightness of eight pixels of two rows. */
INLINE void
add_light(vec sum[2], const vec p[2], const vec q[2], const RowPair *k, int row)
{
	if (!k->any[row])
		return;
	const vec one = k->light[row][0], other = k->light[row][1];
	sum[0] = wasm_i32x4_add(sum[0], wasm_i32x4_add(wasm_i32x4_dot_i16x8(p[0], one), wasm_i32x4_dot_i16x8(q[0], other)));
	sum[1] = wasm_i32x4_add(sum[1], wasm_i32x4_add(wasm_i32x4_dot_i16x8(p[1], one), wasm_i32x4_dot_i16x8(q[1], other)));
}

/* The canvas, as indices or words */
typedef struct {
	const uint8_t *p;
	int stride, indexed;
} Canvas;

/* Weighted sums of pixels of all rows below new rows y and y + 1. This goes
 * through the rows for the same eight columns, so the sums stay in registers. */
INLINE void
sum_rows(const Planes *planes, int y, const Canvas *canvas, Window columns, const int indexed)
{
	const Below *const below = &planes->below[y / 2];
	const RowPair *const pairs = &planes->rows[y / 2 * planes->row_pairs];
	const int count = below->pairs, last = below->odd ? count - 1 : count, distance = planes->w + BLOCK;
	const uint8_t *row[MOST_ROWS / 2][2];
	for (int i = 0; i < count; i++)
		for (int k = 0; k < 2; k++)
			row[i][k] = canvas->p + pairs[i].row[k] * canvas->stride;
	const vec tints = SPLAT32(0x03ff03ff), tint = round_up(4 * below->tint / 64, TINT_SHIFT);
	const vec first = round_up(16 * below->light[0] / 32, LIGHT_SHIFT), second = round_up(16 * below->light[1] / 32, LIGHT_SHIFT);
	for (int x = columns.start; x < columns.end; x += 8) {
		vec a[2] = { first, first }, b[2] = { second, second }, c0 = tint, c1 = c0, c2 = c0, c3 = c0;
		for (int i = 0; i < count; i++) {
			const RowPair *const k = &pairs[i];
			vec p[2], q[2];
			load_words(row[i][0], x, indexed, p);
			if (i == last)
				q[0] = q[1] = wasm_i32x4_const_splat(0);
			else
				load_words(row[i][1], x, indexed, q);
			const vec p0 = wasm_v128_and(p[0], tints), p1 = wasm_v128_and(p[1], tints);
			const vec q0 = wasm_v128_and(q[0], tints), q1 = wasm_v128_and(q[1], tints);
			c0 = wasm_i32x4_add(c0, wasm_i32x4_dot_i16x8(zip_low16(p0, q0), k->tint));
			c1 = wasm_i32x4_add(c1, wasm_i32x4_dot_i16x8(zip_high16(p0, q0), k->tint));
			c2 = wasm_i32x4_add(c2, wasm_i32x4_dot_i16x8(zip_low16(p1, q1), k->tint));
			c3 = wasm_i32x4_add(c3, wasm_i32x4_dot_i16x8(zip_high16(p1, q1), k->tint));
			for (int half = 0; half < 2; half++) {
				p[half] = wasm_u16x8_shr(p[half], 10);
				q[half] = wasm_u16x8_shr(q[half], 10);
			}
			add_light(a, p, q, k, 0);
			add_light(b, p, q, k, 1);
		}
		int16_t *const out = planes->sums + x;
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
sum_indices(const Planes *p, int y, const Canvas *canvas, Window columns)
{
	sum_rows(p, y, canvas, columns, 1);
}

STEP void
sum_words(const Planes *p, int y, const Canvas *canvas, Window columns)
{
	sum_rows(p, y, canvas, columns, 0);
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

/* Store the values of a block: two rows of brightness, and four values of U
 * and of V. Returns the marks of both rows, with a byte for each. */
INLINE unsigned
put_block(Planes *p, int row, int block, vec both, vec uv)
{
	const int stride = p->stride;
	uint8_t *const y = p->y + row * stride + BLOCK * block;
	uint8_t *const u = p->u + (row * stride >> 2) + BLOCK / 2 * block, *const v = p->v + (row * stride >> 2) + BLOCK / 2 * block;
	const vec old = wasm_v128_load64_lane(y + stride, wasm_v128_load64_zero(y), 1);
	const vec same = wasm_i8x16_eq(uv, wasm_v128_load32_lane(v, wasm_v128_load32_zero(u), 1));
	const vec tint = wasm_v128_and(pick8(same, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3), pick8(same, 4, 4, 5, 5, 6, 6, 7, 7, 4, 4, 5, 5, 6, 6, 7, 7));
	wasm_v128_store64_lane(y, both, 0);
	wasm_v128_store64_lane(y + stride, both, 1);
	wasm_v128_store32_lane(u, uv, 0);
	wasm_v128_store32_lane(v, uv, 1);
	return ~wasm_i8x16_bitmask(wasm_v128_and(tint, wasm_i8x16_eq(both, old)));
}

/* The marks of a new row, with a byte for each block */
INLINE uint8_t *
row_marks(const Planes *p, int row)
{
	return (uint8_t *) (p->marks + row * MARK_WORDS(p->out_w));
}

INLINE void
reduce_columns(Planes *p, int row, int from, int to, const int terms)
{
	const Below *const below = &p->below[row / 2];
	const int distance = p->w + BLOCK;
	const int16_t *const a = p->sums, *const b = a + distance, *const u = b + distance, *const v = u + distance;
	const vec light0 = wasm_f32x4_splat((1 << LIGHT_SHIFT) / (16 * p->across * below->light[0]));
	const vec light1 = wasm_f32x4_splat((1 << LIGHT_SHIFT) / (16 * p->across * below->light[1]));
	/* Two columns share a color. */
	const vec tint = wasm_f32x4_splat((1 << TINT_SHIFT) / (4 * 2 * p->across * below->tint));
	uint8_t *const marks = row_marks(p, row), *const next = row_marks(p, row + 1);
	for (int block = from; block < to; block++) {
		const Term *t = p->units + block * UNITS * terms;
		vec y0[2], y1[2], us[2], vs[2];
		for (int i = 0; i < UNITS / 2; i++, t += 2 * terms) {
			y0[i] = scaled(add_pairs(unit_sums(a, t, terms), unit_sums(a, t + terms, terms)), light0);
			y1[i] = scaled(add_pairs(unit_sums(b, t, terms), unit_sums(b, t + terms, terms)), light1);
			us[i] = add_pairs(unit_sums(u, t, terms), unit_sums(u, t + terms, terms));
			vs[i] = add_pairs(unit_sums(v, t, terms), unit_sums(v, t + terms, terms));
		}
		const vec colors = wasm_i16x8_narrow_i32x4(scaled(add_pairs(us[0], us[1]), tint), scaled(add_pairs(vs[0], vs[1]), tint));
		const vec both = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(y0[0], y0[1]), wasm_i16x8_narrow_i32x4(y1[0], y1[1]));
		const unsigned changed = put_block(p, row, block, both, wasm_u8x16_narrow_i16x8(colors, colors));
		marks[block] = changed;
		next[block] = changed >> 8;
	}
}

STEP void
reduce_near_columns(Planes *p, int row, int from, int to)
{
	reduce_columns(p, row, from, to, 1);
}

STEP void
reduce_far_columns(Planes *p, int row, int from, int to)
{
	reduce_columns(p, row, from, to, p->terms);
}

/* ---- Without a reduction ---- */

/* The brightness of four pixels */
INLINE vec
light_of(vec words)
{
	return wasm_i32x4_dot_i16x8(wasm_u16x8_shr(words, 10), PAIR16(1, 64));
}

/* Two rows of a block */
INLINE unsigned
copy_block(Planes *p, int row, int block, const uint8_t *a, const uint8_t *b, int x, const int indexed)
{
	const vec tints = SPLAT32(0x03ff03ff), round = SPLAT16(16 * START + 8);
	vec first[2], second[2], t[2];
	load_words(a, x, indexed, first);
	load_words(b, x, indexed, second);
	for (int k = 0; k < 2; k++)
		t[k] = wasm_i16x8_add(wasm_v128_and(first[k], tints), wasm_v128_and(second[k], tints));
	const vec low = wasm_i16x8_narrow_i32x4(light_of(first[0]), light_of(first[1])), high = wasm_i16x8_narrow_i32x4(light_of(second[0]), light_of(second[1]));
	const vec both = wasm_u8x16_narrow_i16x8(wasm_i16x8_shr(wasm_i16x8_add(low, round), 4), wasm_i16x8_shr(wasm_i16x8_add(high, round), 4));
	/* V and U take turns. */
	const vec sums = wasm_i16x8_add(wasm_i32x4_shuffle(t[0], t[1], 0, 2, 4, 6), wasm_i32x4_shuffle(t[0], t[1], 1, 3, 5, 7));
	return put_block(p, row, block, both,
		pick8(wasm_i16x8_shr(wasm_i16x8_add(sums, round), 4), 2, 6, 10, 14, 0, 4, 8, 12, -1, -1, -1, -1, -1, -1, -1, -1));
}

/* The last pixels of a row, whose last one is repeated up to the end of the
 * block */
static const uint8_t *
last_pixels(uint32_t out[BLOCK], const uint8_t *row, int size, int x, int count)
{
	for (int i = 0; i < BLOCK; i++)
		memcpy((uint8_t *) out + size * i, row + size * (x + (i < count ? i : count - 1)), size);
	return (const uint8_t *) out;
}

INLINE void
copy_rows(Planes *p, const uint8_t *a, const uint8_t *b, int row, int from, int to, const int indexed)
{
	uint8_t *const marks = row_marks(p, row), *const next = row_marks(p, row + 1);
	for (int block = from; block < to; block++) {
		int x = BLOCK * block;
		uint32_t first[BLOCK], second[BLOCK];
		if (p->w - x < BLOCK) {
			a = last_pixels(first, a, indexed ? 1 : 4, x, p->w - x);
			b = last_pixels(second, b, indexed ? 1 : 4, x, p->w - x);
			x = 0;
		}
		const unsigned changed = copy_block(p, row, block, a, b, x, indexed);
		marks[block] = changed;
		next[block] = changed >> 8;
	}
}

STEP void
copy_indices(Planes *p, const uint8_t *a, const uint8_t *b, int row, int from, int to)
{
	copy_rows(p, a, b, row, from, to, 1);
}

STEP void
copy_words(Planes *p, const uint8_t *a, const uint8_t *b, int row, int from, int to)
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
	p->spans = calloc(p->blocks, sizeof(*p->spans));
	if (!p->units || !p->spans)
		return 0;
	memset(p->units, 0, units * p->terms * sizeof(*p->units));
	for (int i = 0; i < units; i++) {
		Term *const terms = p->units + i * p->terms;
		const int n = unit_terms(p, a, 2 * i, terms, p->terms);
		Window *const span = &p->spans[i / UNITS];
		if (i % UNITS == 0)
			span->start = terms[0].at;
		span->end = larger(span->end, between(0, terms[n - 1].at + 8, p->w));
	}
	return 1;
}

/* A source row, and its weights for two new rows */
typedef struct {
	int row;
	int weight[2];
} RowWeight;
typedef struct {
	RowWeight list[MOST_ROWS];
	int count;
} RowWeights;

/* Add the source rows of new row y, which is the first or the second one.
 * Those of the row before come first. */
static void
add_rows(const Areas *a, int y, int second, RowWeights *out)
{
	const Window window = areas_window(a, y);
	int sum = 0;
	for (int row = window.start; row < window.end; row++) {
		const int k = areas_weight(a, y, row, sum);
		if (!k)
			continue;
		sum += k;
		if (out->count && out->list[out->count - 1].row == row)
			out->list[out->count - 1].weight[second] = k;
		else if (out->count < MOST_ROWS) {
			out->list[out->count] = (RowWeight) { .row = row };
			out->list[out->count++].weight[second] = k;
		}
	}
}

/* The source rows of new rows y and y + 1. Behind the last one, this is that
 * one again. */
static void
weigh_rows(const Areas *a, int y, RowWeights *r)
{
	r->count = 0;
	add_rows(a, y, 0, r);
	if (y + 1 < a->dst)
		add_rows(a, y + 1, 1, r);
	else
		for (int i = 0; i < r->count; i++)
			r->list[i].weight[1] = r->list[i].weight[0];
}

static inline int
nearest(int a, int b)
{
	return (a + b / 2) / b;
}

/* Pair the rows for sum_rows(). */
static void
pair_rows(const RowWeights *r, Below *below, RowPair *out)
{
	*below = (Below) { .pairs = (r->count + 1) / 2, .odd = r->count % 2 };
	for (int i = 0; i < r->count; i++)
		for (int k = 0; k < 2; k++)
			below->light[k] += r->list[i].weight[k];
	for (int i = 0; i < r->count; i += 2) {
		RowPair *const pair = &out[i / 2];
		int tint[2] = { 0 };
		for (int k = 0; k < 2; k++) {
			const RowWeight one = i + k < r->count ? r->list[i + k] : (RowWeight) { .row = r->list[i].row };
			pair->row[k] = one.row;
			for (int second = 0; second < 2; second++) {
				const int weight = one.weight[second];
				pair->light[second][k] = wasm_i32x4_splat(weight | weight * 64 << 16);
				pair->any[second] |= weight;
				tint[k] += nearest(weight * TINT_SUM, below->light[second]);
			}
			below->tint += tint[k];
		}
		pair->tint = wasm_i32x4_splat(tint[0] | tint[1] << 16);
	}
}

static int
make_rows(Planes *p, const Areas *a)
{
	const int lines = (p->out_h + 1) / 2;
	RowWeights r;
	for (int i = 0; i < lines; i++) {
		weigh_rows(a, 2 * i, &r);
		p->row_pairs = larger(p->row_pairs, (r.count + 1) / 2);
	}
	const size_t size = lines * p->row_pairs * sizeof(*p->rows);
	p->below = calloc(lines, sizeof(*p->below));
	p->rows = aligned_alloc(16, size);
	if (!p->below || !p->rows)
		return 0;
	memset(p->rows, 0, size);
	for (int i = 0; i < lines; i++) {
		weigh_rows(a, 2 * i, &r);
		pair_rows(&r, &p->below[i], p->rows + i * p->row_pairs);
	}
	return 1;
}

static int
reserve_planes(Planes *p)
{
	const int rows = (p->out_h + 1) & ~1, size = p->stride * rows;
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
	p->sums = calloc(4 * (p->w + BLOCK), sizeof(*p->sums));
	return p->sums && make_rows(p, &y) && make_units(p, &x);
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
		.blocks = (out_w + BLOCK - 1) / BLOCK, .stride = 16 * MARK_WORDS(out_w) };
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
	free(p->below);
	free(p->rows);
	free(p->units);
	free(p->spans);
	free(p->sums);
	free(p);
}

Vp8Planes
planes_view(const Planes *p)
{
	return (Vp8Planes) { p->y, p->u, p->v, p->stride };
}

const uint16_t *
planes_marks(const Planes *p)
{
	return p->marks;
}

/* ---- Updates ---- */

/* The new samples of a side of `to` which are at least partly above source
 * samples from start to end, on a side of `from` */
static Window
samples_above(int start, int end, int from, int to)
{
	const int last = between(1, (end * to + from - 1) / from, to);
	return (Window) { between(0, start * to / from, last - 1), last };
}

/* The next bytes that are not zero, from `start` on */
static Window
next_marks(const uint8_t *marks, int start, int end)
{
	uint64_t eight = 0;
	for (; start + 8 <= end; start += 8) {
		memcpy(&eight, marks + start, 8);
		if (eight)
			break;
	}
	while (start < end && !marks[start])
		start++;
	int behind = start;
	while (behind < end && marks[behind])
		behind++;
	return (Window) { start, behind };
}

/* Blocks from start to end */
enum { MOST_RUNS = MOST_SAMPLES / 8 / 2 + 1 };

/* Find the blocks above changed pixels. Returns the number of runs. */
static int
find_blocks(const Planes *p, const uint8_t *eights, int start, int end, Window out[MOST_RUNS])
{
	int count = 0, done = 0;
	for (Window r = { .end = start }; (r = next_marks(eights, r.end, end)).start < r.end && count < MOST_RUNS;) {
		const Window columns = samples_above(8 * r.start, between(0, 8 * r.end, p->w), p->w, p->out_w);
		const int from = larger(columns.start / BLOCK, done), to = (columns.end + BLOCK - 1) / BLOCK;
		if (from >= to)
			continue;
		done = to;
		if (count && out[count - 1].end == from)
			out[count - 1].end = to;
		else
			out[count++] = (Window) { from, to };
	}
	return count;
}

/* Compute all blocks of new rows y and y + 1 above changed pixels. */
static void
update_rows(Planes *p, int y, const Canvas *canvas, Rect changed, const uint16_t *marks)
{
	const int words = MARK_WORDS(p->w);
	const Words inside = words_of(changed.x, changed.x + changed.w);
	const Window rows = samples_above(y, between(0, y + 2, p->out_h), p->out_h, p->h);
	const int top = larger(rows.start, changed.y), bottom = between(0, rows.end, changed.y + changed.h);
	if (top >= bottom)
		return;
	uint16_t line[MARK_WORDS(MOST_SAMPLES)];
	join_marks(marks + top * words, words, bottom - top, inside, line);
	/* A byte of marks stands for eight pixels. */
	Window runs[MOST_RUNS];
	const int count = find_blocks(p, (const uint8_t *) line, 2 * inside.start, 2 * inside.end, runs);
	if (p->copies) {
		const uint8_t *const first = canvas->p + y * canvas->stride, *const second = y + 1 < p->h ? first + canvas->stride : first;
		for (int i = 0; i < count; i++)
			(canvas->indexed ? copy_indices : copy_words)(p, first, second, y, runs[i].start, runs[i].end);
		return;
	}
	/* Reading a sum takes long right after it was written. */
	for (int i = 0; i < count; i++)
		(canvas->indexed ? sum_indices : sum_words)(p, y, canvas, (Window) { p->spans[runs[i].start].start, p->spans[runs[i].end - 1].end });
	for (int i = 0; i < count; i++)
		(p->terms == 1 ? reduce_near_columns : reduce_far_columns)(p, y, runs[i].start, runs[i].end);
}

Rect
planes_update(Planes *p, const uint8_t *canvas, const uint32_t *colors, Rect changed, const uint16_t *marks)
{
	if (rect_empty(changed))
		return (Rect) { 0 };
	if (colors)
		memcpy(palette, colors, sizeof(palette));
	const Canvas source = { canvas, colors ? p->w : 4 * p->w, colors != NULL };
	const Window rows = samples_above(changed.y, changed.y + changed.h, p->h, p->out_h);
	const int start = rows.start & ~1, words = MARK_WORDS(p->out_w);
	for (int y = start; y < rows.end; y += 2) {
		memset(p->marks + y * words, 0, 4 * words);
		update_rows(p, y, &source, changed, marks);
	}
	/* The row and the columns behind an odd size don't count. */
	const int bottom = between(0, (rows.end + 1) & ~1, p->out_h), rest = p->out_w % 16;
	for (int y = start; rest && y < bottom; y++)
		p->marks[(y + 1) * words - 1] &= (1 << rest) - 1;
	return marked_rect(p->marks, words, (Rect) { 0, start, p->out_w, bottom - start });
}
