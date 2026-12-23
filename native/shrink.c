#include "shrink.h"
#include <stdlib.h>
#include <string.h>
#include "simd.h"

enum {
	ROW_ONE = 128,             /* the sum of the weights of the rows */
	COLUMN_ONE = 1 << 14,
};

/* Two adjacent source pixels, or rows, with their weights. The second one
 * may be behind the end, with the weight zero. */
typedef struct {
	int32_t offset;
	int16_t weight[2];
} Pair;

struct Shrink {
	int w, h, out_w, out_h;
	int half;
	/* Each output row and column has the same number of pairs. */
	int row_pairs, column_pairs;
	Pair *rows, *columns;
	int16_t *sums;             /* a row of source pixels, 16 bits per channel */
};

/* ---- Changed pixels ---- */

typedef struct {
	vec first, last;           /* columns */
	int top, bottom;
} Changes;

static Changes
no_changes(void)
{
	return (Changes) { wasm_i32x4_splat(-1), wasm_i32x4_splat(0), -1, 0 };
}

/* Store four pixels. same becomes zero in lanes which changed. */
INLINE vec
put(uint32_t *dst, vec pixels, vec x, vec same, Changes *c)
{
	const vec equal = wasm_i32x4_eq(pixels, wasm_v128_load(dst));
	wasm_v128_store(dst, pixels);
	c->first = wasm_u32x4_min(c->first, wasm_v128_or(x, equal));
	c->last = wasm_i32x4_max(c->last, wasm_v128_andnot(x, equal));
	return wasm_v128_and(same, equal);
}

INLINE void
end_row(Changes *c, vec same, int y)
{
	if (wasm_i32x4_all_true(same))
		return;
	if (c->top < 0)
		c->top = y;
	c->bottom = y + 1;
}

static Rect
bounds(const Changes *c)
{
	if (c->top < 0)
		return (Rect) { 0 };
	uint32_t first[4], last[4];
	wasm_v128_store(first, c->first);
	wasm_v128_store(last, c->last);
	uint32_t x0 = first[0], x1 = last[0];
	for (int i = 1; i < 4; i++) {
		if (first[i] < x0)
			x0 = first[i];
		if (last[i] > x1)
			x1 = last[i];
	}
	return (Rect) { x0, c->top, x1 + 1 - x0, c->bottom - c->top };
}

#define COLUMNS(x) wasm_i32x4_add(wasm_i32x4_splat(x), wasm_i32x4_const(0, 1, 2, 3))

/* ---- Same size ---- */

static void
copy_row(const uint32_t *src, uint32_t *dst, int x, int end, int y, Changes *c)
{
	const vec four = wasm_i32x4_const_splat(4);
	vec at = COLUMNS(x), same = wasm_i32x4_splat(-1);
	for (; x + 4 <= end; x += 4) {
		same = put(dst + x, wasm_v128_load(src + x), at, same, c);
		at = wasm_i32x4_add(at, four);
	}
	if (x < end) {
		uint32_t new[4] = { 0 }, old[4] = { 0 };
		memcpy(new, src + x, 4 * (end - x));
		memcpy(old, dst + x, 4 * (end - x));
		same = put(old, wasm_v128_load(new), at, same, c);
		memcpy(dst + x, old, 4 * (end - x));
	}
	end_row(c, same, y);
}

Rect
copy_update(const uint8_t *src, int w, Rect r, uint8_t *canvas)
{
	Changes c = no_changes();
	for (int y = r.y; y < r.y + r.h; y++)
		copy_row((const uint32_t *) src + y * w, (uint32_t *) canvas + y * w, r.x, r.x + r.w, y, &c);
	return bounds(&c);
}

/* ---- Half size ---- */

typedef struct {
	vec low, alpha, twice, table, quarter;
} HalfConstants;

/* Four pixels from two rows of eight. */
INLINE vec
half4(const uint32_t *a, const uint32_t *b, const HalfConstants *k)
{
	const vec a0 = wasm_v128_load(a), a1 = wasm_v128_load(a + 4);
	const vec b0 = wasm_v128_load(b), b1 = wasm_v128_load(b + 4);
	/* Sums of blue and red, then of green and alpha. */
	const vec e0 = wasm_i16x8_add(wasm_v128_and(a0, k->low), wasm_v128_and(b0, k->low));
	const vec e1 = wasm_i16x8_add(wasm_v128_and(a1, k->low), wasm_v128_and(b1, k->low));
	const vec o0 = wasm_i16x8_add(wasm_u16x8_shr(a0, 8), wasm_u16x8_shr(b0, 8));
	const vec o1 = wasm_i16x8_add(wasm_u16x8_shr(a1, 8), wasm_u16x8_shr(b1, 8));
	vec even = wasm_i16x8_add(wasm_i32x4_shuffle(e0, e1, 0, 2, 4, 6), wasm_i32x4_shuffle(e0, e1, 1, 3, 5, 7));
	vec odd = wasm_i16x8_add(wasm_i32x4_shuffle(o0, o1, 0, 2, 4, 6), wasm_i32x4_shuffle(o0, o1, 1, 3, 5, 7));
	/* The sum of the alphas is 255n for n opaque pixels, so its low byte is
	 * -n. Multiply the colors by 1/n, rounded. */
	vec n = wasm_i8x16_swizzle(odd, k->alpha);
	n = wasm_i8x16_add(wasm_i8x16_add(n, n), k->twice);
	const vec factor = wasm_i8x16_swizzle(k->table, n);
	even = wasm_i16x8_q15mulr_sat(even, factor);
	odd = wasm_i16x8_q15mulr_sat(odd, wasm_i16x8_shuffle(factor, k->quarter, 0, 9, 2, 11, 4, 13, 6, 15));
	return wasm_v128_or(even, wasm_i16x8_shl(odd, 8));
}

static void
half_row(const uint32_t *a, const uint32_t *b, uint32_t *dst, int x, int end, int y, Changes *c)
{
	const HalfConstants k = {
		.low = SPLAT16(0xff),
		.alpha = KEPT8(2, 2, 2, 2, 6, 6, 6, 6, 10, 10, 10, 10, 14, 14, 14, 14),
		.twice = KEPT8(8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9, 8, 9),
		.table = KEPT16(8192, 10923, 16384, 32767, 0, 0, 0, 0),
		.quarter = SPLAT16(8192),
	};
	const vec four = SPLAT32(4);
	vec at = COLUMNS(x), same = wasm_i32x4_splat(-1);
	for (; x + 4 <= end; x += 4) {
		same = put(dst + x, half4(a + 2 * x, b + 2 * x, &k), at, same, c);
		at = wasm_i32x4_add(at, four);
	}
	if (x < end) {
		uint32_t top[8] = { 0 }, bottom[8] = { 0 }, old[4] = { 0 };
		memcpy(top, a + 2 * x, 8 * (end - x));
		memcpy(bottom, b + 2 * x, 8 * (end - x));
		memcpy(old, dst + x, 4 * (end - x));
		same = put(old, half4(top, bottom, &k), at, same, c);
		memcpy(dst + x, old, 4 * (end - x));
	}
	end_row(c, same, y);
}

/* ---- Other sizes ---- */

/* Add two weighted rows. Opaque pixels are at most 255 * ROW_ONE. */
static void
add_rows(const uint32_t *a, const uint32_t *b, const int16_t weight[2], int16_t *sums, int n, int first)
{
	const vec wa = wasm_i16x8_splat(weight[0]), wb = wasm_i16x8_splat(weight[1]);
	for (int i = 0; i < n; i += 4) {
		const vec pa = wasm_v128_load(a + i), pb = wasm_v128_load(b + i);
		vec low = wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(pa), wa),
			wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(pb), wb));
		vec high = wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(pa), wa),
			wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(pb), wb));
		if (!first) {
			low = wasm_i16x8_add(low, wasm_v128_load(sums + 4 * i));
			high = wasm_i16x8_add(high, wasm_v128_load(sums + 4 * i + 8));
		}
		wasm_v128_store(sums + 4 * i, low);
		wasm_v128_store(sums + 4 * i + 8, high);
	}
}

typedef struct {
	vec full, scale, round, low;
} AreaConstants;

/* One pixel as four integers. The sums have the factor ROW_ONE * COLUMN_ONE. */
INLINE vec
column(const int16_t *sums, const Pair *p, int pairs, const AreaConstants *k)
{
	vec total = wasm_i32x4_const_splat(0);
	for (int i = 0; i < pairs; i++, p++) {
		const vec both = wasm_v128_load((const char *) sums + p->offset);
		const vec channels = zip_low16(both, wasm_i64x2_shuffle(both, both, 1, 1));
		total = wasm_i32x4_add(total, wasm_i32x4_dot_i16x8(channels, wasm_v128_load32_splat(p->weight)));
	}
	/* The colors are divided by the share of opaque pixels. Without any, the
	 * product is not a number, and its low byte is zero. */
	const vec f = wasm_f32x4_convert_i32x4(total);
	const vec inverse = wasm_f32x4_div(k->full, wasm_i32x4_shuffle(f, f, 3, 3, 3, 3));
	const vec factor = wasm_i32x4_shuffle(inverse, k->scale, 0, 1, 2, 7);
	return wasm_v128_and(wasm_f32x4_add(wasm_f32x4_mul(f, factor), k->round), k->low);
}

/* A transparent pixel has no color. */
INLINE vec
clean(vec pixels)
{
	const vec zero = wasm_i32x4_const_splat(0);
	return wasm_v128_andnot(pixels, wasm_i32x4_eq(wasm_u32x4_shr(pixels, 24), zero));
}

static void
area_row(const int16_t *sums, const Pair *p, int pairs, uint32_t *dst, int x, int end, int y, Changes *c)
{
	const AreaConstants k = {
		.full = SPLATF(255),
		.scale = SPLATF(1.f / ROW_ONE / COLUMN_ONE),
		/* Adding this leaves the rounded number in the low bits. */
		.round = SPLATF(3 << 22),
		.low = SPLAT32(0xff),
	};
	const vec four = SPLAT32(4);
	vec at = COLUMNS(x), same = wasm_i32x4_splat(-1);
	p += x * pairs;
#define COLUMN(i) column(sums, p + (i) * pairs, pairs, &k)
	for (; x + 4 <= end; x += 4, p += 4 * pairs) {
		const vec low = wasm_i16x8_narrow_i32x4(COLUMN(0), COLUMN(1));
		const vec high = wasm_i16x8_narrow_i32x4(COLUMN(2), COLUMN(3));
		same = put(dst + x, clean(wasm_u8x16_narrow_i16x8(low, high)), at, same, c);
		at = wasm_i32x4_add(at, four);
	}
	if (x < end) {
		uint32_t new[4] = { 0 }, old[4] = { 0 };
		for (int i = 0; i < end - x; i++) {
			const vec v = COLUMN(i), half = wasm_i16x8_narrow_i32x4(v, v);
			wasm_v128_store32_lane(new + i, wasm_u8x16_narrow_i16x8(half, half), 0);
		}
		memcpy(old, dst + x, 4 * (end - x));
		same = put(old, clean(wasm_v128_load(new)), at, same, c);
		memcpy(dst + x, old, 4 * (end - x));
	}
#undef COLUMN
	end_row(c, same, y);
}

/* The weights of the source pixels below each new one. They are rounded so
 * that their sum is exact. Returns the number of pairs, or 0. */
static int
make_pairs(Pair **out, int src, int dst, int grid, int one)
{
	const int samples = grid && src > 2 * dst ? 2 : 0;
	int most = 0;
	for (int pass = 0; pass < 2; pass++) {
		for (int i = 0; i < dst; i++) {
			const int left = i * src, right = left + src;
			int pairs = 0, previous = 0, open = -1;
			for (int j = left / dst; j * dst < right; j++) {
				const int covered = ((j + 1) * dst < right ? (j + 1) * dst : right) - left;
				int sum;
				if (samples) {
					/* A sample on a boundary belongs to both sides. */
					const int t = covered * samples, rest = t % src * 2;
					sum = (2 * (t / src) + (rest > src ? 2 : rest == src)) * one / (2 * samples);
				}
				else
					sum = (covered * one + src / 2) / src;
				const int weight = sum - previous;
				previous = sum;
				if (!weight)
					continue;
				if (open < 0 || j > open + 1) {
					open = j;
					pairs++;
				}
				if (pass) {
					Pair *p = &(*out)[i * most + pairs - 1];
					p->offset = open;
					p->weight[j - open] = weight;
				}
			}
			if (pass)
				for (int k = pairs; k < most; k++)
					(*out)[i * most + k] = (Pair) { .offset = (*out)[i * most].offset };
			else if (pairs > most)
				most = pairs;
		}
		if (!pass && !(*out = calloc(dst * most, sizeof(Pair))))
			return 0;
	}
	return most;
}

Shrink *
shrink_new(int w, int h, int out_w, int out_h, int grid)
{
	Shrink *s = calloc(1, sizeof(*s));
	if (!s)
		return NULL;
	*s = (Shrink) { .w = w, .h = h, .out_w = out_w, .out_h = out_h,
		.half = w == 2 * out_w && h == 2 * out_h };
	if (s->half)
		return s;
	s->row_pairs = make_pairs(&s->rows, h, out_h, grid, ROW_ONE);
	s->column_pairs = make_pairs(&s->columns, w, out_w, grid, COLUMN_ONE);
	/* The last vectors of a row can pass its end. */
	s->sums = calloc(4 * w + 32, sizeof(*s->sums));
	if (!s->row_pairs || !s->column_pairs || !s->sums) {
		shrink_free(s);
		return NULL;
	}
	for (int i = 0; i < s->out_w * s->column_pairs; i++)
		s->columns[i].offset *= 4 * sizeof(*s->sums);
	return s;
}

void
shrink_free(Shrink *s)
{
	if (!s)
		return;
	free(s->rows);
	free(s->columns);
	free(s->sums);
	free(s);
}

Rect
shrink_update(Shrink *s, const uint8_t *src, Rect r, uint8_t *canvas)
{
	const uint32_t *const pixels = (const uint32_t *) src;
	uint32_t *const out = (uint32_t *) canvas;
	const int w = s->w, out_w = s->out_w;
	Changes c = no_changes();
	if (rect_empty(r))
		return bounds(&c);
	/* All new pixels which are at least partly above the changed ones. */
	const int x0 = r.x * out_w / w & ~3, x1 = ((r.x + r.w) * out_w + w - 1) / w;
	const int y0 = r.y * s->out_h / s->h, y1 = ((r.y + r.h) * s->out_h + s->h - 1) / s->h;
	for (int y = y0; y < y1; y++) {
		if (s->half) {
			half_row(pixels + 2 * y * w, pixels + (2 * y + 1) * w, out + y * out_w, x0, x1, y, &c);
			continue;
		}
		const int from = s->columns[x0 * s->column_pairs].offset / 8 & ~3;
		const int to = (x1 * w + out_w - 1) / out_w;
		for (int i = 0; i < s->row_pairs; i++) {
			const Pair *p = &s->rows[y * s->row_pairs + i];
			if (i && !p->weight[0] && !p->weight[1])
				continue;
			const uint32_t *row = pixels + p->offset * w + from;
			add_rows(row, p->weight[1] ? row + w : row, p->weight, s->sums + 4 * from, to - from, !i);
		}
		area_row(s->sums, s->columns, s->column_pairs, out + y * out_w, x0, x1, y, &c);
	}
	return bounds(&c);
}
