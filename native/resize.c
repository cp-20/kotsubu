#include "resize.h"
#include <stdlib.h>
#include <string.h>
#include "geometry.h"
#include "lanczos.h"
#include "simd.h"

/* Adding up rows takes few instructions, because it treats all channels of
 * all pixels in the same way. Adding up columns also has to look up weights
 * and rearrange channels. Each source row is part of at most two rows of an
 * area average, so that kernel adds up rows first, and then the columns of
 * these sums. With Lanczos, a source row is part of six new rows or more, so
 * the columns come first. */

enum {
	LANCZOS_ONE = 1 << 14,
	/* 16-bit sums can hold 257 opaque rows. add_clear_row needs some room. */
	OPAQUE_ONE = 257, CLEAR_ONE = 254,
};

typedef struct {
	int src, dst;
	int one;                   /* the sum of the weights of a new pixel */
	int samples;               /* per new pixel, or zero for all */
} Areas;

struct Filter {
	int w, h, out_w, out_h;
	int orientation, alpha;
	enum { COPY, HALF, AREA, LANCZOS } way;
	Areas x, y;
	Lanczos across, down;
	Pair *columns, *rows;      /* the same number for each new pixel */
	int column_pairs, row_pairs;

	int fed;                   /* source rows */
	int next;                  /* the next one to use */
	int done;                  /* new rows */
	uint8_t *line;             /* a new row, before it is oriented */
	int update;                /* note what differs from the old picture */
	Rect changed;

	uint8_t *held;             /* HALF: the first row of an incomplete pair */
	int16_t *sums;             /* AREA: of rows */
	int started, clear;        /* AREA: if there are sums, or any pixels which are not opaque */
	int16_t *wide;             /* LANCZOS: a source row */
	int16_t *kept;             /* LANCZOS: the last rows with reduced columns */
	int first, room;           /* LANCZOS: the first of these, and how many fit */
	size_t kept_stride;
};

/* ---- Weights ---- */

/* The sum of the weights of the source pixels up to j, for new pixel i. A new
 * pixel is src units long, and a source pixel dst units. */
static int
area_share(const Areas *a, int i, int j)
{
	const int end = (j + 1) * a->dst - i * a->src;
	const int covered = end < a->src ? end : a->src;
	if (covered <= 0)
		return 0;
	if (!a->samples)
		return (covered * a->one + a->src / 2) / a->src;
	/* A sample on a boundary belongs to both sides. */
	const int t = covered * a->samples, rest = t % a->src * 2;
	return (2 * (t / a->src) + (rest > a->src ? 2 : rest == a->src)) * a->one / (2 * a->samples);
}

static int
area_start(const Areas *a, int i)
{
	return i * a->src / a->dst;
}

static int
area_end(const Areas *a, int i)
{
	return ((i + 1) * a->src + a->dst - 1) / a->dst;
}

/* The weights are exact if their sum may be large enough. */
static Areas
area_axis(int src, int dst, int grid, int most, int large)
{
	Areas axis = { .src = src, .dst = dst, .samples = grid && src > 2 * dst ? 2 : 0 };
	const int exact = axis.samples ? 2 * axis.samples : src / common_divisor(src, dst);
	axis.one = exact > most ? most : large ? most / exact * exact : exact;
	return axis;
}

/* Write the weights of the source pixels of new pixel i, leaving out pairs
 * that have none. Returns the number of pairs. */
static int
area_pairs(const Areas *a, int i, Pair *out, int most)
{
	int pairs = 0, previous = 0, open = -1;
	const int end = area_end(a, i);
	for (int j = area_start(a, i); j < end; j++) {
		const int sum = area_share(a, i, j), weight = sum - previous;
		previous = sum;
		if (!weight)
			continue;
		if (open < 0 || j > open + 1) {
			open = j;
			pairs++;
			if (out)
				out[pairs - 1] = (Pair) { .offset = j };
		}
		if (out)
			out[pairs - 1].weight[j - open] = weight;
	}
	if (out)
		for (int k = pairs; k < most; k++)
			out[k] = (Pair) { .offset = out[0].offset };
	return pairs;
}

/* A table like that from lanczos_table() */
static int
area_table(const Areas *a, Pair **out)
{
	int most = 0;
	for (int i = 0; i < a->dst; i++) {
		const int n = area_pairs(a, i, NULL, 0);
		if (n > most)
			most = n;
	}
	if (!(*out = calloc((a->dst + 3 & ~3) * most, sizeof(Pair))))
		return 0;
	for (int i = 0; i < a->dst; i++)
		area_pairs(a, i, *out + i * most, most);
	return most;
}

/* ---- Kernels ---- */

/* The channels of a new pixel as the weighted sum of 16-bit pixels */
INLINE vec
column(const int16_t *row, const Pair *p, int pairs, vec total)
{
	do {
		const vec both = wasm_v128_load((const char *) row + p->offset);
		const vec channels = zip_low16(both, high_halves(both, both));
		total = wasm_i32x4_add(total, wasm_i32x4_dot_i16x8(channels, wasm_v128_load32_splat(p->weight)));
		p++;
	} while (--pairs);
	return total;
}

/* Converts sums of products to pixels. */
typedef struct {
	vec scale, full, zero, round, low;
} Finish;

#define FINISH(factor) { \
	.scale = wasm_f32x4_splat(factor), \
	.full = SPLATF(255), \
	.zero = wasm_i32x4_const(0, 0, 0, 0), \
	.round = SPLATF(3 << 22), /* leaves the rounded number in the low bits */ \
	.low = SPLAT32(0xffff), \
}

INLINE vec
opaque_pixel(vec sums, const Finish *k)
{
	return wasm_v128_and(wasm_f32x4_add(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(sums), k->scale), k->round), k->low);
}

/* Divides the colors by the share of what is not transparent. Without any,
 * the quotient is not a number or infinite, and clear_hidden() removes it. */
INLINE vec
clear_pixel(vec sums, const Finish *k)
{
	const vec f = wasm_f32x4_convert_i32x4(sums);
	const vec inverse = wasm_f32x4_div(k->full, wasm_i32x4_shuffle(f, f, 3, 3, 3, 3));
	const vec v = wasm_f32x4_mul(f, wasm_i32x4_shuffle(inverse, k->scale, 0, 1, 2, 7));
	return wasm_v128_and(wasm_f32x4_add(wasm_f32x4_pmin(k->full, wasm_f32x4_pmax(k->zero, v)), k->round), k->low);
}

INLINE vec
narrow_pixels(vec a, vec b, vec c, vec d)
{
	return wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(a, b), wasm_i16x8_narrow_i32x4(c, d));
}

INLINE vec
clear_hidden(vec pixels)
{
	return wasm_v128_andnot(pixels, wasm_i32x4_eq(wasm_u32x4_shr(pixels, 24), wasm_i32x4_const(0, 0, 0, 0)));
}

/* ---- Half size ---- */

typedef struct {
	vec low, two, opaque;
} HalfConstants;

/* Four pixels from two rows of eight */
INLINE vec
half4(vec a0, vec a1, vec b0, vec b1, const HalfConstants *k)
{
	/* Sums of blue and red, then of green and alpha */
	const vec e0 = wasm_i16x8_add(wasm_v128_and(a0, k->low), wasm_v128_and(b0, k->low));
	const vec e1 = wasm_i16x8_add(wasm_v128_and(a1, k->low), wasm_v128_and(b1, k->low));
	const vec o0 = wasm_i16x8_add(wasm_u16x8_shr(a0, 8), wasm_u16x8_shr(b0, 8));
	const vec o1 = wasm_i16x8_add(wasm_u16x8_shr(a1, 8), wasm_u16x8_shr(b1, 8));
	vec even = wasm_i16x8_add(wasm_i32x4_shuffle(e0, e1, 0, 2, 4, 6), wasm_i32x4_shuffle(e0, e1, 1, 3, 5, 7));
	vec odd = wasm_i16x8_add(wasm_i32x4_shuffle(o0, o1, 0, 2, 4, 6), wasm_i32x4_shuffle(o0, o1, 1, 3, 5, 7));
	even = wasm_u16x8_shr(wasm_i16x8_add(even, k->two), 2);
	odd = wasm_u16x8_shr(wasm_i16x8_add(odd, k->two), 2);
	return wasm_v128_or(even, wasm_i16x8_shl(odd, 8));
}

STEP void
half_opaque(const uint8_t *a, const uint8_t *b, uint8_t *out, int n)
{
	const HalfConstants k = { SPLAT16(0xff), SPLAT16(2), SPLAT32(0xff000000) };
	for (; n > 0; n -= 4, a += 32, b += 32, out += 16)
		wasm_v128_store(out, half4(wasm_v128_load(a), wasm_v128_load(a + 16),
			wasm_v128_load(b), wasm_v128_load(b + 16), &k));
}

/* Colors times alpha for two pixels in the low or high half, minus 32768 */
#define LOW_ALPHA KEPT8(3, -1, 3, -1, 3, -1, 3, -1, 7, -1, 7, -1, 7, -1, 7, -1)
#define HIGH_ALPHA KEPT8(11, -1, 11, -1, 11, -1, 11, -1, 15, -1, 15, -1, 15, -1, 15, -1)

STEP void
half_clear(const uint8_t *a, const uint8_t *b, uint8_t *out, int n)
{
	const HalfConstants k = { SPLAT16(0xff), SPLAT16(2), SPLAT32(0xff000000) };
	const Finish finish = FINISH(1.f / (4 * 255));
	const vec low = LOW_ALPHA, high = HIGH_ALPHA, flip = SPLAT16(-32768);
	const vec ones = SPLAT16(1), bias = SPLAT32(4 * 32768);
	for (; n > 0; n -= 4, a += 32, b += 32, out += 16) {
		const vec a0 = wasm_v128_load(a), a1 = wasm_v128_load(a + 16);
		const vec b0 = wasm_v128_load(b), b1 = wasm_v128_load(b + 16);
		const vec all = wasm_v128_and(wasm_v128_and(a0, a1), wasm_v128_and(b0, b1));
		if (wasm_i32x4_all_true(wasm_u32x4_ge(all, k.opaque))) {
			wasm_v128_store(out, half4(a0, a1, b0, b1, &k));
			continue;
		}
		if (!wasm_v128_any_true(wasm_v128_and(wasm_v128_or(wasm_v128_or(a0, a1), wasm_v128_or(b0, b1)), k.opaque))) {
			wasm_v128_store(out, finish.zero);
			continue;
		}
		/* Each vector has the two source pixels of two rows. */
		const vec four[4] = { low_halves(a0, b0), high_halves(a0, b0), low_halves(a1, b1), high_halves(a1, b1) };
		vec v[4];
		for (int i = 0; i < 4; i++) {
			const vec x = wasm_v128_or(four[i], k.opaque);
			const vec p = wasm_v128_xor(wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(x), wasm_i8x16_swizzle(four[i], low)), flip);
			const vec q = wasm_v128_xor(wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(x), wasm_i8x16_swizzle(four[i], high)), flip);
			const vec sums = wasm_i32x4_add(wasm_i32x4_dot_i16x8(zip_low16(p, q), ones),
				wasm_i32x4_dot_i16x8(zip_high16(p, q), ones));
			v[i] = clear_pixel(wasm_i32x4_add(sums, bias), &finish);
		}
		wasm_v128_store(out, clear_hidden(narrow_pixels(v[0], v[1], v[2], v[3])));
	}
}

/* ---- Areas ---- */

/* Add n rows with weights to the sums of 16 bits. These start at -32768, for
 * the signed products in column(). */
INLINE void
add_rows(const uint8_t *const *rows, const int16_t *weights, int n, int16_t *sums, int w, int start)
{
	const uint8_t *a = rows[0], *b = rows[n > 1 ? 1 : 0], *c = rows[n > 2 ? 2 : 0], *d = rows[n > 2 ? 3 : 0];
	const vec wa = wasm_i16x8_splat(weights[0]), wb = wasm_i16x8_splat(weights[n > 1 ? 1 : 0]);
	const vec wc = wasm_i16x8_splat(weights[n > 2 ? 2 : 0]), wd = wasm_i16x8_splat(weights[n > 2 ? 3 : 0]);
	const vec bias = SPLAT16(-32768);
#define ADD(p, weight) do { \
		const vec v = wasm_v128_load(p); \
		low = wasm_i16x8_add(low, wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(v), weight)); \
		high = wasm_i16x8_add(high, wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(v), weight)); \
	} while (0)
	for (; w > 0; w -= 4) {
		vec low = bias, high = bias;
		if (!start) {
			low = wasm_v128_load(sums);
			high = wasm_v128_load(sums + 8);
		}
		ADD(a, wa);
		a += 16;
		if (n > 1) {
			ADD(b, wb);
			b += 16;
		}
		if (n > 2) {
			ADD(c, wc);
			c += 16;
			ADD(d, wd);
			d += 16;
		}
		wasm_v128_store(sums, low);
		wasm_v128_store(sums + 8, high);
		sums += 16;
	}
#undef ADD
}

STEP void
add_one_row(const uint8_t *const *rows, const int16_t *weights, int16_t *sums, int w, int start)
{
	add_rows(rows, weights, 1, sums, w, start);
}

STEP void
add_two_rows(const uint8_t *const *rows, const int16_t *weights, int16_t *sums, int w, int start)
{
	add_rows(rows, weights, 2, sums, w, start);
}

STEP void
add_four_rows(const uint8_t *const *rows, const int16_t *weights, int16_t *sums, int w, int start)
{
	add_rows(rows, weights, 4, sums, w, start);
}

/* The same for a row in which some pixels are translucent, or transparent
 * with a hidden color. It adds color * alpha / 255. */
STEP void
add_clear_row(const uint8_t *const *rows, const int16_t *weights, int16_t *sums, int w, int start)
{
	const uint8_t *row = rows[0];
	const int factor = (weights[0] * 65536 / 255 + 1) / 2;
	const vec opaque = SPLAT32(0xff000000), flip = SPLAT16(-32768), k = wasm_i16x8_splat(factor);
	const vec low_alpha = LOW_ALPHA, high_alpha = HIGH_ALPHA;
	const vec bias = wasm_i16x8_splat(start ? factor - 32768 : factor);
	for (; w > 0; w -= 4, row += 16, sums += 16) {
		const vec v = wasm_v128_load(row), full = wasm_v128_or(v, opaque);
		vec low = wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(full), wasm_i8x16_swizzle(v, low_alpha));
		vec high = wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(full), wasm_i8x16_swizzle(v, high_alpha));
		/* The products need all 16 bits, but this multiplies signed ones. */
		low = wasm_i16x8_add(wasm_i16x8_q15mulr_sat(wasm_v128_xor(low, flip), k), bias);
		high = wasm_i16x8_add(wasm_i16x8_q15mulr_sat(wasm_v128_xor(high, flip), k), bias);
		if (!start) {
			low = wasm_i16x8_add(low, wasm_v128_load(sums));
			high = wasm_i16x8_add(high, wasm_v128_load(sums + 8));
		}
		wasm_v128_store(sums, low);
		wasm_v128_store(sums + 8, high);
	}
}

typedef void AddRows(const uint8_t *const *, const int16_t *, int16_t *, int, int);

/* Kernels read and write four pixels at a time. Copy the last ones, because
 * nothing may follow them. */
static void
add_group(Filter *f, AddRows *add, const uint8_t *const *rows, const int16_t *weights, int n)
{
	const int whole = f->w & ~3, rest = f->w & 3;
	add(rows, weights, f->sums, whole, !f->started);
	if (rest) {
		uint32_t tails[4][4] = { 0 };
		const uint8_t *ends[4] = { 0 };
		for (int i = 0; i < n; i++) {
			memcpy(tails[i], rows[i] + 4 * whole, 4 * rest);
			ends[i] = (const uint8_t *) tails[i];
		}
		add(ends, weights, f->sums + 4 * whole, 4, !f->started);
	}
	f->started = 1;
}

enum { OPAQUE, HIDDEN, TRANSLUCENT };

/* HIDDEN means that all pixels are opaque or zero. */
STEP int
row_kind(const uint8_t *row, int w)
{
	const vec opaque = SPLAT32(0xff000000), zero = wasm_i32x4_const(0, 0, 0, 0);
	vec all = opaque;
	int x = 0;
	for (; x + 4 <= w; x += 4)
		all = wasm_v128_and(all, wasm_v128_load(row + 4 * x));
	uint32_t rest[4] = { 0 };
	memcpy(rest, row + 4 * x, 4 * (w - x));
	int clear = !wasm_i32x4_all_true(wasm_i32x4_eq(all, opaque));
	for (int i = 0; i < w - x; i++)
		clear |= rest[i] < 0xff000000;
	if (!clear)
		return OPAQUE;
#define PLAIN(v) wasm_i32x4_all_true(wasm_v128_or(wasm_i32x4_eq(v, zero), wasm_u32x4_ge(v, opaque)))
	for (x = 0; x + 4 <= w; x += 4) {
		const vec v = wasm_v128_load(row + 4 * x);
		if (!PLAIN(v))
			return TRANSLUCENT;
	}
	const vec v = wasm_v128_load(rest);
	return PLAIN(v) ? HIDDEN : TRANSLUCENT;
#undef PLAIN
}

/* Add the next n rows, all of which belong to the next new one. */
static void
add_window(Filter *f, const uint8_t *row, size_t stride, int n)
{
	const uint8_t *rows[4];
	int16_t weights[4];
	int count = 0, previous = area_share(&f->y, f->done, f->next - 1);
	for (int i = 0; i < n; i++, row += stride) {
		const int share = area_share(&f->y, f->done, f->next + i), weight = share - previous;
		previous = share;
		if (!weight)
			continue;
		rows[count] = row;
		weights[count] = weight;
		if (f->alpha) {
			const int kind = row_kind(row, f->w);
			f->clear |= kind != OPAQUE;
			if (kind == TRANSLUCENT) {
				add_group(f, add_clear_row, rows + count, weights + count, 1);
				continue;
			}
		}
		if (++count == 4) {
			add_group(f, add_four_rows, rows, weights, 4);
			count = 0;
		}
	}
	if (count == 3) {
		rows[3] = rows[0];
		weights[3] = 0;
		add_group(f, add_four_rows, rows, weights, 4);
	}
	else if (count)
		add_group(f, count == 2 ? add_two_rows : add_one_row, rows, weights, count);
}

INLINE void
finish_columns(const int16_t *sums, const Pair *p, int pairs, float scale, int bias, uint8_t *line, int n, int clear)
{
	const Finish k = FINISH(scale);
	const vec start = wasm_i32x4_splat(bias), opaque = SPLAT32(0xff000000);
#define COLUMN(i) column(sums, p + (i) * pairs, pairs, start)
	for (; n > 0; n -= 4, p += 4 * pairs, line += 16) {
		if (clear)
			wasm_v128_store(line, clear_hidden(narrow_pixels(clear_pixel(COLUMN(0), &k), clear_pixel(COLUMN(1), &k),
				clear_pixel(COLUMN(2), &k), clear_pixel(COLUMN(3), &k))));
		else
			wasm_v128_store(line, wasm_v128_or(narrow_pixels(opaque_pixel(COLUMN(0), &k), opaque_pixel(COLUMN(1), &k),
				opaque_pixel(COLUMN(2), &k), opaque_pixel(COLUMN(3), &k)), opaque));
	}
#undef COLUMN
}

STEP void
finish_opaque(const int16_t *sums, const Pair *p, int pairs, float scale, int bias, uint8_t *line, int n)
{
	finish_columns(sums, p, pairs, scale, bias, line, n, 0);
}

STEP void
finish_clear(const int16_t *sums, const Pair *p, int pairs, float scale, int bias, uint8_t *line, int n)
{
	finish_columns(sums, p, pairs, scale, bias, line, n, 1);
}

/* ---- Lanczos ---- */

/* 16-bit pixels: colors, or colors times alpha minus 32768 */
STEP void
widen(const uint8_t *row, int16_t *out, int w, int alpha)
{
	const vec opaque = SPLAT32(0xff000000), flip = SPLAT16(-32768);
	const vec low_alpha = LOW_ALPHA, high_alpha = HIGH_ALPHA;
	for (; w > 0; w -= 4, row += 16, out += 16) {
		vec v;
		if (w >= 4)
			v = wasm_v128_load(row);
		else {
			uint32_t rest[4] = { 0 };
			memcpy(rest, row, 4 * w);
			v = wasm_v128_load(rest);
		}
		const vec full = wasm_v128_or(v, opaque);
		vec low = wasm_u16x8_extend_low_u8x16(full), high = wasm_u16x8_extend_high_u8x16(full);
		if (alpha) {
			low = wasm_v128_xor(wasm_i16x8_mul(low, wasm_i8x16_swizzle(v, low_alpha)), flip);
			high = wasm_v128_xor(wasm_i16x8_mul(high, wasm_i8x16_swizzle(v, high_alpha)), flip);
		}
		wasm_v128_store(out, low);
		wasm_v128_store(out + 8, high);
	}
}

/* Reduce the columns. The results have 6 more bits than colors, or a quarter
 * of the products with alpha. */
STEP void
lanczos_columns(const int16_t *wide, const Pair *p, int pairs, int16_t *out, int n, int alpha)
{
	const vec start = wasm_i32x4_splat(alpha ? 32768 * LANCZOS_ONE + (1 << 15) : 1 << 7);
	const int shift = alpha ? 16 : 8;
	for (; n > 0; n -= 2, p += 2 * pairs, out += 8) {
		const vec a = column(wide, p, pairs, start), b = column(wide, p + pairs, pairs, start);
		wasm_v128_store(out, wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(a, shift), wasm_i32x4_shr(b, shift)));
	}
}

STEP void
lanczos_rows(const int16_t *rows, size_t stride, const Pair *p, int pairs, uint8_t *line, int n, int alpha)
{
	const Finish k = FINISH(alpha ? 1.f / (255 * 4096) : 1.f / (64 * LANCZOS_ONE));
	const vec opaque = SPLAT32(0xff000000);
	for (; n > 0; n -= 4, rows += 16, line += 16) {
		vec a = k.zero, b = a, c = a, d = a;
		const int16_t *at = rows;
		for (int i = 0; i < pairs; i++) {
			const vec weight = wasm_v128_load32_splat(p[i].weight);
			const vec t0 = wasm_v128_load(at), t1 = wasm_v128_load(at + 8);
			at += stride;
			const vec u0 = wasm_v128_load(at), u1 = wasm_v128_load(at + 8);
			at += stride;
			a = wasm_i32x4_add(a, wasm_i32x4_dot_i16x8(zip_low16(t0, u0), weight));
			b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(zip_high16(t0, u0), weight));
			c = wasm_i32x4_add(c, wasm_i32x4_dot_i16x8(zip_low16(t1, u1), weight));
			d = wasm_i32x4_add(d, wasm_i32x4_dot_i16x8(zip_high16(t1, u1), weight));
		}
		if (alpha)
			wasm_v128_store(line, clear_hidden(narrow_pixels(clear_pixel(a, &k), clear_pixel(b, &k),
				clear_pixel(c, &k), clear_pixel(d, &k))));
		else {
			/* The lobes of the kernel can leave the range. Narrowing clips. */
			const vec round = wasm_i32x4_splat(1 << 19);
			a = wasm_i32x4_shr(wasm_i32x4_add(a, round), 20);
			b = wasm_i32x4_shr(wasm_i32x4_add(b, round), 20);
			c = wasm_i32x4_shr(wasm_i32x4_add(c, round), 20);
			d = wasm_i32x4_shr(wasm_i32x4_add(d, round), 20);
			wasm_v128_store(line, wasm_v128_or(narrow_pixels(a, b, c, d), opaque));
		}
	}
}

/* ---- Pictures ---- */

/* Add the pixels of a row which differ to the rectangle of changes. */
static void
note_changes(Filter *f, const uint32_t *row, const uint32_t *old, int start, int step)
{
	int a = 0, b = f->out_w - 1;
	while (step == 1 && a + 3 <= b && wasm_i32x4_all_true(wasm_i32x4_eq(wasm_v128_load(row + a), wasm_v128_load(old + a))))
		a += 4;
	while (a <= b && row[a] == old[a * step])
		a++;
	while (a < b && row[b] == old[b * step])
		b--;
	if (a > b)
		return;
	const int width = f->orientation >= 5 ? f->out_h : f->out_w;
	const int from = start + a * step, to = start + b * step;
	f->changed = rect_join(f->changed, rect_join((Rect) { from % width, from / width, 1, 1 },
		(Rect) { to % width, to / width, 1, 1 }));
}

/* Copy a finished row to its place. */
static void
place(Filter *f, const uint8_t *row, uint8_t *out)
{
	const int y = f->done++, w = f->out_w, h = f->out_h, up = h - 1 - y;
	int start, step;
	switch (f->orientation) {
	case 2: start = y * w + w - 1; step = -1; break;
	case 3: start = up * w + w - 1; step = -1; break;
	case 4: start = up * w; step = 1; break;
	case 5: start = y; step = h; break;
	case 6: start = up; step = h; break;
	case 7: start = (w - 1) * h + up; step = -h; break;
	case 8: start = (w - 1) * h + y; step = -h; break;
	default: start = y * w; step = 1;
	}
	const uint32_t *const from = (const uint32_t *) row;
	uint32_t *to = (uint32_t *) out + start;
	if (f->update)
		note_changes(f, from, to, start, step);
	if (step == 1)
		memcpy(to, from, 4 * w);
	else
		for (int x = 0; x < w; x++, to += step)
			*to = from[x];
}

static void
half_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	const int whole = f->out_w & ~3, rest = f->out_w & 3;
	void (*const half)(const uint8_t *, const uint8_t *, uint8_t *, int) = f->alpha ? half_clear : half_opaque;
	while (count) {
		const uint8_t *a = rows, *b = rows + stride;
		if (f->fed & 1) {
			a = f->held;
			b = rows;
		}
		else if (count == 1) {
			memcpy(f->held, rows, 4 * f->w);
			f->fed++;
			return;
		}
		const int used = f->fed & 1 ? 1 : 2;
		f->fed += used;
		count -= used;
		rows += used * stride;
		half(a, b, f->line, whole);
		if (rest) {
			uint32_t tails[2][8] = { 0 };
			memcpy(tails[0], a + 8 * whole, 8 * rest);
			memcpy(tails[1], b + 8 * whole, 8 * rest);
			half((uint8_t *) tails[0], (uint8_t *) tails[1], f->line + 4 * whole, 4);
		}
		place(f, f->line, out);
	}
}

static void
area_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	const int from = f->fed, all = from + count;
	while (f->done < f->out_h && f->next < all) {
		const int end = area_end(&f->y, f->done), last = end < all ? end : all;
		add_window(f, rows + (f->next - from) * stride, stride, last - f->next);
		f->next = last;
		if (last < end)
			break;
		(f->clear ? finish_clear : finish_opaque)(f->sums, f->columns, f->column_pairs,
			1.f / (f->y.one * f->x.one), 32768 * f->x.one, f->line, f->out_w);
		place(f, f->line, out);
		f->started = f->clear = 0;
		/* The last row can also be part of the next one. */
		f->next = area_start(&f->y, f->done);
	}
	f->fed = all;
}

static void
lanczos_picture_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	for (; count; count--, rows += stride) {
		if (f->fed - f->first == f->room) {
			/* Move the rows which are still necessary to the start. */
			const int start = f->rows[f->done * f->row_pairs].offset, n = f->fed - start;
			memmove(f->kept, f->kept + (start - f->first) * f->kept_stride, n * f->kept_stride * sizeof(*f->kept));
			f->first = start;
		}
		widen(rows, f->wide, f->w, f->alpha);
		lanczos_columns(f->wide, f->columns, f->column_pairs, f->kept + (f->fed - f->first) * f->kept_stride,
			f->out_w, f->alpha);
		f->fed++;
		while (f->done < f->out_h && lanczos_end(&f->down, f->done) <= f->fed) {
			const Pair *p = f->rows + f->done * f->row_pairs;
			lanczos_rows(f->kept + (p->offset - f->first) * f->kept_stride, f->kept_stride,
				p, f->row_pairs, f->line, f->out_w, f->alpha);
			place(f, f->line, out);
		}
	}
}

void
resize_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	if (count > f->h - f->fed)
		count = f->h - f->fed;
	if (f->way == HALF)
		half_rows(f, rows, stride, count, out);
	else if (f->way == AREA)
		area_rows(f, rows, stride, count, out);
	else if (f->way == LANCZOS)
		lanczos_picture_rows(f, rows, stride, count, out);
	else
		for (; count; count--, f->fed++, rows += stride)
			place(f, rows, out);
}

void
resize_frame(Filter *f, const uint8_t *pixels, uint8_t *out)
{
	f->fed = f->next = f->done = f->first = 0;
	resize_rows(f, pixels, 4 * f->w, f->h, out);
}

Rect
resize_update(Filter *f, const uint8_t *pixels, uint8_t *picture)
{
	f->update = 1;
	f->changed = (Rect) { 0 };
	resize_frame(f, pixels, picture);
	f->update = 0;
	return f->changed;
}

static int
allocate(Filter *f, int pad_x, int pad_y, enum Kernel kernel)
{
	const int w = f->w, h = f->h, out_w = f->out_w, out_h = f->out_h;
	const size_t padded = out_w + 3 & ~3;
	if (w == out_w && h == out_h && !pad_x && !pad_y) {
		f->way = COPY;
		return 1;
	}
	if (!(f->line = malloc(4 * padded)))
		return 0;
	if (kernel != KERNEL_LANCZOS && w == 2 * out_w && h == 2 * out_h) {
		f->way = HALF;
		return !!(f->held = malloc(4 * w));
	}
	if (kernel != KERNEL_LANCZOS) {
		f->way = AREA;
		f->x = area_axis(w, out_w, kernel == KERNEL_GRID, LANCZOS_ONE, 0);
		f->y = area_axis(h, out_h, kernel == KERNEL_GRID, f->alpha ? CLEAR_ONE : OPAQUE_ONE, f->alpha);
		f->column_pairs = area_table(&f->x, &f->columns);
		/* Columns can use a pixel behind the last one, with the weight zero. */
		f->sums = calloc((w + 3 & ~3) + 2, 4 * sizeof(*f->sums));
	}
	else {
		f->way = LANCZOS;
		/* The centers of the new pixels depend on the true extent. */
		f->across = lanczos_axis(w, out_w, 8 * w - pad_x, 8 * out_w, 0, LANCZOS_ONE);
		f->down = lanczos_axis(h, out_h, 8 * h - pad_y, 8 * out_h, 0, LANCZOS_ONE);
		f->column_pairs = lanczos_table(&f->across, &f->columns);
		f->row_pairs = lanczos_table(&f->down, &f->rows);
		f->wide = calloc((w + 3 & ~3) + 2, 4 * sizeof(*f->wide));
		/* With some more room than necessary, moving the rows is rare. What
		 * follows them may be read with the weight zero. */
		f->room = 3 * f->row_pairs;
		f->kept_stride = 4 * padded;
		f->kept = malloc((f->room + 2 * f->row_pairs) * f->kept_stride * sizeof(*f->kept));
		if (!f->row_pairs || !f->wide || !f->kept)
			return 0;
	}
	for (int i = 0; i < out_w * f->column_pairs; i++)
		f->columns[i].offset *= 4 * sizeof(int16_t);
	return f->column_pairs && (f->sums || f->wide);
}

Filter *
resize_new(int w, int h, int out_w, int out_h, int orientation, int alpha, int pad_x, int pad_y, enum Kernel kernel)
{
	/* It's proven that this is true for all pictures that the readers accept,
	 * see Sizes in Claims.lean. So do not add other conditions here. The resizer
	 * needs memory for a few rows only, whatever the number of pixels. */
	if (!resizable(w, h, out_w, out_h, orientation, pad_x, pad_y))
		return NULL;
	Filter *f = calloc(1, sizeof(*f));
	if (!f)
		return NULL;
	*f = (Filter) { .w = w, .h = h, .out_w = out_w, .out_h = out_h, .orientation = orientation, .alpha = !!alpha };
	if (!allocate(f, pad_x, pad_y, kernel)) {
		resize_free(f);
		return NULL;
	}
	return f;
}

void
resize_free(Filter *f)
{
	if (!f)
		return;
	free(f->columns);
	free(f->rows);
	free(f->line);
	free(f->held);
	free(f->sums);
	free(f->wide);
	free(f->kept);
	free(f);
}
