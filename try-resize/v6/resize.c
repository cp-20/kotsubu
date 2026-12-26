#include "resize.h"
#include <stdlib.h>
#include <string.h>
#include "areas.h"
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
	/* The largest sums of the weights for area averages. With these, those of
	 * columns are exact. Sums of rows have 16 bits, which can hold 257 opaque
	 * rows. add_clear_row needs some room. */
	COLUMNS_MOST = 1 << 14, OPAQUE_MOST = 257, CLEAR_MOST = 254,
};

/* ---- Kernels ---- */

/* The channels of a new pixel: the weighted sum of 16-bit pixels, which are
 * those of a row of w pixels. Its pairs are the next ones at *at, in a table
 * with `all` of them. */
INLINE vec
column(const int16_t *row, int w, const Pair *table, uint32_t all, const Pair **at, int pairs, vec total)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(row, WIDE_ROW(w)) && all <= 1 << 25 && object(table, sizeof(Pair) * all))
	needs(PLACED(table, all, w, 8) && pairs >= 1 && pairs <= MOST_PAIRS && pairs <= all)
	needs(object(at, sizeof(*at)) && NEXT_ENTRIES(*at, pairs, table, all))
	writes(pointer(*at))
	gives(points(*at, before(*at) + pairs))
)
{
	const Pair *p = *at;
	(void) w, (void) table, (void) all; /* only for the promise */
	WALKS(p);
	do
	LOOP(
		writes(p, pairs, total)
		keeps(pairs >= 1 && pairs <= entered(pairs) && WALKED(p, sizeof(Pair) * (entered(pairs) - pairs)))
		lessens(pairs)
	)
	{
		AGAIN(p);
		const vec both = any_of(p, wasm_v128_load((const char *) row + p->offset));
		const vec channels = zip_low16(both, high_halves(both, both));
		total = wasm_i32x4_add(total, wasm_i32x4_dot_i16x8(channels, wasm_v128_load32_splat(p->weight)));
		p++;
	} while (--pairs);
	*at = p;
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

/* A transparent pixel has no color. */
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

/* From two rows of 2 * n pixels to one, where n is a multiple of four. The
 * first row can be a copy in `held`. If that is NULL, the second one begins
 * `stride` bytes behind the first one. */
#define HALVES_ROWS(rows, held, stride, out, n) PROMISE( \
	needs((n) >= 0 && (n) <= MOST_SAMPLES / 2 && (n) % 4 == 0 && (stride) <= 1 << 16 && object(out, 4 * (n))) \
	needs((held) ? object(held, 8 * (n)) && object(rows, 8 * (n)) : object(rows, (stride) + 8 * (n))) \
	writes(whole(out)) \
)
#define HALF_LOOP LOOP( \
	writes(n, a, b, out, whole(out)) \
	keeps(n >= 0 && n <= entered(n) && n % 4 == 0 && WALKED(a, 8 * (entered(n) - n)) && \
		WALKED(b, 8 * (entered(n) - n)) && WALKED(out, 4 * (entered(n) - n))) \
	lessens(n) \
)

STEP void
half_opaque(const uint8_t *rows, const uint8_t *held, size_t stride, uint8_t *out, int n)
HALVES_ROWS(rows, held, stride, out, n)
{
	const uint8_t *a = held ? held : rows, *b = held ? rows : rows + stride;
	const HalfConstants k = { SPLAT16(0xff), SPLAT16(2), SPLAT32(0xff000000) };
	WALKS(a);
	WALKS(b);
	WALKS(out);
	for (; n > 0; n -= 4, a += 32, b += 32, out += 16)
	HALF_LOOP
	{
		AGAIN(a);
		AGAIN(b);
		AGAIN(out);
		wasm_v128_store(out, half4(wasm_v128_load(a), wasm_v128_load(a + 16),
			wasm_v128_load(b), wasm_v128_load(b + 16), &k));
	}
}

/* Colors times alpha for two pixels in the low or high half, minus 32768 */
#define LOW_ALPHA KEPT8(3, -1, 3, -1, 3, -1, 3, -1, 7, -1, 7, -1, 7, -1, 7, -1)
#define HIGH_ALPHA KEPT8(11, -1, 11, -1, 11, -1, 11, -1, 15, -1, 15, -1, 15, -1, 15, -1)

/* Proof: any-loads */
STEP void
half_clear(const uint8_t *rows, const uint8_t *held, size_t stride, uint8_t *out, int n)
HALVES_ROWS(rows, held, stride, out, n)
{
	const uint8_t *a = held ? held : rows, *b = held ? rows : rows + stride;
	const HalfConstants k = { SPLAT16(0xff), SPLAT16(2), SPLAT32(0xff000000) };
	const Finish finish = FINISH(1.f / (4 * 255));
	const vec low = LOW_ALPHA, high = HIGH_ALPHA, flip = SPLAT16(-32768);
	const vec ones = SPLAT16(1), bias = SPLAT32(4 * 32768);
	WALKS(a);
	WALKS(b);
	WALKS(out);
	for (; n > 0; n -= 4, a += 32, b += 32, out += 16)
	HALF_LOOP
	{
		AGAIN(a);
		AGAIN(b);
		AGAIN(out);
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
		for (int i = 0; i < 4; i++)
		COUNTS(i, 4, whole(v))
		{
			const vec x = wasm_v128_or(four[i], k.opaque);
			const vec p = wasm_v128_xor(wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(x), pick(four[i], low)), flip);
			const vec q = wasm_v128_xor(wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(x), pick(four[i], high)), flip);
			const vec sums = wasm_i32x4_add(wasm_i32x4_dot_i16x8(zip_low16(p, q), ones),
				wasm_i32x4_dot_i16x8(zip_high16(p, q), ones));
			v[i] = clear_pixel(wasm_i32x4_add(sums, bias), &finish);
		}
		wasm_v128_store(out, clear_hidden(narrow_pixels(v[0], v[1], v[2], v[3])));
	}
}

/* ---- Areas ---- */

/* The promise of the functions which add up to four rows with weights to the
 * sums of 16 bits. The rows begin at these offsets. */
#define ADDS_ROWS(rows, at, weights, sums, w) PROMISE(ADDING_ROWS(rows, at, weights, sums, w))
#define ADDING_ROWS(rows, at, weights, sums, w) \
	needs((w) >= 0 && (w) <= MOST_SAMPLES && (w) % 4 == 0 && object(at, 4 * sizeof(*(at))) && object(weights, 4 * sizeof(*(weights)))) \
	needs((at)[0] <= 1 << 29 && (at)[1] <= 1 << 29 && (at)[2] <= 1 << 29 && (at)[3] <= 1 << 29) \
	needs(object(rows, LARGER(LARGER((at)[0], (at)[1]), LARGER((at)[2], (at)[3])) + 4 * (w)) && object(sums, 8 * (w))) \
	writes(whole(sums))
#define LARGER(a, b) ((a) > (b) ? (a) : (b))

/* Add n rows. The sums start at -32768, for the signed products in column(). */
INLINE void
add_rows(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int n, int16_t *sums, int w, int start, int mask)
{
	const uint8_t *a = rows + at[0], *b = rows + at[n > 1 ? 1 : 0], *c = rows + at[n > 2 ? 2 : 0], *d = rows + at[n > 2 ? 3 : 0];
	const vec wa = wasm_i16x8_splat(weights[0]), wb = wasm_i16x8_splat(weights[n > 1 ? 1 : 0]);
	const vec wc = wasm_i16x8_splat(weights[n > 2 ? 2 : 0]), wd = wasm_i16x8_splat(weights[n > 2 ? 3 : 0]);
	const vec bias = SPLAT16(-32768);
#define ADD(p, weight) do { \
		const vec pixels = wasm_v128_load(p); \
		const vec v = mask ? wasm_v128_and(pixels, wasm_i32x4_shr(pixels, 31)) : pixels; \
		low = wasm_i16x8_add(low, wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(v), weight)); \
		high = wasm_i16x8_add(high, wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(v), weight)); \
	} while (0)
	WALKS(a);
	WALKS(b);
	WALKS(c);
	WALKS(d);
	WALKS(sums);
#define WAY (entered(w) - w)
	for (; w > 0; w -= 4)
	LOOP(
		writes(w, a, b, c, d, sums, whole(sums))
		keeps(w >= 0 && w <= entered(w) && w % 4 == 0 && WALKED(a, 4 * WAY) && WALKED(b, n > 1 ? 4 * WAY : 0) &&
			WALKED(c, n > 2 ? 4 * WAY : 0) && WALKED(d, n > 2 ? 4 * WAY : 0) && WALKED(sums, 8 * WAY))
		lessens(w)
	)
	{
		AGAIN(a);
		AGAIN(b);
		AGAIN(c);
		AGAIN(d);
		AGAIN(sums);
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
#undef WAY
#undef ADD
}

STEP void
add_one_row(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int16_t *sums, int w, int start)
ADDS_ROWS(rows, at, weights, sums, w)
{
	add_rows(rows, at, weights, 1, sums, w, start, 0);
}

/* The alpha bits are all zero or all one. Use the very same products
 * as for transparent black. Rounding them can change the palette. */
STEP void
add_masked_row(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int16_t *sums, int w, int start)
ADDS_ROWS(rows, at, weights, sums, w)
{
	add_rows(rows, at, weights, 1, sums, w, start, 1);
}

STEP void
add_two_rows(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int16_t *sums, int w, int start)
ADDS_ROWS(rows, at, weights, sums, w)
{
	add_rows(rows, at, weights, 2, sums, w, start, 0);
}

STEP void
add_four_rows(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int16_t *sums, int w, int start)
ADDS_ROWS(rows, at, weights, sums, w)
{
	add_rows(rows, at, weights, 4, sums, w, start, 0);
}

/* A row with some translucent pixels. It adds color * alpha / 255, so many times. */
INLINE void
add_clear(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int16_t *sums, int w, int start, const int again)
{
	const uint8_t *row = rows + at[0];
	const int factor = (weights[0] * 65536 / 255 + 1) / 2;
	const vec opaque = SPLAT32(0xff000000), flip = SPLAT16(-32768), k = wasm_i16x8_splat(factor);
	const vec low_alpha = LOW_ALPHA, high_alpha = HIGH_ALPHA;
	const vec bias = wasm_i16x8_splat((uint32_t) again * factor - (start ? 32768 : 0)), n = wasm_i16x8_splat(again);
	WALKS(row);
	WALKS(sums);
	for (; w > 0; w -= 4, row += 16, sums += 16)
	LOOP(
		writes(w, row, sums, whole(sums))
		keeps(w >= 0 && w <= entered(w) && w % 4 == 0 && WALKED(row, 4 * (entered(w) - w)) && WALKED(sums, 8 * (entered(w) - w)))
		lessens(w)
	)
	{
		AGAIN(row);
		AGAIN(sums);
		const vec v = wasm_v128_load(row), full = wasm_v128_or(v, opaque);
		vec low = wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(full), pick(v, low_alpha));
		vec high = wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(full), pick(v, high_alpha));
		/* The products need all 16 bits, but this multiplies signed ones. */
		low = times(wasm_v128_xor(low, flip), k);
		high = times(wasm_v128_xor(high, flip), k);
		if (again != 1) {
			low = wasm_i16x8_mul(low, n);
			high = wasm_i16x8_mul(high, n);
		}
		low = wasm_i16x8_add(low, bias);
		high = wasm_i16x8_add(high, bias);
		if (!start) {
			low = wasm_i16x8_add(low, wasm_v128_load(sums));
			high = wasm_i16x8_add(high, wasm_v128_load(sums + 8));
		}
		wasm_v128_store(sums, low);
		wasm_v128_store(sums + 8, high);
	}
}

STEP void
add_clear_row(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int16_t *sums, int w, int start)
ADDS_ROWS(rows, at, weights, sums, w)
{
	add_clear(rows, at, weights, sums, w, start, 1);
}

STEP void
add_clear_again(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int16_t *sums, int w, int start, int again)
PROMISE(
	needs(again >= 1 && again <= MOST_SAMPLES)
	ADDING_ROWS(rows, at, weights, sums, w)
)
{
	add_clear(rows, at, weights, sums, w, start, again);
}

enum { MASKED = -1, OPAQUE, HIDDEN, TRANSLUCENT };

static void
add_part(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int n, int clear, int16_t *sums, int w, int start)
{
	if (clear > 1)
		add_clear_again(rows, at, weights, sums, w, start, clear);
	else if (clear == MASKED)
		add_masked_row(rows, at, weights, sums, w, start);
	else if (clear)
		add_clear_row(rows, at, weights, sums, w, start);
	else if (n == 1)
		add_one_row(rows, at, weights, sums, w, start);
	else if (n == 2)
		add_two_rows(rows, at, weights, sums, w, start);
	else
		add_four_rows(rows, at, weights, sums, w, start);
}

/* Up to four rows, which are added up at once */
typedef struct {
	int n;
	int row[4];                /* their numbers */
	int16_t weight[4];
	int sum;                   /* of the weights */
} Group;
#define GROUP(g, count) (CHOSEN(g, 0, count) && CHOSEN(g, 1, count) && CHOSEN(g, 2, count) && CHOSEN(g, 3, count) && (g).sum >= 0)
#define CHOSEN(g, i, count) ((g).row[i] >= 0 && (g).row[i] < (count))
/* What the proofs have to know about a filter for areas */
#define AREA_FILTER(f) (object(f, sizeof(Filter)) && FILTER_SIZES(f) && (f)->way == WAY_AREA && object((f)->sums, WIDE_ROW((f)->w)))

/* Kernels read and write four pixels at a time. Copy the last ones, because
 * nothing may follow them. clear: how many times to add a translucent
 * row, MASKED for hidden colors, or 0 for the other rows. */
static void
add_group(Filter *f, const uint8_t *rows, size_t stride, int count, const Group *g, int clear)
PROMISE(
	needs(AREA_FILTER(f) && AREA_TOTAL(f) && count >= 1 && SOURCE_ROWS(rows, stride, count, f->w))
	needs(object(g, sizeof(*g)) && GROUP(*g, count) && (g->n == 1 || g->n == 2 || g->n == 4) && g->sum <= f->y.most - f->total)
	needs(clear >= MASKED && clear <= MOST_SAMPLES)
	writes(whole(f->sums), f->total)
	gives(f->total == before(f->total) + before(g->sum))
)
{
	const int whole = f->w & ~3, rest = f->w & 3, start = !f->total;
	const uint32_t at[4] = { row_offset(g->row[0], count, stride), row_offset(g->row[1], count, stride),
		row_offset(g->row[2], count, stride), row_offset(g->row[3], count, stride) };
	add_part(rows, at, g->weight, g->n, clear, f->sums, whole, start);
	if (rest) {
		uint32_t tails[4][4] = { 0 };
		for (int i = 0; i < 4; i++)
		COUNTS(i, 4, whole(tails))
			memcpy(tails[i], rows + at[i] + 4 * whole, 4 * rest);
		const uint32_t their[4] = { 0, sizeof(tails[0]), 2 * sizeof(tails[0]), 3 * sizeof(tails[0]) };
		add_part((const uint8_t *) tails, their, g->weight, g->n, clear, f->sums + 4 * whole, 4, start);
	}
	f->total += g->sum;
}

/* HIDDEN means that all pixels are opaque or zero. MASKED rows also
 * have only 0 and 255 for alpha, but need to discard hidden colors. */
STEP int
row_kind(const uint8_t *row, int w)
PROMISE(needs(w >= 1 && w <= MOST_SAMPLES && object(row, 4 * w)) writes())
{
	const vec opaque = SPLAT32(0xff000000), zero = wasm_i32x4_const(0, 0, 0, 0);
	/* Most rows are opaque. Stop at the first group that isn't. */
	int x = 0, clear = 0;
	for (; x + 16 <= w; x += 16)
	COUNTS(x, w)
	{
		const uint8_t *const p = row + 4 * x;
		const vec ab = wasm_v128_and(wasm_v128_load(p), wasm_v128_load(p + 16));
		const vec cd = wasm_v128_and(wasm_v128_load(p + 32), wasm_v128_load(p + 48));
		if (!wasm_i32x4_all_true(wasm_u32x4_ge(wasm_v128_and(ab, cd), opaque)))
			break;
	}
	vec hidden = zero;
	for (; x + 4 <= w; x += 4)
	COUNTS(x, w, clear, hidden)
	{
		const vec v = wasm_v128_load(row + 4 * x), full = wasm_u32x4_ge(v, opaque);
		const vec empty = wasm_i32x4_eq(wasm_v128_and(v, opaque), zero);
		if (!wasm_i32x4_all_true(wasm_v128_or(empty, full)))
			return TRANSLUCENT;
		clear |= !wasm_i32x4_all_true(full);
		hidden = wasm_v128_or(hidden, wasm_v128_and(empty, v));
	}
	for (; x < w; x++)
	COUNTS(x, w, clear, hidden)
	{
		uint32_t pixel;
		memcpy(&pixel, row + 4 * x, sizeof(pixel));
		if (pixel >= 0xff000000)
			continue;
		if (pixel > 0xffffff)
			return TRANSLUCENT;
		clear = 1;
		hidden = wasm_v128_or(hidden, wasm_u32x4_splat(pixel));
	}
	return !clear ? OPAQUE : wasm_v128_any_true(hidden) ? MASKED : HIDDEN;
}

/* Add n rows from `first` on, all of which belong to the next new one. */
static void
add_window(Filter *f, const uint8_t *rows, size_t stride, int count, int first, int n)
PROMISE(
	needs(AREA_FILTER(f) && AREA_TOTAL(f) && f->done >= 0 && f->done < f->out_h && SOURCE_ROWS(rows, stride, count, f->w))
	needs(first >= 0 && n >= 1 && n <= count && first <= count - n && f->next >= 0 && f->next <= f->h - n)
	writes(whole(f->sums), f->total, f->clear)
	gives(AREA_TOTAL(f))
)
{
	Group group = { .row = { first, first, first, first } };
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, whole(&group), whole(f->sums), f->total, f->clear)
		keeps(i >= 0 && i <= n && group.n >= 0 && group.n < 4 && GROUP(group, count))
		keeps(f->total >= 0 && f->total <= f->y.most && group.sum <= f->y.most - f->total)
		lessens(n - i)
	)
	{
		const int row = first + i, weight = areas_weight(&f->y, f->done, f->next + i, f->total + group.sum);
		if (!weight)
			continue;
		if (f->alpha) {
			const int kind = row_kind(rows + row_offset(row, count, stride), f->w);
			f->clear |= kind != OPAQUE;
			if (kind == TRANSLUCENT || kind == MASKED) {
				const Group one = { 1, { row, row, row, row }, { weight }, weight };
				add_group(f, rows, stride, count, &one, kind == MASKED ? MASKED : 1);
				continue;
			}
		}
		group.row[group.n] = row;
		group.weight[group.n] = weight;
		group.sum += weight;
		if (++group.n == 4) {
			add_group(f, rows, stride, count, &group, 0);
			group.n = group.sum = 0;
		}
	}
	if (group.n == 3)
		group.weight[group.n++] = 0;
	if (group.n)
		add_group(f, rows, stride, count, &group, 0);
}

/* Add the next n rows, all of which are the same and belong to the next new one. */
static void
add_same_rows(Filter *f, const uint8_t *row, int kind, int n)
PROMISE(
	needs(AREA_FILTER(f) && AREA_TOTAL(f) && f->done >= 0 && f->done < f->out_h && object(row, 4 * f->w))
	needs(n >= 1 && n <= f->h && f->next >= 0 && f->next <= f->h - n)
	writes(whole(f->sums), f->total, f->clear)
	gives(AREA_TOTAL(f))
)
{
	for (int i = 0; i < n;)
	LOOP(
		writes(i, whole(f->sums), f->total, f->clear)
		keeps(i >= 0 && i <= n && AREA_TOTAL(f))
		lessens(n - i)
	)
	{
		/* All rows have the same weight, except for those at the ends. */
		const int weight = areas_weight(&f->y, f->done, f->next + i, f->total);
		int equal = 1, sum = weight;
		for (i++; i < n; i++, equal++)
		LOOP(
			writes(i, equal, sum)
			keeps(i > entered(i) - 1 && i <= n && equal >= 1 && equal <= i && sum >= 0 && sum <= f->y.most - f->total)
			lessens(n - i)
		)
		{
			const int next = areas_weight(&f->y, f->done, f->next + i, f->total + sum);
			if (kind == TRANSLUCENT && next != weight)
				break;
			sum += next;
		}
		/* A row without weight can't make the new one transparent. */
		if (!sum)
			continue;
		f->clear |= kind != OPAQUE;
		const Group group = { 1, { 0 }, { kind == TRANSLUCENT ? weight : sum }, sum };
		add_group(f, row, 0, 1, &group, kind == TRANSLUCENT ? equal : kind == MASKED ? MASKED : 0);
	}
}

INLINE vec
finished_pixel(vec sums, const Finish *k, int clear)
{
	return clear ? clear_pixel(sums, k) : opaque_pixel(sums, k);
}

#define NEW_ROW(f) object((f)->line, 4 * PADDED((f)->out_w))
#define AREA_COLUMNS(f) (AREA_FILTER(f) && AREA_TOTAL(f) && FILTER_COLUMNS(f) && NEW_ROW(f))

INLINE void
finish_columns(const Filter *f, int clear, int pairs)
PROMISE(needs(AREA_COLUMNS(f) && pairs == f->column_pairs) writes(whole(f->line)))
{
	const int16_t *const sums = f->sums;
	const Pair *const table = f->columns, *at = table;
	const int n = f->out_w, sum = areas_sum(&f->x);
	const uint32_t all = product(PADDED(n), pairs);
	uint8_t *line = f->line;
	const Finish k = FINISH(1.f / (f->total * sum));
	const vec start = wasm_i32x4_splat(32768 * sum), opaque = SPLAT32(0xff000000);
	(void) product(0, pairs);
	WALKS(at);
	WALKS(line);
	for (int x = 0; x < n; x += 4, line += 16)
	LOOP(
		writes(x, at, line, whole(line))
		keeps(x >= 0 && x % 4 == 0 && x <= PADDED(n) && WALKED(at, sizeof(Pair) * PRODUCT(x, pairs)) && WALKED(line, 4 * x))
		lessens(PADDED(n) - x)
	)
	{
		inside(x, 4, PADDED(n), pairs);
		AGAIN(at);
		AGAIN(line);
#define NEXT_PIXEL finished_pixel(column(sums, f->w, table, all, &at, pairs, start), &k, clear)
		const vec a = NEXT_PIXEL, b = NEXT_PIXEL, c = NEXT_PIXEL, d = NEXT_PIXEL, pixels = narrow_pixels(a, b, c, d);
#undef NEXT_PIXEL
		wasm_v128_store(line, clear ? clear_hidden(pixels) : wasm_v128_or(pixels, opaque));
	}
}

INLINE void
finish_area(const Filter *f, int clear)
PROMISE(needs(AREA_COLUMNS(f)) writes(whole(f->line)))
{
	/* Each pair is one dot product. Give the compiler a fixed number
	 * of them for the usual reductions. */
	switch (f->column_pairs) {
	case 1: finish_columns(f, clear, 1); break;
	case 2: finish_columns(f, clear, 2); break;
	case 3: finish_columns(f, clear, 3); break;
	default: finish_columns(f, clear, f->column_pairs);
	}
}

STEP void
finish_opaque(const Filter *f)
PROMISE(needs(AREA_COLUMNS(f)) writes(whole(f->line)))
{
	finish_area(f, 0);
}

STEP void
finish_clear(const Filter *f)
PROMISE(needs(AREA_COLUMNS(f)) writes(whole(f->line)))
{
	finish_area(f, 1);
}

/* ---- Lanczos ---- */

/* Rows of 16 bits have the channels of two pixels next to each other, for the products with
 * two weights: both blues, both greens, and so on. */
#define FIRST_TWO KEPT8(0, -1, 4, -1, 1, -1, 5, -1, 2, -1, 6, -1, 3, -1, 7, -1)
#define LAST_TWO KEPT8(8, -1, 12, -1, 9, -1, 13, -1, 10, -1, 14, -1, 11, -1, 15, -1)
#define FIRST_ALPHA KEPT8(3, -1, 7, -1, 3, -1, 7, -1, 3, -1, 7, -1, 3, -1, 7, -1)
#define LAST_ALPHA KEPT8(11, -1, 15, -1, 11, -1, 15, -1, 11, -1, 15, -1, 11, -1, 15, -1)

/* 16-bit pixels: colors, or colors times alpha minus 32768 */
STEP void
widen(const uint8_t *row, int16_t *out, int w, int alpha)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(row, 4 * w) && object(out, 8 * PADDED(w)))
	writes(whole(out))
)
{
	const vec opaque = SPLAT32(0xff000000), flip = SPLAT16(-32768);
	const vec first = FIRST_TWO, last = LAST_TWO, first_alpha = FIRST_ALPHA, last_alpha = LAST_ALPHA;
	WALKS(row);
	WALKS(out);
	for (; w > 0; w -= 4, out += 16)
	LOOP(
		writes(w, row, out, whole(out))
		keeps(w > -4 && w <= entered(w) && (entered(w) - w) % 4 == 0 &&
			(w <= 0 || (WALKED(row, 4 * (entered(w) - w)) && WALKED(out, 8 * (entered(w) - w)))))
		lessens(w + 3)
	)
	{
		AGAIN(row);
		AGAIN(out);
		vec v;
		if (w >= 4) {
			v = wasm_v128_load(row);
			row += 16;
		}
		else {
			uint32_t rest[4] = { 0 };
			memcpy(rest, row, 4 * w);
			v = wasm_v128_load(rest);
		}
		const vec full = wasm_v128_or(v, opaque);
		vec low = pick(full, first), high = pick(full, last);
		if (alpha) {
			low = wasm_v128_xor(wasm_i16x8_mul(low, pick(v, first_alpha)), flip);
			high = wasm_v128_xor(wasm_i16x8_mul(high, pick(v, last_alpha)), flip);
		}
		wasm_v128_store(out, low);
		wasm_v128_store(out + 8, high);
	}
}

/* ---- Blocks ---- */

typedef struct {
	vec first, last, first_alpha, last_alpha, opaque, flip, ones;
	vec pairs, rest;           /* the colors of four pixels in pairs, and of the last ones in a block */
	vec bias, less;            /* for rounding, see below */
	int bits;                  /* products lose so many */
} Adding;

/* The colors of n pixels in a row, where 4 * i and 4 * i + 2 are in the first number of a
 * pair, and the ones behind them in the second one */
INLINE vec
add_colors(const uint8_t *p, int n, const Adding *k)
{
	vec sum = wasm_u16x8_extadd_pairwise_u8x16(pick(wasm_v128_load(p + 4 * (n - 1 & ~3)), k->rest));
	if (n > 4)
		sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(pick(wasm_v128_load(p), k->pairs)));
	if (n > 8)
		sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(pick(wasm_v128_load(p + 16), k->pairs)));
	return sum;
}

/* Two pixels: colors times alpha minus 32768 */
INLINE vec
add_products(vec v, vec colors, vec alphas, int both, const Adding *k)
{
	const vec products = wasm_v128_xor(wasm_i16x8_mul(pick(wasm_v128_or(v, k->opaque), colors), pick(v, alphas)), k->flip);
	return wasm_i32x4_dot_i16x8(products, both ? k->ones : wasm_u32x4_shr(k->ones, 16));
}

/* Four pixels of a block, or the last ones in it */
INLINE vec
add_four_products(const uint8_t *p, int n, const Adding *k)
{
	const vec v = wasm_v128_load(p), sum = add_products(v, k->first, k->first_alpha, n > 1, k);
	return n > 2 ? wasm_i32x4_add(sum, add_products(v, k->last, k->last_alpha, n > 3, k)) : sum;
}

INLINE vec
add_block_products(const uint8_t *p, int n, const Adding *k)
{
	vec sum = add_four_products(p, n, k);
	if (n > 4)
		sum = wasm_i32x4_add(sum, add_four_products(p + 16, n - 4, k));
	if (n > 8)
		sum = wasm_i32x4_add(sum, add_four_products(p + 32, n - 8, k));
	return sum;
}

INLINE vec
rounded_products(vec sum, const Adding *k)
{
	return wasm_i32x4_shr(wasm_i32x4_add(sum, k->bias), k->bits);
}

/* The sums of two blocks next to each other in each pair */
INLINE vec
join_blocks(vec a, vec b)
{
	return wasm_v128_or(a, wasm_i32x4_shl(b, 16));
}

/* Are 2 * n pixels opaque? Some of them can be looked at twice. */
INLINE int
all_opaque(const uint8_t *p, int n, const Adding *k)
{
	vec all = wasm_v128_load(p + 8 * n - 16);
	for (int i = 0; i < n / 2; i++)
	COUNTS(i, n / 2, all)
		all = wasm_v128_and(all, wasm_v128_load(p + 16 * i));
	return wasm_i32x4_all_true(wasm_u32x4_ge(all, k->opaque));
}

/* The pixels behind a pair of blocks that a load for the last ones can have */
#define BEHIND(n) ((n) == 2 ? 0 : -(n) & 3)

/* Add n pixels of a row to each block, or colors of two rows which are `step` bytes apart.
 * Sums with alpha get the products of a row without the last bits, rounded once. */
INLINE void
add_blocks(const uint8_t *row, size_t step, int16_t *sums, int n, int pairs, int alpha, int bits)
{
	const Adding k = { FIRST_TWO, LAST_TWO, FIRST_ALPHA, LAST_ALPHA, SPLAT32(0xff000000), SPLAT16(-32768), SPLAT16(1),
		KEPT8(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15),
		(n & 3) == 1 ? KEPT8(0, -1, -1, -1, 1, -1, -1, -1, 2, -1, -1, -1, 3, -1, -1, -1)
			: (n & 3) == 2 ? KEPT8(0, 4, -1, -1, 1, 5, -1, -1, 2, 6, -1, -1, 3, 7, -1, -1)
			: (n & 3) == 3 ? KEPT8(0, 4, 8, -1, 1, 5, 9, -1, 2, 6, 10, -1, 3, 7, 11, -1)
			: KEPT8(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15),
		wasm_i32x4_splat(32768 * n + (1 << bits >> 1)), wasm_i16x8_splat((1 << bits >> 1) - 1), bits };
	WALKS(row);
	WALKS(sums);
	for (int i = 0; i < pairs; i++, row += 8 * n, sums += 8)
	LOOP(
		writes(i, row, sums, whole(sums))
		keeps(i >= 0 && i <= pairs && WALKED(row, 8 * n * i) && WALKED(sums, 16 * i))
		lessens(pairs - i)
	)
	{
		AGAIN(row);
		AGAIN(sums);
		vec sum;
		if (alpha && !all_opaque(row, n, &k)) {
			vec a, b;
			if (n == 2) {
				const vec v = wasm_v128_load(row);
				a = add_products(v, k.first, k.first_alpha, 1, &k);
				b = add_products(v, k.last, k.last_alpha, 1, &k);
			}
			else {
				a = add_block_products(row, n, &k);
				b = add_block_products(row + 4 * n, n, &k);
			}
			sum = join_blocks(rounded_products(a, &k), rounded_products(b, &k));
		}
		else {
			if (n == 2) {
				sum = wasm_u16x8_extadd_pairwise_u8x16(pick(wasm_v128_load(row), k.pairs));
				if (step)
					sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(pick(wasm_v128_load(row + step), k.pairs)));
			}
			else {
				vec a = add_colors(row, n, &k), b = add_colors(row + 4 * n, n, &k);
				if (step) {
					a = wasm_i16x8_add(a, add_colors(row + step, n, &k));
					b = wasm_i16x8_add(b, add_colors(row + step + 4 * n, n, &k));
				}
				sum = join_blocks(wasm_i32x4_dot_i16x8(a, k.ones), wasm_i32x4_dot_i16x8(b, k.ones));
			}
			if (!alpha)
				sum = wasm_i16x8_shl(sum, 7 - bits);
			else /* Colors times 255 = 256 - 1, rounded like the products */
				sum = wasm_i16x8_sub(wasm_i16x8_shl(sum, 8 - bits), wasm_u16x8_shr(wasm_i16x8_add(sum, k.less), bits));
		}
		wasm_v128_store(sums, wasm_i16x8_add(wasm_v128_load(sums), sum));
	}
}

/* So many pairs of blocks */
#define MOST_BLOCK_PAIRS (MOST_SAMPLES / 4)
#define ADDS_BLOCKS(name, side, alpha) \
	STEP void \
	name(const uint8_t *row, size_t step, int16_t *sums, int n, int pairs, int bits) \
	PROMISE( \
		needs(n >= 2 && n <= MOST_BLOCK && (side) == n && pairs >= 0 && pairs <= MOST_BLOCK_PAIRS && step <= 1 << 16) \
		needs(object(row, step + 8 * n * pairs + 4 * BEHIND(n)) && object(sums, 16 * pairs) && bits >= 2 && bits <= 7) \
		writes(whole(sums)) \
	) \
	{ \
		(void) n; \
		if (step && !(alpha)) \
			add_blocks(row, step, sums, side, pairs, alpha, bits); \
		else \
			add_blocks(row, 0, sums, side, pairs, alpha, bits); \
	}
ADDS_BLOCKS(add_blocks_of_two, 2, 0)
ADDS_BLOCKS(add_blocks_of_three, 3, 0)
ADDS_BLOCKS(add_blocks_of_four, 4, 0)
ADDS_BLOCKS(add_any_blocks, n, 0)
ADDS_BLOCKS(add_clear_blocks_of_two, 2, 1)
ADDS_BLOCKS(add_clear_blocks_of_three, 3, 1)
ADDS_BLOCKS(add_any_clear_blocks, n, 1)

static void
add_pairs_of_blocks(const uint8_t *row, size_t step, int16_t *sums, int n, int pairs, int alpha, int bits)
PROMISE(
	needs(n >= 2 && n <= MOST_BLOCK && pairs >= 0 && pairs <= MOST_BLOCK_PAIRS && step <= 1 << 16)
	needs(object(row, step + 8 * n * pairs + 4 * BEHIND(n)) && object(sums, 16 * pairs) && bits >= 2 && bits <= 7)
	writes(whole(sums))
)
{
	if (alpha) {
		if (n == 2)
			add_clear_blocks_of_two(row, step, sums, n, pairs, bits);
		else if (n == 3)
			add_clear_blocks_of_three(row, step, sums, n, pairs, bits);
		else
			add_any_clear_blocks(row, step, sums, n, pairs, bits);
	}
	else if (n == 2)
		add_blocks_of_two(row, step, sums, n, pairs, bits);
	else if (n == 3)
		add_blocks_of_three(row, step, sums, n, pairs, bits);
	else if (n == 4)
		add_blocks_of_four(row, step, sums, n, pairs, bits);
	else
		add_any_blocks(row, step, sums, n, pairs, bits);
}

/* What the proofs have to know about a filter for Lanczos */
#define LANCZOS_FILTER(f) (object(f, sizeof(Filter)) && FILTER_SIZES(f) && (f)->way == WAY_LANCZOS && \
	(f)->row_pairs >= 1 && (f)->row_pairs <= MOST_PAIRS && FILTER_BLOCKS(f))
#define LINES(f, rows, n) (PRODUCT(n, PADDED((f)->out_w)) <= 1 << 28 && object(rows, 8 * PRODUCT(n, PADDED((f)->out_w))))

/* Add the first n pixels of a row to a block which lacks some columns: the mean of those that it
 * has counts for all of them. It is rounded like the sums of other blocks. */
static void
add_short_block(const Filter *f, const uint8_t *row, int n, int16_t *sums, int block)
PROMISE(
	needs(LANCZOS_FILTER(f) && f->block.w >= 2 && n >= 1 && n <= MOST_BLOCK && object(row, 4 * n))
	needs(object(sums, BLOCK_ROW(f)) && block >= 0 && block < f->blocks)
	writes(whole(sums))
)
{
	for (int c = 0; c < 4; c++)
	COUNTS(c, 4, whole(sums))
	{
		int sum = 0;
		for (int i = 0; i < n; i++)
		LOOP(writes(i, sum) keeps(i >= 0 && i <= n && sum >= 0 && sum <= 65025 * i) lessens(n - i))
		{
			const uint8_t *const p = row + 4 * i;
			sum += f->alpha ? (c == 3 ? 255 : p[c]) * p[3] : p[c];
		}
		const int parts = f->alpha ? n << f->block.bits : n;
		sums[8 * (block / 2) + 2 * c + block % 2] += (2 * f->block.w * (f->alpha ? sum : sum << (7 - f->block.bits)) + parts) / (2 * parts);
	}
}

/* Add a source row, or two opaque ones, to the blocks from `block` on. These are one or two pairs, some of which
 * can lack columns. */
static void
add_few_blocks(const Filter *f, const uint8_t *row, size_t step, int16_t *sums, int block, int pairs)
PROMISE(
	needs(LANCZOS_FILTER(f) && f->block.w >= 2 && step <= 1 << 16 && object(row, step + 4 * f->w) && object(sums, BLOCK_ROW(f)))
	needs(pairs >= 1 && pairs <= 2 && block >= 0 && block % 2 == 0 && block / 2 + pairs <= (f->blocks + 1) / 2)
	writes(whole(sums))
)
{
	/* The pixels of whole blocks. The others stay empty, and add nothing. */
	enum { ROOM = 4 * MOST_BLOCK + 4 };
	uint32_t whole[2][ROOM] = { 0 };
	const int w = f->w, n = f->block.w;
	for (int i = 0; i < 2 * pairs; i++)
	COUNTS(i, 2 * pairs, whole(whole), whole(sums))
	{
		if (block + i >= f->blocks)
			break;
		const int start = block_start(w, n, f->blocks, block + i), size = between(0, block_start(w, n, f->blocks, block + i + 1) - start, w - start);
		if (size < n) {
			if (size > 0)
				add_short_block(f, row + 4 * start, size, sums, block + i);
			if (size > 0 && step)
				add_short_block(f, row + step + 4 * start, size, sums, block + i);
			continue;
		}
		memcpy(&whole[0][n * i], row + 4 * start, 4 * n);
		if (step)
			memcpy(&whole[1][n * i], row + step + 4 * start, 4 * n);
	}
	add_pairs_of_blocks((const uint8_t *) whole, step ? sizeof(whole[0]) : 0, sums + 4 * block, n, pairs, f->alpha, f->block.bits);
}

/* These blocks lack some rows, and have only so many. Their means count for all rows. */
static void
fill_blocks(const Filter *f, int16_t *sums, int there)
PROMISE(
	needs(LANCZOS_FILTER(f) && f->block.w >= 2 && object(sums, BLOCK_ROW(f)) && there >= 1 && there <= f->block.h)
	writes(whole(sums))
)
{
	const int start = f->alpha ? 32768 : 0, n = BLOCK_ROW(f) / 2;
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(sums))
		sums[i] = (2 * f->block.h * (sums[i] + start) + there) / (2 * there) - start;
}

/* Add a source row to the blocks below it, or two opaque ones which are `step` bytes apart. */
static void
add_to_blocks(const Filter *f, const uint8_t *row, size_t step, int16_t *sums)
PROMISE(
	needs(LANCZOS_FILTER(f) && f->block.w >= 2 && step <= 1 << 16)
	needs(object(row, step + 4 * f->w) && object(sums, BLOCK_ROW(f)))
	writes(whole(sums))
)
{
	/* The first and the last block can lack columns. The loop for many pairs can read some pixels behind them. */
	const int n = f->block.w, bits = f->block.bits, blocks = f->blocks, out = block_out(f->w, n, blocks), first = out ? 2 : 0;
	int last = blocks - (out > 0) & ~1;
	if (f->w - (n * last - out) < BEHIND(n))
		last -= 2;
	last = between(first, last, blocks);
	if (first)
		add_few_blocks(f, row, step, sums, 0, 1);
	if (first < last)
		add_pairs_of_blocks(row + 4 * (n * first - out), step, sums + 4 * first, n, (last - first) / 2, f->alpha, bits);
	if (last < blocks)
		add_few_blocks(f, row, step, sums, last, between(1, (blocks + 1 - last) / 2, 2));
}

/* The channels of a new pixel, from a row with `size` bytes. All of its pairs follow each
 * other from there on where the first one begins. */
INLINE vec
column_of_pairs(const int16_t *row, uint32_t size, const Pair **at, int pairs, vec total)
PROMISE(
	needs(size >= 16 * pairs && size <= 8 * MOST_SAMPLES + 32 && object(row, size) && pairs >= 1 && pairs <= MOST_PAIRS)
	needs(object(at, sizeof(*at)) && object(*at, sizeof(Pair) * pairs))
	writes(pointer(*at))
	gives(points(*at, before(*at) + pairs))
)
{
	const Pair *p = *at;
	/* It is inside of the row anyway. This is what makes sure of it. */
	const uint32_t start = 8 * (uint32_t) p->offset, last = size - 16 * pairs;
	const uint8_t *q = (const uint8_t *) row + (start < last ? start : last);
	WALKS(p);
	WALKS(q);
#define WAY (entered(pairs) - pairs)
	for (; pairs >= 2; pairs -= 2, p += 2, q += 32)
	LOOP(
		writes(pairs, p, q, total)
		keeps(pairs >= 0 && pairs <= entered(pairs) && WALKED(p, sizeof(Pair) * WAY) && WALKED(q, 16 * WAY))
		lessens(pairs)
	)
	{
		AGAIN(p);
		AGAIN(q);
		/* Every second number is an offset. */
		const vec weights = wasm_v128_load(p);
		const vec b = wasm_i32x4_dot_i16x8(wasm_v128_load(q + 16), wasm_i32x4_shuffle(weights, weights, 3, 3, 3, 3));
		const vec a = wasm_i32x4_dot_i16x8(wasm_v128_load(q), wasm_i32x4_shuffle(weights, weights, 1, 1, 1, 1));
		total = wasm_i32x4_add(wasm_i32x4_add(total, a), b);
	}
#undef WAY
	if (pairs) {
		total = wasm_i32x4_add(total, wasm_i32x4_dot_i16x8(wasm_v128_load(q), wasm_v128_load32_splat(p->weight)));
		p++;
	}
	*at = p;
	return total;
}

#define LANCZOS_COLUMNS(f, wide, out) (LANCZOS_FILTER(f) && FILTER_COLUMNS(f) && object(wide, BLOCK_ROW(f)) && object(out, 8 * PADDED((f)->out_w)))

/* Reduce the columns. The results have 6 more bits than colors, or a quarter
 * of the products with alpha. */
INLINE void
lanczos_pairs(const Filter *f, const int16_t *wide, int16_t *out, int pairs, int from, int n)
PROMISE(
	needs(LANCZOS_COLUMNS(f, wide, out) && pairs == f->column_pairs)
	needs(from >= 0 && from % 2 == 0 && n >= 1 && n <= f->out_w && from <= f->out_w - n)
	writes(whole(out))
)
{
	const Pair *at = f->columns + lines_start(from, (n + 1) & ~1, PADDED(f->out_w), pairs);
	const int shift = f->alpha ? 16 : f->block.bits ? 15 : 8;
	out += 4 * from;
	const uint32_t size = BLOCK_ROW(f);
	const vec start = wasm_i32x4_splat((f->alpha ? 32768 * f->block.one : 0) + (1 << (shift - 1)));
	(void) product((n + 1) & ~1, pairs);
	(void) product(0, pairs);
	WALKS(at);
	WALKS(out);
	for (int x = 0; x < n; x += 2, out += 8)
	LOOP(
		writes(x, at, out, whole(out))
		keeps(x >= 0 && x % 2 == 0 && x <= ((n + 1) & ~1) && WALKED(at, sizeof(Pair) * PRODUCT(x, pairs)) && WALKED(out, 8 * x))
		lessens(((n + 1) & ~1) - x)
	)
	{
		inside(x, 2, (n + 1) & ~1, pairs);
		AGAIN(at);
		AGAIN(out);
		const vec a = column_of_pairs(wide, size, &at, pairs, start);
		const vec b = column_of_pairs(wide, size, &at, pairs, start);
		wasm_v128_store(out, wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(a, shift), wasm_i32x4_shr(b, shift)));
	}
}

/* The usual kernels are short enough to unroll. Both ends of a span
 * fall between pairs of output pixels, except at the right edge. */
STEP void
lanczos_span(const Filter *f, const int16_t *wide, int16_t *out, int from, int end)
PROMISE(
	needs(LANCZOS_COLUMNS(f, wide, out))
	needs(from >= 0 && from % 2 == 0 && from < end && end <= f->out_w)
	writes(whole(out))
)
{
	const int n = end - from;
	switch (f->column_pairs) {
#define PAIRS(count) case count: lanczos_pairs(f, wide, out, count, from, n); break
	PAIRS(4); PAIRS(5); PAIRS(6); PAIRS(7); PAIRS(8);
	PAIRS(9); PAIRS(10); PAIRS(11); PAIRS(12); PAIRS(13);
#undef PAIRS
	default: lanczos_pairs(f, wide, out, f->column_pairs, from, n);
	}
}

INLINE void
lanczos_columns(const Filter *f, const int16_t *wide, int16_t *out)
PROMISE(needs(LANCZOS_COLUMNS(f, wide, out)) writes(whole(out)))
{
	lanczos_span(f, wide, out, 0, f->out_w);
}

/* Make a new row from the first of these rows on, with these weights. */
/* Proof: any-loads */
STEP void
lanczos_rows(const Filter *f, const int16_t *rows, const Pair *weights)
PROMISE(
	needs(LANCZOS_FILTER(f) && NEW_ROW(f) && LINES(f, rows, 2 * f->row_pairs) && object(weights, sizeof(Pair) * f->row_pairs))
	writes(whole(f->line))
)
{
	const int n = f->out_w, pairs = f->row_pairs, alpha = f->alpha;
	const uint32_t size = 4 * PADDED(n);
	uint8_t *line = f->line;
	const Finish k = FINISH(alpha ? 1.f / (255 * 4096) : 1.f / (64 * LANCZOS_ONE));
	const vec opaque = SPLAT32(0xff000000);
	(void) product(0, PADDED(n));
	(void) product(2 * pairs, PADDED(n));
	WALKS(rows);
	WALKS(line);
	for (int x = 0; x < n; x += 4, rows += 16, line += 16)
	LOOP(
		writes(x, rows, line, whole(line))
		keeps(x >= 0 && x % 4 == 0 && x <= PADDED(n) && WALKED(rows, 8 * x) && WALKED(line, 4 * x))
		lessens(PADDED(n) - x)
	)
	{
		AGAIN(rows);
		AGAIN(line);
		vec a = k.zero, b = a, c = a, d = a;
		const Pair *p = weights;
		uint32_t at = 0;
		int left = pairs;
		WALKS(p);
		do
		LOOP(
			writes(left, p, at, a, b, c, d)
			keeps(left >= 1 && left <= pairs && WALKED(p, sizeof(Pair) * (pairs - left)) && at == 4 * PRODUCT(2 * (pairs - left), PADDED(n)))
			lessens(left)
		)
		{
			AGAIN(p);
			inside(2 * (pairs - left), 2, 2 * pairs, PADDED(n));
			const int16_t *const t = rows + at, *const u = t + size;
			const vec weight = wasm_v128_load32_splat(p->weight);
			const vec t0 = wasm_v128_load(t), t1 = wasm_v128_load(t + 8);
			const vec u0 = wasm_v128_load(u), u1 = wasm_v128_load(u + 8);
			a = wasm_i32x4_add(a, wasm_i32x4_dot_i16x8(zip_low16(t0, u0), weight));
			b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(zip_high16(t0, u0), weight));
			c = wasm_i32x4_add(c, wasm_i32x4_dot_i16x8(zip_low16(t1, u1), weight));
			d = wasm_i32x4_add(d, wasm_i32x4_dot_i16x8(zip_high16(t1, u1), weight));
			at += 2 * size;
			p++;
		} while (--left);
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

/* ---- Strips ---- */

/* The new columns are made in strips of 16. For each of them, only source rows (or rows of blocks) that differ
 * from the one above count: four of them at a time become a group. The numbers of
 * four rows for the same channel lie next to each other, so that no product is for nothing and
 * the rows need no shuffling. */
enum { STRIP = 16, CHUNK = 16, MOST_LINES = 16, MOST_ROWS = 27, OLD = 2 * MOST_BLOCK - 1, HOLD = 12, NEVER = 32767, MOST_WIDE = 8 };

typedef struct {
	int first, pairs;          /* source samples: the first one, and the number of pairs */
	int from, end;             /* chunks */
	int where;                 /* blocks: where the last line differed from the one above */
	int head, groups;          /* the first group that is still necessary, and the end */
} Strip;

typedef struct Strips {
	int count, channels, room;     /* of strips; 3 without alpha; groups in each strip */
	int size;                  /* 16-bit numbers in a group */
	int patience;
	int wary;                  /* groups until pixels may be opaque again */
	int held;                  /* source rows in hold, behind the last one that is part of a line */
	Strip *strip;
	int16_t *values;           /* for each strip and group: values of pixel 0, 1, … */
	int16_t *begin;            /* for each strip and group: the four rows from which on these count */
	int16_t (*weights)[2];     /* of the columns */
	uint16_t *place;           /* the byte in packed where the pairs of a new column begin, for its strip */
	uint8_t *hold;
	uint64_t *differ;          /* for each chunk: which rows differ from the one above */
	int16_t *sums;             /* the partial weights of rows */
	int16_t *wide;             /* alpha: four rows. blocks: the last line that became part of a group, up to four new ones, and the next one */
	int16_t *slot[6];          /* these lines of blocks */
	int number[5];             /* which lines they are */
	int pending;               /* complete ones that are not part of a group yet */
	int seen;                  /* complete lines, also those that repeat the one above */
	int where;                 /* where the last source row differed */
	int equal;                 /* so many source rows in a row were the same as the one above */
	uint8_t *packed;
} Strips;

static void
strips_free(Strips *s)
{
	if (!s)
		return;
	free(s->strip);
	free(s->values);
	free(s->begin);
	free(s->weights);
	free(s->place);
	free(s->hold);
	free(s->differ);
	free(s->sums);
	free(s->wide);
	free(s->packed);
	free(s);
}

#define CHUNKS(w) (((w) + CHUNK - 1) / CHUNK)

static void
strips_restart(const Filter *f)
{
	Strips *const s = f->strips;
	s->held = s->wary = 0;
	s->patience = 4;
	s->pending = s->seen = s->equal = s->where = 0;
	for (int i = 0; i < s->count; i++)
		s->strip[i].head = s->strip[i].groups = s->strip[i].where = 0;
	memset(s->differ, 0xff, 8 * CHUNKS(f->w));
}

/* The bytes for a pair of samples in packed */
#define PAIR_BYTES(f) 24

static Strips *
strips_new(const Filter *f)
{
	const int pairs = f->column_pairs, w = f->out_w, n = f->block.w, out = block_out(f->w, n, f->blocks);
	Strips *const s = calloc(1, sizeof(*s));
	s->count = (w + STRIP - 1) / STRIP;
	s->channels = f->alpha ? 4 : 3;
	s->size = STRIP * s->channels * 4;
	/* The groups for a window: each batch can end with an incomplete one. */
	s->room = 4 * (2 * f->row_pairs / 16 + 3) + 4 + 8;
	if (s->room > 64) {
		free(s);
		return NULL;
	}
	s->strip = calloc(s->count, sizeof(*s->strip));
	s->values = malloc(2 * s->size * s->room * s->count);
	s->begin = malloc(2 * 4 * (s->room + 1) * s->count);
	s->weights = malloc(4 * pairs * PADDED(w));
	s->place = malloc(2 * PADDED(w));
	s->hold = malloc((1 + HOLD) * 4 * f->w);
	s->differ = malloc(8 * CHUNKS(f->w));
	s->sums = malloc(2 * (2 * f->row_pairs + 1));
	s->wide = n > 1 ? malloc(6 * BLOCK_ROW(f)) : f->alpha ? malloc(4 * 8 * PADDED(f->w)) : NULL;
	for (int i = 0; n > 1 && i < 6; i++)
		s->slot[i] = s->wide + BLOCK_ROW(f) / 2 * i;
	s->packed = malloc((f->blocks / 2 + 4) * PAIR_BYTES(f));
	for (int i = 0; i < s->count; i++) {
		const int a = STRIP * i, b = between(0, a + STRIP, w);
		const Pair *const first = f->columns + a * pairs, *const last = f->columns + (b - 1) * pairs;
		Strip *const t = s->strip + i;
		t->first = first->offset;
		t->pairs = (last->offset - first->offset) / 2 + pairs;
		t->from = between(0, t->first * n - out, f->w - 1) / CHUNK;
		t->end = (between(1, (t->first + 2 * t->pairs) * n - out, f->w) - 1) / CHUNK + 1;
		for (int x = a; x < b; x++) {
			s->place[x] = (f->columns[x * pairs].offset - first->offset) / 2;
			for (int k = 0; k < pairs; k++)
				memcpy(s->weights[x * pairs + k], f->columns[x * pairs + k].weight, 4);
		}
	}
	for (int x = w; x < PADDED(w); x++) {
		s->place[x] = s->place[w - 1];
		memcpy(s->weights[x * pairs], s->weights[(w - 1) * pairs], 4 * pairs);
	}
	return s;
}

/* ---- Differences ---- */

/* Note for each chunk which of n rows differ from the row above, which is `above` for the first one. */
INLINE int
differ16(const uint8_t *p, const uint8_t *q)
{
	return wasm_v128_any_true(wasm_v128_or(wasm_v128_or(wasm_v128_xor(wasm_v128_load(p + 48), wasm_v128_load(q + 48)), wasm_v128_xor(wasm_v128_load(p + 32), wasm_v128_load(q + 32))),
		wasm_v128_or(wasm_v128_xor(wasm_v128_load(p + 16), wasm_v128_load(q + 16)), wasm_v128_xor(wasm_v128_load(p), wasm_v128_load(q)))));
}

STEP void
compare_rows(const uint8_t *above, const uint8_t *rows, size_t stride, int n, int w, uint64_t *differ)
{
	for (; w >= CHUNK; w -= CHUNK, above += 4 * CHUNK, rows += 4 * CHUNK, differ++) {
		/* If all of the last rows were new, these are too, most of the time. Look at the last one only. */
		if (*differ >> 52 == 0xfff && n > 2 && differ16(rows + (n - 2) * stride, rows + (n - 1) * stride)) {
			*differ = *differ >> n | (uint64_t) -1 << (64 - n);
			continue;
		}
		vec a = wasm_v128_load(above + 48), b = wasm_v128_load(above + 32), c = wasm_v128_load(above + 16), d = wasm_v128_load(above);
		const uint8_t *p = rows;
		uint32_t mask = 0;
		for (int i = n; i; i--, p += stride) {
			const vec a1 = wasm_v128_load(p + 48), b1 = wasm_v128_load(p + 32), c1 = wasm_v128_load(p + 16), d1 = wasm_v128_load(p);
			const vec all = wasm_v128_or(wasm_v128_or(wasm_v128_xor(a, a1), wasm_v128_xor(b, b1)), wasm_v128_or(wasm_v128_xor(c, c1), wasm_v128_xor(d, d1)));
			mask = mask >> 1 | (uint32_t) wasm_v128_any_true(all) << 31;
			a = a1, b = b1, c = c1, d = d1;
		}
		*differ = *differ >> n | (uint64_t) mask << 32;
	}
	if (w > 0) {
		uint32_t mask = 0;
		for (int i = 0; i < n; i++)
			mask = mask >> 1 | (uint32_t) !!memcmp(i ? rows + (i - 1) * stride : above, rows + i * stride, 4 * w) << 31;
		*differ = *differ >> n | (uint64_t) mask << 32;
	}
}

/* ---- Columns ---- */

/* Two pairs of pixels from each of four rows, sorted by channels: the eight bytes for each pair are those of
 * four rows. */
INLINE void
pack_four(vec a, vec b, vec c, vec d, uint8_t *out, vec order)
{
	{
		a = pick(a, order), b = pick(b, order), c = pick(c, order), d = pick(d, order);
		const vec low0 = zip_low16(a, b), low1 = zip_low16(c, d), high0 = zip_high16(a, b), high1 = zip_high16(c, d);
		const vec blue = zip_low32(low0, low1), green = zip_high32(low0, low1), red = zip_low32(high0, high1);
		wasm_v128_store(out + 32, high_halves(green, red));
		wasm_v128_store(out + 16, wasm_i64x2_shuffle(red, blue, 0, 3));
		wasm_v128_store(out, low_halves(blue, green));
	}
}

/* w: pixels that are there from the start of these rows on */
INLINE int
pack_any(const uint8_t *const row[4], int pairs, int w, uint8_t *out, int look)
{
	vec all = wasm_i32x4_const_splat(-1);
	const uint8_t *a = row[0], *b = row[1], *c = row[2], *d = row[3];
	const vec order = KEPT8(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
	const int step = 48;
	int n = 2 * pairs;
	for (; n > 0 && w >= 4; n -= 4, w -= 4, a += 16, b += 16, c += 16, d += 16, out += step)
{
		const vec v0 = wasm_v128_load(a), v1 = wasm_v128_load(b), v2 = wasm_v128_load(c), v3 = wasm_v128_load(d);
		if (look)
			all = wasm_v128_and(all, wasm_v128_and(wasm_v128_and(v0, v1), wasm_v128_and(v2, v3)));
		pack_four(v0, v1, v2, v3, out, order);
	}
	if (n > 0) {
		uint32_t rest[4][4] = { 0 };
		for (int i = 0; look && i < 4 * w; i += 4)
			all = wasm_v128_and(all, wasm_v128_and(wasm_v128_and(wasm_v128_load32_splat(a + i), wasm_v128_load32_splat(b + i)), wasm_v128_and(wasm_v128_load32_splat(c + i), wasm_v128_load32_splat(d + i))));
		memcpy(rest[0], a, 4 * w), memcpy(rest[1], b, 4 * w), memcpy(rest[2], c, 4 * w), memcpy(rest[3], d, 4 * w);
		pack_four(wasm_v128_load(rest[0]), wasm_v128_load(rest[1]), wasm_v128_load(rest[2]), wasm_v128_load(rest[3]), out, order);
	}
	return look && wasm_i32x4_all_true(wasm_u32x4_ge(all, SPLAT32(0xff000000)));
}

STEP void
pack_opaque(const uint8_t *const row[4], int pairs, int w, uint8_t *out)
{
	pack_any(row, pairs, w, out, 0);
}

/* The same, and look if all pixels are opaque. */
STEP int
pack_looking(const uint8_t *const row[4], int pairs, int w, uint8_t *out)
{
	return pack_any(row, pairs, w, out, 1);
}

typedef struct { vec c[4]; } Sums4;
enum { BYTES, OPAQUE_BYTES };

INLINE Sums4
sum_group(const uint8_t *p, const int16_t (*w)[2], int pairs, vec start, int kind, int shift)
{
	vec b = start, g = start, r = start, a = start;
	for (int k = 0; k < pairs; k++, p += 24, w++) {
		const vec weight = wasm_v128_load32_splat(w);
		r = wasm_i32x4_add(r, wasm_i32x4_dot_i16x8(wasm_u16x8_load8x8(p + 16), weight));
		g = wasm_i32x4_add(g, wasm_i32x4_dot_i16x8(wasm_u16x8_load8x8(p + 8), weight));
		b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(wasm_u16x8_load8x8(p), weight));
		/* LLVM would load everything first, and there aren't enough registers for that. */
		IN_ORDER(r); IN_ORDER(g); IN_ORDER(b);
	}
	if (kind == OPAQUE_BYTES) { /* 255 times as much, like colors times alpha */
		const vec half = SPLAT32(1 << 15);
		b = wasm_i32x4_add(wasm_i32x4_sub(wasm_i32x4_shl(b, 8), b), half);
		g = wasm_i32x4_add(wasm_i32x4_sub(wasm_i32x4_shl(g, 8), g), half);
		r = wasm_i32x4_add(wasm_i32x4_sub(wasm_i32x4_shl(r, 8), r), half);
	}
	return (Sums4) { { wasm_i32x4_shr(b, shift), wasm_i32x4_shr(g, shift), wasm_i32x4_shr(r, shift), wasm_i32x4_shr(a, shift) } };
}

INLINE void
group_columns(const uint8_t *packed, const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out, int kind, int one, int alpha)
{
	const int each = 24;
	const int shift = kind == BYTES ? 8 : 16;
	const vec start = wasm_i32x4_splat(kind == OPAQUE_BYTES ? 0 : 1 << (shift - 1));
	/* What the products with an alpha that is the same everywhere add up to */
	const vec alphas = wasm_i32x4_splat((32768 * one + (1 << 15) + alpha * one) >> 16);
	for (int x = 0; x < n; x += 2, w += 2 * pairs, place += 2) {
		const Sums4 a = sum_group(packed + each * place[0], w, pairs, start, kind, shift), b = sum_group(packed + each * place[1], w + pairs, pairs, start, kind, shift);
		wasm_v128_store(out, wasm_i16x8_narrow_i32x4(a.c[0], a.c[1]));
		if (kind == OPAQUE_BYTES) {
			wasm_v128_store(out + 8, wasm_i16x8_narrow_i32x4(a.c[2], alphas));
			wasm_v128_store(out + 16, wasm_i16x8_narrow_i32x4(b.c[0], b.c[1]));
			wasm_v128_store(out + 24, wasm_i16x8_narrow_i32x4(b.c[2], alphas));
			out += 32;
		}
		else {
			wasm_v128_store(out + 8, wasm_i16x8_narrow_i32x4(a.c[2], b.c[0]));
			wasm_v128_store(out + 16, wasm_i16x8_narrow_i32x4(b.c[1], b.c[2]));
			out += 24;
		}
	}
}

INLINE void
any_group(const uint8_t *packed, const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out, int kind, int one, int alpha)
{
	switch (pairs) {
#define PAIRS(count) case count: group_columns(packed, place, w, count, n, out, kind, one, alpha); break
	PAIRS(4); PAIRS(5); PAIRS(6); PAIRS(7); PAIRS(8); PAIRS(9); PAIRS(10); PAIRS(11); PAIRS(12); PAIRS(13);
#undef PAIRS
	default: group_columns(packed, place, w, pairs, n, out, kind, one, alpha);
	}
}
STEP void
group_opaque(const uint8_t *packed, const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out) { any_group(packed, place, w, pairs, n, out, BYTES, 0, 0); }
STEP void
group_looked(const uint8_t *packed, const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out, int one) { any_group(packed, place, w, pairs, n, out, OPAQUE_BYTES, one, 65025 - 32768); }
/* The same for rows which have 16 bits for each number and all four channels, two pixels next to each other. Here the
 * products belong to one row, and the sums change places: that is less than moving everything before. */
INLINE void
wide_columns(const int16_t *const row[4], const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out, int channels, vec start, int shift)
{
	const char *const p0 = (const char *) row[0], *const p1 = (const char *) row[1], *const p2 = (const char *) row[2], *const p3 = (const char *) row[3];
	vec before = start;
	for (int x = 0; x < (n + 1 & ~1); x++, w += pairs) {
		const uint32_t at = 16 * place[x];
		const char *const q0 = p0 + at, *const q1 = p1 + at, *const q2 = p2 + at, *const q3 = p3 + at;
		vec a = start, b = start, c = start, d = start;
		for (int k = 0; k < pairs; k++) {
			const vec weight = wasm_v128_load32_splat(w + k);
			a = wasm_i32x4_add(a, wasm_i32x4_dot_i16x8(wasm_v128_load(q0 + 16 * k), weight));
			b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(wasm_v128_load(q1 + 16 * k), weight));
			c = wasm_i32x4_add(c, wasm_i32x4_dot_i16x8(wasm_v128_load(q2 + 16 * k), weight));
			d = wasm_i32x4_add(d, wasm_i32x4_dot_i16x8(wasm_v128_load(q3 + 16 * k), weight));
			IN_ORDER(a); IN_ORDER(b); IN_ORDER(c); IN_ORDER(d);
		}
		const vec ab = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(a, shift), wasm_i32x4_shr(b, shift)), cd = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(c, shift), wasm_i32x4_shr(d, shift));
		const vec even = zip_low16(ab, cd), odd = zip_high16(ab, cd), low = zip_low16(even, odd), high = zip_high16(even, odd);
		if (channels == 4) {
			wasm_v128_store(out, low);
			wasm_v128_store(out + 8, high);
			out += 16;
		}
		else if (x & 1) {
			wasm_v128_store(out, low_halves(before, low));
			wasm_v128_store(out + 8, wasm_i64x2_shuffle(low, high, 1, 2));
			out += 16;
		}
		else {
			wasm_v128_store(out, low);
			before = high;
			out += 8;
		}
	}
}
#define WIDE_GROUP(name, channels, start, shift) STEP void \
name(const int16_t *const row[4], const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out, int one) \
{ \
	(void) one; \
	const vec first = wasm_i32x4_splat(start); \
	switch (pairs) { \
	case 7: wide_columns(row, place, w, 7, n, out, channels, first, shift); break; \
	case 8: wide_columns(row, place, w, 8, n, out, channels, first, shift); break; \
	case 9: wide_columns(row, place, w, 9, n, out, channels, first, shift); break; \
	case 10: wide_columns(row, place, w, 10, n, out, channels, first, shift); break; \
	case 11: wide_columns(row, place, w, 11, n, out, channels, first, shift); break; \
	default: wide_columns(row, place, w, pairs, n, out, channels, first, shift); \
	} \
}
WIDE_GROUP(group_wide, 3, 1 << 14, 15)
WIDE_GROUP(group_clear, 4, 32768 * one + (1 << 15), 16)

/* ---- Rows ---- *//* ---- Rows ---- */

INLINE vec
join_halves(vec a, vec b)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

STEP void
strip_opaque(const int16_t *values, const int16_t *weights, int groups, uint8_t *line)
{
	const vec start = wasm_i32x4_const(1 << 19, 0, 1 << 19, 0), order = KEPT8(0, 1, 2, -1, 3, 4, 5, -1, 6, 7, 8, -1, 9, 10, 11, -1), opaque = SPLAT32(0xff000000);
	for (int x = 0; x < STRIP; x += 4, values += 48, line += 16) {
		vec a = start, b = start, c = start, d = start, e = start, f = start;
		const int16_t *p = values, *w = weights;
		for (int g = groups; g; g--, p += 48 * 4, w += 8) {
			const vec by = wasm_v128_load(w);
			f = wasm_i32x4_add(f, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 40), by));
			e = wasm_i32x4_add(e, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 32), by));
			d = wasm_i32x4_add(d, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 24), by));
			c = wasm_i32x4_add(c, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 16), by));
			b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 8), by));
			a = wasm_i32x4_add(a, wasm_i32x4_dot_i16x8(wasm_v128_load(p), by));
		}
		const vec p0 = wasm_i32x4_shr(join_halves(a, b), 20), p1 = wasm_i32x4_shr(join_halves(c, d), 20), p2 = wasm_i32x4_shr(join_halves(e, f), 20);
		wasm_v128_store(line, wasm_v128_or(pick(narrow_pixels(p0, p1, p2, p2), order), opaque));
	}
}

STEP void
strip_clear(const int16_t *values, const int16_t *weights, int groups, uint8_t *line)
{
	const Finish k = FINISH(1.f / (255 * 4096));
	for (int x = 0; x < STRIP; x += 4, values += 64, line += 16) {
		vec s[4];
		for (int i = 0; i < 4; i += 2) {
			vec a = k.zero, b = a, c = a, d = a;
			const int16_t *p = values + 16 * i, *w = weights;
			for (int g = groups; g; g--, p += 64 * 4, w += 8) {
				const vec by = wasm_v128_load(w);
				d = wasm_i32x4_add(d, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 24), by));
				c = wasm_i32x4_add(c, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 16), by));
				b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 8), by));
				a = wasm_i32x4_add(a, wasm_i32x4_dot_i16x8(wasm_v128_load(p), by));
			}
			s[i] = clear_pixel(join_halves(a, b), &k);
			s[i + 1] = clear_pixel(join_halves(c, d), &k);
		}
		wasm_v128_store(line, clear_hidden(narrow_pixels(s[0], s[1], s[2], s[3])));
	}
}

/* All rows are the same as row `lane` of a group. Its weights add up to the whole. */
STEP void
strip_flat(const int16_t *values, int lane, uint8_t *line)
{
	const vec half = SPLAT32(32), order = KEPT8(0, 1, 2, -1, 3, 4, 5, -1, 6, 7, 8, -1, 9, 10, 11, -1), opaque = SPLAT32(0xff000000);
	/* Shift this row to the highest 16 bits of 64. */
	const int up = 16 * (3 - lane);
	for (int x = 0; x < STRIP; x += 4, values += 48, line += 16) {
#define VALUE(i) wasm_i64x2_shl(wasm_v128_load(values + 8 * (i)), up)
#define FOUR(i) wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_shr(wasm_i32x4_shuffle(VALUE(i), VALUE(i + 1), 1, 3, 5, 7), 16), half), 6)
		const vec a = FOUR(0), b = FOUR(2), c = FOUR(4);
		wasm_v128_store(line, wasm_v128_or(pick(narrow_pixels(a, b, c, c), order), opaque));
#undef FOUR
#undef VALUE
	}
}
STEP void
strip_flat_clear(const int16_t *values, int lane, uint8_t *line)
{
	const Finish k = FINISH(1.f / (255 * 4096));
	const int up = 16 * (3 - lane);
	for (int x = 0; x < STRIP; x += 4, values += 64, line += 16) {
#define VALUE(i) wasm_i64x2_shl(wasm_v128_load(values + 8 * (i)), up)
#define FOUR(i) clear_pixel(wasm_i32x4_shl(wasm_i32x4_shr(wasm_i32x4_shuffle(VALUE(i), VALUE(i + 1), 1, 3, 5, 7), 16), 14), &k)
		const vec a = FOUR(0), b = FOUR(2), c = FOUR(4), d = FOUR(6);
		wasm_v128_store(line, clear_hidden(narrow_pixels(a, b, c, d)));
#undef FOUR
#undef VALUE
	}
}

/* ---- Pictures ---- */

/* Where pixel x of a new row goes, which becomes a row or a column. The next
 * one goes PLACE_STEP pixels behind it. */
#define PLACE(x, line, w, h, orientation) ((orientation) >= 5 ? PRODUCT(ALONG(x, w, orientation), h) + (line) : \
	PRODUCT(line, w) + ALONG(x, w, orientation))
#define ALONG(x, w, orientation) (MIRRORS(orientation) ? (w) - 1 - (x) : (x))
#define MIRRORS(orientation) (0x18c >> (orientation) & 1) /* 2, 3, 7 and 8 */
#define PLACE_STEP(h, orientation) ((orientation) >= 5 ? (MIRRORS(orientation) ? -(h) : (h)) : (MIRRORS(orientation) ? -1 : 1))

static inline uint32_t
pixel_place(int x, int line, int w, int h, int orientation)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES && x >= 0 && x < w && line >= 0 && line < h)
	needs(orientation >= 1 && orientation <= 8)
	writes()
	gives(returned < PRODUCT(w, h) && returned == PLACE(x, line, w, h, orientation))
	gives(x == w - 1 || PLACE(x + 1, line, w, h, orientation) == returned + PLACE_STEP(h, orientation))
)
{
	const int along = ALONG(x, w, orientation);
	exchanged(w, h);
	if (orientation < 5)
		return line_start(line, h, w) + along;
	if (x < w - 1)
		inside(MIRRORS(orientation) ? along - 1 : along, 1, w, h);
	return line_start(along, w, h) + line;
}

#define NEW_LINE(f) (object(f, sizeof(Filter)) && FILTER_SIZES(f) && IN_RESULT(f, (f)->changed))

/* Add the pixels of a row which differ to the rectangle of changes. */
static void
note_changes(Filter *f, const uint32_t *row, const uint32_t *old, int line)
PROMISE(
	needs(NEW_LINE(f) && line >= 0 && line < f->out_h && object(row, 4 * f->out_w) && FILTER_RESULT(f, old))
	writes(f->changed)
	gives(IN_RESULT(f, f->changed))
)
{
	const int w = f->out_w, h = f->out_h, orientation = f->orientation;
	int a = 0, b = w - 1;
	exchanged(w, h);
	if (orientation == 1 || orientation == 4) {
		const uint32_t *const same = old + line_start(line, h, w);
		while (a + 3 <= b && wasm_i32x4_all_true(wasm_i32x4_eq(wasm_v128_load(row + a), wasm_v128_load(same + a))))
		LOOP(writes(a) keeps(a >= 0 && a <= w) lessens(w - a))
			a += 4;
	}
	while (a <= b && row[a] == old[pixel_place(a, line, w, h, orientation)])
	LOOP(writes(a) keeps(a >= 0 && a <= w) lessens(w - a))
		a++;
	while (a < b && row[b] == old[pixel_place(b, line, w, h, orientation)])
	LOOP(writes(b) keeps(a <= b && b < w) lessens(b))
		b--;
	if (a > b)
		return;
	const int first = MIRRORS(orientation) ? w - 1 - b : a, n = b - a + 1;
	f->changed = rect_join(f->changed, orientation >= 5 ? (Rect) { line, first, 1, n } : (Rect) { first, line, n, 1 });
}

/* Copy a finished row to its place. */
static void
place_row(Filter *f, const uint8_t *row, uint8_t *out)
PROMISE(
	needs(NEW_LINE(f) && f->done >= 0 && f->done < f->out_h && object(row, 4 * f->out_w) && FILTER_RESULT(f, out))
	writes(f->done, f->changed, whole(out))
	gives(f->done == before(f->done) + 1 && IN_RESULT(f, f->changed))
)
{
	const int w = f->out_w, h = f->out_h, orientation = f->orientation, y = f->done++;
	/* Orientations 3, 4, 6 and 7 begin with the last row. */
	const int line = 0xd8 >> orientation & 1 ? h - 1 - y : y;
	const uint32_t *const from = (const uint32_t *) row;
	uint32_t *const to = (uint32_t *) out;
	if (f->update)
		note_changes(f, from, to, line);
	exchanged(w, h);
	if (orientation == 1 || orientation == 4) {
		memcpy(to + line_start(line, h, w), from, 4 * w);
		return;
	}
	uint32_t at = pixel_place(0, line, w, h, orientation);
	const int step = PLACE_STEP(h, orientation);
	for (int x = 0; x < w; x++, at += step)
	LOOP(
		writes(x, at, whole(out))
		keeps(x >= 0 && x <= w && (x == w || at == PLACE(x, line, w, h, orientation)))
		lessens(w - x)
	)
	{
		(void) pixel_place(x, line, w, h, orientation); /* only for the proof */
		to[at] = from[x];
	}
}

static void
half_pixels(const uint8_t *rows, const uint8_t *held, size_t stride, uint8_t *out, int n, int alpha)
{
	if (alpha)
		half_clear(rows, held, stride, out, n);
	else
		half_opaque(rows, held, stride, out, n);
}

/* Make a new row from the row in `held` and the next one, or from the next
 * two. */
static void
half_row(const Filter *f, const uint8_t *rows, size_t stride)
PROMISE(
	needs(object(f, sizeof(Filter)) && FILTER_SIZES(f) && f->way == WAY_HALF && object(f->held, 4 * f->w) && NEW_ROW(f))
	needs(stride <= 1 << 16 && object(rows, (f->fed & 1 ? 0 : stride) + 4 * f->w))
	writes(whole(f->line))
)
{
	const int whole = f->out_w & ~3, rest = f->out_w & 3;
	const uint8_t *const held = f->fed & 1 ? f->held : NULL;
	half_pixels(rows, held, stride, f->line, whole, f->alpha);
	if (rest) {
		uint32_t tails[2][8] = { 0 };
		memcpy(tails[0], (held ? held : rows) + 8 * whole, 8 * rest);
		memcpy(tails[1], (held ? rows : rows + stride) + 8 * whole, 8 * rest);
		half_pixels((const uint8_t *) tails, NULL, sizeof(tails[0]), f->line + 4 * whole, 4, f->alpha);
	}
}

#define NEXT_ROWS(f, rows, stride, count, out) (FILTER(f) && SOURCE_ROWS(rows, stride, count, (f)->w) && \
	(count) <= (f)->h - (f)->fed && FILTER_RESULT(f, out))

static void
half_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
PROMISE(
	needs(NEXT_ROWS(f, rows, stride, count, out) && f->way == WAY_HALF)
	writes(whole(out), FILTER_CHANGES(f))
	gives(FILTER_STATE(f))
)
{
	for (int i = 0; i < count;)
	LOOP(
		writes(i, f->fed, f->done, f->changed, whole(f->held), whole(f->line), whole(out))
		keeps(i >= 0 && i <= count && f->fed == entered(f->fed) + i && f->done == f->fed / 2 && IN_RESULT(f, f->changed))
		lessens(count - i)
	)
	{
		const uint8_t *const row = rows + row_offset(i, count, stride);
		const int used = f->fed & 1 ? 1 : 2;
		if (i + used > count) {
			memcpy(f->held, row, 4 * f->w);
			f->fed++;
			return;
		}
		half_row(f, row, stride);
		i += used;
		f->fed += used;
		place_row(f, f->line, out);
	}
}

/* Add a row so many times. */
static void
area_same_rows(Filter *f, const uint8_t *row, int count, uint8_t *out)
PROMISE(
	needs(count >= 1 && NEXT_ROWS(f, row, 0, count, out) && f->way == WAY_AREA)
	writes(whole(out), FILTER_CHANGES(f))
	gives(FILTER_STATE(f))
)
{
	const int from = f->fed, all = from + count, kind = f->alpha ? row_kind(row, f->w) : OPAQUE;
	/* The sum of the weights if the last new row only depends on this one */
	int made = 0;
	while (f->done < f->out_h && f->next < all)
	LOOP(
		writes(made, f->done, f->next, f->total, f->clear, f->changed, whole(f->sums), whole(f->line), whole(out))
		keeps(f->done >= 0 && f->done <= f->out_h && AREA_TOTAL(f) && IN_RESULT(f, f->changed))
		keeps(f->done == f->out_h || (f->next >= from && f->next <= all))
		lessens(f->out_h - f->done)
	)
	{
		const Window window = areas_window(&f->y, f->done);
		const int last = between(f->next + 1, window.end, all);
		add_same_rows(f, row, kind, last - f->next);
		f->next = last;
		if (last < window.end)
			break;
		/* The result is the same if the sums are. For translucent rows, those are rounded. */
		const int only = window.start >= from && kind != TRANSLUCENT;
		if (!only || f->total != made) {
			if (f->clear)
				finish_clear(f);
			else
				finish_opaque(f);
		}
		made = only ? f->total : 0;
		place_row(f, f->line, out);
		f->total = f->clear = 0;
		/* The last row can also be part of the next one. */
		if (f->done < f->out_h && areas_window(&f->y, f->done).start < last)
			f->next = last - 1;
	}
	f->fed = all;
}

static void
area_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
PROMISE(
	needs(count >= 1 && NEXT_ROWS(f, rows, stride, count, out) && f->way == WAY_AREA)
	writes(whole(out), FILTER_CHANGES(f))
	gives(FILTER_STATE(f))
)
{
	const int from = f->fed, all = from + count;
	if (!stride) {
		area_same_rows(f, rows, count, out);
		return;
	}
	while (f->done < f->out_h && f->next < all)
	LOOP(
		writes(f->done, f->next, f->total, f->clear, f->changed, whole(f->sums), whole(f->line), whole(out))
		keeps(f->done >= 0 && f->done <= f->out_h && AREA_TOTAL(f) && IN_RESULT(f, f->changed))
		keeps(f->done == f->out_h || (f->next >= from && f->next <= all))
		lessens(f->out_h - f->done)
	)
	{
		const int end = areas_window(&f->y, f->done).end, last = between(f->next + 1, end, all);
		add_window(f, rows, stride, count, f->next - from, last - f->next);
		f->next = last;
		if (last < end)
			break;
		if (f->clear)
			finish_clear(f);
		else
			finish_opaque(f);
		place_row(f, f->line, out);
		f->total = f->clear = 0;
		/* The last row can also be part of the next one. */
		if (f->done < f->out_h && areas_window(&f->y, f->done).start < last)
			f->next = last - 1;
	}
	f->fed = all;
}

INLINE int
same_sixteen(const uint8_t *p, const uint8_t *q, size_t step)
PROMISE(needs(step <= 1 << 16 && object(q, step + 64) && points(p, q + step)) writes())
{
	(void) step; /* only for the promise */
	const vec a = wasm_v128_xor(wasm_v128_load(p), wasm_v128_load(q));
	const vec b = wasm_v128_xor(wasm_v128_load(p + 16), wasm_v128_load(q + 16));
	const vec c = wasm_v128_xor(wasm_v128_load(p + 32), wasm_v128_load(q + 32));
	const vec d = wasm_v128_xor(wasm_v128_load(p + 48), wasm_v128_load(q + 48));
	return !wasm_v128_any_true(wasm_v128_or(wasm_v128_or(a, b), wasm_v128_or(c, d)));
}

/* Is a row the same as the next one, `step` bytes behind it? Photos differ in the first pixels.
 * Proof: any-loads */
static int
same_row(const uint8_t *last, size_t step, int w)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && step <= 1 << 16 && object(last, step + 4 * w))
	writes()
)
{
	const uint8_t *const row = last + step;
	if (w < 16)
		return !memcmp(row, last, 4 * w);
	for (int x = 0; x + 16 < w; x += 16)
	LOOP(writes(x) keeps(x >= 0 && x <= w) lessens(w - x))
		if (!same_sixteen(row + 4 * x, last + 4 * x, step))
			return 0;
	return same_sixteen(row + 4 * (w - 16), last + 4 * (w - 16), step);
}

/* Make room for the next row with reduced columns. Returns how many are in front of it. */
static int
make_room(Filter *f)
PROMISE(
	needs(LANCZOS_FILTER(f) && FILTER_ROWS(f) && FILTER_KEPT(f))
	needs(f->lines >= 0 && f->lines <= f->down.from && FILTER_WINDOW(f) && f->lines - f->first <= KEPT_ROWS(f) && f->window.end > f->lines)
	writes(f->first, whole(f->kept))
	gives(FILTER_WINDOW(f) && returned == f->lines - f->first && returned < KEPT_ROWS(f))
)
{
	const int lines = 5 * f->row_pairs, size = PADDED(f->out_w);
	if (f->lines - f->first == KEPT_ROWS(f)) {
		/* Move the rows which are still necessary to the start. */
		const int start = f->window.start < f->lines ? f->window.start : f->lines, n = f->lines - start;
		memmove(f->kept, f->kept + 4 * lines_start(start - f->first, n, lines, size), 8 * product(n, size));
		f->first = start;
	}
	return f->lines - f->first;
}

/* What is true when the next row with reduced columns has its place behind n others */
#define NEXT_LINE(f, n) (LANCZOS_FILTER(f) && FILTER_KEPT(f) && (n) >= 0 && (n) < KEPT_ROWS(f) && (f)->lines >= 0 && (f)->lines < MOST_SAMPLES)

/* The next row is the same as the last one. */
static void
repeat_line(Filter *f, int n)
PROMISE(needs(NEXT_LINE(f, n) && n >= 1) writes(f->lines, whole(f->kept)) gives(f->lines == before(f->lines) + 1))
{
	const int lines = 5 * f->row_pairs, size = PADDED(f->out_w);
	adds_up(n - 1, 1, n, size);
	(void) product(1, size);
	const uint32_t to = 4 * line_start(n, lines, size);
	memcpy(f->kept + to, f->kept + 4 * line_start(n - 1, lines, size), 8 * size);
	f->lines++;
}

/* Column i depends only on samples [offset[i], offset[i] + 2 * pairs).
 * Its weights and shift are the same on every row, and widening works
 * on one pixel at a time. Equal samples therefore give equal columns.
 * The offsets are even and never decrease, so first and end cover all
 * 16 intervals in whole pairs. For blocks compare the sums themselves.
 * Never rely on padding. */
static void
reduce_line(Filter *f, const int16_t *wide, int n, const uint8_t *last, size_t step)
PROMISE(
	needs(NEXT_LINE(f, n) && FILTER_COLUMNS(f))
	needs(step <= 1 << 16 && object(last, step + (f->block.w == 1 ? 4 * f->w : BLOCK_ROW(f))))
	needs(f->block.w == 1 ? object(wide, BLOCK_ROW(f)) : within((const int16_t *) last, wide, (const int16_t *) (last + step)))
	writes(f->lines, whole(f->kept))
	gives(f->lines == before(f->lines) + 1)
)
{
	const int width = f->out_w, pairs = f->column_pairs, size = PADDED(width);
	int16_t *const out = f->kept + 4 * line_start(n, 5 * f->row_pairs, size);
	int from = 0;
	if (n && step) {
		/* same_row counts 4-byte pixels. A block has four 16-bit sums. */
		const uint32_t scale = f->block.w == 1 ? 1 : 2;
		const uint32_t limit = scale * f->blocks;
		(void) product(n, size);
		const int16_t *const prev = out - 4 * size;
		for (int x = 0; x + 16 <= width; x += 16)
		LOOP(
			writes(x, from, whole(f->kept))
			keeps(0 <= from && from <= x && x <= width && from % 16 == 0 && x % 16 == 0)
			lessens(width - x)
		)
		{
			const uint32_t first = scale * (uint32_t) f->columns[line_start(x, size, pairs)].offset;
			const uint32_t end = scale * ((uint32_t) f->columns[line_start(x + 15, size, pairs)].offset + 2 * pairs);
			if (first < end && end <= limit && same_row(last + 4 * first, step, end - first)) {
				if (from < x)
					lanczos_span(f, wide, out, from, x);
				memcpy(out + 4 * x, prev + 4 * x, 8 * 16);
				from = x + 16;
			}
		}
	}
	if (!from)
		lanczos_columns(f, wide, out);
	else if (from < width)
		lanczos_span(f, wide, out, from, width);
	f->lines++;
}

/* The state between two rows of the source */
#define LANCZOS_STATE(f) ((f)->lines >= 0 && (f)->lines <= (f)->down.from && FILTER_WINDOW(f) && \
	(f)->lines - (f)->first <= KEPT_ROWS(f))

/* Reduce the columns of a source row, which is `step` bytes behind the last one, and keep
 * that. If both are the same, so are the results. The step is 0 if the last one isn't there
 * any more. */
static void
keep_source_row(Filter *f, const uint8_t *last, size_t step)
PROMISE(
	needs(LANCZOS_FILTER(f) && f->block.w == 1 && FILTER_COLUMNS(f) && FILTER_ROWS(f) && FILTER_KEPT(f) && object(f->wide, WIDE_SIZE(f)))
	needs(step <= 1 << 16 && object(last, step + 4 * f->w))
	needs(f->fed >= 0 && f->fed < f->h && f->lines == f->fed && LANCZOS_STATE(f) && f->window.end > f->lines)
	writes(f->fed, f->lines, f->first, whole(f->wide), whole(f->kept))
	gives(f->fed == before(f->fed) + 1 && f->lines == f->fed && LANCZOS_STATE(f) && f->window.end >= f->lines)
)
{
	const int n = make_room(f);
	if (step && n && same_row(last, step, f->w))
		repeat_line(f, n);
	else {
		widen(last + step, f->wide, f->w, f->alpha);
		reduce_line(f, f->wide, n, last, step);
	}
	f->fed++;
}

/* Add source rows to the next row of blocks, and reduce its columns if that has all of them.
 * Returns how many this took. */
static int
add_source_rows(Filter *f, const uint8_t *rows, size_t stride, int count)
PROMISE(
	needs(LANCZOS_FILTER(f) && f->block.w >= 2 && FILTER_COLUMNS(f) && FILTER_ROWS(f) && FILTER_KEPT(f) && object(f->wide, WIDE_SIZE(f)))
	needs(count >= 1 && f->fed >= 0 && f->fed <= f->h - count && SOURCE_ROWS(rows, stride, count, f->w))
	needs(f->added >= 0 && f->added < f->block.h && LANCZOS_STATE(f) && f->window.end > f->lines)
	writes(f->fed, f->added, f->side, f->lines, f->first, whole(f->wide), whole(f->kept))
	gives(returned >= 1 && returned <= count && f->fed == before(f->fed) + returned)
	gives(f->added >= 0 && f->added < f->block.h && LANCZOS_STATE(f) && f->window.end >= f->lines)
)
{
	/* The last row of sums is still there, so that the next one can be compared with it. */
	const uint32_t size = BLOCK_ROW(f);
	const int first = f->lines < f->down.from ? block_start(f->h, f->block.h, f->down.from, f->lines) : 0;
	const int height = f->lines < f->down.from ? between(1, block_start(f->h, f->block.h, f->down.from, f->lines + 1) - first, f->block.h) : f->block.h;
	const int left = between(1, height - f->added, height), n = count < left ? count : left;
	int16_t *const sums = f->wide + (f->side ? size / 2 : 0);
	if (!f->added)
		for (uint32_t x = 0; x < size / 2; x += 8)
		LOOP(writes(x, whole(f->wide)) keeps(x <= size / 2 && x % 8 == 0) lessens(size / 2 - x))
			wasm_v128_store(sums + x, wasm_i16x8_splat(f->alpha ? -32768 : 0));
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(f->wide))
	{
		const uint8_t *const row = rows + row_offset(i, count, stride);
		/* Without a stride, all rows are the same. */
		const int both = i + 1 < n && stride && !f->alpha;
		add_to_blocks(f, row, both ? stride : 0, sums);
		i += both;
	}
	f->added += n;
	f->fed += n;
	/* There are never more rows of blocks than the table for them has. */
	if (f->added < height || f->lines == f->down.from) {
		f->added = f->added < height ? f->added : 0;
		return n;
	}
	f->added = 0;
	if (height < f->block.h)
		fill_blocks(f, sums, height);
	const int line = make_room(f);
	if (line && same_row((const uint8_t *) f->wide, size, size / 4))
		repeat_line(f, line);
	else {
		reduce_line(f, sums, line, (const uint8_t *) f->wide, size);
		f->side = !f->side;
	}
	return n;
}

/* Finish the new rows which need no more source rows. */
static void
finish_rows(Filter *f, uint8_t *out)
PROMISE(
	needs(LANCZOS_FILTER(f) && FILTER_ROWS(f) && FILTER_KEPT(f) && NEW_ROW(f) && FILTER_RESULT(f, out))
	needs(f->done >= 0 && f->done <= f->out_h && IN_RESULT(f, f->changed) && LANCZOS_STATE(f))
	writes(f->done, f->window, f->changed, whole(f->line), whole(out))
	gives(f->done >= 0 && f->done <= f->out_h && IN_RESULT(f, f->changed) && FILTER_WINDOW(f) && f->window.end > f->lines)
)
{
	const int lines = 5 * f->row_pairs, size = PADDED(f->out_w);
	while (f->window.end <= f->lines)
	LOOP(
		writes(f->done, f->window, f->changed, whole(f->line), whole(out))
		keeps(f->done >= 0 && f->done <= f->out_h && FILTER_WINDOW(f) && IN_RESULT(f, f->changed))
		lessens(f->out_h - f->done)
	)
	{
		lanczos_rows(f, f->kept + 4 * lines_start(f->window.start - f->first, 2 * f->row_pairs, lines, size),
			f->rows + line_start(f->done, PADDED(f->out_h), f->row_pairs));
		place_row(f, f->line, out);
		f->window = next_window(&f->down, f->done, f->row_pairs, f->first);
	}
}

/* Make room for the groups of a batch. */
static void
strip_room(Strips *s, int i)
{
	Strip *const t = s->strip + i;
	if (t->groups + MOST_LINES / 4 <= s->room)
		return;
	int16_t *const values = s->values + (size_t) i * s->room * s->size, *const begin = s->begin + i * (s->room + 1) * 4;
	const int n = t->groups - t->head;
	if (n + MOST_LINES / 4 > s->room)
		__builtin_trap();
	memmove(values, values + t->head * s->size, 2 * n * s->size);
	memmove(begin, begin + 4 * t->head, 2 * 4 * n);
	t->head = 0;
	t->groups = n;
}

/* The next source rows */
typedef struct {
	const uint8_t *row[MOST_ROWS];
	int n;                     /* so many are there */
} Source;

/* The first row of a line, from the first source row of this batch on */
#define LINE_START(f, line) (block_start((f)->h, (f)->block.h, (f)->down.from, line) - ((f)->fed - (f)->strips->held))

/* So many groups for these lines */
#define GROUPS(mask) ((__builtin_popcount(mask) + 3) / 4)

/* Get the place for the next group of a strip, whose rows count from these lines on. */
static int16_t *
next_group(Strips *s, int i, const int16_t begin[4])
{
	Strip *const t = s->strip + i;
	int16_t *const all = s->begin + i * (s->room + 1) * 4 + 4 * t->groups;
	memcpy(all, begin, 8);
	for (int k = 1; t->groups && k < 4 && all[-k] == NEVER; k++)
		all[-k] = begin[0];
	return s->values + ((size_t) i * s->room + t->groups++) * s->size;
}

/* Reduce the columns of a strip in four rows with 16 bits. */
static void
wide_strip(const Filter *f, int i, const int16_t *const row[4], int16_t *values)
{
	const Strips *const s = f->strips;
	const int x = STRIP * i, columns = f->out_w - x < STRIP ? f->out_w - x : STRIP;
	(f->alpha ? group_clear : group_wide)(row, s->place + x, (const int16_t (*)[2]) s->weights + x * f->column_pairs, f->column_pairs, columns, values, f->block.one);
}

/* Add the new lines of a batch to strips which are next to each other and have the same ones. */
static void
add_groups(Filter *f, const Source *source, uint32_t mask, int from, int end)
{
	Strips *const s = f->strips;
	const Strip *const a = s->strip + from, *const b = s->strip + end - 1;
	const int pairs = (b->first - a->first) / 2 + b->pairs;
	while (mask) {
		int lines[4];
		int16_t begin[4] = { NEVER, NEVER, NEVER, NEVER };
		int n = 0;
		for (; n < 4 && mask; n++, mask &= mask - 1) {
			lines[n] = __builtin_ctz(mask);
			begin[n] = f->lines + lines[n];
		}
		const uint8_t *row[4];
		for (int i = 0; i < 4; i++)
			row[i] = source->row[lines[i < n ? i : n - 1]] + 4 * a->first;
		if (!f->alpha)
			pack_opaque(row, pairs, f->w - a->first, s->packed);
		else if (s->wary > 0 || !pack_looking(row, pairs, f->w - a->first, s->packed)) {
			if (s->wary > 0)
				s->wary--;
			else
				s->wary = s->patience *= s->patience < 256 ? 2 : 1;
			const int16_t *wide[4];
			for (int i = 0; i < 4; i++) {
				int16_t *const to = s->wide + 4 * PADDED(f->w) * (i < n ? i : n - 1);
				if (i < n)
					widen(row[i], to, between(1, 2 * pairs, f->w - a->first), 1);
				wide[i] = to;
			}
			for (int i = from; i < end; i++) {
				const int16_t *part[4];
				for (int k = 0; k < 4; k++)
					part[k] = wide[k] + 4 * (s->strip[i].first - a->first);
				wide_strip(f, i, part, next_group(s, i, begin));
			}
			continue;
		}
		for (int i = from; i < end; i++) {
			const int x = STRIP * i, columns = f->out_w - x < STRIP ? f->out_w - x : STRIP;
			const uint8_t *const packed = s->packed + 24 * ((s->strip[i].first - a->first) / 2);
			const int16_t (*const weights)[2] = (const int16_t (*)[2]) s->weights + x * f->column_pairs;
			int16_t *const values = next_group(s, i, begin);
			if (f->alpha)
				group_looked(packed, s->place + x, weights, f->column_pairs, columns, values, f->block.one);
			else
				group_opaque(packed, s->place + x, weights, f->column_pairs, columns, values);
		}
	}
}

/* Make the next new row. */
STEP void
strip_line(Filter *f)
{
	Strips *const s = f->strips;
	const int n = 2 * f->row_pairs, base = f->window.start, until = f->window.end;
	const Pair *const table = f->rows + f->done * f->row_pairs;
	int sum = 0;
	for (int k = 0; k < f->row_pairs; k++) {
		s->sums[2 * k] = sum;
		sum += table[k].weight[0];
		s->sums[2 * k + 1] = sum;
		sum += table[k].weight[1];
	}
	s->sums[n] = sum;
	int16_t weights[8 * 64];
	const int16_t *before = NULL;
	int those = 0;
	for (int i = 0; i < s->count; i++) {
		Strip *const t = s->strip + i;
		const int16_t *const begins = s->begin + i * (s->room + 1) * 4;
		while (t->head + 1 < t->groups && begins[4 * t->head + 4] <= base)
			t->head++;
		const int16_t *const b = begins + 4 * t->head;
		/* Lines of a batch can be behind the window. */
		int groups = t->groups - t->head;
		while (groups > 1 && b[4 * groups - 4] >= until)
			groups--;
		const int16_t *const values = s->values + ((size_t) i * s->room + t->head) * s->size;
		uint8_t *const line = f->line + 4 * STRIP * i;
		int lane = 0;
		while (lane < 3 && b[lane + 1] <= base)
			lane++;
		if (lane + 1 == 4 * groups || b[lane + 1] >= until) {
			if (f->alpha)
				strip_flat_clear(values, lane, line);
			else
				strip_flat(values, lane, line);
			continue;
		}
		int same = before && those == groups;
		for (int k = 0; same && k < groups; k++)
			same = !memcmp(b + 4 * k, before + 4 * k, 8);
		if (!same) {
			int last = 0;
			for (int k = 0; k < 4 * groups; k++) {
				const int next = k + 1 < 4 * groups ? between(0, b[k + 1] - base, n) : n;
				const int v = s->sums[next] - s->sums[last];
				weights[2 * (k & ~3) + (k & 3)] = weights[2 * (k & ~3) + 4 + (k & 3)] = v;
				last = next;
			}
			before = b;
			those = groups;
		}
		if (f->alpha)
			strip_clear(values, weights, groups, line);
		else
			strip_opaque(values, weights, groups, line);
	}
}

/* Which of these lines differ from the one above, for the pixels of a strip */
STEP uint32_t
new_lines(const Filter *f, const Strip *t, int count, int rows)
{
	const Strips *const s = f->strips;
	const int h = f->block.h;
	uint64_t differ = 0;
	for (int i = t->from; i < t->end; i++)
		differ |= s->differ[i];
	/* The last of these rows has the highest bit. */
	uint32_t mask = 0;
	if (h == 1)
		mask = differ >> (64 - rows);
	else
		for (int i = 0; i < count; i++) {
			const int line = f->lines + i, start = LINE_START(f, line), end = LINE_START(f, line + 1), whole = LINE_START(f, line - (line > 0));
			const int same = line && end - start == h && start - whole == h && !(differ << (rows - end) >> (64 - (2 * h - 1)));
			mask |= (uint32_t) !same << i;
		}
	return f->lines ? mask : mask | 1;
}

/* Are n pixels the same? Rows often differ where the last ones did, so this looks there first. */
static int
same_again(const uint8_t *above, const uint8_t *row, int n, int *where)
{
	if (n < 16)
		return !memcmp(above, row, 4 * n);
	const size_t step = row - above;
	if (!same_sixteen(row + 4 * *where, above + 4 * *where, step))
		return 0;
	for (int x = 0; x < n; x += 16) {
		const int at = x + 16 < n ? x : n - 16;
		if (!same_sixteen(row + 4 * at, above + 4 * at, step)) {
			*where = at;
			return 0;
		}
	}
	return 1;
}

/* Turn the pending lines of blocks into a group for each strip that has a new one. */
static void
take_lines(Filter *f)
{
	Strips *const s = f->strips;
	const int n = s->pending, first = !s->number[0];
	for (int i = 0; i < s->count; i++) {
		const Strip *const t = s->strip + i;
		const int width = between(1, 2 * t->pairs, (f->blocks + 1 & ~1) - t->first);
		const int16_t *row[4];
		int16_t begin[4] = { NEVER, NEVER, NEVER, NEVER };
		int count = 0;
		for (int k = 1; k <= n; k++) {
			const uint8_t *const above = (const uint8_t *) (s->slot[k - 1] + 4 * t->first), *const now = (const uint8_t *) (s->slot[k] + 4 * t->first);
			if ((k > 1 || !first) && same_again(above, now, 2 * width, &s->strip[i].where))
				continue;
			row[count] = (const int16_t *) now;
			begin[count++] = s->number[k];
		}
		if (!count)
			continue;
		for (int k = count; k < 4; k++)
			row[k] = row[count - 1];
		strip_room(s, i);
		wide_strip(f, i, row, next_group(s, i, begin));
	}
	int16_t *const last = s->slot[0];
	s->slot[0] = s->slot[n];
	s->slot[n] = last;
	if (n < 4) { /* A line that isn't complete is behind them. */
		int16_t *const next = s->slot[1];
		s->slot[1] = s->slot[n + 1];
		s->slot[n + 1] = next;
	}
	else {
		int16_t *const next = s->slot[1];
		s->slot[1] = s->slot[5];
		s->slot[5] = next;
	}
	s->number[0] = 1;
	s->pending = 0;
}

/* The same for blocks. Lines are complete rows of them. */
static void
block_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	Strips *const s = f->strips;
	const int bh = f->block.h;
	const size_t size = 4 * f->w;
	if (!f->fed)
		s->number[0] = 0;
	for (int used = 0; used < count;) {
		const int n = between(1, count - used, MOST_ROWS);
		const uint8_t *const batch = rows + used * stride;
		int16_t equal[MOST_ROWS];
		for (int i = 0; i < n; i++) {
			const uint8_t *const row = batch + i * stride, *const above = i ? row - stride : s->hold;
			s->equal = (i || f->fed) && (row == above || same_again(above, row, f->w, &s->where)) ? between(0, s->equal + 1, 1000) : 0;
			equal[i] = s->equal;
		}
		memcpy(s->hold, batch + (n - 1) * stride, size);
		for (int i = 0; i < n;) {
			const int line = s->seen, top = block_start(f->h, bh, f->down.from, line), height = block_start(f->h, bh, f->down.from, line + 1) - top;
			const int left = height - f->added, more = left < n - i ? left : n - i;
			if (!f->added && more == bh && equal[i + bh - 1] >= 2 * bh - 1 && line > 0 && top - block_start(f->h, bh, f->down.from, line - 1) == bh) {
				s->seen++;
				i += bh;
				continue;
			}
			int16_t *const sums = s->slot[1 + s->pending];
			if (!f->added)
				for (uint32_t x = 0; x < BLOCK_ROW(f) / 2; x += 8)
					wasm_v128_store(sums + x, wasm_i16x8_splat(f->alpha ? -32768 : 0));
			for (int k = 0; k < more; k++) {
				const int both = k + 1 < more && stride && !f->alpha;
				add_to_blocks(f, batch + (i + k) * stride, both ? stride : 0, sums);
				k += both;
			}
			i += more;
			f->added += more;
			if (f->added < height)
				break;
			f->added = 0;
			if (height < bh)
				fill_blocks(f, sums, height);
			s->number[1 + s->pending++] = line;
			s->seen++;
			if (s->pending == 4)
				take_lines(f);
		}
		used += n;
		f->fed += n;
		if (s->pending && f->fed == f->h)
			take_lines(f);
		f->lines = s->pending ? s->number[1] : s->seen;
		while (f->window.end <= f->lines) {
			strip_line(f);
			place_row(f, f->line, out);
			f->window = next_window(&f->down, f->done, f->row_pairs, 0);
		}
	}
}

static void
strip_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	if (f->block.w > 1) {
		block_rows(f, rows, stride, count, out);
		return;
	}
	Strips *const s = f->strips;
	const size_t size = 4 * f->w;
	/* The last rows can be more than one batch. */
	for (int used = 0; used < count || (f->fed == f->h && f->lines < f->down.from);) {
		Source source;
		const int held = s->held, more = between(0, count - used, MOST_ROWS - held), all = held + more;
		const uint8_t *const next = rows + used * stride;
		for (int i = 0; i < held; i++)
			source.row[i] = s->hold + (1 + i) * size;
		for (int i = 0; i < more; i++)
			source.row[held + i] = next + i * stride;
		used += more;
		f->fed += more;
		s->held = all;             /* for LINE_START */
		int lines = 0;
		while (lines < MOST_LINES && f->lines + lines < f->down.from && LINE_START(f, f->lines + lines + 1) <= all)
			lines++;
		const int last = f->fed == f->h;
		if (lines >= 4 && !(last && f->lines + lines == f->down.from))
			lines &= ~3;
		else if (!last && all < HOLD)
			lines = 0;
		const int n = lines ? LINE_START(f, f->lines + lines) : 0;
		if (n) {
			const uint8_t *const above = f->lines ? s->hold : source.row[0];
			const int old = held < n ? held : n;
			if (old)
				compare_rows(above, s->hold + size, size, old, f->w, s->differ);
			if (n > old)
				compare_rows(old ? source.row[old - 1] : above, next, stride, n - old, f->w, s->differ);
			uint32_t masks[MOST_SAMPLES / STRIP];
			for (int k = 0; k < s->count; k++)
				if ((masks[k] = new_lines(f, s->strip + k, lines, n)))
					strip_room(s, k);
			for (int from = 0, k; from < s->count; from = k) {
				uint32_t mask = masks[from];
				/* Neighbours can take a line that isn't new for them if it costs no other group. */
				for (k = from + 1; k < s->count; k++) {
					const uint32_t both = mask | masks[k];
					if (masks[k] != mask && (__builtin_popcount(mask) < 3 || __builtin_popcount(masks[k]) < 3 || GROUPS(both) > GROUPS(mask) || GROUPS(both) > GROUPS(masks[k])))
						break;
					mask = both;
				}
				add_groups(f, &source, mask, from, k);
			}
			f->lines += lines;
			memmove(s->hold, source.row[n - 1], size);
			while (f->window.end <= f->lines) {
				strip_line(f);
				place_row(f, f->line, out);
				f->window = next_window(&f->down, f->done, f->row_pairs, 0);
			}
		}
		for (int i = n; i < all; i++)
			memmove(s->hold + (1 + i - n) * size, source.row[i], size);
		s->held = all - n;
	}
}

/* The same for a large reduction, with blocks of the source */
static void
lanczos_block_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
PROMISE(
	needs(NEXT_ROWS(f, rows, stride, count, out) && f->way == WAY_LANCZOS && f->block.w >= 2)
	writes(whole(out), FILTER_CHANGES(f))
	gives(FILTER_STATE(f))
)
{
	for (int i = 0; i < count;)
	LOOP(
		writes(i, f->fed, f->added, f->side, f->lines, f->done, f->first, f->window, f->changed, whole(f->wide), whole(f->kept), whole(f->line), whole(out))
		keeps(i >= 0 && i <= count && f->fed == entered(f->fed) + i && FILTER_STATE(f))
		lessens(count - i)
	)
	{
		adds_up(i, count - i - 1, count - 1, stride);
		i += add_source_rows(f, rows + row_offset(i, count, stride), stride, count - i);
		finish_rows(f, out);
	}
}

static void
lanczos_picture_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
PROMISE(
	needs(NEXT_ROWS(f, rows, stride, count, out) && f->way == WAY_LANCZOS && f->block.w == 1)
	writes(whole(out), FILTER_CHANGES(f))
	gives(FILTER_STATE(f))
)
{
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, f->fed, f->lines, f->done, f->first, f->window, f->changed, whole(f->wide), whole(f->kept), whole(f->line), whole(out))
		keeps(i >= 0 && i <= count && f->fed == entered(f->fed) + i && FILTER_STATE(f))
		lessens(count - i)
	)
	{
		(void) row_offset(i, count, stride); /* only for the proof */
		keep_source_row(f, rows + row_offset(i ? i - 1 : 0, count, stride), i ? stride : 0);
		finish_rows(f, out);
	}
}

static void
copy_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
PROMISE(
	needs(NEXT_ROWS(f, rows, stride, count, out) && f->way == WAY_COPY)
	writes(whole(out), FILTER_CHANGES(f))
	gives(FILTER_STATE(f))
)
{
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, f->fed, f->done, f->changed, whole(out))
		keeps(i >= 0 && i <= count && f->fed == entered(f->fed) + i && f->done == f->fed && IN_RESULT(f, f->changed))
		lessens(count - i)
	)
	{
		place_row(f, rows + row_offset(i, count, stride), out);
		f->fed++;
	}
}

void
resize_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	const int left = f->h - f->fed, n = count < left ? count : left;
	if (n <= 0)
		return;
	/* Less rows need less memory. */
	(void) row_offset(n - 1, count, stride);
	if (f->way == WAY_LANCZOS && f->strips)
		strip_rows(f, rows, stride, n, out);
	else if (f->way == WAY_HALF)
		half_rows(f, rows, stride, n, out);
	else if (f->way == WAY_AREA)
		area_rows(f, rows, stride, n, out);
	else if (f->way == WAY_LANCZOS && f->block.w > 1)
		lanczos_block_rows(f, rows, stride, n, out);
	else if (f->way == WAY_LANCZOS)
		lanczos_picture_rows(f, rows, stride, n, out);
	else
		copy_rows(f, rows, stride, n, out);
}

/* Go back to the first row. */
static void
restart(Filter *f)
PROMISE(
	needs(object(f, sizeof(Filter)) && FILTER_SIZES(f))
	needs(f->way != WAY_LANCZOS || (f->row_pairs >= 1 && f->row_pairs <= MOST_PAIRS && FILTER_BLOCKS(f) && FILTER_DOWN(f)))
	writes(f->fed, f->next, f->done, f->first, f->window, f->total, f->clear, f->added, f->side, f->lines, f->changed)
	gives(FILTER_STATE(f))
)
{
	f->fed = f->next = f->done = f->first = f->total = f->clear = f->added = f->side = f->lines = 0;
	f->changed = (Rect) { 0 };
	if (f->strips)
		strips_restart(f);
	if (f->way == WAY_LANCZOS)
		f->window = next_window(&f->down, 0, f->row_pairs, 0);
}

void
resize_frame(Filter *f, const uint8_t *pixels, uint8_t *out)
{
	restart(f);
	(void) picture_size(f->w, f->h);
	resize_rows(f, pixels, 4 * f->w, f->h, out);
}

Rect
resize_update(Filter *f, const uint8_t *pixels, uint8_t *picture)
{
	f->update = 1;
	resize_frame(f, pixels, picture);
	f->update = 0;
	return f->changed;
}

/* ---- Memory ---- */

/* What the proofs have to know about a filter without buffers */
#define NEW_FILTER(f) (object(f, sizeof(Filter)) && FILTER_SIDES(f) && !(f)->columns && !(f)->rows && !(f)->held && \
	!(f)->sums && !(f)->wide && !(f)->kept)

static int
allocate_areas(Filter *f, int grid)
PROMISE(
	needs(NEW_FILTER(f))
	writes(f->way, f->x, f->y, f->column_pairs, pointer(f->columns), pointer(f->sums), heap)
	gives(returned ? f->way == WAY_AREA && FILTER_SIZES(f) && FILTER_COLUMNS(f) && object(f->sums, WIDE_ROW(f->w))
		: OWNED(f->columns) && OWNED(f->sums))
	gives(!returned || (heap_grew(AREA_BYTES(f)) && heap_peak(AREA_BYTES(f))))
)
{
	const int w = f->w, h = f->h, out_w = f->out_w, out_h = f->out_h;
	Pair *columns;
	f->way = WAY_AREA;
	f->x = areas_axis(w, out_w, grid, COLUMNS_MOST);
	f->y = areas_axis(h, out_h, grid, f->alpha ? CLEAR_MOST : OPAQUE_MOST);
	f->column_pairs = areas_table(&f->x, &columns);
	f->columns = columns;
	/* Columns can use a pixel behind the last one, with the weight zero. */
	f->sums = calloc(PADDED(w) + 2, 4 * sizeof(*f->sums));
	if (!f->columns || !f->sums)
		return 0;
	place_pairs(columns, product(PADDED(out_w), f->column_pairs), w, 4 * sizeof(*f->sums));
	return 1;
}

static int
allocate_lanczos(Filter *f, int pad_x, int pad_y)
PROMISE(
	needs(NEW_FILTER(f) && pad_x >= 0 && pad_x <= 7 && pad_y >= 0 && pad_y <= 7)
	writes(f->way, f->block, f->blocks, f->down, f->column_pairs, f->row_pairs, heap)
	writes(pointer(f->columns), pointer(f->rows), pointer(f->wide), pointer(f->kept))
	gives(returned ? f->way == WAY_LANCZOS && FILTER_BLOCKS(f) && FILTER_COLUMNS(f) && FILTER_ROWS(f) && object(f->wide, WIDE_SIZE(f)) && FILTER_KEPT(f)
		: OWNED(f->columns) && OWNED(f->rows) && OWNED(f->wide) && OWNED(f->kept))
	gives(!returned || (heap_grew(LANCZOS_BYTES(f)) && heap_peak(LANCZOS_BYTES(f))))
)
{
	const int w = f->w, h = f->h, out_w = f->out_w, out_h = f->out_h;
	Pair *columns, *rows;
	f->way = WAY_LANCZOS;
	const PixelBlock block = f->block = resize_block(w, h, out_w, out_h);
	/* The centers of the new pixels depend on the true extent. */
	const Lanczos across = even_pairs(blocks_axis(w, out_w, pad_x, block.w, block.one));
	f->blocks = across.from;
	f->down = blocks_axis(h, out_h, pad_y, block.h, LANCZOS_ONE);
	f->column_pairs = lanczos_table(&across, &columns);
	f->columns = columns;
	f->row_pairs = lanczos_table(&f->down, &rows);
	f->rows = rows;
	f->wide = calloc(WIDE_SIZE(f), 1);
	if (!f->columns || !f->rows || !f->wide)
		return 0;
	f->kept = malloc(product(5 * f->row_pairs, PADDED(out_w)) * 4 * sizeof(*f->kept));
	if (!f->kept)
		return 0;
	return 1;
}

/* Choose the way for the sizes in f, and prepare its buffers. */
static int
allocate(Filter *f, int pad_x, int pad_y, enum Kernel kernel)
PROMISE(
	needs(NEW_FILTER(f) && !f->line && pad_x >= 0 && pad_x <= 7 && pad_y >= 0 && pad_y <= 7)
	writes(f->way, f->x, f->y, f->block, f->blocks, f->down, f->column_pairs, f->row_pairs, heap)
	writes(pointer(f->columns), pointer(f->rows), pointer(f->line), pointer(f->held), pointer(f->sums), pointer(f->wide), pointer(f->kept))
	gives(returned ? FILTER_SIZES(f) && FILTER_BUFFERS(f) : FILTER_OWNED(f))
	gives(!returned || (heap_grew(FILTER_BYTES(f) - sizeof(Filter)) && heap_peak(FILTER_BYTES(f) - sizeof(Filter))))
)
{
	const int w = f->w, h = f->h, out_w = f->out_w, out_h = f->out_h;
	f->way = WAY_COPY;
	if (w == out_w && h == out_h && !pad_x && !pad_y)
		return 1;
	if (!(f->line = malloc(4 * PADDED(out_w) + 64)))
		return 0;
	if (kernel != KERNEL_LANCZOS && w == 2 * out_w && h == 2 * out_h) {
		f->way = WAY_HALF;
		return !!(f->held = malloc(4 * w));
	}
	if (kernel == KERNEL_GRID || (kernel == KERNEL_AREA && areas_fit(h, out_h)))
		return allocate_areas(f, kernel == KERNEL_GRID);
	return allocate_lanczos(f, pad_x, pad_y);
}

Filter *
resize_new(int w, int h, int out_w, int out_h, int orientation, int alpha, int pad_x, int pad_y, enum Kernel kernel)
{
	/* It's proven that this is true for all pictures that the readers accept,
	 * see Sizes in Claims.lean. So do not add other conditions here. The resizer
	 * needs memory for a few rows only, whatever the number of pixels. */
	if (!resizable(w, h, out_w, out_h, orientation, pad_x, pad_y))
		return NULL;
	Filter *const f = calloc(1, sizeof(*f));
	if (!f)
		return NULL;
	*f = (Filter) { .w = w, .h = h, .out_w = out_w, .out_h = out_h, .orientation = orientation, .alpha = !!alpha };
	if (!allocate(f, pad_x, pad_y, kernel)) {
		resize_free(f);
		return NULL;
	}
	if (f->way == WAY_LANCZOS)
		f->strips = strips_new(f);
	restart(f);
	return f;
}

void
resize_free(Filter *f)
{
	if (!f)
		return;
	strips_free(f->strips);
	free(f->columns);
	free(f->rows);
	free(f->line);
	free(f->held);
	free(f->sums);
	free(f->wide);
	free(f->kept);
	free(f);
}
