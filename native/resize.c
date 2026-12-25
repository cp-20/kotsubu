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
	LANCZOS_ONE = 1 << 14,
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
add_rows(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int n, int16_t *sums, int w, int start)
{
	const uint8_t *a = rows + at[0], *b = rows + at[n > 1 ? 1 : 0], *c = rows + at[n > 2 ? 2 : 0], *d = rows + at[n > 2 ? 3 : 0];
	const vec wa = wasm_i16x8_splat(weights[0]), wb = wasm_i16x8_splat(weights[n > 1 ? 1 : 0]);
	const vec wc = wasm_i16x8_splat(weights[n > 2 ? 2 : 0]), wd = wasm_i16x8_splat(weights[n > 2 ? 3 : 0]);
	const vec bias = SPLAT16(-32768);
#define ADD(p, weight) do { \
		const vec v = wasm_v128_load(p); \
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
	add_rows(rows, at, weights, 1, sums, w, start);
}

STEP void
add_two_rows(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int16_t *sums, int w, int start)
ADDS_ROWS(rows, at, weights, sums, w)
{
	add_rows(rows, at, weights, 2, sums, w, start);
}

STEP void
add_four_rows(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int16_t *sums, int w, int start)
ADDS_ROWS(rows, at, weights, sums, w)
{
	add_rows(rows, at, weights, 4, sums, w, start);
}

/* The same for a row in which some pixels are translucent, or transparent
 * with a hidden color. It adds color * alpha / 255, so many times. */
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

static void
add_part(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int n, int clear, int16_t *sums, int w, int start)
{
	if (clear > 1)
		add_clear_again(rows, at, weights, sums, w, start, clear);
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
 * nothing may follow them. clear: how many times to add a row that isn't opaque, or 0 for others */
static void
add_group(Filter *f, const uint8_t *rows, size_t stride, int count, const Group *g, int clear)
PROMISE(
	needs(AREA_FILTER(f) && AREA_TOTAL(f) && count >= 1 && SOURCE_ROWS(rows, stride, count, f->w))
	needs(object(g, sizeof(*g)) && GROUP(*g, count) && (g->n == 1 || g->n == 2 || g->n == 4) && g->sum <= f->y.most - f->total)
	needs(clear >= 0 && clear <= MOST_SAMPLES)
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

enum { OPAQUE, HIDDEN, TRANSLUCENT };

/* HIDDEN means that all pixels are opaque or zero. */
STEP int
row_kind(const uint8_t *row, int w)
PROMISE(needs(w >= 1 && w <= MOST_SAMPLES && object(row, 4 * w)) writes())
{
	const vec opaque = SPLAT32(0xff000000), zero = wasm_i32x4_const(0, 0, 0, 0);
	vec all = opaque;
	int x = 0;
	for (; x + 4 <= w; x += 4)
	COUNTS(x, w, all)
		all = wasm_v128_and(all, wasm_v128_load(row + 4 * x));
	uint32_t rest[4] = { 0 };
	memcpy(rest, row + 4 * x, 4 * (w - x));
	int clear = !wasm_i32x4_all_true(wasm_i32x4_eq(all, opaque));
	for (int i = 0; i < w - x; i++)
	COUNTS(i, w - x, clear)
		clear |= rest[i] < 0xff000000;
	if (!clear)
		return OPAQUE;
#define PLAIN(v) wasm_i32x4_all_true(wasm_v128_or(wasm_i32x4_eq(v, zero), wasm_u32x4_ge(v, opaque)))
	for (x = 0; x + 4 <= w; x += 4)
	COUNTS(x, w)
	{
		const vec v = wasm_v128_load(row + 4 * x);
		if (!PLAIN(v))
			return TRANSLUCENT;
	}
	const vec v = wasm_v128_load(rest);
	return PLAIN(v) ? HIDDEN : TRANSLUCENT;
#undef PLAIN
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
			if (kind == TRANSLUCENT) {
				const Group one = { 1, { row, row, row, row }, { weight }, weight };
				add_group(f, rows, stride, count, &one, 1);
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
		add_group(f, row, 0, 1, &group, kind == TRANSLUCENT ? equal : 0);
	}
}

INLINE vec
finished_pixel(vec sums, const Finish *k, int clear)
{
	return clear ? clear_pixel(sums, k) : opaque_pixel(sums, k);
}

INLINE void
finish_columns(const Filter *f, int clear)
{
	const int16_t *const sums = f->sums;
	const Pair *const table = f->columns, *at = table;
	const int n = f->out_w, pairs = f->column_pairs, sum = areas_sum(&f->x);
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

#define NEW_ROW(f) object((f)->line, 4 * PADDED((f)->out_w))

STEP void
finish_opaque(const Filter *f)
PROMISE(needs(AREA_FILTER(f) && AREA_TOTAL(f) && FILTER_COLUMNS(f) && NEW_ROW(f)) writes(whole(f->line)))
{
	finish_columns(f, 0);
}

STEP void
finish_clear(const Filter *f)
PROMISE(needs(AREA_FILTER(f) && AREA_TOTAL(f) && FILTER_COLUMNS(f) && NEW_ROW(f)) writes(whole(f->line)))
{
	finish_columns(f, 1);
}

/* ---- Lanczos ---- */

/* 16-bit pixels: colors, or colors times alpha minus 32768 */
STEP void
widen(const uint8_t *row, int16_t *out, int w, int alpha)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(row, 4 * w) && object(out, 8 * PADDED(w)))
	writes(whole(out))
)
{
	const vec opaque = SPLAT32(0xff000000), flip = SPLAT16(-32768);
	const vec low_alpha = LOW_ALPHA, high_alpha = HIGH_ALPHA;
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
		vec low = wasm_u16x8_extend_low_u8x16(full), high = wasm_u16x8_extend_high_u8x16(full);
		if (alpha) {
			low = wasm_v128_xor(wasm_i16x8_mul(low, pick(v, low_alpha)), flip);
			high = wasm_v128_xor(wasm_i16x8_mul(high, pick(v, high_alpha)), flip);
		}
		wasm_v128_store(out, low);
		wasm_v128_store(out + 8, high);
	}
}

/* What the proofs have to know about a filter for Lanczos */
#define LANCZOS_FILTER(f) (object(f, sizeof(Filter)) && FILTER_SIZES(f) && (f)->way == WAY_LANCZOS && \
	(f)->row_pairs >= 1 && (f)->row_pairs <= MOST_PAIRS)
#define LINES(f, rows, n) (PRODUCT(n, PADDED((f)->out_w)) <= 1 << 28 && object(rows, 8 * PRODUCT(n, PADDED((f)->out_w))))

/* Reduce the columns. The results have 6 more bits than colors, or a quarter
 * of the products with alpha. */
STEP void
lanczos_columns(const Filter *f, int16_t *out)
PROMISE(
	needs(LANCZOS_FILTER(f) && FILTER_COLUMNS(f) && object(f->wide, WIDE_ROW(f->w)) && object(out, 8 * PADDED(f->out_w)))
	writes(whole(out))
)
{
	const int16_t *const wide = f->wide;
	const Pair *const table = f->columns, *at = table;
	const int n = f->out_w, pairs = f->column_pairs, shift = f->alpha ? 16 : 8;
	const uint32_t all = product(PADDED(n), pairs);
	const vec start = wasm_i32x4_splat(f->alpha ? 32768 * LANCZOS_ONE + (1 << 15) : 1 << 7);
	(void) product(0, pairs);
	WALKS(at);
	WALKS(out);
	for (int x = 0; x < n; x += 2, out += 8)
	LOOP(
		writes(x, at, out, whole(out))
		keeps(x >= 0 && x % 2 == 0 && x <= PADDED(n) && WALKED(at, sizeof(Pair) * PRODUCT(x, pairs)) && WALKED(out, 8 * x))
		lessens(PADDED(n) - x)
	)
	{
		inside(x, 2, PADDED(n), pairs);
		AGAIN(at);
		AGAIN(out);
		const vec a = column(wide, f->w, table, all, &at, pairs, start);
		const vec b = column(wide, f->w, table, all, &at, pairs, start);
		wasm_v128_store(out, wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(a, shift), wasm_i32x4_shr(b, shift)));
	}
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

/* Is a row the same as the next one, `step` bytes behind it? Photos differ in the first pixels. */
static int
same_row(const uint8_t *last, size_t step, int w)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && step <= 1 << 16 && object(last, step + 4 * w))
	writes()
)
{
	const uint8_t *const row = last + step;
	int x = 0;
	for (; x + 16 <= w; x += 16)
	LOOP(writes(x) keeps(x >= 0 && x <= w) lessens(w - x))
	{
		const uint8_t *const p = row + 4 * x, *const q = last + 4 * x;
		const vec a = wasm_v128_xor(wasm_v128_load(p), wasm_v128_load(q));
		const vec b = wasm_v128_xor(wasm_v128_load(p + 16), wasm_v128_load(q + 16));
		const vec c = wasm_v128_xor(wasm_v128_load(p + 32), wasm_v128_load(q + 32));
		const vec d = wasm_v128_xor(wasm_v128_load(p + 48), wasm_v128_load(q + 48));
		if (wasm_v128_any_true(wasm_v128_or(wasm_v128_or(a, b), wasm_v128_or(c, d))))
			return 0;
	}
	return !memcmp(row + 4 * x, last + 4 * x, 4 * (w - x));
}

/* Reduce the columns of a source row, which is `step` bytes behind the last one, and keep
 * that. If both are the same, so are the results. The step is 0 if the last one isn't there
 * any more. */
static void
keep_source_row(Filter *f, const uint8_t *last, size_t step)
PROMISE(
	needs(LANCZOS_FILTER(f) && FILTER_COLUMNS(f) && FILTER_KEPT(f) && object(f->wide, WIDE_ROW(f->w)))
	needs(step <= 1 << 16 && object(last, step + 4 * f->w))
	needs(f->fed >= 0 && f->fed < f->h && FILTER_WINDOW(f) && f->fed - f->first <= KEPT_ROWS(f) && f->window.end > f->fed)
	writes(f->fed, f->first, whole(f->wide), whole(f->kept))
	gives(f->fed == before(f->fed) + 1 && FILTER_WINDOW(f) && f->fed - f->first <= KEPT_ROWS(f) && f->window.end >= f->fed)
)
{
	const int lines = 5 * f->row_pairs, size = PADDED(f->out_w);
	if (f->fed - f->first == KEPT_ROWS(f)) {
		/* Move the rows which are still necessary to the start. */
		const int start = f->window.start < f->fed ? f->window.start : f->fed, n = f->fed - start;
		memmove(f->kept, f->kept + 4 * lines_start(start - f->first, n, lines, size), 8 * product(n, size));
		f->first = start;
	}
	const int n = f->fed - f->first;
	int16_t *const out = f->kept + 4 * line_start(n, lines, size);
	if (step && n && same_row(last, step, f->w)) {
		adds_up(n - 1, 1, n, size);
		(void) product(1, size);
		memcpy(out, f->kept + 4 * line_start(n - 1, lines, size), 8 * size);
	}
	else {
		widen(last + step, f->wide, f->w, f->alpha);
		lanczos_columns(f, out);
	}
	f->fed++;
}

/* Finish the new rows which need no more source rows. */
static void
finish_rows(Filter *f, uint8_t *out)
PROMISE(
	needs(LANCZOS_FILTER(f) && FILTER_ROWS(f) && FILTER_KEPT(f) && NEW_ROW(f) && FILTER_RESULT(f, out))
	needs(f->fed >= 0 && f->fed <= f->h && f->done >= 0 && f->done <= f->out_h && IN_RESULT(f, f->changed))
	needs(FILTER_WINDOW(f) && f->fed - f->first <= KEPT_ROWS(f))
	writes(f->done, f->window, f->changed, whole(f->line), whole(out))
	gives(f->done >= 0 && f->done <= f->out_h && IN_RESULT(f, f->changed) && FILTER_WINDOW(f) && f->window.end > f->fed)
)
{
	const int lines = 5 * f->row_pairs, size = PADDED(f->out_w);
	while (f->window.end <= f->fed)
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

static void
lanczos_picture_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
PROMISE(
	needs(NEXT_ROWS(f, rows, stride, count, out) && f->way == WAY_LANCZOS)
	writes(whole(out), FILTER_CHANGES(f))
	gives(FILTER_STATE(f))
)
{
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, f->fed, f->done, f->first, f->window, f->changed, whole(f->wide), whole(f->kept), whole(f->line), whole(out))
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
	if (f->way == WAY_HALF)
		half_rows(f, rows, stride, n, out);
	else if (f->way == WAY_AREA)
		area_rows(f, rows, stride, n, out);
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
	needs(f->way != WAY_LANCZOS || (f->row_pairs >= 1 && f->row_pairs <= MOST_PAIRS && AXIS(f->down) && f->down.from == f->h && f->down.to == f->out_h))
	writes(f->fed, f->next, f->done, f->first, f->window, f->total, f->clear, f->changed)
	gives(FILTER_STATE(f))
)
{
	f->fed = f->next = f->done = f->first = f->total = f->clear = 0;
	f->changed = (Rect) { 0 };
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
	writes(f->way, f->down, f->column_pairs, f->row_pairs, heap)
	writes(pointer(f->columns), pointer(f->rows), pointer(f->wide), pointer(f->kept))
	gives(returned ? f->way == WAY_LANCZOS && FILTER_COLUMNS(f) && FILTER_ROWS(f) && object(f->wide, WIDE_ROW(f->w)) && FILTER_KEPT(f)
		: OWNED(f->columns) && OWNED(f->rows) && OWNED(f->wide) && OWNED(f->kept))
	gives(!returned || (heap_grew(LANCZOS_BYTES(f)) && heap_peak(LANCZOS_BYTES(f))))
)
{
	const int w = f->w, h = f->h, out_w = f->out_w, out_h = f->out_h;
	Pair *columns, *rows;
	f->way = WAY_LANCZOS;
	/* The centers of the new pixels depend on the true extent. */
	const Lanczos across = lanczos_axis(w, out_w, 8 * w - pad_x, 8 * out_w, 0, LANCZOS_ONE);
	f->down = lanczos_axis(h, out_h, 8 * h - pad_y, 8 * out_h, 0, LANCZOS_ONE);
	f->column_pairs = lanczos_table(&across, &columns);
	f->columns = columns;
	f->row_pairs = lanczos_table(&f->down, &rows);
	f->rows = rows;
	f->wide = calloc(PADDED(w) + 2, 4 * sizeof(*f->wide));
	if (!f->columns || !f->rows || !f->wide)
		return 0;
	f->kept = malloc(product(5 * f->row_pairs, PADDED(out_w)) * 4 * sizeof(*f->kept));
	if (!f->kept)
		return 0;
	place_pairs(columns, product(PADDED(out_w), f->column_pairs), w, 4 * sizeof(*f->wide));
	return 1;
}

/* Choose the way for the sizes in f, and prepare its buffers. */
static int
allocate(Filter *f, int pad_x, int pad_y, enum Kernel kernel)
PROMISE(
	needs(NEW_FILTER(f) && !f->line && pad_x >= 0 && pad_x <= 7 && pad_y >= 0 && pad_y <= 7)
	writes(f->way, f->x, f->y, f->down, f->column_pairs, f->row_pairs, heap)
	writes(pointer(f->columns), pointer(f->rows), pointer(f->line), pointer(f->held), pointer(f->sums), pointer(f->wide), pointer(f->kept))
	gives(returned ? FILTER_SIZES(f) && FILTER_BUFFERS(f) : FILTER_OWNED(f))
	gives(!returned || (heap_grew(FILTER_BYTES(f) - sizeof(Filter)) && heap_peak(FILTER_BYTES(f) - sizeof(Filter))))
)
{
	const int w = f->w, h = f->h, out_w = f->out_w, out_h = f->out_h;
	f->way = WAY_COPY;
	if (w == out_w && h == out_h && !pad_x && !pad_y)
		return 1;
	if (!(f->line = malloc(4 * PADDED(out_w))))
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
	restart(f);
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
