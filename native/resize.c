#define INSIDE_RESIZE
#include "resize.h"
#include <stdlib.h>
#include <string.h>
#include "areas.h"
#include "finish.h"
#include "geometry.h"
#include "lanczos.h"
#include "marks.h"
#include "simd.h"
#include "strips.h"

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
	needs(w >= 1 && w <= MOST_SAMPLES && pairs >= 1 && pairs <= MOST_PAIRS && object(row, AREA_ROW(w, pairs)))
	needs(all <= 1 << 25 && object(table, sizeof(Pair) * all) && PLACED(table, all, w, 8) && pairs <= all)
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

/* The same if all of the pairs follow the first one: then there are fewer places to load. */
INLINE vec
column_in_order(const int16_t *row, int w, const Pair *table, uint32_t all, const Pair **at, int pairs, vec total)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && pairs >= 1 && pairs <= MOST_PAIRS && object(row, AREA_ROW(w, pairs)))
	needs(all <= 1 << 25 && object(table, sizeof(Pair) * all) && PLACED(table, all, w, 8) && pairs <= all)
	needs(object(at, sizeof(*at)) && NEXT_ENTRIES(*at, pairs, table, all))
	writes(pointer(*at))
	gives(points(*at, before(*at) + pairs))
)
{
	const Pair *const p = *at;
	(void) w, (void) table, (void) all; /* only for the promise */
	for (int i = 0; i < pairs; i++)
	COUNTS(i, pairs, total)
	{
		const vec both = any_of(p, wasm_v128_load((const char *) row + p->offset + 16 * i));
		const vec channels = zip_low16(both, high_halves(both, both));
		total = wasm_i32x4_add(total, wasm_i32x4_dot_i16x8(channels, wasm_v128_load32_splat(p[i].weight)));
		/* LLVM would load all of them first, and that takes more registers than there are. */
		IN_ORDER(total);
	}
	*at = p + pairs;
	return total;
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
			v[i] = wasm_i32x4_add(sums, bias);
		}
		wasm_v128_store(out, clear_pixels(v[0], v[1], v[2], v[3], &finish, 0));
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

/* Weights with 7 bits allow products of bytes, of which each instruction has 16. */
enum { MOST_DOTS = 8, SMALL_WEIGHT = 127 };

#ifdef CBMC
/* The module without relaxed SIMD uses dot_of_bytes(). Read each vector
 * from one array of bytes, so its byte and word views agree. Each pair of
 * seven-bit weights must give the scalar sum. Proof: values; bytewise; separate */
#define DOT_RIGHT(i) (b[2 * i] > 127 || b[2 * i + 1] > 127 || returned.h[i] == a[2 * i] * b[2 * i] + a[2 * i + 1] * b[2 * i + 1])
vec
dot_pairs(const int8_t *a, const uint8_t *b)
PROMISE(
	needs(object(a, 16) && object(b, 16))
	writes()
	gives(DOT_RIGHT(0) && DOT_RIGHT(1) && DOT_RIGHT(2) && DOT_RIGHT(3))
	gives(DOT_RIGHT(4) && DOT_RIGHT(5) && DOT_RIGHT(6) && DOT_RIGHT(7))
)
{
	return dot_of_bytes(wasm_v128_load(a), wasm_v128_load(b));
}
#undef DOT_RIGHT
#endif

/* Add n rows, which are `stride` bytes apart, where only the first `count` ones are there, and
 * the others have no weight. One factor of each product has a sign, so samples are 128 less
 * here. Returns the bits that all pixels have. */
INLINE vec
dot_rows(const uint8_t *rows, size_t stride, int count, const int16_t *weights, int n, int16_t *sums, int w, int start)
{
#define PLACE(i) (rows + row_offset((i) < count ? (i) : count - 1, count, stride))
	const uint8_t *a = PLACE(0), *b = PLACE(1), *c = PLACE(n > 2 ? 2 : 0), *d = PLACE(n > 2 ? 3 : 0);
	const uint8_t *e = PLACE(n > 4 ? 4 : 0), *f = PLACE(n > 4 ? 5 : 0), *g = PLACE(n > 6 ? 6 : 0), *h = PLACE(n > 6 ? 7 : 0);
#undef PLACE
	int sum = 0;
	for (int i = 0; i < n; i++)
	LOOP(writes(i, sum) keeps(i >= 0 && i <= n && sum >= 0 && sum <= SMALL_WEIGHT * i) lessens(n - i))
		sum += weights[i];
#define TWO(i) wasm_i16x8_splat((int16_t) (weights[i] | weights[(i) + 1] << 8))
	const vec ab = TWO(0), cd = TWO(n > 2 ? 2 : 0), ef = TWO(n > 4 ? 4 : 0), gh = TWO(n > 6 ? 6 : 0);
#undef TWO
	const vec bias = wasm_i16x8_splat((int16_t) (128 * sum - (start ? 32768 : 0))), flip = SPLAT8(-128);
	vec all = wasm_i32x4_const_splat(-1);
	WALKS(a);
	WALKS(b);
	WALKS(c);
	WALKS(d);
	WALKS(e);
	WALKS(f);
	WALKS(g);
	WALKS(h);
	WALKS(sums);
#define WAY (entered(w) - w)
	for (; w > 0; w -= 4)
	LOOP(
		writes(w, a, b, c, d, e, f, g, h, all, sums, whole(sums))
		keeps(w >= 0 && w <= entered(w) && w % 4 == 0 && WALKED(a, 4 * WAY) && WALKED(b, 4 * WAY) &&
			WALKED(c, n > 2 ? 4 * WAY : 0) && WALKED(d, n > 2 ? 4 * WAY : 0) && WALKED(e, n > 4 ? 4 * WAY : 0) && WALKED(f, n > 4 ? 4 * WAY : 0) &&
			WALKED(g, n > 6 ? 4 * WAY : 0) && WALKED(h, n > 6 ? 4 * WAY : 0) && WALKED(sums, 8 * WAY))
		lessens(w)
	)
	{
		AGAIN(a);
		AGAIN(b);
		AGAIN(c);
		AGAIN(d);
		AGAIN(e);
		AGAIN(f);
		AGAIN(g);
		AGAIN(h);
		AGAIN(sums);
		vec low = bias, high = bias;
		if (!start) {
			low = wasm_i16x8_add(low, wasm_v128_load(sums));
			high = wasm_i16x8_add(high, wasm_v128_load(sums + 8));
		}
#define ADD(p, q, weight) do { \
		const vec p_ = wasm_v128_load(p), q_ = wasm_v128_load(q), s_ = wasm_v128_xor(p_, flip), t_ = wasm_v128_xor(q_, flip); \
		all = wasm_v128_and(all, wasm_v128_and(p_, q_)); \
		low = wasm_i16x8_add(low, wasm_i16x8_relaxed_dot_i8x16_i7x16(zip_low8(s_, t_), weight)); \
		high = wasm_i16x8_add(high, wasm_i16x8_relaxed_dot_i8x16_i7x16(zip_high8(s_, t_), weight)); \
		p += 16; \
		q += 16; \
	} while (0)
		ADD(a, b, ab);
		if (n > 2)
			ADD(c, d, cd);
		if (n > 4)
			ADD(e, f, ef);
		if (n > 6)
			ADD(g, h, gh);
#undef ADD
		wasm_v128_store(sums, low);
		wasm_v128_store(sums + 8, high);
		sums += 16;
	}
#undef WAY
	return all;
}

/* The same as a function for each number of rows. Returns whether all pixels are opaque. */
#define DOT_ROWS(name, n) STEP int \
name(const uint8_t *rows, size_t stride, int count, const int16_t *weights, int16_t *sums, int w, int start) \
PROMISE( \
	needs(w >= 0 && w <= MOST_SAMPLES && w % 4 == 0 && count >= 1 && count <= n) \
	needs(SOURCE_ROWS(rows, stride, count, w) && object(weights, MOST_DOTS * sizeof(*weights)) && object(sums, 8 * w)) \
	needs(every(i, MOST_DOTS, weights[i] >= 0 && weights[i] <= SMALL_WEIGHT)) \
	writes(whole(sums)) \
) \
{ \
	const vec all = start ? dot_rows(rows, stride, count, weights, n, sums, w, 1) : dot_rows(rows, stride, count, weights, n, sums, w, 0); \
	return wasm_i32x4_all_true(wasm_u32x4_ge(all, SPLAT32(0xff000000))); \
}
DOT_ROWS(dot_rows_2, 2)
DOT_ROWS(dot_rows_4, 4)
DOT_ROWS(dot_rows_6, 6)
DOT_ROWS(dot_rows_8, 8)

/* Rows with some translucent pixels. They add color * alpha / 255, and a single one so many times. */
INLINE void
add_clear(const uint8_t *rows, const uint32_t *at, const int16_t *weights, const int n, int16_t *sums, int w, int start, const int again)
{
	const uint8_t *a = rows + at[0], *b = rows + at[n > 1 ? 1 : 0], *c = rows + at[n > 2 ? 2 : 0], *d = rows + at[n > 2 ? 3 : 0];
#define FACTOR(i) ((weights[i] * 65536 / 255 + 1) / 2)
	const int one = FACTOR(0), two = n > 1 ? FACTOR(1) : 0, three = n > 2 ? FACTOR(2) : 0, four = n > 2 ? FACTOR(3) : 0;
#undef FACTOR
	const vec ka = wasm_i16x8_splat(one), kb = wasm_i16x8_splat(two), kc = wasm_i16x8_splat(three), kd = wasm_i16x8_splat(four);
	const vec opaque = SPLAT32(0xff000000), flip = SPLAT16(-32768), low_alpha = LOW_ALPHA, high_alpha = HIGH_ALPHA;
	const vec bias = wasm_i16x8_splat((uint32_t) again * (one + two + three + four) - (start ? 32768 : 0)), times_n = wasm_i16x8_splat(again);
	/* The products need all 16 bits, but this multiplies signed ones. */
#define ADD(p, k) do { \
		const vec v = wasm_v128_load(p), full = wasm_v128_or(v, opaque); \
		const vec products = times(wasm_v128_xor(wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(full), pick(v, low_alpha)), flip), k); \
		low = wasm_i16x8_add(low, again == 1 ? products : wasm_i16x8_mul(products, times_n)); \
		const vec others = times(wasm_v128_xor(wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(full), pick(v, high_alpha)), flip), k); \
		high = wasm_i16x8_add(high, again == 1 ? others : wasm_i16x8_mul(others, times_n)); \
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
			low = wasm_i16x8_add(low, wasm_v128_load(sums));
			high = wasm_i16x8_add(high, wasm_v128_load(sums + 8));
		}
		ADD(a, ka);
		a += 16;
		if (n > 1) {
			ADD(b, kb);
			b += 16;
		}
		if (n > 2) {
			ADD(c, kc);
			c += 16;
			ADD(d, kd);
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
add_clear_row(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int16_t *sums, int w, int start)
ADDS_ROWS(rows, at, weights, sums, w)
{
	add_clear(rows, at, weights, 1, sums, w, start, 1);
}

STEP void
add_two_clear(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int16_t *sums, int w, int start)
ADDS_ROWS(rows, at, weights, sums, w)
{
	add_clear(rows, at, weights, 2, sums, w, start, 1);
}

STEP void
add_four_clear(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int16_t *sums, int w, int start)
ADDS_ROWS(rows, at, weights, sums, w)
{
	add_clear(rows, at, weights, 4, sums, w, start, 1);
}

STEP void
add_clear_again(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int16_t *sums, int w, int start, int again)
PROMISE(
	needs(again >= 1 && again <= MOST_SAMPLES)
	ADDING_ROWS(rows, at, weights, sums, w)
)
{
	add_clear(rows, at, weights, 1, sums, w, start, again);
}

enum { MASKED = -1, OPAQUE, HIDDEN, TRANSLUCENT };

/* Apart from the other rows, which take less time without it */
STEP void
add_clear_rows(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int n, int16_t *sums, int w, int start)
{
	if (n == 1)
		add_clear_row(rows, at, weights, sums, w, start);
	else if (n == 2)
		add_two_clear(rows, at, weights, sums, w, start);
	else
		add_four_clear(rows, at, weights, sums, w, start);
}

static void
add_part(const uint8_t *rows, const uint32_t *at, const int16_t *weights, int n, int clear, int16_t *sums, int w, int start)
{
	if (clear > 1)
		add_clear_again(rows, at, weights, sums, w, start, clear);
	else if (clear == MASKED)
		add_masked_row(rows, at, weights, sums, w, start);
	else if (clear)
		add_clear_rows(rows, at, weights, n, sums, w, start);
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
#define AREA_FILTER(f) (object(f, sizeof(Filter)) && FILTER_SIZES(f) && FILTER_CHOICE(f) && (f)->way == WAY_AREA && \
	(f)->column_pairs >= 1 && (f)->column_pairs <= MOST_PAIRS && object((f)->sums, AREA_ROW((f)->w, (f)->column_pairs)))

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
	const int from = f->above.start, whole = f->above.end & ~3, rest = f->above.end & 3, start = !f->total;
	const uint32_t at[4] = { row_offset(g->row[0], count, stride), row_offset(g->row[1], count, stride),
		row_offset(g->row[2], count, stride), row_offset(g->row[3], count, stride) };
	add_part(rows + 4 * from, at, g->weight, g->n, clear, f->sums + 4 * from, whole - from, start);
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

static int
add_dot_rows(const uint8_t *rows, size_t stride, int n, const int16_t *weights, int16_t *sums, int w, int start)
{
	if (n > 6)
		return dot_rows_8(rows, stride, n, weights, sums, w, start);
	if (n > 4)
		return dot_rows_6(rows, stride, n, weights, sums, w, start);
	if (n > 2)
		return dot_rows_4(rows, stride, n, weights, sums, w, start);
	return dot_rows_2(rows, stride, n, weights, sums, w, start);
}

/* Add up to eight rows with small weights, whose sum is `sum`. Returns whether all pixels in the chosen columns are opaque. */
static int
add_dots(Filter *f, const uint8_t *rows, size_t stride, int n, const int16_t *weights, int sum)
PROMISE(
	needs(AREA_FILTER(f) && AREA_TOTAL(f) && n >= 1 && n <= MOST_DOTS && SOURCE_ROWS(rows, stride, n, f->w))
	needs(object(weights, MOST_DOTS * sizeof(*weights)) && sum >= 0 && sum <= f->y.most - f->total)
	needs(every(i, MOST_DOTS, weights[i] >= 0 && weights[i] <= SMALL_WEIGHT))
	writes(whole(f->sums), f->total)
	gives(f->total == before(f->total) + sum)
)
{
	const int from = f->above.start, whole = f->above.end & ~3, rest = f->above.end & 3, start = !f->total;
	int opaque = 1;
	if (from < whole)
		opaque = add_dot_rows(rows + 4 * from, stride, n, weights, f->sums + 4 * from, whole - from, start);
	if (rest) {
		/* Nothing may follow the last pixels, so add copies. What isn't there counts as opaque. */
		uint8_t tails[MOST_DOTS][16];
		memset(tails, 0xff, sizeof(tails));
		for (int i = 0; i < n; i++)
		COUNTS(i, n, whole(tails))
			memcpy(tails[i], rows + row_offset(i, n, stride) + 4 * whole, 4 * rest);
		/* For the proof: n rows are not more than all of `tails`. */
		(void) line_start(n - 1, MOST_DOTS, sizeof(tails[0]));
		(void) product(MOST_DOTS, sizeof(tails[0]));
		opaque &= add_dot_rows(tails[0], sizeof(tails[0]), n, weights, f->sums + 4 * whole, 4, start);
	}
	f->total += sum;
	return opaque;
}

/* Subtract a row that add_dots() has added with this weight. */
static void
take_back(Filter *f, const uint8_t *row, int weight)
PROMISE(
	needs(AREA_FILTER(f) && object(row, 4 * f->w) && weight >= 0 && weight <= SMALL_WEIGHT)
	writes(whole(f->sums))
)
{
	const int whole = f->w & ~3, rest = f->w & 3;
	const uint32_t at[4] = { 0 };
	const int16_t less[4] = { -weight };
	uint32_t tail[4] = { 0 };
	add_one_row(row, at, less, f->sums, whole, 0);
	if (rest) {
		memcpy(tail, row + 4 * whole, 4 * rest);
		add_one_row((const uint8_t *) tail, at, less, f->sums + 4 * whole, 4, 0);
	}
}

/* Add up to eight rows at once if all of their pixels are opaque. Otherwise nothing changes, and this
 * returns 0. Where that happened it's likely again, so wait longer each time before trying it. */
static int
add_opaque_rows(Filter *f, const uint8_t *rows, size_t stride, int n, int next)
PROMISE(
	needs(AREA_FILTER(f) && AREA_TOTAL(f) && f->done >= 0 && f->done < f->out_h && f->y.whole <= SMALL_WEIGHT)
	needs(n >= 1 && n <= MOST_DOTS && next >= 0 && next <= f->h - n && SOURCE_ROWS(rows, stride, n, f->w))
	needs(WAITING(f))
	writes(whole(f->sums), f->total, f->wait, f->longer)
	gives(AREA_TOTAL(f) && WAITING(f))
)
{
	int16_t weights[MOST_DOTS] = { 0 };
	int sum = 0;
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, sum, whole(weights))
		keeps(i >= 0 && i <= n && sum >= 0 && sum <= f->y.most - f->total && every(k, MOST_DOTS, weights[k] >= 0 && weights[k] <= SMALL_WEIGHT))
		lessens(n - i)
	)
	{
		/* No sample has more than a complete one. This is what makes sure of it. */
		weights[i] = between(0, areas_weight(&f->y, f->done, next + i, f->total + sum), SMALL_WEIGHT);
		sum += weights[i];
	}
	if (add_dots(f, rows, stride, n, weights, sum) || !f->alpha) {
		f->longer = 0;
		return 1;
	}
	f->longer = between(8, 2 * f->longer, 256);
	f->wait = f->longer;
	f->total -= sum;
	/* The next row overwrites the sums if they were empty. */
	for (int i = 0; f->total && i < n; i++)
	LOOP(writes(i, whole(f->sums)) keeps(i >= 0 && i <= n) lessens(n - i))
		take_back(f, rows + row_offset(i, n, stride), weights[i]);
	return 0;
}

/* Add n rows from `first` on, all of which belong to the next new one, and which are those from
 * `next` on in the picture. */
static void
add_any_rows(Filter *f, const uint8_t *rows, size_t stride, int count, int first, int n, int next)
PROMISE(
	needs(AREA_FILTER(f) && AREA_TOTAL(f) && f->done >= 0 && f->done < f->out_h && SOURCE_ROWS(rows, stride, count, f->w))
	needs(first >= 0 && n >= 1 && n <= count && first <= count - n && next >= 0 && next <= f->h - n)
	writes(whole(f->sums), f->total, f->clear, f->rounded)
	gives(AREA_TOTAL(f))
)
{
	/* The opaque rows, and those with translucent pixels */
	Group groups[2] = { { .row = { first, first, first, first } }, { .row = { first, first, first, first } } };
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, whole(groups), whole(f->sums), f->total, f->clear, f->rounded)
		keeps(i >= 0 && i <= n && groups[0].n >= 0 && groups[0].n < 4 && GROUP(groups[0], count) && groups[1].n >= 0 && groups[1].n < 4 && GROUP(groups[1], count))
		keeps(f->total >= 0 && f->total <= f->y.most && groups[0].sum <= f->y.most - f->total && groups[1].sum <= f->y.most - f->total - groups[0].sum)
		lessens(n - i)
	)
	{
		const int row = first + i, weight = areas_weight(&f->y, f->done, next + i, f->total + groups[0].sum + groups[1].sum);
		int clear = 0;
		if (!weight)
			continue;
		if (f->alpha) {
			const int kind = row_kind(rows + row_offset(row, count, stride), f->w);
			f->clear |= kind != OPAQUE;
			f->rounded |= kind == TRANSLUCENT;
			clear = kind == TRANSLUCENT;
			if (kind == MASKED) {
				const Group one = { 1, { row, row, row, row }, { weight }, weight };
				add_group(f, rows, stride, count, &one, MASKED);
				continue;
			}
		}
		Group *const g = groups + clear;
		g->row[g->n] = row;
		g->weight[g->n] = weight;
		g->sum += weight;
		if (++g->n == 4) {
			add_group(f, rows, stride, count, g, clear);
			g->n = g->sum = 0;
		}
	}
	for (int clear = 0; clear < 2; clear++)
	LOOP(
		writes(clear, whole(groups), whole(f->sums), f->total)
		keeps(clear >= 0 && clear <= 2 && GROUP(groups[0], count) && GROUP(groups[1], count) && groups[1].n >= 0 && groups[0].n >= 0)
		keeps(f->total >= 0 && f->total <= f->y.most && (clear > 1 || (groups[1].n < 4 && groups[1].sum <= f->y.most - f->total)))
		keeps(clear > 0 || (groups[0].n < 4 && groups[0].sum <= f->y.most - f->total - groups[1].sum))
		lessens(2 - clear)
	)
	{
		Group *const g = groups + clear;
		if (g->n == 3)
			g->weight[g->n++] = 0;
		if (g->n)
			add_group(f, rows, stride, count, g, clear);
	}
}

/* The same, eight at a time where that is possible */
static void
add_window(Filter *f, const uint8_t *rows, size_t stride, int count, int first, int n)
PROMISE(
	needs(AREA_FILTER(f) && AREA_TOTAL(f) && WAITING(f) && f->done >= 0 && f->done < f->out_h && SOURCE_ROWS(rows, stride, count, f->w))
	needs(first >= 0 && n >= 1 && n <= count && first <= count - n && f->next >= 0 && f->next <= f->h - n)
	writes(whole(f->sums), f->total, f->clear, f->rounded, f->wait, f->longer)
	gives(AREA_TOTAL(f) && WAITING(f))
)
{
	for (int i = 0; i < n;)
	LOOP(
		writes(i, whole(f->sums), f->total, f->clear, f->rounded, f->wait, f->longer)
		keeps(i >= 0 && i <= n && AREA_TOTAL(f) && WAITING(f))
		lessens(n - i)
	)
	{
		const int some = between(1, n - i, MOST_DOTS);
		int done = 0;
		if (f->wait)
			f->wait--;
		/* Rows with alpha have to be opaque in all columns, because the way to finish a new row depends on it. */
		else if (f->y.whole <= SMALL_WEIGHT && (!f->alpha || f->above.end - f->above.start == f->w))
			done = add_opaque_rows(f, rows + rows_offset(first + i, some, count, stride), stride, some, f->next + i);
		if (!done)
			add_any_rows(f, rows, stride, count, first + i, some, f->next + i);
		i += some;
	}
}

/* Add the next n rows, all of which are the same and belong to the next new one. */
static void
add_same_rows(Filter *f, const uint8_t *row, int kind, int n)
PROMISE(
	needs(AREA_FILTER(f) && AREA_TOTAL(f) && f->done >= 0 && f->done < f->out_h && object(row, 4 * f->w))
	needs(n >= 1 && n <= f->h && f->next >= 0 && f->next <= f->h - n)
	writes(whole(f->sums), f->total, f->clear, f->rounded)
	gives(AREA_TOTAL(f))
)
{
	for (int i = 0; i < n;)
	LOOP(
		writes(i, whole(f->sums), f->total, f->clear, f->rounded)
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
		f->rounded |= kind == TRANSLUCENT;
		const Group group = { 1, { 0 }, { kind == TRANSLUCENT ? weight : sum }, sum };
		add_group(f, row, 0, 1, &group, kind == TRANSLUCENT ? equal : kind == MASKED ? MASKED : 0);
	}
}

/* What clear_pixels() needs of a pixel, or an opaque one */
INLINE vec
added_pixel(vec sums, const Finish *k, int clear)
{
	return clear ? sums : opaque_pixel(sums, k);
}

#define NEW_ROW(f) object((f)->line, STRIPS_LINE((f)->out_w))
#define AREA_COLUMNS(f) (AREA_FILTER(f) && AREA_TOTAL(f) && FILTER_COLUMNS(f) && NEW_ROW(f))

INLINE void
finish_columns(const Filter *f, int clear, int pairs)
PROMISE(needs(AREA_COLUMNS(f) && pairs == f->column_pairs) writes(whole(f->line)))
{
	const int16_t *const sums = f->sums;
	const Pair *const table = f->columns, *at = table;
	const int n = f->out_w, from = f->below.start, end = f->below.end, sum = areas_sum(&f->x);
	const uint32_t all = product(PADDED(n), pairs);
	uint8_t *line = f->line;
	const Finish k = FINISH(1.f / (f->total * sum));
	const vec start = wasm_i32x4_splat(32768 * sum), opaque = SPLAT32(0xff000000);
	(void) product(0, pairs);
	WALKS(at);
	WALKS(line);
	inside(from, 4, PADDED(n), pairs);
	at += product(from, pairs);
	line += 4 * from;
	for (int x = from; x < end; x += 4, line += 16)
	LOOP(
		writes(x, at, line, whole(line))
		keeps(x >= from && x % 4 == 0 && x <= PADDED(end) && WALKED(at, sizeof(Pair) * PRODUCT(x, pairs)) && WALKED(line, 4 * x))
		lessens(PADDED(end) - x)
	)
	{
		inside(x, 4, PADDED(n), pairs);
		AGAIN(at);
		AGAIN(line);
		/* Translucent rows gain nothing from the other way to load columns. */
#define NEXT_PIXEL added_pixel((clear ? column : column_in_order)(sums, f->w, table, all, &at, pairs, start), &k, clear)
		const vec a = NEXT_PIXEL, b = NEXT_PIXEL, c = NEXT_PIXEL, d = NEXT_PIXEL;
#undef NEXT_PIXEL
		wasm_v128_store(line, clear ? clear_pixels(a, b, c, d, &k, 0) : wasm_v128_or(narrow_pixels(a, b, c, d), opaque));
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

#define NEW_LINE(f) (object(f, sizeof(Filter)) && FILTER_SIZES(f) && FILTER_CHOICE(f) && IN_RESULT(f, (f)->changed))

#ifdef CBMC
/* One column of the selected strip. Neither end may pass it if the
 * pixel has changed. The first and last differences also show why
 * their bounding rectangle cannot be any smaller. */
anything(change_x);
#define SEEN_CHANGE (!different || (a <= chosen && chosen <= b))
#define FOUND_EDGES (a >= start && b < end && a <= b + 1 && SEEN_CHANGE)
#define STILL_SAME(r, s) ((r).x == (s).x && (r).y == (s).y && (r).w == (s).w && (r).h == (s).h)
#define CHANGE_AT(k) (row[k] != old[PLACE(k, line, w, h, orientation)])
#define HAS_WIDTH(r, x0, x1) ((r).x <= (x0) && (r).x + (r).w > (x1))
#define HAS_HEIGHT(r, y0, y1) ((r).y <= (y0) && (r).y + (r).h > (y1))
#define COVERS_CHANGES(r) (orientation >= 5 ? HAS_WIDTH(r, line, line) && HAS_HEIGHT(r, lo, hi) : \
	HAS_WIDTH(r, lo, hi) && HAS_HEIGHT(r, line, line))
#define TIGHT_SIDE(r, old, field, extent, l, u) \
	(((r).field == (l) || (!rect_empty(old) && (r).field == (old).field)) && \
		((r).field + (r).extent == (u) + 1 || (!rect_empty(old) && (r).field + (r).extent == (old).field + (old).extent)))
#define CHANGE_BOUNDS(r) (TIGHT_SIDE(r, saved, x, w, orientation >= 5 ? line : lo, orientation >= 5 ? line : hi) && \
	TIGHT_SIDE(r, saved, y, h, orientation >= 5 ? lo : line, orientation >= 5 ? hi : line))
#endif

/* Add the pixels of a row which differ to the rectangle of changes. Proof: separate; z3 */
static void
note_changes(Filter *f, const uint32_t *row, const uint32_t *old, int line)
PROMISE(
	needs(NEW_LINE(f) && line >= 0 && line < f->out_h && object(row, 4 * f->out_w) && FILTER_RESULT(f, old))
	writes(f->changed)
	gives(IN_RESULT(f, f->changed))
)
{
	const int w = f->out_w, h = f->out_h, orientation = f->orientation;
	int a = f->below.start, b = f->below.end - 1;
	exchanged(w, h);
	only_proof(
		const int start = f->below.start, end = f->below.end;
		const int chosen = change_x >= start && change_x < end ? change_x : start;
		const int different = row[chosen] != old[pixel_place(chosen, line, w, h, orientation)];
		const Rect saved = f->changed;
	)
	if (orientation == 1 || orientation == 4) {
		const uint32_t *const same = old + line_start(line, h, w);
		while (a + 3 <= b && wasm_i32x4_all_true(wasm_i32x4_eq(wasm_v128_load(row + a), wasm_v128_load(same + a))))
		LOOP(writes(a) keeps(FOUND_EDGES) lessens(w - a))
			a += 4;
	}
	while (a <= b && row[a] == old[pixel_place(a, line, w, h, orientation)])
	LOOP(writes(a) keeps(FOUND_EDGES) lessens(w - a))
		a++;
	while (a < b && row[b] == old[pixel_place(b, line, w, h, orientation)])
	LOOP(writes(b) keeps(FOUND_EDGES && (entered(b) < a || a <= b)) lessens(b))
		b--;
	only_proof(
		__CPROVER_assert(a <= b || (!different && STILL_SAME(f->changed, saved)), "a strip with no differences leaves the rectangle alone");
	)
	if (a > b)
		return;
	only_proof(
		const int lo = MIRRORS(orientation) ? w - 1 - b : a, hi = MIRRORS(orientation) ? w - 1 - a : b;
		(void) pixel_place(a, line, w, h, orientation);
		(void) pixel_place(b, line, w, h, orientation);
		__CPROVER_assert(CHANGE_AT(a) && CHANGE_AT(b), "the two ends of the strip have changed");
		__CPROVER_assert(!different || (ALONG(chosen, w, orientation) >= lo && ALONG(chosen, w, orientation) <= hi),
			"no difference lies outside the two ends");
	)
	const int first = MIRRORS(orientation) ? w - 1 - b : a, n = b - a + 1;
	f->changed = rect_join(f->changed, orientation >= 5 ? (Rect) { line, first, 1, n } : (Rect) { first, line, n, 1 });
	only_proof(
		__CPROVER_assert(rect_empty(saved) || rect_contains(f->changed, saved), "earlier changes stay inside the rectangle");
		__CPROVER_assert(COVERS_CHANGES(f->changed), "the new rectangle includes both ends of the strip");
		__CPROVER_assert(CHANGE_BOUNDS(f->changed), "each edge of the rectangle touches a change");
	)
}

#ifdef CBMC
#include "proofs/memory/strip-place.h"

anything(strip_x);
anything(strip_y);
#define STRIP_POINT(x, y, w, h) ((x) >= 0 && (x) < (w) && (y) >= 0 && (y) < (h))
#define STRIP_IMAGE(w, h, o) ((w) >= 1 && (w) <= MOST_SAMPLES && (h) >= 1 && (h) <= MOST_SAMPLES && (o) >= 1 && (o) <= 8)
#define STRIP_SITE(x, y, w, h, o) (PRODUCT(STRIP_ROW(x, y, w, h, o), STRIP_WIDTH(w, h, o)) + STRIP_COLUMN(x, y, w, h, o))

static uint32_t
strip_site(int x, int y, int w, int h, int o)
PROMISE(
	needs(STRIP_IMAGE(w, h, o) && STRIP_POINT(x, y, w, h))
	writes()
	gives(returned < PRODUCT(w, h) && returned == STRIP_SITE(x, y, w, h, o))
	gives(returned == PLACE(x, STRIP_LINE(y, h, o), w, h, o))
)
{
	exchanged(w, h);
	return line_start(STRIP_ROW(x, y, w, h, o), STRIP_HEIGHT(w, h, o), STRIP_WIDTH(w, h, o)) + STRIP_COLUMN(x, y, w, h, o);
}

/* A different source pixel has a different destination. A forward
 * copy of a whole strip cannot touch a different source row. */
static void
strip_apart(int a, int b, int x, int y, int w, int h, int o)
PROMISE(
	needs(STRIP_IMAGE(w, h, o) && STRIP_POINT(a, b, w, h) && STRIP_POINT(x, y, w, h))
	writes()
	gives((STRIP_SITE(a, b, w, h, o) == STRIP_SITE(x, y, w, h, o)) == (a == x && b == y))
	gives(o >= 5 || b == y || STRIP_SITE(a, b, w, h, o) < PRODUCT(STRIP_LINE(y, h, o), w) ||
		STRIP_SITE(a, b, w, h, o) >= PRODUCT(STRIP_LINE(y, h, o), w) + w)
)
{
	const unsigned i = STRIP_ROW(a, b, w, h, o), j = STRIP_ROW(x, y, w, h, o), width = STRIP_WIDTH(w, h, o);
	(void) line_start(i, STRIP_HEIGHT(w, h, o), width);
	(void) line_start(j, STRIP_HEIGHT(w, h, o), width);
	lines_apart(i, j, width);
	lines_apart(j, i, width);
}

/* The library takes a byte count. Check the actual arguments and
 * identify the corresponding source for every destination in range. */
#define memcpy(dst, src, bytes_) do { \
	uint32_t *const dest_ = (dst); \
	const uint32_t *const source_ = (src); \
	const size_t length_ = (bytes_); \
	const uint32_t start_ = PRODUCT(line, w) + first; \
	const int inside_ = observed >= start_ && observed - start_ < length_ / sizeof(uint32_t); \
	__CPROVER_assert(!copied && dest_ == to + start_ && source_ == from + first && \
		length_ == sizeof(uint32_t) * (end - first) && inside_ == (b == y && a >= first && a < end) && \
		(!inside_ || source_ + (observed - start_) == from + a), "the forward copy has exactly the requested columns"); \
	memcpy(dest_, source_, length_); \
	copied = 1; \
} while (0)

#define STRIP_SO_FAR(until) (to[observed] == (b == y && a >= first && a < (until) ? from[a] : old))
#endif

/* Copy a finished row to its place. Proof: separate; z3 */
static void
place_row(Filter *f, const uint8_t *row, uint8_t *out)
PROMISE(
	needs(NEW_LINE(f) && f->done >= 0 && f->done < f->out_h && object(row, 4 * f->out_w) && FILTER_RESULT(f, out))
	writes(f->done, f->changed, whole(out))
	gives(f->done == before(f->done) + 1 && IN_RESULT(f, f->changed))
)
{
	const int w = f->out_w, h = f->out_h, orientation = f->orientation, y = f->done++, first = f->below.start, end = f->below.end;
	/* Orientations 3, 4, 6 and 7 begin with the last row. */
	const int line = 0xd8 >> orientation & 1 ? h - 1 - y : y;
	const uint32_t *const from = (const uint32_t *) row;
	uint32_t *const to = (uint32_t *) out;
	only_proof(
		const int a = (unsigned) strip_x < (unsigned) w ? strip_x : 0, b = (unsigned) strip_y < (unsigned) h ? strip_y : 0;
		const uint32_t observed = strip_site(a, b, w, h, orientation), old = to[observed];
		__CPROVER_assert(line == STRIP_LINE(y, h, orientation), "the row is measured from the correct edge");
	)
	if (f->update)
		note_changes(f, from, to, line);
	exchanged(w, h);
	if (orientation == 1 || orientation == 4) {
		only_proof(int copied = 0; strip_apart(a, b, first, y, w, h, orientation);)
		memcpy(to + line_start(line, h, w) + first, from + first, 4 * (end - first));
		only_proof(__CPROVER_assert(copied, "a forward row includes a copy");)
		return;
	}
	uint32_t at = pixel_place(first, line, w, h, orientation);
	const int step = PLACE_STEP(h, orientation);
	for (int x = first; x < end; x++, at += step)
	LOOP(
		writes(x, at, whole(out))
		keeps(x >= first && x <= end && (x == w || at == PLACE(x, line, w, h, orientation)))
		keeps(STRIP_SO_FAR(x))
		lessens(end - x)
	)
	{
		(void) pixel_place(x, line, w, h, orientation); /* only for the proof */
		only_proof(strip_apart(a, b, x, y, w, h, orientation);)
		to[at] = from[x];
	}
	only_proof(__CPROVER_assert(STRIP_SO_FAR(end), "the turned strip reaches its last column");)
}
#ifdef CBMC
#undef memcpy
#endif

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
	needs(object(f, sizeof(Filter)) && FILTER_SIZES(f) && FILTER_CHOICE(f) && f->way == WAY_HALF && object(f->held, 4 * f->w) && NEW_ROW(f))
	needs(stride <= 1 << 16 && object(rows, (f->fed & 1 ? 0 : stride) + 4 * f->w))
	writes(whole(f->line))
)
{
	const int from = f->below.start, whole = f->below.end & ~3, rest = f->below.end & 3;
	const uint8_t *const held = f->fed & 1 ? f->held : NULL;
	half_pixels(rows + 8 * from, held ? held + 8 * from : NULL, stride, f->line + 4 * from, whole - from, f->alpha);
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

/* ---- Averages of areas ---- */

static void
all_columns(Filter *f)
PROMISE(
	needs(object(f, sizeof(Filter)) && f->w >= 1 && f->out_w >= 1)
	writes(f->above, f->below)
	gives(FILTER_CHOICE(f))
)
{
	f->above = (Window) { 0, f->w };
	f->below = (Window) { 0, f->out_w };
}

/* Whole groups of four columns which contain these */
static Window
column_groups(Window columns, int w)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && columns.start >= 0 && columns.start < columns.end && columns.end <= w)
	writes()
	gives(COLUMN_GROUPS(returned, w) && returned.start <= columns.start && returned.end >= columns.end)
)
{
	const int end = PADDED(columns.end);
	return (Window) { columns.start & ~3, end < w ? end : w };
}

/* Choose the new columns which can change if these ones of the source do, and all columns above them. */
static void
choose_columns(Filter *f, int start, int end)
PROMISE(
	needs(object(f, sizeof(Filter)) && FILTER_SIZES(f) && f->way != WAY_LANCZOS && start >= 0 && start < end && end <= f->w)
	writes(f->above, f->below)
	gives(FILTER_CHOICE(f))
)
{
	f->below = column_groups(samples_above(start, end, f->w, f->out_w), f->out_w);
	f->above = column_groups(samples_above(f->below.start, f->below.end, f->out_w, f->w), f->w);
}

/* Is there anything to use again from the new row above? An update looks at a part of the columns only. */
static RowRepeats *
repeats_of(const Filter *f)
{
	return f->update ? NULL : f->repeats;
}

/* In promises: a filter whose sums can become a new row, and what that changes */
#define AREA_PARTS(f) (object(f, sizeof(Filter)) && FILTER_SIZES(f) && (f)->way == WAY_AREA && FILTER_BUFFERS(f) && FILTER_CHOICE(f) && \
	AREA_TOTAL(f) && WAITING(f) && (f)->done >= 0 && (f)->done < (f)->out_h && FILTER_KEPT(f) && (!HAS_REPEATS(f) || (f)->repeats->poor <= (f)->done))
#define ROW_CHANGES(f) HAS_REPEATS(f): (f)->above; HAS_REPEATS(f): (f)->below; IF_ANY((f)->line); HAS_REPEATS(f): pointer((f)->line); \
	HAS_REPEATS(f): FIELDS((f)->repeats, current, totals); HAS_REPEATS(f): FIELDS((f)->repeats, used, longer); \
	HAS_REPEATS(f): whole((f)->repeats->all[0]); HAS_REPEATS(f): whole((f)->repeats->lines[0]); HAS_REPEATS(f): whole((f)->repeats->lines[1])
/* and what comparing rows changes before that */
#define COMPARED_CHANGES(f) HAS_REPEATS(f): (f)->repeats->next; HAS_REPEATS(f): (f)->repeats->same
/* In the loop ask where the line is. On return it can be a different line,
 * but `last` must still point to the same bytes. In gives(), within() could
 * choose a fresh offset, so only check the bounds of that pointer here. */
#define SAME_PLACE(p, q) (together(p, q) && moved(p, q) == 0)
#define ROW_PLACES(f, more, at) (FILTER_CHOICE(f) && (!HAS_REPEATS(f) || (!(f)->update && REPEATS_NUMBERS((f)->repeats) && (f)->repeats->poor <= (f)->done + (more) && \
	together((f)->repeats->last, (f)->repeats->copies) && moved((f)->repeats->last, (f)->repeats->copies) >= 0 && \
	moved((f)->repeats->last, (f)->repeats->copies) <= (f)->repeats->spare && \
	((f)->repeats->current ? at((f)->line, (f)->repeats->lines[1]) : at((f)->line, (f)->repeats->lines[0])))))
#define ROW_READY(f) ROW_PLACES(f, 0, SAME_PLACE)
#define ROW_MADE(f, more) ROW_PLACES(f, more, points)

/* Turn the sums into a new row. The columns that are the same as in the one above it are still there. */
static void
finish_row(Filter *f)
PROMISE(
	needs(AREA_PARTS(f))
	writes(ROW_CHANGES(f))
	gives(ROW_MADE(f, 1))
)
{
	RowRepeats *const r = repeats_of(f);
	void (*const finish)(const Filter *) = f->clear ? finish_clear : finish_opaque;
	const int total = f->rounded ? 0 : f->clear ? -f->total : f->total;
	if (!r)
		finish(f);
	else if (!repeats_choose(r, total, &f->line)) {
		/* Comparing was no use if there are more than two totals. */
		if (total && r->totals[0] && r->totals[1])
			r->used = r->chunks;
		finish(f);
	}
	else {
		Window columns;
		for (int chunk = 0; repeats_find(r, &chunk, &columns);)
		LOOP(
			writes(chunk, columns, r->used, f->above, f->below, whole(f->line))
			keeps(chunk >= 0 && chunk <= r->chunks && r->used >= -1 && (chunk == 0 || r->used >= 0) && r->used <= (chunk == 0 ? r->chunks : chunk) && FILTER_CHOICE(f))
			lessens(r->chunks - chunk)
		)
		{
			choose_columns(f, columns.start, columns.end);
			finish(f);
		}
		all_columns(f);
	}
	if (r)
		repeats_next(r, total);
}

/* The sum of the weights of the next new row */
static int
next_total(const Filter *f)
PROMISE(
	needs(object(f, sizeof(Filter)) && FILTER_SIZES(f) && f->way == WAY_AREA && f->done >= 0 && f->done < f->out_h)
	writes()
	gives(returned >= 0 && returned <= f->y.most)
)
{
	const Window rows = areas_window(&f->y, f->done);
	int sum = 0;
	for (int i = rows.start; i < rows.end; i++)
	COUNTS_SUM(i, rows.end, sum, f->y.most)
		sum += areas_weight(&f->y, f->done, i, sum);
	return sum;
}

/* The same for a new row that isn't begun yet, and whose n source rows are all here: also add up only the columns that differ. This
 * is possible if all pixels of the one above are opaque. Returns 0, and changes nothing that matters, if those of this one aren't. */
static int
add_different_columns(Filter *f, const uint8_t *rows, size_t stride, int count, int first, int n)
PROMISE(
	needs(AREA_PARTS(f) && !f->total && SOURCE_ROWS(rows, stride, count, f->w))
	needs(first >= 0 && n >= 1 && n <= count && first <= count - n && f->next >= 0 && f->next <= f->h - n)
	writes(f->total, f->clear, f->rounded, f->wait, f->longer, whole(f->sums); ROW_CHANGES(f))
	gives(AREA_TOTAL(f) && WAITING(f) && (returned || !f->total))
	gives(ROW_MADE(f, returned ? 1 : 0))
)
{
	RowRepeats *const r = repeats_of(f);
	if (!r || (f->alpha && (f->wait || f->y.whole > SMALL_WEIGHT)))
		return 0;
	const int total = next_total(f);
	if (repeats_with(r, total) < 0)
		return 0;
	repeats_choose(r, total, &f->line);
	int opaque = 1;
	Window columns;
	for (int chunk = 0; opaque && repeats_find(r, &chunk, &columns);)
	LOOP(
		writes(chunk, columns, opaque, r->used, f->above, f->below, f->total, f->clear, f->rounded, f->wait, f->longer, whole(f->sums), whole(f->line))
		keeps(chunk >= 0 && chunk <= r->chunks && r->used >= -1 && (chunk == 0 || r->used >= 0) && r->used <= (chunk == 0 ? r->chunks : chunk))
		keeps(FILTER_CHOICE(f) && AREA_TOTAL(f) && WAITING(f))
		lessens(r->chunks - chunk)
	)
	{
		choose_columns(f, columns.start, columns.end);
		f->total = 0;
		if (f->alpha)
			for (int i = 0; opaque && i < n; i += MOST_DOTS)
			LOOP(
				writes(i, opaque, f->total, f->wait, f->longer, whole(f->sums))
				keeps(i >= 0 && i % MOST_DOTS == 0 && i < n + MOST_DOTS && AREA_TOTAL(f) && WAITING(f))
				lessens(n + MOST_DOTS - i)
			)
			{
				const int some = between(1, n - i, MOST_DOTS);
				opaque = add_opaque_rows(f, rows + rows_offset(first + i, some, count, stride), stride, some, f->next + i);
			}
		else
			add_window(f, rows, stride, count, first, n);
		if (opaque)
			finish_opaque(f);
	}
	all_columns(f);
	f->total = 0;
	if (opaque)
		repeats_next(r, total);
	else
		/* What was calculated stays marked as different, so nobody uses it. */
		r->used = -1;
	return opaque;
}

/* A new row is complete, and `last` is the source row behind it. */
static void
next_row(Filter *f, int last, uint8_t *out)
PROMISE(
	needs(NEW_LINE(f) && f->way == WAY_AREA && f->done >= 0 && f->done < f->out_h && NEW_ROW(f) && FILTER_RESULT(f, out) && last >= 1)
	writes(f->done, f->changed, f->total, f->clear, f->rounded, f->next, whole(out))
	gives(f->done == before(f->done) + 1 && IN_RESULT(f, f->changed) && f->total == 0)
	gives(f->next == last || f->next == last - 1)
)
{
	place_row(f, f->line, out);
	f->total = f->clear = f->rounded = 0;
	/* The last row can also be part of the next one. */
	f->next = f->done < f->out_h && areas_window(&f->y, f->done).start < last ? last - 1 : last;
}

/* Add a row so many times. */
static void
area_same_rows(Filter *f, const uint8_t *row, int count, uint8_t *out)
PROMISE(
	needs(count >= 1 && NEXT_ROWS(f, row, 0, count, out) && f->way == WAY_AREA)
	writes(whole(out), FILTER_CHANGES(f))
	gives(FILTER_STATE(f) && f->fed == before(f->fed) + count)
	gives(LAST_SOURCE(f, row))
)
{
	const int from = f->fed, all = from + count, kind = f->alpha ? row_kind(row, f->w) : OPAQUE;
	RowRepeats *const r = repeats_of(f);
	/* The sum of the weights if the last new row only depends on this one */
	int made = 0, same = 0;
	while (f->done < f->out_h && f->next < all)
	LOOP(
		writes(made, same, f->done, f->next, f->total, f->clear, f->rounded, f->wait, f->longer, f->changed, whole(f->sums), whole(out); ROW_CHANGES(f); COMPARED_CHANGES(f))
		keeps(f->done >= 0 && f->done <= f->out_h && AREA_TOTAL(f) && WAITING(f) && IN_RESULT(f, f->changed))
		keeps(f->done == f->out_h || (f->next >= from && f->next <= all))
		keeps(ROW_READY(f) && (!HAS_REPEATS(f) || f->done == f->out_h || (r->next >= f->next && r->next <= f->next + 1 && r->next <= all)))
		keeps(!r || !same || REPEATS_COPY(r, from, row))
		keeps(!r || f->done == f->out_h || r->next == from || !r->same || same)
		lessens(f->out_h - f->done)
	)
	{
		const Window window = areas_window(&f->y, f->done);
		const int last = between(f->next + 1, window.end, all);
		/* The result is the same if the sums are. For translucent rows, those are rounded. */
		const int only = window.start >= from && kind != TRANSLUCENT;
		if (r) {
			stays_there(last - from - 1);
			repeats_compare(r, row, 0, from, window.start, last);
			same |= r->same;
			const int total = last == window.end && f->next == window.start && !f->total ? next_total(f) : 0, which = repeats_with(r, total);
			if (which >= 0 && !repeats_any(r, which)) {
				repeats_choose(r, total, &f->line);
				made = only ? total : 0;
				repeats_next(r, total);
				next_row(f, last, out);
				continue;
			}
		}
		add_same_rows(f, row, kind, last - f->next);
		if (last < window.end) {
			f->next = last;
			break;
		}
		if (!only || f->total != made)
			finish_row(f);
		else if (r)
			repeats_next(r, f->clear ? -made : made);
		made = only ? f->total : 0;
		next_row(f, last, out);
	}
	if (r)
		repeats_keep(r, row, from, all, same);
	f->fed = all;
}

static void
area_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
PROMISE(
	needs(count >= 1 && NEXT_ROWS(f, rows, stride, count, out) && f->way == WAY_AREA)
	writes(whole(out), FILTER_CHANGES(f))
	gives(FILTER_STATE(f) && f->fed == before(f->fed) + count)
	gives(LAST_SOURCE(f, rows + BEFORE_LAST(stride, count)))
)
{
	const int from = f->fed, all = from + count;
	if (!stride) {
		only_proof(stays_there(count - 1);)
		area_same_rows(f, rows, count, out);
		return;
	}
	RowRepeats *const r = repeats_of(f);
	while (f->done < f->out_h && f->next < all)
	LOOP(
		writes(f->done, f->next, f->total, f->clear, f->rounded, f->wait, f->longer, f->changed, whole(f->sums), whole(out); ROW_CHANGES(f); COMPARED_CHANGES(f))
		keeps(f->done >= 0 && f->done <= f->out_h && AREA_TOTAL(f) && WAITING(f) && IN_RESULT(f, f->changed))
		keeps(f->done == f->out_h || (f->next >= from && f->next <= all))
		keeps(ROW_READY(f) && (!HAS_REPEATS(f) || f->done == f->out_h || (r->next >= f->next && r->next <= f->next + 1 && r->next <= all)))
		lessens(f->out_h - f->done)
	)
	{
		const Window window = areas_window(&f->y, f->done);
		const int last = between(f->next + 1, window.end, all), first = f->next - from, n = last - f->next;
		if (r) {
			(void) rows_offset(0, last - from, count, stride);
			repeats_compare(r, rows, stride, from, window.start, last);
		}
		const int whole = last == window.end && f->next == window.start && !f->total;
		if (!whole || !add_different_columns(f, rows, stride, count, first, n)) {
			add_window(f, rows, stride, count, first, n);
			if (last < window.end) {
				f->next = last;
				break;
			}
			finish_row(f);
		}
		next_row(f, last, out);
	}
	if (r)
		repeats_keep(r, rows + row_offset(count - 1, count, stride), from, all, 0);
	f->fed = all;
}

static void
lanczos_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
PROMISE(
	needs(NEXT_ROWS(f, rows, stride, count, out) && f->way == WAY_LANCZOS)
	writes(whole(out), FILTER_CHANGES(f))
	gives(FILTER_STATE(f))
)
{
	for (int i = 0; i < count;)
	LOOP(
		writes(i, f->done, f->changed, whole(f->line), whole(out), STRIPS_CHANGES(f->strips))
		keeps(i >= 0 && i <= count && f->done >= 0 && f->done <= f->out_h && IN_RESULT(f, f->changed))
		keeps(STRIPS_STATE(f->strips) && f->strips->fed == f->fed + i && f->strips->done == f->done)
		lessens(count - i)
	)
	{
		(void) rows_offset(i, count - i, count, stride);
		i += strips_add(f->strips, rows + row_offset(i, count, stride), stride, count - i);
		while (strips_ready(f->strips))
		LOOP(
			writes(f->done, f->changed, whole(f->line), whole(out), STRIPS_CHANGES(f->strips))
			keeps(f->done >= 0 && f->done <= f->out_h && IN_RESULT(f, f->changed))
			keeps(STRIPS_STATE(f->strips) && f->strips->fed == f->fed + i && f->strips->done == f->done)
			lessens(f->out_h - f->done)
		)
		{
			strips_row(f->strips, f->line);
			place_row(f, f->line, out);
		}
	}
	f->fed += count;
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
		lanczos_rows(f, rows, stride, n, out);
	else
		copy_rows(f, rows, stride, n, out);
}

/* Go back to the first row. */
static void
restart(Filter *f)
PROMISE(
	needs(object(f, sizeof(Filter)) && FILTER_SIZES(f) && FILTER_CHOICE(f) && (f->way != WAY_LANCZOS || FILTER_STRIPS(f)) && FILTER_REPEATS(f) && FILTER_KEPT(f))
	writes(f->fed, f->next, f->done, f->total, f->clear, f->rounded, f->wait, f->longer, f->changed; f->way == WAY_LANCZOS: STRIPS_CHANGES(f->strips); REPEATS_CHANGE(f))
	gives(FILTER_STATE(f) && f->fed == 0)
)
{
	f->fed = f->next = f->done = f->total = f->clear = f->rounded = f->wait = f->longer = 0;
	f->changed = (Rect) { 0 };
	if (f->way == WAY_LANCZOS)
		strips_restart(f->strips);
	if (f->repeats)
		repeats_restart(f->repeats);
}

void
resize_frame(Filter *f, const uint8_t *pixels, uint8_t *out)
{
	restart(f);
	(void) picture_size(f->w, f->h);
	resize_rows(f, pixels, 4 * f->w, f->h, out);
}

/* ---- Updates ---- */

Rect
resize_update(Filter *f, const uint8_t *pixels, Rect part, uint8_t *picture)
{
	if (rect_empty(part))
		return (Rect) { 0 };
	f->update = 1;
	if (f->way != WAY_LANCZOS)
		choose_columns(f, part.x, part.x + part.w);
	if (f->way == WAY_LANCZOS || part.h == f->h)
		resize_frame(f, pixels, picture);
	else {
		/* The new rows which can change, and all rows below them. An average also
		 * needs the ones around the part. */
		Window to = { part.y, part.y + part.h }, from = to;
		if (f->way == WAY_HALF) {
			to = (Window) { to.start / 2, (to.end + 1) / 2 };
			from = (Window) { 2 * to.start, 2 * to.end };
		}
		else if (f->way == WAY_AREA) {
			to = samples_above(from.start, from.end, f->h, f->out_h);
			from = samples_above(to.start, to.end, f->out_h, f->h);
		}
		restart(f);
		f->fed = f->next = from.start;
		f->done = to.start;
		const int n = from.end - from.start;
		const uint32_t stride = 4 * f->w;
		/* The last row ends before the picture does. */
		(void) picture_size(f->w, f->h);
		inside(from.start, n - 1, f->h - 1, stride);
		resize_rows(f, pixels + product(from.start, stride), stride, n, picture);
	}
	f->update = 0;
	all_columns(f);
	return f->changed;
}

/* ---- Memory ---- */

/* What the proofs have to know about a filter without buffers */
#define NEW_FILTER(f) (object(f, sizeof(Filter)) && FILTER_SIDES(f) && (f)->columns == NULL && (f)->held == NULL && \
	(f)->sums == NULL && (f)->repeats == NULL)

static int
allocate_areas(Filter *f)
PROMISE(
	needs(NEW_FILTER(f))
	writes(f->way, f->x, f->y, f->column_pairs, pointer(f->columns), pointer(f->sums), heap)
	gives(returned ? f->way == WAY_AREA && FILTER_SIZES(f) && FILTER_COLUMNS(f) && object(f->sums, AREA_ROW(f->w, f->column_pairs))
		: OWNED(f->columns) && OWNED(f->sums))
	gives(returned || heap_can_fail)
	gives(!returned || (heap_grew(AREA_BYTES(f)) && heap_peak(AREA_BYTES(f))))
)
{
	const int w = f->w, h = f->h, out_w = f->out_w, out_h = f->out_h;
	Pair *columns;
	f->way = WAY_AREA;
	f->x = areas_axis(w, out_w, COLUMNS_MOST);
	f->y = areas_axis(h, out_h, f->alpha ? CLEAR_MOST : OPAQUE_MOST);
	f->column_pairs = areas_table(&f->x, &columns);
	f->columns = columns;
	/* Columns can use pixels behind the last one, with the weight zero. */
	f->sums = calloc(planned_each(PADDED(w) + 2 * f->column_pairs, 4 * sizeof(*f->sums), PLAN_SUMS(w, out_w)));
	if (!f->columns || !f->sums)
		return 0;
	place_pairs(columns, product(PADDED(out_w), f->column_pairs), w, 4 * sizeof(*f->sums));
	return 1;
}

/* Choose the way for the sizes in f, and prepare all of its buffers but the strips. */
static int
allocate(Filter *f, int pad_x, int pad_y, enum Kernel kernel)
PROMISE(
	needs(NEW_FILTER(f) && f->line == NULL)
	writes(f->way, f->x, f->y, f->column_pairs, heap)
	writes(pointer(f->columns), pointer(f->line), pointer(f->held), pointer(f->sums))
	gives(returned ? FILTER_SIZES(f) && FILTER_BLOCKS(f) : FILTER_BLOCKS_OWNED(f))
	gives(returned || heap_can_fail)
	gives(!returned || (heap_grew(FILTER_BLOCK_BYTES(f)) && heap_peak(FILTER_BLOCK_BYTES(f))))
)
{
	const int w = f->w, h = f->h, out_w = f->out_w, out_h = f->out_h;
	f->way = WAY_COPY;
	if (w == out_w && h == out_h && !pad_x && !pad_y)
		return 1;
	if (!(f->line = malloc(planned(STRIPS_LINE(out_w), PLAN_LINE(out_w)))))
		return 0;
	if (!has_lobes(kernel) && w == 2 * out_w && h == 2 * out_h) {
		f->way = WAY_HALF;
		return !!(f->held = malloc(planned(4 * w, PLAN_HELD(w))));
	}
	if (!has_lobes(kernel))
		return allocate_areas(f);
	f->way = WAY_LANCZOS;
	return 1;
}

Filter *
resize_new(int w, int h, int out_w, int out_h, int orientation, int alpha, int pad_x, int pad_y, enum Kernel kernel)
{
	/* It's proven that this is true for all pictures that the readers accept,
	 * see Sizes in Claims.lean. So do not add other conditions here. The resizer
	 * needs memory for a few rows only, whatever the number of pixels. */
	if (!resizable(w, h, out_w, out_h, orientation, pad_x, pad_y))
		return NULL;
	Filter *const f = calloc(1, planned_constant(sizeof(*f), PLAN_FILTER));
	if (!f)
		return NULL;
	*f = (Filter) { .w = w, .h = h, .out_w = out_w, .out_h = out_h, .orientation = orientation, .alpha = !!alpha,
		.above = { 0, w }, .below = { 0, out_w } };
	if (!allocate(f, pad_x, pad_y, kernel) ||
			(f->way == WAY_LANCZOS && !(f->strips = strips_new(w, h, out_w, out_h, f->alpha, pad_x, pad_y, kernel_lobes(kernel))))) {
		resize_free(f);
		return NULL;
	}
	restart(f);
	return f;
}

int
resize_repeats(Filter *f)
{
	if (f->way != WAY_AREA || !repeats_help(f->w, f->h, f->out_h))
		return 1;
	f->repeats = repeats_new(f->w, f->line, STRIPS_LINE(f->out_w));
	return f->repeats != NULL;
}

void
resize_free(Filter *f)
{
	if (!f)
		return;
	strips_free(f->strips);
	repeats_free(f->repeats);
	free(f->columns);
	free(f->line);
	free(f->held);
	free(f->sums);
	free(f);
}
