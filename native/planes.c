#include "planes.h"
#include <stdlib.h>
#include <string.h>
#include "lanczos.h"
#include "simd.h"

/* In planes, rows are cheaper to add up than columns, as in resize.c. Here
 * they also come first because the results are smaller then: source rows need
 * no copy, and only one new row at a time is kept. */

/* The sums of the weights. WebP files have 219 / 255 of the range of JPEG files
 * for brightness, above 16, and 224 / 255 for colors, around 128. */
enum { ONE = 1 << 14, LUMA_ONE = 14071, COLOR_ONE = 14392 };

/* ---- Kernels ---- */

/* The sum of rows with weights. It has six more bits than samples. */
/* Proof: any-loads */
STEP void
sum_rows(const uint8_t *rows, size_t stride, const Pair *weights, int pairs, int16_t *out, int n)
PROMISE(
	needs(n >= 1 && n <= MOST_SAMPLES && pairs >= 1 && pairs <= MOST_PAIRS && stride >= n + 15 && stride <= 1 << 16)
	needs(PRODUCT(2 * pairs, stride) <= 1 << 30 && object(rows, PRODUCT(2 * pairs, stride)))
	needs(object(weights, sizeof(Pair) * pairs) && object(out, 2 * ROUND_UP(n, 16)))
	writes(whole(out))
)
{
	const vec half = SPLAT32(1 << 7);
	(void) product(0, stride);
	(void) product(2 * pairs, stride);
	WALKS(rows);
	WALKS(out);
	for (int x = 0; x < n; x += 16, rows += 16, out += 16)
	LOOP(
		writes(x, rows, out, whole(out))
		keeps(x >= 0 && x % 16 == 0 && x <= ROUND_UP(n, 16) && WALKED(rows, x) && WALKED(out, 2 * x))
		lessens(ROUND_UP(n, 16) - x)
	)
	{
		AGAIN(rows);
		AGAIN(out);
		vec a = half, b = half, c = half, d = half;
		const Pair *p = weights;
		const uint8_t *row = rows;
		int left = pairs;
		WALKS(p);
		WALKS(row);
		for (;;)
		LOOP(
			writes(left, p, row, a, b, c, d)
			keeps(left >= 1 && left <= pairs && WALKED(p, sizeof(Pair) * (pairs - left)) && WALKED(row, PRODUCT(2 * (pairs - left), stride)))
			lessens(left)
		)
		{
			inside(2 * (pairs - left), 2, 2 * pairs, stride);
			AGAIN(p);
			AGAIN(row);
			const vec weight = wasm_v128_load32_splat(p->weight);
			const vec s = wasm_v128_load(row), t = wasm_v128_load(row + stride);
			const vec low = zip_low8(s, t), high = zip_high8(s, t);
			a = wasm_i32x4_add(a, wasm_i32x4_dot_i16x8(wasm_u16x8_extend_low_u8x16(low), weight));
			b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(wasm_u16x8_extend_high_u8x16(low), weight));
			c = wasm_i32x4_add(c, wasm_i32x4_dot_i16x8(wasm_u16x8_extend_low_u8x16(high), weight));
			d = wasm_i32x4_add(d, wasm_i32x4_dot_i16x8(wasm_u16x8_extend_high_u8x16(high), weight));
			if (!--left)
				break;
			p++;
			row += 2 * stride;
		}
		wasm_v128_store(out, wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(a, 8), wasm_i32x4_shr(b, 8)));
		wasm_v128_store(out + 8, wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(c, 8), wasm_i32x4_shr(d, 8)));
	}
}

INLINE vec
add_neighbours(vec a, vec b)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

/* The four sums which make up a new sample, from a row with this number of
 * samples. Where they start is an entry of a table for w new ones. */
INLINE vec
sum_columns(const int16_t *row, int from, const int32_t *table, int w, const int32_t *start, const int16_t *weights, int vectors)
PROMISE(
	needs(from >= 1 && from <= MOST_SAMPLES && w >= 1 && w <= MOST_SAMPLES && vectors >= 1 && vectors <= MOST_PAIRS / 4)
	needs(object(row, 2 * (ROUND_UP(from, 16) + 8 * vectors)) && object(weights, 16 * vectors))
	needs(object(table, 4 * ROUND_UP(w, 8)) && PLACED_BYTES(table, ROUND_UP(w, 8), from) && NEXT_ENTRIES(start, 1, table, ROUND_UP(w, 8)))
	writes()
)
{
	const char *const bytes_of_row = (const char *) row;
	vec sum = wasm_i32x4_dot_i16x8(any_of(start, wasm_v128_load(bytes_of_row + *start)), wasm_v128_load(weights));
	(void) from, (void) table, (void) w; /* only for the promise */
	for (int k = 1; k < vectors; k++)
	COUNTS(k, vectors, sum)
		sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(any_of(start, wasm_v128_load(bytes_of_row + *start + 16 * k)),
			wasm_v128_load(weights + 8 * k)));
	return sum;
}

INLINE void
add_columns(const Plane *p, int vectors, uint8_t *out)
{
	const int16_t *const row = p->sums, *weights = p->weights;
	const int32_t *const table = p->offsets, *start = table;
	const int n = p->w, from = p->from;
	const enum Range range = p->range;
	/* The lobes of the kernel can leave the range. Without that, flat white
	 * and black areas stay flat. */
	const vec least = range == WEBP_BRIGHTNESS ? SPLAT16(16) : SPLAT16(0), most = range == WEBP_BRIGHTNESS ? SPLAT16(235) : SPLAT16(255);
	/* Sums have 20 more bits than samples. */
	const vec more = range == JPEG_RANGE ? SPLAT32(1 << 19) : range == WEBP_BRIGHTNESS ? SPLAT32((16 << 20) + (1 << 19))
		: SPLAT32((128 << 20) - 128 * 64 * COLOR_ONE + (1 << 19));
#define COLUMN(i) sum_columns(row, from, table, n, start + (i), weights + 8 * (i) * vectors, vectors)
#define FOUR(i) wasm_i32x4_shr(wasm_i32x4_add(add_neighbours(add_neighbours(COLUMN(i), COLUMN(i + 1)), \
	add_neighbours(COLUMN(i + 2), COLUMN(i + 3))), more), 20)
	(void) product(0, vectors);
	WALKS(start);
	WALKS(weights);
	WALKS(out);
	for (int x = 0; x < n; x += 8, start += 8, weights += 64 * vectors, out += 8)
	LOOP(
		writes(x, start, weights, out, whole(out))
		keeps(x >= 0 && x % 8 == 0 && x <= ROUND_UP(n, 8))
		keeps(x >= 0 && x <= ROUND_UP(n, 8) && WALKED(start, 4 * x) && WALKED(weights, 16 * PRODUCT(x, vectors)) && WALKED(out, x))
		lessens(ROUND_UP(n, 8) - x)
	)
	{
		inside(x, 8, ROUND_UP(n, 8), vectors);
		AGAIN(start);
		AGAIN(weights);
		AGAIN(out);
		const vec low = FOUR(0), high = FOUR(4);
		const vec v = wasm_i16x8_min(wasm_i16x8_max(wasm_i16x8_narrow_i32x4(low, high), least), most);
		wasm_v128_store64_lane(out, wasm_u8x16_narrow_i16x8(v, v), 0);
	}
#undef FOUR
#undef COLUMN
}

/* The promise of a function which reduces the columns of the sums */
#define FROM_SUMS(p, count, out) PROMISE( \
	needs(object(p, sizeof(Plane)) && PLANE_SIZES(p) && !(p)->copy && (count) && PLANE_COLUMNS(p)) \
	needs(object((p)->sums, 2 * PLANE_SUMS(p)) && object(out, ROUND_UP((p)->w, 8))) \
	writes(whole(out)) \
)

/* Up to 8, up to 16, and any number of weights */
STEP void
add_few_columns(const Plane *p, uint8_t *out)
FROM_SUMS(p, p->vectors == 1, out)
{
	add_columns(p, 1, out);
}

STEP void
add_some_columns(const Plane *p, uint8_t *out)
FROM_SUMS(p, p->vectors == 2, out)
{
	add_columns(p, 2, out);
}

STEP void
add_many_columns(const Plane *p, uint8_t *out)
FROM_SUMS(p, p->vectors >= 1, out)
{
	add_columns(p, p->vectors, out);
}

/* Only change the range to that of WebP files. */
STEP void
convert_row(const uint8_t *row, uint8_t *out, int n, int color)
PROMISE(
	needs(n >= 1 && n <= MOST_SAMPLES && object(row, ROUND_UP(n, 8)) && object(out, ROUND_UP(n, 8)))
	writes(whole(out))
)
{
	const vec factor = color ? SPLAT16(2 * COLOR_ONE) : SPLAT16(2 * LUMA_ONE);
	const vec start = color ? SPLAT16(128 * 128 - COLOR_ONE + 64) : SPLAT16(16 * 128 + 64);
	WALKS(row);
	WALKS(out);
	for (int x = 0; x < n; x += 8, row += 8, out += 8)
	LOOP(
		writes(x, row, out, whole(out))
		keeps(x >= 0 && x % 8 == 0 && x <= ROUND_UP(n, 8) && WALKED(row, x) && WALKED(out, x))
		lessens(ROUND_UP(n, 8) - x)
	)
	{
		AGAIN(row);
		AGAIN(out);
		const vec v = wasm_i16x8_shl(wasm_u16x8_load8x8(row), 7);
		const vec sum = wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_q15mulr_sat(v, factor), start), 7);
		wasm_v128_store64_lane(out, wasm_u8x16_narrow_i16x8(sum, sum), 0);
	}
}

/* Eight rows of n samples become columns of out, where n is a multiple of
 * eight. */
STEP void
turn_rows(const uint8_t *lines, uint8_t *out, int stride, int n)
PROMISE(
	needs(n >= 8 && n <= MOST_SAMPLES && n % 8 == 0 && stride >= 8 && stride <= 1 << 14 && object(lines, 8 * n))
	needs(PRODUCT(n, stride) <= 1 << 27 && object(out, PRODUCT(n, stride) - stride + 8))
	writes(whole(out))
)
{
	int left = n;
	(void) product(0, stride);
	WALKS(lines);
	WALKS(out);
	for (;;)
	LOOP(
		writes(left, lines, out, whole(out))
		keeps(left >= 8 && left % 8 == 0 && left <= n && WALKED(lines, n - left) && WALKED(out, PRODUCT(n - left, stride)))
		lessens(left)
	)
	{
		inside(n - left, 8, n, stride);
		AGAIN(lines);
		AGAIN(out);
#define LINE(i) wasm_v128_load64_zero(lines + (i) * n)
		const vec r0 = LINE(0), r1 = LINE(1), r2 = LINE(2), r3 = LINE(3), r4 = LINE(4), r5 = LINE(5), r6 = LINE(6), r7 = LINE(7);
		const vec a0 = zip_low8(r0, r4), a1 = zip_low8(r1, r5), a2 = zip_low8(r2, r6), a3 = zip_low8(r3, r7);
		const vec b0 = zip_low8(a0, a2), b1 = zip_low8(a1, a3), b2 = zip_high8(a0, a2), b3 = zip_high8(a1, a3);
		const vec c0 = zip_low8(b0, b1), c1 = zip_high8(b0, b1), c2 = zip_low8(b2, b3), c3 = zip_high8(b2, b3);
#undef LINE
		uint8_t *const half = out + 4 * stride;
		wasm_v128_store64_lane(out, c0, 0);
		wasm_v128_store64_lane(out + stride, c0, 1);
		wasm_v128_store64_lane(out + 2 * stride, c1, 0);
		wasm_v128_store64_lane(out + 3 * stride, c1, 1);
		wasm_v128_store64_lane(half, c2, 0);
		wasm_v128_store64_lane(half + stride, c2, 1);
		wasm_v128_store64_lane(half + 2 * stride, c3, 0);
		wasm_v128_store64_lane(half + 3 * stride, c3, 1);
		if (!(left -= 8))
			break;
		lines += 8;
		out = half + 4 * stride;
	}
}

/* ---- Planes ---- */

/* With half the size, a new sample is for two pixels. If their number is odd, the
 * last one has a half behind the picture. Opposite to the source, that is the
 * first. */
static Lanczos
side_axis(Side s, int half, int flip, int one)
{
	return lanczos_axis(s.from, NEW_SAMPLES(s, half), (1 + half) * s.before * s.samples, s.per * s.after,
		half && flip && s.after & 1 ? .5 : 0, one);
}

/* The source rows below the next new one */
static Window
rows_below(const Plane *p)
{
	return p->copy ? (Window) { p->done, p->done + 1 } : next_window(&p->down, p->done, p->row_pairs, p->window.start);
}

/* Copy the weights for new column i, which goes to another place if the result
 * is mirrored. */
static void
place_column(const Plane *p, const Pair *table, int pairs, int i, int to)
PROMISE(
	needs(object(p, sizeof(Plane)) && p->from >= 1 && p->from <= MOST_SAMPLES && p->w >= 1 && p->w <= MOST_SAMPLES)
	needs(pairs >= 1 && pairs <= MOST_PAIRS && p->vectors == (2 * pairs + 7) / 8 && PAIR_TABLE(table, p->w, pairs) && PLANE_COLUMNS(p))
	needs(i >= 0 && i < p->w && to >= 0 && to < p->w)
	writes(whole(p->offsets), whole(p->weights))
	gives(PLACED_BYTES(p->offsets, ROUND_UP(p->w, 8), p->from))
)
{
	const Pair *const from = table + line_start(i, PADDED(p->w), pairs);
	int16_t *const weights = p->weights + 8 * line_start(to, ROUND_UP(p->w, 8), p->vectors);
	/* Each offset is inside of the source. This is what makes sure of it. */
	const uint32_t offset = from->offset, last = p->from - 1;
	p->offsets[to] = (offset < last ? offset : last) * sizeof(*p->sums);
	for (int k = 0; k < pairs; k++)
	COUNTS(k, pairs, whole(p->weights))
	{
		weights[2 * k] = from[k].weight[0];
		weights[2 * k + 1] = from[k].weight[1];
	}
}

/* Prepare the weights so that a new column takes adjacent ones. */
static int
prepare_columns(Plane *p, const Lanczos *across, int flip)
PROMISE(
	needs(object(p, sizeof(Plane)) && object(across, sizeof(*across)) && AXIS(*across) && across->from == p->from && across->to == p->w)
	needs(!p->offsets && !p->weights && !p->sums && !p->copy)
	writes(p->vectors, pointer(p->offsets), pointer(p->weights), pointer(p->sums), heap)
	gives(returned ? p->vectors >= 1 && p->vectors <= MOST_PAIRS / 4 && PLANE_COLUMNS(p) && object(p->sums, 2 * PLANE_SUMS(p))
		: OWNED(p->offsets) && OWNED(p->weights) && OWNED(p->sums))
	gives(!returned || (heap_grew(COLUMN_BYTES(p)) && heap_peak(COLUMN_BYTES(p) + SPARE_BYTES(p))))
)
{
	Pair *table;
	const int pairs = lanczos_table(across, &table), padded = ROUND_UP(p->w, 8), vectors = (2 * pairs + 7) / 8;
	if (!table)
		return 0;
	/* The promise says 4 * vectors instead of pairs. */
	exchanged(PADDED(p->w), pairs);
	exchanged(PADDED(p->w), 4 * vectors);
	inside(0, pairs, 4 * vectors, PADDED(p->w));
	int32_t *const offsets = p->offsets = calloc(padded, sizeof(*offsets));
	int16_t *const weights = p->weights = calloc(product(padded, vectors), 16);
	p->sums = calloc(ROUND_UP(p->from, 16) + 8 * vectors, sizeof(*p->sums));
	p->vectors = vectors;
	if (!offsets || !weights || !p->sums) {
		free(table);
		return 0;
	}
	for (int i = 0; i < p->w; i++)
	LOOP(
		writes(i, whole(offsets), whole(weights))
		keeps(i >= 0 && i <= p->w && PLACED_BYTES(offsets, padded, p->from))
		lessens(p->w - i)
	)
		place_column(p, table, pairs, i, flip ? p->w - 1 - i : i);
	free(table);
	return 1;
}

Plane *
plane_new(Side x, Side y, int orientation, int half, enum Range range, uint8_t *out, int stride)
{
	Plane *const p = calloc(1, sizeof(*p));
	if (!p)
		return NULL;
	/* Orientations 2, 3, 7 and 8 mirror rows, and 3, 4, 6 and 7 columns. */
	const int flip = 0x18c >> orientation & 1;
	half = !!half;
	const Lanczos across = side_axis(x, half, flip, range == JPEG_RANGE ? ONE : range == WEBP_BRIGHTNESS ? LUMA_ONE : COLOR_ONE);
	*p = (Plane) { .from = across.from, .w = across.to, .half = half, .flip = 0xd8 >> orientation & 1,
		.turn = orientation >= 5, .range = range, .out = out, .stride = stride };
	p->down = side_axis(y, half, p->flip, ONE);
	p->h = p->down.to;
	p->copy = !flip && across.step == 1 && p->down.step == 1 && !p->down.first && p->from == p->w && p->down.from == p->h;
	Pair *rows = NULL;
	if ((p->turn && !(p->lines = calloc(8, ROUND_UP(p->w, 8)))) ||
		(!p->copy && (!(p->row_pairs = lanczos_table(&p->down, &rows)) || !prepare_columns(p, &across, flip)))) {
		p->rows = rows;
		plane_free(p);
		return NULL;
	}
	p->rows = rows;
	p->window = rows_below(p);
	return p;
}

void
plane_free(Plane *p)
{
	if (!p)
		return;
	free(p->rows);
	free(p->offsets);
	free(p->weights);
	free(p->sums);
	free(p->lines);
	free(p);
}

int
plane_window(const Plane *p)
{
	return p->copy ? 1 : 2 * p->row_pairs;
}

int
plane_next(const Plane *p)
{
	return p->window.start;
}

static void
repeat_edges(const Plane *p)
PROMISE(
	needs(object(p, sizeof(Plane)) && PLANE_SIZES(p) && PLANE_OUT(p))
	writes(whole(p->out))
)
{
	const int block = PLANE_BLOCK(p), w = PLANE_W(p), h = PLANE_H(p), all_w = ROUND_UP(w, block), all_h = ROUND_UP(h, block);
	const uint32_t stride = p->stride;
	uint8_t *const out = p->out;
	if (w < all_w)
		for (int y = 0; y < h; y++)
		COUNTS(y, h, whole(out))
		{
			uint8_t *const row = out + line_start(y, all_h, stride);
			memset(row + w, row[w - 1], all_w - w);
		}
	const uint8_t *const last = out + line_start(h - 1, all_h, stride);
	for (int y = h; y < all_h; y++)
	COUNTS(y, all_h, whole(out))
	{
		/* This row is behind the last one. */
		adds_up(h - 1, y - (h - 1), y, stride);
		(void) product(y - (h - 1), stride);
		memcpy(out + line_start(y, all_h, stride), last, all_w);
	}
}

/* Make the next new row from the first row of its window on. */
static void
new_plane_row(const Plane *p, const uint8_t *rows, size_t stride, int pairs)
PROMISE(
	needs(object(p, sizeof(Plane)) && PLANE_SIZES(p) && PLANE_BUFFERS(p) && PLANE_OUT(p) && p->done >= 0 && p->done < p->h)
	needs(pairs >= 1 && (p->copy ? pairs == 1 : pairs <= p->row_pairs) && stride >= p->from + 15 && stride <= 1 << 16)
	needs(PRODUCT(2 * pairs, stride) <= 1 << 30 && object(rows, PRODUCT(2 * pairs, stride)))
	writes(whole(p->out); IF_ANY(p->sums); IF_ANY(p->lines))
)
{
	const int padded = ROUND_UP(p->w, 8), all_h = ROUND_UP(PLANE_H(p), PLANE_BLOCK(p));
	/* The new row, or column */
	const int to = p->flip ? p->h - 1 - p->done : p->done;
	uint8_t *const out = p->turn ? p->lines + (to & 7) * padded : p->out + line_start(to, all_h, p->stride);
	if (p->copy) {
		(void) product(2, stride);
		if (p->range == JPEG_RANGE)
			memcpy(out, rows, p->w);
		else
			convert_row(rows, out, p->w, p->range == WEBP_COLORS);
	}
	else {
		sum_rows(rows, stride, p->rows + line_start(p->done, PADDED(p->h), p->row_pairs), pairs, p->sums, p->from);
		if (p->vectors == 1)
			add_few_columns(p, out);
		else if (p->vectors == 2)
			add_some_columns(p, out);
		else
			add_many_columns(p, out);
	}
	if (p->turn && ((to & 7) == (p->flip ? 0 : 7) || p->done == p->h - 1)) {
		(void) lines_start(0, padded, all_h, p->stride);
		turn_rows(p->lines, p->out + (to & ~7), p->stride, padded);
	}
}

void
plane_rows(Plane *p, const uint8_t *rows, size_t stride, int first, int end)
{
	if (p->window.end > end)
		return;
	const int count = end - first + 1;
	while (p->window.end <= end)
	LOOP(
		writes(p->done, p->window, whole(p->out); IF_ANY(p->sums); IF_ANY(p->lines))
		keeps(PLANE_STATE(p) && p->window.start >= first)
		lessens(p->h - p->done)
	)
	{
		const int pairs = (p->window.end - p->window.start + 1) / 2;
		new_plane_row(p, rows + lines_start(p->window.start - first, 2 * pairs, count, stride), stride, pairs);
		p->done++;
		p->window = rows_below(p);
	}
	if (p->done == p->h)
		repeat_edges(p);
}
