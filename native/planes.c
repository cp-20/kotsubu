#include "planes.h"
#include <stdlib.h>
#include <string.h>
#include "lanczos.h"
#include "simd.h"

/* In planes, rows are cheaper to add up than columns, as in resize.c. Here
 * they also come first because the results are smaller then: source rows need
 * no copy, and only one new row at a time is kept. */

enum {
	ROWS_ONE = 1 << 14,
	/* JPEG uses all values of a byte. WebP has 219 / 255 of that range for
	 * brightness, above 16, and 224 / 255 for colors, around 128. */
	LUMA_ONE = 14071, COLOR_ONE = 14392,
};

struct Plane {
	int from, w, h;            /* source columns, new columns and rows before exchanging both */
	int color, flip, turn;     /* flip: the first row becomes the last one */
	int copy;                  /* no reduction */
	Lanczos down;
	Pair *rows;
	int row_pairs;
	int32_t *offsets;          /* for each new column, in bytes */
	int16_t *weights;          /* vectors for each new column */
	int vectors;
	int16_t *sums;             /* a new row with all source columns */
	uint8_t *lines;            /* turn: eight new rows, which will be columns */
	int done;                  /* new rows */
	uint8_t *out;
	int stride;
};

/* ---- Kernels ---- */

/* The results have six more bits than samples. */
STEP void
add_rows(const uint8_t *rows, size_t stride, const Pair *p, int pairs, int16_t *out, int n)
{
	const vec half = SPLAT32(1 << 7);
	for (; n > 0; n -= 16, rows += 16, out += 16) {
		vec a = half, b = half, c = half, d = half;
		const uint8_t *at = rows;
		int i = 0;
		do {
			const vec weight = wasm_v128_load32_splat(p[i].weight);
			const vec s = wasm_v128_load(at), t = wasm_v128_load(at + stride);
			const vec low = zip_low8(s, t), high = zip_high8(s, t);
			at += 2 * stride;
			a = wasm_i32x4_add(a, wasm_i32x4_dot_i16x8(wasm_u16x8_extend_low_u8x16(low), weight));
			b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(wasm_u16x8_extend_high_u8x16(low), weight));
			c = wasm_i32x4_add(c, wasm_i32x4_dot_i16x8(wasm_u16x8_extend_low_u8x16(high), weight));
			d = wasm_i32x4_add(d, wasm_i32x4_dot_i16x8(wasm_u16x8_extend_high_u8x16(high), weight));
		} while (++i < pairs);
		wasm_v128_store(out, wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(a, 8), wasm_i32x4_shr(b, 8)));
		wasm_v128_store(out + 8, wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(c, 8), wasm_i32x4_shr(d, 8)));
	}
}

INLINE vec
add_neighbours(vec a, vec b)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

INLINE void
add_columns(const int16_t *row, const int32_t *offsets, const int16_t *weights, int vectors, uint8_t *out, int n, int color)
{
	/* The lobes of the kernel can leave the range. Without that, flat white
	 * and black areas stay flat. */
	const vec least = color ? SPLAT16(0) : SPLAT16(16), most = color ? SPLAT16(255) : SPLAT16(235);
	const vec start = color ? SPLAT32((128 << 20) - 128 * 64 * COLOR_ONE + (1 << 19)) : SPLAT32((16 << 20) + (1 << 19));
	for (; n > 0; n -= 8, out += 8) {
		vec sums[2];
		for (int half = 0; half < 2; half++, offsets += 4) {
			vec s[4];
			for (int i = 0; i < 4; i++, weights += 8 * vectors) {
				const int16_t *const at = (const int16_t *) ((const char *) row + offsets[i]);
				s[i] = wasm_i32x4_dot_i16x8(wasm_v128_load(at), wasm_v128_load(weights));
				for (int k = 1; k < vectors; k++)
					s[i] = wasm_i32x4_add(s[i], wasm_i32x4_dot_i16x8(wasm_v128_load(at + 8 * k), wasm_v128_load(weights + 8 * k)));
			}
			const vec total = add_neighbours(add_neighbours(s[0], s[1]), add_neighbours(s[2], s[3]));
			sums[half] = wasm_i32x4_shr(wasm_i32x4_add(total, start), 20);
		}
		const vec v = wasm_i16x8_min(wasm_i16x8_max(wasm_i16x8_narrow_i32x4(sums[0], sums[1]), least), most);
		wasm_v128_store64_lane(out, wasm_u8x16_narrow_i16x8(v, v), 0);
	}
}

/* Up to 8, up to 16, and any number of weights */
STEP void
add_few_columns(const int16_t *row, const int32_t *offsets, const int16_t *weights, uint8_t *out, int n, int color)
{
	add_columns(row, offsets, weights, 1, out, n, color);
}

STEP void
add_some_columns(const int16_t *row, const int32_t *offsets, const int16_t *weights, uint8_t *out, int n, int color)
{
	add_columns(row, offsets, weights, 2, out, n, color);
}

STEP void
add_many_columns(const int16_t *row, const int32_t *offsets, const int16_t *weights, int vectors, uint8_t *out, int n, int color)
{
	add_columns(row, offsets, weights, vectors, out, n, color);
}

/* Only change the range. */
STEP void
convert_row(const uint8_t *row, uint8_t *out, int n, int color)
{
	const vec factor = color ? SPLAT16(2 * COLOR_ONE) : SPLAT16(2 * LUMA_ONE);
	const vec start = color ? SPLAT16(128 * 128 - COLOR_ONE + 64) : SPLAT16(16 * 128 + 64);
	for (; n > 0; n -= 8, row += 8, out += 8) {
		const vec v = wasm_i16x8_shl(wasm_u16x8_load8x8(row), 7);
		const vec sum = wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_q15mulr_sat(v, factor), start), 7);
		wasm_v128_store64_lane(out, wasm_u8x16_narrow_i16x8(sum, sum), 0);
	}
}

/* Eight rows become columns. n is a multiple of eight. */
STEP void
turn_rows(const uint8_t *lines, uint8_t *out, int stride, int n)
{
	for (int x = 0; x < n; x += 8) {
		vec r[8], a[4], b[4];
		for (int i = 0; i < 8; i++)
			r[i] = wasm_v128_load64_zero(lines + i * n + x);
		for (int i = 0; i < 4; i++)
			a[i] = zip_low8(r[i], r[i + 4]);
		for (int i = 0; i < 2; i++) {
			b[i] = zip_low8(a[i], a[i + 2]);
			b[i + 2] = zip_high8(a[i], a[i + 2]);
		}
		for (int i = 0; i < 4; i += 2) {
			const vec low = zip_low8(b[i], b[i + 1]), high = zip_high8(b[i], b[i + 1]);
			wasm_v128_store64_lane(out, low, 0);
			wasm_v128_store64_lane(out + stride, low, 1);
			wasm_v128_store64_lane(out + 2 * stride, high, 0);
			wasm_v128_store64_lane(out + 3 * stride, high, 1);
			out += 4 * stride;
		}
	}
}

/* ---- Planes ---- */

static int
round_up(int n, int multiple)
{
	return (n + multiple - 1) / multiple * multiple;
}

/* A color sample is for two pixels. If their number is odd, the last one has
 * a half behind the picture. Opposite to the source, that is the first. */
static Lanczos
side_axis(Side s, int color, int flip, int one)
{
	const int from = (s.before * s.samples + s.per - 1) / s.per;
	return lanczos_axis(from, color ? (s.after + 1) / 2 : s.after, (1 + color) * s.before * s.samples, s.per * s.after,
		color && flip && s.after & 1 ? .5 : 0, one);
}

/* Prepare the weights so that a new column takes adjacent ones. */
static int
prepare_columns(Plane *p, const Lanczos *across, int flip)
{
	Pair *table;
	const int pairs = lanczos_table(across, &table), padded = round_up(p->w, 8);
	p->vectors = (2 * pairs + 7) / 8;
	p->offsets = calloc(padded, sizeof(*p->offsets));
	p->weights = calloc(padded * p->vectors, 16);
	p->sums = calloc(round_up(p->from, 16) + 8 * p->vectors, sizeof(*p->sums));
	if (!pairs || !p->offsets || !p->weights || !p->sums) {
		free(table);
		return 0;
	}
	for (int i = 0; i < p->w; i++) {
		const int to = flip ? p->w - 1 - i : i;
		const Pair *const from = table + i * pairs;
		p->offsets[to] = from->offset * sizeof(*p->sums);
		for (int k = 0; k < pairs; k++)
			memcpy(p->weights + 8 * p->vectors * to + 2 * k, from[k].weight, sizeof(from[k].weight));
	}
	free(table);
	return 1;
}

Plane *
plane_new(Side x, Side y, int orientation, int color, uint8_t *out, int stride)
{
	Plane *p = calloc(1, sizeof(*p));
	if (!p)
		return NULL;
	/* Orientations 2, 3, 7 and 8 mirror rows, and 3, 4, 6 and 7 columns. */
	const int flip = 0x18c >> orientation & 1;
	const Lanczos across = side_axis(x, color, flip, color ? COLOR_ONE : LUMA_ONE);
	*p = (Plane) { .from = across.from, .w = across.to, .color = color, .flip = 0xd8 >> orientation & 1,
		.turn = orientation >= 5, .out = out, .stride = stride };
	p->down = side_axis(y, color, p->flip, ROWS_ONE);
	p->h = p->down.to;
	p->copy = !flip && across.step == 1 && p->down.step == 1 && !p->down.first;
	if ((p->turn && !(p->lines = calloc(round_up(p->w, 8), 8))) ||
		(!p->copy && (!(p->row_pairs = lanczos_table(&p->down, &p->rows)) || !prepare_columns(p, &across, flip)))) {
		plane_free(p);
		return NULL;
	}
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
	return p->done == p->h ? p->down.from : p->copy ? p->done : lanczos_start(&p->down, p->done);
}

static void
repeat_edges(const Plane *p)
{
	const int block = p->color ? 8 : 16, w = p->turn ? p->h : p->w, h = p->turn ? p->w : p->h;
	const int all_w = round_up(w, block), all_h = round_up(h, block);
	uint8_t *row = p->out;
	if (w < all_w)
		for (int y = 0; y < h; y++, row += p->stride)
			memset(row + w, row[w - 1], all_w - w);
	for (int y = h; y < all_h; y++)
		memcpy(p->out + y * p->stride, p->out + (h - 1) * p->stride, all_w);
}

void
plane_rows(Plane *p, const uint8_t *rows, size_t stride, int first, int end)
{
	if (p->done == p->h)
		return;
	const int padded = round_up(p->w, 8);
	for (; p->done < p->h; p->done++) {
		const int start = p->copy ? p->done : lanczos_start(&p->down, p->done);
		const int stop = p->copy ? start + 1 : lanczos_end(&p->down, p->done);
		if (stop > end)
			return;
		const uint8_t *const from = rows + (start - first) * stride;
		/* The new row, or column */
		const int to = p->flip ? p->h - 1 - p->done : p->done;
		uint8_t *const out = p->turn ? p->lines + (to & 7) * padded : p->out + to * p->stride;
		if (p->copy)
			convert_row(from, out, p->w, p->color);
		else {
			add_rows(from, stride, p->rows + p->done * p->row_pairs, (stop - start + 1) / 2, p->sums, p->from);
			if (p->vectors == 1)
				add_few_columns(p->sums, p->offsets, p->weights, out, p->w, p->color);
			else if (p->vectors == 2)
				add_some_columns(p->sums, p->offsets, p->weights, out, p->w, p->color);
			else
				add_many_columns(p->sums, p->offsets, p->weights, p->vectors, out, p->w, p->color);
		}
		if (p->turn && ((to & 7) == (p->flip ? 0 : 7) || p->done == p->h - 1))
			turn_rows(p->lines, p->out + (to & ~7), p->stride, padded);
	}
	repeat_edges(p);
}
