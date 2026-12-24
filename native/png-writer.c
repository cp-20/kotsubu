#include "png-writer.h"
#include <stdlib.h>
#include <string.h>
#include "checksums.h"
#include "deflate.h"
#include "geometry.h"
#include "png-chunks.h"
#include "simd.h"

enum { GRAY = 0, RGB = 2, PALETTE = 3, GRAY_ALPHA = 4, RGBA = 6 };
enum { COLORS = 256, SLOTS = 1024, WIDEST = 8192 };

typedef struct {
	PngPicture from;
	size_t stride;                 /* bytes from one row of pixels to the next */
	Output *out;
	size_t most;                   /* bytes in the file */
	Deflater *deflater;
	int kind, depth, unit;         /* bits in a channel or index, and bytes in a pixel */
	size_t row;                    /* bytes in a row */
	vec order;                     /* which bytes of four pixels the file has */
	int filter;
	/* The colors, and where to find them */
	int count;
	uint32_t colors[COLORS], key[SLOTS];
	uint8_t index[SLOTS];
	/* A row with one index in each byte */
	uint8_t indices[WIDEST + 2 * sizeof(vec)];
} Writer;

/* ---- Chunks ---- */

typedef struct {
	uint8_t *start;
	size_t before;                 /* bytes of the file before its data */
	uint32_t crc;
} Chunk;

/* The length and the type. The length is still unknown. */
static int
start_chunk(Chunk *c, uint32_t type, Output *out)
{
	c->start = output_add(out, 8);
	if (!c->start)
		return 0;
	put_big32(c->start + 4, type);
	c->crc = crc_of(0, c->start + 4, 4);
	c->before = out->size;
	return 1;
}

static int
finish_chunk(const Chunk *c, Output *out)
{
	put_big32(c->start, out->size - c->before);
	uint8_t *const end = output_add(out, 4);
	if (!end)
		return 0;
	put_big32(end, c->crc);
	return 1;
}

static int
write_chunk(uint32_t type, const uint8_t *data, size_t n, Output *out)
{
	Chunk c;
	if (!start_chunk(&c, type, out) || !output_write(out, data, n))
		return 0;
	c.crc = crc_of(c.crc, data, n);
	return finish_chunk(&c, out);
}

/* ---- Which kind of file ---- */

static uint32_t
pixel_at(const PngPicture *p, size_t i)
{
	uint32_t color;
	memcpy(&color, p->pixels + 4 * i, 4);
	return color;
}

/* Do all pixels have these bits, or none of them? */
STEP int
all_opaque(const PngPicture *p, size_t pixels)
{
	size_t i = 0;
	for (; i + 16 <= pixels; i += 16) {
		const uint8_t *const q = p->pixels + 4 * i;
		const vec all = wasm_v128_and(wasm_v128_and(wasm_v128_load(q), wasm_v128_load(q + 16)), wasm_v128_and(wasm_v128_load(q + 32), wasm_v128_load(q + 48)));
		if ((wasm_i8x16_bitmask(wasm_i8x16_eq(all, wasm_i32x4_const_splat(-1))) & 0x8888) != 0x8888)
			return 0;
	}
	for (; i < pixels; i++)
		if (pixel_at(p, i) >> 24 != 255)
			return 0;
	return 1;
}

STEP int
all_gray(const PngPicture *p, size_t pixels)
{
	size_t i = 0;
	const vec colors = SPLAT32(0xffff);
	for (; i + 4 <= pixels; i += 4) {
		const vec v = wasm_v128_load(p->pixels + 4 * i);
		if (wasm_v128_any_true(wasm_v128_and(wasm_v128_xor(v, wasm_u32x4_shr(v, 8)), colors)))
			return 0;
	}
	for (; i < pixels; i++) {
		const uint32_t color = pixel_at(p, i);
		if ((color ^ color >> 8) & 0xffff)
			return 0;
	}
	return 1;
}

static unsigned
color_slot(uint32_t color)
{
	return color * 0x9e3779b1 >> 22;
}

/* Collect the colors, unless there are too many. */
STEP int
find_colors(Writer *w, size_t pixels)
{
	uint8_t used[SLOTS] = { 0 };
	w->count = 0;
	uint32_t before = ~pixel_at(&w->from, 0);
	for (size_t i = 0; i < pixels; i++) {
		/* Skip what is the same as the pixels before. */
		while (i && i + 4 <= pixels && wasm_i32x4_all_true(wasm_i32x4_eq(wasm_v128_load(w->from.pixels + 4 * i), wasm_v128_load(w->from.pixels + 4 * i - 4))))
			i += 4;
		if (i == pixels)
			break;
		const uint32_t color = pixel_at(&w->from, i);
		if (color == before)
			continue;
		before = color;
		unsigned slot = color_slot(color);
		while (used[slot] && w->key[slot] != color)
			slot = (slot + 1) % SLOTS;
		if (used[slot])
			continue;
		if (w->count == COLORS)
			return 0;
		used[slot] = 1;
		w->key[slot] = color;
		w->colors[w->count++] = color;
	}
	/* The colors which are not opaque come first, because only these need
	 * a tRNS chunk. */
	uint32_t sorted[COLORS];
	int n = 0;
	for (int opaque = 0; opaque < 2; opaque++)
		for (int i = 0; i < w->count; i++)
			if ((w->colors[i] >> 24 == 255) == opaque)
				sorted[n++] = w->colors[i];
	memcpy(w->colors, sorted, sizeof(sorted));
	for (int i = 0; i < w->count; i++) {
		unsigned slot = color_slot(w->colors[i]);
		while (w->key[slot] != w->colors[i] || !used[slot])
			slot = (slot + 1) % SLOTS;
		w->index[slot] = i;
	}
	return 1;
}

static void
choose_kind(Writer *w)
{
	const PngPicture *const p = &w->from;
	const size_t pixels = (size_t) p->w * p->h;
	const int few = find_colors(w, pixels) && w->count <= (int) (pixels / 12);
	/* Gray files can't have a profile for RGB. */
	const int opaque = all_opaque(p, pixels), gray = !p->profile_size && all_gray(p, pixels);
	w->depth = 8;
	if (few && (!gray || !opaque || w->count <= 16)) {
		w->kind = PALETTE;
		w->depth = w->count > 16 ? 8 : w->count > 4 ? 4 : w->count > 2 ? 2 : 1;
	}
	else
		w->kind = gray ? opaque ? GRAY : GRAY_ALPHA : opaque ? RGB : RGBA;
}

/* What follows from the kind and the width */
static void
measure_rows(Writer *w)
{
	static const int8_t orders[][16] = {
		[GRAY] = { 0, 4, 8, 12, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1 },
		[GRAY_ALPHA] = { 0, 3, 4, 7, 8, 11, 12, 15, -1, -1, -1, -1, -1, -1, -1, -1 },
		[RGB] = { 2, 1, 0, 6, 5, 4, 10, 9, 8, 14, 13, 12, -1, -1, -1, -1 },
		[RGBA] = { 2, 1, 0, 3, 6, 5, 4, 7, 10, 9, 8, 11, 14, 13, 12, 15 },
	};
	w->order = wasm_v128_load(orders[w->kind]);
	w->unit = w->kind == RGB ? 3 : w->kind == RGBA ? 4 : w->kind == GRAY_ALPHA ? 2 : 1;
	w->row = w->depth == 8 ? (size_t) w->from.w * w->unit : ((size_t) w->from.w * w->depth + 7) / 8;
}

/* ---- Palettes ---- */

static unsigned
index_of(const Writer *w, uint32_t color)
{
	unsigned slot = color_slot(color);
	while (w->key[slot] != color)
		slot = (slot + 1) % SLOTS;
	return w->index[slot];
}

/* The number of each color in a row */
STEP void
find_indices(const Writer *w, const uint8_t *row, uint8_t *to)
{
	const int width = w->from.w;
	uint32_t color = ~little32(row);
	uint8_t index = 0;
	for (int x = 0; x < width;) {
		if (x + 16 <= width) {
			const vec same = wasm_i32x4_splat(color);
			const uint8_t *const p = row + 4 * x;
			if (wasm_i32x4_all_true(wasm_v128_and(
				wasm_v128_and(wasm_i32x4_eq(wasm_v128_load(p), same), wasm_i32x4_eq(wasm_v128_load(p + 16), same)),
				wasm_v128_and(wasm_i32x4_eq(wasm_v128_load(p + 32), same), wasm_i32x4_eq(wasm_v128_load(p + 48), same))))) {
				wasm_v128_store(to + x, wasm_i8x16_splat(index));
				x += 16;
				continue;
			}
		}
		for (const int end = x + 16 < width ? x + 16 : width; x < end; x++) {
			uint32_t next;
			memcpy(&next, row + 4 * x, 4);
			if (next != color) {
				color = next;
				index = index_of(w, color);
			}
			to[x] = index;
		}
	}
}

/* Several indices in each byte. The first one has the highest bits. */
STEP void
join_indices(uint8_t *to, const uint8_t *from, int width, int depth)
{
	const vec low = wasm_i16x8_const_splat(255), reversed = wasm_i8x16_const(7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8);
	for (int x = 0; x < width; x += 16, to += 2 * depth) {
		vec v = wasm_v128_load(from + x);
		if (depth == 1) {
			const uint16_t bits = wasm_i8x16_bitmask(wasm_i8x16_shl(wasm_i8x16_swizzle(v, reversed), 7));
			memcpy(to, &bits, 2);
			continue;
		}
		v = wasm_v128_and(wasm_v128_or(wasm_i16x8_shl(v, depth), wasm_u16x8_shr(v, 8)), low);
		v = wasm_u8x16_narrow_i16x8(v, v);
		if (depth == 2) {
			v = wasm_v128_and(wasm_v128_or(wasm_i16x8_shl(v, 4), wasm_u16x8_shr(v, 8)), low);
			wasm_v128_store32_lane(to, wasm_u8x16_narrow_i16x8(v, v), 0);
		}
		else
			wasm_v128_store64_lane(to, v, 0);
	}
}

/* ---- Filters ---- */

enum { NONE, SUB, UP, AVERAGE, PAETH, FILTERS };

/* Half of the sum, rounded down */
INLINE vec
half_sum(vec a, vec b)
{
	return wasm_i8x16_sub(wasm_u8x16_avgr(a, b), wasm_v128_and(wasm_v128_xor(a, b), SPLAT8(1)));
}

/* The one of the three which is the nearest to a + b - c, where c is the pixel
 * between the others. The first one wins if there are several.
 * The distances for a and b are |b - c| and |a - c|. The one for c is their sum
 * if both have the same direction, so it can't be the smallest one, or the
 * difference between them. */
INLINE vec
paeth(vec a, vec b, vec c)
{
	const vec zero = wasm_i32x4_const_splat(0);
	const vec a_up = wasm_u8x16_sub_sat(a, c), a_down = wasm_u8x16_sub_sat(c, a);
	const vec b_up = wasm_u8x16_sub_sat(b, c), b_down = wasm_u8x16_sub_sat(c, b);
	const vec for_a = wasm_v128_or(b_up, b_down), for_b = wasm_v128_or(a_up, a_down);
	/* The smaller distance, or 0 for the same direction */
	const vec least = wasm_v128_or(wasm_u8x16_min(a_up, b_down), wasm_u8x16_min(a_down, b_up));
	const vec more = wasm_u8x16_sub_sat(for_a, for_b), less = wasm_u8x16_sub_sat(for_b, for_a);
	const vec best = wasm_v128_bitselect(a, b, wasm_i8x16_eq(more, zero));
	return wasm_v128_bitselect(best, c, wasm_i8x16_eq(wasm_u8x16_sub_sat(least, wasm_v128_or(more, less)), zero));
}

INLINE vec
filtered(int filter, vec here, vec left, vec above, vec corner)
{
	switch (filter) {
	case SUB: return wasm_i8x16_sub(here, left);
	case UP: return wasm_i8x16_sub(here, above);
	case AVERAGE: return wasm_i8x16_sub(here, half_sum(left, above));
	case PAETH: return wasm_i8x16_sub(here, paeth(left, above, corner));
	default: return here;
	}
}

/* Four pixels, and those to their left. The last ones of the vector before are
 * among these. */
#define LEFT_OF(before, here) wasm_i32x4_shuffle(before, here, 3, 4, 5, 6)

/* Write a row of at least four pixels. It writes up to a vector behind the end. */
INLINE void
filter_pixels(const uint8_t *row, const uint8_t *above, uint8_t *to, int width, int unit, vec order, const int filter)
{
	vec left = wasm_i32x4_const_splat(0), corner = left;
	const uint8_t *const last = row + 4 * (width - 4);
	for (;; row += sizeof(vec), above += sizeof(vec), to += 4 * unit) {
		const vec here = wasm_v128_load(row), up = filter == SUB || filter == NONE ? left : wasm_v128_load(above);
		wasm_v128_store(to, wasm_i8x16_swizzle(filtered(filter, here, LEFT_OF(left, here), up, LEFT_OF(corner, up)), order));
		left = here;
		corner = up;
		if (row + sizeof(vec) > last)
			break;
	}
	/* The rest, together with some which are there already */
	const int again = (row + sizeof(vec) - last) / 4;
	if (again == 4)
		return;
	row = last;
	above += sizeof(vec) - 4 * again;
	to += 4 * unit - again * unit;
	const vec up = wasm_v128_load(above);
	wasm_v128_store(to, wasm_i8x16_swizzle(filtered(filter, wasm_v128_load(row), wasm_v128_load(row - 4), up, wasm_v128_load(above - 4)), order));
}

#define FILTER_ROW(name, filter) STEP void \
name(const uint8_t *row, const uint8_t *above, uint8_t *to, int width, int unit, vec order) \
{ \
	filter_pixels(row, above, to, width, unit, order, filter); \
}
FILTER_ROW(copy_row, NONE)
FILTER_ROW(filter_sub, SUB)
FILTER_ROW(filter_up, UP)
FILTER_ROW(filter_average, AVERAGE)
FILTER_ROW(filter_paeth, PAETH)

static void
write_filtered(int filter, const uint8_t *row, const uint8_t *above, uint8_t *to, int width, int unit, vec order)
{
	switch (filter) {
	case SUB: filter_sub(row, above, to, width, unit, order); break;
	case UP: filter_up(row, above, to, width, unit, order); break;
	case AVERAGE: filter_average(row, above, to, width, unit, order); break;
	case PAETH: filter_paeth(row, above, to, width, unit, order); break;
	default: copy_row(row, above, to, width, unit, order);
	}
}

/* ---- The choice of a filter ---- */

/* Rows can stay as they are, and the compressor finds pixels which are the same
 * as others before. Or a filter leaves only small differences, which have short
 * codes. These functions estimate for one row how much either takes, in eighths
 * of a bit. The numbers were fitted to the real sizes of many pictures. */

enum { BLOCK = 16 };               /* pixels */

/* One bit for each pixel of a block, from four masks */
INLINE uint32_t
pixel_bits(const vec masks[4])
{
	return wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(masks[0], masks[1]), wasm_i16x8_narrow_i32x4(masks[2], masks[3])));
}

INLINE uint32_t
sum_of(vec sums)
{
	const vec pairs = wasm_i32x4_add(sums, swap_halves(sums));
	return wasm_u32x4_extract_lane(pairs, 0) + wasm_u32x4_extract_lane(pairs, 1);
}

/* The row as it is. New bytes are literals. Each pixel that doesn't continue a
 * repetition or a copy of the row above needs a match. */
STEP uint32_t
plain_cost(const uint8_t *row, const uint8_t *above, int blocks)
{
	const vec one = SPLAT8(1);
	vec changed = wasm_i32x4_const_splat(0);
	uint32_t matches = 0, left_bits = 0, up_bits = 0;
	for (int i = 0; i < blocks; i++, row += 4 * BLOCK, above += 4 * BLOCK) {
		vec left_same[4], up_same[4];
		for (int k = 0; k < 4; k++) {
			const vec here = wasm_v128_load(row + 16 * k), left = wasm_v128_load(row + 16 * k - 4), up = wasm_v128_load(above + 16 * k);
			left_same[k] = wasm_i32x4_eq(here, left);
			up_same[k] = wasm_i32x4_eq(here, up);
			const vec known = wasm_v128_or(wasm_i8x16_eq(here, left), wasm_i8x16_eq(here, up));
			changed = wasm_i16x8_add(changed, wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_andnot(one, known)));
		}
		left_bits = left_bits >> BLOCK | pixel_bits(left_same) << BLOCK;
		up_bits = up_bits >> BLOCK | pixel_bits(up_same) << BLOCK;
		const uint32_t continued = (left_bits & left_bits << 1) | (up_bits & up_bits << 1);
		matches += __builtin_popcount(~continued >> BLOCK);
	}
	return 114 + 96 * matches + 40 * sum_of(wasm_u32x4_extadd_pairwise_u16x8(changed));
}

/* The row with the best filter, which it returns */
STEP int
best_filter(const uint8_t *row, const uint8_t *above, int blocks, uint32_t *cost)
{
	/* log2(1 + x) in eighths of a bit, for 0 to 15, and what the higher bits add */
	const vec small = KEPT8(0, 8, 13, 16, 19, 21, 22, 24, 25, 27, 28, 29, 30, 30, 31, 32);
	const vec large = KEPT8(0, 5, 11, 14, 17, 19, 21, 23, 24, 24, 24, 24, 24, 24, 24, 24);
	const vec nibble = SPLAT8(15), zero = wasm_i32x4_const_splat(0), one = SPLAT8(1);
	vec sums[FILTERS] = { zero, zero, zero, zero, zero }, counts[FILTERS] = { zero, zero, zero, zero, zero };
	uint32_t runs[FILTERS] = { 0 }, bits[FILTERS] = { 0 };
	for (int i = 0; i < blocks; i++, row += 4 * BLOCK, above += 4 * BLOCK) {
		vec zeros[FILTERS][4], part[FILTERS] = { zero, zero, zero, zero, zero };
		for (int k = 0; k < 4; k++) {
			const vec here = wasm_v128_load(row + 16 * k), left = wasm_v128_load(row + 16 * k - 4);
			const vec up = wasm_v128_load(above + 16 * k), corner = wasm_v128_load(above + 16 * k - 4);
#define TRY(filter) do { \
	const vec rest = filtered(filter, here, left, up, corner), size = wasm_i8x16_abs(rest); \
	const vec cost = wasm_i8x16_add(wasm_i8x16_swizzle(small, wasm_u8x16_min(size, nibble)), wasm_i8x16_swizzle(large, wasm_v128_and(wasm_u16x8_shr(size, 4), nibble))); \
	part[filter] = wasm_i16x8_add(part[filter], wasm_u16x8_extadd_pairwise_u8x16(cost)); \
	counts[filter] = wasm_i16x8_add(counts[filter], wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_andnot(one, wasm_i8x16_eq(rest, zero)))); \
	zeros[filter][k] = wasm_i32x4_eq(rest, zero); \
} while (0)
			TRY(SUB);
			TRY(UP);
			TRY(AVERAGE);
			TRY(PAETH);
		}
		/* Where a pixel without a difference is followed by one with some */
		for (int j = SUB; j < FILTERS; j++) {
			sums[j] = wasm_i32x4_add(sums[j], wasm_u32x4_extadd_pairwise_u16x8(part[j]));
			bits[j] = bits[j] >> BLOCK | pixel_bits(zeros[j]) << BLOCK;
			runs[j] += __builtin_popcount((~bits[j] & bits[j] << 1) >> BLOCK);
		}
	}
	int best = SUB;
	*cost = UINT32_MAX;
	uint32_t least = UINT32_MAX;
	for (int j = SUB; j < FILTERS; j++) {
		const uint32_t all = 978 + 116 * runs[j] + sum_of(sums[j]) + 30 * sum_of(wasm_u32x4_extadd_pairwise_u16x8(counts[j]));
		if (sum_of(sums[j]) < least) {
			*cost = all;
			least = sum_of(sums[j]);
			best = j;
		}
	}
	return best;
}

/* Which filter is the best one for rows like this one? */
static int
choose_filter(const uint8_t *row, const uint8_t *above, int width, int before)
{
	uint8_t small[2][4 * (BLOCK + 1)];
	if (width <= BLOCK) {
		/* Repeat the last pixel. */
		memcpy(small[0], row, 4 * width);
		memcpy(small[1], above, 4 * width);
		for (int i = 4 * width; i < 4 * (BLOCK + 1); i++) {
			small[0][i] = small[0][i - 4];
			small[1][i] = small[1][i - 4];
		}
		row = small[0];
		above = small[1];
		width = BLOCK + 1;
	}
	const int blocks = (width - 1) / BLOCK;
	const uint32_t plain = plain_cost(row + 4, above + 4, blocks);
	if (plain < 800)
		return NONE;
	uint32_t cost;
	const int best = best_filter(row + 4, above + 4, blocks, &cost);
	/* Every change of the way costs something as well. */
	return cost < plain / 16 * (before < 0 ? 16 : before ? 19 : 13) ? best : NONE;
}

/* ---- Rows ---- */

/* Write some rows into the window of the compressor. */
static void
fill_rows(Writer *w, int y, int n, uint8_t *to)
{
	const int width = w->from.w;
	const size_t stride = w->stride;
	const uint8_t *row = w->from.pixels + y * stride;
	for (; n; n--, y++, row += stride, to += w->row + 1) {
		if (w->kind == PALETTE) {
			to[0] = NONE;
			if (w->depth == 8)
				find_indices(w, row, to + 1);
			else {
				find_indices(w, row, w->indices);
				memset(w->indices + width, 0, sizeof(vec));
				join_indices(to + 1, w->indices, width, w->depth);
			}
			continue;
		}
		const int filter = y || !w->filter ? w->filter : SUB;
		to[0] = filter;
		if (width >= 4)
			write_filtered(filter, row, row - stride, to + 1, width, w->unit, w->order);
		else {
			uint8_t small[2][sizeof(vec)] = { 0 };
			memcpy(small[0], row, 4 * width);
			if (y)
				memcpy(small[1], row - stride, 4 * width);
			write_filtered(filter, small[0], small[1], to + 1, 4, w->unit, w->order);
		}
	}
}

/* Is this row the same as the one above? */
STEP int
same_row(const uint8_t *row, const uint8_t *above, int width)
{
	int x = 0;
	for (; x + 16 <= width; x += 16) {
		const uint8_t *const a = row + 4 * x, *const b = above + 4 * x;
#define OTHER(i) wasm_v128_xor(wasm_v128_load(a + 16 * (i)), wasm_v128_load(b + 16 * (i)))
		if (wasm_v128_any_true(wasm_v128_or(wasm_v128_or(OTHER(0), OTHER(1)), wasm_v128_or(OTHER(2), OTHER(3)))))
			return 0;
#undef OTHER
	}
	for (; x < width; x++)
		if (little32(row + 4 * x) != little32(above + 4 * x))
			return 0;
	return 1;
}

enum { GROUP = 8 };                /* rows with the same filter */

static int
write_data(Writer *w, Chunk c)
{
	deflate_start(w->deflater, w->row + 1, w->unit, c.crc, w->out);
	/* A few rows at once are in the fastest memory. */
	const int usual = 16384 / (w->row + 1), step = usual > GROUP ? GROUP : usual > 1 ? usual : 1;
	const int width = w->from.w, height = w->from.h;
	const size_t stride = w->stride;
	w->filter = NONE;
	for (int y = 0, chosen = -GROUP, n; y < height; y += n) {
		const uint8_t *const row = w->from.pixels + y * stride;
		if (y && same_row(row, row - stride, width)) {
			n = 1;
			if (!deflate_same_row(w->deflater, UP))
				return 0;
			continue;
		}
		for (n = 1; n < step && y + n < height && !same_row(row + n * stride, row + (n - 1) * stride, width);)
			n++;
		if (w->kind != PALETTE && y - chosen >= GROUP && y + n / 2) {
			const uint8_t *const middle = row + n / 2 * stride;
			w->filter = choose_filter(middle, middle - stride, width, chosen < 0 ? -1 : w->filter);
			chosen = y;
		}
		fill_rows(w, y, n, deflate_room(w->deflater, n * (w->row + 1)));
		if (!deflate_push(w->deflater, n * (w->row + 1), w->filter ? FILTERED : PLAIN) || w->out->size > w->most)
			return 0;
	}
	if (!deflate_end(w->deflater))
		return 0;
	c.crc = deflate_crc(w->deflater);
	return finish_chunk(&c, w->out);
}

/* ---- The file ---- */

static int
write_profile(Writer *w)
{
	Chunk c;
	/* A name, and the kind of compression */
	static const uint8_t start[5] = "ICC\0";
	if (!start_chunk(&c, ICCP, w->out) || !output_write(w->out, start, 5))
		return 0;
	c.crc = crc_of(c.crc, start, 5);
	deflate_start(w->deflater, DEFLATE_ROOM, 1, c.crc, w->out);
	for (size_t i = 0, n; i < w->from.profile_size; i += n) {
		n = w->from.profile_size - i < DEFLATE_ROOM ? w->from.profile_size - i : DEFLATE_ROOM;
		memcpy(deflate_room(w->deflater, n), w->from.profile + i, n);
		if (!deflate_push(w->deflater, n, PLAIN))
			return 0;
	}
	if (!deflate_end(w->deflater))
		return 0;
	c.crc = deflate_crc(w->deflater);
	return finish_chunk(&c, w->out);
}

/* The start of the file */
static int
write_header(Writer *w)
{
	static const uint8_t signature[8] = { 0x89, 'P', 'N', 'G', '\r', '\n', 0x1a, '\n' };
	uint8_t data[13] = { [8] = w->depth, w->kind };
	put_big32(data, w->from.w);
	put_big32(data + 4, w->from.h);
	return output_write(w->out, signature, 8) && write_chunk(IHDR, data, 13, w->out) &&
		(!w->from.profile_size || write_profile(w));
}

static int
write_palette(const Writer *w)
{
	uint8_t colors[3 * COLORS], alpha[COLORS];
	int clear = 0;
	for (int i = 0; i < w->count; i++) {
		const uint32_t color = w->colors[i];
		colors[3 * i] = color >> 16;
		colors[3 * i + 1] = color >> 8;
		colors[3 * i + 2] = color;
		if (color >> 24 != 255)
			alpha[clear++] = color >> 24;
	}
	return write_chunk(PLTE, colors, 3 * w->count, w->out) && (!clear || write_chunk(TRNS, alpha, clear, w->out));
}

static int
write_file(Writer *w)
{
	choose_kind(w);
	measure_rows(w);
	Chunk c;
	return write_header(w) && (w->kind != PALETTE || write_palette(w)) &&
		start_chunk(&c, IDAT, w->out) && write_data(w, c) && write_chunk(IEND, NULL, 0, w->out);
}

int
png_write(const PngPicture *p, Output *out)
{
	Writer *const w = malloc(sizeof(Writer));
	if (!w)
		return 0;
	w->from = *p;
	w->stride = 4 * (size_t) p->w;
	w->out = out;
	w->most = SIZE_MAX;
	w->deflater = deflate_new();
	const int good = w->deflater && write_file(w);
	deflate_free(w->deflater);
	free(w);
	return good;
}

/* ---- Animations ---- */

struct PngMovie {
	Writer writer;
	PngPicture canvas;
	uint8_t *plan;                 /* the acTL chunk, whose numbers are known at the end */
	int frames;
	uint32_t number;               /* of the next chunk for a frame */
};

enum { PLAN = EMPTY_CHUNK + 8, FRAME = 26 };

PngMovie *
png_movie_new(const PngPicture *canvas, Output *out)
{
	PngMovie *const m = calloc(1, sizeof(PngMovie));
	if (!m)
		return NULL;
	m->canvas = m->writer.from = *canvas;
	m->writer.stride = 4 * (size_t) canvas->w;
	m->writer.out = out;
	m->writer.most = MOST_MOVIE - EMPTY_CHUNK;
	return m;
}

void
png_movie_trim(PngMovie *m)
{
	deflate_free(m->writer.deflater);
	m->writer.deflater = NULL;
}

void
png_movie_free(PngMovie *m)
{
	if (m)
		png_movie_trim(m);
	free(m);
}

/* All frames share the header, so they have to be of the same kind. */
static int
start_movie(PngMovie *m)
{
	Writer *const w = &m->writer;
	w->kind = RGBA;
	w->depth = 8;
	return write_header(w) && (m->plan = output_add(w->out, PLAN));
}

/* Where a frame is and how long it stays */
static int
write_control(PngMovie *m, unsigned duration, Rect r)
{
	/* Both parts of the fraction have 16 bits. */
	unsigned unit = 1000;
	while ((uint64_t) duration * unit > 65535 * 1000)
		unit /= 10;
	const unsigned time = ((uint64_t) duration * unit + 500) / 1000;
	/* The last two bytes are zeros. The frame replaces all pixels of its rectangle,
	 * also with transparent ones, and stays for the next one. */
	uint8_t data[FRAME] = { [20] = time >> 8, time, unit >> 8, unit };
	put_big32(data, m->number++);
	put_big32(data + 4, r.w);
	put_big32(data + 8, r.h);
	put_big32(data + 12, r.x);
	put_big32(data + 16, r.y);
	return write_chunk(FCTL, data, FRAME, m->writer.out);
}

int
png_movie_add(PngMovie *m, unsigned duration, Rect r)
{
	Writer *const w = &m->writer;
	if (!w->deflater && !(w->deflater = deflate_new()))
		return 0;
	/* The first frame is the whole canvas. One that changes nothing still needs a pixel. */
	if (!m->frames)
		r = (Rect) { 0, 0, m->canvas.w, m->canvas.h };
	else if (rect_empty(r))
		r = (Rect) { 0, 0, 1, 1 };
	if ((!m->frames && !start_movie(m)) || !write_control(m, duration, r))
		return 0;
	w->from.pixels = m->canvas.pixels + r.y * w->stride + 4 * r.x;
	w->from.w = r.w;
	w->from.h = r.h;
	measure_rows(w);
	Chunk c;
	if (!start_chunk(&c, m->frames ? FDAT : IDAT, w->out))
		return 0;
	if (m->frames++) {
		uint8_t number[4];
		put_big32(number, m->number++);
		if (!output_write(w->out, number, 4))
			return 0;
		c.crc = crc_of(c.crc, number, 4);
	}
	return write_data(w, c) && w->out->size <= w->most;
}

int
png_movie_finish(PngMovie *m, unsigned loops)
{
	uint8_t *const p = m->plan;
	put_big32(p, 8);
	put_big32(p + 4, ACTL);
	put_big32(p + 8, m->frames);
	/* There are 31 bits for this number. */
	put_big32(p + 12, loops < INT32_MAX ? loops : INT32_MAX);
	put_big32(p + 16, crc_of(0, p + 4, 12));
	return write_chunk(IEND, NULL, 0, m->writer.out);
}
