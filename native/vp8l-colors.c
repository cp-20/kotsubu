#include "vp8l-colors.h"
#include "simd.h"

/* A loop over the rows of a result, and one over the pixels of a row */
#define EACH_ROW(i, count, to) LOOP(writes(i, whole(to)) keeps(i >= 0 && i <= (count)) lessens((count) - i))
#define EACH_PIXEL(x, w, step, to) LOOP(writes(x, whole(to)) keeps(x >= 0 && x < (w) + step && x % step == 0) lessens((w) + step - x))

/* ---- Cross colors ---- */

CrossColor
cross_color(uint32_t pixel)
{
	return (CrossColor) { 8 * (int8_t) (pixel >> 8), 8 * (int8_t) pixel, 8 * (int8_t) (pixel >> 16), 0 };
}

/* The products are too large for 16 bits, but only the second byte of each one is
 * needed. Colors have signs here. */
INLINE vec
crossed(vec v, vec from_green, vec from_red)
{
	const vec green = wasm_i16x8_shr(pick8(v, -1, 1, -1, 1, -1, 5, -1, 5, -1, 9, -1, 9, -1, 13, -1, 13), 8);
	v = wasm_i8x16_add(v, wasm_u16x8_shr(wasm_i16x8_mul(green, from_green), 8));
	const vec red = wasm_i32x4_shr(wasm_i32x4_shl(v, 8), 24);
	return wasm_i8x16_add(v, wasm_u16x8_shr(wasm_i16x8_mul(red, from_red), 8));
}

/* ---- The first step ---- */

/* From the order green, red, blue, alpha */
INLINE vec
reordered(vec v)
{
	return pick8(v, 2, 0, 1, 3, 6, 4, 5, 7, 10, 8, 9, 11, 14, 12, 13, 15);
}

/* Add green to blue and red. */
INLINE vec
with_green(vec v)
{
	return wasm_i8x16_add(v, pick8(v, 1, -1, 1, -1, 5, -1, 5, -1, 9, -1, 9, -1, 13, -1, 13, -1));
}

/* All that the first step does */
INLINE vec
changed(vec v, vec from_green, vec from_red, int cross, int reorder, Last last)
{
	if (reorder)
		v = reordered(v);
	if (cross)
		v = crossed(v, from_green, from_red);
	return last == NEGATE ? wasm_i8x16_sub(wasm_i32x4_const_splat(0), v) : last == ADD_GREEN ? with_green(v) : v;
}

INLINE void
first_step(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int y, int count, const CrossTiles *cross, int reorder, Last last)
PROMISE(
	needs(RESULT_ROWS(to, stride, w, count))
	needs(from_stride == stride ? points(from, to) : INPUT_ROWS(from, from_stride, 4 * w, count))
	needs(cross ? CROSS_RIGHT(cross, w, y, count) : missing(cross))
	writes(whole(to))
)
{
	const vec zero = wasm_i32x4_const_splat(0);
	for (int i = 0; i < count; i++)
	EACH_ROW(i, count, to)
	{
		uint8_t *const out = to + start_of_row(i, stride);
		const uint8_t *const in = from + (from_stride == stride ? start_of_row(i, stride) : row_offset(i, count, from_stride));
		const CrossColor *const tiles = cross ? cross->tiles + line_start((y + i) >> cross->shift, TILE_LINES(y, count, cross->shift), cross->across) : 0;
		for (int x = 0; x < w;)
		EACH_PIXEL(x, w, 4, to)
		{
			vec from_green = zero, from_red = zero;
			int end = w;
			if (cross) {
				const CrossColor *const tile = tiles + (x >> cross->shift);
				from_green = wasm_v128_load32_splat(&tile->green_to_blue);
				from_red = wasm_v128_load32_splat(&tile->red_to_blue);
				if (x + (1 << cross->shift) < w)
					end = x + (1 << cross->shift);
			}
			/* Most of a screenshot is predicted without any difference, and 0 stays 0. Photos have the other loops. */
			for (; cross && !reorder && x + 16 <= end; x += 16)
			LOOP(
				writes(x, whole(to))
				keeps(x >= entered(x) && x <= end && x % 4 == 0)
				lessens(end - x)
			)
			{
				const uint8_t *const p = in + 4 * (size_t) x;
				uint8_t *const q = out + 4 * (size_t) x;
				vec a = wasm_v128_load(p), b = wasm_v128_load(p + 16), c = wasm_v128_load(p + 32), d = wasm_v128_load(p + 48);
				if (wasm_v128_any_true(wasm_v128_or(wasm_v128_or(a, b), wasm_v128_or(c, d)))) {
					a = changed(a, from_green, from_red, 1, 0, last);
					b = changed(b, from_green, from_red, 1, 0, last);
					c = changed(c, from_green, from_red, 1, 0, last);
					d = changed(d, from_green, from_red, 1, 0, last);
				}
				wasm_v128_store(q, a);
				wasm_v128_store(q + 16, b);
				wasm_v128_store(q + 32, c);
				wasm_v128_store(q + 48, d);
			}
			for (; x < end; x += 4)
			LOOP(
				writes(x, whole(to))
				keeps(x >= entered(x) && x < end + 4 && x % 4 == 0)
				lessens(end + 4 - x)
			)
				wasm_v128_store(out + 4 * (size_t) x, changed(wasm_v128_load(in + 4 * (size_t) x), from_green, from_red, !!cross, reorder, last));
		}
	}
}

#define TAKE(name, cross, reorder, last) \
	STEP void \
	name(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int y, int count, const CrossTiles *tiles) \
	{ \
		(void) tiles; \
		first_step(to, stride, from, from_stride, w, y, count, cross, reorder, last); \
	}
#define TAKES(name, cross, reorder) \
	TAKE(name, cross, reorder, NO_CHANGE) \
	TAKE(name##_negated, cross, reorder, NEGATE) \
	TAKE(name##_with_green, cross, reorder, ADD_GREEN)
TAKES(plain, 0, 0)
TAKES(reordered_, 0, 1)
TAKES(crossed_, tiles, 0)
TAKES(reordered_crossed, tiles, 1)
#undef TAKES
#undef TAKE

void
take_colors(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int y, int count,
	const CrossTiles *cross, int reorder, Last last)
{
#define CALL(name) name(to, stride, from, from_stride, w, y, count, cross)
#define TAKE(name) { \
		if (last == NEGATE) \
			CALL(name##_negated); \
		else if (last == ADD_GREEN) \
			CALL(name##_with_green); \
		else \
			CALL(name); \
	}
	if (cross && reorder)
		TAKE(reordered_crossed)
	else if (cross)
		TAKE(crossed_)
	else if (reorder)
		TAKE(reordered_)
	else
		TAKE(plain)
#undef TAKE
#undef CALL
}

void
take_green(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int count, uint32_t constant)
{
	const vec others = wasm_i32x4_splat(constant);
	for (int i = 0; i < count; i++)
	EACH_ROW(i, count, to)
	{
		uint8_t *const out = to + start_of_row(i, stride);
		const uint8_t *const in = from + row_offset(i, count, from_stride);
		for (int x = 0; x < w; x += 4)
		EACH_PIXEL(x, w, 4, to)
		{
			const vec v = pick8(wasm_v128_load32_zero(in + x), -1, 0, -1, -1, -1, 1, -1, -1, -1, 2, -1, -1, -1, 3, -1, -1);
			wasm_v128_store(out + 4 * (size_t) x, wasm_v128_or(v, others));
		}
	}
}

/* ---- Other transforms ---- */

void
subtract_colors(uint8_t *rows, size_t stride, int w, int count, int from)
{
	const vec all = wasm_i8x16_splat(from);
	for (int i = 0; i < count; i++)
	EACH_ROW(i, count, rows)
	{
		uint8_t *const row = rows + start_of_row(i, stride);
		for (int x = 0; x < w; x += 4)
		EACH_PIXEL(x, w, 4, rows)
			wasm_v128_store(row + 4 * (size_t) x, wasm_i8x16_sub(all, wasm_v128_load(row + 4 * (size_t) x)));
	}
}

void
add_green(uint8_t *rows, size_t stride, int w, int count, int inverted)
{
	const vec inverse = wasm_i8x16_splat(inverted ? -1 : 0);
	for (int i = 0; i < count; i++)
	EACH_ROW(i, count, rows)
	{
		uint8_t *const row = rows + start_of_row(i, stride);
		for (int x = 0; x < w; x += 4)
		EACH_PIXEL(x, w, 4, rows)
			wasm_v128_store(row + 4 * (size_t) x, with_green(wasm_v128_xor(wasm_v128_load(row + 4 * (size_t) x), inverse)));
	}
}

/* ---- Tables of colors ---- */

/* The numbers of 16 pixels, from as many bytes as they need */
INLINE vec
sixteen_numbers(const uint8_t *from, int shift)
{
	if (shift == 1) {
		const vec v = wasm_v128_load64_zero(from);
		return zip_low8(wasm_v128_and(v, SPLAT8(15)), wasm_u8x16_shr(v, 4));
	}
	/* Each byte once for every pixel in it. The product moves the bits of each pixel
	 * to the same place. */
	if (shift == 2) {
		const vec v = pick8(wasm_v128_load32_zero(from), 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3);
		const vec low = wasm_v128_and(v, KEPT8(3, 12, 0, 0, 3, 12, 0, 0, 3, 12, 0, 0, 3, 12, 0, 0));
		const vec high = wasm_v128_and(wasm_u8x16_shr(v, 4), KEPT8(0, 0, 3, 12, 0, 0, 3, 12, 0, 0, 3, 12, 0, 0, 3, 12));
		const vec both = wasm_v128_or(low, high), odd = SPLAT16((int16_t) 0xff00);
		return wasm_v128_or(wasm_v128_andnot(both, odd), wasm_v128_and(wasm_u8x16_shr(both, 2), odd));
	}
	const vec v = pick8(wasm_v128_load16_splat(from), 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1);
	const vec bit = KEPT8(1, 2, 4, 8, 16, 32, 64, -128, 1, 2, 4, 8, 16, 32, 64, -128);
	return wasm_v128_and(wasm_i8x16_eq(wasm_v128_and(v, bit), bit), SPLAT8(1));
}

/* With up to 16 colors, a shuffle finds each part for 16 pixels. */
/* Proof: unwind few_colors.0:5 few_colors.1:17 */
INLINE void
few_colors(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int count, const uint32_t *colors, int shift)
PROMISE(
	needs(shift >= 1 && shift <= 3 && RESULT_ROWS(to, stride, w, count))
	needs(from_stride ? INPUT_ROWS(from, from_stride, NUMBERS_SIZE(w, shift), count) :
		count == 1 && within(to, from, to + stride - 16 - NUMBERS_SIZE(w, shift)))
	needs(object(colors, 1024))
	writes(whole(to))
)
{
	uint8_t parts[4][16] __attribute__((aligned(16)));
	for (int i = 0; i < 16; i++)
		for (int k = 0; k < 4; k++)
			parts[k][i] = colors[i] >> 8 * k;
	const vec blue = wasm_v128_load(parts[0]), green = wasm_v128_load(parts[1]), red = wasm_v128_load(parts[2]), alpha = wasm_v128_load(parts[3]);
	for (int i = 0; i < count; i++)
	EACH_ROW(i, count, to)
	{
		uint8_t *const out = to + start_of_row(i, stride);
		const uint8_t *const in = from + row_offset(i, count, from_stride);
		for (int x = 0; x < w; x += 16)
		EACH_PIXEL(x, w, 16, to)
		{
			const vec v = sixteen_numbers(in + (x >> shift), shift);
			const vec b = pick(blue, v), g = pick(green, v);
			const vec r = pick(red, v), a = pick(alpha, v);
			const vec bg = zip_low8(b, g), ra = zip_low8(r, a), bg2 = zip_high8(b, g), ra2 = zip_high8(r, a);
			uint8_t *const p = out + 4 * (size_t) x;
			wasm_v128_store(p, zip_low16(bg, ra));
			wasm_v128_store(p + 16, zip_high16(bg, ra));
			wasm_v128_store(p + 32, zip_low16(bg2, ra2));
			wasm_v128_store(p + 48, zip_high16(bg2, ra2));
		}
	}
}

STEP void
two_colors(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int count, const uint32_t *colors)
{
	few_colors(to, stride, from, from_stride, w, count, colors, 3);
}

STEP void
four_colors(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int count, const uint32_t *colors)
{
	few_colors(to, stride, from, from_stride, w, count, colors, 2);
}

STEP void
sixteen_colors(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int count, const uint32_t *colors)
{
	few_colors(to, stride, from, from_stride, w, count, colors, 1);
}

/* Proof: any-loads */
STEP void
many_colors(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int count, const uint32_t *colors)
PROMISE(
	needs(1 && RESULT_ROWS(to, stride, w, count))
	needs(from_stride ? INPUT_ROWS(from, from_stride, NUMBERS_SIZE(w, 0), count) :
		count == 1 && within(to, from, to + stride - 16 - NUMBERS_SIZE(w, 0)))
	needs(object(colors, 1024))
	writes(whole(to))
)
{
	for (int i = 0; i < count; i++)
	EACH_ROW(i, count, to)
	{
		uint8_t *const out = to + start_of_row(i, stride);
		const uint8_t *const in = from + row_offset(i, count, from_stride);
		const uint8_t *const above = to + start_of_row(i ? i - 1 : 0, stride), *const numbers_above = from + row_offset(i ? i - 1 : 0, count, from_stride);
		for (int x = 0; x < w; x += 16)
		EACH_PIXEL(x, w, 16, to)
		{
			uint8_t *const p = out + 4 * (size_t) x;
			const vec v = wasm_v128_load(in + x);
			/* Often the pixels are the same as in the row above. */
			if (i && wasm_i8x16_all_true(wasm_i8x16_eq(v, wasm_v128_load(numbers_above + x)))) {
				const uint8_t *const same = above + 4 * (size_t) x;
				const vec a = wasm_v128_load(same), b = wasm_v128_load(same + 16), c = wasm_v128_load(same + 32), d = wasm_v128_load(same + 48);
				wasm_v128_store(p, a);
				wasm_v128_store(p + 16, b);
				wasm_v128_store(p + 32, c);
				wasm_v128_store(p + 48, d);
				continue;
			}
			uint32_t *const pixels = (uint32_t *) p;
			const uint64_t low = wasm_i64x2_extract_lane(v, 0), high = wasm_i64x2_extract_lane(v, 1);
#define ONE(k) pixels[k] = colors[low >> 8 * k & 255];
			ONE(0) ONE(1) ONE(2) ONE(3) ONE(4) ONE(5) ONE(6) ONE(7)
#undef ONE
#define ONE(k) pixels[8 + k] = colors[high >> 8 * k & 255];
			ONE(0) ONE(1) ONE(2) ONE(3) ONE(4) ONE(5) ONE(6) ONE(7)
#undef ONE
		}
	}
}

void
look_up_colors(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int count, const uint32_t *colors, int shift)
{
	if (shift == 0)
		many_colors(to, stride, from, from_stride, w, count, colors);
	else if (shift == 1)
		sixteen_colors(to, stride, from, from_stride, w, count, colors);
	else if (shift == 2)
		four_colors(to, stride, from, from_stride, w, count, colors);
	else
		two_colors(to, stride, from, from_stride, w, count, colors);
}

INLINE void
few_levels(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int count, const uint8_t *levels, int shift)
PROMISE(
	needs(shift >= 1 && shift <= 3 && RESULT_ROWS(to, stride, w, count) && INPUT_ROWS(from, from_stride, NUMBERS_SIZE(w, shift), count))
	needs(object(levels, 256))
	writes(whole(to))
)
{
	const vec all = wasm_v128_load(levels);
	for (int i = 0; i < count; i++)
	EACH_ROW(i, count, to)
	{
		uint8_t *const out = to + start_of_row(i, stride);
		const uint8_t *const in = from + row_offset(i, count, from_stride);
		for (int x = 0; x < w; x += 16)
		EACH_PIXEL(x, w, 16, to)
			wasm_v128_store(out + x, pick(all, sixteen_numbers(in + (x >> shift), shift)));
	}
}

/* Proof: unwind look_up_levels.0:17 look_up_levels.1:17 */
void
look_up_levels(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int count, const uint32_t *colors, int shift)
{
	uint8_t levels[256];
	for (int i = 0; i < 256; i += 16) {
		uint8_t *const p = levels + i;
		for (int k = 0; k < 16; k++)
			p[k] = colors[i + k] >> 8;
	}
	if (shift == 1)
		few_levels(to, stride, from, from_stride, w, count, levels, 1);
	else if (shift == 2)
		few_levels(to, stride, from, from_stride, w, count, levels, 2);
	else if (shift == 3)
		few_levels(to, stride, from, from_stride, w, count, levels, 3);
	else
		for (int i = 0; i < count; i++)
		EACH_ROW(i, count, to)
		{
			uint8_t *const out = to + start_of_row(i, stride);
			const uint8_t *const in = from + row_offset(i, count, from_stride);
			WIDE_LOOP
			for (int x = 0; x < w; x++)
			EACH_PIXEL(x, w, 1, to)
				out[x] = levels[in[x]];
		}
}

void
keep_green(uint8_t *row, int w)
{
	for (int x = 0; x < w; x += 16)
	EACH_PIXEL(x, w, 16, row)
	{
#define FOUR(i) pick8(wasm_v128_load(row + 4 * (size_t) x + 16 * i), 1, 5, 9, 13, 1, 5, 9, 13, 1, 5, 9, 13, 1, 5, 9, 13)
		const vec a = zip_low32(FOUR(0), FOUR(1)), b = zip_low32(FOUR(2), FOUR(3));
#undef FOUR
		wasm_v128_store(row + x, low_halves(a, b));
	}
}
