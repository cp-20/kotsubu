/* What the filters that bring back details do for samples of any size, section 7.17 of the specification. They work on
 * areas of up to 64x64 pixels with 3 more on each side, whose samples have 16 bits. */
#pragma once
#include "lanes.h"

/* Rows are longer than that, so vectors can start at each pixel. */
enum { AREA_ROW = 64 + 6 + 10, BOX_ROW = 64 + 2 + 6 };

typedef uint16_t Area[64 + 6][AREA_ROW];
/* Numbers for each pixel and one more on each side */
typedef int32_t Boxes[64 + 2][BOX_ROW];

INLINE vec
load_area(const uint16_t *p)
{
	return wasm_v128_load(p);
}

/* Four sums, divided by a power of 2 and rounded */
INLINE vec
round_down(vec sum, vec half, int shift)
{
	return wasm_i32x4_shr(wasm_i32x4_add(sum, half), shift);
}

/* Section 7.17.4: a symmetric filter with seven factors for the rows, and another one for the columns */
STEP void
restore_wiener(uint16_t (*out)[AREA_ROW], Area in, int w, int h, const Restoration *r, int bits)
{
	const int first = bits == 12 ? 5 : 3, second = bits == 12 ? 9 : 11, offset = 1 << (bits + 6 - first), most = (1 << (bits + 8 - first)) - 1 - offset;
	int16_t rows[64 + 6][AREA_ROW], taps[2][4];
	for (int i = 0; i < 2; i++) {
		taps[i][3] = 128;
		for (int j = 0; j < 3; j++) {
			taps[i][j] = r->taps[i][j];
			taps[i][3] -= 2 * taps[i][j];
		}
	}
	const vec least_row = wasm_i16x8_splat(-offset), most_row = wasm_i16x8_splat(most), half = wasm_i32x4_splat(1 << (first - 1));
	const vec outer = wasm_v128_load32_splat(taps[1]), inner = wasm_v128_load32_splat(taps[1] + 2);
	for (int y = 0; y < h + 6; y++)
		for (int x = 0; x < w; x += 8) {
			const uint16_t *const p = in[y] + x;
			const vec a = wasm_i16x8_add(load_area(p), load_area(p + 6)), b = wasm_i16x8_add(load_area(p + 1), load_area(p + 5));
			const vec c = wasm_i16x8_add(load_area(p + 2), load_area(p + 4)), d = load_area(p + 3);
			const vec low = wasm_i32x4_add(wasm_i32x4_dot_i16x8(zip_low16(a, b), outer), wasm_i32x4_dot_i16x8(zip_low16(c, d), inner));
			const vec high = wasm_i32x4_add(wasm_i32x4_dot_i16x8(zip_high16(a, b), outer), wasm_i32x4_dot_i16x8(zip_high16(c, d), inner));
			wasm_v128_store(rows[y] + x, clipped_16(wasm_i16x8_narrow_i32x4(round_down(low, half, first), round_down(high, half, first)), least_row, most_row));
		}
	/* Sums of two of these numbers can need more than 16 bits. */
	const vec white = wasm_i16x8_splat((1 << bits) - 1), half_down = wasm_i32x4_splat(1 << (second - 1));
	const vec above = wasm_v128_load32_splat(taps[0]), middle = wasm_v128_load32_splat(taps[0] + 2);
	const vec below = wasm_i32x4_splat((uint16_t) taps[0][2] | taps[0][1] * (1 << 16)), last = wasm_i32x4_splat((uint16_t) taps[0][0]);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x += 8) {
			vec row[7];
#pragma clang loop unroll(full)
			for (int i = 0; i < 7; i++)
				row[i] = wasm_v128_load(rows[y + i] + x);
			const vec zero = SPLAT8(0);
			vec low = wasm_i32x4_add(wasm_i32x4_dot_i16x8(zip_low16(row[0], row[1]), above), wasm_i32x4_dot_i16x8(zip_low16(row[2], row[3]), middle));
			vec high = wasm_i32x4_add(wasm_i32x4_dot_i16x8(zip_high16(row[0], row[1]), above), wasm_i32x4_dot_i16x8(zip_high16(row[2], row[3]), middle));
			low = wasm_i32x4_add(low, wasm_i32x4_add(wasm_i32x4_dot_i16x8(zip_low16(row[4], row[5]), below), wasm_i32x4_dot_i16x8(zip_low16(row[6], zero), last)));
			high = wasm_i32x4_add(high, wasm_i32x4_add(wasm_i32x4_dot_i16x8(zip_high16(row[4], row[5]), below), wasm_i32x4_dot_i16x8(zip_high16(row[6], zero), last)));
			const vec all = wasm_i16x8_narrow_i32x4(round_down(low, half_down, second), round_down(high, half_down, second));
			wasm_v128_store(out[y] + x, clipped_16(all, zero, white));
		}
}

/* How much of a pixel stays, in parts of 256, for a variance from 0 to 255 */
static const uint16_t *
own_parts(void)
{
#define PART(z) (z) == 0 ? 1 : (z) == 255 ? 256 : (((z) << 8) + (z) / 2) / ((z) + 1)
#define PARTS_4(z) PART(z), PART(z + 1), PART(z + 2), PART(z + 3)
#define PARTS_16(z) PARTS_4(z), PARTS_4(z + 4), PARTS_4(z + 8), PARTS_4(z + 12)
#define PARTS_64(z) PARTS_16(z), PARTS_16(z + 16), PARTS_16(z + 32), PARTS_16(z + 48)
	static const uint16_t parts[256] = { PARTS_64(0), PARTS_64(64), PARTS_64(128), PARTS_64(192) };
#undef PART
#undef PARTS_4
#undef PARTS_16
#undef PARTS_64
	return parts;
}

/* Section 7.17.3: how much of the mean of a square with 2 * radius + 1 pixels on a side its pixel gets. The numbers for
 * the pixel itself are in `own`, and those with the mean in `others`. The wide filter only needs each second row. */
STEP void
measure_boxes(Boxes own, Boxes others, Area in, int w, int h, int radius, int strength, int bits)
{
	const int side = 2 * radius + 1, n = side * side, all = n * n * strength, scale = ((1 << 20) + all / 2) / all, more = bits - 8;
	/* From this variance on, a pixel keeps everything. Products with smaller ones fit. */
	const vec most = wasm_i32x4_splat(((255u << 20) - (1 << 19) + scale - 1) / scale), scales = wasm_i32x4_splat(scale), count = wasm_i32x4_splat(n);
	const vec part = wasm_i32x4_splat((4096 + n / 2) / n), zero = SPLAT8(0), whole = SPLAT32(256);
	const vec half = wasm_i32x4_splat(1 << more >> 1), half_square = wasm_i32x4_splat(1 << 2 * more >> 1);
	const uint16_t *const parts = own_parts();
	for (int y = -1; y < h + 1; y += radius == 2 ? 2 : 1) {
		/* The sums of columns. The first one is for the pixel 3 places on the left of the area without its border. */
		uint32_t squares[AREA_ROW], sums[AREA_ROW];
		for (int x = 0; x < w + 6; x += 8) {
			vec sum = zero, low = zero, high = zero;
			for (int i = -radius; i <= radius; i += 2) {
				const vec a = load_area(in[y + 3 + i] + x), b = i < radius ? load_area(in[y + 4 + i] + x) : zero;
				const vec near = zip_low16(a, b), far = zip_high16(a, b);
				sum = wasm_i16x8_add(sum, wasm_i16x8_add(a, b));
				low = wasm_i32x4_add(low, wasm_i32x4_dot_i16x8(near, near));
				high = wasm_i32x4_add(high, wasm_i32x4_dot_i16x8(far, far));
			}
			wasm_v128_store(squares + x, low);
			wasm_v128_store(squares + x + 4, high);
			wasm_v128_store(sums + x, zip_low16(sum, zero));
			wasm_v128_store(sums + x + 4, zip_high16(sum, zero));
		}
		for (int x = 0; x < w + 2; x += 4) {
			vec square = zero, sum = zero;
			for (int i = -radius; i <= radius; i++) {
				square = wasm_i32x4_add(square, wasm_v128_load(squares + x + 2 + i));
				sum = wasm_i32x4_add(sum, wasm_v128_load(sums + x + 2 + i));
			}
			const vec s = wasm_i32x4_mul(wasm_u32x4_shr(wasm_i32x4_add(square, half_square), 2 * more), count);
			const vec d = wasm_u32x4_shr(wasm_i32x4_add(sum, half), more);
			const vec variance = wasm_i32x4_min(wasm_i32x4_max(wasm_i32x4_sub(s, wasm_i32x4_mul(d, d)), zero), most);
			const vec z = wasm_u32x4_shr(wasm_i32x4_add(wasm_i32x4_mul(variance, scales), SPLAT32(1 << 19)), 20);
			vec stays = wasm_v128_load16_lane(parts + wasm_i32x4_extract_lane(z, 0), zero, 0);
			stays = wasm_v128_load16_lane(parts + wasm_i32x4_extract_lane(z, 1), stays, 2);
			stays = wasm_v128_load16_lane(parts + wasm_i32x4_extract_lane(z, 2), stays, 4);
			stays = wasm_v128_load16_lane(parts + wasm_i32x4_extract_lane(z, 3), stays, 6);
			wasm_v128_store(own[y + 1] + x, stays);
			const vec rest = wasm_i32x4_mul(wasm_i32x4_mul(wasm_i32x4_sub(whole, stays), sum), part);
			wasm_v128_store(others[y + 1] + x, wasm_u32x4_shr(wasm_i32x4_add(rest, SPLAT32(1 << 11)), 12));
		}
	}
}

/* The sum of three neighbours */
INLINE vec
three(const int32_t *p)
{
	return wasm_i32x4_add(wasm_i32x4_add(wasm_v128_load(p), wasm_v128_load(p + 1)), wasm_v128_load(p + 2));
}

/* 5, 6 and 5 times these */
INLINE vec
wide_row(const int32_t *p)
{
	const vec all = three(p);
	return wasm_i32x4_add(wasm_i32x4_add(wasm_i32x4_shl(all, 2), all), wasm_v128_load(p + 1));
}

/* 3 or 4 times each of nine, where those in the corners count less */
INLINE vec
near_square(const int32_t *above, const int32_t *own, const int32_t *below)
{
	const vec middle = three(own), column = wasm_i32x4_add(wasm_v128_load(above + 1), wasm_v128_load(below + 1));
	const vec all = wasm_i32x4_add(wasm_i32x4_add(three(above), three(below)), middle);
	return wasm_i32x4_add(wasm_i32x4_add(wasm_i32x4_shl(all, 1), all), wasm_i32x4_add(middle, column));
}

/* The weighted mean of the numbers around a pixel. The wide filter only uses each second row. */
STEP void
smooth_boxes(int32_t (*out)[64], Boxes own, Boxes others, Area in, int w, int h, int wide)
{
	for (int y = 0; y < h; y++) {
		const int single = wide && y & 1, shift = single ? 8 : 9;
		const vec half = wasm_i32x4_splat(1 << (shift - 1));
		for (int x = 0; x < w; x += 4) {
			vec factor, sum;
			if (!wide) {
				factor = near_square(own[y] + x, own[y + 1] + x, own[y + 2] + x);
				sum = near_square(others[y] + x, others[y + 1] + x, others[y + 2] + x);
			} else if (single) {
				factor = wide_row(own[y + 1] + x);
				sum = wide_row(others[y + 1] + x);
			} else {
				factor = wasm_i32x4_add(wide_row(own[y] + x), wide_row(own[y + 2] + x));
				sum = wasm_i32x4_add(wide_row(others[y] + x), wide_row(others[y + 2] + x));
			}
			const vec pixels = wasm_u32x4_load16x4(in[y + 3] + x + 3);
			wasm_v128_store(out[y] + x, round_down(wasm_i32x4_add(wasm_i32x4_mul(factor, pixels), sum), half, shift));
		}
	}
}

/* Section 7.17.2: between the pixels and two smoother versions of them */
STEP void
restore_guided(uint16_t (*out)[AREA_ROW], Area in, int w, int h, const Restoration *r, int bits, Boxes *boxes)
{
	/* Two radii, each with a strength */
	static const uint8_t sets[16][4] = {
		{ 2, 12, 1, 4 }, { 2, 15, 1, 6 }, { 2, 18, 1, 8 }, { 2, 21, 1, 9 }, { 2, 24, 1, 10 }, { 2, 29, 1, 11 }, { 2, 36, 1, 12 }, { 2, 45, 1, 13 },
		{ 2, 56, 1, 14 }, { 2, 68, 1, 15 }, { 0, 0, 1, 5 }, { 0, 0, 1, 8 }, { 0, 0, 1, 11 }, { 0, 0, 1, 14 }, { 2, 30, 0, 0 }, { 2, 75, 0, 0 }
	};
	int32_t smooth[2][64][64];
	const uint8_t *const set = sets[r->set];
	for (int i = 0; i < 2; i++)
		if (set[2 * i]) {
			measure_boxes(boxes[0], boxes[1], in, w, h, set[2 * i], set[2 * i + 1], bits);
			smooth_boxes(smooth[i], boxes[0], boxes[1], in, w, h, !i);
		}
	const vec first = wasm_i32x4_splat(r->weights[0]), own = wasm_i32x4_splat(r->weights[1]), second = wasm_i32x4_splat(128 - r->weights[0] - r->weights[1]);
	const vec white = wasm_i16x8_splat((1 << bits) - 1), half = SPLAT32(1 << 10);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x += 8) {
			vec halves[2];
#pragma clang loop unroll(full)
			for (int i = 0; i < 2; i++) {
				const int at = x + 4 * i;
				const vec value = wasm_i32x4_shl(wasm_u32x4_load16x4(in[y + 3] + at + 3), 4);
				const vec a = set[0] ? wasm_v128_load(smooth[0][y] + at) : value, b = set[2] ? wasm_v128_load(smooth[1][y] + at) : value;
				const vec sum = wasm_i32x4_add(wasm_i32x4_add(wasm_i32x4_mul(own, value), wasm_i32x4_mul(first, a)), wasm_i32x4_mul(second, b));
				halves[i] = round_down(sum, half, 11);
			}
			wasm_v128_store(out[y] + x, clipped_16(wasm_i16x8_narrow_i32x4(halves[0], halves[1]), SPLAT8(0), white));
		}
}
