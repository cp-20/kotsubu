/* Inverse transforms, section 7.13.3 of the specification: first all rows, and
 * then all columns.
 *
 * Usually lanes of 16 bits are enough. No number inside of a cosine or sine
 * transform is larger than 1.4143 times the sum of all inputs, and no result is
 * larger than this sum, not counting less than 1000 for all roundings. Between
 * rows and columns, large transforms make their numbers smaller. Without a
 * transform, numbers become up to 4 times larger. That's why coefficients have a
 * limit for these lanes, see `small` in coefficients.h. Others need 32 bits, see
 * transforms-wide.c. */
#include "kinds.h"
#include "lanes.h"
#include "networks.h"
#include "transforms.h"

/* Four differences for one row, from the left to the right */
static void
add_row(uint8_t *pixels, vec change, int bits)
{
	if (bits == 8) {
		const vec old = wasm_u16x8_extend_low_u8x16(wasm_v128_load32_zero(pixels));
		wasm_v128_store32_lane(pixels, wasm_u8x16_narrow_i16x8(wasm_i16x8_add_sat(old, wasm_i16x8_narrow_i32x4(change, change)), old), 0);
	} else {
		const vec sum = wasm_i32x4_add(wasm_u32x4_load16x4(pixels), change);
		wasm_v128_store64_lane(pixels, wasm_u16x8_min(wasm_u16x8_narrow_i32x4(sum, sum), wasm_i16x8_splat((1 << bits) - 1)), 0);
	}
}

/* Only the mean of a block is different. */
static void
add_mean(uint8_t *pixels, int stride, int value, int tw, int th, int bits)
{
	const int most = 1 << (limit(bits + 6, 16, 18) - 1), shift = shifts[th][tw];
	if (tw - th == 1 || th - tw == 1)
		value = (value * 2896 + 2048) >> 12;
	value = (value * 2896 + 2048) >> 12;
	value = limit((value + (1 << shift >> 1)) >> shift, -most, most - 1);
	value = (value * 2896 + 2048) >> 12;
	const vec change = wasm_i32x4_splat((value + 8) >> 4);
	for (int y = 0; y < 4 << th; y++)
		for (int x = 0; x < 4 << tw; x += 4)
			add_row(pixels + y * stride + (x << (bits > 8)), change, bits);
}

/* Times the root of 2, 2, the root of 8, or 4 */
static void
narrow_scale(vec *t, int size)
{
	for (int i = 0; i < 4 << size; i++) {
		const vec x = t[i], twice = wasm_i16x8_add(x, x);
		t[i] = size == 0 ? wasm_i16x8_add(x, SCALE(x, 5793 - 4096)) : size == 1 ? twice
			: size == 2 ? wasm_i16x8_add(twice, SCALE(x, 11586 - 8192)) : wasm_i16x8_add(twice, twice);
	}
}

/* Only the first `known` ones are there, and the others are 0. Returns where the results are: in `out` or still in t. */
static const vec *
narrow_transform(vec *t, vec *out, int size, int how, int known)
{
	const int inputs = how != COSINE ? 4 << size : size == 0 ? 4 : size > 3 || known > 8 ? 4 << size : known > 4 || size > 1 ? 8 : 4;
	for (int i = known; i < inputs; i++)
		t[i] = SPLAT8(0);
	if (how == NOTHING) {
		narrow_scale(t, size);
		return t;
	}
	if (how != COSINE)
		(!size ? adst4 : size == 1 ? adst8 : adst16)(out, t, 1);
	else if (size < 2)
		(!size ? dct4 : known > 4 ? dct8 : dct8_4)(out, t, 1);
	else if (size == 2)
		(known > 8 ? dct16 : dct16_8)(out, t, 1);
	else
		(size > 3 ? dct64 : known > 8 ? dct32 : dct32_8)(out, t, 1);
	return out;
}

/* Reads up to 8 rows of the coefficients, and sets them to 0 again. */
static void
take_rows(vec *t, int16_t *values, int stored, int columns, int uneven)
{
	const vec zero = SPLAT8(0);
#pragma clang loop unroll_count(4)
	for (int x = 0; x < columns; x++, values += stored) {
		if (stored == 4) {
			t[x] = wasm_v128_load64_zero(values);
			wasm_v128_store64_lane(values, zero, 0);
		} else {
			t[x] = wasm_v128_load(values);
			wasm_v128_store(values, zero);
		}
		if (uneven)
			t[x] = SCALE(t[x], 2896);
	}
}

/* Up to 8 columns become rows, possibly from the last one to the first. */
static void
turn_rows(vec *out, const vec *t, int w, int backwards, int shift)
{
	const vec factor = wasm_i16x8_splat(1 << (15 - shift));
	vec x[8];
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++) {
		x[i] = i < w ? t[backwards ? w - 1 - i : i] : SPLAT8(0);
		if (shift)
			x[i] = wasm_i16x8_q15mulr_sat(x[i], factor);
	}
	turn_eight(x);
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++)
		out[i] = x[i];
}

/* Differences of up to 8 columns, in units of 1 / 16 */
static void
add_columns(uint8_t *pixels, int stride, const vec *t, int w, int h, int backwards, int bits)
{
	const vec sixteenth = SPLAT16(2048), white = wasm_i16x8_splat((1 << bits) - 1);
	const int way = backwards ? -1 : 1;
	t += backwards ? h - 1 : 0;
#pragma clang loop unroll_count(4)
	for (int y = 0; y < h; y++, pixels += stride, t += way) {
		const vec change = wasm_i16x8_q15mulr_sat(*t, sixteenth);
		if (bits == 8 && w == 4) {
			const vec sum = wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(wasm_v128_load32_zero(pixels)), change);
			wasm_v128_store32_lane(pixels, wasm_u8x16_narrow_i16x8(sum, sum), 0);
		} else if (bits == 8) {
			const vec sum = wasm_i16x8_add(wasm_u16x8_load8x8(pixels), change);
			wasm_v128_store64_lane(pixels, wasm_u8x16_narrow_i16x8(sum, sum), 0);
		} else if (w == 4) {
			wasm_v128_store64_lane(pixels, clipped_16(wasm_i16x8_add(wasm_v128_load64_zero(pixels), change), SPLAT16(0), white), 0);
		} else {
			wasm_v128_store(pixels, clipped_16(wasm_i16x8_add(wasm_v128_load(pixels), change), SPLAT16(0), white));
		}
	}
}

STEP void
add_narrow(uint8_t *pixels, int stride, int16_t *values, const Coefficients *c, int tw, int th, int bits)
{
	const int w = 4 << tw, h = 4 << th, stored = smaller(h, 32);
	const int columns = in_columns[c->kind], rows = in_rows[c->kind], bytes = 1 + (bits > 8);
	/* All rows of the first 8 columns, then those of the next ones, ... */
	vec all[8][64];
	for (int y = 0; y < c->rows; y += 8) {
		vec t[64], out[64];
		take_rows(t, values + y, stored, c->columns, tw - th == 1 || th - tw == 1);
		const vec *const turned = narrow_transform(t, out, tw, rows, c->columns);
		for (int x = 0; x < w; x += 8)
			turn_rows(all[x / 8] + y, turned + (rows == FLIPPED && w > 8 ? w - 8 - x : x), smaller(w, 8), rows == FLIPPED, shifts[th][tw]);
	}
	for (int x = 0; x < w; x += 8) {
		vec out[64];
		add_columns(pixels + x * bytes, stride, narrow_transform(all[x / 8], out, th, columns, c->rows), w, h, columns == FLIPPED, bits);
	}
}

void
add_transform(uint8_t *pixels, int stride, int16_t *values, const uint32_t *items, const Coefficients *c, int tw, int th, int bits, int lossless)
{
	if (c->small && !lossless) {
		if (c->end == 1 && c->kind == DCT_DCT) {
			add_mean(pixels, stride, values[0], tw, th, bits);
			values[0] = 0;
		} else {
			add_narrow(pixels, stride, values, c, tw, th, bits);
		}
		return;
	}
	add_wide_transform(pixels, stride, values, items, c, tw, th, bits, lossless);
}
