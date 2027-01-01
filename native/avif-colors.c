#include "avif-colors.h"
#include <math.h>
#include <stddef.h>
#include "contracts.h"
#include "simd.h"

/* The factors have 13 bits, and samples 6 more than the result. */
enum { FACTOR = 13, SHIFT = FACTOR + 6 };

/* ---- What the numbers mean ---- */

/* What red and blue count in luma, for standards that define it by the colors
 * of a screen */
static void
from_primaries(int primaries, double *red, double *blue)
{
	/* x and y of red, green, blue and white */
	static const struct {
		uint8_t number;
		float at[8];
	} known[] = {
		{ 4, { .67, .33, .21, .71, .14, .08, .31, .316 } }, { 5, { .64, .33, .29, .6, .15, .06, .3127, .329 } },
		{ 6, { .63, .34, .31, .595, .155, .07, .3127, .329 } }, { 7, { .63, .34, .31, .595, .155, .07, .3127, .329 } },
		{ 8, { .681, .319, .243, .692, .145, .049, .31, .316 } }, { 9, { .708, .292, .17, .797, .131, .046, .3127, .329 } },
		{ 10, { 1, 0, 0, 1, 0, 0, .3333, .3333 } }, { 11, { .68, .32, .265, .69, .15, .06, .314, .351 } },
		{ 12, { .68, .32, .265, .69, .15, .06, .3127, .329 } }, { 22, { .63, .34, .295, .605, .155, .077, .3127, .329 } },
	};
	static const float usual[8] = { .64, .33, .3, .6, .15, .06, .3127, .329 };
	const float *p = usual;
	for (int i = 0; i < (int) (sizeof(known) / sizeof(*known)); i++)
		if (known[i].number == primaries)
			p = known[i].at;
	const double rx = p[0], ry = p[1], gx = p[2], gy = p[3], bx = p[4], by = p[5], wx = p[6], wy = p[7];
	const double rz = 1 - rx - ry, gz = 1 - gx - gy, bz = 1 - bx - by, wz = 1 - wx - wy;
	const double all = wy * (rx * (gy * bz - by * gz) + gx * (by * rz - ry * bz) + bx * (ry * gz - gy * rz));
	*red = ry * (wx * (gy * bz - by * gz) + wy * (bx * gz - gx * bz) + wz * (gx * by - bx * gy)) / all;
	*blue = by * (wx * (ry * gz - gy * rz) + wy * (gx * rz - rx * gz) + wz * (rx * gy - gx * ry)) / all;
}

/* What red and blue count in luma. Returns 0 for something else. */
static int
luma_of(int matrix, int primaries, double *red, double *blue)
{
	switch (matrix) {
	case 1:
		*red = .2126, *blue = .0722;
		return 1;
	case 4:
		*red = .3, *blue = .11;
		return 1;
	case 7:
		*red = .212, *blue = .087;
		return 1;
	case 9:
		*red = .2627, *blue = .0593;
		return 1;
	case 12:
		from_primaries(primaries, red, blue);
		return 1;
	/* If nothing is known, the standard for AVIF files says it's 5 or 6. */
	default:
		*red = .299, *blue = .114;
		return matrix < 3 || (matrix > 4 && matrix < 7) || matrix == 15;
	}
}

enum { IDENTITY = 0, GREEN_ORANGE = 8, GREEN_ORANGE_EXACT = 16 };

int
colors_new(Colors *c, int bits, int primaries, int matrix, int full_range, int planes, int half_w)
{
	const int most = (1 << bits) - 1, up = 14 - bits, identity = matrix == IDENTITY;
	const double luma_range = full_range ? most : 219 << (bits - 8), luma_start = full_range ? 0 : 16 << (bits - 8);
	const double color_range = identity ? luma_range : full_range ? most : 224 << (bits - 8);
	const double color_start = identity ? luma_start : 1 << (bits - 1);
	/* What red, green and blue take from both colors */
	double from[3][2] = { { 0, 1 }, { 0, 0 }, { 1, 0 } };
	double luma[3] = { 1, 1, 1 };
	double red, blue;
	*c = (Colors) { .bits = bits, .exact = matrix == GREEN_ORANGE_EXACT && planes > 1 };
	if (planes == 1) {
		from[2][0] = from[0][1] = 0;
	} else if (identity) {
		luma[0] = luma[2] = 0;
		if (half_w)
			return 0;
	} else if (matrix == GREEN_ORANGE || c->exact) {
		from[2][0] = from[2][1] = from[0][0] = -1;
		from[1][0] = 1;
		if (!full_range || (c->exact && bits != 10))
			return 0;
	} else if (luma_of(matrix, primaries, &red, &blue)) {
		const double green = 1 - red - blue;
		from[2][0] = 2 * (1 - blue);
		from[1][0] = -from[2][0] * blue / green;
		from[0][1] = 2 * (1 - red);
		from[1][1] = -from[0][1] * red / green;
	} else {
		return 0;
	}
	const double scale = 255. * (1 << SHIFT) / (1 << up), half = 1 << (SHIFT - 1);
	for (int i = 0; i < 3; i++) {
		const long y = lround(luma[i] * scale / luma_range);
		const long u = lround(from[i][0] * scale / color_range), v = lround(from[i][1] * scale / color_range);
		const int16_t factors[4] = { y, u, v, 0 };
		for (int k = 0; k < 4; k++)
			c->factors[i][k] = factors[k];
		c->start[i] = half - (1 << up) * (y * luma_start + (u + v) * color_start);
	}
	c->alpha_factor = lround(scale / luma_range);
	c->alpha_start = half - (1 << up) * luma_start * c->alpha_factor;
	return 1;
}

/* ---- Rows ---- */

void
widen_samples(const uint8_t *row, int bits, int16_t *out, int n)
{
	if (bits == 8)
		for (int i = 0; i < n; i += 8)
			wasm_v128_store(out + i, wasm_i16x8_shl(wasm_u16x8_load8x8(row + i), 6));
	else
		for (int i = 0; i < n; i += 8)
			wasm_v128_store(out + i, wasm_i16x8_shl(wasm_v128_load(row + 2 * i), 14 - bits));
}

INLINE vec
load_samples(const uint8_t *row, int i, int large)
{
	return large ? wasm_v128_load(row + 2 * i) : wasm_u16x8_load8x8(row + i);
}

/* A row counts three times as much as the one behind it. */
INLINE vec
between(vec near, vec far)
{
	return wasm_i16x8_add(wasm_i16x8_add(near, wasm_i16x8_shl(near, 1)), far);
}

INLINE void
spread(const uint8_t *near, const uint8_t *far, int large, int bits, int16_t *out, int n)
{
	for (int i = 0; 2 * i < n; i += 8) {
		const vec before = between(load_samples(near, i - 1, large), load_samples(far, i - 1, large));
		const vec now = between(load_samples(near, i, large), load_samples(far, i, large));
		const vec after = between(load_samples(near, i + 1, large), load_samples(far, i + 1, large));
		vec left = between(now, before), right = between(now, after);
		if (bits == 8) {
			left = wasm_i16x8_shl(left, 2);
			right = wasm_i16x8_shl(right, 2);
		} else if (bits == 12) {
			left = wasm_u16x8_shr(wasm_i16x8_add(left, SPLAT16(2)), 2);
			right = wasm_u16x8_shr(wasm_i16x8_add(right, SPLAT16(2)), 2);
		}
		wasm_v128_store(out + 2 * i, zip_low16(left, right));
		if (2 * i + 8 < n)
			wasm_v128_store(out + 2 * i + 8, zip_high16(left, right));
	}
}

void
spread_samples(const uint8_t *near, const uint8_t *far, int bits, int16_t *out, int n)
{
	if (bits == 8)
		spread(near, far, 0, 8, out, n);
	else if (bits == 10)
		spread(near, far, 1, 10, out, n);
	else
		spread(near, far, 1, 12, out, n);
}

#ifdef HEIC
void
spread_pairs(const uint8_t *row, int bits, int16_t *out, int n)
{
	const int large = bits > 8;
	for (int i = 0; 2 * i < n; i += 8) {
		const vec now = wasm_i16x8_shl(load_samples(row, i, large), 14 - bits), after = wasm_i16x8_shl(load_samples(row, i + 1, large), 14 - bits);
		const vec right = wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_add(now, after), SPLAT16(1)), 1);
		wasm_v128_store(out + 2 * i, zip_low16(now, right));
		if (2 * i + 8 < n)
			wasm_v128_store(out + 2 * i + 8, zip_high16(now, right));
	}
}
#endif

INLINE vec
sum_samples(const uint8_t *row, int stride, int large, int across, int rows, int i)
{
	vec sum = SPLAT16(0), more = sum;
	for (int y = 0; y < rows; y++, row += stride) {
		const uint8_t *const at = row + ((size_t) i << across << large);
		if (!across) {
			sum = wasm_i16x8_add(sum, load_samples(at, 0, large));
		} else if (!large) {
			sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_load(at)));
			if (across > 1)
				more = wasm_i16x8_add(more, wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_load(at + 16)));
		} else {
			/* 4 samples with 12 bits still fit. */
			const vec a = wasm_v128_load(at), b = wasm_v128_load(at + 16);
			sum = wasm_i16x8_add(sum, wasm_i16x8_add(wasm_i16x8_shuffle(a, b, 0, 2, 4, 6, 8, 10, 12, 14), wasm_i16x8_shuffle(a, b, 1, 3, 5, 7, 9, 11, 13, 15)));
			if (across > 1) {
				const vec c = wasm_v128_load(at + 32), d = wasm_v128_load(at + 48);
				more = wasm_i16x8_add(more, wasm_i16x8_add(wasm_i16x8_shuffle(c, d, 0, 2, 4, 6, 8, 10, 12, 14), wasm_i16x8_shuffle(c, d, 1, 3, 5, 7, 9, 11, 13, 15)));
			}
		}
	}
	return across > 1 ? wasm_u16x8_narrow_i32x4(wasm_u32x4_extadd_pairwise_u16x8(sum), wasm_u32x4_extadd_pairwise_u16x8(more)) : sum;
}

INLINE void
average(const uint8_t *row, int stride, int bits, int across, int down, int16_t *out, int n)
{
	const int up = 14 - bits - across - down, half = up < 0 ? 1 << (-up - 1) : 0;
	for (int i = 0; i < n; i += 8) {
		const vec sum = sum_samples(row, stride, bits > 8, across, 1 << down, i);
		/* The largest ones have 16 bits. */
		wasm_v128_store(out + i, up >= 0 ? wasm_i16x8_shl(sum, up) : wasm_u16x8_shr(wasm_u16x8_add_sat(sum, wasm_i16x8_splat(half)), -up));
	}
}

void
average_samples(const uint8_t *row, int stride, int bits, int across, int down, int16_t *out, int n)
{
	if (bits == 8 && across == 2 && down == 2)
		average(row, stride, 8, 2, 2, out, n);
	else if (bits == 8 && across == 1 && down == 1)
		average(row, stride, 8, 1, 1, out, n);
	else if (across == 2)
		average(row, stride, bits, 2, down, out, n);
	else if (across == 1)
		average(row, stride, bits, 1, down, out, n);
	else
		average(row, stride, bits, 0, down, out, n);
}

/* One of the colors of four pixels, with its fraction */
INLINE vec
mix(const Colors *c, int i, vec yu, vec v0)
{
	const vec sum = wasm_i32x4_add(wasm_i32x4_dot_i16x8(yu, wasm_v128_load32_splat(c->factors[i])),
		wasm_i32x4_dot_i16x8(v0, wasm_v128_load32_splat(c->factors[i] + 2)));
	return wasm_i32x4_add(sum, wasm_v128_load32_splat(c->start + i));
}

/* Undo what has no loss: all numbers are whole. */
INLINE void
exact_colors(vec y, vec u, vec v, vec *all)
{
	const vec middle = SPLAT16(512), half = SPLAT16(8);
	const vec green = wasm_i16x8_sub(wasm_u16x8_shr(wasm_i16x8_add(u, half), 4), middle);
	const vec orange = wasm_i16x8_sub(wasm_u16x8_shr(wasm_i16x8_add(v, half), 4), middle);
	const vec t = wasm_i16x8_sub(wasm_u16x8_shr(y, 4), wasm_i16x8_shr(green, 1));
	const vec least = SPLAT16(0), most = SPLAT16(255);
	all[2] = wasm_i16x8_min(wasm_i16x8_max(wasm_i16x8_sub(t, wasm_i16x8_shr(orange, 1)), least), most);
	all[1] = wasm_i16x8_add(t, green);
	all[0] = wasm_i16x8_add(all[2], orange);
}

void
color_row(const Colors *c, const int16_t *y, const int16_t *u, const int16_t *v, uint8_t *out, int n)
{
	for (int x = 0; x < n; x += 8, out += 32) {
		const vec luma = wasm_v128_load(y + x), blue = wasm_v128_load(u + x), red = wasm_v128_load(v + x), zero = SPLAT16(0);
		vec all[3];
		if (c->exact)
			exact_colors(luma, blue, red, all);
		else
#pragma clang loop unroll(full)
			for (int i = 0; i < 3; i++)
				all[i] = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(mix(c, i, zip_low16(luma, blue), zip_low16(red, zero)), SHIFT),
					wasm_i32x4_shr(mix(c, i, zip_high16(luma, blue), zip_high16(red, zero)), SHIFT));
		const vec rb = wasm_u8x16_narrow_i16x8(all[0], all[2]), ga = wasm_u8x16_narrow_i16x8(all[1], SPLAT16(255));
		const vec rg = zip_low8(rb, ga), ba = zip_high8(rb, ga);
		wasm_v128_store(out, zip_low16(rg, ba));
		wasm_v128_store(out + 16, zip_high16(rg, ba));
	}
}

void
alpha_row(const Colors *c, const int16_t *y, uint8_t *out, int n)
{
	const vec factor = wasm_i32x4_splat((uint16_t) c->alpha_factor), start = wasm_i32x4_splat(c->alpha_start), zero = SPLAT16(0);
	for (int x = 0; x < n; x += 8) {
		const vec luma = wasm_v128_load(y + x);
		const vec low = wasm_i32x4_add(wasm_i32x4_dot_i16x8(zip_low16(luma, zero), factor), start);
		const vec high = wasm_i32x4_add(wasm_i32x4_dot_i16x8(zip_high16(luma, zero), factor), start);
		const vec all = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(low, SHIFT), wasm_i32x4_shr(high, SHIFT));
		wasm_v128_store64_lane(out + x, wasm_u8x16_narrow_i16x8(all, all), 0);
	}
}

void
divided_row(const Colors *c, const int16_t *y, const int16_t *u, const int16_t *v, const Colors *d, const int16_t *alpha, uint8_t *out, int n)
{
	color_row(c, y, u, v, out, n);
	const vec zero = SPLAT16(0), most = SPLATF(255), start = wasm_i32x4_splat(1 << (SHIFT - 1));
	const vec alpha_factor = wasm_i32x4_splat((uint16_t) d->alpha_factor), alpha_start = wasm_i32x4_splat(d->alpha_start);
	for (int x = 0; x < n; x += 4, out += 16) {
		const vec a = wasm_i32x4_add(wasm_i32x4_dot_i16x8(wasm_u32x4_load16x4(alpha + x), alpha_factor), alpha_start);
		/* In a limited range, alpha can be above its highest level. */
		const vec part = wasm_i32x4_min(wasm_i32x4_sub(a, start), SPLAT32(255 << SHIFT));
		const vec factor = wasm_f32x4_div(most, wasm_f32x4_convert_i32x4(part));
		const vec yu = zip_low16(wasm_v128_load64_zero(y + x), wasm_v128_load64_zero(u + x));
		const vec v0 = zip_low16(wasm_v128_load64_zero(v + x), zero);
		vec all = wasm_i32x4_splat(0xff000000);
		for (int i = 0; i < 3; i++) {
			/* The exact color is rounded only once. */
			const vec exact = c->exact ? wasm_i32x4_shl(wasm_v128_and(wasm_u32x4_shr(wasm_v128_load(out), 8 * i), SPLAT32(255)), SHIFT) :
				wasm_i32x4_sub(mix(c, i, yu, v0), start);
			const vec color = wasm_f32x4_mul(wasm_f32x4_convert_i32x4(wasm_i32x4_max(exact, zero)), factor);
			const vec level = wasm_u32x4_trunc_sat_f32x4(wasm_f32x4_add(wasm_f32x4_min(color, most), SPLATF(.5)));
			all = wasm_v128_or(all, wasm_i32x4_shl(level, 8 * i));
		}
		/* Pixels without any alpha have no color. */
		wasm_v128_store(out, wasm_v128_bitselect(all, wasm_i32x4_splat(0xff000000), wasm_i32x4_ge(a, SPLAT32(1 << SHIFT))));
	}
}

void
add_alpha(const uint8_t *alpha, uint8_t *out, int n)
{
	for (int x = 0; x < n; x++)
		out[4 * x + 3] = alpha[x];
}
