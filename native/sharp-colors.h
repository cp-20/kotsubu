/* Colors for 2 x 2 pixels, with which each pixel keeps its luminance.
 *
 * WebP and JPEG files have one color for 2 x 2 pixels, and a decoder mixes those of
 * neighbouring groups. So a thin red line gets a wrong color, and with the usual brightness
 * also a wrong luminance. Nothing can bring its color back, but the brightness of each
 * pixel can be the one with which the decoder shows the luminance of the source.
 *
 * Here, the light of a value is its square, which is close to what screens do. The color
 * of a group is the mean of its light. For the brightness, take the gray g and the
 * differences u and v that the decoder has at a pixel. It shows the colors g + a, g + b and
 * g + c, which are g plus sums of u and v. Their luminance is (g + m)^2 + p^2 + q^2 with
 * other sums m, p and q. So g = sqrt(luminance of the source - p^2 - q^2) - m. It can be darker
 * than black or brighter than white, if the format has room. A decoder cuts off colors that are,
 * and then the luminance isn't quite right. Making up for that would move g too far from the source.
 *
 * All pixels are opaque, in the order blue, green, red, alpha. Everything is inline, so that
 * the numbers of each writer become constants in its code. */
#pragma once
#include <stdint.h>
#include "contracts.h"
#include "simd.h"

/* The numbers of a writer. The luminance is 27/128 of red, 92/128 of green and 9/128 of blue. */
typedef struct {
	/* Weights for blue and red, then for green and alpha, times 2^15: of the usual brightness and of
	 * both colors. The alpha of 255 rounds, and adds 128 to colors and the darkest value to brightness. */
	int16_t bright[2][8], first[2][8], second[2][8];
	int16_t m[8], p[8];          /* for u and v, times 2^15 */
	float q[4];                  /* for v */
	float scale[4], start[4];    /* from gray to brightness, with 1/2 to round */
} Shades;
#define PAIRS(a, b) { a, b, a, b, a, b, a, b }
#define FOURS(x) { x, x, x, x }

/* Between two pixels, blue or red can differ by this much more than green. If more, a square with them is worth it. */
enum { UNEVEN = 48, UNEVEN_GROUPS = 21 };

/* By how much blue and red are above green, for four pixels: from their blue and red, and their green and alpha */
INLINE vec
tones_of(vec br, vec ga)
{
	return wasm_i16x8_sub(br, wasm_i16x8_shuffle(ga, ga, 0, 0, 2, 2, 4, 4, 6, 6));
}

INLINE vec
tones_of_pixels(vec pixels)
{
	return tones_of(wasm_v128_and(pixels, SPLAT16(0xff)), wasm_u16x8_shr(pixels, 8));
}

/* The largest differences up to now, also with those between two others */
INLINE vec
farther(vec far, vec a, vec b)
{
	return wasm_i16x8_max(far, wasm_i16x8_abs(wasm_i16x8_sub(a, b)));
}

/* The sums of the squares for two groups, from two rows with two channels of four pixels */
INLINE vec
sum_squares(vec a, vec b)
{
	const vec x = zip_low16(a, b), y = zip_high16(a, b), low = wasm_i32x4_dot_i16x8(x, x), high = wasm_i32x4_dot_i16x8(y, y);
	return wasm_i32x4_add(wasm_i32x4_shuffle(low, high, 0, 1, 4, 5), wasm_i32x4_shuffle(low, high, 2, 3, 6, 7));
}

/* Twice the roots of eight such sums, which are at most 4 * 255^2, as whole numbers. They stand for
 * sums of four values: if all four are equal, this is exactly their sum. */
INLINE vec
roots_of(vec a, vec b)
{
	const vec half = SPLATF(.5f);
	const vec x = wasm_f32x4_sqrt(wasm_f32x4_convert_i32x4(wasm_i32x4_shl(a, 2))), y = wasm_f32x4_sqrt(wasm_f32x4_convert_i32x4(wasm_i32x4_shl(b, 2)));
	return wasm_i16x8_narrow_i32x4(wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(x, half)), wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(y, half)));
}

/* Both colors of four groups, from 0 to 255 */
typedef struct {
	vec first, second;
} Tints;

INLINE vec
weigh_shades(vec br, vec ga, const int16_t weights[2][8], int shift)
{
	return wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(br, kept(weights[0])), wasm_i32x4_dot_i16x8(ga, kept(weights[1]))), shift);
}

/* From four times the blue and red of each group, and its green */
INLINE Tints
tints_from(vec br, vec g, const Shades *s)
{
	const vec ga = wasm_v128_or(g, PAIR16(0, 4 * 255));
	return (Tints) { weigh_shades(br, ga, s->first, 17), weigh_shades(br, ga, s->second, 17) };
}

/* Those of four pixels in each of two rows from p, and of the same from q */
INLINE Tints
tints_of(const uint8_t *p, const uint8_t *q, int stride, const Shades *s)
{
	const vec even = SPLAT16(0xff), low = SPLAT32(0xff);
	vec br[2], g[2];
	for (int i = 0; i < 2; i++) {
		const vec a = wasm_v128_load(i ? q : p), b = wasm_v128_load((i ? q : p) + stride);
		br[i] = sum_squares(wasm_v128_and(a, even), wasm_v128_and(b, even));
		g[i] = sum_squares(wasm_v128_and(wasm_u32x4_shr(a, 8), low), wasm_v128_and(wasm_u32x4_shr(b, 8), low));
	}
	return tints_from(roots_of(br[0], br[1]), roots_of(g[0], g[1]), s);
}

/* A row of eight groups of one color, less 128, with the ones to the left and to the right of each */
typedef struct {
	vec left, own, right;
} Neighbours;

/* What a decoder has at 16 pixels of a row, times 16: 9 parts of the own group, 3 of the one beside, 3 of the one
 * above or below, and 1 of the one between these two */
INLINE void
mix_tints(vec out[2], const Neighbours *own, const Neighbours *other)
{
	const vec three = SPLAT16(3);
	const vec middle = wasm_i16x8_mul(wasm_i16x8_add(wasm_i16x8_mul(own->own, three), other->own), three);
	const vec even = wasm_i16x8_add(middle, wasm_i16x8_add(wasm_i16x8_mul(own->left, three), other->left));
	const vec odd = wasm_i16x8_add(middle, wasm_i16x8_add(wasm_i16x8_mul(own->right, three), other->right));
	out[0] = zip_low16(even, odd);
	out[1] = zip_high16(even, odd);
}

/* For four pixels, as numbers with fractions: m, and the light of the source less p^2 + q^2, which has to be (gray + m)^2 */
typedef struct {
	vec m, rest;
} Shown;

/* The luminance of four pixels, from their blue and red, and their green */
INLINE vec
luminance_of(vec br, vec g)
{
	const vec sum = wasm_i32x4_add(wasm_i32x4_dot_i16x8(wasm_i16x8_mul(br, PAIR16(9, 27)), br), wasm_i32x4_dot_i16x8(wasm_i16x8_mul(g, PAIR16(92, 0)), g));
	return wasm_f32x4_mul(wasm_f32x4_convert_i32x4(sum), SPLATF(1.f / 128));
}

/* uv has pairs of both colors less 128, times 16. */
INLINE Shown
shown_with(vec light, vec uv, const Shades *s)
{
	const vec p = wasm_f32x4_mul(wasm_f32x4_convert_i32x4(wasm_i32x4_dot_i16x8(uv, kept(s->p))), SPLATF(1.f / (16 << 15)));
	const vec m = wasm_f32x4_mul(wasm_f32x4_convert_i32x4(wasm_i32x4_dot_i16x8(uv, kept(s->m))), SPLATF(1.f / (16 << 15)));
	const vec v = wasm_f32x4_mul(wasm_f32x4_convert_i32x4(wasm_i32x4_shr(uv, 16)), SPLATF(1.f / 16)), q = wasm_f32x4_mul(v, kept(s->q));
	return (Shown) { m, wasm_f32x4_sub(light, wasm_f32x4_add(wasm_f32x4_mul(p, p), wasm_f32x4_mul(q, q))) };
}

/* The brightness of a gray */
INLINE vec
brightness_of(vec gray, const Shades *s)
{
	return wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(wasm_f32x4_mul(gray, kept(s->scale)), kept(s->start)));
}

/* Is one of the colors that a decoder has at a pixel 1 or more away from the one of the pixel itself? */
INLINE vec
other_tint(vec br, vec ga, vec uv, const Shades *s)
{
	/* The alpha of 255 adds 128 and almost 1/2. */
	const vec middle = SPLAT32((1 << 15) - 255 * 16512);
	const vec u = wasm_i32x4_sub(weigh_shades(br, ga, s->first, 0), wasm_i32x4_shr(wasm_i32x4_shl(uv, 16), 5));
	const vec v = wasm_i32x4_sub(weigh_shades(br, ga, s->second, 0), wasm_i32x4_shl(wasm_i32x4_shr(uv, 16), 11));
	return wasm_u32x4_gt(wasm_v128_or(wasm_i32x4_add(u, middle), wasm_i32x4_add(v, middle)), SPLAT32(0xffff));
}

/* The brightness of four pixels. uv has what a decoder has there: pairs of both colors less 128, times 16. Where it has the
 * color of the pixel itself, the usual brightness is the right one. So flat areas and gray ones stay as they are. */
INLINE vec
right_light(vec pixels, vec uv, const Shades *s)
{
	const vec br = wasm_v128_and(pixels, SPLAT16(0xff)), ga = wasm_u16x8_shr(pixels, 8);
	const vec usual = weigh_shades(br, ga, s->bright, 15), other = other_tint(br, ga, uv, s);
	if (!wasm_v128_any_true(other))
		return usual;
	const Shown x = shown_with(luminance_of(br, wasm_v128_and(ga, SPLAT32(0xff))), uv, s);
	const vec gray = wasm_f32x4_sub(wasm_f32x4_sqrt(wasm_f32x4_pmax(SPLATF(0.f), x.rest)), x.m);
	return wasm_v128_bitselect(brightness_of(gray, s), usual, other);
}

/* A row of 16 pixels */
INLINE vec
right_row(const uint8_t *p, const vec u[2], const vec v[2], const Shades *s)
PROMISE(needs(object(p, 64) && object(u, 2 * sizeof(vec)) && object(v, 2 * sizeof(vec)) && object(s, sizeof(Shades))) writes())
{
	vec light[4];
	for (int i = 0; i < 4; i++) {
		const vec uv = i & 1 ? zip_high16(u[i / 2], v[i / 2]) : zip_low16(u[i / 2], v[i / 2]);
		light[i] = right_light(wasm_v128_load(p + 16 * i), uv, s);
	}
	return wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(light[0], light[1]), wasm_i16x8_narrow_i32x4(light[2], light[3]));
}
