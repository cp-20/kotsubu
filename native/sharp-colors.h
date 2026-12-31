/* Colors for 2 x 2 pixels, with which each pixel keeps its luminance.
 *
 * WebP and JPEG files have one color for 2 x 2 pixels, and a decoder mixes those of
 * neighbouring groups. So a thin red line gets a wrong color, and with the usual brightness
 * also a wrong luminance. Nothing can bring its color back, but the brightness of each
 * pixel can be the one with which the decoder shows the luminance of the source.
 *
 * Here, the light of a value is its square, which is close to what screens do. The color
 * of a group is the plain mean of its pixels or the mean of their light, whichever has more
 * color. Beside white, a thin line would get pale with the mean of light, because white has
 * so much of it. On a dark ground, it would lose its color with the plain mean.
 *
 * For the brightness, take the gray g and the differences u and v that the decoder has at a
 * pixel. It shows the colors g + a, g + b and g + c, which are g plus sums of u and v. Their
 * luminance is (g + m)^2 + p^2 + q^2 with other sums m, p and q. So
 * g = sqrt(luminance of the source - p^2 - q^2) - m. It can be darker than black or brighter
 * than white, if the format has room. A decoder cuts off colors that are, and then the
 * luminance isn't quite right. Making up for that would move g too far from the source.
 *
 * Pixels are in the order blue, green, red, alpha, and opaque unless a function says something else. Everything is inline, so that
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

/* Between two pixels, blue or red can differ by this much more than green. If more, a square with them is worth it. The others are
 * for the means of two groups: in large pictures, only strong differences count. */
enum { UNEVEN = 48, UNEVEN_GROUPS = 21, STRONG_GROUPS = 42 };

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

/* The same for pixels that can be transparent. Those that nobody sees have no neighbours. */
typedef struct {
	vec tones, seen;
} Seen;

INLINE Seen
seen_tones(vec pixels)
{
	return (Seen) { tones_of_pixels(pixels), wasm_i32x4_ne(wasm_u32x4_shr(pixels, 24), wasm_i32x4_splat(0)) };
}

INLINE vec
farther_seen(vec far, Seen a, Seen b)
{
	return wasm_i16x8_max(far, wasm_v128_and(wasm_i16x8_abs(wasm_i16x8_sub(a.tones, b.tones)), wasm_v128_and(a.seen, b.seen)));
}

/* Compares the first pixel with the second one, and the third with the last. */
INLINE vec
farther_beside(vec far, Seen a)
{
	return farther_seen(far, a, (Seen) { wasm_i32x4_shuffle(a.tones, a.tones, 1, 0, 3, 2), wasm_i32x4_shuffle(a.seen, a.seen, 1, 0, 3, 2) });
}

/* The sums of two neighbours, for the lanes of 32 bits in two vectors */
INLINE vec
add_neighbours(vec a, vec b)
{
	return wasm_i16x8_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

/* The sums of the squares for two groups, from two rows with two channels of four pixels */
INLINE vec
sum_squares(vec a, vec b)
{
	const vec x = zip_low16(a, b), y = zip_high16(a, b), low = wasm_i32x4_dot_i16x8(x, x), high = wasm_i32x4_dot_i16x8(y, y);
	return wasm_i32x4_add(wasm_i32x4_shuffle(low, high, 0, 1, 4, 5), wasm_i32x4_shuffle(low, high, 2, 3, 6, 7));
}

/* Twice the roots of such sums, which are at most 4 * 255^2. They stand for sums of four values: if all four are equal, this is
 * exactly their sum. */
INLINE vec
exact_roots(vec sum)
{
	return wasm_f32x4_sqrt(wasm_f32x4_convert_i32x4(wasm_i32x4_shl(sum, 2)));
}

/* The nearest whole numbers. None is negative. */
INLINE vec
rounded(vec x)
{
	return wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(x, SPLATF(.5f)));
}

/* The same roots of eight sums, as whole numbers */
INLINE vec
roots_of(vec a, vec b)
{
	return wasm_i16x8_narrow_i32x4(rounded(exact_roots(a)), rounded(exact_roots(b)));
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

/* From four times the blue and red of each group, and its green. In eighths of a level, with half a level to round */
INLINE Tints
tints_from(vec br, vec g, const Shades *s)
{
	const vec ga = wasm_v128_or(g, PAIR16(0, 4 * 255));
	return (Tints) { weigh_shades(br, ga, s->first, 14), weigh_shades(br, ga, s->second, 14) };
}

/* From eighths to whole levels */
INLINE Tints
in_levels(Tints t)
{
	return (Tints) { wasm_i32x4_shr(t.first, 3), wasm_i32x4_shr(t.second, 3) };
}

/* If two colors are farther than APART levels from each other, but about as far from gray, rounding could decide which one is
 * stronger. Then similar groups would get very different colors. */
enum { APART = 6 };
/* How much can be wrong in levels: nearly nothing for opaque pixels. Others only count by their opacity in 32 steps. */
#define DOUBT .02f
#define DOUBT_SEEN .375f

/* The squares of how far both colors of each group are from gray, and twice the square of how much can be wrong there */
typedef struct {
	vec plain, light, doubt;
} Strength;

/* The one of two colors with more color, so that is farther from gray, for each group. If both are as far, they are plain. They
 * come in eighths of a level, with half a level to round. `tied` also gets ones for groups where rounding could decide. */
INLINE Tints
stronger_of(Tints plain, Tints light, Strength s, vec *tied)
{
	const vec first = wasm_i32x4_sub(light.first, plain.first), second = wasm_i32x4_sub(light.second, plain.second);
	const vec apart = wasm_i32x4_gt(wasm_i32x4_add(wasm_i32x4_mul(first, first), wasm_i32x4_mul(second, second)), SPLAT32(64 * APART * APART));
	/* If |a| and |b| differ by d, their squares differ by d * (|a| + |b|), and (|a| + |b|)^2 is at most 2 * (a^2 + b^2). */
	const vec more = wasm_f32x4_sub(s.light, s.plain), both = wasm_f32x4_add(s.light, s.plain);
	*tied = wasm_v128_or(*tied, wasm_v128_and(apart, wasm_f32x4_le(wasm_f32x4_mul(more, more), wasm_f32x4_mul(both, s.doubt))));
	const vec wins = wasm_f32x4_lt(s.plain, s.light);
	return in_levels((Tints) { wasm_v128_bitselect(light.first, plain.first, wins), wasm_v128_bitselect(light.second, plain.second, wins) });
}

/* The square of how far a color is from gray, from its blue and red, for two groups in each vector, and its green */
INLINE vec
strength_of(vec br0, vec br1, vec g)
{
	const vec b = wasm_i32x4_shuffle(br0, br1, 0, 2, 4, 6), r = wasm_i32x4_shuffle(br0, br1, 1, 3, 5, 7);
	const vec blue_red = wasm_f32x4_add(wasm_f32x4_mul(b, SPLATF(.114f)), wasm_f32x4_mul(r, SPLATF(.299f)));
	const vec gray = wasm_f32x4_add(blue_red, wasm_f32x4_mul(g, SPLATF(.587f)));
	const vec u = wasm_f32x4_mul(wasm_f32x4_sub(b, gray), SPLATF(1 / 1.772f)), v = wasm_f32x4_mul(wasm_f32x4_sub(r, gray), SPLATF(1 / 1.402f));
	return wasm_f32x4_add(wasm_f32x4_mul(u, u), wasm_f32x4_mul(v, v));
}

/* The same for both colors, from eighths of a level, for pixels that can be transparent */
INLINE Strength
rough_strength(Tints plain, Tints light)
{
	const vec middle = SPLAT16(8 * 128 + 4);
	const vec a = wasm_i16x8_sub(wasm_v128_or(plain.first, wasm_i32x4_shl(plain.second, 16)), middle);
	const vec b = wasm_i16x8_sub(wasm_v128_or(light.first, wasm_i32x4_shl(light.second, 16)), middle);
	const vec far = wasm_f32x4_convert_i32x4(wasm_i32x4_dot_i16x8(a, a)), far_light = wasm_f32x4_convert_i32x4(wasm_i32x4_dot_i16x8(b, b));
	return (Strength) { far, far_light, SPLATF(2 * 64 * DOUBT_SEEN * DOUBT_SEEN) };
}

/* Those of four pixels in each of two rows from p, and of the same from q */
INLINE Tints
tints_of(const uint8_t *p, const uint8_t *q, int stride, vec *tied, const Shades *s)
{
	const vec even = SPLAT16(0xff), low = SPLAT32(0xff);
	vec br[2], g[2], br_light[2], g_light[2];
	for (int i = 0; i < 2; i++) {
		const vec a = wasm_v128_load(i ? q : p), b = wasm_v128_load((i ? q : p) + stride);
		const vec a_br = wasm_v128_and(a, even), b_br = wasm_v128_and(b, even);
		const vec a_g = wasm_v128_and(wasm_u32x4_shr(a, 8), low), b_g = wasm_v128_and(wasm_u32x4_shr(b, 8), low);
		br[i] = wasm_i16x8_add(a_br, b_br);
		g[i] = wasm_i16x8_add(a_g, b_g);
		br_light[i] = sum_squares(a_br, b_br);
		g_light[i] = sum_squares(a_g, b_g);
	}
	const vec all_br = add_neighbours(br[0], br[1]), all_g = add_neighbours(g[0], g[1]);
	const vec low_br = wasm_f32x4_convert_i32x4(wasm_i32x4_extend_low_i16x8(all_br)), high_br = wasm_f32x4_convert_i32x4(wasm_i32x4_extend_high_i16x8(all_br));
	const vec low_light = exact_roots(br_light[0]), high_light = exact_roots(br_light[1]);
	const vec light_g = exact_roots(wasm_i32x4_shuffle(g_light[0], g_light[1], 0, 2, 4, 6));
	/* All of these are four times the means. */
	const Strength strength = { strength_of(low_br, high_br, wasm_f32x4_convert_i32x4(all_g)), strength_of(low_light, high_light, light_g), SPLATF(2 * 16 * DOUBT * DOUBT) };
	const Tints light = tints_from(wasm_i16x8_narrow_i32x4(rounded(low_light), rounded(high_light)), rounded(light_g), s);
	return stronger_of(tints_from(all_br, all_g, s), light, strength, tied);
}

/* The mean of one channel, times 4, for groups of four numbers. The sums have each group twice. */
INLINE vec
four_times(vec sum, vec shares, vec more)
{
	const vec both = wasm_i32x4_add(sum, wasm_i32x4_shuffle(sum, sum, 1, 0, 3, 2));
	return wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(wasm_f32x4_div(wasm_f32x4_convert_i32x4(wasm_i32x4_shl(both, 2)), wasm_f32x4_convert_i32x4(shares)), more));
}

/* The same as tints_from() for two groups, each in two lanes, from four times their blue and red, and their green */
INLINE Tints
tints_of_two(vec blue_red, vec green, const Shades *s)
{
	return tints_from(zip_low16(blue_red, wasm_i64x2_shuffle(blue_red, blue_red, 1, 0)), wasm_u32x4_extend_low_u16x8(green), s);
}

/* The same as tints_of() for two groups of pixels that can be transparent, each in two lanes. Each pixel counts by its opacity in 32 steps.
 * `seen` gets ones for groups with a pixel that somebody sees, and the others get zero. */
INLINE Tints
seen_tints_of(vec a, vec b, vec *seen, vec *tied, const Shades *s)
{
	const vec low = SPLAT32(0xff), some = SPLAT32(7), zero = wasm_i32x4_splat(0), a_alpha = wasm_u32x4_shr(a, 24), b_alpha = wasm_u32x4_shr(b, 24);
	const vec a_share = wasm_u32x4_shr(wasm_i32x4_add(a_alpha, some), 3), b_share = wasm_u32x4_shr(wasm_i32x4_add(b_alpha, some), 3);
	const vec shares = wasm_i32x4_add(a_share, b_share), all = wasm_i32x4_add(shares, wasm_i32x4_shuffle(shares, shares, 1, 0, 3, 2));
	vec light[3], plain[3];
	for (int i = 0; i < 3; i++) {
		const vec x = wasm_v128_and(wasm_u32x4_shr(a, 8 * i), low), y = wasm_v128_and(wasm_u32x4_shr(b, 8 * i), low);
		const vec x_part = wasm_i32x4_mul(x, a_share), y_part = wasm_i32x4_mul(y, b_share);
		light[i] = four_times(wasm_i32x4_add(wasm_i32x4_mul(x, x_part), wasm_i32x4_mul(y, y_part)), all, SPLATF(0.f));
		plain[i] = four_times(wasm_i32x4_add(x_part, y_part), all, SPLATF(.5f));
	}
	*seen = wasm_i32x4_ne(all, zero);
	const Tints mean = tints_of_two(wasm_i16x8_narrow_i32x4(plain[0], plain[2]), wasm_i16x8_narrow_i32x4(plain[1], plain[1]), s);
	const Tints strong = tints_of_two(roots_of(light[0], light[2]), roots_of(light[1], light[1]), s);
	return stronger_of(mean, strong, rough_strength(mean, strong), tied);
}

/* The color of the 4 x 4 pixels from p on, where each one counts by its alpha, in all lanes: their mean, or the stronger color of
 * both means. Somebody has to see one of them. */
INLINE Tints
tints_around(const uint8_t *p, int stride, const uint8_t *alpha, int across, int stronger, const Shades *s)
{
	const vec low = SPLAT32(0xff), zero = wasm_i32x4_splat(0);
	vec light[3] = { zero, zero, zero }, plain[3] = { zero, zero, zero }, all = zero;
	for (int y = 0; y < 4; y++) {
		const vec pixels = wasm_v128_load(p + y * stride), part = wasm_u32x4_extend_low_u16x8(wasm_u16x8_extend_low_u8x16(wasm_v128_load32_zero(alpha + y * across)));
		all = wasm_i32x4_add(all, part);
		for (int i = 0; i < 3; i++) {
			const vec x = wasm_v128_and(wasm_u32x4_shr(pixels, 8 * i), low), product = wasm_i32x4_mul(x, part);
			plain[i] = wasm_i32x4_add(plain[i], product);
			light[i] = wasm_i32x4_add(light[i], wasm_i32x4_mul(x, product));
		}
	}
	all = wasm_i32x4_add(all, wasm_i32x4_shuffle(all, all, 2, 3, 0, 1));
	all = wasm_i32x4_add(all, wasm_i32x4_shuffle(all, all, 1, 0, 3, 2));
	for (int i = 0; i < 3; i++) {
		plain[i] = four_times(wasm_i32x4_add(plain[i], wasm_i32x4_shuffle(plain[i], plain[i], 2, 3, 0, 1)), all, SPLATF(.5f));
		light[i] = four_times(wasm_i32x4_add(light[i], wasm_i32x4_shuffle(light[i], light[i], 2, 3, 0, 1)), all, SPLATF(0.f));
	}
	const Tints mean = tints_of_two(wasm_i16x8_narrow_i32x4(plain[0], plain[2]), wasm_i16x8_narrow_i32x4(plain[1], plain[1]), s);
	vec tied = zero;
	const Tints strong = tints_of_two(roots_of(light[0], light[2]), roots_of(light[1], light[1]), s);
	return stronger ? stronger_of(mean, strong, rough_strength(mean, strong), &tied) : in_levels(mean);
}

/* Which groups of the 10 x 10 around a square of 16 x 16 pixels belong to the picture: the first and the last column and row.
 * The others have the color of the nearest one, as in a decoder. */
typedef struct {
	int left, right, top, bottom;
} Inside;
#define INSIDE(i) (object(i, sizeof(Inside)) && (i)->left >= 0 && (i)->left <= 1 && (i)->right >= 1 && (i)->right <= 9 && \
	(i)->top >= 0 && (i)->top <= 1 && (i)->bottom >= 1 && (i)->bottom <= 9)

/* The colors of these 10 x 10 groups, less 128 */
typedef struct {
	int16_t of[10][16] __attribute__((aligned(16)));
} Groups;

/* Give the groups outside of the picture the color of the nearest one. */
static void
repeat_groups(Groups *g, const Inside *in)
PROMISE(
	needs(object(g, sizeof(Groups)) && INSIDE(in))
	writes(*g)
)
{
	for (int y = 0; y < 10; y++)
	COUNTS(y, 10, *g)
		for (int x = 0; x < 10; x++)
		COUNTS(x, 10, *g)
		{
			const int row = y < in->top ? in->top : y > in->bottom ? in->bottom : y;
			const int column = x < in->left ? in->left : x > in->right ? in->right : x;
			g->of[y][x] = g->of[row][column];
		}
}

/* A row of eight groups of one color, less 128, with the ones to the left and to the right of each */
typedef struct {
	vec left, own, right;
} Neighbours;

/* From ten of them */
INLINE Neighbours
neighbours_of(const int16_t *row)
{
	return (Neighbours) { wasm_v128_load(row), wasm_v128_load(row + 1), wasm_v128_load(row + 2) };
}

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

/* The same if groups have weights, and the colors in the mixture are times these. `parts` has the mixture of the weights. Groups that nobody sees have none. */
INLINE vec
without_hidden(vec mixture, vec parts)
{
	const vec sixteen = SPLATF(16.f), low = wasm_f32x4_convert_i32x4(wasm_i32x4_extend_low_i16x8(mixture)), high = wasm_f32x4_convert_i32x4(wasm_i32x4_extend_high_i16x8(mixture));
	const vec a = wasm_f32x4_div(wasm_f32x4_mul(low, sixteen), wasm_f32x4_convert_i32x4(wasm_i32x4_extend_low_i16x8(parts)));
	const vec b = wasm_f32x4_div(wasm_f32x4_mul(high, sixteen), wasm_f32x4_convert_i32x4(wasm_i32x4_extend_high_i16x8(parts)));
	return wasm_i16x8_narrow_i32x4(wasm_i32x4_trunc_sat_f32x4(a), wasm_i32x4_trunc_sat_f32x4(b));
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

/* What a decoder shows for eight pixels with this brightness and these colors, which are less 128 and times 16: blue, green and red */
INLINE void
shown_with_colors(vec out[3], vec light, vec u, vec v)
{
	/* In eighths of a level. 9539 is 8 / 32 * 255 / 219 * 2^15, and the others are half of what libwebp adds for a level of these colors. */
	const vec gray = wasm_i16x8_add(wasm_i16x8_q15mulr_sat(wasm_i16x8_shl(wasm_i16x8_sub(light, SPLAT16(16)), 5), SPLAT16(9539)), SPLAT16(4));
	const vec more[3] = {
		wasm_i16x8_add(u, wasm_i16x8_q15mulr_sat(u, SPLAT16(282))),
		wasm_i16x8_add(wasm_i16x8_q15mulr_sat(u, SPLAT16(-6418)), wasm_i16x8_q15mulr_sat(v, SPLAT16(-13319))),
		wasm_i16x8_q15mulr_sat(v, SPLAT16(26149)),
	};
	for (int i = 0; i < 3; i++)
		out[i] = wasm_i16x8_max(SPLAT16(0), wasm_i16x8_min(SPLAT16(255), wasm_i16x8_shr(wasm_i16x8_add(gray, more[i]), 3)));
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

/* A row of 16 pixels. Numbers can be behind white and black. */
INLINE void
right_light_of_row(vec out[2], const uint8_t *p, const vec u[2], const vec v[2], const Shades *s)
PROMISE(needs(object(out, 2 * sizeof(vec)) && object(p, 64) && object(u, 2 * sizeof(vec)) && object(v, 2 * sizeof(vec)) && object(s, sizeof(Shades))) writes(out[0], out[1]))
{
	vec light[4];
	for (int i = 0; i < 4; i++) {
		const vec uv = i & 1 ? zip_high16(u[i / 2], v[i / 2]) : zip_low16(u[i / 2], v[i / 2]);
		light[i] = right_light(wasm_v128_load(p + 16 * i), uv, s);
	}
	out[0] = wasm_i16x8_narrow_i32x4(light[0], light[1]);
	out[1] = wasm_i16x8_narrow_i32x4(light[2], light[3]);
}

/* The same as bytes */
INLINE vec
right_row(const uint8_t *p, const vec u[2], const vec v[2], const Shades *s)
PROMISE(needs(object(p, 64) && object(u, 2 * sizeof(vec)) && object(v, 2 * sizeof(vec)) && object(s, sizeof(Shades))) writes())
{
	vec light[2];
	right_light_of_row(light, p, u, v, s);
	return wasm_u8x16_narrow_i16x8(light[0], light[1]);
}

/* The same for pixels that can be transparent. Those that nobody sees get zero, and the others at least 1. Translucent ones get
 * the brightness that is right in front of black. In front of white, it is a bit too bright, but nobody knows what is behind. */
INLINE vec
seen_row(const uint8_t *p, const vec u[2], const vec v[2], const Shades *s)
PROMISE(needs(object(p, 64) && object(u, 2 * sizeof(vec)) && object(v, 2 * sizeof(vec)) && object(s, sizeof(Shades))) writes())
{
	const vec opaque = SPLAT32(0xff000000), none = wasm_i32x4_splat(0);
	vec light[4], hidden[4];
	for (int i = 0; i < 4; i++) {
		const vec uv = i & 1 ? zip_high16(u[i / 2], v[i / 2]) : zip_low16(u[i / 2], v[i / 2]), pixels = wasm_v128_load(p + 16 * i);
		light[i] = right_light(wasm_v128_or(pixels, opaque), uv, s);
		hidden[i] = wasm_i32x4_eq(wasm_v128_and(pixels, opaque), none);
	}
	const vec row = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(light[0], light[1]), wasm_i16x8_narrow_i32x4(light[2], light[3]));
	const vec without = wasm_i8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(hidden[0], hidden[1]), wasm_i16x8_narrow_i32x4(hidden[2], hidden[3]));
	return wasm_v128_andnot(wasm_u8x16_max(row, wasm_i8x16_splat(1)), without);
}
