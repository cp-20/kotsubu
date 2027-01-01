#include "tiff-pixels.h"
#include <float.h>
#include <math.h>
#include <string.h>
#include "bytes.h"
#include "simd.h"

/* In promises: a loop that takes several pixels at a time */
#define STEPS(x, n, count, ...) LOOP(writes(x, __VA_ARGS__) keeps(x >= 0 && x < count + n) lessens(count + n - x))

/* ---- Tables ---- */

static void
start_gray(TiffPixels *p, const Tiff *t)
{
	for (int i = 0; i < 256; i++)
	COUNTS(i, 256, whole(p))
		p->palette[i] = 0xff000000 | (uint32_t) (t->inverted ? 255 - i : i) * 0x010101;
}

/* L* alone (section 23): from lightness to relative luminance, then to a neutral sRGB gray. */
static void
start_lightness(TiffPixels *p)
{
	for (int i = 0; i < 256; i++)
	COUNTS(i, 256, whole(p))
	{
		const double l = 100.0 * i / 255, root = (l + 16) / 116;
		const double y = l <= 8 ? l / 903.3 : root * root * root;
		const double v = y <= 0.0031308 ? 12.92 * y : 1.055 * pow(y, 1 / 2.4) - 0.055;
		const uint32_t gray = v > 0 ? v < 1 ? 255 * v + 0.5 : 255 : 0;
		p->palette[i] = 0xff000000 | gray * 0x010101;
	}
}

/* Red, green and blue, in that order. Even a very dark ColorMap has 16-bit intensities (section 8). */
static int
start_palette(TiffPixels *p, const Tiff *t)
PROMISE(
	needs(object(p, sizeof(TiffPixels)) && TIFF_FILE(t) && t->bits >= 1 && t->bits <= 8 && TIFF_VALUES(t, t->palette))
	writes(whole(p))
)
{
	const uint32_t count = 1u << t->bits;
	if (t->palette.count < 3 * count)
		return 422;
	for (int i = 0; i < 256; i++)
	COUNTS(i, 256, whole(p))
	{
		p->palette[i] = 0xff000000;
		p->map[0][i] = p->map[1][i] = p->map[2][i] = 0;
	}
	for (uint32_t i = 0; i < count; i++)
	COUNTS(i, count, whole(p))
		for (int k = 0; k < 3; k++)
		COUNTS(k, 3, whole(p))
		{
			const uint16_t v = tiff_integer(t, t->palette, k * count + i);
			p->palette[i] |= ((v + 128) / 257) << (16 - 8 * k);
			p->map[k][i] = v;
		}
	for (int i = 0; i < 48; i++)
	COUNTS(i, 48, whole(p))
		p->few[i] = p->palette[i % 16] >> i / 16 * 8;
	return 0;
}

static float
between(float v, float low, float high)
{
	return v > low ? v < high ? v : high : low;
}

/* The same for numbers from tags, which can be anything. */
static double
clipped(double v, double low, double high)
{
	return v > low ? v < high ? v : high : low;
}

/* 65536 times a number. The sum of three of them fits, whatever is in the tags. */
static int
fixed(double v)
{
	return (int) (clipped(v, -8192, 8192) * 65536);
}

/* The tag says which samples are black and white, or how far the colors reach. */
static double
stretched(int v, double black, double white, double range)
{
	return (v - black) * range / (white != black ? white - black : 1);
}

/* RGB has a pair of levels per component (section 20). Inks can share one pair,
 * with the level for no ink first (section 16). Packed samples have already been expanded, and
 * floating point has become 16 bits. */
static void
start_range(TiffPixels *p, const Tiff *t)
{
	const TiffValues range = t->black_white;
	const int ink = t->colors == TIFF_CMYK, channels = ink ? 4 : 3;
	const int unit = t->bits < 8 ? 255 / ((1 << t->bits) - 1) : t->real ? 65535 : 1;
	for (int k = 0; k < channels; k++)
	COUNTS(k, channels, whole(p))
	{
		const unsigned first = range.count >= 2u * channels ? 2 * k : 0;
		const double black = unit * tiff_real(t, range, first + ink), white = unit * tiff_real(t, range, first + !ink);
		p->range.black[k] = black;
		p->range.scale[k] = white != black ? 1 / (white - black) : 0;
	}
}

/* Can this be a level in a file? */
static int
usual(double v)
{
	return v > -1e9 && v < 1e9;
}

/* Section 21 of TIFF 6.0 */
static int
start_ycc(TiffPixels *p, const Tiff *t)
PROMISE(
	needs(object(p, sizeof(TiffPixels)) && TIFF_FILE(t) && TIFF_VALUES(t, t->luma) && TIFF_VALUES(t, t->black_white))
	writes(whole(p))
)
{
	float luma[3] = { 0.299f, 0.587f, 0.114f };
	double limits[6] = { 0, 255, 128, 255, 128, 255 };
	if (t->luma.count >= 3)
		for (int i = 0; i < 3; i++)
		COUNTS(i, 3, whole(luma))
			luma[i] = tiff_real(t, t->luma, i);
	if (t->black_white.count >= 6)
		for (int i = 0; i < 6; i++)
		COUNTS(i, 6, whole(limits))
			limits[i] = tiff_real(t, t->black_white, i);
	for (int i = 0; i < 6; i++)
	COUNTS(i, 6)
		if (!usual(limits[i]))
			return 415;
	if (luma[0] != luma[0] || luma[1] != luma[1] || luma[1] == 0 || luma[2] != luma[2])
		return 415;
	const float to_red = between(2 - 2 * luma[0], 0, 2), to_blue = between(2 - 2 * luma[2], 0, 2);
	/* Green divides by its weight. Unlike the other two factors these can exceed two. */
	const float green_r = luma[0] * to_red / luma[1], green_b = luma[2] * to_blue / luma[1];
	if (!(green_r >= -FLT_MAX && green_r <= FLT_MAX && green_b >= -FLT_MAX && green_b <= FLT_MAX))
		return 415;
	for (int i = 0; i < 256; i++)
	COUNTS(i, 256, whole(p))
	{
		const double cb = stretched(i, limits[2], limits[3], 127), cr = stretched(i, limits[4], limits[5], 127);
		p->brightness[i] = fixed(stretched(i, limits[0], limits[1], 255) + 0.5);
		p->red[i] = fixed(to_red * cr);
		p->blue[i] = fixed(to_blue * cb);
		p->green_r[i] = fixed(-green_r * cr);
		p->green_b[i] = fixed(-green_b * cb);
	}
	return 0;
}

/* Section 23 of TIFF 6.0. The white point is usually that of paper in the light of D50. */
static int
start_lab(TiffPixels *p, const Tiff *t)
PROMISE(
	needs(object(p, sizeof(TiffPixels)) && TIFF_FILE(t) && TIFF_VALUES(t, t->white))
	writes(whole(p))
)
{
	const float sum = 96.4250f + 100 + 82.4680f;
	float x = 96.4250f / sum, y = 100 / sum;
	if (t->white.count >= 2) {
		x = tiff_real(t, t->white, 0);
		y = tiff_real(t, t->white, 1);
	}
	if (!(x >= 0 && y > 0))
		return 415;
	p->white_x = x / y * 100;
	p->white_z = (1 - x - y) / y * 100;
	for (int i = 0; i <= LAST_LEVEL; i++)
	COUNTS(i, LAST_LEVEL + 1, whole(p))
	{
		const double level = 255 * pow(i / (double) LAST_LEVEL, 1 / 2.4) + 0.5;
		p->curve[i] = level > 0 ? level < 255 ? (int) level : 255 : 0;
	}
	return 0;
}

int
tiff_pixels_start(TiffPixels *p, const Tiff *t)
{
	int status = 0;
	if (t->colors == TIFF_GRAY)
		start_gray(p, t);
	else if (t->colors == TIFF_LIGHTNESS)
		start_lightness(p);
	else if (t->colors == TIFF_PALETTE)
		status = start_palette(p, t);
	else if (t->colors == TIFF_YCC)
		status = start_ycc(p, t);
	else if (t->colors == TIFF_LAB)
		status = start_lab(p, t);
	if (TIFF_RANGED(t))
		start_range(p, t);
	p->ranged = TIFF_RANGED(t);
	p->colors = t->colors == TIFF_LIGHTNESS ? TIFF_PALETTE : t->colors;
	p->inverted = t->inverted;
	p->step = t->planar ? tiff_used(t) : t->samples;
	p->alpha = t->alpha ? t->channels + (t->planar ? 0 : t->skip) : 0;
	p->associated = t->alpha == TIFF_ASSOCIATED;
	p->wide = TIFF_WIDE(t);
	/* Other samples than these three aren't proportional to light, and the colors of a palette have 16 bits. Where 0 is
	 * white, other programs agree that the light was multiplied, and not the darkness. */
	p->early = p->associated && (p->wide || (t->colors != TIFF_GRAY && t->colors != TIFF_RGB && t->colors != TIFF_YCC));
	p->across = t->across_y;
	p->down = t->down_y;
	p->lightness = t->colors == TIFF_LIGHTNESS;
	p->palette_scale = t->colors == TIFF_PALETTE ? 255 / ((1 << t->bits) - 1) : 1;
	return status;
}

/* ---- Single pixels ---- */

INLINE void
put_pixel(uint8_t *out, unsigned r, unsigned g, unsigned b)
{
	const uint32_t v = 0xff000000 | r << 16 | g << 8 | b;
	memcpy(out, &v, 4);
}

static double
light(const TiffPixels *p, int i, int v)
{
	return clipped((v - p->range.black[i]) * p->range.scale[i], 0, 1);
}

static void
ranged_pixel(const TiffPixels *p, uint8_t *out, int a, int b, int c, int k)
{
	const double white = p->colors == TIFF_CMYK ? 255 * light(p, 3, k) : 255;
	put_pixel(out, white * light(p, 0, a) + 0.5, white * light(p, 1, b) + 0.5, white * light(p, 2, c) + 0.5);
}

/* A level from 65536 times its value */
static uint8_t
clamped(uint32_t sum)
{
	const int32_t v = (int32_t) sum >> 16;
	return v < 0 ? 0 : v > 255 ? 255 : v;
}

INLINE void
ycc_pixel(const TiffPixels *p, uint8_t *out, int y, int cb, int cr)
{
	const uint32_t v = p->brightness[y];
	put_pixel(out, clamped(v + p->red[cr]), clamped(v + p->green_b[cb] + p->green_r[cr]), clamped(v + p->blue[cb]));
}

/* The inverse of the cube root in CIE 1976 L*a*b* */
static float
cubed(float white, float v)
{
	return v < 0.2069f ? white * (v - 0.13793f) / 7.787f : white * v * v * v;
}

/* The luminance of a screen from 0 to 100 has a level from 1 to 100. */
static uint8_t
screen_level(const TiffPixels *p, float v)
{
	const int i = (between(v, 1, 100) - 1) / (99.f / LAST_LEVEL);
	return p->curve[i < 0 ? 0 : i < LAST_LEVEL ? i : LAST_LEVEL];
}

/* L goes from 0 to 65535, and the others from -32768 to 32767. */
static void
lab_pixel(const TiffPixels *p, uint8_t *out, int l, int a, int b)
PROMISE(needs(object(p, sizeof(TiffPixels)) && object(out, 4)) writes(bytes(out, 4)))
{
	const float L = l * 100.f / 65535;
	float Y, root;
	if (L < 8.856f) {
		Y = L * 100 / 903.292f;
		root = 7.787f * (Y / 100) + 16 / 116.f;
	}
	else {
		root = (L + 16) / 116;
		Y = 100 * root * root * root;
	}
	const float X = cubed(p->white_x, a / 256.f / 500 + root), Z = cubed(p->white_z, root - b / 256.f / 200);
	put_pixel(out, screen_level(p, 3.2410f * X - 1.5374f * Y - 0.4986f * Z), screen_level(p, -0.9692f * X + 1.8760f * Y + 0.0416f * Z),
		screen_level(p, 0.0556f * X - 0.2040f * Y + 1.0570f * Z));
}

/* ---- Rows ---- */

static void
rgb_row(const TiffPixels *p, const uint8_t *in, uint8_t *out, int count)
PROMISE(needs(ROW(p, in, out, count) && p->step >= 3 && !p->wide) writes(whole(out)))
{
	const int step = p->step;
	few_samples(count, step);
	int x = 0;
	if (step == 3) {
		const vec order = KEPT8(2, 1, 0, -1, 5, 4, 3, -1, 8, 7, 6, -1, 11, 10, 9, -1), opaque = wasm_i32x4_splat(0xff000000);
		for (; x < count; x += 4)
		STEPS(x, 4, count, whole(out))
			wasm_v128_store(out + 4 * x, wasm_v128_or(wasm_i8x16_swizzle(wasm_v128_load(in + 3 * x), order), opaque));
		return;
	}
	if (step == 4) {
		const vec order = KEPT8(2, 1, 0, 3, 6, 5, 4, 7, 10, 9, 8, 11, 14, 13, 12, 15);
		const vec opaque = wasm_i32x4_splat(p->alpha ? 0 : 0xff000000);
		for (; x < count; x += 4)
		STEPS(x, 4, count, whole(out))
			wasm_v128_store(out + 4 * x, wasm_v128_or(wasm_i8x16_swizzle(wasm_v128_load(in + 4 * x), order), opaque));
		return;
	}
	for (; x < count; x++)
	COUNTS(x, count, whole(out))
	{
		const uint8_t *const s = in + line_start(x, count, step);
		put_pixel(out + 4 * x, s[0], s[1], s[2]);
		if (p->alpha)
			out[4 * x + 3] = s[p->alpha];
	}
}

/* Each sample is put into all colors. */
static void
gray_row(const TiffPixels *p, const uint8_t *in, uint8_t *out, int count)
PROMISE(needs(ROW(p, in, out, count) && p->step <= 2 && !p->wide) writes(whole(out)))
{
	few_samples(count, p->step);
	const vec opaque = wasm_i32x4_splat(p->alpha ? 0 : 0xff000000), inverted = wasm_i32x4_splat(p->inverted ? 0xffffff : 0);
	if (p->step == 1) {
		for (int x = 0; x < count; x += 16)
		STEPS(x, 16, count, whole(out))
		{
			const vec v = wasm_v128_load(in + x), low = zip_low8(v, v), high = zip_high8(v, v);
#define PUT(i, w) wasm_v128_store(out + 4 * x + (i), wasm_v128_or(wasm_v128_xor(w, inverted), opaque))
			PUT(0, zip_low16(low, low));
			PUT(16, zip_high16(low, low));
			PUT(32, zip_low16(high, high));
			PUT(48, zip_high16(high, high));
#undef PUT
		}
		return;
	}
	const vec order = KEPT8(0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 5, 6, 6, 6, 7);
	for (int x = 0; x < count; x += 4)
	STEPS(x, 4, count, whole(out))
		wasm_v128_store(out + 4 * x, wasm_v128_or(wasm_v128_xor(wasm_i8x16_swizzle(wasm_v128_load64_zero(in + 2 * x), order), inverted), opaque));
}

/* Up to 16 colors. The table has all blue values first, then the green and the red ones. */
static void
few_colors_row(const TiffPixels *p, const uint8_t *in, uint8_t *out, int count)
PROMISE(needs(ROW(p, in, out, count) && p->step == 1 && !p->wide) writes(whole(out)))
{
	few_samples(count, p->step);
	const vec blue = wasm_v128_load(p->few), green = wasm_v128_load(p->few + 16), red = wasm_v128_load(p->few + 32);
	const vec opaque = wasm_i8x16_splat(-1);
	for (int x = 0; x < count; x += 16)
	STEPS(x, 16, count, whole(out))
	{
		const vec v = wasm_v128_load(in + x), g = wasm_i8x16_swizzle(green, v);
		const vec b = wasm_i8x16_swizzle(blue, v), r = wasm_i8x16_swizzle(red, v);
		const vec bg = zip_low8(b, g), ra = zip_low8(r, opaque), bg2 = zip_high8(b, g), ra2 = zip_high8(r, opaque);
		wasm_v128_store(out + 4 * x, zip_low16(bg, ra));
		wasm_v128_store(out + 4 * x + 16, zip_high16(bg, ra));
		wasm_v128_store(out + 4 * x + 32, zip_low16(bg2, ra2));
		wasm_v128_store(out + 4 * x + 48, zip_high16(bg2, ra2));
	}
}

/* Gray and palettes with other samples */
static void
palette_row(const TiffPixels *p, const uint8_t *in, uint8_t *out, int count)
PROMISE(needs(ROW(p, in, out, count) && !p->wide) writes(whole(out)))
{
	const int step = p->step;
	for (int x = 0; x < count; x++)
	COUNTS(x, count, whole(out))
	{
		const uint8_t *const s = in + line_start(x, count, step);
		memcpy(out + 4 * x, p->palette + s[0], 4);
		if (p->alpha)
			out[4 * x + 3] = s[p->alpha] * p->palette_scale;
	}
}

/* The light which two inks leave, like in JPEG files */
static unsigned
left_light(unsigned a, unsigned b)
{
	return ((255 - a) * (255 - b) + 127) / 255;
}

/* Four inks, whose samples follow each other */
static void
cmyk_row(const uint8_t *in, uint8_t *out, int count)
PROMISE(
	needs(count >= 1 && count <= MOST_SOURCE && object(in, 4 * count + TIFF_SLACK) && object(out, 4 * (count + 16)))
	writes(whole(out))
)
{
	const vec order = KEPT8(2, 1, 0, -1, 6, 5, 4, -1, 10, 9, 8, -1, 14, 13, 12, -1);
	const vec black = KEPT8(3, 3, 3, 3, 7, 7, 7, 7, 11, 11, 11, 11, 15, 15, 15, 15);
	const vec half = SPLAT16(128), opaque = wasm_i32x4_splat(0xff000000);
	for (int x = 0; x < count; x += 4)
	STEPS(x, 4, count, whole(out))
	{
		const vec v = wasm_v128_not(wasm_v128_load(in + 4 * x));
		const vec inks = wasm_i8x16_swizzle(v, order), k = wasm_i8x16_swizzle(v, black);
		/* The nearest number to a / 255 */
		vec a = wasm_i16x8_add(wasm_u16x8_extmul_low_u8x16(inks, k), half);
		vec b = wasm_i16x8_add(wasm_u16x8_extmul_high_u8x16(inks, k), half);
		a = wasm_u16x8_shr(wasm_i16x8_add(a, wasm_u16x8_shr(a, 8)), 8);
		b = wasm_u16x8_shr(wasm_i16x8_add(b, wasm_u16x8_shr(b, 8)), 8);
		wasm_v128_store(out + 4 * x, wasm_v128_or(wasm_u8x16_narrow_i16x8(a, b), opaque));
	}
}

/* All three samples of YCbCr have eight bits. The tables already include the coding range. */
static void
ycc_row(const TiffPixels *p, const uint8_t *in, uint8_t *row, int count)
PROMISE(needs(ROW(p, in, row, count) && p->step >= 3 && !p->wide) writes(whole(row)))
{
	const int step = p->step, alpha = p->alpha;
	for (int x = 0; x < count; x++)
	COUNTS(x, count, whole(row))
	{
		const uint8_t *const s = in + line_start(x, count, step);
		ycc_pixel(p, row + 4 * x, s[0], s[1], s[2]);
		if (alpha)
			row[4 * x + 3] = s[alpha];
	}
}

static void
other_row(const TiffPixels *p, const uint8_t *in, uint8_t *row, int count)
PROMISE(needs(ROW(p, in, row, count) && p->step >= 3 && (p->colors != TIFF_CMYK || p->step >= 4)) writes(whole(row)))
{
	const int step = p->step;
	for (int x = 0; x < count; x++)
	COUNTS(x, count, whole(row))
	{
		uint8_t *const out = row + 4 * x;
		const size_t at = line_start(x, count, step);
		if (p->wide) {
			uint16_t v[4] = { 0 };
			memcpy(v, in + 2 * at, 6);
			if (p->colors == TIFF_CMYK)
				memcpy(v + 3, in + 2 * at + 6, 2);
			if (p->colors == TIFF_LAB)
				lab_pixel(p, out, v[0], (int16_t) v[1], (int16_t) v[2]);
			else if (p->ranged)
				ranged_pixel(p, out, v[0], v[1], v[2], v[3]);
			else {
				/* Round once, after both the colored ink and black have absorbed light. */
				const double left = (65535 - v[3]) * (255.0 / (65535.0 * 65535.0));
				put_pixel(out, left * (65535 - v[0]) + 0.5, left * (65535 - v[1]) + 0.5, left * (65535 - v[2]) + 0.5);
			}
			if (p->alpha) {
				uint16_t a;
				memcpy(&a, in + 2 * (at + p->alpha), 2);
				out[3] = (a + 128) / 257;
			}
			continue;
		}
		const uint8_t *const s = in + at;
		if (p->ranged)
			ranged_pixel(p, out, s[0], s[1], s[2], p->colors == TIFF_CMYK ? s[3] : 0);
		else if (p->colors == TIFF_CMYK)
			put_pixel(out, left_light(s[0], s[3]), left_light(s[1], s[3]), left_light(s[2], s[3]));
		else
			lab_pixel(p, out, s[0] * 257, (int8_t) s[1] * 256, (int8_t) s[2] * 256);
		if (p->alpha)
			out[3] = s[p->alpha];
	}
}

/* L* that was multiplied by the opacity */
static void
associated_lightness_row(const TiffPixels *p, const uint8_t *in, uint8_t *out, int count)
PROMISE(needs(ROW(p, in, out, count) && p->alpha && !p->wide) writes(whole(out)))
{
	const int step = p->step;
	for (int x = 0; x < count; x++)
	COUNTS(x, count, whole(out))
	{
		const uint8_t *const s = in + line_start(x, count, step);
		const unsigned v = s[0], a = s[p->alpha];
		memcpy(out + 4 * x, p->palette + (v < a ? (v * 255 + a / 2) / a : 255), 4);
		out[4 * x + 3] = a;
	}
}

/* Gray and RGB with 16 bits, or floating point, that were multiplied by the opacity */
static void
associated_light_row(const TiffPixels *p, const uint8_t *in, uint8_t *row, int count)
PROMISE(needs(ROW(p, in, row, count) && p->alpha && p->wide && (p->colors == TIFF_GRAY || p->colors == TIFF_RGB)) writes(whole(row)))
{
	const int step = p->step, apart = p->colors == TIFF_RGB;
	for (int x = 0; x < count; x++)
	COUNTS(x, count, whole(row))
	{
		const uint8_t *const s = in + 2 * line_start(x, count, step);
		uint8_t *const out = row + 4 * x;
		uint16_t a;
		memcpy(&a, s + 2 * p->alpha, 2);
		for (int k = 0; k < 3; k++)
		COUNTS(k, 3, whole(row))
		{
			uint16_t v;
			memcpy(&v, s + 2 * (apart * k), 2);
			const double level = p->ranged ? 65535 * light(p, k, v) : p->inverted ? 65535 - v : v;
			out[2 - k] = level < a ? 255 * level / a + 0.5 : 255;
		}
		out[3] = (a + 128) / 257;
	}
}

/* Colors of a palette that were multiplied by the opacity */
static void
associated_palette_row(const TiffPixels *p, const uint8_t *in, uint8_t *row, int count)
PROMISE(needs(ROW(p, in, row, count) && p->alpha && !p->wide) writes(whole(row)))
{
	const int step = p->step;
	for (int x = 0; x < count; x++)
	COUNTS(x, count, whole(row))
	{
		const uint8_t *const s = in + line_start(x, count, step);
		uint8_t *const out = row + 4 * x;
		out[3] = s[p->alpha] * p->palette_scale;
		const unsigned a = 257 * out[3];
		for (int k = 0; k < 3; k++)
		COUNTS(k, 3, whole(row))
		{
			const unsigned v = p->map[k][s[0]];
			out[2 - k] = v < a ? (v * 255 + a / 2) / a : 255;
		}
	}
}

/* Inks and L*a*b* whose samples v were multiplied by the opacity a. It uses all bits of both. */
static void
associated_pixel(const TiffPixels *p, uint8_t *out, const int v[4], int a)
PROMISE(
	needs(object(p, sizeof(TiffPixels)) && object(out, 4) && object(v, 4 * sizeof(int)) && a >= 1 && a <= (p->wide ? 65535 : 255))
	writes(bytes(out, 4))
)
{
	const double high = p->wide ? 65535 : 255;
	if (p->colors == TIFF_LAB) {
		const double light = p->wide ? 1 : 257, color = p->wide ? 1 : 256;
		lab_pixel(p, out, clipped(light * v[0] * high / a, 0, 65535), clipped(color * v[1] * high / a, INT16_MIN, INT16_MAX),
			clipped(color * v[2] * high / a, INT16_MIN, INT16_MAX));
		return;
	}
	double left[4];
	for (int i = 0; i < 4; i++)
	COUNTS(i, 4, whole(left))
	{
		const double ink = p->ranged ? high * (1 - light(p, i, v[i])) : v[i];
		left[i] = ink < a ? a - ink : 0;
	}
	/* Round once, after both the colored ink and black have absorbed light. */
	const double black = 255 * left[3], all = (double) a * a;
	put_pixel(out, black * left[0] / all + 0.5, black * left[1] / all + 0.5, black * left[2] / all + 0.5);
}

static void
associated_row(const TiffPixels *p, const uint8_t *in, uint8_t *row, int count)
PROMISE(needs(ROW(p, in, row, count) && p->alpha && p->step >= 4) writes(whole(row)))
{
	const int step = p->step, wide = p->wide, lab = p->colors == TIFF_LAB;
	for (int x = 0; x < count; x++)
	COUNTS(x, count, whole(row))
	{
		const size_t at = line_start(x, count, step);
		uint16_t v[4], a;
		if (wide) {
			memcpy(v, in + 2 * at, 8);
			memcpy(&a, in + 2 * (at + p->alpha), 2);
		} else {
			for (int i = 0; i < 4; i++)
			COUNTS(i, 4, whole(v))
				v[i] = in[at + i];
			a = in[at + p->alpha];
		}
		uint8_t *const out = row + 4 * x;
		const int red = !lab ? v[1] : wide ? (int16_t) v[1] : (int8_t) v[1], yellow = !lab ? v[2] : wide ? (int16_t) v[2] : (int8_t) v[2];
		if (a)
			associated_pixel(p, out, (const int[4]) { v[0], red, yellow, v[3] }, a);
		else
			put_pixel(out, 0, 0, 0);
		out[3] = wide ? (a + 128) / 257 : a;
	}
}

/* All of these are rare. They stay out of the function for the other rows, so that those don't get slower. */
STEP void
early_row(const TiffPixels *p, const uint8_t *in, uint8_t *row, int count)
PROMISE(needs(ROW(p, in, row, count) && p->early) writes(whole(row)))
{
	if (p->colors == TIFF_GRAY || p->colors == TIFF_RGB)
		associated_light_row(p, in, row, count);
	else if (p->colors != TIFF_PALETTE)
		associated_row(p, in, row, count);
	else if (p->lightness)
		associated_lightness_row(p, in, row, count);
	else
		associated_palette_row(p, in, row, count);
}

/* The colors of transparent pixels are multiplied by their alpha. Undo that. */
static void
separate_alpha(uint8_t *row, int count)
PROMISE(needs(count >= 1 && count <= MOST_SOURCE && object(row, 4 * count)) writes(whole(row)))
{
	for (int x = 0; x < count; x++)
	COUNTS(x, count, whole(row))
	{
		uint8_t *const c = row + 4 * x;
		const unsigned a = c[3];
		if (a == 255 || !a)
			continue;
		for (int k = 0; k < 3; k++)
		COUNTS(k, 3, whole(row))
			c[k] = c[k] >= a ? 255 : (c[k] * 255 + a / 2) / a;
	}
}

void
tiff_pixels(const TiffPixels *p, const uint8_t *samples, uint8_t *out, int count)
{
	if (p->early) {
		early_row(p, samples, out, count);
		return;
	}
	if (p->colors == TIFF_RGB && !p->ranged)
		rgb_row(p, samples, out, count);
	else if (p->colors == TIFF_GRAY && p->step <= 2)
		gray_row(p, samples, out, count);
	else if (p->colors == TIFF_PALETTE && p->step == 1 && p->palette_scale > 1)
		few_colors_row(p, samples, out, count);
	else if (p->colors == TIFF_GRAY || p->colors == TIFF_PALETTE)
		palette_row(p, samples, out, count);
	else if (p->colors == TIFF_YCC)
		ycc_row(p, samples, out, count);
	else if (p->colors == TIFF_CMYK && p->step == 4 && !p->ranged && !p->wide) {
		few_samples(count, 4);
		cmyk_row(samples, out, count);
	}
	else
		other_row(p, samples, out, count);
	if (p->associated)
		separate_alpha(out, count);
}

void
tiff_shared_pixels(const TiffPixels *p, const uint8_t *units, int k, uint8_t *out, int count)
{
	const int across = p->across, colors = across * p->down;
	for (int x = 0; x < count; x += across)
	LOOP(writes(x, whole(out)) keeps(x >= 0 && x < count + across && x % across == 0) lessens(count + across - x))
	{
		const uint8_t *const unit = units + x / across * (colors + 2);
		for (int i = 0; i < across; i++)
		COUNTS(i, across, whole(out))
			ycc_pixel(p, out + 4 * (x + i), unit[k * across + i], unit[colors], unit[colors + 1]);
	}
}
