/* Inverse transforms, section 7.13.3 of the specification: first all rows, and
 * then all columns.
 *
 * Usually lanes of 16 bits are enough. No number inside of a cosine or sine
 * transform is larger than 1.4143 times the sum of all inputs, and no result is
 * larger than this sum, not counting less than 1000 for all roundings. Without a
 * transform, numbers become up to 4 times larger. That's why coefficients have a
 * limit for these lanes, see `small` in coefficients.h. Others need 32 bits. */
#include <string.h>
#include "lanes.h"
#include "transforms.h"

/* ---- Lanes of 32 bits ---- */

/* Lanes of 32 bits have limits which depend on the depth of colors. The
 * products can only overflow for data that no encoder may write. */
#define NAME(x) wide_##x
#define LIMITS , vec low, vec high
#define WITHIN , low, high
#define PLUS(a, b) wasm_i32x4_max(wasm_i32x4_min(wasm_i32x4_add(a, b), high), low)
#define MINUS(a, b) wasm_i32x4_max(wasm_i32x4_min(wasm_i32x4_sub(a, b), high), low)
#define ROUND(x) wasm_i32x4_shr(wasm_i32x4_add(x, wasm_i32x4_const_splat(2048)), 12)
#define TIMES(a, c) wasm_i32x4_mul(a, wasm_i32x4_splat(c))
#define SCALE(a, c) ROUND(TIMES(a, c))
#define TURN(p, q, a, b, c, s) do { \
		const vec one_ = a, two_ = b; \
		p = ROUND(wasm_i32x4_sub(TIMES(one_, c), TIMES(two_, s))); \
		q = ROUND(wasm_i32x4_add(TIMES(one_, s), TIMES(two_, c))); \
	} while (0)

INLINE void
wide_sine4(vec *out, const vec *in, int step LIMITS)
{
	(void) low, (void) high;
	const vec a = in[0], b = TIMES(in[step], 3344), c = in[2 * step], d = in[3 * step];
	const vec first = wasm_i32x4_add(wasm_i32x4_add(TIMES(a, 1321), TIMES(c, 3803)), TIMES(d, 2482));
	const vec second = wasm_i32x4_sub(wasm_i32x4_sub(TIMES(a, 2482), TIMES(c, 1321)), TIMES(d, 3803));
	out[0] = ROUND(wasm_i32x4_add(first, b));
	out[1] = ROUND(wasm_i32x4_add(second, b));
	out[2] = SCALE(wasm_i32x4_add(wasm_i32x4_sub(a, c), d), 3344);
	out[3] = ROUND(wasm_i32x4_sub(wasm_i32x4_add(first, second), b));
}

#include "networks.h"

/* Without a transform, the numbers only become larger, like in the others. */
static void
wide_scale(vec *t, int step, int size)
{
	for (int i = 0; i < 4 << size; i++) {
		vec *const p = t + i * step;
		*p = size == 0 ? SCALE(*p, 5793) : size == 1 ? wasm_i32x4_shl(*p, 1) : size == 2 ? SCALE(*p, 11586) : wasm_i32x4_shl(*p, 2);
	}
}

enum { COSINE, SINE, FLIPPED, NOTHING };
static const uint8_t in_columns[16] = {
	COSINE, SINE, COSINE, SINE, FLIPPED, COSINE, FLIPPED, SINE, FLIPPED, NOTHING, COSINE, NOTHING, SINE, NOTHING, FLIPPED, NOTHING
};
static const uint8_t in_rows[16] = {
	COSINE, COSINE, SINE, SINE, COSINE, FLIPPED, FLIPPED, FLIPPED, SINE, NOTHING, NOTHING, COSINE, NOTHING, SINE, NOTHING, FLIPPED
};
/* How much smaller the numbers are after the rows, by both sizes */
static const uint8_t shifts[5][5] = { { 0, 0, 1 }, { 0, 1, 1, 2 }, { 1, 1, 2, 1, 2 }, { 0, 2, 1, 2, 1 }, { 0, 0, 2, 1, 2 } };

static void
wide_transform(vec *t, int step, int size, int how, int known LIMITS)
{
	if (how == NOTHING) {
		wide_scale(t, step, size);
	} else if (how == COSINE) {
		switch (size) {
		case 0: wide_dct4(t, step WITHIN); break;
		case 1: (known > 4 ? wide_dct8 : wide_dct8_4)(t, step WITHIN); break;
		case 2: (known > 8 ? wide_dct16 : wide_dct16_8)(t, step WITHIN); break;
		case 3: (known > 16 ? wide_dct32 : known > 8 ? wide_dct32_16 : wide_dct32_8)(t, step WITHIN); break;
		default: (known > 16 ? wide_dct64 : known > 8 ? wide_dct64_16 : wide_dct64_8)(t, step WITHIN); break;
		}
	} else {
		(!size ? wide_adst4 : size == 1 ? wide_adst8 : wide_adst16)(t, step WITHIN);
	}
}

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

/* Four by four numbers become rows. */
static void
swap_axes(vec *out, vec a, vec b, vec c, vec d)
{
	const vec p = zip_low32(a, b), q = zip_low32(c, d), r = zip_high32(a, b), s = zip_high32(c, d);
	out[0] = low_halves(p, q);
	out[1] = high_halves(p, q);
	out[2] = low_halves(r, s);
	out[3] = high_halves(r, s);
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

static void
walsh4(int *t, int step, int shift)
{
	int a = t[0] >> shift, c = t[step] >> shift, d = t[2 * step] >> shift, b = t[3 * step] >> shift;
	a += c;
	d -= b;
	const int e = (a - d) >> 1;
	b = e - b;
	c = e - c;
	t[0] = a - b;
	t[step] = b;
	t[2 * step] = c;
	t[3 * step] = d + c;
}

/* Blocks without any loss have a transform of their own. */
static void
add_exact(uint8_t *pixels, int stride, int32_t *values, int bits)
{
	for (int y = 0; y < 4; y++)
		walsh4(values + y, 4, 2);
	for (int x = 0; x < 4; x++)
		walsh4(values + 4 * x, 1, 0);
	for (int y = 0; y < 4; y++)
		add_row(pixels + y * stride, wasm_i32x4_make(values[y], values[4 + y], values[8 + y], values[12 + y]), bits);
}

/* The coefficients become a table, with one column after the other. */
static void
place_values(int32_t *out, int16_t *values, const uint32_t *items, int count)
{
	for (int i = 0; i < count; i++) {
		const int index = items[i] >> 20;
		out[index] = (int32_t) (items[i] << 12) >> 12;
		values[index] = 0;
	}
}

STEP void
add_wide(uint8_t *pixels, int stride, const int32_t *values, const Coefficients *c, int tw, int th, int bits)
{
	const int w = 4 << tw, h = 4 << th, stored = smaller(h, 32), step = stored / 4, shift = shifts[th][tw];
	const int columns = in_columns[c->kind], rows = in_rows[c->kind], bytes = 1 + (bits > 8);
	const int first = 1 << (bits + 7), second = 1 << (limit(bits + 6, 16, 18) - 1);
	const vec low = wasm_i32x4_splat(-second), high = wasm_i32x4_splat(second - 1), half = wasm_i32x4_splat(1 << shift >> 1);
	vec all[64 * 32 / 4];
	for (int x = 0; x < w * step; x++)
		all[x] = x < smaller(w, 32) * step ? wasm_v128_load(values + 4 * x) : wasm_i32x4_const_splat(0);
	for (int y = 0; y < c->rows; y += 4) {
		vec *const t = all + y / 4;
		if (tw - th == 1 || th - tw == 1)
			for (int x = 0; x < c->columns; x++)
				t[x * step] = SCALE(t[x * step], 2896);
		wide_transform(t, step, tw, rows, c->columns, wasm_i32x4_splat(-first), wasm_i32x4_splat(first - 1));
		for (int x = 0; x < w; x++) {
			const vec sum = wasm_i32x4_shr(wasm_i32x4_add(t[x * step], half), shift);
			t[x * step] = wasm_i32x4_max(wasm_i32x4_min(sum, high), low);
		}
	}
	const vec eight = wasm_i32x4_const_splat(8);
	for (int x = 0; x < w; x += 4) {
		vec t[64], *const from = all + (rows == FLIPPED ? w - 4 - x : x) * step;
		for (int y = 0; y < step; y++) {
			vec *const v = from + y;
			if (rows == FLIPPED)
				swap_axes(t + 4 * y, v[3 * step], v[2 * step], v[step], v[0]);
			else
				swap_axes(t + 4 * y, v[0], v[step], v[2 * step], v[3 * step]);
		}
		wide_transform(t, 1, th, columns, c->rows, low, high);
		for (int y = 0; y < h; y++)
			add_row(pixels + y * stride + x * bytes, wasm_i32x4_shr(wasm_i32x4_add(t[columns == FLIPPED ? h - 1 - y : y], eight), 4), bits);
	}
}

#undef NAME
#undef LIMITS
#undef WITHIN
#undef PLUS
#undef MINUS
#undef ROUND
#undef TIMES
#undef SCALE
#undef TURN

/* ---- Lanes of 16 bits ---- */

#define NAME(x) narrow_##x
#define LIMITS
#define WITHIN
#define PLUS(a, b) wasm_i16x8_add(a, b)
#define MINUS(a, b) wasm_i16x8_sub(a, b)
#define SCALE(a, c) wasm_i16x8_q15mulr_sat(a, SPLAT16((c) * 8))
#define TURN(p, q, a, b, c, s) do { \
		const vec one_ = a, two_ = b; \
		if ((c) == (s)) { \
			p = SCALE(wasm_i16x8_sub(one_, two_), c); \
			q = SCALE(wasm_i16x8_add(one_, two_), c); \
		} else { \
			const vec low_ = zip_low16(one_, two_), high_ = zip_high16(one_, two_); \
			p = add_products(low_, high_, PAIR16(c, -(s))); \
			q = add_products(low_, high_, PAIR16(s, c)); \
		} \
	} while (0)

/* Pairs times two factors in units of 1 / 4096 */
INLINE vec
add_products(vec low, vec high, vec factors)
{
	const vec half = SPLAT32(2048);
	return wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(low, factors), half), 12),
		wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(high, factors), half), 12));
}

INLINE vec
add_four_products(vec a, vec b, vec c, vec d, vec first, vec second)
{
	const vec half = SPLAT32(2048);
	const vec low = wasm_i32x4_add(wasm_i32x4_dot_i16x8(a, first), wasm_i32x4_dot_i16x8(c, second));
	const vec high = wasm_i32x4_add(wasm_i32x4_dot_i16x8(b, first), wasm_i32x4_dot_i16x8(d, second));
	return wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(wasm_i32x4_add(low, half), 12), wasm_i32x4_shr(wasm_i32x4_add(high, half), 12));
}

INLINE void
narrow_sine4(vec *out, const vec *in, int step)
{
	const vec a = in[0], b = in[step], c = in[2 * step], d = in[3 * step];
	const vec low = zip_low16(a, b), high = zip_high16(a, b), more_low = zip_low16(c, d), more_high = zip_high16(c, d);
	out[0] = add_four_products(low, high, more_low, more_high, PAIR16(1321, 3344), PAIR16(3803, 2482));
	out[1] = add_four_products(low, high, more_low, more_high, PAIR16(2482, 3344), PAIR16(-1321, -3803));
	out[2] = SCALE(wasm_i16x8_add(wasm_i16x8_sub(a, c), d), 3344);
	out[3] = add_four_products(low, high, more_low, more_high, PAIR16(3803, -3344), PAIR16(2482, -1321));
}

#include "networks.h"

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

/* Only the first `known` ones are there, and the others are 0. */
static void
narrow_transform(vec *t, int size, int how, int known)
{
	const int inputs = how != COSINE ? 4 << size : size == 0 ? 4 : known > 16 ? 32 : known > 8 ? 16 : known > 4 || size > 1 ? 8 : 4;
	for (int i = known; i < inputs; i++)
		t[i] = SPLAT8(0);
	if (how == NOTHING) {
		narrow_scale(t, size);
	} else if (how == COSINE) {
		switch (size) {
		case 0: narrow_dct4(t, 1); break;
		case 1: (known > 4 ? narrow_dct8 : narrow_dct8_4)(t, 1); break;
		case 2: (known > 8 ? narrow_dct16 : narrow_dct16_8)(t, 1); break;
		case 3: (known > 16 ? narrow_dct32 : known > 8 ? narrow_dct32_16 : narrow_dct32_8)(t, 1); break;
		default: (known > 16 ? narrow_dct64 : known > 8 ? narrow_dct64_16 : narrow_dct64_8)(t, 1); break;
		}
	} else {
		(!size ? narrow_adst4 : size == 1 ? narrow_adst8 : narrow_adst16)(t, 1);
	}
}

/* Reads up to 8 rows of the coefficients, and sets them to 0 again. */
static void
take_rows(vec *t, int16_t *values, int stored, int columns, int uneven)
{
	const vec zero = SPLAT8(0);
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
	for (int i = 0; i < 8; i++) {
		x[i] = i < w ? t[backwards ? w - 1 - i : i] : SPLAT8(0);
		if (shift)
			x[i] = wasm_i16x8_q15mulr_sat(x[i], factor);
	}
	turn_eight(x);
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
		vec t[64];
		take_rows(t, values + y, stored, c->columns, tw - th == 1 || th - tw == 1);
		narrow_transform(t, tw, rows, c->columns);
		for (int x = 0; x < w; x += 8)
			turn_rows(all[x / 8] + y, t + (rows == FLIPPED && w > 8 ? w - 8 - x : x), smaller(w, 8), rows == FLIPPED, shifts[th][tw]);
	}
	for (int x = 0; x < w; x += 8) {
		narrow_transform(all[x / 8], th, columns, c->rows);
		add_columns(pixels + x * bytes, stride, all[x / 8], w, h, columns == FLIPPED, bits);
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
	int32_t wide[32 * 32];
	memset(wide, 0, sizeof(wide));
	place_values(wide, values, items, c->count);
	if (lossless)
		add_exact(pixels, stride, wide, bits);
	else
		add_wide(pixels, stride, wide, c, tw, th, bits);
}
