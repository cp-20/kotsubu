#include "jpeg-wide.h"
#include <stdio.h>
#include <jpeglib.h>
#include "simd.h"

/* The elements of wave u are cos((2 * x + 1) * u * pi / 16) / 2, or sqrt(1 / 8) for
 * u = 0. These are the first four. The others are a reflection of them, with the
 * opposite sign if u is odd. If there are only n samples, wave u begins like wave
 * u * 8 / n here. */
#define C1 0.49039264020161522456
#define C2 0.46193976625564337806
#define C3 0.41573480615127261854
#define C4 0.35355339059327376220
#define C5 0.27778511650980111237
#define C6 0.19134171618254488586
#define C7 0.09754516100806413392
#define ALL_WAVES { \
	{ C4, C4, C4, C4 }, { C1, C3, C5, C7 }, { C2, C6, -C6, -C2 }, { C3, -C7, -C1, -C5 }, \
	{ C4, -C4, -C4, C4 }, { C5, -C1, C7, C3 }, { C6, -C2, C2, -C6 }, { C7, -C5, C3, -C1 }, \
}
static const double WAVES[8][4] = ALL_WAVES;
static const _Alignas(16) float SHORT_WAVES[8][4] = ALL_WAVES;

/* ---- Usual squares ---- */

/* Lane i of v in all four lanes, times the first elements of wave u */
#define TIMES_WAVE(v, i, u) wasm_f32x4_mul(wasm_i32x4_shuffle(v, v, i, i, i, i), wasm_v128_load(SHORT_WAVES[u]))

/* 2, 4 or 8 levels or steps, and zeros */
INLINE vec
load(const void *p, int n)
{
	return n == 8 ? wasm_v128_load(p) : n == 4 ? wasm_v128_load64_zero(p) : wasm_v128_load32_zero(p);
}

/* A row of n samples. v has them plus 1/2 in the order of rows: the left ones from
 * the left to the middle, and the right ones from the right to the middle. */
INLINE void
store(uint16_t *out, vec left, vec right, int n, vec most)
{
	const vec v = wasm_u16x8_min(wasm_u16x8_narrow_i32x4(wasm_i32x4_trunc_sat_f32x4(left), wasm_i32x4_trunc_sat_f32x4(right)), most);
	if (n == 8)
		wasm_v128_store(out, wasm_i16x8_shuffle(v, v, 0, 1, 2, 3, 7, 6, 5, 4));
	else if (n == 4)
		wasm_v128_store64_lane(out, wasm_i16x8_shuffle(v, v, 0, 1, 5, 4, 0, 1, 5, 4), 0);
	else
		wasm_v128_store32_lane(out, wasm_i16x8_shuffle(v, v, 0, 4, 0, 4, 0, 4, 0, 4), 0);
}

/* With sums of 32 bits. A sample is the middle plus the products of a strength
 * and two waves for each level. None of them is rounded more than 13 times on its
 * way into the sum. So the error is below 13 * 2^-24 * C1 * C1 * 2^17 + 0.001, less
 * than 0.03, if all strengths together are at most 2^17. The strengths of a square
 * which comes from samples of 8 bits are at most 2^13 together, before they are
 * rounded to levels. Returns 0 without a result if there are more than that.
 * Proof: unwind usual_samples.0:9 usual_samples.1:9 usual_samples.2:5 */
STEP int
usual_samples(const int16_t *levels, const uint16_t *steps, int pitch, int n, int most, uint16_t *out)
PROMISE(
	needs(n > 1 && SQUARE(levels, steps, pitch, n, most, out))
	writes(whole(out))
)
{
	const int part = 8 / n;
	vec left[8], right[8], all = wasm_f32x4_const_splat(0);
	int used = 0;
	for (int v = 0; v < n; v++) {
		const vec l = load(levels + pitch * v, n);
		if (!wasm_v128_any_true(l))
			continue;
		used |= 1 << v;
		const vec s = load(steps + pitch * v, n);
		const vec a = wasm_f32x4_convert_i32x4(wasm_i32x4_mul(wasm_i32x4_extend_low_i16x8(l), wasm_u32x4_extend_low_u16x8(s)));
		all = wasm_f32x4_add(all, wasm_f32x4_abs(a));
		vec even = TIMES_WAVE(a, 0, 0), odd = TIMES_WAVE(a, 1, part);
		if (n > 2) {
			even = wasm_f32x4_add(even, TIMES_WAVE(a, 2, 2 * part));
			odd = wasm_f32x4_add(odd, TIMES_WAVE(a, 3, 3 * part));
		}
		if (n > 4) {
			const vec b = wasm_f32x4_convert_i32x4(wasm_i32x4_mul(wasm_i32x4_extend_high_i16x8(l), wasm_u32x4_extend_high_u16x8(s)));
			all = wasm_f32x4_add(all, wasm_f32x4_abs(b));
			even = wasm_f32x4_add(wasm_f32x4_add(even, TIMES_WAVE(b, 0, 4)), TIMES_WAVE(b, 2, 6));
			odd = wasm_f32x4_add(wasm_f32x4_add(odd, TIMES_WAVE(b, 1, 5)), TIMES_WAVE(b, 3, 7));
		}
		left[v] = wasm_f32x4_add(even, odd);
		right[v] = wasm_f32x4_sub(even, odd);
	}
	if (wasm_v128_any_true(wasm_f32x4_gt(all, wasm_f32x4_const_splat(1 << 15))))
		return 0;
	const vec middle = wasm_f32x4_splat((most + 1) / 2 + 0.5f), limit = wasm_i16x8_splat(most);
	for (int y = 0; y < n / 2; y++) {
		vec even[2] = { middle, middle }, odd[2] = { wasm_f32x4_const_splat(0), wasm_f32x4_const_splat(0) };
		for (int v = 0; v < n; v++)
			if (used >> v & 1) {
				const vec wave = wasm_v128_load32_splat(&SHORT_WAVES[v * part][y]);
				vec *const sums = v & 1 ? odd : even;
				sums[0] = wasm_f32x4_add(sums[0], wasm_f32x4_mul(left[v], wave));
				sums[1] = wasm_f32x4_add(sums[1], wasm_f32x4_mul(right[v], wave));
			}
		store(out + n * y, wasm_f32x4_add(even[0], odd[0]), wasm_f32x4_add(even[1], odd[1]), n, limit);
		store(out + n * (n - 1 - y), wasm_f32x4_sub(even[0], odd[0]), wasm_f32x4_sub(even[1], odd[1]), n, limit);
	}
	return 1;
}

/* ---- Any squares ---- */

static inline uint16_t
sample(double v, int most)
{
	v += (most + 1) / 2 + 0.5;
	return !(v > 0) ? 0 : v > most ? most : (int) v;
}

/* With sums of 64 bits, which are exact up to 2^-14 */
STEP void
exact_samples(const int16_t *levels, const uint16_t *steps, int pitch, int n, int most, uint16_t *out)
PROMISE(
	needs(n > 1 && SQUARE(levels, steps, pitch, n, most, out))
	writes(whole(out))
)
{
	const int part = 8 / n;
	/* The sums of the waves in each row of levels, from the left to the middle and
	 * from the right to the middle. There is always room for four samples. */
	double rows[8][2][4];
	for (int v = 0; v < n; v++)
	COUNTS(v, n, whole(rows))
	{
		double sums[2][4] = { 0 };
		for (int u = 0; u < n; u++)
		COUNTS(u, n, whole(sums))
			for (int x = 0; x < 4; x++)
			COUNTS(x, 4, whole(sums))
				sums[u & 1][x] += levels[pitch * v + u] * steps[pitch * v + u] * WAVES[u * part][x];
		for (int x = 0; x < 4; x++)
		COUNTS(x, 4, whole(rows))
		{
			rows[v][0][x] = sums[0][x] + sums[1][x];
			rows[v][1][x] = sums[0][x] - sums[1][x];
		}
	}
	/* The same from the top and from the bottom to the middle */
	for (int y = 0; y < n / 2; y++)
	COUNTS(y, n / 2, whole(out))
	{
		double sums[2][2][4] = { 0 };
		for (int v = 0; v < n; v++)
		COUNTS(v, n, whole(sums))
			for (int x = 0; x < 4; x++)
			COUNTS(x, 4, whole(sums))
			{
				sums[v & 1][0][x] += rows[v][0][x] * WAVES[v * part][y];
				sums[v & 1][1][x] += rows[v][1][x] * WAVES[v * part][y];
			}
		uint16_t *const top = out + n * y, *const bottom = out + n * (n - 1 - y);
		for (int x = 0; x < n / 2; x++)
		COUNTS(x, n / 2, whole(out))
		{
			top[x] = sample(sums[0][0][x] + sums[1][0][x], most);
			top[n - 1 - x] = sample(sums[0][1][x] + sums[1][1][x], most);
			bottom[x] = sample(sums[0][0][x] - sums[1][0][x], most);
			bottom[n - 1 - x] = sample(sums[0][1][x] - sums[1][1][x], most);
		}
	}
}

void
wide_samples(const int16_t *levels, const uint16_t *steps, int pitch, int n, int most, uint16_t *out)
{
	if (n == 1) {
		const int v = ((levels[0] * steps[0] + 4) >> 3) + (most + 1) / 2;
		*out = v < 0 ? 0 : v > most ? most : v;
	}
	else if (!usual_samples(levels, steps, pitch, n, most, out))
		exact_samples(levels, steps, pitch, n, most, out);
}

/* ---- Instead of the inverse transforms in libjpeg ----
 *
 * These also turn white into black if a square is far too bright. They call the
 * smallest number of samples per square a scaled size, and it's 1, 2, 4 or 8. */

/* What libjpeg gives them: a part of the picture, the levels of a square, and at
 * least n rows with room for n samples from `left` on */
#define SOME_ROWS(rows, n, size) (object(rows, sizeof(*(rows)) * 8) && object((rows)[0], size) && ((n) < 2 || object((rows)[1], size)) && \
	((n) < 4 || (object((rows)[2], size) && object((rows)[3], size))) && \
	((n) < 8 || (object((rows)[4], size) && object((rows)[5], size) && object((rows)[6], size) && object((rows)[7], size))))
#define FROM_LIBRARY(part, levels, rows, left) \
	(object(part, sizeof(*(part))) && ((part)->quant_table == NULL || object((part)->quant_table, sizeof(JQUANT_TBL))) && \
	((part)->DCT_scaled_size == 1 || (part)->DCT_scaled_size == 2 || (part)->DCT_scaled_size == 4 || (part)->DCT_scaled_size == 8) && \
	object(levels, sizeof(JCOEF) * DCTSIZE2) && (left) <= 1 << 17 && SOME_ROWS(rows, (part)->DCT_scaled_size, sizeof(**(rows)) * ((left) + 8)))
#define ITS_ROWS(rows, n) \
	whole((rows)[0]); (n) > 1: whole((rows)[1]); (n) > 2: whole((rows)[2]), whole((rows)[3]); \
	(n) > 4: whole((rows)[4]), whole((rows)[5]), whole((rows)[6]), whole((rows)[7])

/* A part without any data has no steps. */
static const UINT16 *
steps_of(const jpeg_component_info *part)
{
	static const UINT16 none[DCTSIZE2];
	return part->quant_table ? part->quant_table->quantval : none;
}

/* These two aren't static, so that the prover sees them. Constant sizes give fast
 * loops. */
#define COPY(n) for (int y = 0; y < n; y++) { \
	__typeof__(*rows) const row = rows[y] + left; \
	for (int x = 0; x < n; x++) row[x] = out[n * y + x]; \
}
#define COPY_ALL(n) if (n == 8) COPY(8) else if (n == 4) COPY(4) else if (n == 2) COPY(2) else COPY(1)

void
inverse_samples(j_decompress_ptr c, jpeg_component_info *part, JCOEFPTR levels, JSAMPARRAY rows, JDIMENSION left)
PROMISE(
	needs(FROM_LIBRARY(part, levels, rows, left))
	writes(ITS_ROWS(rows, part->DCT_scaled_size))
)
{
	uint16_t out[DCTSIZE2];
	const int n = part->DCT_scaled_size;
	(void) c;
	wide_samples(levels, steps_of(part), DCTSIZE, n, MAXJSAMPLE, out);
	COPY_ALL(n)
}

void
inverse_samples_12(j_decompress_ptr c, jpeg_component_info *part, JCOEFPTR levels, J12SAMPARRAY rows, JDIMENSION left)
PROMISE(
	needs(FROM_LIBRARY(part, levels, rows, left))
	writes(ITS_ROWS(rows, part->DCT_scaled_size))
)
{
	uint16_t out[DCTSIZE2];
	const int n = part->DCT_scaled_size;
	(void) c;
	wide_samples(levels, steps_of(part), DCTSIZE, n, MAXJ12SAMPLE, out);
	COPY_ALL(n)
}

/* Every function has to be here. Otherwise the linker takes them all from the
 * library, and finds two with the same name. */
#define TRANSFORM(size) \
	void jpeg_idct_##size(j_decompress_ptr, jpeg_component_info *, JCOEFPTR, JSAMPARRAY, JDIMENSION) __attribute__((alias("inverse_samples"))); \
	void jpeg12_idct_##size(j_decompress_ptr, jpeg_component_info *, JCOEFPTR, J12SAMPARRAY, JDIMENSION) __attribute__((alias("inverse_samples_12")))
TRANSFORM(islow); TRANSFORM(ifast); TRANSFORM(float);
TRANSFORM(1x1); TRANSFORM(2x2); TRANSFORM(3x3); TRANSFORM(4x4); TRANSFORM(5x5); TRANSFORM(6x6); TRANSFORM(7x7);
TRANSFORM(9x9); TRANSFORM(10x10); TRANSFORM(11x11); TRANSFORM(12x12); TRANSFORM(13x13); TRANSFORM(14x14); TRANSFORM(15x15); TRANSFORM(16x16);
