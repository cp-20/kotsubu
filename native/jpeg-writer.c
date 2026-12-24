/* From pixels or planes to a JPEG file (ITU-T T.81). Each row of MCUs becomes
 * rows of samples, then levels, and then tokens for each scan. The best codes
 * for them are only known at the end of the picture, so the tokens wait until
 * then. They take much less room than the levels. */
#include "jpeg-writer.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include "simd.h"

enum { SIDE = 8, SQUARE = SIDE * SIDE, COMPONENTS = 3 };

/* V8 has a single instruction for each of these, and needs six or two for the
 * operations without "relaxed" in their names. The difference is that some
 * results depend on the CPU: those of -32768 * -32768 and of places from 16 to
 * 127. Neither occurs here. */
#define RELAXED __attribute__((target("relaxed-simd")))
/* a * b / 2^15, rounded to the nearest number */
#define times(a, b) wasm_i16x8_relaxed_q15mulr(a, b)
/* The bytes of a at these places, or 0 for negative ones */
#define pick(a, places) wasm_i8x16_relaxed_swizzle(a, places)

/* The blocks in a row of MCUs: brightness row by row, then both colors */
enum { MASKS = 3, LARGE = 124, CHUNK = 32 };
typedef struct {
	/* 64 for each block, in the order of the file. The first one, the mean, isn't
	 * among them. Of those which are LARGE or more, only the sign and the two
	 * lowest bits are right here. */
	int8_t *levels;
	uint64_t *masks[MASKS];        /* which levels are at least 1, 2 and 4 */
	int16_t *means;
	int16_t *large;                /* 64 exact levels, only for blocks with such a large one */
	int count;                     /* of blocks. Levels have room for CHUNK more. */
} Blocks;

/* Load a vector here, and not earlier. LLVM would load all constants and tables
 * at the start of a loop, and V8 would put them on the stack. */
INLINE vec
load_now(const void *p)
{
	typedef vec Unaligned __attribute__((aligned(1)));
	return *(const volatile Unaligned *) p;
}

/* Constants which are loaded where they are used */
#define NOW16(...) ({ static const int16_t t_[8] __attribute__((aligned(16))) = { __VA_ARGS__ }; load_now(t_); })
#define SAME16(x) NOW16(x, x, x, x, x, x, x, x)
#define NOW8(...) ({ static const int8_t t_[16] __attribute__((aligned(16))) = { __VA_ARGS__ }; load_now(t_); })
#define SAME8(x) NOW8(x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x)

INLINE int
smaller(int a, int b)
{
	return a < b ? a : b;
}

INLINE int
bit_length(unsigned n)
{
	return n ? 32 - __builtin_clz(n) : 0;
}

INLINE uint64_t
rotate_left(uint64_t x, uint64_t n)
{
	return x << (n & 63) | x >> (-n & 63);
}

INLINE uint64_t
rotate_right(uint64_t x, uint64_t n)
{
	return x >> (n & 63) | x << (-n & 63);
}

/* ---- From pixels to samples ----
 *
 * JFIF says what brightness and colors are. Samples are up to 0.52 from the
 * exact values, and the same pixels always become the same samples. Colors with
 * half the size are means of four pixels. */

/* Is the alpha of all pixels 255, if this is their bitwise and? */
INLINE int
all_opaque(vec all)
{
	return wasm_i32x4_all_true(wasm_i32x4_eq(wasm_v128_or(all, wasm_i32x4_const_splat(0xffffff)), wasm_i32x4_const_splat(-1)));
}

/* A row of 16 n pixels to samples. Returns whether all pixels were opaque.
 *
 * Numbers with 16 bits are times 2^7, and weights times 2^15. Brightness is
 * g + 0.299 (r - g) + 0.114 (b - g), and the colors follow from its difference
 * to b and r. The largest error of all 2^24 pixels is 0.5121. */
RELAXED STEP int
whole_row(const uint8_t *p, int n, uint8_t *y, uint8_t *cb, uint8_t *cr)
{
	const vec zero = SPLAT8(0), order = KEPT8(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
	vec all = wasm_i64x2_const_splat(-1);
	for (int i = 0; i < 16 * n; i += 16, p += 64) {
		const vec a = pick(wasm_v128_load(p), order), b = pick(wasm_v128_load(p + 16), order);
		const vec c = pick(wasm_v128_load(p + 32), order), d = pick(wasm_v128_load(p + 48), order);
		const vec low = zip_low32(a, b), high = zip_high32(a, b), next_low = zip_low32(c, d), next_high = zip_high32(c, d);
		all = wasm_v128_and(all, high_halves(high, next_high));
		vec b0 = low_halves(low, next_low), g0 = high_halves(low, next_low), r0 = low_halves(high, next_high);
		vec b1 = wasm_u16x8_shr(zip_high8(zero, b0), 1), g1 = wasm_u16x8_shr(zip_high8(zero, g0), 1), r1 = wasm_u16x8_shr(zip_high8(zero, r0), 1);
		b0 = wasm_u16x8_shr(zip_low8(zero, b0), 1);
		g0 = wasm_u16x8_shr(zip_low8(zero, g0), 1);
		r0 = wasm_u16x8_shr(zip_low8(zero, r0), 1);
		vec weight = SAME16(9798);
		vec y0 = wasm_i16x8_add(g0, times(wasm_i16x8_sub(r0, g0), weight)), y1 = wasm_i16x8_add(g1, times(wasm_i16x8_sub(r1, g1), weight));
		IN_ORDER(y0);
		IN_ORDER(y1);
		weight = SAME16(3735);
		y0 = wasm_i16x8_add(y0, times(wasm_i16x8_sub(b0, g0), weight));
		y1 = wasm_i16x8_add(y1, times(wasm_i16x8_sub(b1, g1), weight));
		IN_ORDER(y0);
		IN_ORDER(y1);
		/* 128.5 * 2^7 */
		const vec middle = SAME16(16448);
		weight = SAME16(18492);
		b0 = wasm_u16x8_shr(wasm_i16x8_add(times(wasm_i16x8_sub(b0, y0), weight), middle), 7);
		b1 = wasm_u16x8_shr(wasm_i16x8_add(times(wasm_i16x8_sub(b1, y1), weight), middle), 7);
		vec out = wasm_u8x16_narrow_i16x8(b0, b1);
		IN_ORDER(out);
		wasm_v128_store(cb + i, out);
		weight = SAME16(23372);
		r0 = wasm_u16x8_shr(wasm_i16x8_add(times(wasm_i16x8_sub(r0, y0), weight), middle), 7);
		r1 = wasm_u16x8_shr(wasm_i16x8_add(times(wasm_i16x8_sub(r1, y1), weight), middle), 7);
		out = wasm_u8x16_narrow_i16x8(r0, r1);
		IN_ORDER(out);
		wasm_v128_store(cr + i, out);
		const vec half = SAME16(64);
		y0 = wasm_u16x8_shr(wasm_i16x8_add(y0, half), 7);
		y1 = wasm_u16x8_shr(wasm_i16x8_add(y1, half), 7);
		out = wasm_u8x16_narrow_i16x8(y0, y1);
		IN_ORDER(out);
		wasm_v128_store(y + i, out);
	}
	return all_opaque(all);
}

/* Weights for blue and red, and for green and alpha, times 2^15. Those for
 * brightness have the sum 2^15, and those for a color 0. Opaque pixels have
 * alpha 255. Its weight rounds the sum, and for colors it also adds 128:
 * 255 * 16512 = 128.4961 * 2^15. */
#define TWO16(a, b) NOW16(a, b, a, b, a, b, a, b)
#define BRIGHT_EVEN TWO16(3735, 9798)
#define BRIGHT_ODD TWO16(19235, 64)
#define BLUE_EVEN TWO16(16384, -5529)
#define BLUE_ODD TWO16(-10855, 16512)
#define RED_EVEN TWO16(-2664, 16384)
#define RED_ODD TWO16(-13720, 16512)

/* The sum of the products with these weights for each pixel. The even bytes are
 * blue and red, and the odd ones green and alpha. */
#define WEIGHED(even, odd, even_weights, odd_weights, shift) \
	wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(even, even_weights), wasm_i32x4_dot_i16x8(odd, odd_weights)), shift)

/* The sums of two neighbours, for the lanes of 32 bits in two vectors */
INLINE vec
add_neighbours(vec a, vec b)
{
	return wasm_i16x8_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

/* The same for two rows, whose colors become one row with half the size */
STEP int
halved_rows(const uint8_t *p, size_t stride, int n, uint8_t *y, size_t y_stride, uint8_t *cb, uint8_t *cr)
{
	const vec low_bytes = SAME16(255), bright_even = BRIGHT_EVEN, bright_odd = BRIGHT_ODD;
	vec all = wasm_i32x4_const_splat(-1);
	for (int i = 0; i < 16 * n; i += 16, p += 64) {
		vec bright[2][2], blue[2], red[2];
#pragma clang loop unroll(full)
		for (int j = 0; j < 2; j++) {
			vec even[2], odd[2];
#pragma clang loop unroll(full)
			for (int k = 0; k < 2; k++) {
				vec v = wasm_v128_load(p + 32 * j + 16 * k);
				IN_ORDER(v);
				all = wasm_v128_and(all, v);
				IN_ORDER(all);
				even[k] = wasm_v128_and(v, low_bytes);
				odd[k] = wasm_u16x8_shr(v, 8);
				vec sum = WEIGHED(even[k], odd[k], bright_even, bright_odd, 15);
				IN_ORDER(sum);
				bright[0][j] = k ? wasm_i16x8_narrow_i32x4(bright[0][j], sum) : sum;
				IN_ORDER(bright[0][j]);
			}
#pragma clang loop unroll(full)
			for (int k = 0; k < 2; k++) {
				vec v = wasm_v128_load(p + stride + 32 * j + 16 * k);
				IN_ORDER(v);
				all = wasm_v128_and(all, v);
				IN_ORDER(all);
				const vec now_even = wasm_v128_and(v, low_bytes), now_odd = wasm_u16x8_shr(v, 8);
				even[k] = wasm_i16x8_add(even[k], now_even);
				odd[k] = wasm_i16x8_add(odd[k], now_odd);
				vec sum = WEIGHED(now_even, now_odd, bright_even, bright_odd, 15);
				IN_ORDER(sum);
				bright[1][j] = k ? wasm_i16x8_narrow_i32x4(bright[1][j], sum) : sum;
				IN_ORDER(bright[1][j]);
			}
			vec four_even = add_neighbours(even[0], even[1]), four_odd = add_neighbours(odd[0], odd[1]);
			IN_ORDER(four_even);
			IN_ORDER(four_odd);
			blue[j] = WEIGHED(four_even, four_odd, BLUE_EVEN, BLUE_ODD, 17);
			IN_ORDER(blue[j]);
			red[j] = WEIGHED(four_even, four_odd, RED_EVEN, RED_ODD, 17);
			IN_ORDER(red[j]);
		}
		wasm_v128_store(y + i, wasm_u8x16_narrow_i16x8(bright[0][0], bright[0][1]));
		wasm_v128_store(y + y_stride + i, wasm_u8x16_narrow_i16x8(bright[1][0], bright[1][1]));
		const vec both = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(blue[0], blue[1]), wasm_i16x8_narrow_i32x4(red[0], red[1]));
		wasm_v128_store64_lane(cb + i / 2, both, 0);
		wasm_v128_store64_lane(cr + i / 2, both, 1);
	}
	return all_opaque(all);
}

/* Put n pixels in front of white. The quotients are rounded to the nearest number. */
STEP void
put_on_white(uint8_t *p, int n)
{
	for (int i = 0; i < 4 * n; i += 4) {
		for (int j = 0; j < 3; j++)
			p[i + j] = 255 - ((255 - p[i + j]) * p[i + 3] + 127) / 255;
		p[i + 3] = 255;
	}
}

/* ---- From samples to levels ----
 *
 * The transform has 16 bits for each number. wasm_i16x8_q15mulr returns
 * products times 2^-15, rounded to the nearest number. Every value fits for
 * all samples from -128 to 127. The strengths of the 64 waves come out times
 * ACROSS and DOWN below, and the division by the steps takes care of these.
 * No strength is more than half a step + 0.2493 from its level, for any steps
 * and samples: test/jpeg-transform.mjs adds up all errors on the way.
 *
 * Constants are quotients of c(k) = cos(k * pi / 16), times 2^15. */
enum {
	TANGENT_3 = 21895,             /* c(5) / c(3) */
	TANGENT_1 = 6518,              /* c(7) / c(1) */
	TANGENT_2 = 13573,             /* c(6) / c(2) */
	RATIO = 27779,                 /* c(3) / c(1) */
	/* c(1), c(3), c(5) and c(7) / sqrt(8). They are 1.0521352 times as large,
	 * because all four are very close to a whole number then. */
	WAVE_1 = 11955, WAVE_3 = 10135, WAVE_5 = 6772, WAVE_7 = 2378,
};

static const double ACROSS[8] = { 32, 33.6683264, 24.4917396714, 33.6683264, 32, 33.6683264, 24.4917396714, 33.6683264 };
static const double DOWN[8] = { 1, 1.0195911582, 0.7653668647, 1.0814397330, 1, 1.0814397330, 0.7653668647, 1.0195911582 };

/* The place of each level in the result of the transform, in the order of the
 * file (T.81, figure A.6): 8 * wave across + wave down */
#define ORDER_0 0, 8, 1, 2, 9, 16, 24, 17, 10, 3, 4, 11, 18, 25, 32, 40
#define ORDER_1 33, 26, 19, 12, 5, 6, 13, 20, 27, 34, 41, 48, 56, 49, 42, 35
#define ORDER_2 28, 21, 14, 7, 15, 22, 29, 36, 43, 50, 57, 58, 51, 44, 37, 30
#define ORDER_3 23, 31, 38, 45, 52, 59, 60, 53, 46, 39, 47, 54, 61, 62, 55, 63
static const uint8_t PLACE[SQUARE] = { ORDER_0, ORDER_1, ORDER_2, ORDER_3 };

/* Division by the steps: level = (strength * factor >> 15) * shift >> 15, both rounded */
typedef struct {
	int16_t factor[SQUARE], shift[SQUARE];
} Division;

/* The steps are in rows, those of the division in the order of the transform. */
static void
prepare_division(Division *d, const uint8_t *steps)
{
	for (int i = 0; i < SQUARE; i++) {
		const double whole = ACROSS[i / 8] * DOWN[i % 8] * steps[i % 8 * 8 + i / 8];
		/* The largest factor that fits in 16 bits. The quotient is at least 24. */
		const int more = smaller(bit_length((unsigned) (32767.5 / 32768 * whole) | 1) - 1, 14);
		d->factor[i] = (int16_t) lrint(32768. * (1 << more) / whole);
		d->shift[i] = (int16_t) (32768 >> more);
	}
}

/* Eight waves down for all columns. Samples are from 0 to 255 here, and x[0]
 * loses their middle. */
RELAXED INLINE void
transform_down(vec *x)
{
	const vec s0 = wasm_i16x8_add(x[0], x[7]), s1 = wasm_i16x8_add(x[1], x[6]);
	const vec s2 = wasm_i16x8_add(x[2], x[5]), s3 = wasm_i16x8_add(x[3], x[4]);
	const vec d0 = wasm_i16x8_shl(wasm_i16x8_sub(x[0], x[7]), 5), d1 = wasm_i16x8_shl(wasm_i16x8_sub(x[1], x[6]), 5);
	const vec d2 = wasm_i16x8_shl(wasm_i16x8_sub(x[2], x[5]), 5), d3 = wasm_i16x8_shl(wasm_i16x8_sub(x[3], x[4]), 5);
	const vec a0 = wasm_i16x8_add(s0, s3), a1 = wasm_i16x8_add(s1, s2);
	const vec t0 = wasm_i16x8_shl(wasm_i16x8_sub(s0, s3), 4), t1 = wasm_i16x8_shl(wasm_i16x8_sub(s1, s2), 4);
	const vec half = SAME16(16384);
	x[0] = wasm_i16x8_sub(wasm_i16x8_shl(wasm_i16x8_add(a0, a1), 4), half);
	IN_ORDER(x[0]);
	x[4] = wasm_i16x8_shl(wasm_i16x8_sub(a0, a1), 4);
	IN_ORDER(x[4]);
	const vec tangent_2 = SAME16(TANGENT_2);
	x[2] = wasm_i16x8_add(t0, times(t1, tangent_2));
	IN_ORDER(x[2]);
	x[6] = wasm_i16x8_sub(times(t0, tangent_2), t1);
	IN_ORDER(x[6]);
	const vec tangent_3 = SAME16(TANGENT_3);
	vec a = wasm_i16x8_sub(d0, times(d3, tangent_3)), b = wasm_i16x8_add(d3, times(d0, tangent_3));
	IN_ORDER(a);
	IN_ORDER(b);
	const vec ratio = SAME16(RATIO);
	a = times(a, ratio);
	b = times(b, ratio);
	IN_ORDER(a);
	IN_ORDER(b);
	const vec tangent_1 = SAME16(TANGENT_1);
	vec e = wasm_i16x8_add(d2, times(d1, tangent_1)), f = wasm_i16x8_sub(d1, times(d2, tangent_1));
	IN_ORDER(e);
	IN_ORDER(f);
	const vec p = wasm_i16x8_add(a, e), r = wasm_i16x8_add(b, f);
	x[1] = times(wasm_i16x8_add(p, r), half);
	x[7] = times(wasm_i16x8_sub(p, r), half);
	IN_ORDER(x[1]);
	IN_ORDER(x[7]);
	const vec more = SAME16(24576);
	x[3] = times(wasm_i16x8_sub(a, e), more);
	x[5] = times(wasm_i16x8_sub(b, f), more);
	IN_ORDER(x[3]);
	IN_ORDER(x[5]);
}

/* A strength divided by its step */
#define DIVIDED(v, d, j) times(times(v, load_now((d)->factor + SIDE * (j))), load_now((d)->shift + SIDE * (j)))

/* The same across, after a transposition, and the division by the steps */
RELAXED INLINE void
transform_across(vec *x, const Division *d)
{
	const vec quarter = SAME16(8192);
	const vec s0 = times(wasm_i16x8_add(x[0], x[7]), quarter), s1 = times(wasm_i16x8_add(x[1], x[6]), quarter);
	const vec s2 = times(wasm_i16x8_add(x[2], x[5]), quarter), s3 = times(wasm_i16x8_add(x[3], x[4]), quarter);
	const vec d0 = wasm_i16x8_sub(x[0], x[7]), d1 = wasm_i16x8_sub(x[1], x[6]);
	const vec d2 = wasm_i16x8_sub(x[2], x[5]), d3 = wasm_i16x8_sub(x[3], x[4]);
	const vec a0 = wasm_i16x8_add(s0, s3), a1 = wasm_i16x8_add(s1, s2);
	const vec t0 = wasm_i16x8_sub(s0, s3), t1 = wasm_i16x8_sub(s1, s2);
	x[0] = DIVIDED(wasm_i16x8_add(a0, a1), d, 0);
	IN_ORDER(x[0]);
	x[4] = DIVIDED(wasm_i16x8_sub(a0, a1), d, 4);
	IN_ORDER(x[4]);
	const vec tangent_2 = SAME16(TANGENT_2);
	vec x2 = wasm_i16x8_add(t0, times(t1, tangent_2)), x6 = wasm_i16x8_sub(times(t0, tangent_2), t1);
	IN_ORDER(x2);
	IN_ORDER(x6);
	x[2] = DIVIDED(x2, d, 2);
	IN_ORDER(x[2]);
	x[6] = DIVIDED(x6, d, 6);
	IN_ORDER(x[6]);
	/* All products with a constant follow each other, so it's loaded only once. */
	vec x1, x3, x5, x7, wave = SAME16(WAVE_3);
	x1 = times(d1, wave);
	x3 = times(d0, wave);
	x5 = times(d3, wave);
	x7 = times(d2, wave);
	IN_ORDER(x7);
	wave = SAME16(WAVE_1);
	x1 = wasm_i16x8_add(x1, times(d0, wave));
	x3 = wasm_i16x8_sub(x3, times(d2, wave));
	x5 = wasm_i16x8_sub(x5, times(d1, wave));
	x7 = wasm_i16x8_sub(x7, times(d3, wave));
	IN_ORDER(x7);
	wave = SAME16(WAVE_5);
	x1 = wasm_i16x8_add(x1, times(d2, wave));
	x3 = wasm_i16x8_sub(x3, times(d3, wave));
	x5 = wasm_i16x8_add(x5, times(d0, wave));
	x7 = wasm_i16x8_sub(x7, times(d1, wave));
	IN_ORDER(x7);
	wave = SAME16(WAVE_7);
	x1 = wasm_i16x8_add(x1, times(d3, wave));
	x3 = wasm_i16x8_sub(x3, times(d1, wave));
	x5 = wasm_i16x8_add(x5, times(d2, wave));
	x7 = wasm_i16x8_add(x7, times(d0, wave));
	IN_ORDER(x7);
	x[1] = DIVIDED(x1, d, 1);
	IN_ORDER(x[1]);
	x[3] = DIVIDED(x3, d, 3);
	IN_ORDER(x[3]);
	x[5] = DIVIDED(x5, d, 5);
	IN_ORDER(x[5]);
	x[7] = DIVIDED(x7, d, 7);
	IN_ORDER(x[7]);
}

INLINE void
transpose(vec *v)
{
	vec a[8], b[8];
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++) {
		a[2 * i] = zip_low16(v[2 * i], v[2 * i + 1]);
		a[2 * i + 1] = zip_high16(v[2 * i], v[2 * i + 1]);
		IN_ORDER(a[2 * i]);
		IN_ORDER(a[2 * i + 1]);
	}
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++) {
		const int j = (i & 2) << 1 | (i & 1);
		b[2 * i] = zip_low32(a[j], a[j + 2]);
		b[2 * i + 1] = zip_high32(a[j], a[j + 2]);
		IN_ORDER(b[2 * i]);
		IN_ORDER(b[2 * i + 1]);
	}
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++) {
		v[2 * i] = low_halves(b[i], b[i + 4]);
		v[2 * i + 1] = high_halves(b[i], b[i + 4]);
		IN_ORDER(v[2 * i]);
		IN_ORDER(v[2 * i + 1]);
	}
}

/* The levels of a block with 16 bits: x[wave across][wave down] */
RELAXED INLINE void
levels_of(vec *x, const uint8_t *samples, size_t stride, const Division *d)
{
#pragma clang loop unroll(full)
	for (int j = 0; j < SIDE; j++)
		x[j] = wasm_u16x8_load8x8(samples + stride * j);
	transform_down(x);
	transpose(x);
	transform_across(x, d);
}

/* The levels which come from one of four vectors, with 16 places each. The first
 * level is the mean, and becomes 0. */
#define FROM(v, place) ((place) && (place) >> 4 == (v) ? (place) & 15 : -1)
#define PLACES(v, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p) NOW8( \
	FROM(v, a), FROM(v, b), FROM(v, c), FROM(v, d), FROM(v, e), FROM(v, f), FROM(v, g), FROM(v, h), \
	FROM(v, i), FROM(v, j), FROM(v, k), FROM(v, l), FROM(v, m), FROM(v, n), FROM(v, o), FROM(v, p))
#define ALL_PLACES(v, ...) PLACES(v, __VA_ARGS__)
#define PART(v, order) pick(by_place[v], ALL_PLACES(v, order))

/* Store a quarter of the levels, and note which ones are at least 1 and 2. */
#define STORE_PART(j, sorted) do { \
	vec part = sorted; \
	IN_ORDER(part); \
	wasm_v128_store(levels + 16 * (j), part); \
	part = wasm_i8x16_abs(part); \
	most = wasm_u8x16_max(most, part); \
	IN_ORDER(most); \
	one[(j) / 2] |= (uint32_t) wasm_i8x16_bitmask(wasm_i8x16_add(part, to_one)) << 16 * ((j) & 1); \
	two[(j) / 2] |= (uint32_t) wasm_i8x16_bitmask(wasm_i8x16_add(part, to_two)) << 16 * ((j) & 1); \
} while (0)

/* The levels of n blocks, at most 32. Returns a bit for each block with a large
 * one, that of the last block is the lowest. */
RELAXED STEP uint32_t
find_levels(const Blocks *b, int from, int n, const uint8_t *samples, size_t stride, const Division *d)
{
	int8_t *levels = b->levels + SQUARE * from;
	uint64_t *ones = b->masks[0] + from, *twos = b->masks[1] + from;
	int16_t *means = b->means + from;
	uint32_t large = 0;
	for (; n; n--, samples += SIDE, levels += SQUARE, ones++, twos++, means++) {
		vec x[SIDE], most = wasm_i64x2_const_splat(0);
		uint32_t one[2] = { 0 }, two[2] = { 0 };
		levels_of(x, samples, stride, d);
		wasm_v128_store16_lane(means, x[0], 0);
		vec by_place[4] = {
			wasm_i8x16_narrow_i16x8(x[0], x[1]), wasm_i8x16_narrow_i16x8(x[2], x[3]),
			wasm_i8x16_narrow_i16x8(x[4], x[5]), wasm_i8x16_narrow_i16x8(x[6], x[7]),
		};
		IN_ORDER(by_place[0]);
		IN_ORDER(by_place[1]);
		IN_ORDER(by_place[2]);
		IN_ORDER(by_place[3]);
		const vec to_one = SAME8(127), to_two = SAME8(126);
		STORE_PART(0, wasm_v128_or(wasm_v128_or(PART(0, ORDER_0), PART(1, ORDER_0)), PART(2, ORDER_0)));
		STORE_PART(1, wasm_v128_or(wasm_v128_or(PART(0, ORDER_1), PART(1, ORDER_1)), wasm_v128_or(PART(2, ORDER_1), PART(3, ORDER_1))));
		STORE_PART(2, wasm_v128_or(wasm_v128_or(PART(0, ORDER_2), PART(1, ORDER_2)), wasm_v128_or(PART(2, ORDER_2), PART(3, ORDER_2))));
		STORE_PART(3, wasm_v128_or(wasm_v128_or(PART(1, ORDER_3), PART(2, ORDER_3)), PART(3, ORDER_3)));
		*ones = one[0] | (uint64_t) one[1] << 32;
		*twos = two[0] | (uint64_t) two[1] << 32;
		const uint32_t found = wasm_i8x16_bitmask(wasm_i8x16_add(most, SAME8(128 - LARGE)));
		large = 2 * large + ((found + 0xffff) >> 16);
	}
	return large;
}

/* Levels with more than 7 bits lost some of them on their way to bytes. Find
 * them again. */
RELAXED STEP void
keep_large(const Blocks *b, int i, const uint8_t *samples, size_t stride, const Division *d)
{
	int8_t *const levels = b->levels + SQUARE * i;
	int16_t *const exact = b->large + SQUARE * i;
	vec x[SIDE];
	levels_of(x, samples, stride, d);
	for (int j = 0; j < SIDE; j++)
		wasm_v128_store(exact + SIDE * j, x[j]);
	for (int from = 0; from < SQUARE; from += 16) {
		const vec size = wasm_i8x16_abs(wasm_v128_load(levels + from));
		for (unsigned left = wasm_i8x16_bitmask(wasm_i8x16_add(size, SAME8(128 - LARGE))); left; left &= left - 1) {
			const int k = from + __builtin_ctz(left), level = exact[PLACE[k]], amount = LARGE | (abs(level) & 3);
			levels[k] = level < 0 ? -amount : amount;
		}
	}
}

/* A bit for each of 64 bytes which is at least 128 after this addition */
INLINE uint64_t
reach(const vec *v, vec more)
{
	const uint32_t low = wasm_i8x16_bitmask(wasm_i8x16_add(v[0], more)) | (uint32_t) wasm_i8x16_bitmask(wasm_i8x16_add(v[1], more)) << 16;
	const uint32_t high = wasm_i8x16_bitmask(wasm_i8x16_add(v[2], more)) | (uint32_t) wasm_i8x16_bitmask(wasm_i8x16_add(v[3], more)) << 16;
	return low | (uint64_t) high << 32;
}

/* Only the finest pictures have scans without the last two bits. */
STEP void
find_fourth(const Blocks *b, int from, int n)
{
	for (int i = from; i < from + n; i++) {
		vec size[4];
		for (int j = 0; j < 4; j++)
			size[j] = wasm_i8x16_abs(wasm_v128_load(b->levels + SQUARE * i + 16 * j));
		b->masks[2][i] = reach(size, SPLAT8(124));
	}
}

/* ---- Tokens ----
 *
 * A token is a kind and some plain bits, which go into the file as they are.
 * Most kinds stand for a symbol of T.81 and have a code in front of these bits.
 * How many of them there are depends only on the kind.
 *
 * Kinds are like the symbols: 16 * zeros in front + bits of the level. T.81
 * doesn't use some of these numbers, so they can mean other things here.
 * Colors have codes of their own in scans with all components, and their kinds
 * are larger by 16 or 256. */
enum {
	KINDS = 512,
	/* So many bits of a token are plain, in scans of means, of first bits, of last
	 * bits and of everything. Those for last bits have 32 bits, and all others 16.
	 * The kind is in the bits above them, and in the highest 9 bits of the former. */
	MEAN_PLAIN = 11, PLAIN = 8, MORE_PLAIN = 16, LESS_PLAIN = 7,
	MORE_KIND = 23,
	ZEROS = 0xf0,                  /* 16 zeros */
	RAW = 15,                      /* + 16 * (number of bits - 1): bits without a code */
	MEAN = 11,                     /* + 16 * bits of the change of a mean, in a scan with everything */
	/* Blocks which end here are 16 * bits of their number, without the first bit. */
	MOST_RUN = 0x7fff,
	SHORT_RUN = (2 << PLAIN) - 1,  /* the last one that fits in a token of 16 bits */
	/* In a scan of last bits, a new level is 16 * zeros + 1 + number of last bits
	 * after its sign, and one end with last bits is END + their number. */
	END = 256, MOST_LAST = 13,
};

/* What a kind means */
typedef struct {
	uint8_t code;                  /* 0 and 1 for means, 2 and 3 for the others, or NO_CODE */
	uint8_t symbol;
	uint8_t plain;                 /* bits after the code */
} Meaning;
enum { CODES = 4, NO_CODE = CODES };

/* ---- Scans ---- */

typedef struct {
	enum { MEANS, FIRST, LAST, EVERYTHING } type;
	int component;                 /* if it's only one */
	int from, to;                  /* the levels, in the order of the file */
	int low;                       /* this many last bits come later */
} Plan;

enum { MOST_SCANS = 9 };

typedef struct {
	const Plan *plan;
	uint32_t counts[KINDS];        /* of each kind of tokens */
	Output tokens;
	int before[COMPONENTS];        /* the last means */
	int run;                       /* blocks that ended without a token for it */
} Scan;

static Meaning
meaning_of(int kind, int type)
{
	const int set = kind >> 8, high = kind >> 4 & 15, low = kind & 15;
	const int plain = type == EVERYTHING ? LESS_PLAIN : type == LAST ? MORE_PLAIN : PLAIN;
	if (type == MEANS)
		return (Meaning) { high & 1, low, low };
	if (type == LAST && set)
		return (Meaning) { 2, 0, low };
	if (low == RAW)
		return (Meaning) { NO_CODE, 0, smaller(high + 1, plain) };
	if (type == EVERYTHING && low == MEAN)
		return (Meaning) { set, high, smaller(high, plain) };
	if (!low)
		return (Meaning) { 2 + set, high << 4, type == EVERYTHING || high == 15 ? 0 : smaller(high, plain) };
	return (Meaning) { 2 + set, high << 4 | (type == LAST ? 1 : low), smaller(low, plain) };
}

INLINE int
token_size(int type)
{
	return type == LAST ? sizeof(uint32_t) : sizeof(uint16_t);
}

/* How many of these n tokens there are of each kind */
INLINE void
count(uint32_t *counts, const uint16_t *t, int n, int plain)
{
	for (; n >= 4; n -= 4, t += 4) {
		uint64_t four;
		memcpy(&four, t, 8);
		IN_ORDER(four);
		const uint32_t a = (uint32_t) four, b = four >> 32;
		counts[(a & 0xffff) >> plain]++;
		counts[a >> 16 >> plain]++;
		counts[(b & 0xffff) >> plain]++;
		counts[b >> 16 >> plain]++;
	}
	for (; n; n--)
		counts[*t++ >> plain]++;
}

STEP void
count_means(uint32_t *counts, const uint16_t *t, int n)
{
	count(counts, t, n, MEAN_PLAIN);
}

STEP void
count_tokens(uint32_t *counts, const uint16_t *t, int n)
{
	count(counts, t, n, PLAIN);
}

STEP void
count_everything(uint32_t *counts, const uint16_t *t, int n)
{
	count(counts, t, n, LESS_PLAIN);
}

STEP void
count_last(uint32_t *counts, const uint32_t *t, int n)
{
	for (; n >= 2; n -= 2, t += 2) {
		uint64_t two;
		memcpy(&two, t, 8);
		IN_ORDER(two);
		counts[(uint32_t) two >> MORE_KIND]++;
		counts[two >> (32 + MORE_KIND)]++;
	}
	if (n)
		counts[*t >> MORE_KIND]++;
}

/* Append a token with n plain bits, and another one for those which don't fit. */
INLINE uint16_t *
put(uint16_t *t, unsigned kind, unsigned bits, int n, int plain)
{
	const int rest = n > plain ? n - plain : 0;
	*t++ = (uint16_t) (kind << plain | bits >> rest);
	if (rest)
		*t++ = (uint16_t) ((RAW | (rest - 1) << 4) << plain | (bits & ((1 << rest) - 1)));
	return t;
}

/* The same with the size of a level, which goes to bit `at` of the kind.
 * Negative levels are written as one less (T.81, F.1.2.1). */
INLINE uint16_t *
put_level(uint16_t *t, unsigned kind, int at, int level, int plain)
{
	const int size = bit_length(abs(level));
	return put(t, kind + (size << at), (level - (level < 0)) & ((1 << size) - 1), size, plain);
}

/* Blocks which end here (T.81, G.1.2.2) */
INLINE uint16_t *
put_run(uint16_t *t, int run)
{
	const int size = bit_length(run) - 1;
	return put(t, size << 4, run - (1 << size), size, PLAIN);
}

/* The same as a token of 32 bits */
INLINE uint32_t
run_token(int run)
{
	const int size = bit_length(run) - 1;
	return (uint32_t) size << (4 + MORE_KIND) | (run - (1 << size));
}

/* The tokens for a scan with everything of all levels which aren't large, and 0
 * for these. There are no zeros in front of them. The number of an entry is the
 * level modulo 256. */
#define LEVEL_SIZE(n) ((n) < 2 ? 1 : (n) < 4 ? 2 : (n) < 8 ? 3 : (n) < 16 ? 4 : (n) < 32 ? 5 : (n) < 64 ? 6 : 7)
#define LEVEL_TOKEN(n) (LEVEL_SIZE(n) << LESS_PLAIN | (n))
#define LEVEL(i) ((i) < LARGE ? LEVEL_TOKEN(i) : (i) <= 256 - LARGE ? 0 : LEVEL_TOKEN(256 - (i)) ^ ((1 << LEVEL_SIZE(256 - (i))) - 1))
#define LEVELS4(i) LEVEL(i), LEVEL((i) + 1), LEVEL((i) + 2), LEVEL((i) + 3)
#define LEVELS16(i) LEVELS4(i), LEVELS4((i) + 4), LEVELS4((i) + 8), LEVELS4((i) + 12)
#define LEVELS64(i) LEVELS16(i), LEVELS16((i) + 16), LEVELS16((i) + 32), LEVELS16((i) + 48)
static const uint16_t LEVEL_TOKENS[256] = { LEVELS64(0), LEVELS64(64), LEVELS64(128), LEVELS64(192) };

/* A level with more than 15 zeros in front of it, or with more bits */
STEP uint16_t *
put_rare_level(uint16_t *t, const Blocks *b, int at, int zeros, int set)
{
	for (; zeros > 15; zeros -= 16)
		t = put(t, set | ZEROS, 0, 0, LESS_PLAIN);
	const int level = b->levels[at];
	return put_level(t, set | zeros << 4, 0, abs(level) < LARGE ? level : b->large[at / SQUARE * SQUARE + PLACE[at % SQUARE]], LESS_PLAIN);
}

/* The levels of a block for a scan with everything */
INLINE uint16_t *
put_levels(uint16_t *t, const Blocks *b, int block, int set)
{
	uint64_t mask = b->masks[0][block] & ~(uint64_t) 1;
	const int8_t *const levels = b->levels + SQUARE * block;
	int place = 1;
	for (;;) {
		for (; mask; mask &= mask - 1) {
			const int k = __builtin_ctzll(mask), zeros = k - place, token = LEVEL_TOKENS[(uint8_t) levels[k]];
			if (zeros > 15 || !token)
				break;
			*t++ = token + (zeros << (4 + LESS_PLAIN)) + (set << LESS_PLAIN);
			place = k + 1;
		}
		if (!mask)
			break;
		/* With this call inside of the loop above, V8 would keep all values on the stack. */
		const int k = __builtin_ctzll(mask);
		t = put_rare_level(t, b, SQUARE * block + k, k - place, set);
		place = k + 1;
		mask &= mask - 1;
	}
	return place < SQUARE ? put(t, set, 0, 0, LESS_PLAIN) : t;
}

/* ---- Lists ----
 *
 * Progressive scans with one component are made with vectors, for up to 32
 * blocks at once. First, the levels go to a list without the zeros between
 * them. A block with levels has an entry in front of them, for the end of the
 * blocks before it. Then each entry becomes one token. Odd entries which
 * need none or several get them in the end. */

enum {
	GROUPS = CHUNK * SIDE, ENTRIES = CHUNK * SQUARE, FRONT = 16,
	/* Each place of a block has at most two tokens of 16 bits or one of 32 bits.
	 * There are few others, like those for means and runs. An odd entry can have
	 * AT_MOST tokens, if all of the others have last bits. */
	AT_MOST = 140, TOKENS = ENTRIES + 64 + 2 * AT_MOST,
};
typedef struct {
	int count;
	/* That of entry i is place[FRONT + i]. They are counted from the first block
	 * on, without those which aren't in this scan, modulo 256. An end has the
	 * place in front of the first level of its block. */
	uint8_t place[FRONT + ENTRIES + 16];
	int8_t level[ENTRIES + 16];    /* anything for ends which are_ends() finds by their place */
	/* With last bits, only ends and new levels have tokens. For these: the place +
	 * 256 * the number of the entry, modulo 2^16 */
	int own_count;
	uint16_t own[FRONT + ENTRIES + 16];
	uint16_t last_bits[ENTRIES + 16];  /* see list_own() */
	uint16_t is_own[CHUNK * 4];    /* a bit for each entry */
	uint16_t string[CHUNK * 4 + 1];  /* the last bits of all entries, 16 in each number, from the highest bit on */
	/* Ends of no block, or of more than one: 2^16 * blocks + number of the token */
	uint32_t ends[CHUNK];
	int end_count;
	uint64_t mask[CHUNK + 1], own_mask[CHUNK + 1];  /* the entries for each block */
	uint8_t group[GROUPS + 8];     /* the numbers of all groups of 8 places with entries */
	uint32_t tokens[ENTRIES + 160];
	uint8_t odd[ENTRIES / 8 + 8];  /* a bit for each token */
} List;

/* The places of the ones in a byte */
#define IS_ONE(b, n, j) (((b) >> (j) & 1) && __builtin_popcount((b) & ((1 << (j)) - 1)) == (n))
#define ONE(b, n) (IS_ONE(b, n, 0) ? 0 : IS_ONE(b, n, 1) ? 1 : IS_ONE(b, n, 2) ? 2 : IS_ONE(b, n, 3) ? 3 : \
	IS_ONE(b, n, 4) ? 4 : IS_ONE(b, n, 5) ? 5 : IS_ONE(b, n, 6) ? 6 : 7)
#define ONES(b) { ONE(b, 0), ONE(b, 1), ONE(b, 2), ONE(b, 3), ONE(b, 4), ONE(b, 5), ONE(b, 6), ONE(b, 7) }
#define ONES4(b) ONES(b), ONES((b) + 1), ONES((b) + 2), ONES((b) + 3)
#define ONES16(b) ONES4(b), ONES4((b) + 4), ONES4((b) + 8), ONES4((b) + 12)
#define ONES64(b) ONES16(b), ONES16((b) + 16), ONES16((b) + 32), ONES16((b) + 48)
static const uint8_t ORDERS[256][8] = { ONES64(0), ONES64(64), ONES64(128), ONES64(192) };

/* Append the numbers of the ones in a byte, plus these eight. */
INLINE uint8_t *
add_ones(uint8_t *to, unsigned byte, uint64_t more)
{
	uint64_t order;
	memcpy(&order, ORDERS[byte], 8);
	order += more;
	memcpy(to, &order, 8);
	return to + __builtin_popcount(byte);
}

/* Which blocks have levels with tokens, and which ones end with such a level */
typedef struct {
	uint32_t some, full;
} Kinds;

/* Find the groups of 8 places which have levels in this band, and add the
 * place for an end to all blocks where it's needed. Levels in `others` don't
 * have a token. Returns the number of groups. */
STEP int
find_groups(List *l, const uint64_t *masks, const uint64_t *others, int n, uint64_t band, uint64_t front, Kinds *kinds)
{
	const vec bands = wasm_i64x2_splat((int64_t) band), fronts = wasm_i64x2_splat((int64_t) front), zero = wasm_i64x2_const_splat(0);
	uint8_t *group = l->group;
	uint32_t none = 0, full = 0;
	uint64_t numbers = 0;
#pragma clang loop vectorize(disable) unroll(disable)
	for (int i = 0; i < n; i += 2) {
		vec v = wasm_v128_and(wasm_v128_load(masks + i), bands), own = wasm_v128_andnot(v, wasm_v128_load(others + i));
		const vec empty = wasm_i64x2_eq(own, zero), end = wasm_v128_andnot(fronts, empty);
		none |= (uint32_t) wasm_i64x2_bitmask(empty) << i;
		full |= (uint32_t) wasm_i64x2_bitmask(own) << i;
		v = wasm_v128_or(v, end);
		wasm_v128_store(l->mask + i, v);
		wasm_v128_store(l->own_mask + i, wasm_v128_or(own, end));
		const uint32_t used = ~wasm_i8x16_bitmask(wasm_i8x16_eq(v, zero));
		group = add_ones(group, used & 255, numbers);
		if (i + 1 < n)
			group = add_ones(group, used >> 8 & 255, numbers + 0x0808080808080808);
		numbers += 0x1010101010101010;
	}
	const uint32_t all = (uint32_t) (((uint64_t) 1 << n) - 1);
	*kinds = (Kinds) { ~none & all, full & all };
	return (int) (group - l->group);
}

/* Put the levels of these groups on the list. */
RELAXED STEP void
list_groups(List *l, const int8_t *levels, int groups)
{
	const uint8_t *const mask = (const uint8_t *) l->mask;
	uint8_t *place = l->place + FRONT;
	int8_t *level = l->level;
#pragma clang loop unroll(disable)
	for (int i = 0; i < groups; i++) {
		const int number = l->group[i];
		const unsigned some = mask[number];
		const vec order = wasm_v128_load64_zero(ORDERS[some]);
		wasm_v128_store64_lane(level, pick(wasm_v128_load64_zero(levels + 8 * number), order), 0);
		wasm_v128_store64_lane(place, wasm_i8x16_add(order, wasm_i8x16_splat((int8_t) (8 * number))), 0);
		const int more = __builtin_popcount(some);
		level += more;
		place += more;
	}
	l->count = (int) (level - l->level);
}

/* Note the ends of no block, which don't need a token, and those of several
 * ones. `run` blocks ended before the first of these. */
STEP void
note_ends(List *l, Kinds k, int run)
{
	const int first = __builtin_ctz(k.some);
	int number = 0, block = first;
	l->ends[0] = (uint32_t) (run + first) << 16;
	l->end_count = run + first != 1;
	/* The block before these has no level, or the last one. */
	for (uint32_t left = k.some & (k.some - 1) & ~((k.some & ~k.full) << 1); left; left &= left - 1) {
		const int i = __builtin_ctz(left), before = 31 - __builtin_clz(k.some & (((uint32_t) 1 << i) - 1));
		while (block < i)
			number += __builtin_popcountll(l->own_mask[block++]);
		l->ends[l->end_count++] = (uint32_t) (i - before - (k.full >> before & 1)) << 16 | number;
	}
}

/* Make a list for n blocks of a band which goes up to the last level. *run
 * becomes the number of blocks which end after the last token. */
STEP void
list_levels(List *l, const int8_t *levels, const uint64_t *masks, const uint64_t *others, int n, int from, int *run)
{
	Kinds k;
	list_groups(l, levels, find_groups(l, masks, others, n, ~(uint64_t) 0 << from, (uint64_t) 1 << (from - 1), &k));
	l->end_count = 0;
	if (!k.some) {
		*run += n;
		return;
	}
	note_ends(l, k, *run);
	const int last = 31 - __builtin_clz(k.some);
	*run = n - last - (k.full >> last & 1);
}

/* The same for places 1 to 8. Here, blocks often have the last level, and ends
 * of no block don't get an entry. */
RELAXED STEP void
list_low_levels(List *l, const int8_t *levels, const uint64_t *masks, int n, int *run_before)
{
	uint8_t *const place = l->place + FRONT;
	int8_t *const level = l->level;
	int count = 0, ends = 0, run = *run_before;
	vec places = wasm_i8x16_const_splat(0);
	place[-1] = 255;
#pragma clang loop vectorize(disable) unroll(disable)
	for (int i = 0; i < n; i++) {
		const unsigned some = masks[i] >> 1 & 255;
		place[count] = (uint8_t) (SIDE * i - 1);
		level[count] = 0;
		l->ends[ends] = (uint32_t) run << 16 | count;
		ends += some && run > 1;
		count += some && run;
		run = (some ? 0 : run) + !(some >> 7);
		const vec order = wasm_v128_load64_zero(ORDERS[some]);
		wasm_v128_store64_lane(level + count, pick(wasm_v128_load64_zero(levels + SQUARE * i + 1), order), 0);
		wasm_v128_store64_lane(place + count, wasm_i8x16_add(order, places), 0);
		count += __builtin_popcount(some);
		places = wasm_i8x16_add(places, SPLAT8(SIDE));
		IN_ORDER(places);
	}
	l->count = count;
	l->end_count = ends;
	*run_before = run;
}

/* Go through the bits of odd tokens, whose numbers are less than n. */
#define FOR_ODD(i, l, n) \
	for (int word_ = 0; 8 * word_ < (n); word_++) \
		for (unsigned bits_ = (l)->odd[word_], i; bits_ && (i = 8 * word_ + __builtin_ctz(bits_)) < (unsigned) (n); bits_ &= bits_ - 1)

INLINE void
set_odd(List *l, int i)
{
	l->odd[i >> 3] |= 1 << (i & 7);
}

/* The blocks of an end with this number, if note_ends() noted it. *next is
 * the first one to look at, and moves on. */
INLINE int
blocks_of(const List *l, int number, int *next)
{
	while (*next < l->end_count && (int) (l->ends[*next] & 0xffff) < number)
		++*next;
	return *next < l->end_count && (int) (l->ends[*next] & 0xffff) == number ? l->ends[*next] >> 16 : 1;
}

/* ---- First bits ---- */

/* An end has the level 0, or this place in its block if a level could be there. */
enum { NO_FRONT = 255 };
INLINE vec
are_ends(vec level, vec place, vec front)
{
	return wasm_v128_or(wasm_i8x16_eq(level, wasm_i8x16_const_splat(0)),
		wasm_i8x16_eq(wasm_v128_and(place, SPLAT8(SQUARE - 1)), front));
}

/* A token for each entry. Those with more than 15 zeros in front of them or
 * with large levels are odd. Returns whether there are such. */
RELAXED STEP int
first_kinds(List *l, int low, int front)
{
	const vec zero = wasm_i8x16_const_splat(0), nibble = SPLAT8(15), fronts = wasm_i8x16_splat((int8_t) front);
	uint16_t *const t = (uint16_t *) l->tokens;
	const int n = l->count;
	vec any = zero;
	for (int i = 0; i < n; i += 16) {
		const vec place = wasm_v128_load(l->place + FRONT + i), before = wasm_v128_load(l->place + FRONT - 1 + i);
		vec level = wasm_v128_load(l->level + i);
		/* The token of an end is 0. */
		const vec end = are_ends(level, place, fronts);
		level = wasm_v128_andnot(level, end);
		const vec zeros = wasm_v128_andnot(wasm_i8x16_add(wasm_i8x16_sub(place, before), SPLAT8(-1)), end);
		const vec negative = wasm_i8x16_lt(level, zero), exact = wasm_i8x16_abs(level);
		vec amount = exact;
		if (low)
			amount = wasm_v128_and(wasm_u16x8_shr(exact, low), wasm_i8x16_splat(127 >> low));
		const vec size = wasm_u8x16_max(pick(KEPT8(0, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4), wasm_v128_and(amount, nibble)),
			pick(KEPT8(0, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8), wasm_v128_and(wasm_u16x8_shr(amount, 4), nibble)));
		const vec used = pick(KEPT8(0, 1, 3, 7, 15, 31, 63, 127, -1, -1, -1, -1, -1, -1, -1, -1), size);
		const vec plain = wasm_v128_and(wasm_v128_xor(amount, negative), used);
		const vec kind = wasm_v128_or(wasm_i16x8_shl(wasm_v128_and(zeros, nibble), 4), size);
		wasm_v128_store(t + i + 8, zip_high8(plain, kind));
		wasm_v128_store(t + i, zip_low8(plain, kind));
		const vec odd = wasm_v128_or(wasm_i8x16_add(zeros, SPLAT8(112)), wasm_i8x16_add(exact, SPLAT8(128 - LARGE)));
		const uint16_t bits = (uint16_t) wasm_i8x16_bitmask(odd);
		memcpy(l->odd + i / 8, &bits, 2);
		any = wasm_v128_or(any, odd);
	}
	return wasm_i8x16_bitmask(any) != 0;
}

/* The tokens for the end of several blocks */
static int
first_ends(List *l)
{
	uint16_t *const t = (uint16_t *) l->tokens;
	int odd = 0;
	for (int i = 0; i < l->end_count; i++) {
		const int number = l->ends[i] % ENTRIES, blocks = l->ends[i] >> 16;
		if (blocks && blocks <= SHORT_RUN)
			put_run(t + number, blocks);
		else {
			set_odd(l, number);
			odd = 1;
		}
	}
	return odd;
}

/* Copy the tokens to a room with 2 * TOKENS numbers, with those of odd entries.
 * `first` is the number of the first block. Returns the number of tokens. */
STEP int
first_join(const List *l, const Blocks *b, int first, const Plan *p, uint16_t *room)
{
	const uint16_t *const tokens = (const uint16_t *) l->tokens;
	const uint8_t *const place = l->place + FRONT;
	const int front = p->from - 1;
	uint16_t *t = room;
	int done = 0, end = 0, block = 0, last = __builtin_popcountll(l->mask[0]);
	FOR_ODD(i, l, l->count) {
		/* This never happens. */
		if (t - room + (l->count - done) > 2 * TOKENS - AT_MOST)
			break;
		memcpy(t, tokens + done, (i - done) * sizeof(*t));
		t += i - done;
		done = i + 1;
		if (p->to == SIDE)
			block = place[i] / SIDE;
		else
			while ((int) i >= last && block < CHUNK - 1)
				last += __builtin_popcountll(l->mask[++block]);
		const int k = p->to == SIDE ? place[i] % SIDE + 1 : place[i] % SQUARE;
		if (!l->level[i] || k == front) {
			const int blocks = blocks_of(l, i, &end);
			if (blocks)
				t = put_run(t, blocks);
			continue;
		}
		int zeros = (place[i] - place[(int) i - 1] - 1) & (SQUARE - 1);
		for (; zeros > 15; zeros -= 16)
			t = put(t, ZEROS, 0, 0, PLAIN);
		const int level = abs(l->level[i]) < LARGE ? l->level[i] : b->large[SQUARE * (first + block) + PLACE[k]], amount = abs(level) >> p->low;
		t = put_level(t, zeros << 4, 0, level < 0 ? -amount : amount, PLAIN);
	}
	memcpy(t, tokens + done, (l->count - done) * sizeof(*t));
	return (int) (t - room) + l->count - done;
}

/* The first bits of the levels in a band, for n blocks. Returns the number of
 * tokens, which are at *tokens. */
STEP int
first_tokens(Scan *s, const Blocks *b, int from, int n, List *l, uint16_t *room, const void **tokens)
{
	static const uint64_t NO_OTHERS[CHUNK + 1];
	const Plan *const p = s->plan;
	const int8_t *const levels = b->levels + SQUARE * from;
	const uint64_t *const masks = b->masks[p->low] + from;
	if (p->to == SIDE)
		list_low_levels(l, levels, masks, n, &s->run);
	else
		list_levels(l, levels, masks, NO_OTHERS, n, p->from, &s->run);
	const int odd = first_kinds(l, p->low, p->from > 1 ? p->from - 1 : NO_FRONT);
	*tokens = l->tokens;
	if (!(first_ends(l) | odd))
		return l->count;
	*tokens = room;
	return first_join(l, b, from, p, room);
}

/* ---- Last bits ----
 *
 * One more bit for all levels (T.81, G.1.2.3). Levels which were zero without
 * it are new, and like those of other scans. They get their sign now. The
 * others get their bit after the next token for a new level or for an end.
 * These scans start with place 1, so an end is never one of the levels. */

/* The bytes of v after the last k ones of `before` */
#define AFTER(k, before, v) wasm_i8x16_shuffle(before, v, 16 - k, 17 - k, 18 - k, 19 - k, 20 - k, 21 - k, 22 - k, 23 - k, \
	24 - k, 25 - k, 26 - k, 27 - k, 28 - k, 29 - k, 30 - k, 31 - k)

enum { IS_NEGATIVE = -128, IS_END = 64 };
#define BACKWARDS KEPT8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0)

/* Find new levels and ends, and the bits of the 14 entries in front of each
 * of them. That of the last one is the lowest. Those of new levels and
 * ends are 1. In the two highest bits is what it is. Returns whether 16 entries
 * in a row may have none of them. */
RELAXED STEP int
list_own(List *l, int low)
{
	const vec zero = wasm_i8x16_const_splat(0), one = SPLAT8(1);
	vec before1 = zero, before2 = zero, before4 = zero, before8 = zero, numbers = zero;
	uint16_t *own = l->own + FRONT, *last_bits = l->last_bits;
	const int n = l->count;
	int gaps = 0;
	own[-1] = 0xff00;
	for (int i = 0; i < n; i += 16) {
		const vec place = wasm_v128_load(l->place + FRONT + i), level = wasm_v128_load(l->level + i);
		vec amount = wasm_i8x16_abs(level);
		if (low)
			amount = wasm_v128_and(wasm_u16x8_shr(amount, low), wasm_i8x16_splat(127 >> low));
		const vec bits1 = wasm_v128_and(wasm_u8x16_max(amount, one), one);
		const vec bits2 = wasm_v128_or(bits1, wasm_i16x8_shl(AFTER(1, before1, bits1), 1));
		const vec bits4 = wasm_v128_or(bits2, wasm_i16x8_shl(AFTER(2, before2, bits2), 2));
		const vec bits8 = wasm_v128_or(bits4, wasm_i16x8_shl(AFTER(4, before4, bits4), 4));
		const vec near = AFTER(1, before8, bits8), far = AFTER(9, before8, bits8);
		const vec state = wasm_v128_or(wasm_v128_and(level, SPLAT8(IS_NEGATIVE)), wasm_v128_and(wasm_i8x16_eq(amount, zero), SPLAT8(IS_END)));
		const vec high = wasm_v128_or(wasm_v128_and(far, SPLAT8(IS_END - 1)), state);
		const unsigned mine = ~wasm_i8x16_bitmask(wasm_i8x16_add(amount, SPLAT8(126))) & (n - i < 16 ? (1u << (n - i)) - 1 : 0xffff);
		l->is_own[i / 16] = mine;
		l->string[i / 16] = wasm_i8x16_bitmask(wasm_i16x8_shl(pick(amount, BACKWARDS), 7));
		gaps |= !mine;
		const vec a = wasm_v128_load64_zero(ORDERS[mine & 255]), b = wasm_i8x16_add(wasm_v128_load64_zero(ORDERS[mine >> 8]), SPLAT8(8));
		wasm_v128_store(own, zip_low8(pick(place, a), wasm_i8x16_add(a, numbers)));
		wasm_v128_store(last_bits, zip_low8(pick(near, a), pick(high, a)));
		const int first = __builtin_popcount(mine & 255), second = __builtin_popcount(mine >> 8);
		own += first;
		last_bits += first;
		wasm_v128_store(own, zip_low8(pick(place, b), wasm_i8x16_add(b, numbers)));
		wasm_v128_store(last_bits, zip_low8(pick(near, b), pick(high, b)));
		own += second;
		last_bits += second;
		numbers = wasm_i8x16_add(numbers, SPLAT8(16));
		before1 = bits1;
		before2 = bits2;
		before4 = bits4;
		before8 = bits8;
	}
	l->own_count = (int) (own - (l->own + FRONT));
	return gaps;
}

/* Tokens after a gap of 16 or more entries are odd. last_kinds() only sees
 * numbers modulo 256, and so it would miss some. */
static void
mark_gaps(List *l)
{
	int number = 0;
	for (int i = 0; 16 * i < l->count; i++) {
		if (!l->is_own[i])
			set_odd(l, number);
		number += __builtin_popcount(l->is_own[i]);
	}
}

/* A token for each of them. It's odd if it had more than MOST_LAST bits, or
 * more than 15 zeros in front of it. Returns whether there are such. */
RELAXED STEP int
last_kinds(List *l)
{
	vec any = wasm_i8x16_const_splat(0);
	const int n = l->own_count;
	for (int i = 0; i < n; i += 8) {
		const vec now = wasm_v128_load(l->own + FRONT + i), before = wasm_v128_load(l->own + FRONT - 1 + i), bits = wasm_v128_load(l->last_bits + i);
		/* Steps to the next place, and to the next entry. The latter is 1 + the number of last bits. */
		const vec steps = wasm_i8x16_sub(now, before), used = wasm_u16x8_shr(steps, 8);
		/* 16 * (places - entries) + entries */
		const vec kind = wasm_i16x8_relaxed_dot_i8x16_i7x16(KEPT8(16, -15, 16, -15, 16, -15, 16, -15, 16, -15, 16, -15, 16, -15, 16, -15), steps);
		const vec negative = wasm_i16x8_shr(bits, 15), end = wasm_i16x8_shr(wasm_i16x8_shl(bits, 1), 15);
		const vec all = wasm_v128_or(pick(KEPT8(0, 1, 3, 7, 15, 31, 63, 127, -1, -1, -1, -1, -1, -1, -1, -1), used),
			wasm_i16x8_shl(pick(KEPT8(0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 7, 15, 31, 63, 127), used), 8));
		/* A positive level has the bit 1 in front of the last bits. The one of the
		 * entry before it is there already. */
		const vec plain = wasm_v128_and(bits, wasm_i16x8_relaxed_laneselect(wasm_u16x8_shr(all, 1), all, wasm_v128_or(negative, end)));
		const vec kinds = wasm_i16x8_shl(wasm_i16x8_relaxed_laneselect(wasm_i16x8_add(used, SPLAT16(END - 1)), kind, end), MORE_KIND - 16);
		wasm_v128_store(l->tokens + i + 4, zip_high16(plain, kinds));
		wasm_v128_store(l->tokens + i, zip_low16(plain, kinds));
		const vec odd = wasm_v128_or(wasm_i16x8_gt(used, SPLAT16(MOST_LAST + 1)), wasm_v128_andnot(wasm_i16x8_gt(kind, SPLAT16(255)), end));
		l->odd[i / 8] = (uint8_t) wasm_i16x8_bitmask(odd);
		any = wasm_v128_or(any, odd);
	}
	return wasm_v128_any_true(any);
}

/* The tokens for the end of several blocks. Last bits need another one. */
static int
last_ends(List *l)
{
	int odd = 0;
	for (int i = 0; i < l->end_count; i++) {
		const int number = l->ends[i] % ENTRIES, blocks = l->ends[i] >> 16;
		if (blocks && l->tokens[number] >> MORE_KIND == END)
			l->tokens[number] = run_token(blocks);
		else {
			set_odd(l, number);
			odd = 1;
		}
	}
	return odd;
}

/* The last bits of these entries */
INLINE uint32_t *
put_last_bits(uint32_t *t, const List *l, int from, int to)
{
	for (int now; from < to; from += now) {
		now = smaller(to - from, MORE_PLAIN);
		const uint32_t next = (uint32_t) l->string[from / 16] << 16 | l->string[from / 16 + 1];
		*t++ = (uint32_t) (RAW | (now - 1) << 4) << MORE_KIND | next << from % 16 >> (32 - now);
	}
	return t;
}

/* A new level, and everything between it and the entry before the first one */
static uint32_t *
put_new_level(uint32_t *t, const List *l, int from, int to)
{
	const uint8_t *const place = l->place + FRONT;
	int zeros = (place[to] - place[from - 1] - (to - from + 1)) & (SQUARE - 1);
	for (int i = from, passed = 0; zeros > 15 && i <= to; i++) {
		passed += (uint8_t) (place[i] - place[i - 1] - 1);
		for (; passed > 15 && zeros > 15; passed -= 16, zeros -= 16) {
			*t++ = (uint32_t) ZEROS << MORE_KIND;
			t = put_last_bits(t, l, from, i);
			from = i;
		}
	}
	*t++ = (uint32_t) (zeros << 4 | 1) << MORE_KIND | (l->level[to] > 0);
	return put_last_bits(t, l, from, to);
}

/* The number of the entry for a token. *word and *before move on. */
static int
entry_of(const List *l, int number, int *word, int *before)
{
	int now;
	while (*word < 4 * CHUNK - 1 && *before + (now = __builtin_popcount(l->is_own[*word])) <= number) {
		*before += now;
		++*word;
	}
	unsigned bits = l->is_own[*word];
	for (int i = *before; i < number; i++)
		bits &= bits - 1;
	return 16 * *word + (bits ? __builtin_ctz(bits) : 0);
}

/* Copy the tokens to a room for TOKENS, with those of odd entries. Returns the
 * number of tokens. */
STEP int
last_join(const List *l, uint32_t *room)
{
	uint32_t *t = room;
	int done = 0, end = 0, word = 0, before = 0;
	FOR_ODD(i, l, l->own_count) {
		/* This never happens. */
		if (t - room + (l->own_count - done) > TOKENS - 2 * AT_MOST)
			break;
		memcpy(t, l->tokens + done, (i - done) * sizeof(*t));
		t += i - done;
		done = i + 1;
		const int from = i ? entry_of(l, i - 1, &word, &before) + 1 : 0, to = entry_of(l, i, &word, &before);
		if (l->level[to]) {
			t = put_new_level(t, l, from, to);
			continue;
		}
		const int blocks = blocks_of(l, i, &end);
		if (blocks)
			*t++ = run_token(blocks);
		t = put_last_bits(t, l, from, to);
	}
	memcpy(t, l->tokens + done, (l->own_count - done) * sizeof(*t));
	return (int) (t - room) + l->own_count - done;
}

/* One more bit for all levels of n blocks. Returns the number of tokens, which
 * are at *tokens. */
STEP int
last_tokens(Scan *s, const Blocks *b, int from, int n, List *l, uint32_t *room, const void **tokens)
{
	const int low = s->plan->low;
	list_levels(l, b->levels + SQUARE * from, b->masks[low] + from, b->masks[low + 1] + from, n, s->plan->from, &s->run);
	const int gaps = list_own(l, low);
	int odd = last_kinds(l);
	if (gaps) {
		mark_gaps(l);
		odd = 1;
	}
	uint32_t *start = l->tokens, *t = start + l->own_count;
	if (last_ends(l) | odd) {
		start = room;
		t = room + last_join(l, room);
	}
	*tokens = start;
	/* If there are last bits behind the last token, the run ends here. */
	const int last = l->count - 1;
	if (last >= 0 && !(l->is_own[last / 16] >> last % 16 & 1)) {
		int word = 0, before = 0;
		*t++ = run_token(s->run);
		t = put_last_bits(t, l, l->own_count ? entry_of(l, l->own_count - 1, &word, &before) + 1 : 0, last + 1);
		s->run = 0;
	}
	return (int) (t - start);
}

/* ---- Codes ---- */

/* As in a DHT segment (T.81, B.2.4.2): how many codes there are for each
 * length, and the symbols, those with short codes first */
enum { LONGEST = 16, MOST_DEPTH = 63 };
typedef struct {
	uint8_t count[LONGEST + 1];
	int symbols;
	uint8_t symbol[256];
} Code;

/* Huffman's way: join the two rarest ones, until only one is left. The list is
 * sorted, and joined ones only get larger, so the rarest are always at the
 * start of one of both lists. Then find out how many codes have each length.
 * There are at least two symbols, with 256 * count + number each. */
static void
find_depths(const uint64_t *list, int n, uint32_t *depths)
{
	uint32_t joined[256];
	uint8_t above[2][257], depth[256];
	int next[2] = { 0, 0 };
	for (int i = 0; i < n - 1; i++) {
		uint32_t sum = 0;
		for (int j = 0; j < 2; j++) {
			const int from = next[1] < i && (next[0] == n || list[next[0]] >> 8 > joined[next[1]]);
			sum += from ? joined[next[1]] : (uint32_t) (list[next[0]] >> 8);
			above[from][next[from]++] = i;
		}
		joined[i] = sum;
	}
	depth[n - 2] = 1;
	for (int i = n - 3; i >= 0; i--)
		depth[i] = depth[above[1][i]] + 1;
	for (int i = 0; i < n; i++) {
		const int d = depth[above[0][i]];
		depths[d < MOST_DEPTH ? d : MOST_DEPTH]++;
	}
}

/* The best code for n symbols from list[1] on, with 256 * count + number each.
 * Codes have at most 16 bits. None may only have ones (T.81, K.2), so the first
 * symbol never occurs. */
static void
make_code(Code *c, uint64_t *list, int n)
{
	uint32_t depths[MOST_DEPTH + 1] = { 0 };
	list[0] = 0;
	for (int i = 2; i <= n; i++) {
		const uint64_t now = list[i];
		int at = i;
		for (; list[at - 1] > now; at--)
			list[at] = list[at - 1];
		list[at] = now;
	}
	c->symbols = n;
	for (int i = 0; i < n; i++)
		c->symbol[i] = (uint8_t) list[n - i];
	find_depths(list, n + 1, depths);
	/* Shorten two codes, and make a shorter one longer for that (T.81, figure K.3). */
	for (int i = MOST_DEPTH; i > LONGEST; i--)
		while (depths[i] > 1) {
			int j = i - 2;
			while (j > 1 && !depths[j])
				j--;
			depths[i] -= 2;
			depths[i - 1]++;
			depths[j + 1] += 2;
			depths[j]--;
		}
	int longest = LONGEST;
	while (longest && !depths[longest])
		longest--;
	depths[longest]--;
	for (int i = 0; i <= LONGEST; i++)
		c->count[i] = depths[i];
}

/* The code of each symbol in turn: 256 * code + its length */
static void
number_codes(const Code *c, uint32_t *entries)
{
	uint32_t code = 0;
	int at = 0;
	for (int length = 1; length <= LONGEST; length++, code <<= 1)
		for (int i = 0; i < c->count[length] && at < c->symbols; i++)
			entries[c->symbol[at++]] = code++ << 8 | length;
}

/* Find the best codes for so many tokens of each kind, and then the bits for
 * each kind that occurs: a code with room for the plain bits, and the number of
 * all bits in the lowest byte. */
static void
make_codes(Code *codes, uint64_t *bits, const uint32_t *counts, int type)
{
	uint16_t kinds[KINDS];
	Meaning meaning[KINDS];
	int n = 0;
	/* The rare ones first, so there is less to sort */
	for (int from = KINDS - 16; from >= 0; from -= 16) {
		vec zero[4];
		for (int i = 0; i < 4; i++)
			zero[i] = wasm_i32x4_eq(wasm_v128_load(counts + from + 4 * i), wasm_i64x2_const_splat(0));
		const vec all = wasm_i8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(zero[0], zero[1]), wasm_i16x8_narrow_i32x4(zero[2], zero[3]));
		for (unsigned some = wasm_i8x16_bitmask(all) ^ 0xffff; some;) {
			const int highest = bit_length(some) - 1;
			some ^= 1 << highest;
			kinds[n] = from + highest;
			meaning[n] = meaning_of(kinds[n], type);
			n++;
		}
	}
	for (int c = 0; c <= NO_CODE; c++) {
		/* For each symbol: how often it occurs, and then its code. Several kinds can
		 * have the same one. */
		uint32_t of[256];
		uint64_t list[257];
		int symbols = 0;
		for (int i = 0; i < n; i++)
			if (meaning[i].code == c)
				of[meaning[i].symbol] = 0;
		if (c != NO_CODE) {
			for (int i = 0; i < n; i++)
				if (meaning[i].code == c)
					of[meaning[i].symbol] += counts[kinds[i]];
			for (int i = 0; i < n; i++)
				if (meaning[i].code == c && of[meaning[i].symbol] && symbols < 256) {
					list[++symbols] = (uint64_t) of[meaning[i].symbol] << 8 | meaning[i].symbol;
					of[meaning[i].symbol] = 0;
				}
			if (!symbols)
				continue;
			make_code(&codes[c], list, symbols);
			number_codes(&codes[c], of);
		}
		for (int i = 0; i < n; i++)
			if (meaning[i].code == c) {
				const uint32_t e = of[meaning[i].symbol];
				bits[kinds[i]] = ((uint64_t) (e >> 8) << meaning[i].plain % 32) << 8 | ((e & 255) + meaning[i].plain);
			}
	}
}

/* ---- The file ---- */

typedef struct {
	Output *out;
	uint64_t bits;                 /* the highest `count` ones aren't written yet, and the others are 0 */
	unsigned count;                /* less than 8 */
} BitWriter;

/* Append n bytes, which are in front of `end` in reverse order. A zero follows
 * each byte with the value 255, because these begin markers. */
static int
add_bytes(Output *out, const uint8_t *end, int n)
{
	size_t room;
	uint8_t *const start = output_space(out, 2 * n + 16, &room), *p = start;
	if (!p)
		return 0;
	int i = 0;
	while (i + 16 <= n) {
		const vec v = pick8(wasm_v128_load(end - i - 16), 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
		const uint32_t found = wasm_i8x16_bitmask(wasm_i8x16_eq(v, wasm_i8x16_const_splat(-1)));
		wasm_v128_store(p, v);
		const int now = found ? __builtin_ctz(found) + 1 : 16;
		i += now;
		p += now;
		if (found)
			*p++ = 0;
	}
	for (; i < n; i++) {
		*p = end[-1 - i];
		if (*p++ == 255)
			*p++ = 0;
	}
	output_used(out, p - start);
	return 1;
}

/* The bits of tokens go to the end of a buffer, and then towards its start.
 * This is the order of bytes in a CPU, so many can be written at once.
 * add_bytes() turns them around. */
enum { AT_ONCE = 1024, ROOM = 8 * AT_ONCE + 16 };

INLINE uint8_t *
append_bits(BitWriter *w, uint8_t *p, uint64_t bits, unsigned n)
{
	/* V8 has a single instruction for a rotation, and two for a shift. */
	const unsigned all = w->count + n;
	w->bits |= rotate_right(bits, all);
	memcpy(p - 8, &w->bits, 8);
	w->bits <<= all & 56;
	w->count = all & 7;
	return p - (all >> 3);
}

/* The bits of n tokens, at most AT_ONCE. Returns where they start. All bits of a
 * token above the plain ones are its kind. */
INLINE uint8_t *
pack(BitWriter *writer, const uint8_t *tokens, int n, const uint64_t *bits, uint8_t *p, int plain)
{
	const int size = plain == MORE_KIND ? 4 : 2;
	const uint32_t rest = (1 << plain) - 1;
	BitWriter w = *writer;
	for (; n >= 4; n -= 4, tokens += 4 * size) {
		uint32_t t0, t1, t2, t3;
		uint64_t two;
		memcpy(&two, tokens, 8);
		IN_ORDER(two);
		if (size == 4) {
			t0 = (uint32_t) two;
			t1 = two >> 32;
			memcpy(&two, tokens + 8, 8);
			IN_ORDER(two);
			t2 = (uint32_t) two;
			t3 = two >> 32;
		} else {
			t1 = (uint32_t) two;
			t0 = t1 & 0xffff;
			t1 >>= 16;
			t3 = two >> 32;
			t2 = t3 & 0xffff;
			t3 >>= 16;
		}
		const uint64_t e0 = bits[t0 >> plain], e1 = bits[t1 >> plain], e2 = bits[t2 >> plain], e3 = bits[t3 >> plain];
		const uint64_t v0 = e0 >> 8 | (t0 & rest), v1 = e1 >> 8 | (t1 & rest), v2 = e2 >> 8 | (t2 & rest), v3 = e3 >> 8 | (t3 & rest);
		/* Two tokens have at most 60 bits. */
		const uint64_t a = rotate_left(v0, e1) | v1, b = rotate_left(v2, e3) | v3;
		const unsigned size_a = (e0 + e1) & 255, size_b = (e2 + e3) & 255;
		if (__builtin_expect(size_a + size_b > 56, 0)) {
			p = append_bits(&w, p, v0, e0 & 63);
			p = append_bits(&w, p, v1, e1 & 63);
			p = append_bits(&w, p, v2, e2 & 63);
			p = append_bits(&w, p, v3, e3 & 63);
		} else
			p = append_bits(&w, p, rotate_left(a, size_b) | b, size_a + size_b);
	}
	for (; n; n--, tokens += size) {
		uint32_t t = 0;
		memcpy(&t, tokens, size);
		p = append_bits(&w, p, bits[t >> plain] >> 8 | (t & rest), bits[t >> plain] & 63);
	}
	writer->bits = w.bits;
	writer->count = w.count;
	return p;
}

STEP uint8_t *
pack_means(BitWriter *w, const void *tokens, int n, const uint64_t *bits, uint8_t *end)
{
	return pack(w, tokens, n, bits, end, MEAN_PLAIN);
}

STEP uint8_t *
pack_everything(BitWriter *w, const void *tokens, int n, const uint64_t *bits, uint8_t *end)
{
	return pack(w, tokens, n, bits, end, LESS_PLAIN);
}

STEP uint8_t *
pack_tokens(BitWriter *w, const void *tokens, int n, const uint64_t *bits, uint8_t *end)
{
	return pack(w, tokens, n, bits, end, PLAIN);
}

STEP uint8_t *
pack_last(BitWriter *w, const void *tokens, int n, const uint64_t *bits, uint8_t *end)
{
	return pack(w, tokens, n, bits, end, MORE_KIND);
}

static int
write_tokens(BitWriter *w, const uint8_t *tokens, int n, const uint64_t *bits, int type)
{
	uint8_t buffer[ROOM], *const end = buffer + ROOM;
	for (int now; n; n -= now, tokens += now * token_size(type)) {
		now = smaller(n, AT_ONCE);
		const uint8_t *const p = type == EVERYTHING ? pack_everything(w, tokens, now, bits, end)
			: type == MEANS ? pack_means(w, tokens, now, bits, end)
			: type == LAST ? pack_last(w, tokens, now, bits, end) : pack_tokens(w, tokens, now, bits, end);
		if (!add_bytes(w->out, end, (int) (end - p)))
			return 0;
	}
	return 1;
}

/* The last byte is filled with ones (T.81, F.1.2.3). */
static int
end_bits(BitWriter *w)
{
	const uint8_t last = (uint8_t) (w->bits >> 56 | 255 >> w->count);
	return !w->count || add_bytes(w->out, &last + 1, 1);
}

/* T.81, tables K.1 and K.2, in rows */
static const uint8_t TABLES[2][SQUARE] = { {
	16, 11, 10, 16, 24, 40, 51, 61, 12, 12, 14, 19, 26, 58, 60, 55, 14, 13, 16, 24, 40, 57, 69, 56, 14, 17, 22, 29, 51, 87, 80, 62,
	18, 22, 37, 56, 68, 109, 103, 77, 24, 35, 55, 64, 81, 104, 113, 92, 49, 64, 78, 87, 103, 121, 120, 101, 72, 92, 95, 98, 112, 100, 103, 99,
}, {
	17, 18, 24, 47, 99, 99, 99, 99, 18, 21, 26, 66, 99, 99, 99, 99, 24, 26, 56, 99, 99, 99, 99, 99, 47, 66, 99, 99, 99, 99, 99, 99,
	99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99,
} };

/* libjpeg's meaning of a quality, which most programs share. Baseline files
 * have 8 bits for a step. */
static void
find_steps(uint8_t *steps, const uint8_t *table, int quality)
{
	const int percent = quality < 50 ? 5000 / quality : 200 - 2 * quality;
	for (int i = 0; i < SQUARE; i++) {
		const int step = (table[i] * percent + 50) / 100;
		steps[i] = step < 1 ? 1 : step > 255 ? 255 : step;
	}
}

/* What a segment has in front of its data */
static uint8_t *
begin_segment(Output *out, int marker, int size)
{
	uint8_t *const p = output_add(out, 4 + size);
	if (!p)
		return NULL;
	p[0] = 255;
	p[1] = marker;
	p[2] = (size + 2) >> 8;
	p[3] = (uint8_t) (size + 2);
	return p + 4;
}

/* ICC.1, B.4: a profile may need several segments, which are numbered from 1 on. */
static int
write_profile(Output *out, const uint8_t *profile, size_t size)
{
	enum { NAME = 12, MOST = 65533 - NAME - 2 };
	const int parts = (int) ((size + MOST - 1) / MOST);
	for (int i = 0; i < parts; i++) {
		const int now = i < parts - 1 ? MOST : (int) (size - (size_t) i * MOST);
		uint8_t *const p = begin_segment(out, 0xe2, NAME + 2 + now);
		if (!p)
			return 0;
		memcpy(p, "ICC_PROFILE", NAME);
		p[NAME] = i + 1;
		p[NAME + 1] = parts;
		memcpy(p + NAME + 2, profile + (size_t) i * MOST, now);
	}
	return 1;
}

/* Everything in front of the first scan */
static int
write_header(Output *out, const JpegSettings *set, const uint8_t steps[2][SQUARE])
{
	uint8_t *p = output_add(out, 2);
	if (!p)
		return 0;
	p[0] = 255;
	p[1] = 0xd8;
	/* JFIF 1.1 with square pixels, and without a preview: Y, Cb and Cr */
	static const uint8_t JFIF[14] = { 'J', 'F', 'I', 'F', 0, 1, 1, 0, 0, 1, 0, 1, 0, 0 };
	if (!(p = begin_segment(out, 0xe0, sizeof(JFIF))))
		return 0;
	memcpy(p, JFIF, sizeof(JFIF));
	if (!write_profile(out, set->profile, set->profile_size))
		return 0;
	if (!(p = begin_segment(out, 0xdb, 2 * (SQUARE + 1))))
		return 0;
	for (int t = 0; t < 2; t++) {
		*p++ = t;
		for (int k = 0; k < SQUARE; k++)
			*p++ = steps[t][PLACE[k] % 8 * 8 + PLACE[k] / 8];
	}
	if (!(p = begin_segment(out, set->progressive ? 0xc2 : 0xc0, 6 + 3 * COMPONENTS)))
		return 0;
	const int per = set->quality < WHOLE_COLORS ? 2 : 1;
	const uint8_t frame[6 + 3 * COMPONENTS] = {
		8, set->height >> 8, set->height, set->width >> 8, set->width, COMPONENTS, 1, per << 4 | per, 0, 2, 0x11, 1, 3, 0x11, 1,
	};
	memcpy(p, frame, sizeof(frame));
	return 1;
}

/* DHT and SOS. All components in a scan together have the codes 0 and 1 for
 * brightness and for colors. */
static int
write_scan_header(Output *out, const Plan *plan, const Code *codes)
{
	const int all = plan->type == MEANS || plan->type == EVERYTHING;
	int size = 0;
	for (int c = 0; c < CODES; c++)
		size += codes[c].symbols ? 1 + LONGEST + codes[c].symbols : 0;
	uint8_t *p = begin_segment(out, 0xc4, size);
	if (!p)
		return 0;
	for (int c = 0; c < CODES; c++) {
		if (!codes[c].symbols)
			continue;
		*p++ = c >> 1 << 4 | (all ? c & 1 : plan->component > 0);
		memcpy(p, codes[c].count + 1, LONGEST);
		memcpy(p + LONGEST, codes[c].symbol, codes[c].symbols);
		p += LONGEST + codes[c].symbols;
	}
	const int components = all ? COMPONENTS : 1;
	if (!(p = begin_segment(out, 0xda, 4 + 2 * components)))
		return 0;
	*p++ = components;
	for (int i = 0; i < components; i++) {
		const int component = all ? i : plan->component;
		*p++ = component + 1;
		*p++ = (component > 0) * (plan->type == MEANS ? 0x10 : plan->type == EVERYTHING ? 0x11 : 1);
	}
	*p++ = plan->from;
	*p++ = plan->to;
	*p++ = (plan->type == LAST ? (plan->low + 1) << 4 : 0) | plan->low;
	return 1;
}

/* ---- Everything together ---- */

static const Plan EVERYTHING_AT_ONCE[] = { { EVERYTHING, 0, 0, 63, 0 } };

/* Each scan has its own codes, which take room in the file. So small pictures
 * have few of them. The others have two bands for brightness, and its last
 * bits at the end. This makes files a bit smaller than libjpeg's 10 scans. */
static const Plan SMALL[] = { { MEANS, 0, 0, 0, 0 }, { FIRST, 0, 1, 63, 0 }, { FIRST, 1, 1, 63, 0 }, { FIRST, 2, 1, 63, 0 } };
static const Plan USUAL[] = {
	{ MEANS, 0, 0, 0, 0 }, { FIRST, 0, 1, 8, 1 }, { FIRST, 1, 1, 63, 0 }, { FIRST, 2, 1, 63, 0 }, { FIRST, 0, 9, 63, 1 }, { LAST, 0, 1, 63, 0 },
};
static const Plan FINE[] = {
	{ MEANS, 0, 0, 0, 0 }, { FIRST, 0, 1, 8, 1 }, { FIRST, 1, 1, 8, 0 }, { FIRST, 2, 1, 8, 0 },
	{ FIRST, 1, 9, 63, 0 }, { FIRST, 2, 9, 63, 0 }, { FIRST, 0, 9, 63, 1 }, { LAST, 0, 1, 63, 0 },
};
static const Plan FINEST[] = {
	{ MEANS, 0, 0, 0, 0 }, { FIRST, 0, 1, 8, 2 }, { FIRST, 1, 1, 63, 1 }, { FIRST, 2, 1, 63, 1 }, { FIRST, 0, 9, 63, 2 },
	{ LAST, 0, 1, 63, 1 }, { LAST, 1, 1, 63, 0 }, { LAST, 2, 1, 63, 0 }, { LAST, 0, 1, 63, 0 },
};
#define SCANS(plan) (int) (sizeof(plan) / sizeof(*(plan)))
_Static_assert(SCANS(FINEST) == MOST_SCANS, "no file has more scans");

/* Returns the number of scans. */
static int
choose_scans(const JpegSettings *s, const Plan **plans)
{
	if (!s->progressive)
		return *plans = EVERYTHING_AT_ONCE, SCANS(EVERYTHING_AT_ONCE);
	if (s->width * s->height <= 100 * 100)
		return *plans = SMALL, SCANS(SMALL);
	if (s->quality < WHOLE_COLORS)
		return *plans = USUAL, SCANS(USUAL);
	if (s->quality < 97)
		return *plans = FINE, SCANS(FINE);
	return *plans = FINEST, SCANS(FINEST);
}

/* Only the scans and what these pointers point to change after new_writer(). */
typedef struct {
	JpegSettings set;
	uint8_t *pixels;               /* or NULL if there are planes */
	const uint8_t *planes;
	int per;                       /* pixels for a sample of a color, across and down */
	int mcus, rows;                /* MCUs in a row, and rows of them */
	int across, down;              /* blocks of brightness with a part of the picture */
	uint8_t steps[2][SQUARE];
	Division division[2];
	uint8_t *strip;                /* the samples of a row of MCUs, which come from pixels */
	/* The components in the strip or the planes */
	size_t start[COMPONENTS], stride[COMPONENTS];
	Blocks blocks;                 /* of a row of MCUs */
	uint16_t *tokens;
	List *list;
	const Plan *plans;
	int scans;
	Scan *scan;                    /* one for each plan */
} Writer;

/* The blocks in front of those of a component */
static int
first_block(const Writer *w, int component)
{
	return component ? (w->per * w->per + component - 1) * w->mcus : 0;
}

/* One or two rows of pixels to samples. The last 16 columns may be incomplete.
 * Then the last one goes on. */
static int
make_samples(const Writer *w, const uint8_t *p, size_t stride, uint8_t *const *to)
{
	const int whole = w->set.width / 16, rest = w->set.width % 16, halved = w->per == 2;
	int opaque = halved ? halved_rows(p, stride, whole, to[0], w->stride[0], to[1], to[2]) : whole_row(p, whole, to[0], to[1], to[2]);
	if (!rest)
		return opaque;
	uint8_t edge[2][4 * 16];
	for (int i = 0; i < w->per; i++)
		for (int x = 0; x < 16; x++)
			memcpy(edge[i] + 4 * x, p + i * stride + 4 * (16 * whole + (x < rest ? x : rest - 1)), 4);
	uint8_t *const y = to[0] + 16 * whole, *const cb = to[1] + 16 / w->per * whole, *const cr = to[2] + 16 / w->per * whole;
	return (halved ? halved_rows(edge[0], sizeof(edge[0]), 1, y, w->stride[0], cb, cr) : whole_row(edge[0], 1, y, cb, cr)) & opaque;
}

/* From pixels to the samples for a row of MCUs. All rows of a component that
 * belong to the picture come from pixels, and the last one goes on. */
static void
fill_strip(const Writer *w, int row)
{
	const int width = w->set.width, per = w->per, side = SIDE * per, first = side * row;
	const int rows = smaller(w->set.height - first, side);
	const size_t stride = 4 * (size_t) width;
	for (int y = 0; y < rows; y += per) {
		uint8_t *const p = w->pixels + (first + y) * stride;
		const int more = per == 2 && y + 1 < rows;
		uint8_t *const to[COMPONENTS] = {
			w->strip + y * w->stride[0], w->strip + w->start[1] + y / per * w->stride[1], w->strip + w->start[2] + y / per * w->stride[2],
		};
		if (!make_samples(w, p, more ? stride : 0, to)) {
			put_on_white(p, more ? 2 * width : width);
			make_samples(w, p, more ? stride : 0, to);
		}
	}
	for (int c = 0; c < COMPONENTS; c++) {
		const int all = c ? SIDE : side, ready = c ? (rows + per - 1) / per : (rows + per - 1) / per * per;
		uint8_t *const samples = w->strip + w->start[c];
		for (int y = ready; y < all; y++)
			memcpy(samples + y * w->stride[c], samples + (ready - 1) * w->stride[c], w->stride[c]);
	}
}

/* The samples of a component for a row of MCUs */
static const uint8_t *
samples_of(const Writer *w, int row, int component)
{
	if (w->strip)
		return w->strip + w->start[component];
	return w->planes + w->start[component] + row * SIDE * (component ? 1 : w->per) * w->stride[component];
}

/* Rows of blocks of brightness in this row of MCUs which have a part of the picture */
static int
rows_in(const Writer *w, int row)
{
	return smaller(w->down - w->per * row, w->per);
}

/* An MCU can have blocks outside of the picture. They take the least room if
 * they have the mean of the block before them in the file, and nothing else. */
static void
fill_blocks(const Writer *w, int row)
{
	const int across = w->per * w->mcus, down = rows_in(w, row);
	for (int y = 0; y < w->per; y++)
		for (int x = y < down ? w->across : 0; x < across; x++) {
			const int at = y * across + x;
			w->blocks.means[at] = w->blocks.means[y < down ? at - 1 : (down - 1) * across + (x | 1)];
			for (int i = 0; i < MASKS; i++)
				w->blocks.masks[i][at] = 0;
		}
}

/* The levels of a row of n blocks */
static void
row_levels(const Blocks *b, int from, int n, const uint8_t *samples, size_t stride, const Division *d)
{
	for (int at = 0; at < n; at += CHUNK) {
		const int now = smaller(n - at, CHUNK);
		uint32_t large = find_levels(b, from + at, now, samples + SIDE * at, stride, d);
		for (; large; large &= large - 1) {
			const int i = at + now - 1 - __builtin_ctz(large);
			keep_large(b, from + i, samples + SIDE * i, stride, d);
		}
	}
}

static void
make_levels(const Writer *w, int row)
{
	const Blocks *const b = &w->blocks;
	if (w->strip)
		fill_strip(w, row);
	for (int y = 0; y < rows_in(w, row); y++)
		row_levels(b, y * w->per * w->mcus, w->across, samples_of(w, row, 0) + SIDE * y * w->stride[0], w->stride[0], &w->division[0]);
	for (int c = 1; c < COMPONENTS; c++)
		row_levels(b, first_block(w, c), w->mcus, samples_of(w, row, c), w->stride[c], &w->division[1]);
	if (w->plans == FINEST)
		find_fourth(b, 0, first_block(w, 3));
	fill_blocks(w, row);
}

/* ---- The tokens of a row ---- */

/* The tokens for 8 changes of means: 2^11 * bits of the change + its bits */
typedef struct {
	vec nibble, low, middle, high, ones, more_ones;
} MeanTables;
RELAXED INLINE vec
mean_kinds(vec change, const MeanTables *k)
{
	const vec amount = wasm_i16x8_abs(change);
	const vec size = wasm_u8x16_max(pick(k->high, wasm_u16x8_shr(amount, 8)), wasm_u8x16_max(
		pick(k->low, wasm_v128_and(amount, k->nibble)), pick(k->middle, wasm_v128_and(wasm_u16x8_shr(amount, 4), k->nibble))));
	/* Negative ones are written as one less (T.81, F.1.2.1). */
	const vec more = wasm_v128_and(wasm_i16x8_shr(change, 15), wasm_v128_or(pick(k->ones, size), wasm_i16x8_shl(pick(k->more_ones, size), 8)));
	return wasm_i16x8_add(wasm_i16x8_shl(size, MEAN_PLAIN), wasm_i16x8_add(change, more));
}

/* Store four times a pair of tokens from each vector. */
INLINE void
store_pairs(uint16_t *t, vec a, vec b, vec c)
{
	const vec low = zip_low32(a, b), high = zip_high32(a, b), c_low = zip_low32(c, c), c_high = zip_high32(c, c);
	wasm_v128_store(t, low_halves(low, c_low));
	wasm_v128_store(t + 6, high_halves(low, c_low));
	wasm_v128_store(t + 12, low_halves(high, c_high));
	wasm_v128_store(t + 18, high_halves(high, c_high));
}

/* Lanes 0, 2, 4 and 6 of a, and the others of b */
#define even_odd(a, b) wasm_i16x8_shuffle(a, b, 0, 9, 2, 11, 4, 13, 6, 15)

/* The means of n MCUs. The blocks of an MCU follow each other in this order:
 * brightness row by row, then both colors. Each one is written as the change
 * from the block of its component before it. 24 tokens are made at once, and
 * the ones behind the end don't matter. Returns the number of tokens. */
RELAXED STEP int
mean_tokens(const Writer *w, Scan *s, int from, int n)
{
	const MeanTables k = {
		SPLAT16(15), KEPT8(0, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4), KEPT8(0, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8),
		KEPT8(0, 9, 10, 10, 11, 11, 11, 11, 0, 0, 0, 0, 0, 0, 0, 0),
		KEPT8(0, 1, 3, 7, 15, 31, 63, 127, -1, -1, -1, -1, 0, 0, 0, 0), KEPT8(0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 7, 0, 0, 0, 0),
	};
	const vec set = wasm_i16x8_const_splat(-32768);
	const int16_t *y = w->blocks.means + w->per * from, *cb = w->blocks.means + first_block(w, 1) + from, *cr = cb + w->mcus;
	uint16_t *t = w->tokens;
	int *const before = s->before;
	if (w->per == 2) {
		const int16_t *below = y + 2 * w->mcus;
		vec last = wasm_i16x8_splat(before[0]), last_colors = wasm_i32x4_splat((before[1] & 0xffff) | before[2] * 65536);
		for (int i = 0; i < n; i += 4) {
			const vec upper = wasm_v128_load(y + 2 * i), lower = wasm_v128_load(below + 2 * i);
			const vec colors = zip_low16(wasm_v128_load64_zero(cb + i), wasm_v128_load64_zero(cr + i));
			const vec upper_before = even_odd(wasm_u32x4_shr(wasm_i32x4_shuffle(last, lower, 3, 4, 5, 6), 16), wasm_i32x4_shl(upper, 16));
			const vec lower_before = even_odd(wasm_u32x4_shr(upper, 16), wasm_i32x4_shl(lower, 16));
			const vec colors_before = wasm_i32x4_shuffle(last_colors, colors, 3, 4, 5, 6);
			store_pairs(t + 6 * i, mean_kinds(wasm_i16x8_sub(upper, upper_before), &k), mean_kinds(wasm_i16x8_sub(lower, lower_before), &k),
				wasm_v128_or(mean_kinds(wasm_i16x8_sub(colors, colors_before), &k), set));
			last = lower;
			last_colors = colors;
		}
		y = below + n;
	} else {
		vec last = wasm_i16x8_splat(before[0]), last_blue = wasm_i16x8_splat(before[1]), last_red = wasm_i16x8_splat(before[2]);
#define CHANGE(now, last) wasm_i16x8_sub(now, wasm_i16x8_shuffle(last, now, 7, 8, 9, 10, 11, 12, 13, 14))
		for (int i = 0; i < n; i += 8) {
			const vec bright = wasm_v128_load(y + i), blue = wasm_v128_load(cb + i), red = wasm_v128_load(cr + i);
			const vec a = mean_kinds(CHANGE(bright, last), &k), b = wasm_v128_or(mean_kinds(CHANGE(blue, last_blue), &k), set);
			const vec c = wasm_v128_or(mean_kinds(CHANGE(red, last_red), &k), set);
			store_pairs(t + 3 * i, even_odd(a, wasm_i32x4_shl(b, 16)), even_odd(c, a), even_odd(wasm_u32x4_shr(b, 16), c));
			last = bright;
			last_blue = blue;
			last_red = red;
		}
	}
	before[0] = y[n - 1];
	before[1] = cb[n - 1];
	before[2] = cr[n - 1];
	return n * (w->per * w->per + 2);
}

/* Means and levels of n MCUs, in the same order */
STEP int
all_tokens(const Writer *w, Scan *s, int from, int n)
{
	const Blocks *const b = &w->blocks;
	const int per = w->per, bright = per * per;
	uint16_t *t = w->tokens;
	for (int mcu = from; mcu < from + n; mcu++)
		for (int i = 0; i < bright + 2; i++) {
			const int component = i < bright ? 0 : 1 + i - bright, set = (component > 0) << 8;
			const int block = i < bright ? i / per * per * w->mcus + per * mcu + i % per : (i * w->mcus) + mcu;
			const int mean = b->means[block], change = mean - s->before[component];
			s->before[component] = mean;
			t = put_levels(put_level(t, set | MEAN, 4, change, LESS_PLAIN), b, block, set);
		}
	return (int) (t - w->tokens);
}

/* Where tokens go: they are always counted first. Then they either wait, or
 * another pass makes them again. */
typedef struct {
	int keep;
	BitWriter *bits;               /* in the second pass */
	const uint64_t *codes;
} Goal;

static int
use_tokens(Scan *s, const void *tokens, int n, const Goal *g)
{
	const int type = s->plan->type;
	if (g->bits)
		return write_tokens(g->bits, tokens, n, g->codes, type);
	if (type == MEANS)
		count_means(s->counts, tokens, n);
	else if (type == LAST)
		count_last(s->counts, tokens, n);
	else if (type == EVERYTHING)
		count_everything(s->counts, tokens, n);
	else
		count_tokens(s->counts, tokens, n);
	return !g->keep || output_write(&s->tokens, tokens, (size_t) n * token_size(type));
}

/* Blocks which ended without a token for it get one now. */
static int
end_run(const Writer *w, Scan *s, const Goal *g)
{
	const int run = s->run;
	if (!run)
		return 1;
	s->run = 0;
	if (s->plan->type == LAST) {
		const uint32_t token = run_token(run);
		return use_tokens(s, &token, 1, g);
	}
	return use_tokens(s, w->tokens, (int) (put_run(w->tokens, run) - w->tokens), g);
}

/* A scan with all components for a row of MCUs */
static int
scan_together(const Writer *w, Scan *s, const Goal *g)
{
	/* Both kinds of tokens for this many MCUs fit into w->tokens. */
	const int chunk = s->plan->type == MEANS ? 512 : CHUNK / (w->per * w->per + 2);
	for (int at = 0; at < w->mcus; at += chunk) {
		const int n = smaller(w->mcus - at, chunk);
		if (!use_tokens(s, w->tokens, s->plan->type == MEANS ? mean_tokens(w, s, at, n) : all_tokens(w, s, at, n), g))
			return 0;
	}
	return 1;
}

/* A scan with one component. It has only blocks with a part of the picture
 * (T.81, A.2.2). */
static int
scan_alone(const Writer *w, Scan *s, int row, const Goal *g)
{
	const int component = s->plan->component;
	const int across = component ? w->mcus : w->across, down = component ? 1 : rows_in(w, row);
	for (int y = 0; y < down; y++) {
		const int first = first_block(w, component) + y * w->per * w->mcus;
		for (int at = 0; at < across; at += CHUNK) {
			const int n = smaller(across - at, CHUNK);
			if (s->run > MOST_RUN - CHUNK && !end_run(w, s, g))
				return 0;
			const void *tokens;
			const int count = s->plan->type == FIRST ? first_tokens(s, &w->blocks, first + at, n, w->list, w->tokens, &tokens)
				: last_tokens(s, &w->blocks, first + at, n, w->list, (uint32_t *) w->tokens, &tokens);
			if (!use_tokens(s, tokens, count, g))
				return 0;
		}
	}
	return 1;
}

/* All tokens of a scan for this row of MCUs, or for the end after the last one */
static int
scan_row(const Writer *w, Scan *s, int row, const Goal *g)
{
	if (row == w->rows)
		return end_run(w, s, g);
	return s->plan->type == MEANS || s->plan->type == EVERYTHING ? scan_together(w, s, g) : scan_alone(w, s, row, g);
}

static int
make_tokens(const Writer *w, int keep)
{
	const Goal goal = { .keep = keep };
	for (int row = 0; row <= w->rows; row++) {
		if (row < w->rows)
			make_levels(w, row);
		for (int i = 0; i < w->scans; i++)
			if (!scan_row(w, &w->scan[i], row, &goal))
				return 0;
	}
	return 1;
}

/* Write the tokens which waited, and free their memory. */
static int
write_kept(Scan *s, BitWriter *bits, const uint64_t *codes)
{
	for (const Piece *p = piece_at(s->tokens.first); p; p = piece_at(p->next))
		if (!write_tokens(bits, p->data, (int) (p->size / token_size(s->plan->type)), codes, s->plan->type))
			return 0;
	output_clear(&s->tokens);
	return 1;
}

/* Make the tokens of a scan again, and write them. */
static int
write_again(const Writer *w, Scan *s, BitWriter *bits, const uint64_t *codes)
{
	const Goal goal = { .bits = bits, .codes = codes };
	memset(s->before, 0, sizeof(s->before));
	s->run = 0;
	for (int row = 0; row <= w->rows; row++) {
		if (row < w->rows)
			make_levels(w, row);
		if (!scan_row(w, s, row, &goal))
			return 0;
	}
	return 1;
}

static int
write_scan(const Writer *w, Scan *s, int kept, Output *out)
{
	uint64_t bits[KINDS];
	Code codes[CODES] = { 0 };
	make_codes(codes, bits, s->counts, s->plan->type);
	BitWriter writer = { .out = out };
	return write_scan_header(out, s->plan, codes) &&
		(kept ? write_kept(s, &writer, bits) : write_again(w, s, &writer, bits)) && end_bits(&writer);
}

static void
start_scans(const Writer *w)
{
	for (int i = 0; i < w->scans; i++)
		w->scan[i] = (Scan) { .plan = w->plans + i };
}

static void
drop_tokens(const Writer *w)
{
	for (int i = 0; i < w->scans; i++)
		output_clear(&w->scan[i].tokens);
}

/* Planes have complete blocks of 16 × 16 pixels, and pixels become samples 16
 * columns at a time. */
static void
place_samples(Writer *w)
{
	const int per = w->per;
	const size_t across = (w->set.width + 15) & ~15, less = across / per;
	const size_t rows = w->planes ? (w->set.height + 15) & ~15 : SIDE * per;
	w->stride[0] = across;
	w->stride[1] = w->stride[2] = less;
	w->start[1] = across * rows;
	w->start[2] = w->start[1] + less * (rows / per);
	if (!w->planes)
		w->strip = malloc(w->start[2] + less * SIDE);
}

static void
drop_writer(Writer *w)
{
	if (w->scan)
		drop_tokens(w);
	free(w->scan);
	free(w->strip);
	free(w->blocks.levels);
	for (int i = 0; i < MASKS; i++)
		free(w->blocks.masks[i]);
	free(w->blocks.means);
	free(w->blocks.large);
	free(w->tokens);
	free(w->list);
	free(w);
}

/* Returns NULL if memory runs out. */
static Writer *
new_writer(const JpegSettings *s, uint8_t *pixels, const uint8_t *planes)
{
	Writer *const w = calloc(1, sizeof(*w));
	if (!w)
		return NULL;
	w->set = *s;
	w->scans = choose_scans(s, &w->plans);
	w->pixels = pixels;
	w->planes = planes;
	w->per = s->quality < WHOLE_COLORS ? 2 : 1;
	const int side = SIDE * w->per;
	w->mcus = (s->width + side - 1) / side;
	w->rows = (s->height + side - 1) / side;
	w->across = (s->width + SIDE - 1) / SIDE;
	w->down = (s->height + SIDE - 1) / SIDE;
	for (int i = 0; i < 2; i++) {
		find_steps(w->steps[i], TABLES[i], s->quality);
		prepare_division(&w->division[i], w->steps[i]);
	}
	place_samples(w);
	const size_t blocks = first_block(w, 3);
	Blocks *const b = &w->blocks;
	b->count = (int) blocks;
	b->levels = malloc((blocks + CHUNK) * SQUARE);
	for (int i = 0; i < MASKS; i++)
		b->masks[i] = malloc((blocks + 1) * sizeof(uint64_t));
	b->means = malloc((blocks + 8) * sizeof(int16_t));
	b->large = malloc((blocks + CHUNK) * SQUARE * sizeof(int16_t));
	w->tokens = malloc(TOKENS * sizeof(uint32_t));
	w->list = malloc(sizeof(*w->list));
	w->scan = malloc(w->scans * sizeof(*w->scan));
	if (w->scan)
		start_scans(w);
	if ((planes || w->strip) && b->levels && b->masks[0] && b->masks[1] && b->masks[2] && b->means && b->large && w->tokens && w->list && w->scan)
		return w;
	drop_writer(w);
	return NULL;
}

static int
write_file(const Writer *w, Output *out)
{
	const int kept = !w->set.careful && make_tokens(w, 1);
	if (!kept) {
		/* There is no room for all tokens. */
		drop_tokens(w);
		start_scans(w);
		make_tokens(w, 0);
	}
	if (!write_header(out, &w->set, (const uint8_t (*)[SQUARE]) w->steps))
		return 0;
	for (int i = 0; i < w->scans; i++)
		if (!write_scan(w, &w->scan[i], kept, out))
			return 0;
	uint8_t *const p = output_add(out, 2);
	if (!p)
		return 0;
	p[0] = 255;
	p[1] = 0xd9;
	return 1;
}

int
jpeg_write(const JpegSettings *s, uint8_t *pixels, Output *out)
{
	Writer *const w = new_writer(s, pixels, NULL);
	if (!w)
		return 0;
	const int fine = write_file(w, out);
	drop_writer(w);
	return fine;
}

int
jpeg_write_planes(const JpegSettings *s, const uint8_t *planes, Output *out)
{
	Writer *const w = new_writer(s, NULL, planes);
	if (!w)
		return 0;
	const int fine = write_file(w, out);
	drop_writer(w);
	return fine;
}
