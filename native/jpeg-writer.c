/* From pixels or planes to a JPEG file (ITU-T T.81). Each row of MCUs becomes
 * rows of samples, then levels, and then tokens for each scan. The best codes
 * for them are only known at the end of the picture, so the tokens wait until
 * then. They take much less room than the levels. */
#include "jpeg-writer.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include "lines.h"
#include "sharp-colors.h"
#include "simd.h"
#include "proofs/memory/clean.h"
#include "proofs/memory/writer.h"
#include "proofs/memory/escape.h"

enum { SIDE = 8, SQUARE = SIDE * SIDE, COMPONENTS = 3, MOST_SIDE = MOST_JPEG_SIDE };

/* pick() for lanes whose places can also be larger, if nobody uses their results.
 * test/other-cpu.c returns nonsense for them, and still has to write the same files. */
#define pick_or_drop(a, places) wasm_i8x16_relaxed_swizzle(a, places)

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
enum { MOST_BLOCKS = 3 * MOST_SIDE / SIDE };
#define COUNT(b) ((b)->count >= 3 && (b)->count <= MOST_BLOCKS)
#define LEVELS(b) object((b)->levels, SQUARE * ((b)->count + CHUNK))
#define MASK(b, i) object((b)->masks[i], 8 * ((b)->count + 1))
#define MEANS(b) object((b)->means, 2 * ((b)->count + 8))
#define LARGE_ONES(b) object((b)->large, 2 * SQUARE * ((b)->count + CHUNK))

/* All of a member, for writes() */
#define ALL(member) bytes(member, sizeof(member))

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

/* 64 bits at any address. The solver needs much longer for memcpy(). */
typedef struct {
	uint64_t v;
} __attribute__((packed, may_alias)) Any64;

INLINE uint64_t
load64(const void *p)
{
	return ((const Any64 *) p)->v;
}

INLINE void
store64(void *p, uint64_t v)
{
	((Any64 *) p)->v = v;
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

/* Are all bits set? */
INLINE int
all_ones(vec v)
{
	return wasm_i32x4_all_true(wasm_i32x4_eq(v, wasm_i32x4_const_splat(-1)));
}

/* A row of 16 n pixels to samples. Returns whether all pixels were opaque.
 *
 * Numbers with 16 bits are times 2^7, and weights times 2^15. Brightness is
 * g + 0.299 (r - g) + 0.114 (b - g), and the colors follow from its difference
 * to b and r. The largest error of all 2^24 pixels is 0.5121. */
/* Proof: any-loads */
STEP int
whole_row(const uint8_t *p, int n, uint8_t *y, uint8_t *cb, uint8_t *cr)
PROMISE(
	needs(n >= 1 && n <= MOST_SIDE / 16 && object(p, 64 * n) && object(y, 16 * n) && object(cb, 16 * n) && object(cr, 16 * n))
	writes(whole(y), whole(cb), whole(cr))
)
{
	const vec zero = SPLAT8(0), order = KEPT8(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
	/* The alphas of 16 pixels, one in each byte */
	vec all = wasm_i32x4_const_splat(-1);
	WALKS(p);
	for (int i = 0; i < 16 * n; i += 16, p += 64)
	LOOP(
		writes(i, p, all, whole(y), whole(cb), whole(cr))
		keeps(i >= 0 && i % 16 == 0 && i <= 16 * n && WALKED(p, 4 * i))
		lessens(16 * n - i)
	)
	{
		AGAIN(p);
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
	return all_ones(all);
}

/* The numbers of JFIF for colors with half the size, see sharp-colors.h. The weights for
 * brightness have the sum 2^15, and those for a color 0. */
static const Shades SHADES = {
	.bright = { PAIRS(3735, 9798), PAIRS(19235, 64) },
	.first = { PAIRS(16384, -5529), PAIRS(-10855, 16512) },
	.second = { PAIRS(-2664, 16384), PAIRS(-13720, 16512) },
	.m = PAIRS(-4022, -7129), .p = PAIRS(17672, 9110), .q = FOURS(0.81028f),
	.scale = FOURS(1.f), .start = FOURS(.5f),
};

/* The sum of the products with these weights for each pixel. The even bytes are
 * blue and red, and the odd ones green and alpha. */
#define WEIGHED(even, odd, even_weights, odd_weights, shift) \
	wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(even, even_weights), wasm_i32x4_dot_i16x8(odd, odd_weights)), shift)

/* Do all of 16 pixels in two rows look like these four? */
INLINE int
is_filled(const uint8_t *p, size_t stride, vec four)
{
	vec other = wasm_i64x2_const_splat(0);
#pragma clang loop unroll(full)
	for (int k = 0; k < 4; k++)
		other = wasm_v128_or(other, wasm_v128_or(wasm_v128_xor(wasm_v128_load(p + 16 * k), four), wasm_v128_xor(wasm_v128_load(p + stride + 16 * k), four)));
	return !wasm_v128_any_true(other);
}

/* The same for two rows, whose colors become one row with half the size. A color is the plain mean of its four pixels. */
/* Proof: any-loads; unwind is_filled.0:5 halved_rows.0:3 halved_rows.1:3 halved_rows.2:3 */
STEP int
halved_rows(const uint8_t *p, size_t stride, int n, uint8_t *y, size_t y_stride, uint8_t *cb, uint8_t *cr)
PROMISE(
	needs(n >= 1 && n <= MOST_SIDE / 16 && stride <= 4 * MOST_SIDE && y_stride <= MOST_SIDE)
	needs(object(p, stride + 64 * n) && object(y, y_stride + 16 * n) && object(cb, 8 * n) && object(cr, 8 * n))
	writes(whole(y), whole(cb), whole(cr))
)
{
	const vec low_bytes = SAME16(255), bright_even = load_now(SHADES.bright[0]), bright_odd = load_now(SHADES.bright[1]);
	vec all = wasm_i32x4_const_splat(-1);
	/* Four pixels of the last color that filled 32 of them, and the samples of these */
	vec known = wasm_i32x4_const_splat(-1), known_bright = known, known_colors = wasm_i8x16_const_splat(-128);
	WALKS(p);
	for (int i = 0; i < 16 * n; i += 16, p += 64)
	LOOP(
		writes(i, p, all, known, known_bright, known_colors, whole(y), whole(cb), whole(cr))
		keeps(i >= 0 && i % 16 == 0 && i <= 16 * n && WALKED(p, 4 * i))
		lessens(16 * n - i)
	)
	{
		AGAIN(p);
		const vec first = wasm_v128_load(p);
		const int plain = all_ones(wasm_i32x4_eq(first, wasm_i32x4_shuffle(first, first, 0, 0, 0, 0))) && is_filled(p, stride, first);
		if (plain && all_ones(wasm_i32x4_eq(first, known))) {
			wasm_v128_store(y + i, known_bright);
			wasm_v128_store(y + y_stride + i, known_bright);
			wasm_v128_store64_lane(cb + i / 2, known_colors, 0);
			wasm_v128_store64_lane(cr + i / 2, known_colors, 1);
			continue;
		}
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
			blue[j] = WEIGHED(four_even, four_odd, load_now(SHADES.first[0]), load_now(SHADES.first[1]), 17);
			IN_ORDER(blue[j]);
			red[j] = WEIGHED(four_even, four_odd, load_now(SHADES.second[0]), load_now(SHADES.second[1]), 17);
			IN_ORDER(red[j]);
		}
		wasm_v128_store(y + i, wasm_u8x16_narrow_i16x8(bright[0][0], bright[0][1]));
		wasm_v128_store(y + y_stride + i, wasm_u8x16_narrow_i16x8(bright[1][0], bright[1][1]));
		const vec both = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(blue[0], blue[1]), wasm_i16x8_narrow_i32x4(red[0], red[1]));
		wasm_v128_store64_lane(cb + i / 2, both, 0);
		wasm_v128_store64_lane(cr + i / 2, both, 1);
		if (plain) {
			known = first;
			known_bright = wasm_v128_load(y + i);
			known_colors = both;
		}
	}
	return all_ones(wasm_v128_or(all, wasm_i32x4_const_splat(0xffffff)));
}

/* Four pixels in front of white: 255 - (255 - color) * alpha / 255, rounded to the nearest number. With x for the
 * product, (x + 128 + ((x + 128) >> 8)) >> 8 is that quotient for each x up to 255 * 255, and needs no more than 16 bits. */
INLINE vec
on_white(vec pixels)
{
	const vec all = SPLAT8(-1), half = SPLAT16(128), dark = wasm_v128_xor(pixels, all);
	const vec alpha = pick8(pixels, 3, 3, 3, 3, 7, 7, 7, 7, 11, 11, 11, 11, 15, 15, 15, 15);
	const vec low = wasm_i16x8_add(wasm_u16x8_extmul_low_u8x16(dark, alpha), half), high = wasm_i16x8_add(wasm_u16x8_extmul_high_u8x16(dark, alpha), half);
	const vec less = wasm_u8x16_narrow_i16x8(wasm_u16x8_shr(wasm_i16x8_add(low, wasm_u16x8_shr(low, 8)), 8), wasm_u16x8_shr(wasm_i16x8_add(high, wasm_u16x8_shr(high, 8)), 8));
	return wasm_v128_or(wasm_v128_xor(less, all), wasm_i32x4_shl(wasm_i32x4_splat(-1), 24));
}

/* Put n pixels in front of white. Those that were there before stay as they are. So the last four can overlap with others. */
STEP void
put_on_white(uint8_t *p, int n)
PROMISE(
	needs(n >= 1 && n <= 2 * MOST_SIDE && object(p, 4 * n))
	writes(whole(p))
)
{
	if (n < 4) {
		uint8_t few[16] = { 0 };
		memcpy(few, p, 4 * n);
		wasm_v128_store(few, on_white(wasm_v128_load(few)));
		memcpy(p, few, 4 * n);
		return;
	}
	const vec colors = SPLAT32(0xffffff);
	for (int i = 0; i < n; i += 16)
	LOOP(writes(i, whole(p)) keeps(i >= 0 && i % 16 == 0 && i <= n + 15) lessens(n + 15 - i))
	{
		if (i + 16 <= n) {
			/* Nothing at all in front of it, or only opaque pixels */
			vec some = wasm_i64x2_const_splat(0), all = wasm_i64x2_const_splat(-1);
#pragma clang loop unroll(full)
			for (int k = 0; k < 4; k++)
			COUNTS(k, 4, some, all)
			{
				const vec v = wasm_v128_load(p + 4 * i + 16 * k);
				some = wasm_v128_or(some, v);
				all = wasm_v128_and(all, v);
			}
			if (!wasm_v128_any_true(some)) {
#pragma clang loop unroll(full)
				for (int k = 0; k < 4; k++)
				COUNTS(k, 4, whole(p))
					wasm_v128_store(p + 4 * i + 16 * k, wasm_i64x2_const_splat(-1));
				continue;
			}
			if (all_ones(wasm_v128_or(all, colors)))
				continue;
		}
#pragma clang loop unroll(full)
		for (int k = 0; k < 16; k += 4)
		LOOP(writes(k, whole(p)) keeps(k >= 0 && k % 4 == 0 && k <= 16) lessens(16 - k))
		{
			uint8_t *const four = p + 4 * smaller(i + k, n - 4);
			wasm_v128_store(four, on_white(wasm_v128_load(four)));
		}
	}
}

/* ---- From samples to levels ----
 *
 * The transform has 16 bits for each number. times() returns products times 2^-15,
 * rounded to the nearest number. Its second operand is always positive. Every value fits for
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

/* The steps of quality 50 in the standard (T.81, tables K.1 and K.2), in rows: for brightness and
 * for colors. We have our own, see find_steps(). These say how much a file may lose. */
static const uint8_t STANDARD[2][SQUARE] = {
	{
		16, 11, 10, 16, 24, 40, 51, 61, 12, 12, 14, 19, 26, 58, 60, 55,
		14, 13, 16, 24, 40, 57, 69, 56, 14, 17, 22, 29, 51, 87, 80, 62,
		18, 22, 37, 56, 68, 109, 103, 77, 24, 35, 55, 64, 81, 104, 113, 92,
		49, 64, 78, 87, 103, 121, 120, 101, 72, 92, 95, 98, 112, 100, 103, 99,
	}, {
		17, 18, 24, 47, 99, 99, 99, 99, 18, 21, 26, 66, 99, 99, 99, 99,
		24, 26, 56, 99, 99, 99, 99, 99, 47, 66, 99, 99, 99, 99, 99, 99,
		99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99,
		99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99,
	},
};

/* The step of the standard for a quality, times 20 */
static int
standard_step(int color, int i, int quality)
{
	const int step = STANDARD[color][i], scaled = quality < 50 ? 1000 * step / quality : 2 * step * (100 - quality) / 5;
	return scaled < 20 ? 20 : smaller(scaled, 20 * 255);
}

/* How much brighter or darker a square may get, times 10: 1 level, and 0.1 more for each step of
 * the quality below 100, but at least 1.5 */
static int
allowance(int quality)
{
	return quality > 95 ? 15 : 110 - quality;
}

/* So much more than half a step of the standard may be left out, in hundredths. Then no square loses
 * more than 1.75 allowances beyond such halves. These are just below the most that the worst
 * square allows for each quality. The narrowest places are 96, 6 and 3. */
static int
left_out(int color, int quality, int halved)
{
	if (color)
		return halved || quality < 40 ? 1600 : quality < 95 ? 65 + 28 * (95 - quality) : 65;
	return 860;
}

/* Division by the steps: level = (strength * factor >> 15) * shift >> 15, both rounded.
 * The first quotient is 32768 / shift times as large as the level. Up to `none`, the
 * level is left out, and up to `weak` if no other one is near it. */
typedef struct {
	int16_t factor[SQUARE], shift[SQUARE], none[SQUARE], weak[SQUARE];
	int16_t eight[SQUARE];         /* times the step */
	/* Only for brightness: squares with samples behind white and black. A strength times `scale`,
	 * >> 15, is 16 times the wave, as T.81 has it. Each may lose half a step of the standard, here
	 * 16 times `half`. `mean` is how far the first one may be off, times 16, and `rest` is the
	 * sum of the squares of all that waves may lose beyond their halves, times 256. */
	int16_t scale[SQUARE], half[SQUARE];
	int mean, rest;
} Division;

/* The steps are in rows, those of the division in the order of the transform. */
static void
prepare_division(Division *d, const uint8_t *steps, int color, int quality, int halved)
PROMISE(
	needs(object(d, sizeof(Division)) && object(steps, SQUARE) && (color == 0 || color == 1) && quality >= 1 && quality <= 100)
	writes(*d)
	gives(d->mean >= 0 && d->mean <= 11 * 128 && d->rest >= 0 && d->rest <= 1 << 23)
)
{
	/* A square may get darker or brighter by the allowance, and beyond half steps it may lose 1.75
	 * of it. Samples are up to 0.52 from the exact brightness. That counts twice for the losses,
	 * because the waves of the picture differ by it, too. A decoder rounds by up to 0.5. What
	 * square_stays() calculates is precise to 0.45 for a wave, as the root of the mean square, and
	 * to 0.3 for the first one, which is 8 times the mean. */
	const double least = 0.175 * allowance(quality) - 2 * 0.52 - 0.5 - 0.45;
	const int mean = (int) (128 * (0.1 * allowance(quality) - 0.52 - 0.5 - 0.3 / 8)), rest = (int) (256 * SQUARE * least * least);
	const double extra = left_out(color, quality, halved) / 100.;
	for (int i = 0; i < SQUARE; i++)
	COUNTS(i, SQUARE, *d)
	{
		const int place = i % 8 * 8 + i / 8, step = steps[place], fine = step < 3;
		const double whole = ACROSS[i / 8] * DOWN[i % 8] * step;
		/* The largest factor that fits in 16 bits. The quotient is at least 24, so
		 * the shift is at most 2048. */
		const int more = smaller(bit_length((unsigned) (32767.5 / 32768 * whole) | 1) - 1, 14);
		d->factor[i] = (int16_t) lrint(32768. * (1 << more) / whole);
		d->shift[i] = (int16_t) (32768 >> more);
		/* Fine waves need the most bits, and nobody sees them. Steps of 1 and 2 are for
		 * pictures which should lose nothing. */
		d->eight[i] = 8 * step;
		const int standard = standard_step(color, place, quality);
		const double own = 0.5 + 0.1 * (i / 8 + i % 8) / 14, may = (standard / 40. + extra) / step, most = may > 0.5 ? may : 0.5;
		const double low = fine ? 0.5 : own < most ? own : most;
		/* More than a half never becomes 0, so each level that isn't left out has a code. */
		d->none[i] = (int16_t) (low * (1 << more));
		d->weak[i] = (int16_t) ((fine ? low : own + 0.12 < most ? own + 0.12 : most) * (1 << more));
		if (color)
			continue;
		d->scale[i] = (int16_t) (16 * 32768 * step / whole + 0.5);
		d->half[i] = (int16_t) (i ? 2 * standard / 5 : 0);
	}
	d->mean = mean;
	d->rest = rest;
}

/* Eight waves down for all columns. Samples are from 0 to 255 here, and x[0]
 * loses their middle. */
INLINE void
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

/* A strength divided by its step. In `kept`: 0 for a
 * level that is left out, -1 for a weak one, and -2 for all others */
INLINE vec
divided(vec v, const Division *d, int j, vec *kept)
{
	v = times(v, load_now(d->factor + SIDE * j));
	IN_ORDER(v);
	if (kept) {
		const vec size = wasm_i16x8_abs(v);
		kept[j] = wasm_i16x8_add(wasm_i16x8_gt(size, load_now(d->none + SIDE * j)), wasm_i16x8_gt(size, load_now(d->weak + SIDE * j)));
		IN_ORDER(kept[j]);
	}
	return times(v, load_now(d->shift + SIDE * j));
}
#define DIVIDED(v, d, j) (divides ? divided(v, d, j, kept) : (v))

/* The same across, after a transposition, and the division by the steps. Without that,
 * the results are strengths. */
INLINE void
transform_across(vec *x, int divides, const Division *d, vec *kept)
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

INLINE void
columns_of(vec *x, const uint8_t *samples, size_t stride)
{
#pragma clang loop unroll(full)
	for (int j = 0; j < SIDE; j++)
		x[j] = wasm_u16x8_load8x8(samples + stride * j);
	transform_down(x);
	transpose(x);
}

/* The levels of a block with 16 bits: x[wave across][wave down] */
INLINE void
levels_of(vec *x, const uint8_t *samples, size_t stride, const Division *d, vec *kept)
{
	columns_of(x, samples, stride);
	transform_across(x, 1, d, kept);
}

INLINE void
strengths_of(vec *x, const uint8_t *samples, size_t stride)
{
	columns_of(x, samples, stride);
	transform_across(x, 0, NULL, NULL);
}

/* The levels which come from one of four vectors, with 16 places each. The first
 * level is the mean, and becomes 0. */
#define FROM(v, place) ((place) && (place) >> 4 == (v) ? (place) & 15 : -1)
#define PLACES(v, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p) NOW8( \
	FROM(v, a), FROM(v, b), FROM(v, c), FROM(v, d), FROM(v, e), FROM(v, f), FROM(v, g), FROM(v, h), \
	FROM(v, i), FROM(v, j), FROM(v, k), FROM(v, l), FROM(v, m), FROM(v, n), FROM(v, o), FROM(v, p))
#define ALL_PLACES(v, ...) PLACES(v, __VA_ARGS__)
#define PART(v, order) pick(by_place[v], ALL_PLACES(v, order))
#define IN_ORDER_OF_FILE(j) ( \
	(j) == 0 ? wasm_v128_or(wasm_v128_or(PART(0, ORDER_0), PART(1, ORDER_0)), PART(2, ORDER_0)) : \
	(j) == 1 ? wasm_v128_or(wasm_v128_or(PART(0, ORDER_1), PART(1, ORDER_1)), wasm_v128_or(PART(2, ORDER_1), PART(3, ORDER_1))) : \
	(j) == 2 ? wasm_v128_or(wasm_v128_or(PART(0, ORDER_2), PART(1, ORDER_2)), wasm_v128_or(PART(2, ORDER_2), PART(3, ORDER_2))) : \
	wasm_v128_or(wasm_v128_or(PART(1, ORDER_3), PART(2, ORDER_3)), PART(3, ORDER_3)))

/* A quarter of what is in four vectors by place */
INLINE vec
quarter_of(const vec *by_place, int j)
{
	return IN_ORDER_OF_FILE(j);
}

INLINE void
to_bytes(vec *out, const vec *x)
{
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++) {
		out[i] = wasm_i8x16_narrow_i16x8(x[2 * i], x[2 * i + 1]);
		IN_ORDER(out[i]);
	}
}

/* Store the levels of a block, and note which ones are at least 1 and 2. Those that are
 * left out stay among the levels, but nobody looks at them. Returns the largest ones. */
INLINE vec
store_levels(int8_t *levels, uint64_t *ones, uint64_t *twos, const vec *x, const vec *kept)
{
	vec most = wasm_i64x2_const_splat(0), by_place[4], kept_by_place[4];
	uint32_t some[2] = { 0 }, strong[2] = { 0 }, two[2] = { 0 };
	to_bytes(by_place, x);
	to_bytes(kept_by_place, kept);
	const vec to_two = SAME8(126), next = SAME8(1);
#pragma clang loop unroll(full)
	for (int j = 0; j < 4; j++) {
		vec part = quarter_of(by_place, j);
		IN_ORDER(part);
		wasm_v128_store(levels + 16 * j, part);
		part = wasm_i8x16_abs(part);
		most = wasm_u8x16_max(most, part);
		IN_ORDER(most);
		two[j / 2] |= (uint32_t) wasm_i8x16_bitmask(wasm_i8x16_add(part, to_two)) << 16 * (j & 1);
		part = quarter_of(kept_by_place, j);
		IN_ORDER(part);
		some[j / 2] |= (uint32_t) wasm_i8x16_bitmask(part) << 16 * (j & 1);
		strong[j / 2] |= (uint32_t) wasm_i8x16_bitmask(wasm_i8x16_add(part, next)) << 16 * (j & 1);
	}
	/* A weak level needs the most bits if it stands alone between zeros. */
	const uint64_t all = some[0] | (uint64_t) some[1] << 32, fine = strong[0] | (uint64_t) strong[1] << 32;
	*ones = all & (fine | all << 1 | all >> 1 | all << 2 | all >> 2);
	*twos = two[0] | (uint64_t) two[1] << 32;
	return most;
}

/* Do all samples of a block have the same value? */
INLINE int
is_flat(const uint8_t *samples, size_t stride)
{
	/* Most blocks with something in them already differ in their first row, which is one number here. */
	const uint64_t first = load64(samples);
	if (first != rotate_left(first, 8))
		return 0;
	vec all = wasm_i64x2_const_splat(0);
	const vec same = wasm_i64x2_splat(first);
#pragma clang loop unroll(full)
	for (int j = 1; j < SIDE; j += 2) {
		const vec one = wasm_v128_load64_zero(samples + stride * j);
		all = wasm_v128_or(all, wasm_v128_xor(j == 7 ? wasm_i64x2_shuffle(one, same, 0, 2) : wasm_v128_load64_lane(samples + stride * (j + 1), one, 1), same));
	}
	return !wasm_v128_any_true(all);
}

/* The levels of n blocks, at most 32. Returns a bit for each block with a large
 * one, that of the last block is the lowest. */
/* Proof: any-loads; unwind columns_of.0:9 transpose.0:5 transpose.1:5 transpose.2:5 to_bytes.0:5 store_levels.0:5 is_flat.0:5 */
STEP uint32_t
find_levels(const Blocks *b, int from, int n, const uint8_t *samples, size_t stride, const Division *d)
PROMISE(
	needs(object(b, sizeof(Blocks)) && COUNT(b) && n >= 1 && n <= CHUNK && from >= 0 && from <= b->count - n && stride <= MOST_SIDE)
	needs(LEVELS(b) && MASK(b, 0) && MASK(b, 1) && MEANS(b))
	needs(object(samples, 7 * stride + SIDE * n) && object(d, sizeof(Division)))
	writes(whole(b->levels), whole(b->masks[0]), whole(b->masks[1]), whole(b->means))
	gives(returned >> (n - 1) <= 1)
)
{
	int8_t *levels = b->levels + SQUARE * from;
	uint64_t *ones = b->masks[0] + from, *twos = b->masks[1] + from;
	int16_t *means = b->means + from;
	uint32_t large = 0;
	WALKS(samples);
	WALKS(levels);
	WALKS(ones);
	WALKS(twos);
	WALKS(means);
	for (; n; n--, samples += SIDE, levels += SQUARE, ones++, twos++, means++)
	LOOP(
		writes(n, samples, levels, ones, twos, means, large, whole(b->levels), whole(b->masks[0]), whole(b->masks[1]), whole(b->means))
		keeps(n >= 0 && n <= entered(n) && WALKED(samples, SIDE * (entered(n) - n)) && WALKED(levels, SQUARE * (entered(n) - n)))
		keeps(n >= 0 && n <= entered(n) && WALKED(ones, 8 * (entered(n) - n)) && WALKED(twos, 8 * (entered(n) - n)) && WALKED(means, 2 * (entered(n) - n)))
		keeps(n >= 0 && n <= entered(n) && (n == entered(n) ? large == 0 : large >> (entered(n) - n - 1) <= 1))
		lessens(n)
	)
	{
		AGAIN(samples);
		AGAIN(levels);
		AGAIN(ones);
		AGAIN(twos);
		AGAIN(means);
		if (is_flat(samples, stride)) {
			/* Only a mean, as the transform would have it. All waves are 0. */
			const vec mean = times(times(wasm_i16x8_splat((int16_t) (256 * samples[0] - 32768)), load_now(d->factor)), load_now(d->shift));
			wasm_v128_store16_lane(means, mean, 0);
			*ones = *twos = 0;
			large *= 2;
			continue;
		}
		vec x[SIDE], kept[SIDE];
		levels_of(x, samples, stride, d, kept);
		wasm_v128_store16_lane(means, x[0], 0);
		const vec most = store_levels(levels, ones, twos, x, kept);
		const uint32_t found = wasm_i8x16_bitmask(wasm_i8x16_add(most, SAME8(128 - LARGE)));
		large = 2 * large + ((found + 0xffff) >> 16);
	}
	return large;
}

/* Find the large ones among 16 levels from this place on, and take their sign and
 * lowest bits from the exact ones. */
static void
mark_large(int8_t *levels, const int16_t *exact, int from)
PROMISE(
	needs(object(levels, SQUARE) && object(exact, 2 * SQUARE) && from >= 0 && from <= SQUARE - 16)
	writes(whole(levels))
)
{
	const vec size = wasm_i8x16_abs(wasm_v128_load(levels + from));
	for (unsigned left = wasm_i8x16_bitmask(wasm_i8x16_add(size, SAME8(128 - LARGE))); left; left &= left - 1)
	LOOP(writes(left, whole(levels)) keeps(left <= 0xffff) lessens(left))
	{
		const int k = from + __builtin_ctz(left), level = exact[PLACE[k]], amount = LARGE | (abs(level) & 3);
		levels[k] = level < 0 ? -amount : amount;
	}
}

/* Levels with more than 7 bits lost some of them on their way to bytes. Find
 * them again. */
/* Proof: any-loads; unwind columns_of.0:9 transpose.0:5 transpose.1:5 transpose.2:5 keep_large.0:9 keep_large.1:5 */
STEP void
keep_large(const Blocks *b, int i, const uint8_t *samples, size_t stride, const Division *d)
PROMISE(
	needs(object(b, sizeof(Blocks)) && COUNT(b) && i >= 0 && i < b->count && stride <= MOST_SIDE)
	needs(LEVELS(b) && LARGE_ONES(b) && object(samples, 7 * stride + SIDE) && object(d, sizeof(Division)))
	writes(whole(b->levels), whole(b->large))
)
{
	int8_t *const levels = b->levels + SQUARE * i;
	int16_t *const exact = b->large + SQUARE * i;
	vec x[SIDE];
	levels_of(x, samples, stride, d, NULL);
	for (int j = 0; j < SIDE; j++)
		wasm_v128_store(exact + SIDE * j, x[j]);
	for (int from = 0; from < SQUARE; from += 16)
		mark_large(levels, exact, from);
}

/* ---- Whiter than white ----
 *
 * Decoders turn samples above 255 into 255, and those below 0 into 0. So where a
 * picture is white or black, all values behind that are right, too. Text on white
 * paper needs fewer and smaller levels with them: its waves don't have to end at the
 * paper. The best values are what the levels stand for already. */
enum { BEHIND = 15 };              /* the most that a sample goes behind white or black */

/* Which of these blocks have white or black next to something else? The bit of the last
 * one is the lowest. There are samples for an even number of them. */
/* Proof: any-loads; unwind find_edges.0:9 */
STEP uint32_t
find_edges(const uint8_t *samples, size_t stride, int n)
PROMISE(
	needs(n >= 1 && n <= CHUNK && stride <= MOST_SIDE && object(samples, 7 * stride + SIDE * ((n + 1) & ~1)))
	writes()
	gives(returned >> (n - 1) <= 1)
)
{
	const vec white = wasm_i8x16_const_splat(-1), black = wasm_i8x16_const_splat(0);
	uint32_t edges = 0;
	for (int i = 0; i < n; i += 2)
	LOOP(writes(i, edges) keeps(i >= 0 && i % 2 == 0 && i <= n + 1 && (i < 32 ? edges >> i == 0 : 1)) lessens(n + 1 - i))
	{
		vec most = wasm_v128_load(samples + SIDE * i), least = most;
#pragma clang loop unroll(full)
		for (int j = 1; j < SIDE; j++) {
			const vec row = wasm_v128_load(samples + SIDE * i + stride * j);
			most = wasm_u8x16_max(most, row);
			least = wasm_u8x16_min(least, row);
		}
		/* A half of it is all ones if each column has such a sample, and 0 if none has one. */
		const vec some_white = wasm_i8x16_eq(most, white), all_white = wasm_i8x16_eq(least, white);
		const vec some_black = wasm_i8x16_eq(least, black), all_black = wasm_i8x16_eq(most, black);
		const vec none = wasm_i64x2_const_splat(0), all = wasm_i64x2_const_splat(-1);
		const vec at_white = wasm_v128_or(wasm_i64x2_eq(some_white, none), wasm_i64x2_eq(all_white, all));
		const vec at_black = wasm_v128_or(wasm_i64x2_eq(some_black, none), wasm_i64x2_eq(all_black, all));
		edges |= (uint32_t) (~wasm_i64x2_bitmask(wasm_v128_and(at_white, at_black)) & 3) << i;
	}
	/* Reverse them. What is behind the last block goes away. */
	edges = (edges >> 1 & 0x55555555) | (edges & 0x55555555) << 1;
	edges = (edges >> 2 & 0x33333333) | (edges & 0x33333333) << 2;
	edges = (edges >> 4 & 0x0f0f0f0f) | (edges & 0x0f0f0f0f) << 4;
	return __builtin_bswap32(edges) >> (CHUNK - n);
}

/* Waves back to values, for all columns: cos(k * pi / 16) / 2, times 2^15. This doesn't
 * have to be precise, and also not right for large values, see values_behind(). */
INLINE void
waves_back(vec *v)
{
	const vec c4 = SAME16(11585), c2 = SAME16(15137), c6 = SAME16(6270);
	const vec c1 = SAME16(16069), c3 = SAME16(13623), c5 = SAME16(9102), c7 = SAME16(3196);
	const vec a = times(wasm_i16x8_add(v[0], v[4]), c4), b = times(wasm_i16x8_sub(v[0], v[4]), c4);
	const vec c = wasm_i16x8_add(times(v[2], c2), times(v[6], c6)), d = wasm_i16x8_sub(times(v[2], c6), times(v[6], c2));
	const vec e[4] = { wasm_i16x8_add(a, c), wasm_i16x8_add(b, d), wasm_i16x8_sub(b, d), wasm_i16x8_sub(a, c) };
	const vec o[4] = {
		wasm_i16x8_add(wasm_i16x8_add(times(v[1], c1), times(v[3], c3)), wasm_i16x8_add(times(v[5], c5), times(v[7], c7))),
		wasm_i16x8_sub(wasm_i16x8_sub(times(v[1], c3), times(v[3], c7)), wasm_i16x8_add(times(v[5], c1), times(v[7], c5))),
		wasm_i16x8_add(wasm_i16x8_sub(times(v[1], c5), times(v[3], c1)), wasm_i16x8_add(times(v[5], c7), times(v[7], c3))),
		wasm_i16x8_add(wasm_i16x8_sub(times(v[1], c7), times(v[3], c5)), wasm_i16x8_sub(times(v[5], c3), times(v[7], c1))),
	};
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++) {
		v[i] = wasm_i16x8_add(e[i], o[i]);
		v[7 - i] = wasm_i16x8_sub(e[i], o[i]);
	}
}

/* The sum of four numbers with 32 bits. All of our sums fit, but the proof of the memory doesn't know that. */
INLINE int
sum_of(vec v)
{
	v = wasm_i32x4_add(v, wasm_i64x2_shuffle(v, v, 1, 0));
	return (int) ((uint32_t) wasm_i32x4_extract_lane(v, 0) + (uint32_t) wasm_i32x4_extract_lane(v, 1));
}

/* Eight times such values, at most 128 of them, to strengths. These values have no middle, and most of the
 * rounding goes away if they are larger. */
INLINE void
strengths_behind(vec *x)
{
	transform_down(x);
	x[0] = wasm_i16x8_add(x[0], SAME16(16384));
	transpose(x);
	transform_across(x, 0, NULL, NULL);
#pragma clang loop unroll(full)
	for (int j = 0; j < SIDE; j++)
		x[j] = wasm_i16x8_shr(wasm_i16x8_add(x[j], SAME16(4)), 3);
}

/* How far white and black samples go behind these if they become what the first levels stand
 * for: 0 to BEHIND for white, 0 to -BEHIND for black, and 0 for all others. Each of these
 * values is right, so it doesn't matter how precise they are. Returns whether there are others
 * than 0. */
INLINE int
values_behind(vec *x, const vec *strengths, const uint8_t *samples, size_t stride, const Division *d)
{
#pragma clang loop unroll(full)
	for (int j = 0; j < SIDE; j++)
		x[j] = wasm_i16x8_mul(divided(strengths[j], d, j, NULL), load_now(d->eight + SIDE * j));
	waves_back(x);
	transpose(x);
	waves_back(x);
	vec any = wasm_i64x2_const_splat(0);
#pragma clang loop unroll(full)
	for (int j = 0; j < SIDE; j++) {
		const vec now = wasm_u16x8_load8x8(samples + stride * j), value = wasm_i16x8_shr(x[j], 3), none = wasm_i64x2_const_splat(0);
		const vec above = wasm_i16x8_min(wasm_i16x8_max(wasm_i16x8_sub(value, SAME16(127)), none), SAME16(BEHIND));
		const vec below = wasm_i16x8_max(wasm_i16x8_min(wasm_i16x8_add(value, SAME16(128)), none), SAME16(-BEHIND));
		x[j] = wasm_v128_or(wasm_v128_and(above, wasm_i16x8_eq(now, SAME16(255))), wasm_v128_and(below, wasm_i16x8_eq(now, none)));
		any = wasm_v128_or(any, x[j]);
	}
	return wasm_v128_any_true(any);
}

/* The same with sums of 32 bits, so each number is rounded only once in both directions. Numbers have
 * to be from -16384 to 16384 for them. */
INLINE void
values_of(vec *v)
{
#define BOTH(a, b) NOW16(a, b, a, b, a, b, a, b)
#define SUMS(pair, a, b) wasm_i32x4_dot_i16x8(pair, BOTH(a, b))
	vec sums[SIDE][2];
#pragma clang loop unroll(full)
	for (int i = 0; i < 2; i++) {
#define PAIR(a, b) (i ? wasm_i16x8_shuffle(v[a], v[b], 4, 12, 5, 13, 6, 14, 7, 15) : wasm_i16x8_shuffle(v[a], v[b], 0, 8, 1, 9, 2, 10, 3, 11))
		const vec x04 = PAIR(0, 4), x26 = PAIR(2, 6), x13 = PAIR(1, 3), x57 = PAIR(5, 7), half = wasm_i32x4_const_splat(16384);
		const vec a = wasm_i32x4_add(SUMS(x04, 11585, 11585), half), b = wasm_i32x4_add(SUMS(x04, 11585, -11585), half);
		const vec c = SUMS(x26, 15137, 6270), d = SUMS(x26, 6270, -15137);
		const vec e[4] = { wasm_i32x4_add(a, c), wasm_i32x4_add(b, d), wasm_i32x4_sub(b, d), wasm_i32x4_sub(a, c) };
		const vec o[4] = {
			wasm_i32x4_add(SUMS(x13, 16069, 13623), SUMS(x57, 9102, 3196)), wasm_i32x4_add(SUMS(x13, 13623, -3196), SUMS(x57, -16069, -9102)),
			wasm_i32x4_add(SUMS(x13, 9102, -16069), SUMS(x57, 3196, 13623)), wasm_i32x4_add(SUMS(x13, 3196, -9102), SUMS(x57, 13623, -16069)),
		};
#pragma clang loop unroll(full)
		for (int j = 0; j < 4; j++) {
			sums[j][i] = wasm_i32x4_shr(wasm_i32x4_add(e[j], o[j]), 15);
			sums[7 - j][i] = wasm_i32x4_shr(wasm_i32x4_sub(e[j], o[j]), 15);
		}
	}
#pragma clang loop unroll(full)
	for (int j = 0; j < SIDE; j++)
		v[j] = wasm_i16x8_narrow_i32x4(sums[j][0], sums[j][1]);
}

/* What eight waves lose beyond their halves, if they are `off` by so much, without a sign. No wave
 * may lose more than it has. The squares of 64 such numbers have a sum with 31 bits. */
INLINE vec
losses(vec off, vec wave, const Division *d, int j)
{
	const vec may = wasm_u16x8_min(wasm_i16x8_abs(wave), load_now(d->half + SIDE * j));
	return wasm_u16x8_min(wasm_u16x8_sub_sat(off, may), SAME16(4095));
}

INLINE vec
add_squares(vec sum, vec v)
{
	return wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(v, v));
}

/* Eight times the waves that the file gets with these levels. Weak ones that stand alone are left out. */
INLINE void
file_waves(vec *y, const vec *x, const vec *kept, const Division *d)
{
	int8_t levels[SQUARE];
	int16_t coded[SQUARE];
	uint64_t ones, twos;
	store_levels(levels, &ones, &twos, x, kept);
	ones |= 1;
	for (int i = 0; i < SQUARE; i++)
		coded[PLACE[i]] = (int16_t) -(int) (ones >> i & 1);
#pragma clang loop unroll(full)
	for (int j = 0; j < SIDE; j++)
		y[j] = wasm_v128_and(wasm_i16x8_mul(x[j], load_now(d->eight + SIDE * j)), wasm_v128_load(coded + SIDE * j));
}

/* Eight times what is behind white and black in the values of these waves. Returns 0 if it isn't known, because
 * some numbers on the way are too large. No real square has such numbers. */
INLINE int
waves_behind(vec *y)
{
	values_of(y);
	vec most = wasm_i64x2_const_splat(0);
#pragma clang loop unroll(full)
	for (int j = 0; j < SIDE; j++)
		most = wasm_u16x8_max(most, wasm_i16x8_abs(y[j]));
	const int small = !wasm_v128_any_true(wasm_u16x8_ge(most, SAME16(16384)));
	transpose(y);
	values_of(y);
#pragma clang loop unroll(full)
	for (int j = 0; j < SIDE; j++) {
		const vec none = wasm_i64x2_const_splat(0);
		const vec above = wasm_i16x8_min(wasm_i16x8_max(wasm_i16x8_sub_sat(y[j], SAME16(8 * 127 + 4)), none), SAME16(8 * BEHIND));
		const vec below = wasm_i16x8_max(wasm_i16x8_min(wasm_i16x8_add_sat(y[j], SAME16(8 * 128 + 4)), none), SAME16(-8 * BEHIND));
		y[j] = wasm_v128_or(above, below);
	}
	return small;
}

/* Does a square with these levels neither get too bright or dark, nor lose too much? A decoder shows
 * 255 for each larger value, so any of these may take the place of a white sample, and it's the
 * same for black. So a square is right if some values that look the same are near enough. */
/* Proof: any-loads; unwind transpose.0:5 transpose.1:5 transpose.2:5 square_stays.0:9 square_stays.1:9 square_stays.2:9 file_waves.0:65 file_waves.1:9 waves_behind.0:9 waves_behind.1:9 values_of.0:5 values_of.1:3 values_of.2:9 strengths_behind.0:9 to_bytes.0:5 store_levels.0:5 is_flat.0:5 */
STEP int
square_stays(const vec *x, const vec *kept, const vec *strengths, const Division *d)
PROMISE(
	needs(object(x, sizeof(vec) * SIDE) && object(kept, sizeof(vec) * SIDE) && object(strengths, sizeof(vec) * SIDE) && object(d, sizeof(Division)))
	writes()
)
{
	_Static_assert(SQUARE * 4095 * 4095 < 0x7fffffff, "the sums fit");
	/* First the values of the levels themselves. The waves say enough about them. A weak level may
	 * still be left out, so the worse of both ways counts. */
	vec wave[SIDE], off[SIDE], sum = wasm_i64x2_const_splat(0);
	const vec none = sum;
#pragma clang loop unroll(full)
	for (int j = 0; j < SIDE; j++) {
		wave[j] = times(strengths[j], load_now(d->scale + SIDE * j));
		off[j] = wasm_i16x8_shl(wasm_i16x8_mul(x[j], load_now(d->eight + SIDE * j)), 1);
		/* The mean is always there, whatever `kept` says about it. */
		const vec zeros = wasm_i16x8_eq(kept[j], none), gone = j ? zeros : wasm_i16x8_replace_lane(zeros, 0, 0);
		const vec with = wasm_i16x8_abs(wasm_i16x8_sub_sat(wasm_v128_andnot(off[j], gone), wave[j]));
		const vec without = wasm_v128_and(wasm_i16x8_abs(wave[j]), wasm_i16x8_eq(kept[j], wasm_i64x2_const_splat(-1)));
		sum = add_squares(sum, losses(wasm_u16x8_max(with, without), wave[j], d, j));
	}
	int mean = wasm_i16x8_extract_lane(wasm_i16x8_sub_sat(off[0], wave[0]), 0);
	if (sum_of(sum) <= d->rest && abs(mean) <= d->mean)
		return 1;
	/* Only levels that the file gets count from here on. */
	vec y[SIDE];
	file_waves(y, x, kept, d);
	sum = none;
	for (int j = 0; j < SIDE; j++) {
		off[j] = wasm_i16x8_sub_sat(wasm_i16x8_shl(y[j], 1), wave[j]);
		sum = add_squares(sum, losses(wasm_i16x8_abs(off[j]), wave[j], d, j));
	}
	const int fits = sum_of(sum) <= d->rest;
	/* Then those without what is behind white and black, or with only a part of it. That
	 * is a sum of waves, too, see push_behind(). */
	const int known = waves_behind(y);
	strengths_behind(y);
	sum = none;
	for (int j = 0; j < SIDE; j++) {
		y[j] = times(y[j], load_now(d->scale + SIDE * j));
		sum = add_squares(sum, losses(wasm_i16x8_abs(wasm_i16x8_sub_sat(off[j], y[j])), wave[j], d, j));
	}
	if (!known || sum_of(sum) > d->rest)
		return 0;
	/* If both ways don't lose too much, all values between them don't, either. So the mean may also
	 * be between both. */
	mean = wasm_i16x8_extract_lane(off[0], 0);
	const int other = mean - wasm_i16x8_extract_lane(y[0], 0);
	return abs(other) <= d->mean || (fits && (abs(mean) <= d->mean || (mean < 0) != (other < 0)));
}

/* The levels of a block whose white and black samples are behind these by an eighth of x, if they fit and the block is right. wanted:
 * the strengths that it should have */
INLINE int
pushed_levels(vec *x, vec *kept, const vec *strengths, const vec *wanted, const Division *d)
{
	/* The strengths of a sum are the sums of the strengths. */
	strengths_behind(x);
	vec most = wasm_i64x2_const_splat(0), lost = most;
#pragma clang loop unroll(full)
	for (int j = 0; j < SIDE; j++) {
		const vec sum = wasm_i16x8_add_sat(strengths[j], x[j]);
		lost = wasm_v128_or(lost, wasm_v128_xor(sum, wasm_i16x8_add(strengths[j], x[j])));
		x[j] = divided(sum, d, j, kept);
		most = wasm_i16x8_max(most, wasm_i16x8_abs(j ? x[j] : wasm_i16x8_replace_lane(x[j], 0, 0)));
	}
	/* The first levels stay if a new one needs more bits, or if a strength doesn't fit any more.
	 * That is so for the mean of a block that is nearly black. The mean has its own place, so it
	 * may be large. */
	if (wasm_v128_any_true(wasm_v128_or(lost, wasm_i16x8_gt(most, SAME16(LARGE - 1)))))
		return 0;
	/* The same if the block gets too bright or dark, or loses too much. */
	return square_stays(x, kept, wanted, d);
}

/* Find new levels for a block with an edge. beyond: how far some samples should be behind white and black, or NULL */
/* Proof: any-loads; unwind transpose.0:5 transpose.1:5 transpose.2:5 push_behind.0:9 push_behind.1:9 push_behind.2:9 push_behind.3:9 push_behind.4:9 pushed_levels.0:9 values_behind.0:9 values_behind.1:9 waves_back.0:5 strengths_behind.0:9 to_bytes.0:5 store_levels.0:5 columns_of.0:9 */
STEP void
push_behind(const Blocks *b, int i, const uint8_t *samples, const int8_t *beyond, size_t stride, const Division *d)
PROMISE(
	needs(object(b, sizeof(Blocks)) && COUNT(b) && i >= 0 && i < b->count && stride <= MOST_SIDE)
	needs(LEVELS(b) && MASK(b, 0) && MASK(b, 1) && MEANS(b) && object(samples, 7 * stride + SIDE) && object(d, sizeof(Division)))
	needs(beyond == NULL || object(beyond, 7 * stride + SIDE))
	writes(whole(b->levels), whole(b->masks[0]), whole(b->masks[1]), whole(b->means))
)
{
	/* Without any wave, there is nothing that could end at an edge. */
	if (!b->masks[0][i])
		return;
	vec strengths[SIDE], x[SIDE], kept[SIDE];
	strengths_of(strengths, samples, stride);
	int right = 0;
	if (beyond) {
		/* Samples that should be behind white or black go there, or farther if the first levels do. */
		vec far[SIDE], wanted[SIDE];
#pragma clang loop unroll(full)
		for (int j = 0; j < SIDE; j++) {
			far[j] = wasm_i16x8_extend_low_i8x16(wasm_v128_load64_zero(beyond + stride * j));
			wanted[j] = wasm_i16x8_shl(far[j], 3);
		}
		strengths_behind(wanted);
#pragma clang loop unroll(full)
		for (int j = 0; j < SIDE; j++)
			wanted[j] = wasm_i16x8_add_sat(strengths[j], wanted[j]);
		values_behind(x, wanted, samples, stride, d);
#pragma clang loop unroll(full)
		for (int j = 0; j < SIDE; j++)
			x[j] = wasm_i16x8_shl(wasm_v128_bitselect(far[j], x[j], wasm_i16x8_eq(x[j], wasm_i64x2_const_splat(0))), 3);
		right = pushed_levels(x, kept, strengths, wanted, d);
	}
	if (!right) {
		if (!values_behind(x, strengths, samples, stride, d))
			return;
#pragma clang loop unroll(full)
		for (int j = 0; j < SIDE; j++)
			x[j] = wasm_i16x8_shl(x[j], 3);
		if (!pushed_levels(x, kept, strengths, strengths, d))
			return;
	}
	wasm_v128_store16_lane(b->means + i, x[0], 0);
	store_levels(b->levels + SQUARE * i, b->masks[0] + i, b->masks[1] + i, x, kept);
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
/* Proof: any-loads; unwind find_fourth.0:5 */
STEP void
find_fourth(const Blocks *b)
PROMISE(
	needs(object(b, sizeof(Blocks)) && COUNT(b) && LEVELS(b) && MASK(b, 0) && MASK(b, 2))
	writes(whole(b->masks[2]))
)
{
	for (int i = 0; i < b->count; i++)
	COUNTS(i, b->count, whole(b->masks[2]))
	{
		vec size[4];
		for (int j = 0; j < 4; j++)
			size[j] = wasm_i8x16_abs(wasm_v128_load(b->levels + SQUARE * i + 16 * j));
		/* Without any wave, the levels are still those of another row. */
		b->masks[2][i] = b->masks[0][i] ? reach(size, SPLAT8(124)) : 0;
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
/* No function gets more tokens of 32 bits, or twice as many of 16 bits. */
enum { MOST_AT_ONCE = 2392 };

/* ---- Scans ---- */

typedef struct {
	enum { MEANS, FIRST, LAST, EVERYTHING } type;
	int component;                 /* if it's only one */
	int from, to;                  /* the levels, in the order of the file */
	int low;                       /* this many last bits come later */
} Plan;

enum { MOST_SCANS = 10, GRAY = MOST_SCANS - 1 };
#define PLAN(p) ((p)->type >= MEANS && (p)->type <= EVERYTHING && (p)->component >= 0 && (p)->component < COMPONENTS && \
	(p)->from >= 0 && (p)->from <= (p)->to && (p)->to < SQUARE && (p)->low >= 0 && (p)->low <= 2 && \
	(((p)->type != FIRST && (p)->type != LAST) || (p)->from >= 1) && ((p)->type != LAST || (p)->low <= 1))

typedef struct {
	uint32_t counts[KINDS];        /* of each kind of tokens */
	Output tokens;
	int before[COMPONENTS];        /* the last means */
	int run;                       /* blocks that ended without a token for it */
	int colored;                   /* only in the place GRAY: the file needs colors, see is_gray_smaller() */
} Scan;

#ifdef CBMC
#include "proofs/memory/jpeg-kinds.h"
#endif

static Meaning
meaning_of(int kind, int type)
PROMISE(
	needs(kind >= 0 && kind < KINDS) writes()
	gives(KIND_MATCH(kind, type, returned))
)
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

#define TOKEN_SIZE(type) ((type) == LAST ? 4 : 2)

#ifdef CBMC
#include "proofs/memory/jpeg-tally.h"
#endif

/* The promise of a function which counts n tokens of this size */
#define COUNTED(counts, t, n, size, shift) PROMISE( \
	needs(object(counts, 4 * KINDS) && (n) >= 0 && (n) <= 2 * MOST_AT_ONCE && object(t, (size) * (n))) \
	needs(object(where, sizeof(*where))) \
	writes(bytes(counts, 4 * KINDS), *where) \
	TALLY_GIVES(t, n, shift, *where, counts) \
)

/* How many of these n tokens there are of each kind */
INLINE void
count(uint32_t *counts, const uint16_t *t, int n, int plain only_proof(, int expected, int *where))
{
	only_proof(TALLY_START();)
	const int all = n;
	(void) all;                    /* only for the proof */
	WALKS(t);
	for (; n >= 4; n -= 4, t += 4)
	LOOP(TALLY_LOOP(2))
	{
		AGAIN(t);
		uint64_t four = load64(t);
		IN_ORDER(four);
		const uint32_t a = (uint32_t) four, b = four >> 32;
		only_proof(TALLY_NEXT(0) TALLY_NEXT(1) TALLY_NEXT(2) TALLY_NEXT(3))
		counts[(a & 0xffff) >> plain]++;
		counts[a >> 16 >> plain]++;
		counts[(b & 0xffff) >> plain]++;
		counts[b >> 16 >> plain]++;
	}
	for (; n; n--)
	LOOP(TALLY_LOOP(2))
	{
		AGAIN(t);
		only_proof(TALLY_NEXT(0))
		counts[*t++ >> plain]++;
	}
	only_proof(*where = latest;)
}

/* Proof: values; tables; separate */
STEP void
count_means(uint32_t *counts, const uint16_t *t, int n only_proof(, int *where))
COUNTED(counts, t, n, 2, 11)
{
	count(counts, t, n, MEAN_PLAIN only_proof(, 11, where));
}

/* Proof: values; tables; separate */
STEP void
count_tokens(uint32_t *counts, const uint16_t *t, int n only_proof(, int *where))
COUNTED(counts, t, n, 2, 8)
{
	count(counts, t, n, PLAIN only_proof(, 8, where));
}

/* Proof: values; tables; separate */
STEP void
count_everything(uint32_t *counts, const uint16_t *t, int n only_proof(, int *where))
COUNTED(counts, t, n, 2, 7)
{
	count(counts, t, n, LESS_PLAIN only_proof(, 7, where));
}

/* Proof: values; tables; separate */
STEP void
count_last(uint32_t *counts, const uint32_t *t, int n only_proof(, int *where))
COUNTED(counts, t, n, 4, 23)
{
	only_proof(const int expected = 23; TALLY_START();)
	const int all = n;
	(void) all;                    /* only for the proof */
	WALKS(t);
	for (; n >= 2; n -= 2, t += 2)
	LOOP(TALLY_LOOP(4))
	{
		AGAIN(t);
		uint64_t two = load64(t);
		IN_ORDER(two);
		only_proof(TALLY_NEXT(0) TALLY_NEXT(1))
		counts[(uint32_t) two >> MORE_KIND]++;
		counts[two >> (32 + MORE_KIND)]++;
	}
	if (n) {
		AGAIN(t);
		only_proof(TALLY_NEXT(0))
		counts[*t >> MORE_KIND]++;
	}
	only_proof(*where = latest;)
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
	const int size = bit_length(run | 1) - 1;
	return put(t, size << 4, run - (1 << size), size, PLAIN);
}

/* The same as a token of 32 bits */
INLINE uint32_t
run_token(int run)
{
	const int size = bit_length(run | 1) - 1;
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

#ifdef CBMC
#include "proofs/memory/jpeg-tokens.h"
#endif

/* A level with more than 15 zeros in front of it, or with more bits. Returns
 * the number of tokens. */
/* Proof: values; separate; unwind put_rare_level.0:4 */
STEP int
put_rare_level(uint16_t *t, const Blocks *b, int at, int zeros, int set)
PROMISE(
	needs(object(t, 2 * (zeros / 16 + 2)) && zeros >= 0 && zeros < SQUARE && set >= 0 && set <= 256)
	needs(object(b, sizeof(Blocks)) && COUNT(b) && LEVELS(b) && LARGE_ONES(b) && at >= 0 && at < SQUARE * b->count)
	writes(bytes(t, 2 * (zeros / 16 + 2)))
	gives(returned >= 1 && returned <= before(zeros) / 16 + 2)
	TOKEN_GIVES(TOKEN_SAYS(t, 7, set, before(zeros), returned, TOKEN_AT(b, at)))
)
{
	int n = 0;
	for (; zeros > 15; zeros -= 16)
		t[n++] = (set | ZEROS) << LESS_PLAIN;
	const int level = b->levels[at];
	return (int) (put_level(t + n, set | zeros << 4, 0, abs(level) < LARGE ? level : b->large[at / SQUARE * SQUARE + PLACE[at % SQUARE]], LESS_PLAIN) - t);
}

#ifdef CBMC
#include "proofs/memory/jpeg-issued.h"
#endif

/* The levels of a block for a scan with everything. There are up to two tokens
 * for each place, and one for the end. Returns their number. */
enum { MOST_TOKENS = 2 * SQUARE + 1 };
/* Proof: values; separate; parts 4 */
INLINE int
put_levels(uint16_t *t, const Blocks *b, int block, int set only_proof(, Issued *issued))
PROMISE(
	needs(object(t, 2 * MOST_TOKENS) && (set == 0 || set == 256))
	needs(object(b, sizeof(Blocks)) && COUNT(b) && LEVELS(b) && LARGE_ONES(b) && MASK(b, 0) && block >= 0 && block < b->count)
	needs(object(issued, sizeof(*issued)))
	writes(bytes(t, 2 * MOST_TOKENS), *issued)
	gives(returned >= 0 && returned <= MOST_TOKENS)
	TOKEN_GIVES(ISSUE_FINISHED(t, b, block, set, ISSUE_ALL(b, block), returned, issued->selected, issued->ends))
)
{
	uint64_t mask = b->masks[0][block] & ~(uint64_t) 1;
	const int8_t *const levels = b->levels + SQUARE * block;
	int place = 1, n = 0;
	only_proof(const uint64_t all = ISSUE_ALL(b, block); Observation which = { 0 }; issued->ends[0] = 0;)
#define LEFT(mask, place) ((place) >= 1 && (place) <= SQUARE && ((place) == SQUARE ? (mask) == 0 : ((mask) & (((uint64_t) 1 << ((place) & 63)) - 1)) == 0))
	for (;;)
	LOOP(
		writes(mask, place, n, bytes(t, 2 * MOST_TOKENS), which, *issued)
		keeps(LEFT(mask, place) && n >= 0 && n <= 2 * place)
		keeps(ISSUE_RANGE(all, mask, place, n))
		keeps(ISSUE_SO_FAR(t, b, block, set, all, place, n, which))
		keeps(ISSUE_CHAIN(place, n, which, issued->ends))
		lessens(mask)
	)
	{
		for (; mask; mask &= mask - 1)
		LOOP(
			writes(mask, place, n, bytes(t, 2 * MOST_TOKENS), which, *issued)
			keeps(ISSUE_RANGE(all, mask, place, n))
			keeps(ISSUE_SO_FAR(t, b, block, set, all, place, n, which))
			keeps(ISSUE_CHAIN(place, n, which, issued->ends))
			keeps(LEFT(mask, place) && n >= 0 && n <= 2 * place && mask <= entered(mask))
			lessens(mask)
		)
		{
			const int k = __builtin_ctzll(mask), zeros = k - place, token = LEVEL_TOKENS[(uint8_t) levels[k]];
			if (zeros > 15 || !token)
				break;
			only_proof(const int from = n;)
			t[n++] = token + (zeros << (4 + LESS_PLAIN)) + (set << LESS_PLAIN);
			only_proof(if (ISSUE_MATCH(k, from, n)) which = (Observation) { k, place - 1, from, n, 0 };)
			only_proof(issued->ends[k] = (uint8_t) n;)
			place = k + 1;
		}
		if (!mask)
			break;
		/* With this call inside of the loop above, V8 would keep all values on the stack. */
		const int k = __builtin_ctzll(mask);
		only_proof(const int from = n;)
		n += put_rare_level(t + n, b, SQUARE * block + k, k - place, set);
		only_proof(if (ISSUE_MATCH(k, from, n)) which = (Observation) { k, place - 1, from, n, 0 };)
		only_proof(issued->ends[k] = (uint8_t) n;)
		place = k + 1;
		mask &= mask - 1;
	}
	only_proof(which.next = place; issued->selected = which;)
	if (place < SQUARE)
		t[n++] = set << LESS_PLAIN;
	return n;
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
_Static_assert(MOST_AT_ONCE == TOKENS, "the functions that count tokens need this earlier");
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
#define LIST(l) (object(l, sizeof(List)) && (l)->count >= 0 && (l)->count <= ENTRIES && \
	(l)->own_count >= 0 && (l)->own_count <= (l)->count && (l)->end_count >= 0 && (l)->end_count <= CHUNK)
/* A run before and after some more blocks */
#define RUN(run) ((run) >= 0 && (run) <= MOST_RUN - CHUNK)
#define LONGER_RUN(run) ((run) >= 0 && (run) <= MOST_RUN)

/* The places of the ones in a byte */
#define IS_ONE(b, n, j) (((b) >> (j) & 1) && __builtin_popcount((b) & ((1 << (j)) - 1)) == (n))
#define ONE(b, n) (IS_ONE(b, n, 0) ? 0 : IS_ONE(b, n, 1) ? 1 : IS_ONE(b, n, 2) ? 2 : IS_ONE(b, n, 3) ? 3 : \
	IS_ONE(b, n, 4) ? 4 : IS_ONE(b, n, 5) ? 5 : IS_ONE(b, n, 6) ? 6 : 7)
#define ONES(b) { ONE(b, 0), ONE(b, 1), ONE(b, 2), ONE(b, 3), ONE(b, 4), ONE(b, 5), ONE(b, 6), ONE(b, 7) }
#define ONES4(b) ONES(b), ONES((b) + 1), ONES((b) + 2), ONES((b) + 3)
#define ONES16(b) ONES4(b), ONES4((b) + 4), ONES4((b) + 8), ONES4((b) + 12)
#define ONES64(b) ONES16(b), ONES16((b) + 16), ONES16((b) + 32), ONES16((b) + 48)
static const uint8_t ORDERS[256][8] = { ONES64(0), ONES64(64), ONES64(128), ONES64(192) };

#ifdef CBMC
#include "proofs/memory/jpeg-groups.h"
#endif

/* Store the numbers of the ones in a byte, plus these eight. Returns how many
 * there are. */
/* Proof: separate */
INLINE int
add_ones(uint8_t *to, unsigned byte, uint64_t more)
PROMISE(
	needs(object(to, 8) && byte <= 255)
	writes(bytes(to, 8))
	gives(returned == __builtin_popcount(byte) && returned >= 0 && returned <= SIDE)
	gives(!GROUP_RANGE(more) || GROUP_WRITTEN(to, byte, more, GROUP_BIT))
)
{
	store64(to, load64(ORDERS[byte]) + more);
	return __builtin_popcount(byte);
}

/* Which blocks have levels with tokens, and which ones end with such a level */
typedef struct {
	uint32_t some, full;
} Kinds;
#define KINDS_OF(k, n) ((k).some >> ((n) - 1) <= 1)

#ifdef CBMC
#include "proofs/memory/jpeg-blocks.h"
#endif

/* Find the groups of 8 places which have levels in this band, and add the
 * place for an end to all blocks where it's needed. Levels in `others` don't
 * have a token. Returns the number of groups. */
/* Proof: values; separate; no-tables; parts 6; batch 24 */
STEP int
find_groups(List *l, const uint64_t *masks, const uint64_t *others, int n, uint64_t band, uint64_t front, Kinds *kinds)
PROMISE(
	needs(n >= 1 && n <= CHUNK && object(l, sizeof(List)) && object(masks, 8 * (n + 1)) && object(others, 8 * (n + 1)) && object(kinds, sizeof(Kinds)))
	writes(ALL(l->group), ALL(l->mask), ALL(l->own_mask), *kinds)
	gives(returned >= 0 && returned <= GROUPS && KINDS_OF(*kinds, n))
	LIST_GIVES(LIST_BLOCK >= n || LIST_MASKS(l, masks, others, band, front, LIST_BLOCK))
	LIST_GIVES(LIST_BLOCK >= n || LIST_FLAGS(masks, others, band, kinds->some, kinds->full, LIST_BLOCK))
	LIST_GIVES(LIST_BLOCK < n || (((kinds->some | kinds->full) >> LIST_BLOCK) & 1) == 0)
)
{
	const vec bands = wasm_i64x2_splat((int64_t) band), fronts = wasm_i64x2_splat((int64_t) front), zero = wasm_i64x2_const_splat(0);
	int groups = 0;
	uint32_t none = 0, full = 0;
	uint64_t numbers = 0;
	only_proof(int inspected = 0, reserved = 0;)
#pragma clang loop vectorize(disable) unroll(disable)
	for (int i = 0; i < n; i += 2)
	LOOP(
		writes(i, groups, none, full, numbers, inspected, reserved, ALL(l->group), ALL(l->mask), ALL(l->own_mask))
		keeps(i >= 0 && i % 2 == 0 && i <= n + 1 && groups >= 0 && groups <= SIDE * i)
		keeps(((uint64_t) (none | full) >> i) == 0)
		keeps(numbers == GROUP_OFFSET(i) && groups == reserved && inspected == (i < n ? i : n))
		keeps(LIST_BLOCK >= i || LIST_MASKS(l, masks, others, band, front, LIST_BLOCK))
		keeps(LIST_BLOCK >= i || LIST_FLAGS(masks, others, band, ~none, full, LIST_BLOCK))
		lessens(n + 1 - i)
	)
	{
		vec v = wasm_v128_and(wasm_v128_load(masks + i), bands), own = wasm_v128_andnot(v, wasm_v128_load(others + i));
		const vec empty = wasm_i64x2_eq(own, zero), end = wasm_v128_andnot(fronts, empty);
		none |= (uint32_t) wasm_i64x2_bitmask(empty) << i;
		full |= (uint32_t) wasm_i64x2_bitmask(own) << i;
		v = wasm_v128_or(v, end);
		wasm_v128_store(l->mask + i, v);
		wasm_v128_store(l->own_mask + i, wasm_v128_or(own, end));
		const uint32_t used = ~wasm_i8x16_bitmask(wasm_i8x16_eq(v, zero));
		groups += add_ones(l->group + groups, used & 255, numbers);
		if (i + 1 < n)
			groups += add_ones(l->group + groups, used >> 8 & 255, numbers + 0x0808080808080808);
		numbers += 0x1010101010101010;
	}
	const uint32_t all = (uint32_t) (((uint64_t) 1 << n) - 1);
	*kinds = (Kinds) { ~none & all, full & all };
	only_proof(__CPROVER_assert(inspected == n && reserved == groups, "the final group count covers exactly the real squares");)
	return groups;
}

#ifdef CBMC
#include "proofs/memory/jpeg-list-groups.h"
#endif

#ifdef CBMC
#undef add_ones
#endif

/* Put the levels of these groups on the list. */
/* Proof: values; separate */
STEP void
list_groups(List *l, const int8_t *levels, int groups)
PROMISE(
	needs(object(l, sizeof(List)) && groups >= 0 && groups <= GROUPS && object(levels, SQUARE * CHUNK))
	writes(ALL(l->place), ALL(l->level), l->count)
	gives(l->count >= 0 && l->count <= SIDE * groups)
)
{
	const uint8_t *const mask = (const uint8_t *) l->mask;
	int count = 0;
	only_proof(int next = 0, filled = 0;)
#pragma clang loop unroll(disable)
	for (int i = 0; i < groups; i++)
	LOOP(
		writes(i, count, next, filled, ALL(l->place), ALL(l->level))
		keeps(i == next && count == filled)
		keeps(i >= 0 && i <= groups && count >= 0 && count <= SIDE * i)
		lessens(groups - i)
	)
	{
		only_proof(
			const int at = 8 * l->group[next] + GROUP_PLACE;
			const unsigned selected = (uint8_t) (l->mask[at / SQUARE] >> (at % SQUARE & ~7));
			const int pos = filled + GROUP_BEFORE(selected);
			const int8_t was = l->level[GROUP_ENTRY];
			const uint8_t code = l->place[FRONT + GROUP_ENTRY];
		)
		const int number = l->group[i];
		const unsigned some = mask[number];
		const vec order = wasm_v128_load64_zero(ORDERS[some]);
		wasm_v128_store64_lane(l->level + count, pick(wasm_v128_load64_zero(levels + 8 * number), order), 0);
		wasm_v128_store64_lane(l->place + FRONT + count, wasm_i8x16_add(order, wasm_i8x16_splat((int8_t) (8 * number))), 0);
		count += __builtin_popcount(some);
		only_proof(
			__CPROVER_assert(count == filled + __builtin_popcount(selected),
				"each listed group contributes its set bits exactly once");
			__CPROVER_assert(!GROUP_SELECTED(selected) || (pos < count && GROUP_MATCH(l, pos, levels, at)),
				"each set bit appends its signed source level and byte position in order");
			__CPROVER_assert(GROUP_STAYS(l, filled, was, code), "a group keeps all earlier levels and places");
			filled = count;
			next++;
		)
	}
	l->count = count;
	only_proof(__CPROVER_assert(next == groups && l->count == filled, "the final entry count includes every group");)
}

#ifdef CBMC
#include "proofs/memory/jpeg-notes.h"
#endif

/* Note the ends of no block, which don't need a token, and those of several
 * ones. `run` blocks ended before the first of these. */
/* Proof: values; separate; z3 */
STEP void
note_ends(List *l, Kinds k, int run)
PROMISE(
	needs(object(l, sizeof(List)) && k.some != 0 && RUN(run))
	writes(ALL(l->ends), l->end_count)
	gives(l->end_count >= 0 && l->end_count <= CHUNK)
	NOTE_GIVES(l->end_count == NOTE_COUNT(k, run))
	NOTE_GIVES(NOTE_INITIAL(l, k, run))
)
{
	const int first = __builtin_ctz(k.some);
	int number = 0, block = first;
	l->ends[0] = (uint32_t) (run + first) << 16;
	l->end_count = run + first != 1;
	only_proof(
		int at = NOTE_FIRST(k), tokens = 0;
		__CPROVER_assert(block == at && l->end_count == (NOTE_TOP(k, run) != 1) && NOTE_INITIAL(l, k, run),
			"the first run counts the earlier blocks and the empty prefix");
	)
	/* The block before these has no level, or the last one. */
	for (uint32_t left = k.some & (k.some - 1) & ~((k.some & ~k.full) << 1); left; left &= left - 1)
	LOOP(
		writes(left, number, block, at, tokens, ALL(l->ends), l->end_count)
		keeps((left & ~(k.some & (k.some - 1))) == 0 && block >= 0 && block < CHUNK && number >= 0 && number <= SQUARE * block)
		keeps(l->end_count >= 0 && (left ? l->end_count <= __builtin_ctz(left | 1u << 31) : l->end_count <= CHUNK))
		keeps(left == (NOTE_NEXT(k) & ~NOTE_THROUGH(block)))
		keeps(block >= first && at == block && tokens == number && NOTE_INITIAL(l, k, run))
		keeps(l->end_count + __builtin_popcount(left) == NOTE_COUNT(k, run))
		lessens(left)
	)
	{
		const int i = __builtin_ctz(left), before = 31 - __builtin_clz(k.some & (((uint32_t) 1 << i) - 1));
		only_proof(
			const int record = l->end_count;
			const uint32_t earlier = l->ends[NOTE_PICK];
			__CPROVER_assert(i > block && NOTE_FOLLOWS(k, i, before),
				"the previous block is the last one with a sign before this end");
		)
		while (block < i)
		LOOP(
			writes(block, number, at, tokens)
			keeps(block <= i && block >= 0 && number >= 0 && number <= SQUARE * block)
			keeps(at == block && tokens == number)
			lessens(i - block)
		)
		{
			number += __builtin_popcountll(l->own_mask[block++]);
			only_proof(
				__CPROVER_assert(number == tokens + __builtin_popcountll(l->own_mask[at]) && block == at + 1,
					"each block advances the end index by its number of tokens");
				tokens = number;
				at++;
			)
		}
		l->ends[l->end_count++] = (uint32_t) (i - before - (k.full >> before & 1)) << 16 | number;
		only_proof(
			__CPROVER_assert(at == i && l->end_count == record + 1 && (l->ends[record] & 65535) == (uint32_t) tokens &&
				(l->ends[record] >> 16) == (uint32_t) NOTE_BLOCKS(k, i, before),
				"the record has the right token index and pending blocks");
			__CPROVER_assert(NOTE_PICK >= record || l->ends[NOTE_PICK] == earlier, "all earlier run records remain in place");
		)
	}
}

#ifdef CBMC
#include "proofs/memory/jpeg-full-list.h"
#endif

/* Make a list for n blocks of a band which goes up to the last level. *run
 * becomes the number of blocks which end after the last token. */
/* Proof: values; separate; z3 */
STEP void
list_levels(List *l, const int8_t *levels, const uint64_t *masks, const uint64_t *others, int n, int from, int *run)
PROMISE(
	needs(object(l, sizeof(List)) && n >= 1 && n <= CHUNK && from >= 1 && from < SQUARE && object(run, sizeof(int)) && RUN(*run))
	needs(object(levels, SQUARE * CHUNK) && object(masks, 8 * (n + 1)) && object(others, 8 * (n + 1)))
	writes(ALL(l->group), ALL(l->mask), ALL(l->own_mask), ALL(l->place), ALL(l->level), l->count, ALL(l->ends), l->end_count, *run)
	gives(l->count >= 0 && l->count <= ENTRIES && l->end_count >= 0 && l->end_count <= CHUNK && LONGER_RUN(*run))
)
{
	Kinds k;
	only_proof(
		Kinds seen = { 0 };
		const int prior = *run;
		int found = -1, placed = 0, noted = 0;
	)
	list_groups(l, levels, find_groups(l, masks, others, n, ~(uint64_t) 0 << from, (uint64_t) 1 << (from - 1), &k));
	l->end_count = 0;
	if (!k.some) {
		*run += n;
		only_proof(__CPROVER_assert(placed && !noted && !seen.some && !l->end_count && *run == prior + n,
			"a chunk without its own signs extends the run without emitting ends");)
		return;
	}
	note_ends(l, k, *run);
	const int last = 31 - __builtin_clz(k.some);
	*run = n - last - (k.full >> last & 1);
	only_proof(
		__CPROVER_assert(noted && LAST_OCCUPIED(seen, last, n),
			"the last occupied square separates the emitted ends from the pending run");
		__CPROVER_assert(*run == n - 1 - last + !(seen.full & (1u << (last & 31))),
			"include the last occupied square in the run only when it has a tail");
		__CPROVER_assert(l->end_count == NOTE_COUNT(seen, prior) && NOTE_INITIAL(l, seen, prior),
			"the list retains the initial end and the count from all occupied squares");
	)
}

#ifdef CBMC
#undef find_groups
#undef list_groups
#undef note_ends
#endif

#ifdef CBMC
#include "proofs/memory/jpeg-short-list.h"
#endif

/* The same for places 1 to 8. Here, blocks often have the last level, and ends
 * of no block don't get an entry. */
/* Proof: values; separate */
STEP void
list_low_levels(List *l, const int8_t *levels, const uint64_t *masks, int n, int *run_before)
PROMISE(
	needs(object(l, sizeof(List)) && n >= 1 && n <= CHUNK && object(run_before, sizeof(int)) && RUN(*run_before))
	needs(object(levels, SQUARE * CHUNK) && object(masks, 8 * n))
	writes(ALL(l->place), ALL(l->level), l->count, ALL(l->ends), l->end_count, *run_before)
	gives(l->count >= 0 && l->count <= ENTRIES && l->end_count >= 0 && l->end_count <= CHUNK && LONGER_RUN(*run_before))
	gives(l->place[FRONT - 1] == 255 && l->count <= 9 * n && l->end_count <= n && *run_before <= before(*run_before) + n)
)
{
	uint8_t *const place = l->place + FRONT;
	int8_t *const level = l->level;
	int count = 0, ends = 0, run = *run_before;
	only_proof(int square = 0, written = 0, records = 0, pending = *run_before;)
	vec places = wasm_i8x16_const_splat(0);
	place[-1] = 255;
#pragma clang loop vectorize(disable) unroll(disable)
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, count, ends, run, places, square, written, records, pending, ALL(l->place), ALL(l->level), ALL(l->ends))
		keeps(i >= 0 && i <= n && count >= 0 && count <= 9 * i && ends >= 0 && ends <= i && run >= 0 && run <= MOST_RUN - CHUNK + i)
		keeps(square == i && count == written && ends == records && run == pending)
		keeps(place[-1] == 255 && places.l[0] == SHORT_PLACES(i) && run <= entered(run) + i)
		lessens(n - i)
	)
	{
		only_proof(
			const unsigned bits = (masks[square] & 510) / 2;
			const int has = bits != 0, with_end = has && pending, with_record = has && pending > 1;
			const int target = written + with_end + SHORT_PREFIX(bits);
			const uint8_t old_pos = place[SHORT_SLOT];
			const int8_t old_level = level[SHORT_SLOT];
			const uint32_t old_end = l->ends[SHORT_END];
		)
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
		only_proof(
			__CPROVER_assert(count == written + with_end + __builtin_popcount(bits) && ends == records + with_record,
				"only an occupied short square can have a leading end and a long run record");
			__CPROVER_assert(!with_end || (place[written] == (uint8_t) (square * 8 - 1) && level[written] == 0),
				"the short end lies before the first coefficient of the square");
			__CPROVER_assert(!with_record || l->ends[records] == ((uint32_t) pending << 16 | written),
				"long short-band runs have their own length and unshifted slot");
			__CPROVER_assert(SHORT_END >= records || l->ends[SHORT_END] == old_end, "a later short run keeps earlier counts");
			__CPROVER_assert(!(bits >> SHORT_BIT & 1) || (target < count && level[target] == levels[SQUARE * square + 1 + SHORT_BIT] &&
				place[target] == 8 * square + SHORT_BIT), "each short coefficient keeps its signed value and compact position");
			__CPROVER_assert(SHORT_STAYS(l, written, old_pos, old_level), "a later short square keeps all earlier entries");
			__CPROVER_assert(run == (!has ? pending + 1 : (bits & 128) ? 0 : 1), "a short square with its last place occupied clears the pending count");
			square++;
			written = count;
			records = ends;
			pending = run;
		)
	}
	l->count = count;
	l->end_count = ends;
	*run_before = run;
	only_proof(__CPROVER_assert(square == n && written == l->count && records == l->end_count && pending == *run_before,
		"the short list returns both lengths and the count after its final square");)
}

#ifdef CBMC
#include "proofs/memory/jpeg-odd.h"
#endif

/* The next odd token from this one on, or n if there is none before that */
/* Proof: values; separate; z3 */
static int
next_odd(const List *l, int i, int n)
PROMISE(
	needs(object(l, sizeof(List)) && i >= 0 && i <= n && n <= ENTRIES)
	writes()
	gives(returned >= i && returned <= n)
	ODD_GIVES(returned == n || ODD_SET(l, returned))
	ODD_GIVES(ODD_CLEAR(l, i, returned))
)
{
	for (; i < n; i = (i | 7) + 1)
	LOOP(
		writes(i)
		keeps(i >= entered(i) && i <= ((n + 7) & -8))
		keeps(ODD_CLEAR(l, entered(i), i))
		lessens(((n + 7) & -8) - i)
	)
	{
		const unsigned bits = l->odd[i / 8] >> i % 8;
		if (bits)
			return smaller(i + __builtin_ctz(bits), n);
	}
	return n;
}

INLINE void
set_odd(List *l, int i)
{
	l->odd[i >> 3] |= 1 << (i & 7);
}

#ifdef CBMC
#include "proofs/memory/jpeg-ends.h"
#endif

/* The blocks of an end with this number, if note_ends() noted it. *next is
 * the first one to look at, and moves on. */
/* Proof: values; separate; z3 */
static int
blocks_of(const List *l, int number, int *next)
PROMISE(
	needs(object(l, sizeof(List)) && l->end_count >= 0 && l->end_count <= CHUNK && object(next, sizeof(int)) && *next >= 0 && *next <= CHUNK)
	writes(*next)
	gives(*next >= 0 && *next <= CHUNK && returned >= 0 && returned <= 0xffff)
	ODD_GIVES(*next >= before(*next) && (*next == before(*next) || *next <= l->end_count))
	ODD_GIVES(END_PASSED(l, before(*next), *next, number))
	ODD_GIVES(*next >= l->end_count || !END_BEFORE(l, *next, number))
	ODD_GIVES(returned == END_BLOCKS(l, *next, number))
)
{
	while (*next < l->end_count && (int) (l->ends[*next] & 0xffff) < number)
	LOOP(
		writes(*next)
		keeps(*next >= entered(*next) && *next <= CHUNK)
		keeps(*next == entered(*next) || *next <= l->end_count)
		keeps(END_PASSED(l, entered(*next), *next, number))
		lessens(CHUNK - *next)
	)
		++*next;
	return *next < l->end_count && (int) (l->ends[*next] & 0xffff) == number ? l->ends[*next] >> 16 : 1;
}

/* The tokens for some blocks. They are either in the list or in a room for
 * TOKENS with 32 bits. */
typedef struct {
	int count, in_room;
} Tokens;

/* The promise of a function that makes them for n blocks and one component */
#define SCAN_TOKENS(s, p, b, first, n, l, room, type_) PROMISE( \
	needs(object(s, sizeof(Scan)) && RUN((s)->run) && object(p, sizeof(Plan)) && PLAN(p) && (p)->type == type_) \
	needs(object(b, sizeof(Blocks)) && COUNT(b) && (n) >= 1 && (n) <= CHUNK && (first) >= 0 && (first) <= (b)->count - (n)) \
	needs(LEVELS(b) && MASK(b, 0) && MASK(b, 1) && MASK(b, 2) && LARGE_ONES(b)) \
	needs(object(l, sizeof(List)) && object(room, 4 * TOKENS)) \
	needs(object(batch, sizeof(TokenBatch))) \
	writes((s)->run, *(l), whole(room), *batch) \
	gives(batch->ready && batch->words == returned.count && batch->pending == (s)->run) \
	gives(batch->joined == (returned.in_room != 0)) \
	gives(LONGER_RUN((s)->run) && returned.count >= 0) \
	gives(returned.count <= (returned.in_room ? (type_ == LAST ? TOKENS : 2 * TOKENS) : ENTRIES + 160)) \
)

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
STEP int
first_kinds(List *l, int low, int front)
PROMISE(
	needs(object(l, sizeof(List)) && l->count >= 0 && l->count <= ENTRIES && low >= 0 && low < 8)
	writes(ALL(l->tokens), ALL(l->odd))
)
{
	const vec zero = wasm_i8x16_const_splat(0), nibble = SPLAT8(15), fronts = wasm_i8x16_splat((int8_t) front);
	uint16_t *const t = (uint16_t *) l->tokens;
	const int n = l->count;
	vec any = zero;
	for (int i = 0; i < n; i += 16)
	LOOP(
		writes(i, any, ALL(l->tokens), ALL(l->odd))
		keeps(i >= 0 && i % 16 == 0 && i <= ENTRIES)
		lessens(ENTRIES - i)
	)
	{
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
		/* Places are half a byte, and then sizes up to 8. */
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
#ifdef CBMC
#include "proofs/memory/jpeg-end-tokens.h"
#endif

/* Proof: values; separate; z3 */
static int
first_ends(List *l)
PROMISE(
	needs(object(l, sizeof(List)) && l->end_count >= 0 && l->end_count <= CHUNK)
	writes(ALL(l->tokens), ALL(l->odd))
	ODD_GIVES(returned == 0 || returned == 1)
	ODD_GIVES(!ODD_WAS(l, ODD_BIT) || ODD_SET(l, ODD_BIT))
	ODD_GIVES(returned || ODD_SET(l, ODD_BIT) == ODD_WAS(l, ODD_BIT))
)
{
	uint16_t *const t = (uint16_t *) l->tokens;
	int odd = 0;
	only_proof(int checked = 0, marked = ODD_SET(l, ODD_BIT), some = 0;)
	for (int i = 0; i < l->end_count; i++)
	LOOP(
		writes(i, odd, checked, marked, some, ALL(l->tokens), ALL(l->odd))
		keeps(i >= 0 && i <= l->end_count && checked == i && some == odd && (odd == 0 || odd == 1))
		keeps(marked == ODD_SET(l, ODD_BIT) && (!entered(marked) || marked) && (odd || marked == entered(marked)))
		lessens(l->end_count - i)
	)
	{
		only_proof(
			const int index = l->ends[checked] & 2047, count = l->ends[checked] >> 16;
			const uint16_t at = END_HALF(l, ODD_BIT);
			const int single = count > 0 && count < 512;
		)
		const int number = l->ends[i] % ENTRIES, blocks = l->ends[i] >> 16;
		if (blocks && blocks <= SHORT_RUN)
			put_run(t + number, blocks);
		else {
			set_odd(l, number);
			odd = 1;
		}
		only_proof(
			__CPROVER_assert(ODD_SET(l, ODD_BIT) == (marked || (!single && index == ODD_BIT)),
				"only an empty or long initial run needs a separate token");
			__CPROVER_assert(single && index == ODD_BIT ? END_RUN_SAYS(END_HALF(l, ODD_BIT), 8, count) : END_HALF(l, ODD_BIT) == at,
				"only the selected initial end becomes the exact block count");
			__CPROVER_assert(odd == (some || !single), "a separate initial end sends the list to the join");
			marked = ODD_SET(l, ODD_BIT);
			some = odd;
			checked++;
		)
	}
	only_proof(__CPROVER_assert(checked == l->end_count, "all exceptional initial ends are examined");)
	return odd;
}

#ifdef CBMC
#undef put_run
#endif

/* The tokens for the level of entry i, which has place k in this block. Returns
 * how many there are. */
/* Proof: values; separate; no-tables; unwind put_odd_level.0:4 */
static int
put_odd_level(uint16_t *t, const List *l, int i, const Blocks *b, int block, int k, int low)
PROMISE(
	needs(object(t, 16) && object(l, sizeof(List)) && i >= 0 && i < ENTRIES && k >= 0 && k < SQUARE && low >= 0 && low <= 2)
	needs(object(b, sizeof(Blocks)) && COUNT(b) && LARGE_ONES(b) && block >= 0 && block < b->count + CHUNK)
	writes(bytes(t, 10))
	gives(returned >= 1 && returned <= 5)
	TOKEN_GIVES(TOKEN_SAYS(t, 8, 0, TOKEN_SKIPPED(l, i), returned, TOKEN_ODD(l, i, b, block, k, low)))
)
{
	const uint8_t *const place = l->place + FRONT;
	int zeros = (place[i] - place[i - 1] - 1) & (SQUARE - 1), n = 0;
	for (; zeros > 15; zeros -= 16)
		t[n++] = ZEROS << PLAIN;
	const int level = abs(l->level[i]) < LARGE ? l->level[i] : b->large[SQUARE * block + PLACE[k]], amount = abs(level) >> low;
	return (int) (put_level(t + n, zeros << 4, 0, level < 0 ? -amount : amount, PLAIN) - t);
}

/* Go on to the block which has entry i. *end is the first entry behind it. */
/* Proof: separate; z3 */
static int
block_with(const List *l, int i, int block, int *end)
PROMISE(
	needs(object(l, sizeof(List)) && block >= 0 && block < CHUNK && object(end, sizeof(int)) && *end >= 0 && *end <= SQUARE * (block + 1))
	writes(*end)
	gives(returned >= block && returned < CHUNK && *end >= 0 && *end <= SQUARE * (returned + 1))
	gives(*end >= before(*end) && *end - before(*end) <= SQUARE * (returned - block))
	gives(*end > i || returned == CHUNK - 1)
	gives(returned == block || (before(*end) <= i && *end - __builtin_popcountll(l->mask[returned]) <= i))
)
{
	only_proof(int square = block, stop = *end;)
	while (i >= *end && block < CHUNK - 1)
	LOOP(
		writes(*end, block, square, stop)
		keeps(block == square && *end == stop)
		keeps(*end >= entered(*end) && *end - entered(*end) <= SQUARE * (block - entered(block)))
		keeps(block == entered(block) || (entered(*end) <= i && *end - __builtin_popcountll(l->mask[block]) <= i))
		keeps(block >= entered(block) && block >= 0 && block < CHUNK && *end >= 0 && *end <= SQUARE * (block + 1))
		lessens(CHUNK - block)
	)
	{
		*end += __builtin_popcountll(l->mask[++block]);
		only_proof(
			__CPROVER_assert(stop <= i && block == square + 1 && *end == stop + __builtin_popcountll(l->mask[square + 1]),
				"advance by precisely the population of the next square");
			square++;
			stop = *end;
		)
	}
	return block;
}

#ifdef CBMC
#include "proofs/memory/jpeg-first-join.h"
#endif

/* Copy the tokens to a room with 2 * TOKENS numbers, with those of odd entries.
 * `first` is the number of the first block. Returns the number of tokens. */
/* Proof: separate; z3 */
STEP int
first_join(const List *l, const Blocks *b, int first, const Plan *p, uint16_t *room only_proof(, int *length))
PROMISE(
	needs(object(l, sizeof(List)) && l->count >= 0 && l->count <= ENTRIES && l->end_count >= 0 && l->end_count <= CHUNK)
	needs(object(b, sizeof(Blocks)) && COUNT(b) && LARGE_ONES(b) && first >= 0 && first < b->count)
	needs(object(p, sizeof(Plan)) && PLAN(p) && object(room, 4 * TOKENS))
	needs(object(length, sizeof(int)))
	writes(whole(room), *length)
	gives(returned == *length)
	gives(returned >= 0 && returned <= 2 * TOKENS)
)
{
	const uint16_t *const tokens = (const uint16_t *) l->tokens;
	const int front = p->from - 1, low = p->to == SIDE;
	only_proof(int written = 0, consumed = 0, finished = 1;)
	int n = 0, done = 0, end = 0, block = 0, last = __builtin_popcountll(l->mask[0]);
	for (int i; (i = next_odd(l, done, l->count)) < l->count;)
	LOOP(
		writes(i, n, done, end, block, last, written, consumed, finished, whole(room))
		keeps(n == written && done == consumed && finished == 1)
		keeps(done >= 0 && done <= l->count && end >= 0 && end <= CHUNK && block >= 0 && block < CHUNK && last >= 0 && last <= SQUARE * (block + 1))
		keeps(done >= 0 && done <= l->count && n >= 0 && n <= 2 * TOKENS && n + (l->count - done) <= 2 * TOKENS - AT_MOST + 5)
		lessens(l->count - done)
	)
	{
		/* This never happens. */
		if (n + l->count - done > 2 * TOKENS - AT_MOST)
			break;
		only_proof(
			const int until = i, small = p->to == 8, code = l->place[FRONT + i];
			const int position = small ? (code & 7) + 1 : code & 63;
			const int level_here = l->level[i] != 0 && position + 1 != p->from;
			int located = small ? code >> 3 : -1, pending = -1;
			finished = 0;
		)
		memcpy(room + n, tokens + done, (i - done) * sizeof(*room));
		n += i - done;
		done = i + 1;
		const int place = l->place[FRONT + i], k = low ? place % SIDE + 1 : place % SQUARE;
		if (!low)
			block = block_with(l, i, block, &last);
		only_proof(__CPROVER_assert(located >= 0 && (small || located == block), "the block cursor describes the current initial slot");)
		if (l->level[i] && k != front)
			n += put_odd_level(room + n, l, i, b, first + (low ? place / SIDE : block), k, p->low);
		else {
			const int blocks = blocks_of(l, i, &end);
			if (blocks)
				n += (int) (put_run(room + n, blocks) - (room + n));
		}
	}
	only_proof(const int until = l->count;)
	memcpy(room + n, tokens + done, (l->count - done) * sizeof(*room));
	only_proof(*length = written;)
	return n + l->count - done;
}

#ifdef CBMC
#undef put_run
#undef blocks_of
#undef put_odd_level
#undef block_with
#undef memcpy
#undef next_odd
#endif

#ifdef CBMC
#include "proofs/memory/jpeg-batches.h"
#endif

/* The first bits of the levels in a band, for n blocks */
/* Proof: separate; z3 */
STEP Tokens
first_tokens(Scan *s, const Plan *p, const Blocks *b, int from, int n, List *l, uint16_t *room only_proof(, TokenBatch *batch))
SCAN_TOKENS(s, p, b, from, n, l, room, FIRST)
{
	static const uint64_t NO_OTHERS[CHUNK + 1];
	only_proof(START_BATCH(NO_OTHERS);)
	const int8_t *const levels = b->levels + SQUARE * from;
	const uint64_t *const masks = b->masks[p->low] + from;
	if (p->to == SIDE)
		list_low_levels(l, levels, masks, n, &s->run);
	else
		list_levels(l, levels, masks, NO_OTHERS, n, p->from, &s->run);
	const int odd = first_kinds(l, p->low, p->from > 1 ? p->from - 1 : NO_FRONT);
	if (!(first_ends(l) | odd))
		return (Tokens) { l->count, 0 };
	only_proof(int length;)
	return (Tokens) { first_join(l, b, from, p, room only_proof(, &length)), 1 };
}

#ifdef CBMC
#undef first_join
#undef first_ends
#undef first_kinds
#undef list_low_levels
#endif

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
STEP int
list_own(List *l, int low)
PROMISE(
	needs(object(l, sizeof(List)) && l->count >= 0 && l->count <= ENTRIES && low >= 0 && low < 8)
	writes(ALL(l->own), ALL(l->last_bits), ALL(l->is_own), ALL(l->string), l->own_count)
	gives(l->own_count >= 0 && l->own_count <= l->count)
)
{
	const vec zero = wasm_i8x16_const_splat(0), one = SPLAT8(1);
	vec before1 = zero, before2 = zero, before4 = zero, before8 = zero, numbers = zero;
	uint16_t *const own = l->own + FRONT, *const last_bits = l->last_bits;
	const int n = l->count;
	int gaps = 0, count = 0;
	own[-1] = 0xff00;
	for (int i = 0; i < n; i += 16)
	LOOP(
		writes(i, count, gaps, before1, before2, before4, before8, numbers,
			ALL(l->own), ALL(l->last_bits), ALL(l->is_own), ALL(l->string))
		keeps(i >= 0 && i % 16 == 0 && i <= ENTRIES && count >= 0 && count <= i && count <= n)
		lessens(ENTRIES - i)
	)
	{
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
		/* Places from 0 to 7, and from 8 to 15 */
		const vec a = wasm_v128_load64_zero(ORDERS[mine & 255]), b = wasm_i8x16_add(wasm_v128_load64_zero(ORDERS[mine >> 8]), SPLAT8(8));
		wasm_v128_store(own + count, zip_low8(pick(place, a), wasm_i8x16_add(a, numbers)));
		wasm_v128_store(last_bits + count, zip_low8(pick(near, a), pick(high, a)));
		count += __builtin_popcount(mine & 255);
		wasm_v128_store(own + count, zip_low8(pick(place, b), wasm_i8x16_add(b, numbers)));
		wasm_v128_store(last_bits + count, zip_low8(pick(near, b), pick(high, b)));
		count += __builtin_popcount(mine >> 8);
		numbers = wasm_i8x16_add(numbers, SPLAT8(16));
		before1 = bits1;
		before2 = bits2;
		before4 = bits4;
		before8 = bits8;
	}
	l->own_count = count;
	return gaps;
}

/* Tokens after a gap of 16 or more entries are odd. last_kinds() only sees
 * numbers modulo 256, and so it would miss some. */
/* Proof: values; separate; z3 */
static void
mark_gaps(List *l)
PROMISE(
	needs(object(l, sizeof(List)) && l->count >= 0 && l->count <= ENTRIES)
	writes(ALL(l->odd))
	ODD_GIVES(!ODD_WAS(l, ODD_BIT) || ODD_SET(l, ODD_BIT))
	ODD_GIVES(ODD_BIT < l->count || ODD_SET(l, ODD_BIT) == ODD_WAS(l, ODD_BIT))
)
{
	int number = 0;
	only_proof(int word = 0, total = 0, marked = ODD_SET(l, ODD_BIT);)
	for (int i = 0; 16 * i < l->count; i++)
	LOOP(
		writes(i, number, word, total, marked, ALL(l->odd))
		keeps(i >= 0 && i <= ENTRIES / 16 && number >= 0 && number <= 16 * i)
		keeps(i == word && total == number && 16 * word < l->count + 16)
		keeps(ODD_SET(l, ODD_BIT) == marked && (!entered(marked) || marked))
		keeps(ODD_BIT < l->count || marked == entered(marked))
		lessens(ENTRIES / 16 - i)
	)
	{
		if (!l->is_own[i])
			set_odd(l, number);
		number += __builtin_popcount(l->is_own[i]);
		only_proof(
			const unsigned mask = l->is_own[word];
			const int change = !mask && ODD_BIT == total;
			__CPROVER_assert(ODD_SET(l, ODD_BIT) == (marked || change),
				"only the next token after an empty group becomes odd");
			__CPROVER_assert(number == total + __builtin_popcount(mask),
				"all signs and ends of this group advance the gap position");
			marked |= change;
			total = number;
			word++;
		)
	}
	only_proof(__CPROVER_assert(16 * word >= l->count, "every partial or whole group is checked for a gap");)
}

/* A token for each of them. It's odd if it had more than MOST_LAST bits, or
 * more than 15 zeros in front of it. Returns whether there are such. */
STEP int
last_kinds(List *l)
PROMISE(
	needs(object(l, sizeof(List)) && l->own_count >= 0 && l->own_count <= ENTRIES)
	writes(ALL(l->tokens), ALL(l->odd))
)
{
	vec any = wasm_i8x16_const_splat(0);
	const int n = l->own_count;
	for (int i = 0; i < n; i += 8)
	LOOP(
		writes(i, any, ALL(l->tokens), ALL(l->odd))
		keeps(i >= 0 && i % 8 == 0 && i <= ENTRIES)
		lessens(ENTRIES - i)
	)
	{
		const vec now = wasm_v128_load(l->own + FRONT + i), before = wasm_v128_load(l->own + FRONT - 1 + i), bits = wasm_v128_load(l->last_bits + i);
		/* Steps to the next place, and to the next entry. The latter is 1 + the number of last bits. */
		const vec steps = wasm_i8x16_sub(now, before), used = wasm_u16x8_shr(steps, 8);
		/* 16 * (places - entries) + entries. A new level follows the end of the
		 * blocks before it, so both numbers are less than 64 for it. They can be
		 * larger for an end, where nobody uses this result. */
		const vec kind = wasm_i16x8_relaxed_dot_i8x16_i7x16(KEPT8(16, -15, 16, -15, 16, -15, 16, -15, 16, -15, 16, -15, 16, -15, 16, -15), steps);
		const vec negative = wasm_i16x8_shr(bits, 15), end = wasm_i16x8_shr(wasm_i16x8_shl(bits, 1), 15);
		/* If `used` is more than 15, the token is odd, and put_new_level() makes it
		 * from the list. */
		const vec all = wasm_v128_or(pick_or_drop(KEPT8(0, 1, 3, 7, 15, 31, 63, 127, -1, -1, -1, -1, -1, -1, -1, -1), used),
			wasm_i16x8_shl(pick_or_drop(KEPT8(0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 7, 15, 31, 63, 127), used), 8));
		/* Both masks are copies of a sign, so all bits of a lane are the same.
		 * A positive level has the bit 1 in front of the last bits. The one of the
		 * entry before it is there already. */
		const vec plain = wasm_v128_and(bits, choose16(wasm_u16x8_shr(all, 1), all, wasm_v128_or(negative, end)));
		const vec kinds = wasm_i16x8_shl(choose16(wasm_i16x8_add(used, SPLAT16(END - 1)), kind, end), MORE_KIND - 16);
		wasm_v128_store(l->tokens + i + 4, zip_high16(plain, kinds));
		wasm_v128_store(l->tokens + i, zip_low16(plain, kinds));
		const vec odd = wasm_v128_or(wasm_i16x8_gt(used, SPLAT16(MOST_LAST + 1)), wasm_v128_andnot(wasm_i16x8_gt(kind, SPLAT16(255)), end));
		l->odd[i / 8] = (uint8_t) wasm_i16x8_bitmask(odd);
		any = wasm_v128_or(any, odd);
	}
	return wasm_v128_any_true(any);
}

/* The tokens for the end of several blocks. Last bits need another one. */
/* Proof: values; separate; z3 */
static int
last_ends(List *l)
PROMISE(
	needs(object(l, sizeof(List)) && l->end_count >= 0 && l->end_count <= CHUNK)
	writes(ALL(l->tokens), ALL(l->odd))
	ODD_GIVES(returned == 0 || returned == 1)
	ODD_GIVES(!ODD_WAS(l, ODD_BIT) || ODD_SET(l, ODD_BIT))
	ODD_GIVES(returned || ODD_SET(l, ODD_BIT) == ODD_WAS(l, ODD_BIT))
)
{
	int odd = 0;
	only_proof(int seen = 0, marked = ODD_SET(l, ODD_BIT), some = 0;)
	for (int i = 0; i < l->end_count; i++)
	LOOP(
		writes(i, odd, seen, marked, some, ALL(l->tokens), ALL(l->odd))
		keeps(i >= 0 && i <= l->end_count && seen == i && some == odd && (odd == 0 || odd == 1))
		keeps(marked == ODD_SET(l, ODD_BIT) && (!entered(marked) || marked) && (odd || marked == entered(marked)))
		lessens(l->end_count - i)
	)
	{
		only_proof(
			const int index = l->ends[seen] & 2047, count = l->ends[seen] >> 16;
			const uint32_t at = l->tokens[ODD_BIT];
			const int direct = count != 0 && l->tokens[index] / (1u << 23) == 256;
		)
		const int number = l->ends[i] % ENTRIES, blocks = l->ends[i] >> 16;
		if (blocks && l->tokens[number] >> MORE_KIND == END)
			l->tokens[number] = run_token(blocks);
		else {
			set_odd(l, number);
			odd = 1;
		}
		only_proof(
			__CPROVER_assert(ODD_SET(l, ODD_BIT) == (marked || (!direct && index == ODD_BIT)),
				"a refinement end with corrections or no blocks needs a separate token");
			__CPROVER_assert(direct && index == ODD_BIT ? END_RUN_SAYS(l->tokens[ODD_BIT], 23, count) : l->tokens[ODD_BIT] == at,
				"only a plain refinement end becomes the exact block count");
			__CPROVER_assert(odd == (some || !direct), "a separate refinement end sends the list to the join");
			marked = ODD_SET(l, ODD_BIT);
			some = odd;
			seen++;
		)
	}
	only_proof(__CPROVER_assert(seen == l->end_count, "all exceptional refinement ends are examined");)
	return odd;
}

#ifdef CBMC
#include "proofs/memory/jpeg-last.h"
#endif

/* The last bits of these entries. Returns the number of tokens. */
#define LAST_BITS(from, to) ((from) < (to) ? ((to) - (from) + MORE_PLAIN - 1) / MORE_PLAIN : 0)
/* Proof: values; separate */
static int
put_last_bits(uint32_t *t, const List *l, int from, int to)
PROMISE(
	needs(object(l, sizeof(List)) && from >= 0 && from <= ENTRIES && to >= 0 && to <= ENTRIES && object(t, 4 * LAST_BITS(from, to)))
	writes(from < to: bytes(t, 4 * ((to - from + 15) / 16)))
	gives(returned == LAST_BITS(from, to))
	LAST_GIVES(LAST_SEQUENCE(t, l, from, to, to, returned))
)
{
	int n = 0;
	only_proof(const int room = 4 * LAST_BITS(from, to);)
	for (int now; from < to; from += now)
	LOOP(
		writes(from, now, n, bytes(t, room))
		keeps(from >= entered(from) && (from <= to || from == entered(from)) && from <= ENTRIES)
		keeps(from >= 0 && n >= 0 && n <= ENTRIES && n + LAST_BITS(from, to) == LAST_BITS(entered(from), to))
		keeps(from >= to || from == entered(from) + 16 * n)
		keeps(LAST_SEQUENCE(t, l, entered(from), from, to, n))
		lessens(to - from)
	)
	{
		now = smaller(to - from, MORE_PLAIN);
		const uint32_t next = (uint32_t) l->string[from / 16] << 16 | l->string[from / 16 + 1];
		t[n++] = (uint32_t) (RAW | (now - 1) << 4) << MORE_KIND | next << from % 16 >> (32 - now);
	}
	return n;
}

/* Go on with entry i until at least 16 zeros have passed, and count them. Returns
 * the first entry which isn't counted yet. */
/* Proof: values; separate; tables */
static int
pass_zeros(const List *l, int i, int to, int *passed)
PROMISE(
	needs(object(l, sizeof(List)) && to >= 0 && to < ENTRIES && i >= 0 && i <= to + 1 && object(passed, sizeof(int)) && *passed >= 0 && *passed < 256)
	writes(*passed)
	gives(returned >= i && returned <= to + 1 && *passed >= 0 && *passed < 256 + 16)
	gives(returned > i || i > to || before(*passed) > 15)
	gives(returned > to || *passed >= 16)
	gives(*passed >= before(*passed))
)
{
	const uint8_t *const place = l->place + FRONT;
	only_proof(int gap_next = i, gap_sum = *passed;)
	for (; *passed < 16 && i <= to; i++)
	LOOP(
		writes(i, *passed, gap_next, gap_sum)
		keeps(i == gap_next && *passed == gap_sum && gap_sum >= entered(*passed))
		keeps(i >= entered(i) && i <= to + 1 && *passed >= 0 && *passed < 256 + 16 && (i > entered(i) || *passed == entered(*passed)))
		lessens(to + 1 - i)
	)
	{
		*passed += (uint8_t) (place[i] - place[i - 1] - 1);
		only_proof(
			__CPROVER_assert(gap_sum < 16 && gap_next <= to && *passed == gap_sum + GAP_STEP(l, i),
				"one entry adds the byte gap before its own position");
			gap_next++;
			gap_sum = *passed;
		)
	}
	return i;
}

#ifdef CBMC
#include "proofs/memory/jpeg-new.h"
#endif

/* A new level, and everything between it and the entry before the first one.
 * Returns the number of tokens. */
/* Proof: values; separate; unwind put_new_level.0:4; parts 4 */
static int
put_new_level(uint32_t *t, const List *l, int from, int to only_proof(, NewPart *record))
PROMISE(
	needs(object(l, sizeof(List)) && from >= 0 && from <= to && to < ENTRIES && object(t, 4 * AT_MOST))
	needs(object(record, sizeof(*record)))
	writes(bytes(t, 4 * AT_MOST), *record)
	gives(returned >= 1 && returned <= AT_MOST)
	LAST_GIVES(NEW_SECTION(t, l, from, to, returned, *record))
)
{
	const uint8_t *const place = l->place + FRONT;
	int zeros = (place[to] - place[from - 1] - (to - from + 1)) & (SQUARE - 1);
	int n = 0;
	only_proof(
		const int start = from;
		int first_bit = start, last_bit = to, written = 0, part = 0, carry = 0;
		*record = (NewPart) { 0 };
		__CPROVER_assert(zeros == NEW_SKIP(l, start, to), "only zeros between entries count in the run");
	)
	for (int next = from, passed = 0; zeros > 15; zeros -= 16, passed -= smaller(passed, 16)) {
		only_proof(__CPROVER_assert(next == first_bit + (part != 0) && passed == carry && part < NEW_RUNS(l, start, to),
			"a long gap begins with its unused zeros");)
		next = pass_zeros(l, next, to, &passed);
		only_proof(last_bit = next - 1; carry = passed < 16 ? 0 : passed - 16;)
		t[n++] = (uint32_t) ZEROS << MORE_KIND;
		n += put_last_bits(t + n, l, from, next - 1);
		from = next - 1;
	}
	only_proof(
		last_bit = to;
		__CPROVER_assert(part == NEW_RUNS(l, start, to) && zeros == NEW_SKIP(l, start, to) % 16,
			"only the remainder precedes the new coefficient");
	)
	t[n++] = (uint32_t) (zeros << 4 | 1) << MORE_KIND | (l->level[to] > 0);
	return n + put_last_bits(t + n, l, from, to);
}

#ifdef CBMC
#undef put_last_bits
#endif

#ifdef CBMC
#include "proofs/memory/jpeg-select.h"
#endif

/* The number of the entry for a token. *word and *before move on. */
/* Proof: values; separate; z3 */
static int
entry_with(const List *l, int number, int *word, int *before)
PROMISE(
	needs(object(l, sizeof(List)) && object(word, sizeof(int)) && object(before, sizeof(int)))
	needs(number >= 0 && number < ENTRIES && *word >= 0 && *word < 4 * CHUNK && *before >= 0 && *before <= number)
	writes(*word, *before)
	gives(returned >= 0 && returned < ENTRIES && *word >= 0 && *word < 4 * CHUNK && *before >= 0 && *before <= number)
	gives(*word >= before(*word) && *before >= before(*before) && *before - before(*before) <= 16 * (*word - before(*word)))
	SELECT_GIVES(!SELECT_SKIPS(l, *word, *before, number))
	SELECT_GIVES(returned / 16 == *word && SELECT_HIT(l, *word, number - *before, returned % 16))
)
{
	int now;
	only_proof(int group = *word, total = *before;)
	while (*word < 4 * CHUNK - 1 && *before + (now = __builtin_popcount(l->is_own[*word])) <= number)
	LOOP(
		writes(now, *word, *before, group, total)
		keeps(*word == group && *before == total && group >= entered(*word) && total >= entered(*before))
		keeps(total - entered(*before) <= 16 * (group - entered(*word)))
		keeps(*word >= 0 && *word < 4 * CHUNK && *before >= 0 && *before <= number)
		lessens(4 * CHUNK - *word)
	)
	{
		*before += now;
		++*word;
		only_proof(
			__CPROVER_assert(SELECT_SKIPS(l, group, total, number) && *before == total + SELECT_COUNT(l, group) && *word == group + 1,
				"the whole group is passed and its tokens are counted");
			total = *before;
			group++;
		)
	}
	only_proof(const unsigned original = SELECT_MASK(l, *word);)
	unsigned bits = l->is_own[*word];
	for (int i = *before; i < number; i++)
	LOOP(
		writes(i, bits)
		keeps(i >= *before && i <= number && bits <= 0xffff)
		keeps(!(bits & ~original) && SELECT_REST(bits))
		keeps(__builtin_popcount(bits) == SELECT_SIZE(i - *before))
		lessens(number - i)
	)
		bits &= bits - 1;
	return 16 * *word + (bits ? __builtin_ctz(bits) : 0);
}

#ifdef CBMC
#include "proofs/memory/jpeg-last-join.h"
#endif

/* Copy the tokens to a room for TOKENS, with those of odd entries. Returns the
 * number of tokens. */
/* Proof: separate; z3 */
STEP int
last_join(const List *l, uint32_t *room)
PROMISE(
	needs(LIST(l) && object(room, 4 * TOKENS))
	writes(whole(room))
	gives(returned >= 0 && returned <= TOKENS - AT_MOST)
)
{
	int n = 0, done = 0, end = 0, word = 0, first = 0;
	only_proof(int consumed = 0, written = 0, finished = 1;)
	for (int i; (i = next_odd(l, done, l->own_count)) < l->own_count;)
	LOOP(
		writes(i, n, done, end, word, first, consumed, written, finished, whole(room))
		keeps(done == consumed && n == written && finished == 1)
		keeps(done >= 0 && done <= l->own_count && end >= 0 && end <= CHUNK && word >= 0 && word < 4 * CHUNK && first >= 0 && (first == 0 || first < done))
		keeps(done >= 0 && done <= l->own_count && n >= 0 && n <= TOKENS && n + (l->own_count - done) <= TOKENS - AT_MOST)
		lessens(l->own_count - done)
	)
	{
		/* This never happens. */
		if (n + l->own_count - done > TOKENS - 2 * AT_MOST)
			break;
		only_proof(
			const int until = i;
			int request = i ? i - 1 : 0, begin_entry = 0, final_entry = 0, pending = -1;
			finished = 0;
		)
		memcpy(room + n, l->tokens + done, (i - done) * sizeof(*room));
		n += i - done;
		done = i + 1;
		const int from = i ? entry_with(l, i - 1, &word, &first) + 1 : 0, to = entry_with(l, i, &word, &first);
		only_proof(__CPROVER_assert(request == i + 1 && from == begin_entry && to == final_entry,
			"a replacement spans from just after its predecessor to the selected entry");)
		if (l->level[to]) {
			only_proof(NewPart record;)
			n += put_new_level(room + n, l, smaller(from, to), to only_proof(, &record));
			continue;
		}
		const int blocks = blocks_of(l, i, &end);
		if (blocks)
			room[n++] = run_token(blocks);
		n += put_last_bits(room + n, l, from, to);
	}
	only_proof(const int until = l->own_count;)
	memcpy(room + n, l->tokens + done, (l->own_count - done) * sizeof(*room));
	only_proof(__CPROVER_assert(consumed == l->own_count && written == n + l->own_count - done,
		"the trailing copy accounts for every slot and output word");)
	return n + l->own_count - done;
}

#ifdef CBMC
#undef put_last_bits
#undef blocks_of
#undef JOIN_LEVEL
#undef put_new_level
#undef entry_with
#undef memcpy
#undef next_odd
#endif

#ifdef CBMC
#define list_own(...) BATCH_OWN(__VA_ARGS__)
#define last_kinds(...) BATCH_KINDS(__VA_ARGS__)
#define mark_gaps(...) BATCH_GAPS(__VA_ARGS__)
#define last_ends(...) BATCH_ENDS(__VA_ARGS__)
#define last_join(...) BATCH_JOIN(__VA_ARGS__)
#define entry_with(...) BATCH_ENTRY(__VA_ARGS__)
#define put_last_bits(...) BATCH_BITS(__VA_ARGS__)
#define memcpy(...) BATCH_COPY(__VA_ARGS__)
#endif

/* One more bit for all levels of n blocks */
/* Proof: separate; z3 */
STEP Tokens
last_tokens(Scan *s, const Plan *p, const Blocks *b, int from, int n, List *l, uint32_t *room only_proof(, TokenBatch *batch))
SCAN_TOKENS(s, p, b, from, n, l, room, LAST)
{
	only_proof(
		START_BATCH(b->masks[p->low + 1] + from);
		int separate_gaps = 0, flush = 0, corrections = 0;
	)
	const int low = p->low;
	list_levels(l, b->levels + SQUARE * from, b->masks[low] + from, b->masks[low + 1] + from, n, p->from, &s->run);
	const int gaps = list_own(l, low);
	int odd = last_kinds(l);
	if (gaps) {
		mark_gaps(l);
		odd = 1;
	}
	const int in_room = last_ends(l) | odd;
	uint32_t *const t = in_room ? room : l->tokens;
	int count = in_room ? last_join(l, room) : l->own_count;
	/* If there are last bits behind the last token, the run ends here. */
	const int last = l->count - 1;
	if (last >= 0 && !(l->is_own[last / 16] >> last % 16 & 1)) {
		int word = 0, first = 0;
		const int from = l->own_count ? entry_with(l, l->own_count - 1, &word, &first) + 1 : 0;
		uint32_t rest[1 + LAST_BITS(0, ENTRIES)];
		rest[0] = run_token(s->run);
		const int more = 1 + put_last_bits(rest + 1, l, from, last + 1);
		memcpy(t + count, rest, more * sizeof(*rest));
		count += more;
		s->run = 0;
	}
	return (Tokens) { count, in_room };
}

#ifdef CBMC
#undef list_levels
#undef list_own
#undef last_kinds
#undef mark_gaps
#undef last_ends
#undef last_join
#undef entry_with
#undef put_last_bits
#undef memcpy
#endif

/* ---- Codes ---- */

/* As in a DHT segment (T.81, B.2.4.2): how many codes there are for each
 * length, and the symbols, those with short codes first */
enum { LONGEST = 16, MOST_DEPTH = 63 };
typedef struct {
	uint8_t count[LONGEST + 1];
	int symbols;
	uint8_t symbol[256];
} Code;
#define CODE(c) ((c).symbols >= 0 && (c).symbols <= 256)

#ifdef CBMC
#include "proofs/memory/jpeg-tree.h"
#endif

/* Huffman's way: join the two rarest ones, until only one is left. The list is
 * sorted, and joined ones only get larger, so the rarest are always at the
 * start of one of both lists. Then find out how many codes have each length.
 * There are at least two symbols, with 256 * count + number each. */
/* Proof: values; separate; z3; unwind find_depths.0:3 */
static void
find_depths(const uint64_t *list, int n, uint32_t *depths)
PROMISE(
	needs(n >= 2 && n <= 257 && object(list, 8 * n) && object(depths, 4 * (MOST_DEPTH + 1)))
	writes(whole(depths))
	gives(depths[TREE_ROW] - before(depths[TREE_ROW]) <= (uint32_t) n)
)
{
	uint32_t joined[256];
	uint8_t above[2][257], depth[256];
	int next[2] = { 0, 0 };
	only_proof(int parent = -1;)
	for (int i = 0; i < n - 1; i++)
	LOOP(
		writes(i, parent, ALL(joined), ALL(above), ALL(next))
		keeps(i >= 0 && i <= n - 1 && next[0] >= 0 && next[0] <= n && next[1] >= 0 && next[1] <= i && next[0] + next[1] == 2 * i)
		keeps((!i || next[1] < i) && TREE_PARENT(i))
		lessens(n - 1 - i)
	)
	{
		uint32_t sum = 0;
		only_proof(uint32_t picked[2] = { 0 };)
		for (int j = 0; j < 2; j++) {
			only_proof(
				const int leaves = next[0], pairs = next[1], take = TREE_FRONT(i), position = next[take];
				picked[j] = take ? joined[pairs] : (uint32_t) (list[leaves] >> 8);
			)
			const int from = next[1] < i && (next[0] == n || list[next[0]] >> 8 > joined[next[1]]);
			sum += from ? joined[next[1]] : (uint32_t) (list[next[0]] >> 8);
			above[from][next[from]++] = i;
			only_proof(
				__CPROVER_assert(TREE_TAKEN(i, j), "the smaller front is consumed once and names its parent");
				if (TREE_Q == take && TREE_ITEM == position) parent = i;
			)
		}
		joined[i] = sum;
		only_proof(__CPROVER_assert(joined[i] == picked[0] + picked[1], "the next queue weight is the sum of the pair");)
	}
	only_proof(__CPROVER_assert(next[0] == n && next[1] == n - 2, "the root is the sole remaining queue entry");)
	depth[n - 2] = 1;
	for (int i = n - 3; i >= 0; i--)
	LOOP(writes(i, ALL(depth)) keeps(i >= -1 && i <= n - 3 && TREE_REACHED(i)) lessens(i + 1))
		depth[i] = depth[above[1][i]] + 1;
	only_proof(const uint32_t start = depths[TREE_ROW]; unsigned hits = 0;)
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, hits, whole(depths))
		keeps(i >= 0 && i <= n && hits <= (unsigned) i && depths[TREE_ROW] == start + hits)
		lessens(n - i)
	)
	{
		const int d = depth[above[0][i]];
		only_proof(
			__CPROVER_assert(TREE_Q || TREE_ITEM != i || d == depth[parent], "a leaf inherits the depth of its own pair");
			if (TREE_LENGTH(i) == TREE_ROW) hits++;
		)
		depths[d < MOST_DEPTH ? d : MOST_DEPTH]++;
	}
}

#ifdef CBMC
#include "proofs/memory/jpeg-names.h"
#endif

/* Move entry i to its place among those before it, which are sorted. */
/* Proof: values; separate; z3 */
static void
insert_symbol(uint64_t *list, int i only_proof(, int track, int *where))
PROMISE(
	needs(i >= 2 && i <= 256 && object(list, 8 * 257) && list[0] == 0)
	NAMES_TRACK(track, 256, where)
	writes(whole(list), *where)
	gives(list[0] == 0 && NAME_SAYS(list, track, i, *where))
)
{
	only_proof(const uint64_t original = list[track];)
	const uint64_t now = list[i];
	int at = i;
	for (; list[at - 1] > now; at--)
	LOOP(
		writes(at, whole(list))
		keeps(at >= 1 && at <= i && list[0] == 0)
		keeps(track == i || NAME_RETAINED(list, track, i, at, original))
		keeps(track < at || track >= i || original > now)
		lessens(at)
	)
		list[at] = list[at - 1];
	list[at] = now;
	only_proof(
		*where = NAME_PLACE(track, i, at);
		__CPROVER_assert(NAME_SPLIT(track, i, at, original, now), "only larger words move past the new one");
		__CPROVER_assert(NAME_TARGET(track, i, at, *where), "each word moves to its own side of the cut");
	)
}

/* Sort the entries from list[1] to list[n], and put a 0 in front of them. */
/* Proof: values; separate; z3 */
static void
order_symbols(uint64_t *list, int n only_proof(, int track, int *where))
PROMISE(
	needs(n >= 1 && n <= 256 && object(list, 8 * 257))
	NAMES_TRACK(track, n, where)
	writes(whole(list), *where)
	gives(*where >= 1 && *where <= n && list[*where] == before(list[track]))
)
{
	only_proof(const uint64_t original = list[track]; int here = track, done = 1;)
	list[0] = 0;
	for (int i = 2; i <= n; i++)
	LOOP(
		writes(i, here, done, whole(list))
		keeps(i >= 2 && i <= n + 1 && list[0] == 0 && done == i - 1)
		keeps(here >= 1 && here <= n && list[here] == original)
		lessens(n + 1 - i)
	)
	{
		insert_symbol(list, i only_proof(, here, &here));
		only_proof(done++;)
	}
	only_proof(__CPROVER_assert(done == n, "the sorted prefix reaches every listed symbol");)
	only_proof(*where = here;)
}

#ifdef CBMC
#include "proofs/memory/jpeg-depths.h"
#endif

/* Change the numbers of codes for each length, so that none is longer than
 * LONGEST: shorten two codes, and make a shorter one longer for that (T.81,
 * figure K.3). */
/* Proof: values; tables; separate */
static void
shorten_codes(uint32_t *depths)
PROMISE(
	needs(object(depths, 4 * (MOST_DEPTH + 1)))
	writes(whole(depths))
	gives(DEPTH_PASSED(depths, 16))
)
{
	for (int i = MOST_DEPTH; i > LONGEST; i--)
	LOOP(writes(i, whole(depths)) keeps(i >= LONGEST && i <= MOST_DEPTH && DEPTH_PASSED(depths, i)) lessens(i))
		while (depths[i] > 1)
		LOOP(writes(whole(depths)) keeps(i > LONGEST && i <= MOST_DEPTH && DEPTH_PASSED(depths, i)) lessens(depths[i]))
		{
			only_proof(const uint32_t prior = DEPTH_AT(depths);)
			int j = i - 2;
			while (j > 1 && !depths[j])
			LOOP(writes(j) keeps(j >= 1 && j <= i - 2 && DEPTH_SEARCH(depths, i - 2, j)) lessens(j))
				j--;
			only_proof(__CPROVER_assert(depths[i] >= 2 && j >= 1 && j + 1 < i && (j == 1 || depths[j]) &&
				DEPTH_SEARCH(depths, i - 2, j), "a pair moves to its parent and the nearest shorter leaf splits");)
			depths[i] -= 2;
			depths[i - 1]++;
			depths[j + 1] += 2;
			depths[j]--;
			only_proof(__CPROVER_assert(DEPTH_AT(depths) == prior + DEPTH_DELTA(i, j),
				"the two replacements preserve all other lengths");)
		}
}

/* The best code for n symbols from list[1] on, with 256 * count + number each.
 * Codes have at most 16 bits. None may only have ones (T.81, K.2), so the first
 * symbol never occurs. */
/* Proof: tables; separate */
static void
make_code(Code *c, uint64_t *list, int n only_proof(, int track, int *where))
PROMISE(
	needs(object(c, sizeof(Code)) && n >= 1 && n <= 256 && object(list, 8 * 257))
	NAMES_TRACK(track, n, where)
	writes(*c, whole(list), *where)
	gives(c->symbols == n)
	gives(*where >= 0 && *where < n && c->symbol[*where] == (uint8_t) before(list[track]))
)
{
	uint32_t depths[MOST_DEPTH + 1] = { 0 };
	only_proof(int location; const uint64_t initial = list[track];)
	order_symbols(list, n only_proof(, track, &location));
	c->symbols = n;
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, ALL(c->symbol))
		keeps(i >= 0 && i <= n && (n - location >= i || NAME_BYTE(c, n, location, initial)))
		lessens(n - i)
	)
		c->symbol[i] = (uint8_t) list[n - i];
	only_proof(*where = n - location;)
	find_depths(list, n + 1, depths);
	shorten_codes(depths);
	int longest = LONGEST;
	only_proof(const uint32_t original = DEPTH_AT(depths);)
	while (longest && !depths[longest])
	LOOP(writes(longest) keeps(longest >= 0 && longest <= LONGEST && DEPTH_SEARCH(depths, 16, longest)) lessens(longest))
		longest--;
	only_proof(__CPROVER_assert((!longest || depths[longest]) && DEPTH_SEARCH(depths, 16, longest),
		"the reserved code belongs to the last nonempty length");)
	depths[longest]--;
	only_proof(__CPROVER_assert(DEPTH_AT(depths) == DEPTH_KEPT(original, longest),
		"only one longest code is reserved");)
	for (int i = 0; i <= LONGEST; i++)
	LOOP(
		writes(i, ALL(c->count))
		keeps(i >= 0 && i <= LONGEST + 1 && DEPTH_BYTES(c, i, original, longest))
		lessens(LONGEST + 1 - i)
	)
		c->count[i] = depths[i];
}

/* The code of each symbol in turn: 256 * code + its length */
static void
number_codes(const Code *c, uint32_t *entries NUMBER_OUTPUT)
PROMISE(
	needs(object(c, sizeof(Code)) && CODE(*c) && object(entries, 4 * 256))
	needs(object(watch, sizeof(*watch)))
	writes(whole(entries), *watch)
	gives(watch->width == 17 && watch->at >= 0 && NUMBER_JPEG(c, 17, 0, watch->at) && NUMBER_MATCH(entries, 256))
)
{
	NUMBER_PROOF(
		const Code *const header = c;
		*watch = (NumberWatch) { .width = 1 };
	)
	uint32_t code = 0;
	int at = 0;
	for (int length = 1; length <= LONGEST; length++, code <<= 1)
	LOOP(
		writes(length, code, at, whole(entries), *watch)
		keeps(length >= 1 && length <= LONGEST + 1 && at >= 0 && at <= c->symbols)
		keeps(watch->width == length && watch->at == at && !watch->index && watch->next == code)
		keeps(NUMBER_JPEG(c, length, 0, at) && NUMBER_MATCH(entries, 256))
		lessens(LONGEST + 1 - length)
	)
	{
		for (int i = 0; i < c->count[length] && at < c->symbols; i++)
		LOOP(
			writes(i, code, at, whole(entries), *watch)
			keeps(i >= 0 && i <= c->count[length] && at >= 0 && at <= c->symbols)
			keeps(watch->width == length && watch->at == at && watch->index == i && watch->next == code)
			keeps(NUMBER_JPEG(c, length, i, at) && NUMBER_MATCH(entries, 256))
			lessens(c->symbols - at)
		)
		{
			entries[c->symbol[at++]] = code++ << 8 | length;
			NUMBER_PROOF(
				NUMBER_CHECK(watch->index < header->count[watch->width] && watch->at < header->symbols,
					"the assignment is inside this row of HUFFVAL");
				number_says(watch, header->symbol[watch->at], 256 * watch->next + watch->width);
				watch->at++;
				watch->index++;
				watch->next++;
			)
		}
		NUMBER_PROOF(
			NUMBER_CHECK(watch->index == header->count[watch->width] || watch->at == header->symbols,
				"the whole row was numbered");
			number_next_row(watch);
		)
	}
}

/* A kind that occurs */
typedef struct {
	uint16_t kind;
	Meaning meaning;
} Used;

/* Find them, the rare ones first, so there is less to sort. Returns their number. */
/* Proof: values; separate; unwind find_kinds.0:5 */
static int
find_kinds(Used *used, const uint32_t *counts, int type only_proof(, int *where))
PROMISE(
	needs(object(used, sizeof(Used) * KINDS) && object(counts, 4 * KINDS))
	needs(object(where, sizeof(*where)))
	writes(bytes(used, KINDS * sizeof(*used)), *where)
	gives(returned >= 0 && returned <= KINDS)
	KIND_GIVES(KIND_ALL(used, counts, 0, 0, type, returned, *where))
)
{
	int n = 0;
	only_proof(int at = -1;)
	for (int from = KINDS - 16; from >= 0; from -= 16)
	LOOP(
		writes(from, n, at, bytes(used, KINDS * sizeof(*used)))
		keeps(from % 16 == 0 && from >= -16 && from <= KINDS - 16 && n >= 0 && n <= KINDS)
		keeps(KIND_ALL(used, counts, from + 16, 0, type, n, at))
		keeps(n <= KINDS - 16 - from)
		lessens(from + 16)
	)
	{
		vec zero[4];
		for (int i = 0; i < 4; i++)
			zero[i] = wasm_i32x4_eq(wasm_v128_load(counts + from + 4 * i), wasm_i64x2_const_splat(0));
		const vec all = wasm_i8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(zero[0], zero[1]), wasm_i16x8_narrow_i32x4(zero[2], zero[3]));
		for (unsigned some = wasm_i8x16_bitmask(all) ^ 0xffff; some;)
		LOOP(
			writes(some, n, at, bytes(used, KINDS * sizeof(*used)))
			keeps(some <= 0xffff && n >= 0 && n <= KINDS && n + __builtin_popcount(some) <= KINDS - from)
			keeps(KIND_ALL(used, counts, from, some, type, n, at))
			lessens(some)
		)
		{
			const int highest = bit_length(some) - 1;
			some ^= 1 << highest;
			used[n++] = (Used) { from + highest, meaning_of(from + highest, type) };
			only_proof(if (from + highest == KIND_WATCH) at = n - 1;)
		}
	}
	only_proof(*where = at;)
	return n;
}

#ifdef CBMC
#include "proofs/memory/jpeg-sent.h"
#endif

/* The bits for a kind: a code with room for the plain bits, and the number of
 * all bits in the lowest byte. `entry` is that of number_codes(). */
/* Proof: values */
INLINE uint64_t
bits_of(uint32_t entry, int plain)
PROMISE(
	needs(plain >= 0 && plain <= 255) writes()
	SENT_GIVES(plain > 16 || !SENT_VALID(entry) || SENT_PREFIX(entry, plain, returned))
)
{
	return ((uint64_t) (entry >> 8) << plain % 32) << 8 | ((entry & 255) + plain);
}

#ifdef CBMC
#include "proofs/memory/jpeg-registered.h"
#endif

/* Find the best code for all kinds that have this one, and then their bits.
 * Several kinds can have the same symbol. */
/* Proof: values; separate; tables */
static void
use_code(Code *c, int number, const Used *used, int n, const uint32_t *counts, uint64_t *bits only_proof(, IssuedCode *got))
PROMISE(
	needs(object(c, sizeof(Code)) && CODE(*c) && object(used, sizeof(Used) * KINDS) && n >= 0 && n <= KINDS)
	needs(object(counts, 4 * KINDS) && object(bits, 8 * KINDS))
	needs(object(got, sizeof(*got)))
	writes(*c, bytes(bits, 8 * KINDS), *got)
	gives(CODE(*c))
	ISSUED_GIVES((got->numbered == 1 && c->symbols > 0) || (!got->numbered && c->symbols == before(c->symbols)))
	ISSUED_GIVES(ISSUED_END(used, n, number, bits, before(bits[KIND_WATCH]), *got))
	ISSUED_GIVES(FREQUENCY(used, n, number, counts, *got))
)
{
	only_proof(
		const uint64_t start = bits[KIND_WATCH];
		*got = (IssuedCode) { .slot = -1 };
	)
	/* For each symbol: how often it occurs, and then its code */
	uint32_t of[256];
	uint64_t list[257];
	int symbols = 0;
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, ALL(of))
		keeps(i >= 0 && i <= n && (!HAS_SLOT(used, i, number) || !of[SLOT_SYMBOL(used)]))
		lessens(n - i)
	)
		if (used[i].meaning.code == number)
			of[used[i].meaning.symbol] = 0;
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, ALL(of), got->frequency)
		keeps(i >= 0 && i <= n && ADDED_FREQUENCY(used, i, n, number, counts, of, got->frequency))
		lessens(n - i)
	)
		if (used[i].meaning.code == number) {
			of[used[i].meaning.symbol] += counts[used[i].kind % KINDS];
			only_proof(
				if (HAS_SLOT(used, n, number) && used[i].meaning.symbol == SLOT_SYMBOL(used))
					got->frequency += counts[used[i].kind % 512];
			)
		}
	only_proof(int row = 0, origin = -1;)
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, row, origin, symbols, ALL(of), ALL(list))
		keeps(i >= 0 && i <= n && symbols >= 0 && symbols <= 256)
		keeps(LIST_DISTINCT(list, of, symbols))
		keeps(LIST_ORIGIN(list, symbols, used, number, origin, i))
		keeps(HAS_FREQUENCY(used, n, number, i, list, of, symbols, row, got->frequency))
		lessens(n - i)
	)
	{
		const int symbol = used[i].meaning.symbol;
		if (used[i].meaning.code == number && of[symbol] && symbols < 256) {
			list[++symbols] = (uint64_t) of[symbol] << 8 | symbol;
			of[symbol] = 0;
			only_proof(
				if (symbols == CODE_ROW) origin = i;
				if (HAS_SLOT(used, n, number) && symbol == SLOT_SYMBOL(used)) row = symbols;
			)
		}
	}
	if (!symbols)
		return;
	only_proof(int location;)
	make_code(c, list, symbols only_proof(, NAMED_ROW(symbols), &location));
	number_codes(c, of NUMBER_NOTE);
	only_proof(got->numbered = 1;)
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, bytes(bits, 8 * KINDS), got->slot, got->prefix)
		keeps(i >= 0 && i <= n && got->numbered == 1)
		keeps(ISSUED_END(used, i, number, bits, start, *got))
		keeps(ISSUED_FROM(used, of, *got))
		lessens(n - i)
	)
		if (used[i].meaning.code == number) {
			bits[used[i].kind % KINDS] = bits_of(of[used[i].meaning.symbol], used[i].meaning.plain);
			only_proof(
				if (used[i].kind % 512 == KIND_WATCH) {
					got->slot = i;
					got->prefix = of[used[i].meaning.symbol];
				}
			)
		}
}

/* The best codes for so many tokens of each kind, and then the bits for each kind
 * that occurs */
typedef struct {
	Code codes[CODES];             /* without symbols if the scan needs none, or none that is new */
	uint64_t bits[KINDS];
} Table;
#define ALL_CODES(t) (CODE((t)->codes[0]) && CODE((t)->codes[1]) && CODE((t)->codes[2]) && CODE((t)->codes[3]))
#define TABLE(t) (object(t, sizeof(Table)) && ALL_CODES(t))

/* The bits that these tokens take in the file, with the codes in front of them */
/* Proof: unwind size_of.0:5 */
static uint64_t
size_of(const Table *t, const uint32_t *counts)
PROMISE(
	needs(TABLE(t) && object(counts, 4 * KINDS))
	writes()
)
{
	uint64_t size = 0;
	for (int c = 0; c < CODES; c++)
		size += t->codes[c].symbols ? 8 * (1 + LONGEST + t->codes[c].symbols) : 0;
	for (int i = 0; i < KINDS; i++)
	COUNTS(i, KINDS, size)
		size += counts[i] ? counts[i] * (t->bits[i] & 255) : 0;
	return size;
}

#ifdef CBMC
#include "proofs/memory/jpeg-sharing.h"
/* Keep the value of each comparison operand. They may be evaluated
 * in either order. The two tables are distinct objects. */
#define size_of(input_, counts_) ({ \
	uint64_t measured_ = size_of(input_, counts_); \
	if ((input_) == t) separate_cost = measured_; else shared_cost = measured_; \
	measured_; \
})
#endif

/* If brightness and colors are in the same scan, they can have one code together. Its
 * tokens get a bit longer then, but another code takes 17 bytes and one for each symbol. */
/* Proof: values; z3; separate; unwind find_codes.0:5 find_codes.3:3 */
static void
find_codes(Table *t, const uint32_t *counts, int type)
PROMISE(
	needs(object(t, sizeof(Table)) && object(counts, 4 * KINDS))
	writes(*t)
	gives(ALL_CODES(t))
)
{
	Used used[KINDS];
	only_proof(int where; IssuedCode issued;)
	const int n = find_kinds(used, counts, type only_proof(, &where));
	memset(t->codes, 0, sizeof(t->codes));
	for (int c = 0; c < CODES; c++)
		use_code(&t->codes[c], c, used, n, counts, t->bits only_proof(, &issued));
	only_proof(const uint64_t start = t->bits[KIND_WATCH]; int last = -1;)
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, last, bytes(t->bits, 8 * KINDS))
		keeps(i >= 0 && i <= n && RAW_DONE(used, i, t->bits, start, last))
		lessens(n - i)
	)
		if (used[i].meaning.code == NO_CODE) {
			t->bits[used[i].kind % KINDS] = bits_of(0, used[i].meaning.plain);
			only_proof(if (used[i].kind % 512 == KIND_WATCH) last = i;)
		}
	for (int c = 0; c < CODES; c += 2) {
		if (!t->codes[c].symbols || !t->codes[c + 1].symbols)
			continue;
		only_proof(const Used was = KIND_SLOT < n ? used[KIND_SLOT] : (Used) { 0 };)
		for (int i = 0; i < n; i++)
		LOOP(
			writes(i, ALL(used))
			keeps(i >= 0 && i <= n && MERGED_THROUGH(used, n, was, c, i))
			lessens(n - i)
		)
			if (used[i].meaning.code == c + 1)
				used[i].meaning.code = c;
		Table together = *t;
		memset(&together.codes[c], 0, 2 * sizeof(Code));
		use_code(&together.codes[c], c, used, n, counts, together.bits only_proof(, &issued));
		only_proof(
			const uint64_t old_bits = t->bits[KIND_WATCH];
			const int old_count = t->codes[c + 1].symbols;
			uint64_t separate_cost = 0, shared_cost = 0;
			int shared = 0;
			__CPROVER_assert(!together.codes[c + 1].symbols, "the trial removes the second header");
		)
		if (size_of(&together, counts) < size_of(t, counts)) {
			*t = together;
			only_proof(shared = 1;)
		}
		only_proof(
			__CPROVER_assert(shared == (shared_cost < separate_cost), "a tie keeps the two headers");
			__CPROVER_assert(t->bits[KIND_WATCH] == (shared ? together.bits[KIND_WATCH] : old_bits) &&
				t->codes[c + 1].symbols == (shared ? 0 : old_count),
				"the chosen header and the entry for each kind come from the same table");
		)
	}
}
#ifdef CBMC
#undef size_of
#endif

/* ---- The file ---- */

/* The bits of tokens go to the end of a buffer, and then towards its start.
 * This is the order of bytes in a CPU, so many can be written at once.
 * add_bytes() turns them around. */
enum { AT_ONCE = 1024, ROOM = 8 * AT_ONCE + 16 };

typedef struct {
	Output *out;
	uint64_t bits;                 /* the highest `count` ones aren't written yet, and the others are 0 */
	unsigned count;                /* less than 8 */
} BitWriter;

/* Append the last ones of these bytes in reverse order, as many as fit. A zero
 * follows each byte with the value 255, because these begin markers. Returns
 * how many bytes it took, or 0 if memory runs out. A piece of the output ends
 * with less than 300 unused bytes, which the plan for the memory relies on.
 * Proof: values; bytewise */
static int
add_reversed(Output *out, const uint8_t *bytes, int all)
PROMISE(
	needs(object(out, sizeof(Output)) && all >= 1 && all <= ROOM && object(bytes, all))
	writes(*out, heap)
	gives(returned >= 0 && returned <= all)
)
{
	ESCAPE_PROOF(
		const uint8_t *const original = bytes;
		Output *const target = out;
		const int total = all;
		EscapeWatch check = { 0 };
	)
	size_t room;
	uint8_t *const p = output_space(out, 2 * smaller(all, 128) + 16, &room);
	if (!p)
		return 0;
	const int n = room >= 2 * (size_t) all + 16 ? all : (int) (room / 2) - 8;
	ESCAPE_PROOF(
		const int take = (unsigned) total < room / 2 - 8 ? total : (int) (room / 2 - 8);
		__CPROVER_assert(n == take, "read as many of the original bytes as fit");
	)
	int i = 0, to = 0;
	bytes += all - n;
	while (i + 16 <= n)
	LOOP(
		writes(i, to, whole(p), check)
		keeps(i >= 0 && i <= n && to >= 0 && to <= 2 * i)
		keeps(ESCAPE_PREFIX(check, p, i, to))
		lessens(n - i)
	)
	{
		const vec v = pick8(wasm_v128_load(bytes + n - i - 16), 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
		const uint32_t found = wasm_i8x16_bitmask(wasm_i8x16_eq(v, wasm_i8x16_const_splat(-1)));
		wasm_v128_store(p + to, v);
		const int now = found ? __builtin_ctz(found) + 1 : 16;
		i += now;
		to += now;
		if (found)
			p[to++] = 0;
		ESCAPE_PROOF(ESCAPE_STEP(check, original, total, i, take, 16);)
	}
	for (; i < n; i++)
	LOOP(
		writes(i, to, whole(p), check)
		keeps(i >= 0 && i <= n && to >= 0 && to <= 2 * i)
		keeps(ESCAPE_PREFIX(check, p, i, to))
		lessens(n - i)
	)
	{
		p[to] = bytes[n - 1 - i];
		if (p[to++] == 255)
			p[to++] = 0;
		ESCAPE_PROOF(ESCAPE_STEP(check, original, total, i + 1, take, 1);)
	}
	ESCAPE_COMMIT(out, to);
	return n;
}

static int
add_bytes(Output *out, const uint8_t *bytes, int n)
PROMISE(
	needs(object(out, sizeof(Output)) && n >= 0 && n <= ROOM && object(bytes, n))
	writes(*out, heap)
)
{
	ESCAPE_PROOF(
		const uint8_t *const original = bytes;
		Output *const target = out;
		int left = n;
	)
	for (int now; n; n -= now)
	LOOP(writes(n, now, *out, heap, left) keeps(n >= 0 && n <= entered(n) && n == left) lessens(n))
	{
		if (!(now = ESCAPE_MORE(out, bytes, n)))
			return 0;
		ESCAPE_PROOF(left -= now;)
	}
	ESCAPE_PROOF(__CPROVER_assert(!left, "all original bytes consumed");)
	return 1;
}

INLINE uint8_t *
append_bits(BitWriter *w, uint8_t *p, uint64_t bits, unsigned n)
{
#ifdef WRITER_SAYS
	assert(w->count < 8 && n < 64 - w->count && "a JPEG word has room");
	assert(!(w->bits << w->count) && !(bits >> n) && "clean JPEG word and residue");
#endif
	/* V8 has a single instruction for a rotation, and two for a shift. */
	const unsigned all = w->count + n;
	w->bits |= rotate_right(bits, all);
	store64(p - 8, w->bits);
	w->bits <<= all & 56;
	w->count = all & 7;
	return p - (all >> 3);
}

#ifdef CBMC
#include "proofs/memory/append.h"

/* A sequence of bytes starting at the end and running backwards.
 * Input bits sit at the bottom, pending bits at the top. */
uint8_t *
jpeg_appends(BitWriter *w, uint8_t *to, uint64_t bits, unsigned n)
#define HELD before(w->count)
#define ALL_BITS (HELD + n)
#define MERGED JOIN_HIGH(TOP_BITS(before(w->bits), HELD), bits, n)
PROMISE(
	needs(object(w, sizeof(BitWriter)) && object(to, 8) && w->count < 8 && n < 64 - w->count)
	needs((w->bits << w->count) == 0 && (bits >> n) == 0)
	writes(w->bits, w->count, bytes(to, 8))
	gives(returned == to + 8 - ALL_BITS / 8 && w->count == ALL_BITS % 8)
	gives(COMPLETE_BACKWARDS(to + 8, ALL_BITS, MERGED))
	gives(TOP_BITS(w->bits, w->count) == BOTTOM(MERGED, w->count) && (w->bits << w->count) == 0)
)
#undef MERGED
#undef ALL_BITS
#undef HELD
{
	return append_bits(w, to + 8, bits, n);
}
#endif

/* Append the bits of four tokens. For each of them, the lowest byte of e is their number. */
INLINE uint8_t *
append_four(BitWriter *w, uint8_t *p, uint64_t v0, uint64_t e0, uint64_t v1, uint64_t e1, uint64_t v2, uint64_t e2, uint64_t v3, uint64_t e3)
{
	/* Two tokens have at most 60 bits. */
	const uint64_t a = rotate_left(v0, e1) | v1, b = rotate_left(v2, e3) | v3;
	const unsigned size_a = (e0 + e1) & 255, size_b = (e2 + e3) & 255;
	if (__builtin_expect(size_a + size_b > 56, 0)) {
		p = append_bits(w, p, v0, e0 & 63);
		p = append_bits(w, p, v1, e1 & 63);
		p = append_bits(w, p, v2, e2 & 63);
		return append_bits(w, p, v3, e3 & 63);
	}
	return append_bits(w, p, rotate_left(a, size_b) | b, size_a + size_b);
}

#ifdef CBMC
/* One token after the other, whether they are joined or not. The promise compares each bit of the
 * output, in the complete bytes or in what is left, with the one of the token to which it belongs. */
anything(writer_bit);
#define TOKEN(v, e) (((e) & 255) <= 30 && IN_BITS(v, (e) & 63))
#define HELD before(w->count)
#define END0 (HELD + (unsigned) (e0 & 63))
#define END1 (END0 + (unsigned) (e1 & 63))
#define END2 (END1 + (unsigned) (e2 & 63))
#define END3 (END2 + (unsigned) (e3 & 63))
#define BIT_BEFORE(x, end) ((unsigned) ((x) >> (((end) - 1 - (unsigned) writer_bit) & 63)) & 1)
#define TOP_BIT(x) ((unsigned) ((x) >> (63 - (writer_bit & 7))) & 1)
#define WRITTEN ((unsigned) writer_bit < (END3 & ~7u) ? (unsigned) to[31 - writer_bit / 8] >> (7 - (writer_bit & 7)) & 1 : TOP_BIT(w->bits))
#define EXPECTED ((unsigned) writer_bit < HELD ? TOP_BIT(before(w->bits)) : (unsigned) writer_bit < END0 ? BIT_BEFORE(v0, END0) : \
	(unsigned) writer_bit < END1 ? BIT_BEFORE(v1, END1) : (unsigned) writer_bit < END2 ? BIT_BEFORE(v2, END2) : BIT_BEFORE(v3, END3))
/* Proof: inline append_four append_bits */
uint8_t *
jpeg_four(BitWriter *w, uint8_t *to, uint64_t v0, uint64_t e0, uint64_t v1, uint64_t e1, uint64_t v2, uint64_t e2, uint64_t v3, uint64_t e3)
PROMISE(
	needs(object(w, sizeof(BitWriter)) && object(to, 32) && w->count < 8 && (w->bits << w->count) == 0)
	needs(TOKEN(v0, e0) && TOKEN(v1, e1) && TOKEN(v2, e2) && TOKEN(v3, e3))
	writes(w->bits, w->count, bytes(to, 32))
	gives(returned == to + 32 - END3 / 8 && w->count == END3 % 8 && (w->bits << w->count) == 0)
	gives(whichever(writer_bit, (int) END3, WRITTEN == EXPECTED))
)
#undef TOKEN
#undef HELD
#undef END0
#undef END1
#undef END2
#undef END3
#undef BIT_BEFORE
#undef TOP_BIT
#undef WRITTEN
#undef EXPECTED
{
	return append_four(w, to + 32, v0, e0, v1, e1, v2, e2, v3, e3);
}
#endif

/* The promise of a function which puts n tokens of this size into a buffer. It
 * returns where they start. */
#define PACKED(w, tokens, n, bits, buffer, size) PROMISE( \
	needs(object(w, sizeof(BitWriter)) && (w)->count < 8 && (n) >= 0 && (n) <= AT_ONCE && object(tokens, (size) * (n))) \
	needs(object(bits, 8 * KINDS) && object(buffer, ROOM)) \
	writes((w)->bits, (w)->count, whole(buffer)) \
	gives((w)->count < 8 && returned >= 0 && returned <= ROOM) \
)

/* The token bytes and the table entry read by pack(). */
/* Proof: values */
INLINE uint64_t
tokens_at(const uint8_t *p)
PROMISE(needs(object(p, 8)) writes() SENT_GIVES(returned == SENT_EIGHT(p)))
{
	return load64(p);
}

/* Proof: values */
INLINE uint64_t
bits_at(const uint64_t *bits, uint32_t kind)
PROMISE(needs(object(bits, 8 * KINDS) && kind < KINDS) writes() SENT_GIVES(returned == bits[kind]))
{
	return bits[kind];
}

#if defined(CBMC) && defined(VALUES)
#define append_four(out_, end_, a, ea, b, eb, c, ec, d, ed) ({ \
	SENT_ONE(0, a, ea); SENT_ONE(1, b, eb); SENT_ONE(2, c, ec); SENT_ONE(3, d, ed); \
	append_four(out_, end_, a, ea, b, eb, c, ec, d, ed); \
})
#define append_bits(out_, end_, value_, length_) ({ \
	__CPROVER_assert(SENT_TAIL(SENT_INPUT(0), value_, length_), \
		"each final token gives the length and bits of its own entry"); \
	append_bits(out_, end_, value_, length_); \
})
#endif

/* All bits of a token above the plain ones are its kind. */
INLINE int
pack(BitWriter *writer, const uint8_t *tokens, int n, const uint64_t *bits, uint8_t *buffer, int plain only_proof(, int expected))
{
	const int size = plain == MORE_KIND ? 4 : 2;
	only_proof(__CPROVER_assert(plain == expected && size == (expected == 23 ? 4 : 2), "the scan selects the token layout");)
	const uint32_t rest = (1 << plain) - 1;
	const int all = n;
	(void) all;                    /* only for the proof */
	BitWriter w = { .bits = writer->bits, .count = writer->count };
	uint8_t *p = buffer + ROOM;
	WALKS(tokens);
#define PACK() LOOP( \
		writes(n, tokens, p, w.bits, w.count, whole(buffer)) \
		keeps(n >= 0 && n <= all && w.count < 8 && WALKED(tokens, size * (all - n))) \
		keeps(n >= 0 && n <= all && together(p, buffer) && moved(p, buffer) <= ROOM && moved(p, buffer) >= 8 * n + 16) \
		lessens(n) \
	)
	for (; n >= 4; n -= 4, tokens += 4 * size)
	PACK()
	{
		AGAIN(tokens);
		remember(p, buffer);
		uint32_t t0, t1, t2, t3;
		uint64_t two = tokens_at(tokens);
		IN_ORDER(two);
		if (size == 4) {
			t0 = (uint32_t) two;
			t1 = two >> 32;
			two = tokens_at(tokens + 8);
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
		const uint64_t e0 = bits_at(bits, t0 >> plain), e1 = bits_at(bits, t1 >> plain), e2 = bits_at(bits, t2 >> plain), e3 = bits_at(bits, t3 >> plain);
		const uint64_t v0 = e0 >> 8 | (t0 & rest), v1 = e1 >> 8 | (t1 & rest), v2 = e2 >> 8 | (t2 & rest), v3 = e3 >> 8 | (t3 & rest);
		p = append_four(&w, p, v0, e0, v1, e1, v2, e2, v3, e3);
	}
	for (; n; n--, tokens += size)
	PACK()
	{
		AGAIN(tokens);
		remember(p, buffer);
		uint32_t t = 0;
		memcpy(&t, tokens, size);
		const uint64_t e = bits_at(bits, t >> plain);
		p = append_bits(&w, p, e >> 8 | (t & rest), e & 63);
	}
	writer->bits = w.bits;
	writer->count = w.count;
	return (int) (p - buffer);
}
#if defined(CBMC) && defined(VALUES)
#undef append_four
#undef append_bits
#endif

/* Proof: values; tables; separate */
STEP int
pack_means(BitWriter *w, const void *tokens, int n, const uint64_t *bits, uint8_t *buffer)
PACKED(w, tokens, n, bits, buffer, 2)
{
	return pack(w, tokens, n, bits, buffer, MEAN_PLAIN only_proof(, 11));
}

/* Proof: values; tables; separate */
STEP int
pack_everything(BitWriter *w, const void *tokens, int n, const uint64_t *bits, uint8_t *buffer)
PACKED(w, tokens, n, bits, buffer, 2)
{
	return pack(w, tokens, n, bits, buffer, LESS_PLAIN only_proof(, 7));
}

/* Proof: values; tables; separate */
STEP int
pack_tokens(BitWriter *w, const void *tokens, int n, const uint64_t *bits, uint8_t *buffer)
PACKED(w, tokens, n, bits, buffer, 2)
{
	return pack(w, tokens, n, bits, buffer, PLAIN only_proof(, 8));
}

/* Proof: values; tables; separate */
STEP int
pack_last(BitWriter *w, const void *tokens, int n, const uint64_t *bits, uint8_t *buffer)
PACKED(w, tokens, n, bits, buffer, 4)
{
	return pack(w, tokens, n, bits, buffer, MORE_KIND only_proof(, 23));
}

static int
write_packed(BitWriter *w, const uint8_t *tokens, int n, const uint64_t *bits, int type)
PROMISE(
	needs(object(w, sizeof(BitWriter)) && w->count < 8 && object(w->out, sizeof(Output)) && object(bits, 8 * KINDS))
	needs(type >= MEANS && type <= EVERYTHING && n >= 0 && n <= 1 << 28 && object(tokens, TOKEN_SIZE(type) * n))
	writes(w->bits, w->count, *w->out, heap)
	gives(w->count < 8)
)
{
	uint8_t buffer[ROOM];
	const int size = TOKEN_SIZE(type);
	for (int at = 0, now; at < n; at += now)
	LOOP(writes(at, now, w->bits, w->count, *w->out, heap, ALL(buffer)) keeps(at >= 0 && at <= n && w->count < 8) lessens(n - at))
	{
		now = smaller(n - at, AT_ONCE);
		const uint8_t *const from = tokens + size * at;
		const int start = type == EVERYTHING ? pack_everything(w, from, now, bits, buffer)
			: type == MEANS ? pack_means(w, from, now, bits, buffer)
			: type == LAST ? pack_last(w, from, now, bits, buffer) : pack_tokens(w, from, now, bits, buffer);
		if (!add_bytes(w->out, buffer + start, ROOM - start))
			return 0;
	}
	return 1;
}

/* The last byte is filled with ones (T.81, F.1.2.3). */
static int
end_bits(const BitWriter *w)
PROMISE(
	needs(object(w, sizeof(BitWriter)) && w->count < 8 && object(w->out, sizeof(Output)))
	writes(*w->out, heap)
)
{
	const uint8_t last = (uint8_t) (w->bits >> 56 | 255 >> w->count);
	ESCAPE_PROOF(int sent = 0;)
	return ESCAPE_END(!w->count || ESCAPE_LAST(w->out, &last, 1));
}

/* Our steps for libjpeg's 100 percent (quality 50), in rows: for brightness and for colors of half the
 * size, both times 4, and for colors of the full size, times 2. Those are at most 214, so that all
 * steps of quality 100 are 1. The format leaves them to the writer.
 * Compared to the standard, the mean and the short waves of brightness are finer, and the long waves
 * are coarser. The logarithm of a step is a polynomial of how short the wave is and of how much both
 * directions differ. */
static const uint8_t STEPS[3][SQUARE] = {
	{
		49, 59, 76, 98, 121, 141, 153, 151, 59, 72, 89, 109, 130, 147, 156, 151,
		76, 89, 106, 125, 144, 159, 166, 159, 98, 109, 125, 143, 161, 175, 180, 173,
		121, 130, 144, 161, 178, 191, 197, 189, 141, 147, 159, 175, 191, 205, 212, 206,
		153, 156, 166, 180, 197, 212, 221, 219, 151, 151, 159, 173, 189, 206, 219, 222,
	},
	{
		45, 54, 72, 91, 111, 135, 163, 199, 54, 71, 89, 108, 127, 148, 172, 204,
		72, 89, 107, 123, 139, 156, 177, 205, 91, 108, 123, 136, 149, 163, 180, 203,
		111, 127, 139, 149, 158, 168, 182, 202, 135, 148, 156, 163, 168, 175, 186, 204,
		163, 172, 177, 180, 182, 186, 195, 212, 199, 204, 205, 203, 202, 204, 212, 230,
	},
	{
		36, 70, 97, 122, 141, 158, 173, 194, 70, 95, 117, 133, 145, 156, 169, 192,
		97, 117, 131, 139, 146, 155, 171, 203, 122, 133, 139, 143, 148, 159, 184, 214,
		141, 145, 146, 148, 156, 175, 214, 214, 158, 156, 155, 159, 175, 211, 214, 214,
		173, 169, 171, 184, 214, 214, 214, 214, 194, 192, 203, 214, 214, 214, 214, 214,
	},
};

/* libjpeg's meaning of a quality, which most programs share. There are up to 3 percent more,
 * because the steps of high qualities would be needlessly fine otherwise. From quality 90 on, those of
 * brightness are a bit finer. Baseline files have 8 bits for a step. The mean of a block is the first
 * wave. With steps of more than 152, below quality 5, blocks would get much brighter or darker. For colors with the full size, 151 is the most at 5.
 *
 * No step is far above that of the standard: by 5 allowances at most, and by 1.5 for colors with
 * the full size. With larger steps, less could be left out, see left_out(). From 6.4 or 2 on, a
 * square could lose too much even if each level is the nearest one.
 * proofs/Spec/Lossy.lean has the same formula for the size of colors that a quality usually has. */
static void
find_steps(uint8_t *steps, int color, int quality, int halved)
PROMISE(
	needs(object(steps, SQUARE) && quality >= 1 && quality <= 100)
	writes(bytes(steps, SQUARE))
)
{
	const int percent = quality < 50 ? 5000 / quality : 200 - 2 * quality;
	const uint8_t *const table = STEPS[color ? 2 - !!halved : 0];
	/* The brightness looks the same for both kinds of colors. */
	const int size = color && !halved ? 20 * percent + 28 : quality < 90 || color ? 10 * percent + 30 : 9 * percent + 16;
	for (int i = 0; i < SQUARE; i++)
	COUNTS(i, SQUARE, bytes(steps, SQUARE))
	{
		const int step = (table[i] * size + 2000) / 4000;
		const int most = (standard_step(!!color, i, quality) + (color && !halved ? 3 : 10) * allowance(quality)) / 20;
		steps[i] = step < 1 ? 1 : smaller(smaller(step, most), i ? 255 : color && !halved ? 151 : 152);
	}
}

/* Can white and black samples go behind these? With steps of 1, levels could have more
 * bits then than baseline files allow. */
static int
are_coarse(const uint8_t *steps)
PROMISE(
	needs(object(steps, SQUARE))
	writes()
)
{
	int coarse = 1;
	for (int i = 0; i < SQUARE; i++)
	COUNTS(i, SQUARE, coarse)
		coarse &= steps[i] > 1;
	return coarse;
}

/* What a segment has in front of its data */
static uint8_t *
begin_segment(Output *out, int marker, int size)
PROMISE(
	needs(object(out, sizeof(Output)) && size >= 0 && size <= MOST_ADDED - 4)
	writes(*out, heap)
	gives(returned == NULL || object(returned, size))
)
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
enum { NAME = 12, MOST = MOST_ADDED - 4 - NAME - 2 };
_Static_assert(255 * MOST == MOST_JPEG_PROFILE, "segments have numbers with one byte");
static int
write_profile(Output *out, const uint8_t *profile, size_t size)
PROMISE(
	needs(object(out, sizeof(Output)) && size <= 255 * MOST)
	needs(size == 0 || object(profile, size))
	writes(*out, heap)
)
{
	const int parts = (int) ((size + MOST - 1) / MOST);
	for (int i = 0; i < parts; i++)
	COUNTS(i, parts, *out, heap)
	{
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
/* Proof: unwind write_header.0:65 write_header.1:3 */
static int
write_header(Output *out, const JpegSettings *set, const uint8_t steps[2][SQUARE], int progressive, int gray)
PROMISE(
	needs(object(out, sizeof(Output)) && object(set, sizeof(JpegSettings)) && JPEG_SETTINGS(set) && object(steps, 2 * SQUARE))
	needs((gray == 0 || gray == 1) && (set->profile_size == 0 || object(set->profile, set->profile_size)))
	writes(*out, heap)
)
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
	if (!(p = begin_segment(out, 0xdb, (2 - gray) * (SQUARE + 1))))
		return 0;
	for (int t = 0; t < 2 - gray; t++) {
		*p++ = t;
		for (int k = 0; k < SQUARE; k++)
			*p++ = steps[t][PLACE[k] % 8 * 8 + PLACE[k] / 8];
	}
	if (!(p = begin_segment(out, progressive ? 0xc2 : 0xc0, 6 + 3 * (gray ? 1 : COMPONENTS))))
		return 0;
	const int per = !gray && set->halved ? 2 : 1;
	const uint8_t frame[6 + 3 * COMPONENTS] = {
		8, set->height >> 8, set->height, set->width >> 8, set->width, gray ? 1 : COMPONENTS, 1, per << 4 | per, 0, 2, 0x11, 1, 3, 0x11, 1,
	};
	memcpy(p, frame, gray ? 9 : sizeof(frame));
	return 1;
}

/* DHT and SOS. Brightness has code 0 and colors have code 1, or 0 as well if there is only
 * one for a scan with all components. */
/* Proof: unwind write_scan_header.0:5 write_scan_header.1:5 write_scan_header.2:4 */
static int
write_scan_header(Output *out, const Plan *plan, const Table *t, int gray)
PROMISE(
	needs(object(out, sizeof(Output)) && object(plan, sizeof(Plan)) && PLAN(plan) && TABLE(t))
	writes(*out, heap)
)
{
	const int all = plan->type == MEANS || plan->type == EVERYTHING;
	const Code *const codes = t->codes;
	int size = 0;
	for (int c = 0; c < CODES; c++)
		size += codes[c].symbols ? 1 + LONGEST + codes[c].symbols : 0;
	uint8_t *p = NULL;
	if (size && !(p = begin_segment(out, 0xc4, size)))
		return 0;
	for (int c = 0; c < CODES; c++) {
		if (!codes[c].symbols)
			continue;
		*p++ = c >> 1 << 4 | (all ? c & 1 : plan->component > 0);
		memcpy(p, codes[c].count + 1, LONGEST);
		memcpy(p + LONGEST, codes[c].symbol, codes[c].symbols);
		p += LONGEST + codes[c].symbols;
	}
	const int components = all && !gray ? COMPONENTS : 1;
	if (!(p = begin_segment(out, 0xda, 4 + 2 * components)))
		return 0;
	*p++ = components;
	for (int i = 0; i < components; i++) {
		const int component = all ? i : plan->component;
		*p++ = component + 1;
		*p++ = !component ? 0 : all ? (codes[1].symbols > 0) << 4 | (codes[3].symbols > 0) : 1;
	}
	*p++ = plan->from;
	*p++ = plan->to;
	*p++ = (plan->type == LAST ? (plan->low + 1) << 4 : 0) | plan->low;
	return 1;
}

/* ---- Everything together ---- */

/* Each scan has its own head and codes, which take room in the file. So small pictures
 * have a single scan, and nobody could see them getting finer anyway. The others have two
 * bands for brightness. Its last bits can also have a scan at the end. That makes photos about 1 % smaller,
 * but takes 5 % of the time for a photo with 1000 x 750 pixels. The finest pictures always have such scans.
 * For the others, the effort decides, and if it's balanced, the size: a larger picture needs more time for each
 * percent. On EPYC, it's 0.1 ms for 200,000 pixels, and more than 0.2 ms from about 400,000 on. */
enum { MOST_FOR_LAST = 640 * 640 };  /* pixels */
enum Script { AT_ONCE_ALL, USUAL, USUAL_SMALL, FINE, FINE_SMALL, FINEST, SCRIPTS };
static const Plan PLANS[SCRIPTS][MOST_SCANS] = {
	[AT_ONCE_ALL] = { { EVERYTHING, 0, 0, 63, 0 } },
	[USUAL] = {
		{ MEANS, 0, 0, 0, 0 }, { FIRST, 0, 1, 8, 0 }, { FIRST, 1, 1, 63, 0 }, { FIRST, 2, 1, 63, 0 }, { FIRST, 0, 9, 63, 0 },
	},
	[USUAL_SMALL] = {
		{ MEANS, 0, 0, 0, 0 }, { FIRST, 0, 1, 8, 1 }, { FIRST, 1, 1, 63, 0 }, { FIRST, 2, 1, 63, 0 }, { FIRST, 0, 9, 63, 1 }, { LAST, 0, 1, 63, 0 },
	},
	[FINE] = {
		{ MEANS, 0, 0, 0, 0 }, { FIRST, 0, 1, 8, 0 }, { FIRST, 1, 1, 8, 0 }, { FIRST, 2, 1, 8, 0 },
		{ FIRST, 1, 9, 63, 0 }, { FIRST, 2, 9, 63, 0 }, { FIRST, 0, 9, 63, 0 },
	},
	[FINE_SMALL] = {
		{ MEANS, 0, 0, 0, 0 }, { FIRST, 0, 1, 8, 1 }, { FIRST, 1, 1, 8, 0 }, { FIRST, 2, 1, 8, 0 },
		{ FIRST, 1, 9, 63, 0 }, { FIRST, 2, 9, 63, 0 }, { FIRST, 0, 9, 63, 1 }, { LAST, 0, 1, 63, 0 },
	},
	[FINEST] = {
		{ MEANS, 0, 0, 0, 0 }, { FIRST, 0, 1, 8, 2 }, { FIRST, 1, 1, 63, 1 }, { FIRST, 2, 1, 63, 1 }, { FIRST, 0, 9, 63, 2 },
		{ LAST, 0, 1, 63, 1 }, { LAST, 1, 1, 63, 0 }, { LAST, 2, 1, 63, 0 }, { LAST, 0, 1, 63, 0 },
	},
};
static const uint8_t SCANS_OF[SCRIPTS] = { 1, 5, 6, 7, 8, 9 };

static Plan
plan_of(int script, int scan)
PROMISE(
	needs(script >= 0 && script < SCRIPTS && scan >= 0 && scan < MOST_SCANS)
	writes()
	gives(PLAN(&returned) && (scan > 0 || returned.type == MEANS || returned.type == EVERYTHING))
)
{
	return PLANS[script][scan];
}

/* Several scans save more, the more data there is. In the median, they are worth it from about
 * 20,000 pixels on at quality 80, and from 10,000 on at 90. */
static enum Script
choose_script(const JpegSettings *s)
{
	if (!s->progressive || s->width * s->height <= (s->quality <= 80 ? 128 * 128 : 100 * 100))
		return AT_ONCE_ALL;
	const int small = s->effort == EFFORT_SMALL || (s->effort == EFFORT_BALANCED && s->width * s->height <= MOST_FOR_LAST);
	return s->quality >= 97 ? FINEST : s->halved ? small ? USUAL_SMALL : USUAL : small ? FINE_SMALL : FINE;
}

/* Only what these pointers point to changes after new_writer(). */
typedef struct {
	JpegSettings set;
	uint8_t *pixels;               /* or NULL if there are planes */
	const uint8_t *planes;
	int per;                       /* pixels for a sample of a color, across and down */
	int mcus, rows;                /* MCUs in a row, and rows of them */
	int across, down;              /* blocks of brightness with a part of the picture */
	uint8_t steps[2][SQUARE];
	Division division[2];
	int behind;                    /* can samples go behind white and black? */
	uint8_t *strip[COMPONENTS];    /* the samples of a row of MCUs, if they come from pixels */
	size_t start[COMPONENTS];      /* the components in the planes */
	size_t stride[COMPONENTS];     /* of samples */
	Blocks blocks;                 /* of a row of MCUs */
	uint16_t *tokens;              /* room for TOKENS with 32 bits */
	List *list;
	int script;
	Scan *scan;                    /* MOST_SCANS */
} Writer;

/* What the proofs have to know about a writer. Its sizes: */
#define SIZES(w) (JPEG_SETTINGS(&(w)->set) && (w)->per == ((w)->set.halved ? 2 : 1) && \
	(w)->mcus == ((w)->per == 2 ? ((w)->set.width + 15) / 16 : ((w)->set.width + 7) / 8) && \
	(w)->rows == ((w)->per == 2 ? ((w)->set.height + 15) / 16 : ((w)->set.height + 7) / 8) && \
	(w)->across == ((w)->set.width + 7) / 8 && (w)->down == ((w)->set.height + 7) / 8 && \
	(w)->blocks.count == ((w)->per == 2 ? 6 : 3) * (w)->mcus && (w)->script >= 0 && (w)->script < SCRIPTS && \
	(w)->stride[0] == ROUND16((w)->set.width) && (w)->stride[1] == LESS(w) && (w)->stride[2] == LESS(w))
#define LESS(w) (size_t) ((w)->per == 2 ? ROUND16((w)->set.width) / 2 : ROUND16((w)->set.width))
#define WRITER(w) (object(w, sizeof(Writer)) && SIZES(w))
/* The rows of brightness. If colors have half the size, those of the samples are followed by as many that say how far each of these should be
 * behind white or black, and a last one that says for each square of 16 x 16 pixels whether there are any such samples. */
#define LIGHT_ROWS(w) (SIDE + ((w)->per == 2) * (3 * SIDE + 1))
#define BEYOND(w) ((int8_t *) (w)->strip[0] + 16 * (w)->stride[0])
#define ANY_BEYOND(w) ((w)->strip[0] + 32 * (w)->stride[0])
/* What it owns: */
#define BUFFERS(w) (LEVELS(&(w)->blocks) && MASK(&(w)->blocks, 0) && MASK(&(w)->blocks, 1) && MASK(&(w)->blocks, 2) && \
	MEANS(&(w)->blocks) && LARGE_ONES(&(w)->blocks) && object((w)->tokens, 4 * TOKENS) && object((w)->list, sizeof(List)))
/* The rows of a color in the planes */
#define LESS_ROWS(w) ((w)->per == 2 ? ROUND16((w)->set.height) / 2 : ROUND16((w)->set.height))
#define LARGE_PLANE(w) PRODUCT(ROUND16((w)->set.height), (w)->stride[0])
#define SMALL_PLANE(w) PRODUCT(LESS_ROWS(w), (w)->stride[1])
#define SOURCE(w) ((w)->planes ? (w)->strip[0] == NULL && (w)->strip[1] == NULL && (w)->strip[2] == NULL && (w)->pixels == NULL && \
	STARTS(w) && object((w)->planes, LARGE_PLANE(w) + 2 * SMALL_PLANE(w)) : \
	object((w)->pixels, PRODUCT((w)->set.height, 4 * (w)->set.width)) && STRIPS(w))
#define STARTS(w) ((w)->start[0] == 0 && (w)->start[1] == LARGE_PLANE(w) && (w)->start[2] == LARGE_PLANE(w) + SMALL_PLANE(w) && \
	LARGE_PLANE(w) <= 1 << 26 && SMALL_PLANE(w) <= 1 << 26)
#define STRIPS(w) (object((w)->strip[0], LIGHT_ROWS(w) * (w)->stride[0]) && \
	object((w)->strip[1], SIDE * (w)->stride[1]) && object((w)->strip[2], SIDE * (w)->stride[2]))
/* The same without what belongs to the caller */
#define OWN_SAMPLES(w) ((w)->planes ? (w)->strip[0] == NULL && (w)->strip[1] == NULL && (w)->strip[2] == NULL && STARTS(w) : STRIPS(w))

/* The blocks in front of those of a component */
static int
first_block(const Writer *w, int component)
{
	return component ? (w->per == 2 ? component + 3 : component) * w->mcus : 0;
}

/* The first n of 8 samples stay, and the last one of these goes on. */
INLINE void
go_on(uint8_t *samples, int n)
{
	const uint64_t stay = ~(uint64_t) 0 >> (64 - 8 * n), last = samples[n - 1] * 0x0101010101010101u;
	store64(samples, (load64(samples) & stay) | (last & ~stay));
}

/* One or two rows of pixels to samples. The last 16 columns may be incomplete.
 * Then the last sample goes on. For a color, that is the one of the last two columns
 * together: the last column alone can have quite another one. */
/* Proof: unwind make_samples.0:17 make_samples.1:3 */
static int
make_samples(int width, int per, const uint8_t *p, size_t stride, uint8_t *y, size_t y_stride, uint8_t *cb, uint8_t *cr)
PROMISE(
	needs(width >= 1 && width <= MOST_SIDE && (per == 1 || per == 2) && (stride == 0 || (per == 2 && stride == 4 * width)))
	needs(object(p, stride + 4 * width) && y_stride == ROUND16(width) && object(y, per * y_stride))
	needs(object(cb, per == 2 ? y_stride / 2 : y_stride) && object(cr, per == 2 ? y_stride / 2 : y_stride))
	writes(whole(y), whole(cb), whole(cr))
)
{
	const int whole = width / 16, rest = width % 16, halved = per == 2;
	int opaque = 1;
	if (whole)
		opaque = halved ? halved_rows(p, stride, whole, y, y_stride, cb, cr) : whole_row(p, whole, y, cb, cr);
	if (!rest)
		return opaque;
	uint8_t edge[2][4 * 16];
	for (int i = 0; i < per; i++)
		for (int x = 0; x < 16; x++)
			memcpy(edge[i] + 4 * x, p + (i ? stride : 0) + 4 * (16 * whole + (x < rest ? x : rest - 1)), 4);
	if (!halved)
		return whole_row(edge[0], 1, y + 16 * whole, cb + 16 * whole, cr + 16 * whole) & opaque;
	opaque &= halved_rows(edge[0], sizeof(edge[0]), 1, y + 16 * whole, y_stride, cb + 8 * whole, cr + 8 * whole);
	go_on(cb + 8 * whole, (rest + 1) / 2);
	go_on(cr + 8 * whole, (rest + 1) / 2);
	return opaque;
}

/* Repeat the last one of these rows up to row `all`. */
static void
repeat_row(uint8_t *samples, size_t stride, int ready, int all)
PROMISE(
	needs(ready >= 1 && all >= ready && all <= 16 && stride >= 1 && stride <= MOST_SIDE && object(samples, all * stride))
	writes(whole(samples))
)
{
	for (int y = ready; y < all; y++)
	COUNTS(y, all, whole(samples))
		memcpy(samples + y * stride, samples + (ready - 1) * stride, stride);
}

/* Squares of 16 x 16 pixels in which neighbouring colors are very different get other samples: another
 * color for each group, and the brightness with which a decoder shows the luminance of each pixel. See
 * sharp-colors.h. */

/* Which squares of 16 x 16 pixels are worth it? Those with a group of 2 x 2 pixels in which blue or red differ by much more or less than
 * green. Such a group shares a color that none of its pixels has. Where a line between two colors goes between groups, each has its own
 * color, and files would only get larger.
 *
 * In columns 0, 1, 8 and 9 of a square, pixels are compared with the ones below them, and in rows 0, 4, 8 and 12 with the ones
 * beside them. Every line that is long enough for eyes to follow it crosses some of these. */

/* Half of these differences between two pixels can be up to this. */
enum { UNEVEN_HALF = 28 };

/* Half of how much more blue and red have than green, plus 128, for eight pixels */
INLINE vec
halves_of(vec a, vec b)
{
	const vec low = SPLAT16(0xff);
	const vec br = wasm_u8x16_narrow_i16x8(wasm_v128_and(a, low), wasm_v128_and(b, low));
	const vec ga = wasm_u8x16_narrow_i16x8(wasm_u16x8_shr(a, 8), wasm_u16x8_shr(b, 8));
	const vec g = wasm_i8x16_shuffle(ga, ga, 0, 0, 2, 2, 4, 4, 6, 6, 8, 8, 10, 10, 12, 12, 14, 14);
	return wasm_u8x16_avgr(br, wasm_v128_not(g));
}

/* The largest differences up to now, also with those between two others */
INLINE vec
farther_halves(vec far, vec a, vec b)
{
	return wasm_u8x16_max(far, wasm_v128_or(wasm_u8x16_sub_sat(a, b), wasm_u8x16_sub_sat(b, a)));
}

/* A square can end sooner at the bottom edge of the picture. */
/* Proof: any-loads */
STEP int
has_mixed_groups(const uint8_t *p, size_t stride, int rows)
PROMISE(
	needs(rows >= 1 && rows <= 16 && stride >= 64 && stride <= 4 * MOST_SIDE && object(p, stride * (rows - 1) + 64))
	writes()
)
{
	vec far = wasm_i32x4_splat(0);
	for (int y = 0; y < rows; y += 2)
	LOOP(writes(y, far) keeps(y >= 0 && y % 2 == 0 && y <= rows + 1) lessens(rows + 1 - y))
	{
		/* Four pixels of a row, and those below them */
		const uint8_t *const a = p + y * stride, *const b = y + 1 < rows ? a + stride : a;
		const vec now = halves_of(wasm_v128_load64_lane(a + 32, wasm_v128_load64_zero(a), 1), wasm_v128_load64_lane(b + 32, wasm_v128_load64_zero(b), 1));
		far = farther_halves(far, now, wasm_i64x2_shuffle(now, now, 1, 0));
	}
	for (int y = 0; y < rows; y += 4)
	LOOP(writes(y, far) keeps(y >= 0 && y % 4 == 0 && y <= rows + 3) lessens(rows + 3 - y))
	{
		const uint8_t *const row = p + y * stride;
		const vec a = wasm_v128_load(row), b = wasm_v128_load(row + 16), c = wasm_v128_load(row + 32), d = wasm_v128_load(row + 48);
		far = farther_halves(far, halves_of(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(c, d, 0, 2, 4, 6)),
			halves_of(wasm_i32x4_shuffle(a, b, 1, 3, 5, 7), wasm_i32x4_shuffle(c, d, 1, 3, 5, 7)));
	}
	return wasm_v128_any_true(wasm_u8x16_gt(far, wasm_i8x16_splat(UNEVEN_HALF)));
}

/* The same for the last square of a row, which can have fewer columns. The last one goes on. */
static int
has_mixed_groups_at_edge(const uint8_t *p, size_t stride, int columns, int rows)
PROMISE(
	needs(columns >= 1 && columns <= 16 && rows >= 1 && rows <= 16 && stride <= 4 * MOST_SIDE && object(p, stride * (rows - 1) + 4 * columns))
	writes()
)
{
	uint32_t copy[16][16] __attribute__((aligned(16)));
	for (int y = 0; y < rows; y++)
	COUNTS(y, rows, copy)
		for (int x = 0; x < 16; x++)
		COUNTS(x, 16, copy)
			memcpy(&copy[y][x], p + y * stride + 4 * (x < columns ? x : columns - 1), 4);
	return has_mixed_groups((const uint8_t *) copy, sizeof(copy[0]), rows);
}

/* Only strong differences are worth the time in large pictures: more than STRONG_COLORS levels between the colors of two groups in a
 * square. These colors are known already, so it takes less time to find them. */
enum { STRONG_COLORS = 48 };

/* Two times eight bytes, each with its halves (0), quarters (1) or single bytes (2) in the place of the ones beside them */
#define SWAPPED(v, i) ((i) == 0 ? wasm_i16x8_shuffle(v, v, 2, 3, 0, 1, 6, 7, 4, 5) : (i) == 1 ? wasm_i16x8_shuffle(v, v, 1, 0, 3, 2, 5, 4, 7, 6) : \
	wasm_i8x16_shuffle(v, v, 1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14))

/* Do two neighbouring groups of a square have such colors? */
/* Proof: any-loads; unwind has_strong_colors.0:9 has_strong_colors.1:9 */
STEP int
has_strong_colors(const uint8_t *cb, const uint8_t *cr, size_t stride)
PROMISE(
	needs(stride >= 8 && stride <= MOST_SIDE && object(cb, 7 * stride + 8) && object(cr, 7 * stride + 8))
	writes()
)
{
	const vec limit = wasm_i8x16_splat(STRONG_COLORS);
	vec rows[SIDE], low = wasm_i32x4_splat(-1), high = wasm_i32x4_splat(0), far = high;
	for (int y = 0; y < SIDE; y++) {
		rows[y] = wasm_v128_load64_lane(cr + y * stride, wasm_v128_load64_zero(cb + y * stride), 1);
		low = wasm_u8x16_min(low, rows[y]);
		high = wasm_u8x16_max(high, rows[y]);
	}
	/* If all colors are near each other, those of neighbours are, too. */
	low = wasm_u8x16_min(low, SWAPPED(low, 0));
	low = wasm_u8x16_min(low, SWAPPED(low, 1));
	low = wasm_u8x16_min(low, SWAPPED(low, 2));
	high = wasm_u8x16_max(high, SWAPPED(high, 0));
	high = wasm_u8x16_max(high, SWAPPED(high, 1));
	high = wasm_u8x16_max(high, SWAPPED(high, 2));
	if (!wasm_v128_any_true(wasm_u8x16_gt(wasm_u8x16_sub_sat(high, low), limit)))
		return 0;
	for (int y = 0; y < SIDE; y++) {
		far = farther_halves(far, rows[y], wasm_i8x16_shuffle(rows[y], rows[y], 0, 0, 1, 2, 3, 4, 5, 6, 8, 8, 9, 10, 11, 12, 13, 14));
		far = farther_halves(far, rows[y], rows[y ? y - 1 : 0]);
	}
	return wasm_v128_any_true(wasm_u8x16_gt(far, limit));
}

/* The colors of a square and around it. p is two pixels above and to the left of the square, and has two
 * more on all sides. Returns 0 if rounding could decide which color a group gets. Then the square keeps the usual ones. */
/* Proof: any-loads */
STEP int
find_tints(Groups *u, Groups *v, const uint8_t *p, size_t stride)
PROMISE(
	needs(object(u, sizeof(Groups)) && object(v, sizeof(Groups)) && stride <= 4 * MOST_SIDE && object(p, 19 * stride + 80))
	writes(*u, *v)
)
{
	const vec middle = SPLAT16(128);
	vec tied = wasm_i32x4_splat(0);
	for (int y = 0; y < 10; y += 2) {
		const uint8_t *const from[2] = { p + 2 * y * stride, p + (2 * y + 2) * stride };
		for (int k = 0; k < 2; k++) {
			const Tints a = tints_of(from[k], from[k] + 16, stride, &tied, &SHADES), b = tints_of(from[k] + 32, from[k] + 48, stride, &tied, &SHADES);
			wasm_v128_store(u->of[y + k], wasm_i16x8_sub(wasm_i16x8_narrow_i32x4(a.first, b.first), middle));
			wasm_v128_store(v->of[y + k], wasm_i16x8_sub(wasm_i16x8_narrow_i32x4(a.second, b.second), middle));
		}
		/* The last two groups of both rows */
		const Tints last = tints_of(from[0] + 64, from[1] + 64, stride, &tied, &SHADES);
		const vec c = wasm_i16x8_sub(wasm_i16x8_narrow_i32x4(last.first, last.second), middle);
		wasm_v128_store32_lane(u->of[y] + 8, c, 0);
		wasm_v128_store32_lane(u->of[y + 1] + 8, c, 1);
		wasm_v128_store32_lane(v->of[y] + 8, c, 2);
		wasm_v128_store32_lane(v->of[y + 1] + 8, c, 3);
	}
	return !wasm_v128_any_true(tied);
}

/* What the functions below need. left is the first column of a square, and top its first row. */
#define SQUARE_AT(w, left) (WRITER(w) && (w)->per == 2 && (left) >= 0 && (left) % 16 == 0 && (left) < (w)->set.width)
#define TOP_AT(w, top) ((top) >= 0 && (top) % 16 == 0 && (top) < (w)->set.height)
#define PIXELS(w) object((w)->pixels, PRODUCT((w)->set.height, 4 * (w)->set.width))

/* How far 16 numbers are behind white or black. strengths_behind() has no room for more than BEHIND, and that is enough: levels
 * would have to be off by as much before a decoder shows something else. */
INLINE vec
beyond_bytes(vec a, vec b, vec bytes)
{
	const vec more = wasm_i8x16_narrow_i16x8(wasm_i16x8_sub(a, wasm_u16x8_extend_low_u8x16(bytes)), wasm_i16x8_sub(b, wasm_u16x8_extend_high_u8x16(bytes)));
	return wasm_i8x16_max(wasm_i8x16_min(more, SPLAT8(BEHIND)), SPLAT8(-BEHIND));
}

/* The samples of a square with these colors */
/* Proof: any-loads */
STEP void
sharpen(const Writer *w, int left, const uint8_t *p, size_t stride, const Groups *u, const Groups *v)
PROMISE(
	needs(SQUARE_AT(w, left) && stride <= 4 * MOST_SIDE && object(p, 15 * stride + 64) && object(u, sizeof(Groups)) && object(v, sizeof(Groups)))
	needs(STRIPS(w))
	writes(whole(w->strip[0]), whole(w->strip[1]), whole(w->strip[2]))
)
{
	const vec middle = SPLAT16(128);
	vec any = wasm_i32x4_splat(0);
	for (int y = 0; y < SIDE; y++) {
		const Neighbours own_u = neighbours_of(u->of[y + 1]), own_v = neighbours_of(v->of[y + 1]);
		const vec c = wasm_u8x16_narrow_i16x8(wasm_i16x8_add(own_u.own, middle), wasm_i16x8_add(own_v.own, middle));
		wasm_v128_store64_lane(w->strip[1] + y * w->stride[1] + left / 2, c, 0);
		wasm_v128_store64_lane(w->strip[2] + y * w->stride[2] + left / 2, c, 1);
		for (int k = 0; k < 2; k++) {
			const Neighbours other_u = neighbours_of(u->of[y + 2 * k]), other_v = neighbours_of(v->of[y + 2 * k]);
			vec mixed_u[2], mixed_v[2];
			mix_tints(mixed_u, &own_u, &other_u);
			mix_tints(mixed_v, &own_v, &other_v);
			vec light[2];
			right_light_of_row(light, p + (2 * y + k) * stride, mixed_u, mixed_v, &SHADES);
			const vec row = wasm_u8x16_narrow_i16x8(light[0], light[1]), more = beyond_bytes(light[0], light[1], row);
			const size_t at = (2 * y + k) * w->stride[0] + left;
			wasm_v128_store(w->strip[0] + at, row);
			wasm_v128_store(BEYOND(w) + at, more);
			any = wasm_v128_or(any, more);
		}
	}
	ANY_BEYOND(w)[left / 16] = wasm_v128_any_true(any);
}

/* The same for a square at an edge of the picture. It needs a copy, because there are no pixels behind the edge. */
static void
sharpen_edge(const Writer *w, int top, int left)
PROMISE(
	needs(SQUARE_AT(w, left) && TOP_AT(w, top))
	needs(STRIPS(w) && PIXELS(w))
	writes(whole(w->strip[0]), whole(w->strip[1]), whole(w->strip[2]))
)
{
	const int columns = w->set.width, rows = w->set.height;
	uint32_t copy[20][20] __attribute__((aligned(16)));
	for (int y = 0; y < 20; y++)
	COUNTS(y, 20, whole(copy))
	{
		const int from = top + y - 2;
		const uint8_t *const row = w->pixels + line_start(from < 0 ? 0 : smaller(from, rows - 1), rows, 4 * columns);
		for (int x = 0; x < 20; x++)
		COUNTS(x, 20, whole(copy))
		{
			const int at = left + x - 2;
			memcpy(&copy[y][x], row + 4 * (at < 0 ? 0 : smaller(at, columns - 1)), 4);
		}
	}
	const Inside in = { .left = !left, .top = !top, .right = smaller((columns - 1 - left) / 2 + 1, 9), .bottom = smaller((rows - 1 - top) / 2 + 1, 9) };
	Groups u, v;
	if (!find_tints(&u, &v, (const uint8_t *) copy, sizeof(copy[0])))
		return;
	repeat_groups(&u, &in);
	repeat_groups(&v, &in);
	sharpen(w, left, (const uint8_t *) &copy[2][2], sizeof(copy[0]), &u, &v);
}

static int
are_opaque(const uint8_t *p, int n)
PROMISE(needs(n >= 1 && n <= 2 * MOST_SIDE && object(p, 4 * n)) writes())
{
	int all = 255;
	for (int i = 0; i < n; i++)
	COUNTS(i, n, all)
		all &= p[4 * i + 3];
	return all == 255;
}

/* The first entry of up to 20 lines from line i on. lines_start() tells a proof less about so many. */
/* Proof: products */
static inline uint32_t
some_lines(uint32_t i, uint32_t n, uint32_t all, uint32_t size)
PROMISE(
	needs(all <= MOST_SIDE && n >= 1 && n <= 20 && n <= all && i <= all - n && size <= 4 * MOST_SIDE)
	writes()
	gives(n * size <= PRODUCT(all, size) && returned <= PRODUCT(all, size) - n * size)
)
{
	return lines_start(i, n, all, size);
}

/* Sharpen the squares of a row of MCUs for which it is worth it. Before, they have the usual samples, and all
 * rows of colors, also those behind the picture. */
static void
sharpen_strip(const Writer *w, int top)
PROMISE(
	needs(WRITER(w) && w->per == 2 && TOP_AT(w, top))
	needs(STRIPS(w) && PIXELS(w))
	writes(whole(w->strip[0]), whole(w->strip[1]), whole(w->strip[2]), whole(w->pixels))
)
{
	const int width = w->set.width, height = w->set.height, rows = smaller(height - top, 16), next = smaller(height - top - rows, 2);
	const size_t stride = 4 * (size_t) width;
	if (next) {
		/* The colors around a square also come from the pixels below it. */
		uint8_t *const below = w->pixels + lines_start(top + rows, next, height, stride);
		if (!are_opaque(below, next * width))
			put_on_white(below, next * width);
	}
	memset(ANY_BEYOND(w), 0, (width + 15) / 16);
	const uint8_t *const first = w->pixels + some_lines(top, rows, height, stride);
	const int large = (size_t) width * height > LARGE_JPEG;
	Groups u, v;
	int sharp = 0;
	for (int left = 0; left < width; left += 16)
	LOOP(
		writes(left, sharp, u, v, whole(w->strip[0]), whole(w->strip[1]), whole(w->strip[2]))
		keeps(left >= 0 && left % 16 == 0 && left <= width + 15)
		lessens(width + 16 - left)
	)
	{
		sharp = (!large || has_strong_colors(w->strip[1] + left / 2, w->strip[2] + left / 2, w->stride[1])) &&
			(left + 16 <= width ? has_mixed_groups(first + 4 * left, stride, rows) : has_mixed_groups_at_edge(first + 4 * left, stride, width - left, rows));
		if (!sharp)
			continue;
		if (!top || !left || left + 18 > width || top + 18 > height) {
			sharpen_edge(w, top, left);
			continue;
		}
		const uint8_t *const p = w->pixels + some_lines(top - 2, 20, height, stride) + 4 * (left - 2);
		if (find_tints(&u, &v, p, stride))
			sharpen(w, left, p + 2 * stride + 8, stride, &u, &v);
	}
	/* Behind the right edge, the last column goes on. */
	if (sharp && width % 16)
		for (int y = 0; y < rows; y++)
		COUNTS(y, rows, whole(w->strip[0]))
		{
			uint8_t *const end = w->strip[0] + y * w->stride[0] + width, *const beyond = end + 16 * w->stride[0];
			memset(end, end[-1], 16 - width % 16);
			memset(beyond, beyond[-1], 16 - width % 16);
		}
	/* fill_strip() does the same for the last row of samples. */
	repeat_row(w->strip[0] + 16 * w->stride[0], w->stride[0], rows, 16);
}

/* From pixels to the samples for a row of MCUs. All rows of a component that
 * belong to the picture come from pixels, and the last one goes on. */
static void
fill_strip(const Writer *w, int row)
PROMISE(
	needs(WRITER(w) && row >= 0 && row < w->rows && w->planes == NULL)
	needs(SOURCE(w))
	writes(whole(w->strip[0]), whole(w->strip[1]), whole(w->strip[2]), whole(w->pixels))
)
{
	const int width = w->set.width, per = w->per, side = per == 2 ? 16 : SIDE, first = side * row;
	const int rows = smaller(w->set.height - first, side);
	const size_t stride = 4 * (size_t) width;
	/* Rows near one that isn't opaque often aren't, either. For the others, white behind them changes nothing. */
	int clear = 0;
	for (int y = 0; y < rows; y += per)
	LOOP(
		writes(y, clear, whole(w->strip[0]), whole(w->strip[1]), whole(w->strip[2]), whole(w->pixels))
		keeps(y >= 0 && y <= rows + per - 1 && (per == 1 || y % 2 == 0))
		lessens(rows + per - 1 - y)
	)
	{
		const int more = per == 2 && y + 1 < rows, less = per == 2 ? y / 2 : y;
		uint8_t *const p = w->pixels + lines_start(first + y, 1 + more, w->set.height, stride);
		uint8_t *const bright = w->strip[0] + y * w->stride[0], *const cb = w->strip[1] + less * w->stride[1], *const cr = w->strip[2] + less * w->stride[2];
		if (clear || !make_samples(width, per, p, more ? stride : 0, bright, w->stride[0], cb, cr)) {
			clear = 1;
			put_on_white(p, more ? 2 * width : width);
			make_samples(width, per, p, more ? stride : 0, bright, w->stride[0], cb, cr);
		}
	}
	const int less = per == 2 ? (rows + 1) / 2 : rows;
	repeat_row(w->strip[1], w->stride[1], less, SIDE);
	repeat_row(w->strip[2], w->stride[2], less, SIDE);
	if (per == 2)
		sharpen_strip(w, first);
	repeat_row(w->strip[0], w->stride[0], rows, side);
}

/* The samples of a component for row y of its blocks in a row of MCUs */
static const uint8_t *
samples_of(const Writer *w, int row, int component, int y)
{
	const size_t stride = w->stride[component];
	if (!w->planes)
		return w->strip[component] + SIDE * y * stride;
	const int all = component ? LESS_ROWS(w) : ROUND16(w->set.height);
	return w->planes + w->start[component] + lines_start(SIDE * ((component || w->per == 1 ? row : 2 * row) + y), SIDE, all, stride);
}

/* Rows of blocks of brightness in this row of MCUs which have a part of the picture */
static int
rows_in(const Writer *w, int row)
{
	return smaller(w->down - w->per * row, w->per);
}

/* An MCU can have blocks outside of the picture. They take the least room if
 * they have the mean of the block before them in the file, and nothing else. */
/* Proof: unwind fill_blocks.0:4 */
static void
fill_blocks(const Writer *w, int row)
PROMISE(
	needs(WRITER(w) && row >= 0 && row < w->rows)
	needs(MASK(&w->blocks, 0) && MASK(&w->blocks, 1) && MASK(&w->blocks, 2) && MEANS(&w->blocks))
	writes(whole(w->blocks.masks[0]), whole(w->blocks.masks[1]), whole(w->blocks.masks[2]), whole(w->blocks.means))
)
{
	const int across = w->per == 2 ? 2 * w->mcus : w->mcus, down = rows_in(w, row);
	for (int at = w->across; at < w->per * across; at++)
	LOOP(
		writes(at, whole(w->blocks.masks[0]), whole(w->blocks.masks[1]), whole(w->blocks.masks[2]), whole(w->blocks.means))
		keeps(at >= w->across && at <= w->per * across)
		lessens(w->per * across - at)
	)
	{
		/* Behind the picture on the right side, or below it */
		if (at == across && down > 1)
			at += w->across;
		if (at == w->per * across)
			break;
		w->blocks.means[at] = w->blocks.means[at < across || down > 1 ? at - 1 : (at - across) | 1];
		for (int i = 0; i < MASKS; i++)
			w->blocks.masks[i][at] = 0;
	}
}

/* The levels of a row of n blocks. If some may go behind white and black, there are samples
 * for an even number of them. beyond and any_beyond: see LIGHT_ROWS, or NULL */
static void
row_levels(const Blocks *b, int from, int n, const uint8_t *samples, const int8_t *beyond, const uint8_t *any_beyond, size_t stride, const Division *d, int behind)
PROMISE(
	needs(object(b, sizeof(Blocks)) && COUNT(b) && n >= 1 && n <= MOST_SIDE / SIDE && from >= 0 && from <= b->count - n && stride <= MOST_SIDE)
	needs(LEVELS(b) && MASK(b, 0) && MASK(b, 1) && MEANS(b) && LARGE_ONES(b))
	needs(object(samples, 7 * stride + SIDE * (behind ? (n + 1) & ~1 : n)) && object(d, sizeof(Division)))
	needs(any_beyond == NULL || object(any_beyond, (n + 1) / 2) && object(beyond, 7 * stride + SIDE * n))
	writes(whole(b->levels), whole(b->masks[0]), whole(b->masks[1]), whole(b->means), whole(b->large))
)
{
	for (int at = 0; at < n; at += CHUNK)
	LOOP(
		writes(at, whole(b->levels), whole(b->masks[0]), whole(b->masks[1]), whole(b->means), whole(b->large))
		keeps(at >= 0 && at % CHUNK == 0 && at <= n + CHUNK - 1)
		lessens(n + CHUNK - at)
	)
	{
		const int now = smaller(n - at, CHUNK);
		const uint32_t all = find_levels(b, from + at, now, samples + SIDE * at, stride, d);
		for (uint32_t large = all; large; large &= large - 1)
		LOOP(writes(large, whole(b->levels), whole(b->large)) keeps(now >= 1 && now <= CHUNK && large >> (now - 1) <= 1) lessens(large))
		{
			const int i = at + now - 1 - __builtin_ctz(large);
			keep_large(b, from + i, samples + SIDE * i, stride, d);
		}
		if (!behind)
			continue;
		for (uint32_t edges = find_edges(samples + SIDE * at, stride, now) & ~all; edges; edges &= edges - 1)
		LOOP(
			writes(edges, whole(b->levels), whole(b->masks[0]), whole(b->masks[1]), whole(b->means))
			keeps(now >= 1 && now <= CHUNK && edges >> (now - 1) <= 1)
			lessens(edges)
		)
		{
			const int i = at + now - 1 - __builtin_ctz(edges);
			push_behind(b, from + i, samples + SIDE * i, any_beyond && any_beyond[i / 2] ? beyond + SIDE * i : NULL, stride, d);
		}
	}
}

/* What changes with each row of MCUs. The last four only exist for pixels, and
 * have no bytes otherwise. */
#define ROW_STATE(w) whole((w)->blocks.levels), whole((w)->blocks.masks[0]), whole((w)->blocks.masks[1]), whole((w)->blocks.masks[2]), \
	whole((w)->blocks.means), whole((w)->blocks.large)
#define PIXEL_STATE(w) bytes((w)->strip[0], ((w)->planes == NULL) * LIGHT_ROWS(w) * (w)->stride[0]), \
	bytes((w)->strip[1], ((w)->planes == NULL) * SIDE * (w)->stride[1]), bytes((w)->strip[2], ((w)->planes == NULL) * SIDE * (w)->stride[2]), \
	bytes((w)->pixels, ((w)->planes == NULL) * PRODUCT((w)->set.height, 4 * (w)->set.width))

/* Proof: unwind make_levels.0:3 make_levels.1:3 */
static void
make_levels(const Writer *w, int row)
PROMISE(
	needs(WRITER(w) && row >= 0 && row < w->rows)
	needs(BUFFERS(w))
	needs(SOURCE(w))
	writes(ROW_STATE(w), PIXEL_STATE(w))
)
{
	const Blocks *const b = &w->blocks;
	if (!w->planes)
		fill_strip(w, row);
	const int sharp = !w->planes && w->per == 2;
	for (int y = 0; y < rows_in(w, row); y++)
		row_levels(b, y ? 2 * w->mcus : 0, w->across, samples_of(w, row, 0, y), sharp ? BEYOND(w) + SIDE * y * w->stride[0] : NULL, sharp ? ANY_BEYOND(w) : NULL,
			w->stride[0], &w->division[0], w->behind);
	for (int c = 1; c < COMPONENTS; c++)
		row_levels(b, first_block(w, c), w->mcus, samples_of(w, row, c, 0), NULL, NULL, w->stride[c], &w->division[1], 0);
	if (w->script == FINEST)
		find_fourth(b);
	fill_blocks(w, row);
}

/* ---- The tokens of a row ---- */

/* The tokens for 8 changes of means: 2^11 * bits of the change + its bits */
typedef struct {
	vec nibble, low, middle, high, ones, more_ones;
} MeanTables;
#define MEAN_TABLES { \
		SPLAT16(15), KEPT8(0, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4), KEPT8(0, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8), \
		KEPT8(0, 9, 10, 10, 11, 11, 11, 11, 0, 0, 0, 0, 0, 0, 0, 0), \
		KEPT8(0, 1, 3, 7, 15, 31, 63, 127, -1, -1, -1, -1, 0, 0, 0, 0), KEPT8(0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 7, 0, 0, 0, 0), \
	}
INLINE vec
mean_kinds(vec change, const MeanTables *k)
{
	/* The means of 8 bits have at most 11 bits, and so has a change. So the
	 * places are at most 15, and then sizes up to 11. Only lanes behind the end
	 * can have larger numbers, and nobody uses their tokens. */
	const vec amount = wasm_i16x8_abs(change);
	const vec size = wasm_u8x16_max(pick_or_drop(k->high, wasm_u16x8_shr(amount, 8)), wasm_u8x16_max(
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

#ifdef CBMC
#include "proofs/memory/jpeg-mean-color.h"
#endif

/* The means of n MCUs. The blocks of an MCU follow each other in this order:
 * brightness row by row, then both colors. Each one is written as the change
 * from the block of its component before it. 24 tokens are made at once, and
 * the ones behind the end don't matter. Returns the number of tokens. */
/* Proof: values; separate; no-tables; cases DC_HALVED */
STEP int
mean_tokens(const Writer *w, Scan *s, int from, int n)
PROMISE(
	needs(WRITER(w) && n >= 1 && n <= 512 && from >= 0 && from <= w->mcus - n)
	DC_CASE(w)
	needs(MEANS(&w->blocks) && object(w->tokens, 4 * TOKENS) && object(s, sizeof(Scan)))
	writes(ALL(s->before), whole(w->tokens))
	gives(returned >= 1 && returned <= 2 * TOKENS && returned == n * DC_STRIDE(w))
	gives(DC_AFTER(w, from, n, s, 0) && DC_AFTER(w, from, n, s, 1) && DC_AFTER(w, from, n, s, 2))
	gives(DC_WRITTEN(w, from, n, n, before(s->before[DC_OF(w, DC_ITEM)])))
)
{
	const MeanTables k = MEAN_TABLES;
	const vec set = wasm_i16x8_const_splat(-32768);
	const int16_t *y = w->blocks.means + w->per * from, *cb = w->blocks.means + first_block(w, 1) + from, *cr = cb + w->mcus;
	uint16_t *t = w->tokens;
	int *const last_means = s->before;
	if (w->per == 2) {
		const int16_t *below = y + 2 * w->mcus;
		vec last = wasm_i16x8_splat(last_means[0]), last_colors = wasm_i32x4_splat((last_means[1] & 0xffff) | (uint32_t) last_means[2] << 16);
		for (int i = 0; i < n; i += 4)
		LOOP(
			writes(i, last, last_colors, whole(t))
			keeps(i >= 0 && i % 4 == 0 && i <= n + 3)
			keeps(i >= n || DC_PRIOR(w, from, i, s, 0, last, 7))
			keeps(i >= n || (DC_PRIOR(w, from, i, s, 1, last_colors, 6) && DC_PRIOR(w, from, i, s, 2, last_colors, 7)))
			keeps(DC_WRITTEN(w, from, n, i, s->before[DC_OF(w, DC_ITEM)]))
			lessens(n + 3 - i)
		)
		{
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
		vec last = wasm_i16x8_splat(last_means[0]), last_blue = wasm_i16x8_splat(last_means[1]), last_red = wasm_i16x8_splat(last_means[2]);
#define CHANGE(now, last) wasm_i16x8_sub(now, wasm_i16x8_shuffle(last, now, 7, 8, 9, 10, 11, 12, 13, 14))
		for (int i = 0; i < n; i += 8)
		LOOP(
			writes(i, last, last_blue, last_red, whole(t))
			keeps(i >= 0 && i % 8 == 0 && i <= n + 7)
			keeps(i >= n || DC_PRIOR(w, from, i, s, 0, last, 7))
			keeps(i >= n || (DC_PRIOR(w, from, i, s, 1, last_blue, 7) && DC_PRIOR(w, from, i, s, 2, last_red, 7)))
			keeps(DC_WRITTEN(w, from, n, i, s->before[DC_OF(w, DC_ITEM)]))
			lessens(n + 7 - i)
		)
		{
			const vec bright = wasm_v128_load(y + i), blue = wasm_v128_load(cb + i), red = wasm_v128_load(cr + i);
			const vec a = mean_kinds(CHANGE(bright, last), &k), b = wasm_v128_or(mean_kinds(CHANGE(blue, last_blue), &k), set);
			const vec c = wasm_v128_or(mean_kinds(CHANGE(red, last_red), &k), set);
			store_pairs(t + 3 * i, even_odd(a, wasm_i32x4_shl(b, 16)), even_odd(c, a), even_odd(wasm_u32x4_shr(b, 16), c));
			last = bright;
			last_blue = blue;
			last_red = red;
		}
	}
	last_means[0] = y[n - 1];
	last_means[1] = cb[n - 1];
	last_means[2] = cr[n - 1];
	return n * (w->per == 2 ? 6 : 3);
}

#ifdef CBMC
#include "proofs/memory/jpeg-change.h"
#endif

/* Block i of an MCU */
static int
block_of_mcu(const Writer *w, int mcu, int i)
PROMISE(
	needs(WRITER(w) && mcu >= 0 && mcu < w->mcus && i >= 0 && i < (w->per == 2 ? 6 : 3))
	writes()
	gives(returned >= 0 && returned < w->blocks.count)
	gives(returned == CHANGE_BLOCK(w, mcu, i))
)
{
	if (w->per == 1 || i > 3)
		return i * w->mcus + mcu;
	return (i > 1 ? 2 * w->mcus : 0) + 2 * mcu + (i & 1);
}

/* Means and levels of n MCUs, in the same order */
/* Proof: separate */
STEP int
all_tokens(const Writer *w, Scan *s, int from, int n)
PROMISE(
	needs(WRITER(w) && n >= 1 && n <= (w->per == 2 ? 5 : 10) && from >= 0 && from <= w->mcus - n)
	needs(BUFFERS(w) && object(s, sizeof(Scan)))
	writes(ALL(s->before), whole(w->tokens))
	gives(returned >= 0 && returned <= 2 * TOKENS)
)
{
	const Blocks *const b = &w->blocks;
	const int bright = w->per == 2 ? 4 : 1, all = bright + 2;
	uint16_t *const t = w->tokens;
	int count = 0;
	only_proof(int visited = 0, emitted = 0;)
	for (int i = 0, mcu = from; mcu < from + n; i++)
	LOOP(
		writes(i, mcu, count, visited, emitted, ALL(s->before), whole(t))
		keeps(mcu >= from && mcu <= from + n && i >= 0 && i < all && count >= 0 && count <= (MOST_TOKENS + 2) * ((mcu - from) * (w->per == 2 ? 6 : 3) + i))
		keeps(i >= 0 && i < all && (mcu < from + n || i == 0))
		keeps(emitted == count && visited == (mcu - from) * CHANGE_GROUP(w) + i)
		lessens(from + n - mcu, all - i)
	)
	{
		const int component = i < bright ? 0 : 1 + i - bright, set = (component > 0) << 8;
		const int block = block_of_mcu(w, mcu, i), mean = b->means[block], change = mean - (int16_t) s->before[component];
		only_proof(
			const int item = visited % CHANGE_GROUP(w);
			const int expected = CHANGE_BLOCK(w, from + visited / CHANGE_GROUP(w), item), which = CHANGE_COMPONENT(w, item);
			const int start = emitted, prior = (int16_t) s->before[which];
			const int y = s->before[0], cb = s->before[1], cr = s->before[2];
		)
		s->before[component] = mean;
		count += (int) (put_level(t + count, set | MEAN, 4, change, LESS_PLAIN) - (t + count));
		only_proof(
			__CPROVER_assert(component == which && block == expected && s->before[which] == w->blocks.means[expected] &&
				(which == 0 || s->before[0] == y) && (which == 1 || s->before[1] == cb) &&
				(which == 2 || s->before[2] == cr) &&
				CHANGE_SAYS(t + start, (which != 0), count - start, w->blocks.means[expected] - prior),
				"the DC token follows its own component");
			Issued issued;
		)
		count += put_levels(t + count, b, block, set only_proof(, &issued));
		if (i == all - 1) {
			i = -1;
			mcu++;
		}
	}
	only_proof(__CPROVER_assert(visited == n * CHANGE_GROUP(w) && emitted == count, "the sequential row ends at the last AC word");)
	return count;
}

/* What happens to tokens: they are always counted first. Then they either wait,
 * or another pass makes them again. */
typedef struct {
	enum { COUNT_ONLY, KEEP, WRITE } use;
	BitWriter *bits;
	const uint64_t *codes;         /* only to write */
} Goal;
#define GOAL(g) (object((g)->bits, sizeof(BitWriter)) && (g)->bits->count < 8 && \
	object((g)->bits->out, sizeof(Output)) && ((g)->use != WRITE || object((g)->codes, 8 * KINDS)))
#define GOAL_STATE(g) (g)->bits->bits, (g)->bits->count, *(g)->bits->out
#define GOAL_STAYS(g) ((g)->bits->count < 8)

static int
use_tokens(Scan *s, int type, const void *tokens, int n, const Goal *g)
PROMISE(
	needs(object(s, sizeof(Scan)) && type >= MEANS && type <= EVERYTHING && n >= 0 && n <= (type == LAST ? 1 : 2) * MOST_AT_ONCE)
	needs(object(tokens, TOKEN_SIZE(type) * n) && object(g, sizeof(Goal)))
	needs(GOAL(g))
	writes(ALL(s->counts), s->tokens, heap, GOAL_STATE(g))
	gives(GOAL_STAYS(g))
)
{
	if (g->use == WRITE)
		return write_packed(g->bits, tokens, n, g->codes, type);
	only_proof(int where;)
	if (type == MEANS)
		count_means(s->counts, tokens, n only_proof(, &where));
	else if (type == LAST)
		count_last(s->counts, tokens, n only_proof(, &where));
	else if (type == EVERYTHING)
		count_everything(s->counts, tokens, n only_proof(, &where));
	else
		count_tokens(s->counts, tokens, n only_proof(, &where));
	return g->use != KEEP || output_write(&s->tokens, tokens, (size_t) n * TOKEN_SIZE(type));
}

/* What a scan changes, apart from the goal */
#define SCAN_STATE(w, s) *(s), *(w)->list, whole((w)->tokens), heap
/* The promise of a function which makes tokens with a complete row of levels */
#define SCANS(w, s, p, g, ...) PROMISE( \
	needs(WRITER(w) && object(s, sizeof(Scan)) && object(p, sizeof(Plan)) && PLAN(p) && object(g, sizeof(Goal)) && (__VA_ARGS__)) \
	needs(BUFFERS(w)) \
	needs(GOAL(g)) \
	writes(SCAN_STATE(w, s), GOAL_STATE(g)) \
	gives(LONGER_RUN((s)->run) && GOAL_STAYS(g)) \
)

#if defined(CBMC) && defined(VALUES)
#include "proofs/memory/jpeg-end-write.h"
#endif

/* Blocks which ended without a token for it get one now. */
/* Proof: values; separate; z3 */
static int
end_run(const Writer *w, Scan *s, const Plan *p, const Goal *g)
PROMISE(
	needs(object(w, sizeof(Writer)) && object(w->tokens, 4 * TOKENS) && object(s, sizeof(Scan)) && LONGER_RUN(s->run))
	needs(object(p, sizeof(Plan)) && PLAN(p) && object(g, sizeof(Goal)))
	needs(GOAL(g))
	writes(s->run, ALL(s->counts), s->tokens, whole(w->tokens), heap, GOAL_STATE(g))
	gives(s->run == 0 && GOAL_STAYS(g))
)
{
	only_proof(const int pending = s->run;)
	const int run = s->run;
	if (!run)
		return 1;
	s->run = 0;
	if (p->type == LAST) {
		const uint32_t token = run_token(run);
		return use_tokens(s, LAST, &token, 1, g);
	}
	return use_tokens(s, p->type, w->tokens, (int) (put_run(w->tokens, run) - w->tokens), g);
}

#undef use_tokens

/* A scan with all components for a row of MCUs */
static int
scan_together(const Writer *w, Scan *s, const Plan *p, const Goal *g)
SCANS(w, s, p, g, s->run == 0 && (p->type == MEANS || p->type == EVERYTHING))
{
	/* The tokens of this many MCUs fit into w->tokens. */
	const int chunk = p->type == MEANS ? 512 : w->per == 2 ? 5 : 10;
	for (int at = 0; at < w->mcus; at += chunk)
	LOOP(
		writes(at, SCAN_STATE(w, s), GOAL_STATE(g))
		keeps(at >= 0 && at <= w->mcus + chunk - 1 && s->run == 0 && GOAL_STAYS(g))
		lessens(w->mcus + chunk - at)
	)
	{
		const int n = smaller(w->mcus - at, chunk), count = p->type == MEANS ? mean_tokens(w, s, at, n) : all_tokens(w, s, at, n);
		if (!use_tokens(s, p->type, w->tokens, count, g))
			return 0;
	}
	return 1;
}

/* n blocks from this one on, for a scan with one component */
static int
scan_blocks(const Writer *w, Scan *s, const Plan *p, int first, int n, const Goal *g)
SCANS(w, s, p, g, LONGER_RUN(s->run) && (p->type == FIRST || p->type == LAST) && n >= 1 && n <= w->mcus * w->per && first >= 0 && first <= w->blocks.count - n)
{
	for (int at = 0; at < n; at += CHUNK)
	LOOP(
		writes(at, SCAN_STATE(w, s), GOAL_STATE(g))
		keeps(at >= 0 && at <= n + CHUNK - 1 && LONGER_RUN(s->run) && GOAL_STAYS(g))
		lessens(n + CHUNK - at)
	)
	{
		const int now = smaller(n - at, CHUNK);
		if (s->run > MOST_RUN - CHUNK && !end_run(w, s, p, g))
			return 0;
		only_proof(TokenBatch batch;)
		const Tokens t = p->type == FIRST ? first_tokens(s, p, &w->blocks, first + at, now, w->list, w->tokens only_proof(, &batch))
			: last_tokens(s, p, &w->blocks, first + at, now, w->list, (uint32_t *) w->tokens only_proof(, &batch));
		if (!use_tokens(s, p->type, t.in_room ? (const void *) w->tokens : w->list->tokens, t.count, g))
			return 0;
	}
	return 1;
}

/* A scan with one component. It has only blocks with a part of the picture
 * (T.81, A.2.2). */
/* Proof: unwind scan_alone.0:3 */
static int
scan_alone(const Writer *w, Scan *s, const Plan *p, int row, const Goal *g)
SCANS(w, s, p, g, LONGER_RUN(s->run) && (p->type == FIRST || p->type == LAST) && row >= 0 && row < w->rows)
{
	const int component = p->component, down = component ? 1 : rows_in(w, row);
	for (int y = 0; y < down; y++)
		if (!scan_blocks(w, s, p, component ? first_block(w, component) : y ? 2 * w->mcus : 0, component ? w->mcus : w->across, g))
			return 0;
	return 1;
}

/* All tokens of a scan for this row of MCUs, or for the end after the last one */
static int
scan_row(const Writer *w, Scan *s, const Plan *p, int row, const Goal *g)
SCANS(w, s, p, g, row >= 0 && row <= w->rows)
{
	/* Only scans with one component have runs, and they are never longer. */
	if (p->type == MEANS || p->type == EVERYTHING || !LONGER_RUN(s->run))
		s->run = 0;
	if (row == w->rows)
		return end_run(w, s, p, g);
	return p->type == FIRST || p->type == LAST ? scan_alone(w, s, p, row, g) : scan_together(w, s, p, g);
}

/* Whether a color has a level in this row of MCUs. All of its samples are 128 otherwise. */
static int
has_colors(const Writer *w)
PROMISE(
	needs(WRITER(w) && BUFFERS(w))
	writes()
)
{
	const int first = first_block(w, 1), n = 2 * w->mcus;
	const uint64_t *const ones = w->blocks.masks[0] + first;
	const int16_t *const means = w->blocks.means + first;
	uint64_t some = 0;
	for (int i = 0; i < n; i++)
	LOOP(writes(i, some) keeps(i >= 0 && i <= n) lessens(n - i))
		some |= ones[i] | (uint16_t) means[i];
	return some != 0;
}

#ifdef CBMC
#include "proofs/memory/jpeg-mean-field.h"
#endif

/* The tokens for the means of n blocks from the first one on, in a file with brightness only. There is room for 7 more. */
/* Proof: values; separate; no-tables */
static int
gray_means(const Writer *w, Scan *s, int first, int n)
PROMISE(
	needs(WRITER(w) && n >= 1 && n <= 1024 && first >= 0 && first <= w->blocks.count - n)
	needs(BUFFERS(w) && object(s, sizeof(Scan)))
	writes(ALL(s->before), whole(w->tokens))
	gives(returned == n)
	gives(s->before[0] == GRAY_LEVEL(w, first, n - 1))
	gives(s->before[1] == before(s->before[1]) && s->before[2] == before(s->before[2]))
	gives(GRAY_RECORDED(w, first, n, n, before(s->before[0])))
)
{
	const MeanTables k = MEAN_TABLES;
	const int16_t *const means = w->blocks.means + first;
	vec last = wasm_i16x8_splat(s->before[0]);
	for (int i = 0; i < n; i += 8)
	LOOP(
		writes(i, last, whole(w->tokens))
		keeps(i >= 0 && i % 8 == 0 && i <= n + 7)
		keeps(i >= n || wasm_i16x8_extract_lane(last, 7) == (i ? means[i - 1] : (int16_t) s->before[0]))
		keeps(GRAY_RECORDED(w, first, n, i, s->before[0]))
		lessens(n + 7 - i)
	)
	{
		const vec now = wasm_v128_load(means + i);
		wasm_v128_store(w->tokens + i, mean_kinds(wasm_i16x8_sub(now, wasm_i16x8_shuffle(last, now, 7, 8, 9, 10, 11, 12, 13, 14)), &k));
		last = now;
	}
	s->before[0] = means[n - 1];
	return n;
}

/* The same with all of their levels */
/* Proof: separate */
static int
gray_levels(const Writer *w, Scan *s, int first, int n)
PROMISE(
	needs(WRITER(w) && n >= 1 && n <= 30 && first >= 0 && first <= w->blocks.count - n)
	needs(BUFFERS(w) && object(s, sizeof(Scan)))
	writes(ALL(s->before), whole(w->tokens))
	gives(returned >= 0 && returned <= 2 * TOKENS)
)
{
	uint16_t *const t = w->tokens;
	int count = 0;
	only_proof(int visited = 0, emitted = 0;)
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, count, visited, emitted, ALL(s->before), whole(t))
		keeps(i >= 0 && i <= n && count >= 0 && count <= (MOST_TOKENS + 2) * i)
		keeps(emitted == count && visited == i)
		lessens(n - i)
	)
	{
		const int mean = w->blocks.means[first + i], change = mean - (int16_t) s->before[0];
		only_proof(
			const int expected = first + visited, which = 0;
			const int start = emitted, prior = (int16_t) s->before[which];
			const int y = s->before[0], cb = s->before[1], cr = s->before[2];
		)
		s->before[0] = mean;
		count += (int) (put_level(t + count, MEAN, 4, change, LESS_PLAIN) - (t + count));
		only_proof(
			__CPROVER_assert(s->before[which] == w->blocks.means[expected] &&
				(which == 0 || s->before[0] == y) && (which == 1 || s->before[1] == cb) &&
				(which == 2 || s->before[2] == cr) &&
				CHANGE_SAYS(t + start, (which != 0), count - start, w->blocks.means[expected] - prior),
				"the gray DC token follows the previous square");
			Issued issued;
		)
		count += put_levels(t + count, &w->blocks, first + i, 0 only_proof(, &issued));
	}
	only_proof(__CPROVER_assert(visited == n && emitted == count, "the sequential row ends at the last AC word");)
	return count;
}

#ifdef CBMC
#undef put_levels
#endif

/* A row of blocks from this one on, for a scan of means or of everything in a file with brightness only */
static int
scan_gray_blocks(const Writer *w, Scan *s, const Plan *p, int first, const Goal *g)
SCANS(w, s, p, g, LONGER_RUN(s->run) && (p->type == MEANS || p->type == EVERYTHING) && first >= 0 && first <= w->blocks.count - w->across)
{
	/* The tokens of this many blocks fit into w->tokens. */
	const int chunk = p->type == MEANS ? 1024 : 30;
	for (int at = 0; at < w->across; at += chunk)
	LOOP(
		writes(at, SCAN_STATE(w, s), GOAL_STATE(g))
		keeps(at >= 0 && at <= w->across + chunk - 1 && LONGER_RUN(s->run) && GOAL_STAYS(g))
		lessens(w->across + chunk - at)
	)
	{
		const int n = smaller(w->across - at, chunk);
		const int count = p->type == MEANS ? gray_means(w, s, first + at, n) : gray_levels(w, s, first + at, n);
		if (!use_tokens(s, p->type, w->tokens, count, g))
			return 0;
	}
	return 1;
}

/* Such a scan for a row of MCUs. Its blocks come row by row. */
/* Proof: unwind scan_gray.0:3 */
static int
scan_gray(const Writer *w, Scan *s, const Plan *p, int row, const Goal *g)
SCANS(w, s, p, g, (p->type == MEANS || p->type == EVERYTHING) && row >= 0 && row <= w->rows)
{
	const int down = row < w->rows ? rows_in(w, row) : 0;
	s->run = 0;
	for (int y = 0; y < down; y++)
		if (!scan_gray_blocks(w, s, p, y ? 2 * w->mcus : 0, g))
			return 0;
	return 1;
}

#define SCAN_BUFFER(w) object((w)->scan, MOST_SCANS * sizeof(Scan))

static void
start_scans(Scan *scan)
PROMISE(
	needs(object(scan, MOST_SCANS * sizeof(Scan)))
	writes(whole(scan))
)
{
	memset(scan, 0, MOST_SCANS * sizeof(*scan));
}

/* The tokens of all scans for a row of MCUs, or for the end */
static int
scan_all(const Writer *w, int row, const Goal *g)
PROMISE(
	needs(WRITER(w) && row >= 0 && row <= w->rows && object(g, sizeof(Goal)))
	needs(GOAL(g))
	needs(BUFFERS(w) && SCAN_BUFFER(w))
	writes(whole(w->scan), *w->list, whole(w->tokens), heap, GOAL_STATE(g))
	gives(GOAL_STAYS(g))
)
{
	for (int k = 0; k < SCANS_OF[w->script]; k++)
	LOOP(
		writes(k, whole(w->scan), *w->list, whole(w->tokens), heap, GOAL_STATE(g))
		keeps(k >= 0 && k <= SCANS_OF[w->script] && GOAL_STAYS(g))
		lessens(SCANS_OF[w->script] - k)
	)
	{
		const Plan plan = plan_of(w->script, k);
		if (!scan_row(w, &w->scan[k], &plan, row, g))
			return 0;
	}
	return 1;
}

static int
make_tokens(const Writer *w, int keep)
PROMISE(
	needs(WRITER(w))
	needs(BUFFERS(w) && SCAN_BUFFER(w))
	needs(SOURCE(w))
	writes(ROW_STATE(w), whole(w->scan), *w->list, whole(w->tokens), heap, PIXEL_STATE(w))
)
{
	Output nothing = { 0 };
	BitWriter unused = { .out = &nothing };
	const Goal goal = { .use = keep ? KEEP : COUNT_ONLY, .bits = &unused };
	for (int row = 0; row <= w->rows; row++)
	LOOP(
		writes(row, ROW_STATE(w), whole(w->scan), *w->list, whole(w->tokens), heap, unused.bits, unused.count, nothing, PIXEL_STATE(w))
		keeps(row >= 0 && row <= w->rows + 1 && unused.count < 8)
		lessens(w->rows + 1 - row)
	)
	{
		if (row < w->rows)
			make_levels(w, row);
		if (!scan_all(w, row, &goal))
			return 0;
		Scan *const gray = &w->scan[GRAY];
		const Plan first = plan_of(w->script, 0);
		if (row < w->rows && !gray->colored && (gray->colored = !w->set.progressive || w->set.profile_size || has_colors(w)))
			output_clear(&gray->tokens);
		if (!gray->colored && !scan_gray(w, gray, &first, row, &goal))
			return 0;
	}
	return 1;
}

/* Write the tokens which waited, and free their memory. */
static int
write_kept(Output *tokens, int type, BitWriter *bits, const uint64_t *codes)
PROMISE(
	needs(object(tokens, sizeof(Output)) && type >= MEANS && type <= EVERYTHING && object(bits, sizeof(BitWriter)) && bits->count < 8)
	needs(object(bits->out, sizeof(Output)) && object(codes, 8 * KINDS))
	writes(*tokens, bits->bits, bits->count, *bits->out, heap)
	gives(bits->count < 8)
)
{
	const Piece *next = tokens->first;
	for (size_t left = tokens->size, now; left; left -= now)
	LOOP(writes(pointer(next), left, now, bits->bits, bits->count, *bits->out, heap) keeps(bits->count < 8) lessens(left))
	{
		const Piece *const p = piece_at(next);
		now = p && p->size <= left ? p->size : 0;
		if (!now || now > 1 << 28 || !write_packed(bits, p->data, (int) (now / TOKEN_SIZE(type)), codes, type))
			return 0;
		next = p->next;
	}
	output_clear(tokens);
	return 1;
}

/* Make the tokens of a scan again, and write them. */
static int
write_again(const Writer *w, Scan *s, const Plan *p, BitWriter *bits, const uint64_t *codes, int gray)
PROMISE(
	needs(WRITER(w) && object(s, sizeof(Scan)) && object(p, sizeof(Plan)) && PLAN(p))
	needs(BUFFERS(w))
	needs(SOURCE(w))
	needs(object(bits, sizeof(BitWriter)) && bits->count < 8 && object(bits->out, sizeof(Output)) && object(codes, 8 * KINDS))
	writes(ROW_STATE(w), SCAN_STATE(w, s), bits->bits, bits->count, *bits->out, PIXEL_STATE(w))
	gives(bits->count < 8)
)
{
	const Goal goal = { .use = WRITE, .bits = bits, .codes = codes };
	memset(s->before, 0, sizeof(s->before));
	s->run = 0;
	for (int row = 0; row <= w->rows; row++)
	LOOP(
		writes(row, ROW_STATE(w), SCAN_STATE(w, s), bits->bits, bits->count, *bits->out, PIXEL_STATE(w))
		keeps(row >= 0 && row <= w->rows + 1 && bits->count < 8)
		lessens(w->rows + 1 - row)
	)
	{
		if (row < w->rows)
			make_levels(w, row);
		if (!(gray && (p->type == MEANS || p->type == EVERYTHING) ? scan_gray(w, s, p, row, &goal) : scan_row(w, s, p, row, &goal)))
			return 0;
	}
	return 1;
}

static int
write_scan(const Writer *w, Scan *s, const Plan *p, int kept, const Table *t, Output *out, int gray)
PROMISE(
	needs(WRITER(w) && object(s, sizeof(Scan)) && object(p, sizeof(Plan)) && PLAN(p) && TABLE(t) && object(out, sizeof(Output)))
	needs(BUFFERS(w))
	needs(SOURCE(w))
	writes(ROW_STATE(w), SCAN_STATE(w, s), *out, PIXEL_STATE(w))
)
{
	BitWriter writer = { .out = out };
	return write_scan_header(out, p, t, gray) &&
		(kept ? write_kept(&s->tokens, p->type, &writer, t->bits) : write_again(w, s, p, &writer, t->bits, gray)) && end_bits(&writer);
}

/* If a scan of one color is followed by the same one of the other color, both can have one
 * code: a decoder keeps it. Then this changes the table and returns 1. */
static int
share_code(const Writer *w, int scan, Table *t)
PROMISE(
	needs(WRITER(w) && SCAN_BUFFER(w) && scan >= 0 && scan < SCANS_OF[w->script] && TABLE(t))
	writes(*t)
	gives(ALL_CODES(t))
)
{
	if (scan + 1 >= SCANS_OF[w->script])
		return 0;
	const Plan now = plan_of(w->script, scan), next = plan_of(w->script, scan + 1);
	if (now.component != 1 || next.component != 2 || next.type != now.type || next.from != now.from || next.to != now.to || next.low != now.low)
		return 0;
	const uint32_t *const one = w->scan[scan].counts, *const other = w->scan[scan + 1].counts;
	uint32_t both[KINDS];
	for (int i = 0; i < KINDS; i++)
	COUNTS(i, KINDS, ALL(both))
		both[i] = one[i] + other[i];
	Table own, together;
	find_codes(&own, other, now.type);
	find_codes(&together, both, now.type);
	/* A segment begins with 4 bytes. */
	if (size_of(&together, both) >= size_of(t, one) + size_of(&own, other) + 8 * 4)
		return 0;
	*t = together;
	return 1;
}

static void
drop_tokens(Scan *scan)
PROMISE(
	needs(object(scan, MOST_SCANS * sizeof(Scan)))
	writes(whole(scan), heap)
)
{
	for (int i = 0; i < MOST_SCANS; i++)
	COUNTS(i, MOST_SCANS, whole(scan), heap)
		output_clear(&scan[i].tokens);
}

/* Planes have complete blocks of 16 × 16 pixels, and pixels become samples 16
 * columns at a time. */
static void
place_samples(Writer *w)
{
	const size_t across = ROUND16(w->set.width), less = w->per == 2 ? across / 2 : across;
	w->stride[0] = across;
	w->stride[1] = w->stride[2] = less;
	if (w->planes) {
		w->start[1] = product(ROUND16(w->set.height), across);
		w->start[2] = w->start[1] + product(LESS_ROWS(w), less);
		return;
	}
	w->strip[0] = malloc(LIGHT_ROWS(w) * across);
	w->strip[1] = malloc(SIDE * less);
	w->strip[2] = malloc(SIDE * less);
}

/* Its blocks of memory, maybe not all of them */
#define WRITER_OWNED(w) (OWNED((w)->strip[0]) && OWNED((w)->strip[1]) && OWNED((w)->strip[2]) && OWNED((w)->blocks.levels) && \
	OWNED((w)->blocks.masks[0]) && OWNED((w)->blocks.masks[1]) && OWNED((w)->blocks.masks[2]) && OWNED((w)->blocks.means) && \
	OWNED((w)->blocks.large) && OWNED((w)->tokens) && OWNED((w)->list))
/* Proof: unwind drop_writer.0:4 drop_writer.1:4 */
static void
drop_writer(Writer *w)
PROMISE(
	needs(object(w, sizeof(Writer)))
	needs(WRITER_OWNED(w))
	needs(w->scan == NULL || SCAN_BUFFER(w))
	writes(heap; IF_ANY(w->scan))
	frees(w, w->strip[0], w->strip[1], w->strip[2], w->blocks.levels, w->blocks.masks[0], w->blocks.masks[1], w->blocks.masks[2],
		w->blocks.means, w->blocks.large, w->tokens, w->list, w->scan)
)
{
	if (w->scan)
		drop_tokens(w->scan);
	free(w->scan);
	for (int i = 0; i < COMPONENTS; i++)
		free(w->strip[i]);
	free(w->blocks.levels);
	for (int i = 0; i < MASKS; i++)
		free(w->blocks.masks[i]);
	free(w->blocks.means);
	free(w->blocks.large);
	free(w->tokens);
	free(w->list);
	free(w);
}

/* Either pixels or planes. Returns NULL if memory runs out. */
/* Proof: unwind new_writer.0:3 new_writer.1:4 */
static Writer *
new_writer(const JpegSettings *s, uint8_t *pixels, const uint8_t *planes)
PROMISE(
	needs(object(s, sizeof(JpegSettings)) && JPEG_SETTINGS(s))
	needs(JPEG_PROFILE(s))
	needs(planes ? pixels == NULL && object(planes, JPEG_PLANES(s)) : object(pixels, PRODUCT(s->height, 4 * s->width)))
	writes(heap)
	gives(returned == NULL || (WRITER(returned) && points(returned->pixels, pixels) && points(returned->planes, planes)))
	gives(returned == NULL || (returned->set.width == s->width && returned->set.height == s->height && returned->set.quality == s->quality && returned->set.halved == s->halved &&
		returned->set.profile_size == s->profile_size && (s->profile_size == 0 || points(returned->set.profile, s->profile))))
	gives(returned == NULL || OWN_SAMPLES(returned))
	gives(returned == NULL || BUFFERS(returned))
	gives(returned == NULL || SCAN_BUFFER(returned))
)
{
	Writer *const w = calloc(1, sizeof(*w));
	if (!w)
		return NULL;
	w->set = *s;
	w->script = choose_script(s);
	w->pixels = pixels;
	w->planes = planes;
	w->per = s->halved ? 2 : 1;
	const int side = SIDE * w->per;
	w->mcus = (s->width + side - 1) / side;
	w->rows = (s->height + side - 1) / side;
	w->across = (s->width + SIDE - 1) / SIDE;
	w->down = (s->height + SIDE - 1) / SIDE;
	for (int i = 0; i < 2; i++) {
		find_steps(w->steps[i], i, s->quality, s->halved);
		prepare_division(&w->division[i], w->steps[i], i, s->quality, s->halved);
	}
	w->behind = are_coarse(w->steps[0]);
	place_samples(w);
	const int blocks = first_block(w, 3);
	Blocks *const b = &w->blocks;
	b->count = blocks;
	b->levels = malloc((blocks + CHUNK) * SQUARE);
	for (int i = 0; i < MASKS; i++)
		b->masks[i] = malloc((blocks + 1) * sizeof(uint64_t));
	b->means = malloc((blocks + 8) * sizeof(int16_t));
	b->large = malloc((blocks + CHUNK) * SQUARE * sizeof(int16_t));
	w->tokens = malloc(TOKENS * sizeof(uint32_t));
	w->list = malloc(sizeof(*w->list));
	w->scan = malloc(MOST_SCANS * sizeof(*w->scan));
	if (w->scan)
		start_scans(w->scan);
	if ((planes || (w->strip[0] && w->strip[1] && w->strip[2])) && b->levels && b->masks[0] && b->masks[1] && b->masks[2] &&
			b->means && b->large && w->tokens && w->list && w->scan)
		return w;
	drop_writer(w);
	return NULL;
}

/* Is a file with brightness only right, and shorter? Decoders show it exactly like one whose colors have no levels. Its
 * blocks have another order, which can take more bits for means. A baseline file always has colors, since some old programs
 * treat gray files in another way. So has one with a profile, which is for the colors of the source. */
static int
is_gray_smaller(const Writer *w)
PROMISE(
	needs(WRITER(w) && SCAN_BUFFER(w))
	writes()
	gives(returned == 0 || returned == 1)
)
{
	if (w->scan[GRAY].colored)
		return 0;
	const int type = plan_of(w->script, 0).type;
	Table all, one;
	find_codes(&all, w->scan[0].counts, type);
	find_codes(&one, w->scan[GRAY].counts, type);
	/* The steps of the colors, their places in the frame and in this scan, and their own scans */
	int less = SQUARE + 1 + 6 + 4;
	for (int i = 0; i < SCANS_OF[w->script]; i++)
	LOOP(
		writes(i, less)
		keeps(i >= 0 && i <= SCANS_OF[w->script] && less >= 0 && less <= SQUARE + 11 + 11 * i)
		lessens(SCANS_OF[w->script] - i)
	)
		less += plan_of(w->script, i).component ? 11 : 0;
	/* A byte 255 takes two (T.81, B.1.1.5), and nobody knows yet how many there are: about one in 256. */
	const uint64_t size = size_of(&one, w->scan[GRAY].counts);
	return size + size / 256 <= size_of(&all, w->scan[0].counts) + 8 * less;
}

static int
write_file(const Writer *w, Output *out)
PROMISE(
	needs(WRITER(w) && object(out, sizeof(Output)))
	needs(w->set.profile_size == 0 || object(w->set.profile, w->set.profile_size))
	needs(BUFFERS(w) && SCAN_BUFFER(w))
	needs(SOURCE(w))
	writes(ROW_STATE(w), whole(w->scan), *w->list, whole(w->tokens), *out, heap, PIXEL_STATE(w))
)
{
	const int kept = !w->set.careful && make_tokens(w, 1);
	if (!kept) {
		/* There is no room for all tokens. */
		drop_tokens(w->scan);
		start_scans(w->scan);
		make_tokens(w, 0);
	}
	Table t = { 0 };
	const int gray = is_gray_smaller(w);
	if (!write_header(out, &w->set, (const uint8_t (*)[SQUARE]) w->steps, w->script != AT_ONCE_ALL, gray))
		return 0;
	int shared = 0;
	for (int i = 0; i < SCANS_OF[w->script]; i++)
	LOOP(
		writes(i, t, shared, ROW_STATE(w), whole(w->scan), *w->list, whole(w->tokens), *out, heap, PIXEL_STATE(w))
		keeps(i >= 0 && i <= SCANS_OF[w->script] && ALL_CODES(&t))
		lessens(SCANS_OF[w->script] - i)
	)
	{
		const Plan plan = plan_of(w->script, i);
		if (gray && plan.component)
			continue;
		Scan *const s = &w->scan[gray && i == 0 ? GRAY : i];
		if (shared) {
			memset(t.codes, 0, sizeof(t.codes));
			shared = 0;
		} else {
			find_codes(&t, s->counts, plan.type);
			shared = share_code(w, i, &t);
		}
		if (!write_scan(w, s, &plan, kept, &t, out, gray))
			return 0;
	}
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
