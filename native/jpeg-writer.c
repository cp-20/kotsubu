/* From pixels to a JPEG file (ITU-T T.81). Each row of MCUs becomes squares of
 * samples, then levels, and then tokens for each scan. The best codes for
 * them are only known at the end of the picture, so the tokens wait until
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
enum { MASKS = 3, LARGE = 124 };
typedef struct {
	/* 64 for each block: samples, row by row. Then levels, in the order of the
	 * file. The first one, the mean, isn't among them. Levels with more than 7
	 * bits aren't exact. */
	int8_t *levels;
	uint64_t *masks[MASKS];        /* which levels are at least 1, 2 and 4 */
	int16_t *means;
	int16_t *large;                /* 64 exact levels, only for blocks with one of LARGE or more */
} Blocks;

/* ---- From pixels to samples ----
 *
 * JFIF says what brightness and colors are. All numbers here are 128 less. The
 * weights are times 2^15. Those for brightness have the sum 2^15, and those for
 * a color 0. Opaque pixels have alpha 255. Its weight rounds the sum, and for
 * brightness it also subtracts 128: -255 * 2^14 = -128 * 2^15 + 2^14.
 *
 * Samples are up to 0.51 from the exact values. Colors with half the size are
 * means of four pixels. */

#define BRIGHT_BLUE_RED PAIR16(3735, 9798)
#define BRIGHT_GREEN PAIR16(19235, -16384)
#define BLUE_BLUE_RED PAIR16(16384, -5529)
#define BLUE_GREEN PAIR16(-10855, 64)
#define RED_BLUE_RED PAIR16(-2664, 16384)
#define RED_GREEN PAIR16(-13720, 64)
#define LOW_BYTES SPLAT16(255)

/* Weigh four pixels, or sums of pixels. blue_red and green_alpha are pairs of 16 bits. */
#define WEIGH(blue_red, green_alpha, name, shift) wasm_i32x4_shr(wasm_i32x4_add( \
	wasm_i32x4_dot_i16x8(blue_red, name##_BLUE_RED), wasm_i32x4_dot_i16x8(green_alpha, name##_GREEN)), shift)

/* Is the alpha of all pixels 255, if this is their bitwise and? */
INLINE int
all_opaque(vec all)
{
	return wasm_i32x4_all_true(wasm_i32x4_eq(wasm_v128_or(all, wasm_i32x4_const_splat(0xffffff)), wasm_i32x4_const_splat(-1)));
}

/* Two rows of pixels to two rows of n squares of each component. Returns
 * whether all pixels were opaque. */
STEP int
whole_rows(const uint8_t *p, size_t stride, int n, int8_t *y, int8_t *cb, int8_t *cr)
{
	vec all = wasm_i32x4_const_splat(-1);
	for (int i = 0; i < n; i++) {
		vec bright[2], blue[2], red[2];
		for (int row = 0; row < 2; row++) {
			const uint8_t *const at = p + 32 * i + row * stride;
			const vec b = wasm_v128_load(at + 16), a = wasm_v128_load(at);
			all = wasm_v128_and(all, wasm_v128_and(a, b));
			const vec even_a = wasm_v128_and(a, LOW_BYTES), odd_a = wasm_u16x8_shr(a, 8);
			const vec even_b = wasm_v128_and(b, LOW_BYTES), odd_b = wasm_u16x8_shr(b, 8);
			bright[row] = wasm_i16x8_narrow_i32x4(WEIGH(even_a, odd_a, BRIGHT, 15), WEIGH(even_b, odd_b, BRIGHT, 15));
			blue[row] = wasm_i16x8_narrow_i32x4(WEIGH(even_a, odd_a, BLUE, 15), WEIGH(even_b, odd_b, BLUE, 15));
			red[row] = wasm_i16x8_narrow_i32x4(WEIGH(even_a, odd_a, RED, 15), WEIGH(even_b, odd_b, RED, 15));
		}
		wasm_v128_store(y + SQUARE * i, wasm_i8x16_narrow_i16x8(bright[0], bright[1]));
		wasm_v128_store(cb + SQUARE * i, wasm_i8x16_narrow_i16x8(blue[0], blue[1]));
		wasm_v128_store(cr + SQUARE * i, wasm_i8x16_narrow_i16x8(red[0], red[1]));
	}
	return all_opaque(all);
}

/* The sums of two neighbours, for the lanes of 32 bits in two vectors */
INLINE vec
add_neighbours(vec a, vec b)
{
	return wasm_i16x8_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

/* The same for n MCUs of 16 x 16 pixels, whose colors have half the size: two
 * rows of 2n squares of brightness, and one row of n squares of each color */
STEP int
halved_rows(const uint8_t *p, size_t stride, int n, int8_t *y, int8_t *cb, int8_t *cr)
{
	vec all = wasm_i32x4_const_splat(-1), blue = all, red = all;
	for (int i = 0; i < 2 * n; i++) {
		const uint8_t *const at = p + 32 * i, *const below = at + stride;
		const vec b = wasm_v128_load(at + 16), a = wasm_v128_load(at);
		const vec d = wasm_v128_load(below + 16), c = wasm_v128_load(below);
		all = wasm_v128_and(wasm_v128_and(all, wasm_v128_and(a, b)), wasm_v128_and(c, d));
		const vec even_a = wasm_v128_and(a, LOW_BYTES), odd_a = wasm_u16x8_shr(a, 8);
		const vec even_c = wasm_v128_and(c, LOW_BYTES), odd_c = wasm_u16x8_shr(c, 8);
		const vec y0 = WEIGH(even_a, odd_a, BRIGHT, 15), y2 = WEIGH(even_c, odd_c, BRIGHT, 15);
		const vec even_ac = wasm_i16x8_add(even_a, even_c), odd_ac = wasm_i16x8_add(odd_a, odd_c);
		const vec even_b = wasm_v128_and(b, LOW_BYTES), odd_b = wasm_u16x8_shr(b, 8);
		const vec even_d = wasm_v128_and(d, LOW_BYTES), odd_d = wasm_u16x8_shr(d, 8);
		const vec y1 = WEIGH(even_b, odd_b, BRIGHT, 15), y3 = WEIGH(even_d, odd_d, BRIGHT, 15);
		wasm_v128_store(y + SQUARE * i, wasm_i8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(y0, y1), wasm_i16x8_narrow_i32x4(y2, y3)));
		const vec even = add_neighbours(even_ac, wasm_i16x8_add(even_b, even_d));
		const vec odd = add_neighbours(odd_ac, wasm_i16x8_add(odd_b, odd_d));
		const vec now_blue = WEIGH(even, odd, BLUE, 17), now_red = WEIGH(even, odd, RED, 17);
		if (i & 1) {
			const vec both = wasm_i8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(blue, now_blue), wasm_i16x8_narrow_i32x4(red, now_red));
			wasm_v128_store64_lane(cb + SQUARE * (i >> 1), both, 0);
			wasm_v128_store64_lane(cr + SQUARE * (i >> 1), both, 1);
		}
		blue = now_blue;
		red = now_red;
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
		/* The largest factor that fits in 16 bits */
		int more = 1;
		while (more < 14 && 32768. * (2 << more) < 32767.5 * whole)
			more++;
		d->factor[i] = (int16_t) lrint(32768. * (1 << more) / whole);
		d->shift[i] = (int16_t) (32768 >> more);
	}
}

#define TIMES(v, c) times(v, SPLAT16(c))

/* Eight waves down for all columns */
RELAXED INLINE void
transform_down(vec *x)
{
	const vec s0 = wasm_i16x8_add(x[0], x[7]), s1 = wasm_i16x8_add(x[1], x[6]);
	const vec s2 = wasm_i16x8_add(x[2], x[5]), s3 = wasm_i16x8_add(x[3], x[4]);
	const vec d0 = wasm_i16x8_shl(wasm_i16x8_sub(x[0], x[7]), 5), d1 = wasm_i16x8_shl(wasm_i16x8_sub(x[1], x[6]), 5);
	const vec d2 = wasm_i16x8_shl(wasm_i16x8_sub(x[2], x[5]), 5), d3 = wasm_i16x8_shl(wasm_i16x8_sub(x[3], x[4]), 5);
	const vec a0 = wasm_i16x8_add(s0, s3), a1 = wasm_i16x8_add(s1, s2);
	const vec t0 = wasm_i16x8_shl(wasm_i16x8_sub(s0, s3), 4), t1 = wasm_i16x8_shl(wasm_i16x8_sub(s1, s2), 4);
	const vec a = TIMES(wasm_i16x8_sub(d0, TIMES(d3, TANGENT_3)), RATIO), b = TIMES(wasm_i16x8_add(d3, TIMES(d0, TANGENT_3)), RATIO);
	const vec e = wasm_i16x8_add(d2, TIMES(d1, TANGENT_1)), f = wasm_i16x8_sub(d1, TIMES(d2, TANGENT_1));
	const vec p = wasm_i16x8_add(a, e), r = wasm_i16x8_add(b, f);
	x[0] = wasm_i16x8_shl(wasm_i16x8_add(a0, a1), 4);
	x[1] = TIMES(wasm_i16x8_add(p, r), 16384);
	x[2] = wasm_i16x8_add(t0, TIMES(t1, TANGENT_2));
	x[3] = TIMES(wasm_i16x8_sub(a, e), 24576);
	x[4] = wasm_i16x8_shl(wasm_i16x8_sub(a0, a1), 4);
	x[5] = TIMES(wasm_i16x8_sub(b, f), 24576);
	x[6] = wasm_i16x8_sub(TIMES(t0, TANGENT_2), t1);
	x[7] = TIMES(wasm_i16x8_sub(p, r), 16384);
}

/* The same across, after a transposition */
RELAXED INLINE void
transform_across(vec *x)
{
	const vec s0 = TIMES(wasm_i16x8_add(x[0], x[7]), 8192), s1 = TIMES(wasm_i16x8_add(x[1], x[6]), 8192);
	const vec s2 = TIMES(wasm_i16x8_add(x[2], x[5]), 8192), s3 = TIMES(wasm_i16x8_add(x[3], x[4]), 8192);
	const vec d0 = wasm_i16x8_sub(x[0], x[7]), d1 = wasm_i16x8_sub(x[1], x[6]);
	const vec d2 = wasm_i16x8_sub(x[2], x[5]), d3 = wasm_i16x8_sub(x[3], x[4]);
	const vec a0 = wasm_i16x8_add(s0, s3), a1 = wasm_i16x8_add(s1, s2);
	const vec t0 = wasm_i16x8_sub(s0, s3), t1 = wasm_i16x8_sub(s1, s2);
	x[0] = wasm_i16x8_add(a0, a1);
	x[4] = wasm_i16x8_sub(a0, a1);
	x[2] = wasm_i16x8_add(t0, TIMES(t1, TANGENT_2));
	x[6] = wasm_i16x8_sub(TIMES(t0, TANGENT_2), t1);
	x[1] = wasm_i16x8_add(wasm_i16x8_add(TIMES(d0, WAVE_1), TIMES(d1, WAVE_3)), wasm_i16x8_add(TIMES(d2, WAVE_5), TIMES(d3, WAVE_7)));
	x[3] = wasm_i16x8_sub(wasm_i16x8_sub(TIMES(d0, WAVE_3), TIMES(d1, WAVE_7)), wasm_i16x8_add(TIMES(d2, WAVE_1), TIMES(d3, WAVE_5)));
	x[5] = wasm_i16x8_add(wasm_i16x8_sub(TIMES(d0, WAVE_5), TIMES(d1, WAVE_1)), wasm_i16x8_add(TIMES(d2, WAVE_7), TIMES(d3, WAVE_3)));
	x[7] = wasm_i16x8_add(wasm_i16x8_sub(TIMES(d0, WAVE_7), TIMES(d1, WAVE_5)), wasm_i16x8_sub(TIMES(d2, WAVE_3), TIMES(d3, WAVE_1)));
}

INLINE void
transpose(vec *v)
{
	vec a[8], b[8];
	for (int i = 0; i < 4; i++) {
		a[2 * i] = zip_low16(v[2 * i], v[2 * i + 1]);
		a[2 * i + 1] = zip_high16(v[2 * i], v[2 * i + 1]);
	}
	for (int i = 0; i < 2; i++) {
		b[4 * i] = zip_low32(a[4 * i], a[4 * i + 2]);
		b[4 * i + 1] = zip_high32(a[4 * i], a[4 * i + 2]);
		b[4 * i + 2] = zip_low32(a[4 * i + 1], a[4 * i + 3]);
		b[4 * i + 3] = zip_high32(a[4 * i + 1], a[4 * i + 3]);
	}
	for (int i = 0; i < 4; i++) {
		v[2 * i] = low_halves(b[i], b[i + 4]);
		v[2 * i + 1] = high_halves(b[i], b[i + 4]);
	}
}

/* The levels which come from one of four vectors, with 16 places each. The first
 * level is the mean, and becomes 0. */
#define FROM(v, place) ((place) && (place) >> 4 == (v) ? (place) & 15 : -1)
#define PLACES(v, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p) KEPT8( \
	FROM(v, a), FROM(v, b), FROM(v, c), FROM(v, d), FROM(v, e), FROM(v, f), FROM(v, g), FROM(v, h), \
	FROM(v, i), FROM(v, j), FROM(v, k), FROM(v, l), FROM(v, m), FROM(v, n), FROM(v, o), FROM(v, p))
#define ALL_PLACES(v, ...) PLACES(v, __VA_ARGS__)
#define PART(v, order) pick(by_place[v], ALL_PLACES(v, order))

/* A bit for each of 64 bytes which is at least 128 after this addition */
INLINE uint64_t
reach(const vec *v, vec more)
{
	const uint32_t low = wasm_i8x16_bitmask(wasm_i8x16_add(v[0], more)) | (uint32_t) wasm_i8x16_bitmask(wasm_i8x16_add(v[1], more)) << 16;
	const uint32_t high = wasm_i8x16_bitmask(wasm_i8x16_add(v[2], more)) | (uint32_t) wasm_i8x16_bitmask(wasm_i8x16_add(v[3], more)) << 16;
	return low | (uint64_t) high << 32;
}

/* The levels of n blocks from their samples, in the same place */
RELAXED STEP void
find_levels(const Blocks *b, int from, int n, const Division *d)
{
	int8_t *const all = b->levels;
	uint64_t *const ones = b->masks[0], *const twos = b->masks[1];
	for (int i = from; i < from + n; i++) {
		int8_t *const block = all + SQUARE * i;
		vec x[8];
		for (int j = 7; j >= 0; j--)
			x[j] = wasm_i16x8_load8x8(block + 8 * j);
		transform_down(x);
		transpose(x);
		transform_across(x);
		for (int j = 7; j >= 0; j--)
			x[j] = times(times(x[j], wasm_v128_load(d->factor + 8 * j)), wasm_v128_load(d->shift + 8 * j));
		wasm_v128_store16_lane(b->means + i, x[0], 0);
		const vec by_place[4] = {
			wasm_i8x16_narrow_i16x8(x[0], x[1]), wasm_i8x16_narrow_i16x8(x[2], x[3]),
			wasm_i8x16_narrow_i16x8(x[4], x[5]), wasm_i8x16_narrow_i16x8(x[6], x[7]),
		};
		const vec sorted[4] = {
			wasm_v128_or(wasm_v128_or(PART(0, ORDER_0), PART(1, ORDER_0)), PART(2, ORDER_0)),
			wasm_v128_or(wasm_v128_or(PART(0, ORDER_1), PART(1, ORDER_1)), wasm_v128_or(PART(2, ORDER_1), PART(3, ORDER_1))),
			wasm_v128_or(wasm_v128_or(PART(0, ORDER_2), PART(1, ORDER_2)), wasm_v128_or(PART(2, ORDER_2), PART(3, ORDER_2))),
			wasm_v128_or(wasm_v128_or(PART(1, ORDER_3), PART(2, ORDER_3)), PART(3, ORDER_3)),
		};
		vec size[4];
		for (int j = 3; j >= 0; j--) {
			wasm_v128_store(block + 16 * j, sorted[j]);
			size[j] = wasm_i8x16_abs(sorted[j]);
		}
		twos[i] = reach(size, SPLAT8(126));
		ones[i] = reach(size, SPLAT8(127));
		const vec most = wasm_u8x16_max(wasm_u8x16_max(size[0], size[1]), wasm_u8x16_max(size[2], size[3]));
		if (__builtin_expect(wasm_i8x16_bitmask(wasm_i8x16_add(most, SPLAT8(128 - LARGE))), 0))
			for (int j = 7; j >= 0; j--)
				wasm_v128_store(b->large + SQUARE * i + 8 * j, x[j]);
	}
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

/* Is this what the vectors left of a level with 7 bits or more? The exact one is elsewhere. */
#define IS_LARGE(level) ((uint8_t) ((level) + 126) > 252)

/* ---- Tokens ----
 *
 * A token has 16 bits. The upper ones are its kind, and the 8 lower ones go
 * into the file as they are. Most kinds stand for a symbol of T.81, and have a
 * code in front of these plain bits. How many of them there are depends only
 * on the kind.
 *
 * Kinds are like the symbols: 16 * zeros in front + bits of the level. T.81
 * doesn't use some of them, so they can mean other things here. A scan with
 * everything has two sets of codes, for brightness and for colors. There, a
 * kind has 9 bits, and 7 are left. */
enum {
	KINDS = 512,
	PLAIN = 8, LESS_PLAIN = 7,
	ZEROS = 0xf0,                  /* 16 zeros */
	RAW = 15,                      /* + 16 * (number of bits - 1): bits without a code */
	MEAN = 11,                     /* + 16 * bits of the change, in a scan with everything */
	/* A run of blocks which end here is 16 * bits of its length, without the first bit. */
	MOST_RUN = 0x7fff,
	SHORT_RUN = (2 << PLAIN) - 1,  /* the last one that needs a single token */
	/* A block has at most 63 levels with two tokens each, and few others. */
	MOST_TOKENS = 132,
};

/* What a kind means */
typedef struct {
	int code;                      /* 0 and 1 for means, 2 and 3 for the others, or NO_CODE */
	int symbol;
	int plain;                     /* bits after the code */
} Meaning;
enum { CODES = 4, NO_CODE = CODES };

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
	const int set = kind >> 8, high = kind >> 4 & 15, low = kind & 15, plain = type == EVERYTHING ? LESS_PLAIN : PLAIN;
	if (low == RAW)
		return (Meaning) { NO_CODE, 0, smaller(high + 1, plain) };
	if (type == MEANS)
		return (Meaning) { high & 1, low, smaller(low, plain) };
	if (type == EVERYTHING && low == MEAN)
		return (Meaning) { set, high, smaller(high, plain) };
	if (!low)
		return (Meaning) { 2 + set, high << 4, type == EVERYTHING || high == 15 ? 0 : smaller(high, plain) };
	return (Meaning) { 2 + set, high << 4 | (type == LAST ? 1 : low), smaller(low, plain) };
}

/* The token of a level that has some bits left after leaving out the last
 * `low` ones. Negative levels are written as one less (T.81, F.1.2.1). It is 0
 * for large ones. */
#define SIZE(n) ((n) < 1 ? 0 : (n) < 2 ? 1 : (n) < 4 ? 2 : (n) < 8 ? 3 : (n) < 16 ? 4 : (n) < 32 ? 5 : (n) < 64 ? 6 : 7)
#define TOKEN_OF(i, low, plain) ((i) < 127 ? SIZE((i) >> (low)) << (plain) | (i) >> (low) : (i) < 130 ? 0 : \
	SIZE((256 - (i)) >> (low)) << (plain) | (((1 << SIZE((256 - (i)) >> (low))) - 1) ^ ((256 - (i)) >> (low))))
#define T4(i, low, plain) TOKEN_OF(i, low, plain), TOKEN_OF((i) + 1, low, plain), TOKEN_OF((i) + 2, low, plain), TOKEN_OF((i) + 3, low, plain)
#define T16(i, low, plain) T4(i, low, plain), T4((i) + 4, low, plain), T4((i) + 8, low, plain), T4((i) + 12, low, plain)
#define T64(i, low, plain) T16(i, low, plain), T16((i) + 16, low, plain), T16((i) + 32, low, plain), T16((i) + 48, low, plain)
#define T256(low, plain) { T64(0, low, plain), T64(64, low, plain), T64(128, low, plain), T64(192, low, plain) }
static const uint16_t LEVEL_TOKENS[MASKS][256] = { T256(0, PLAIN), T256(1, PLAIN), T256(2, PLAIN) };
static const uint16_t LESS_TOKENS[256] = T256(0, LESS_PLAIN);

/* Append a token with n plain bits, and another one for those which don't fit. */
INLINE uint16_t *
put(uint16_t *t, uint32_t *counts, unsigned kind, unsigned bits, int n, int plain)
{
	const int rest = n > plain ? n - plain : 0;
	*t++ = (uint16_t) (kind << plain | bits >> rest);
	counts[kind]++;
	if (rest)
		*t++ = (uint16_t) ((RAW | (rest - 1) << 4) << plain | (bits & ((1 << rest) - 1)));
	return t;
}

/* The same with the size of a level, which goes to bit `at` of the kind */
INLINE uint16_t *
put_level(uint16_t *t, uint32_t *counts, unsigned kind, int at, int level, int plain)
{
	const int size = bit_length(abs(level));
	return put(t, counts, kind + (size << at), (level - (level < 0)) & ((1 << size) - 1), size, plain);
}

/* Blocks which end here (T.81, G.1.2.2) */
INLINE uint16_t *
put_run(uint16_t *t, uint32_t *counts, int run)
{
	const int size = bit_length(run) - 1;
	return put(t, counts, size << 4, run - (1 << size), size, PLAIN);
}

/* n bits without a code */
INLINE uint16_t *
put_bits(uint16_t *t, uint64_t bits, int n)
{
	while (n) {
		const int now = smaller(n, PLAIN);
		n -= now;
		*t++ = (uint16_t) ((RAW | (now - 1) << 4) << PLAIN | (bits >> n & ((1 << now) - 1)));
	}
	return t;
}

INLINE uint64_t
band_of(const Plan *p)
{
	return ~(uint64_t) 0 >> (SQUARE - 1 - p->to) & ~(uint64_t) 0 << p->from;
}

INLINE int
exact_level(const Blocks *b, int block, int k)
{
	return b->large[SQUARE * block + PLACE[k]];
}

/* Tokens for these levels of a block, which has some of them. *next becomes the
 * place after the last one. */
INLINE uint16_t *
put_levels(uint16_t *t, uint32_t *counts, const Blocks *b, int block, uint64_t mask, int *next, int low, int set, int plain)
{
	const uint16_t *const tokens = plain == PLAIN ? LEVEL_TOKENS[low] : LESS_TOKENS;
	const int8_t *const levels = b->levels + SQUARE * block;
	int place = *next;
	do {
		const int k = __builtin_ctzll(mask);
		int zeros = k - place;
		mask &= mask - 1;
		place = k + 1;
		for (; zeros > 15; zeros -= 16)
			t = put(t, counts, set | ZEROS, 0, 0, plain);
		const unsigned token = tokens[(uint8_t) levels[k]];
		if (token) {
			*t++ = (uint16_t) (token + ((set | zeros << 4) << plain));
			counts[(token >> plain) + (set | zeros << 4)]++;
		} else {
			const int level = exact_level(b, block, k), size = abs(level) >> low;
			t = put_level(t, counts, set | zeros << 4, 0, level < 0 ? -size : size, plain);
		}
	} while (mask);
	*next = place;
	return t;
}

/* The first bits of the levels in a band, for n blocks */
STEP uint16_t *
first_by_level(Scan *s, const Blocks *b, int from, int n, uint16_t *t)
{
	const Plan *const p = s->plan;
	const uint64_t band = band_of(p);
	int run = s->run;
	if (run > MOST_RUN - n) {
		t = put_run(t, s->counts, run);
		run = 0;
	}
	for (int i = from; i < from + n; i++) {
		const uint64_t mask = b->masks[p->low][i] & band;
		if (!mask) {
			run++;
			continue;
		}
		if (run)
			t = put_run(t, s->counts, run);
		int next = p->from;
		t = put_levels(t, s->counts, b, i, mask, &next, p->low, 0, PLAIN);
		run = next <= p->to;
	}
	s->run = run;
	return t;
}

/* ---- Lists ----
 *
 * Most tokens are made with vectors, for the levels of up to 32 blocks at once.
 * Levels first go to a list without the zeros between them. A block with levels
 * has an entry in front of them for the end of the blocks before it. */

enum { CHUNK = 32, GROUPS = CHUNK * SIDE, ENTRIES = CHUNK * SQUARE, FRONT = 16 };
typedef struct {
	int count;
	/* That of entry i is place[FRONT + i]. They are counted from the first block
	 * on, without those which aren't in this scan, modulo 256. An end has the
	 * place in front of the first level of its block. */
	uint8_t place[FRONT + ENTRIES + 16];
	int8_t level[ENTRIES + 16];    /* 0 for ends, or something else if NO_LEVEL says so */
	uint32_t ends[CHUNK];          /* of two blocks or more: 2^16 * blocks + entry */
	int end_count;
	uint64_t mask[CHUNK + 1];      /* the entries for each block */
	uint8_t group[GROUPS + 8];     /* the numbers of all groups of 8 places with entries */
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

/* Which blocks have levels, and which ones have the last level of the band */
typedef struct {
	uint32_t some, full;
} Kinds;

/* Find the groups of 8 places which have levels in this band, and add the
 * place for an end to all blocks with levels. Returns the number of groups. */
STEP int
find_groups(List *l, const uint64_t *masks, int n, uint64_t band, uint64_t front, Kinds *kinds)
{
	const vec bands = wasm_i64x2_splat((int64_t) band), fronts = wasm_i64x2_splat((int64_t) front), zero = wasm_i64x2_const_splat(0);
	uint8_t *group = l->group;
	uint32_t none = 0, full = 0;
	uint64_t numbers = 0;
#pragma clang loop vectorize(disable) unroll(disable)
	for (int i = 0; i < n; i += 2) {
		vec v = wasm_v128_and(wasm_v128_load(masks + i), bands);
		const vec empty = wasm_i64x2_eq(v, zero);
		none |= (uint32_t) wasm_i64x2_bitmask(empty) << i;
		full |= (uint32_t) wasm_i64x2_bitmask(v) << i;
		v = wasm_v128_or(v, wasm_v128_andnot(fronts, empty));
		wasm_v128_store(l->mask + i, v);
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

/* Note the ends of several blocks. Blocks with an end and no other one in front
 * of it are `late`. The first block with levels is a special case. */
STEP void
note_ends(List *l, Kinds k, int run)
{
	const int first = __builtin_ctz(k.some);
	int index = 0, block = first, ends = 0;
	if (run + first > 1)
		l->ends[ends++] = (uint32_t) (run + first) << 16;
	for (uint32_t late = k.some & ~(k.some << 1) & (k.some - 1); late; late &= late - 1) {
		const int i = __builtin_ctz(late), before = 31 - __builtin_clz(k.some & (((uint32_t) 1 << i) - 1));
		while (block < i)
			index += __builtin_popcountll(l->mask[block++]);
		l->ends[ends++] = (uint32_t) (i - before - (k.full >> before & 1)) << 16 | index;
	}
	l->end_count = ends;
}

/* Make a list for n blocks of a band which ends with the last level. The first
 * end isn't needed if there are no blocks for it, which returns 1. Returns -1 if this happens later. */
STEP int
list_levels(List *l, const int8_t *levels, const uint64_t *masks, int n, int from, int *run)
{
	Kinds k;
	const int groups = find_groups(l, masks, n, ~(uint64_t) 0 << from, (uint64_t) 1 << (from - 1), &k);
	if (k.full & k.some >> 1)
		return -1;
	l->count = l->end_count = 0;
	if (!k.some) {
		*run += n;
		return 0;
	}
	list_groups(l, levels, groups);
	note_ends(l, k, *run);
	const int first = *run + __builtin_ctz(k.some), last = 31 - __builtin_clz(k.some);
	*run = n - last - (k.full >> last & 1);
	return !first;
}

/* The same for places 1 to 8. Here, blocks often have the last level. */
RELAXED STEP void
list_low_levels(List *l, const int8_t *levels, const uint64_t *masks, int n, int *run_before)
{
	uint8_t *const place = l->place + FRONT;
	int8_t *const level = l->level;
	uint32_t *end = l->ends;
	int count = 0, run = *run_before;
	vec places = wasm_i8x16_const_splat(0);
	place[-1] = 255;
#pragma clang loop vectorize(disable) unroll(disable)
	for (int i = 0; i < n; i++) {
		const unsigned some = masks[i] >> 1 & 255;
		place[count] = (uint8_t) (SIDE * i - 1);
		level[count] = 0;
		*end = (uint32_t) run << 16 | count;
		end += some && run > 1;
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
	l->end_count = (int) (end - l->ends);
	*run_before = run;
}

STEP void
count_kinds(uint32_t *counts, const uint16_t *t, int n)
{
	for (; n >= 4; n -= 4, t += 4) {
		uint64_t four;
		memcpy(&four, t, 8);
		IN_ORDER(four);
		const uint32_t a = (uint32_t) four, b = four >> 32;
		counts[a >> 8 & 255]++;
		counts[a >> 24]++;
		counts[b >> 8 & 255]++;
		counts[b >> 24]++;
	}
	for (; n; n--)
		counts[*t++ >> 8]++;
}

/* Where more than 15 zeros are in front of a level: 2^16 * zeros + entry */
typedef struct {
	int count;
	uint32_t gap[ENTRIES / 16];
} Gaps;

/* An entry is an end if its level is 0, or if it has this place in a block. */
enum { NO_PLACE = 255 };

/* Look at entries which may have more than 15 zeros in front of them. Returns 0
 * if there is a large level. */
STEP int
note_gaps(Gaps *g, const List *l, int from, int n, int front)
{
	for (int i = from; i < smaller(from + 16, n); i++) {
		const uint8_t *const place = l->place + FRONT + i;
		const int zeros = (uint8_t) (*place - place[-1] - 1), level = l->level[i];
		if (!level || *place % SQUARE == front)
			continue;
		if (abs(level) >= LARGE)
			return 0;
		if (zeros > 15)
			g->gap[g->count++] = (uint32_t) zeros << 16 | i;
	}
	return 1;
}

/* A token for each entry of a list. Returns 0 if there is a large level. */
RELAXED STEP int
list_tokens(const List *l, int low, int front, uint16_t *t, Gaps *gaps)
{
	const vec zero = wasm_i8x16_const_splat(0), nibble = SPLAT8(15), fronts = wasm_i8x16_splat((int8_t) front);
	const int n = l->count;
	for (int i = 0; i < n; i += 16) {
		const vec place = wasm_v128_load(l->place + FRONT + i), before = wasm_v128_load(l->place + FRONT - 1 + i);
		vec level = wasm_v128_load(l->level + i);
		/* The token of an end is 0. */
		const vec end = wasm_v128_or(wasm_i8x16_eq(level, zero), wasm_i8x16_eq(wasm_v128_and(place, SPLAT8(SQUARE - 1)), fronts));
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
		const vec rare = wasm_v128_or(wasm_i8x16_add(zeros, SPLAT8(112)), wasm_i8x16_add(exact, SPLAT8(128 - LARGE)));
		if (__builtin_expect(wasm_i8x16_bitmask(rare), 0) && !note_gaps(gaps, l, i, n, front))
			return 0;
	}
	return 1;
}

/* Make room for the tokens which stand for 16 zeros. Returns how many there are. */
STEP int
insert_zeros(const Gaps *g, uint16_t *t, int n)
{
	int more = 0;
	for (int i = 0; i < g->count; i++)
		more += g->gap[i] >> 20;
	const int all = more;
	for (int i = g->count - 1; i >= 0; i--) {
		const int at = g->gap[i] & 0xffff;
		memmove(t + at + more, t + at, (n - at) * sizeof(*t));
		n = at;
		for (int j = g->gap[i] >> 20; j; j--)
			t[at + --more] = ZEROS << PLAIN;
	}
	return all;
}

/* The tokens of a run, if there is only one */
INLINE uint16_t
short_run(int blocks)
{
	const int size = bit_length(blocks) - 1;
	return (uint16_t) (size << (4 + PLAIN) | (blocks - (1 << size)));
}

/* The same as first_by_level(), with vectors. There may be a token in front of
 * the first one, which doesn't count. */
STEP uint16_t *
first_tokens(Scan *s, const Blocks *b, int from, int n, List *l, uint16_t **start)
{
	const Plan *const p = s->plan;
	const int8_t *const levels = b->levels + SQUARE * from;
	const uint64_t *const masks = b->masks[p->low] + from;
	const int front = p->from > 1 ? p->from - 1 : NO_PLACE;
	uint16_t *const t = *start;
	int run = s->run, skip = 0;
	Gaps gaps;
	gaps.count = 0;
	if (run > SHORT_RUN - n)
		return first_by_level(s, b, from, n, t);
	if (p->to == SIDE)
		list_low_levels(l, levels, masks, n, &run);
	else
		skip = list_levels(l, levels, masks, n, p->from, &run);
	if (skip < 0 || !list_tokens(l, p->low, front, t, &gaps))
		return first_by_level(s, b, from, n, t);
	for (int i = 0; i < l->end_count; i++)
		t[l->ends[i] & 0xffff] = short_run(l->ends[i] >> 16);
	int count = l->count;
	if (gaps.count)
		count += insert_zeros(&gaps, t, count);
	*start = t + skip;
	count_kinds(s->counts, t + skip, count - skip);
	s->run = run;
	return t + count;
}

/* The last bits of these levels. That of the last level is the lowest one. */
INLINE uint64_t
bits_of(const Blocks *b, int block, uint64_t mask, int low)
{
	const int8_t *const levels = b->levels + SQUARE * block;
	uint64_t bits = 0;
	for (; mask; mask &= mask - 1) {
		const int k = __builtin_ctzll(mask), level = levels[k];
		bits = bits << 1 | (abs(IS_LARGE(level) ? exact_level(b, block, k) : level) >> low & 1);
	}
	return bits;
}

/* One more bit for all levels of n blocks (T.81, G.1.2.3). Levels which were
 * zero without it are like those of other scans, and get their sign now. The
 * others get their bit after the next token for such a new level. */
STEP uint16_t *
last_tokens(Scan *s, const Blocks *b, int from, int n, uint16_t *t)
{
	const Plan *const p = s->plan;
	const uint64_t band = band_of(p);
	const int low = p->low;
	uint32_t *const counts = s->counts;
	/* Bits of blocks in a run come after the token for this run. */
	uint16_t *place = NULL;
	int run = s->run;
	if (run > MOST_RUN - n) {
		t = put_run(t, counts, run);
		run = 0;
	}
	for (int i = from; i < from + n; i++) {
		const uint64_t others = b->masks[low + 1][i] & band;
		uint64_t new = b->masks[low][i] & band & ~others;
		const uint64_t bits = bits_of(b, i, others, low);
		int left = __builtin_popcountll(others), before = 0, next = p->from;
		if (new && run) {
			if (place)
				put_run(place, counts, run);
			else
				t = put_run(t, counts, run);
			place = NULL;
			run = 0;
		}
		while (new) {
			const int k = __builtin_ctzll(new);
			int passed = __builtin_popcountll(others & (((uint64_t) 1 << k) - 1)) - before, zeros = k - next - passed;
			for (; zeros > 15; zeros -= 16) {
				int now = 0;
				for (int more = 16; more; next++) {
					const int other = others >> next & 1;
					now += other;
					more -= !other;
				}
				passed -= now;
				before += now;
				left -= now;
				t = put(t, counts, ZEROS, 0, 0, PLAIN);
				t = put_bits(t, bits >> left, now);
			}
			new &= new - 1;
			next = k + 1;
			before += passed;
			left -= passed;
			const uint64_t now = bits >> left & (((uint64_t) 1 << passed) - 1);
			const int with = smaller(passed, PLAIN - 1), rest = passed - with;
			t = put(t, counts, zeros << 4 | (1 + with), (b->levels[SQUARE * i + k] > 0) << with | (unsigned) (now >> rest), 1 + with, PLAIN);
			t = put_bits(t, now, rest);
		}
		if (next > p->to)
			continue;
		if (left && !place) {
			/* It only has room for the token of a short run. */
			if (run > SHORT_RUN - n) {
				t = put_run(t, counts, run);
				run = 0;
			}
			place = t++;
		}
		run++;
		t = put_bits(t, bits, left);
	}
	if (place) {
		put_run(place, counts, run);
		run = 0;
	}
	s->run = run;
	return t;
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

/* The symbols, those with the smallest counts first */
static int
sort_symbols(const uint32_t *counts, uint8_t *symbol)
{
	int n = 0;
	for (int i = 0; i < 256; i++) {
		if (!counts[i])
			continue;
		int at = n++;
		for (; at && counts[symbol[at - 1]] > counts[i]; at--)
			symbol[at] = symbol[at - 1];
		symbol[at] = i;
	}
	return n;
}

/* Huffman's way: join the two rarest ones, until only one is left. count is
 * sorted, and joined ones only get larger, so the rarest are always at the
 * start of one of both lists. Then find out how many codes have each length. */
static void
find_depths(const uint32_t *count, int n, uint32_t *depths)
{
	uint32_t joined[256];
	int16_t above[2][257];
	int next[2] = { 0, 0 };
	for (int i = 0; i < n - 1; i++) {
		joined[i] = 0;
		for (int j = 0; j < 2; j++) {
			const int list = next[1] == i || (next[0] < n && count[next[0]] <= joined[next[1]]) ? 0 : 1;
			joined[i] += list ? joined[next[1]] : count[next[0]];
			above[list][next[list]++] = i;
		}
	}
	uint8_t depth[256];
	depth[n - 2] = 1;
	for (int i = n - 3; i >= 0; i--)
		depth[i] = depth[above[1][i]] + 1;
	for (int i = 0; i < n; i++) {
		const int d = depth[above[0][i]];
		depths[d < MOST_DEPTH ? d : MOST_DEPTH]++;
	}
}

/* The best code for these counts. Codes have at most 16 bits. None may only
 * have ones (T.81, K.2), so there is another symbol, which never occurs. */
static void
make_code(Code *c, const uint32_t *counts)
{
	uint8_t order[256];
	uint32_t sorted[257], depths[MOST_DEPTH + 1] = { 0 };
	const int n = c->symbols = sort_symbols(counts, order);
	if (!n)
		return;
	sorted[0] = 0;
	for (int i = 0; i < n; i++) {
		sorted[i + 1] = counts[order[i]];
		c->symbol[n - 1 - i] = order[i];
	}
	find_depths(sorted, n + 1, depths);
	/* Shorten two codes, and make a shorter one longer for that (T.81, figure K.3). */
	for (int i = MOST_DEPTH; i > LONGEST; i--)
		while (depths[i]) {
			int j = i - 2;
			while (j > 1 && !depths[j])
				j--;
			depths[i] -= 2;
			depths[i - 1]++;
			depths[j + 1] += 2;
			depths[j]--;
		}
	int longest = LONGEST;
	while (!depths[longest])
		longest--;
	depths[longest]--;
	for (int i = 0; i <= LONGEST; i++)
		c->count[i] = depths[i];
}

/* The bits for each kind of tokens: a code with room for the plain bits, and
 * then the number of bits in the lowest byte */
static void
find_bits(uint32_t *bits, const Code *codes, int type)
{
	uint32_t entries[CODES + 1][256] = { 0 };
	for (int c = 0; c < CODES; c++) {
		uint32_t code = 0;
		int at = 0;
		for (int length = 1; length <= LONGEST; length++, code <<= 1)
			for (int i = 0; i < codes[c].count[length] && at < codes[c].symbols; i++)
				entries[c][codes[c].symbol[at++]] = code++ << 8 | length;
	}
	for (int kind = 0; kind < KINDS; kind++) {
		const Meaning m = meaning_of(kind, type);
		const uint32_t e = entries[m.code][m.symbol];
		bits[kind] = (e >> 8 << m.plain) << 8 | ((e & 255) + m.plain);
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
enum { AT_ONCE = 1024, ROOM = 3 * AT_ONCE + 16 };

INLINE uint8_t *
append_bits(BitWriter *w, uint8_t *p, uint64_t bits, unsigned n)
{
	/* V8 has a single instruction for a rotation, and two for a shift. */
	const unsigned all = w->count + n;
	w->bits |= __builtin_rotateright64(bits, all);
	memcpy(p - 8, &w->bits, 8);
	w->bits <<= all & 56;
	w->count = all & 7;
	return p - (all >> 3);
}

/* The bits of token i in t, and how many there are in the lowest byte of e */
#define TOKEN(i) const uint32_t e##i = bits[t##i >> plain & ((1 << (16 - plain)) - 1)], v##i = e##i >> 8 | (t##i & ((1 << plain) - 1))

/* The bits of n tokens, at most AT_ONCE. Returns where they start. */
INLINE uint8_t *
pack(BitWriter *writer, const uint16_t *tokens, int n, const uint32_t *bits, uint8_t *p, int plain)
{
	BitWriter w = *writer;
	for (; n >= 4; n -= 4, tokens += 4) {
		uint64_t four;
		memcpy(&four, tokens, 8);
		IN_ORDER(four);
		const uint32_t t0 = (uint32_t) four, t1 = t0 >> 16, t2 = four >> 32, t3 = t2 >> 16;
		TOKEN(0);
		TOKEN(1);
		TOKEN(2);
		TOKEN(3);
		const uint64_t a = __builtin_rotateleft64(v0, e1) | v1, b = __builtin_rotateleft64(v2, e3) | v3;
		const unsigned size_a = (e0 + e1) & 255, size_b = (e2 + e3) & 255;
		/* Two tokens have at most 48 bits. */
		if (size_a + size_b > 56) {
			p = append_bits(&w, p, a, size_a);
			p = append_bits(&w, p, b, size_b);
		} else
			p = append_bits(&w, p, __builtin_rotateleft64(a, size_b) | b, size_a + size_b);
	}
	for (; n; n--, tokens++) {
		const uint32_t t0 = *tokens;
		TOKEN(0);
		p = append_bits(&w, p, v0, e0 & 255);
	}
	*writer = w;
	return p;
}

STEP uint8_t *
pack_tokens(BitWriter *w, const uint16_t *tokens, int n, const uint32_t *bits, uint8_t *end)
{
	return pack(w, tokens, n, bits, end, PLAIN);
}

STEP uint8_t *
pack_everything(BitWriter *w, const uint16_t *tokens, int n, const uint32_t *bits, uint8_t *end)
{
	return pack(w, tokens, n, bits, end, LESS_PLAIN);
}

static int
write_tokens(BitWriter *w, const uint16_t *tokens, int n, const uint32_t *bits, int type)
{
	uint8_t buffer[ROOM], *const end = buffer + ROOM;
	for (int now; n; n -= now, tokens += now) {
		now = smaller(n, AT_ONCE);
		const uint8_t *const p = type == EVERYTHING ? pack_everything(w, tokens, now, bits, end) : pack_tokens(w, tokens, now, bits, end);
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
	const int per = set->quality < 90 ? 2 : 1;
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
choose_scans(const JpegSettings *s, const Plan **plan)
{
	if (!s->progressive)
		return *plan = EVERYTHING_AT_ONCE, SCANS(EVERYTHING_AT_ONCE);
	if (s->width * s->height <= 100 * 100)
		return *plan = SMALL, SCANS(SMALL);
	if (s->quality < 90)
		return *plan = USUAL, SCANS(USUAL);
	if (s->quality < 97)
		return *plan = FINE, SCANS(FINE);
	return *plan = FINEST, SCANS(FINEST);
}

typedef struct {
	const JpegSettings *set;
	uint8_t *pixels;
	int per;                       /* pixels for a sample of a color, across and down */
	int mcus, rows;                /* MCUs in a row, and rows of them */
	int across, down;              /* blocks of brightness with a part of the picture */
	uint8_t steps[2][SQUARE];
	Division division[2];
	Blocks blocks;                 /* of a row of MCUs */
	uint16_t *tokens;
	List *list;
	int scans;
	Scan scan[MOST_SCANS];
} Writer;

/* The blocks in front of those of a component */
static int
first_block(const Writer *w, int component)
{
	return component ? (w->per * w->per + component - 1) * w->mcus : 0;
}

static int
make_samples(const uint8_t *p, size_t stride, int n, int per, int8_t *samples[COMPONENTS])
{
	return per == 2 ? halved_rows(p, stride, n, samples[0], samples[1], samples[2])
		: whole_rows(p, stride, n, samples[0], samples[1], samples[2]);
}

/* Two rows of pixels to samples. The last MCU may be incomplete. Then the last
 * column goes on. */
static int
make_rows(const Writer *w, const uint8_t *p, size_t stride, int8_t *const start[COMPONENTS])
{
	const int side = SIDE * w->per, whole = w->set->width / side, rest = w->set->width % side;
	int8_t *samples[COMPONENTS] = { start[0], start[1], start[2] };
	int opaque = make_samples(p, stride, whole, w->per, samples);
	if (!rest)
		return opaque;
	uint8_t edge[2][4 * 2 * SIDE];
	for (int i = 0; i < 2; i++)
		for (int x = 0; x < side; x++)
			memcpy(edge[i] + 4 * x, p + i * stride + 4 * (side * whole + (x < rest ? x : rest - 1)), 4);
	samples[0] += SQUARE * w->per * whole;
	samples[1] += SQUARE * whole;
	samples[2] += SQUARE * whole;
	return make_samples(edge[0], sizeof(edge[0]), 1, w->per, samples) & opaque;
}

/* The last row of n squares goes on from this one on. */
static void
repeat_row(int8_t *samples, int n, int row)
{
	for (int i = 0; i < n; i++)
		for (int j = row; j < SIDE; j++)
			memcpy(samples + SQUARE * i + SIDE * j, samples + SQUARE * i + SIDE * (row - 1), SIDE);
}

/* The samples for a row of MCUs. All rows of a component that belong to the
 * picture come from pixels. */
static void
read_row(Writer *w, int row)
{
	const int width = w->set->width, side = SIDE * w->per, first = side * row;
	const int rows = smaller(w->set->height - first, side);
	const size_t stride = 4 * (size_t) width;
	int8_t *const all = w->blocks.levels;
	for (int y = 0; y < rows; y += 2) {
		uint8_t *const p = w->pixels + (first + y) * stride;
		const int more = y + 1 < rows;
		int8_t *const samples[COMPONENTS] = {
			all + SQUARE * w->per * w->mcus * (y / SIDE) + SIDE * (y % SIDE),
			all + SQUARE * first_block(w, 1) + SIDE * (y / w->per),
			all + SQUARE * first_block(w, 2) + SIDE * (y / w->per),
		};
		if (!make_rows(w, p, more ? stride : 0, samples)) {
			put_on_white(p, more ? 2 * width : width);
			make_rows(w, p, more ? stride : 0, samples);
		}
	}
	/* There is always an even number of rows now. */
	const int ready = (rows + 1) / 2 * 2;
	for (int y = 0; y < w->per; y++)
		if (ready > SIDE * y && ready < SIDE * (y + 1))
			repeat_row(all + SQUARE * w->per * w->mcus * y, w->per * w->mcus, ready - SIDE * y);
	if (ready / w->per < SIDE)
		repeat_row(all + SQUARE * first_block(w, 1), 2 * w->mcus, ready / w->per);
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

static void
make_levels(Writer *w, int row)
{
	read_row(w, row);
	const int bright = first_block(w, 1), colors = 2 * w->mcus;
	find_levels(&w->blocks, 0, bright, &w->division[0]);
	find_levels(&w->blocks, bright, colors, &w->division[1]);
	if (w->set->progressive && w->scan[1].plan->low == 2)
		find_fourth(&w->blocks, 0, bright + colors);
	fill_blocks(w, row);
}

/* ---- The tokens of a row ---- */

/* A scan with all components, for n MCUs. The blocks of an MCU follow each
 * other in this order: brightness row by row, then both colors. */
INLINE uint16_t *
mcu_tokens(const Writer *w, Scan *s, int from, int n, uint16_t *t, int plain)
{
	const Blocks *const b = &w->blocks;
	const int per = w->per, bright = per * per;
	for (int mcu = from; mcu < from + n; mcu++)
		for (int i = 0; i < bright + 2; i++) {
			const int component = i < bright ? 0 : 1 + i - bright, set = component > 0;
			const int block = i < bright ? i / per * per * w->mcus + per * mcu + i % per : (i * w->mcus) + mcu;
			const int mean = b->means[block], change = mean - s->before[component];
			s->before[component] = mean;
			if (plain == PLAIN) {
				t = put_level(t, s->counts, set << 4, 0, change, plain);
				continue;
			}
			t = put_level(t, s->counts, set << 8 | MEAN, 4, change, plain);
			const uint64_t mask = b->masks[0][block];
			int next = 1;
			if (mask)
				t = put_levels(t, s->counts, b, block, mask, &next, 0, set << 8, plain);
			if (next < SQUARE)
				t = put(t, s->counts, set << 8, 0, 0, plain);
		}
	return t;
}

STEP uint16_t *
mean_tokens(const Writer *w, Scan *s, int from, int n, uint16_t *t)
{
	return mcu_tokens(w, s, from, n, t, PLAIN);
}

STEP uint16_t *
all_tokens(const Writer *w, Scan *s, int from, int n, uint16_t *t)
{
	return mcu_tokens(w, s, from, n, t, LESS_PLAIN);
}

/* Where tokens go: they are always counted first. Then they either wait, or
 * another pass makes them again. */
typedef struct {
	int keep;
	BitWriter *bits;               /* in the second pass */
	const uint32_t *codes;
} Goal;

static int
use_tokens(Scan *s, const uint16_t *start, const uint16_t *end, const Goal *g)
{
	const int n = (int) (end - start);
	if (g->bits)
		return write_tokens(g->bits, start, n, g->codes, s->plan->type);
	return !g->keep || output_write(&s->tokens, start, n * sizeof(*start));
}

/* A scan with all components for a row of MCUs */
static int
scan_together(const Writer *w, Scan *s, const Goal *g)
{
	const int chunk = CHUNK / (w->per * w->per + 2);
	for (int at = 0; at < w->mcus; at += chunk) {
		const int n = smaller(w->mcus - at, chunk);
		uint16_t *const t = s->plan->type == MEANS ? mean_tokens(w, s, at, n, w->tokens) : all_tokens(w, s, at, n, w->tokens);
		if (!use_tokens(s, w->tokens, t, g))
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
			uint16_t *start = w->tokens, *const end = s->plan->type == FIRST ? first_tokens(s, &w->blocks, first + at, n, w->list, &start)
				: last_tokens(s, &w->blocks, first + at, n, start);
			if (!use_tokens(s, start, end, g))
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
		return !s->run || use_tokens(s, w->tokens, put_run(w->tokens, s->counts, s->run), g);
	return s->plan->type == MEANS || s->plan->type == EVERYTHING ? scan_together(w, s, g) : scan_alone(w, s, row, g);
}

static int
count_tokens(Writer *w, int keep)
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
write_kept(Scan *s, BitWriter *bits, const uint32_t *codes)
{
	for (const Piece *p = piece_at(s->tokens.first); p; p = piece_at(p->next))
		if (!write_tokens(bits, (const uint16_t *) p->data, p->size / sizeof(uint16_t), codes, s->plan->type))
			return 0;
	output_clear(&s->tokens);
	return 1;
}

/* Make the tokens of a scan again, and write them. */
static int
write_again(Writer *w, Scan *s, BitWriter *bits, const uint32_t *codes)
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
write_scan(Writer *w, Scan *s, int kept, Output *out)
{
	const int type = s->plan->type;
	uint32_t counts[CODES + 1][256] = { 0 }, bits[KINDS];
	Code codes[CODES] = { 0 };
	for (int kind = 0; kind < KINDS; kind++) {
		const Meaning m = meaning_of(kind, type);
		counts[m.code][m.symbol] += s->counts[kind];
	}
	for (int c = 0; c < CODES; c++)
		make_code(&codes[c], counts[c]);
	find_bits(bits, codes, type);
	BitWriter writer = { .out = out };
	return write_scan_header(out, s->plan, codes) &&
		(kept ? write_kept(s, &writer, bits) : write_again(w, s, &writer, bits)) && end_bits(&writer);
}

static void
start_scans(Writer *w)
{
	const Plan *plan;
	w->scans = choose_scans(w->set, &plan);
	for (int i = 0; i < w->scans; i++)
		w->scan[i] = (Scan) { .plan = plan + i };
}

static void
drop_tokens(Writer *w)
{
	for (int i = 0; i < w->scans; i++)
		output_clear(&w->scan[i].tokens);
}

static Writer *
new_writer(const JpegSettings *s, uint8_t *pixels)
{
	Writer *const w = calloc(1, sizeof(*w));
	if (!w)
		return NULL;
	w->set = s;
	w->pixels = pixels;
	w->per = s->quality < 90 ? 2 : 1;
	const int side = SIDE * w->per;
	w->mcus = (s->width + side - 1) / side;
	w->rows = (s->height + side - 1) / side;
	w->across = (s->width + SIDE - 1) / SIDE;
	w->down = (s->height + SIDE - 1) / SIDE;
	for (int i = 0; i < 2; i++) {
		find_steps(w->steps[i], TABLES[i], s->quality);
		prepare_division(&w->division[i], w->steps[i]);
	}
	const size_t blocks = first_block(w, 3);
	w->blocks.levels = malloc(blocks * SQUARE + 16);
	for (int i = 0; i < MASKS; i++)
		w->blocks.masks[i] = malloc((blocks + 1) * sizeof(uint64_t));
	w->blocks.means = malloc(blocks * sizeof(int16_t));
	w->blocks.large = malloc(blocks * SQUARE * sizeof(int16_t));
	w->tokens = malloc(CHUNK * MOST_TOKENS * sizeof(uint16_t));
	w->list = malloc(sizeof(*w->list));
	return w;
}

static void
drop_writer(Writer *w)
{
	free(w->blocks.levels);
	for (int i = 0; i < MASKS; i++)
		free(w->blocks.masks[i]);
	free(w->blocks.means);
	free(w->blocks.large);
	free(w->tokens);
	free(w->list);
	free(w);
}

static int
write_file(Writer *w, Output *out)
{
	start_scans(w);
	const int kept = !w->set->careful && count_tokens(w, 1);
	if (!kept) {
		/* There is no room for all tokens. */
		drop_tokens(w);
		start_scans(w);
		count_tokens(w, 0);
	}
	if (!write_header(out, w->set, (const uint8_t (*)[SQUARE]) w->steps))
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
	Writer *const w = new_writer(s, pixels);
	if (!w)
		return 0;
	const Blocks *const b = &w->blocks;
	const int fine = b->levels && b->masks[0] && b->masks[1] && b->masks[2] && b->means && b->large && w->tokens && w->list && write_file(w, out);
	drop_tokens(w);
	drop_writer(w);
	return fine;
}
