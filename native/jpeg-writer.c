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

/* Two rows of 8 samples, which follow each other in a square, from two vectors for each row */
#define TWO_ROWS(name, shift) wasm_i8x16_narrow_i16x8( \
	wasm_i16x8_narrow_i32x4(WEIGH(even[0], odd[0], name, shift), WEIGH(even[1], odd[1], name, shift)), \
	wasm_i16x8_narrow_i32x4(WEIGH(even[2], odd[2], name, shift), WEIGH(even[3], odd[3], name, shift)))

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
		const uint8_t *const at = p + 32 * i;
		vec even[4], odd[4];
		for (int j = 0; j < 4; j++) {
			const vec v = wasm_v128_load(at + (j >> 1) * stride + 16 * (j & 1));
			all = wasm_v128_and(all, v);
			even[j] = wasm_v128_and(v, LOW_BYTES);
			odd[j] = wasm_u16x8_shr(v, 8);
		}
		wasm_v128_store(y + SQUARE * i, TWO_ROWS(BRIGHT, 15));
		wasm_v128_store(cb + SQUARE * i, TWO_ROWS(BLUE, 15));
		wasm_v128_store(cr + SQUARE * i, TWO_ROWS(RED, 15));
	}
	return all_opaque(all);
}

/* The same for n MCUs of 16 x 16 pixels, whose colors have half the size: two
 * rows of 2n squares of brightness, and one row of n squares of each color */
STEP int
halved_rows(const uint8_t *p, size_t stride, int n, int8_t *y, int8_t *cb, int8_t *cr)
{
	vec all = wasm_i32x4_const_splat(-1);
	for (int i = 0; i < n; i++) {
		vec sums[2][2];
		for (int half = 0; half < 2; half++) {
			const uint8_t *const at = p + 64 * i + 32 * half;
			vec even[4], odd[4];
			for (int j = 0; j < 4; j++) {
				const vec v = wasm_v128_load(at + (j >> 1) * stride + 16 * (j & 1));
				all = wasm_v128_and(all, v);
				even[j] = wasm_v128_and(v, LOW_BYTES);
				odd[j] = wasm_u16x8_shr(v, 8);
			}
			wasm_v128_store(y + SQUARE * (2 * i + half), TWO_ROWS(BRIGHT, 15));
			const vec a = wasm_i16x8_add(even[0], even[2]), b = wasm_i16x8_add(even[1], even[3]);
			const vec c = wasm_i16x8_add(odd[0], odd[2]), d = wasm_i16x8_add(odd[1], odd[3]);
			sums[half][0] = wasm_i16x8_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
			sums[half][1] = wasm_i16x8_add(wasm_i32x4_shuffle(c, d, 0, 2, 4, 6), wasm_i32x4_shuffle(c, d, 1, 3, 5, 7));
		}
		const vec blue = wasm_i16x8_narrow_i32x4(WEIGH(sums[0][0], sums[0][1], BLUE, 17), WEIGH(sums[1][0], sums[1][1], BLUE, 17));
		const vec red = wasm_i16x8_narrow_i32x4(WEIGH(sums[0][0], sums[0][1], RED, 17), WEIGH(sums[1][0], sums[1][1], RED, 17));
		const vec both = wasm_i8x16_narrow_i16x8(blue, red);
		wasm_v128_store64_lane(cb + SQUARE * i, both, 0);
		wasm_v128_store64_lane(cr + SQUARE * i, both, 1);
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
static const uint8_t PLACE[SQUARE] = {
	0, 8, 1, 2, 9, 16, 24, 17, 10, 3, 4, 11, 18, 25, 32, 40, 33, 26, 19, 12, 5, 6, 13, 20, 27, 34, 41, 48, 56, 49, 42, 35,
	28, 21, 14, 7, 15, 22, 29, 36, 43, 50, 57, 58, 51, 44, 37, 30, 23, 31, 38, 45, 52, 59, 60, 53, 46, 39, 47, 54, 61, 62, 55, 63,
};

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

#define TIMES(v, c) wasm_i16x8_q15mulr_sat(v, SPLAT16(c))

/* Eight waves down for all columns */
INLINE void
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
INLINE void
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

STEP void
find_levels(const int8_t *samples, const Division *d, int n, int16_t *levels)
{
	for (int i = 0; i < n; i++) {
		vec x[8];
		for (int j = 0; j < 8; j++)
			x[j] = wasm_i16x8_load8x8(samples + SQUARE * i + 8 * j);
		transform_down(x);
		transpose(x);
		transform_across(x);
		for (int j = 0; j < 8; j++)
			wasm_v128_store(levels + SQUARE * i + 8 * j, wasm_i16x8_q15mulr_sat(
				wasm_i16x8_q15mulr_sat(x[j], wasm_v128_load(d->factor + 8 * j)), wasm_v128_load(d->shift + 8 * j)));
	}
}

/* ---- Tokens ----
 *
 * A token has 16 bits: 9 for its kind, and then up to 7 which go into the file
 * as they are. Most kinds stand for a symbol of T.81 and have a code. For these
 * scans, a kind is a symbol: 16 * zeros in front + bits of the level. There
 * are two sets of them, and T.81 leaves out some symbols, which stand for other
 * things here. Scans which add last bits have kinds of their own. */
enum {
	KINDS = 512,
	PLAIN_BITS = 7,
	COLORS = 256,                  /* the second set, only used if both follow each other */
	MEAN = 11,                     /* + 16 * bits of the change of a mean level */
	RAW = 15,                      /* + 16 * (number of bits - 1): bits without a code */
	ZEROS = 0xf0,                  /* 16 zeros */
	/* For last bits: 16 values for the number of zeros in front of a new level,
	 * then blocks which end here, by the size of their number. Then the number
	 * of last bits which follow: + 32 * n */
	LAST_ENDS = 16, LAST_ZEROS = 30, LAST_RAW = 31, LAST_COUNT = 32,
	/* A new level has a bit for its sign, too. */
	MOST_LAST = PLAIN_BITS - 1,
	/* Each level needs at most two tokens. */
	MOST_TOKENS = 2 * SQUARE,
	/* T.81 allows longer runs, but only with 15 bits. */
	MOST_RUN = 0x7fff,
	/* The size of such a run fits in a single token. */
	SHORT_RUN = (1 << (PLAIN_BITS + 1)) - 1,
};

/* What a kind means */
typedef struct {
	int code;                      /* 0 and 1 for means, 2 and 3 for the others, or NO_CODE */
	int symbol;
	int plain;                     /* bits after the code */
} Meaning;
enum { CODES = 4, NO_CODE = CODES };

static Meaning
meaning_of(int kind, int last)
{
	if (last) {
		const int id = kind % LAST_COUNT, count = kind / LAST_COUNT;
		if (id == LAST_RAW)
			return (Meaning) { NO_CODE, 0, count % PLAIN_BITS + 1 };
		if (id == LAST_ZEROS)
			return (Meaning) { 2, ZEROS, count % (PLAIN_BITS + 1) };
		if (id >= LAST_ENDS)
			return (Meaning) { 2, (id - LAST_ENDS) << 4, id - LAST_ENDS < PLAIN_BITS ? id - LAST_ENDS : PLAIN_BITS };
		return (Meaning) { 2, id << 4 | 1, count % PLAIN_BITS + 1 };
	}
	const int colors = kind / COLORS, high = kind % COLORS >> 4, low = kind & 15;
	if (low == RAW)
		return (Meaning) { NO_CODE, 0, high % PLAIN_BITS + 1 };
	const int size = low == MEAN || (!low && high < 15) ? high : low;
	return (Meaning) { low == MEAN ? colors : 2 + colors, low == MEAN ? high : kind % COLORS, size < PLAIN_BITS ? size : PLAIN_BITS };
}

INLINE int
bit_length(unsigned n)
{
	return n ? 32 - __builtin_clz(n) : 0;
}

/* Append a token with this number of bits, or two of them. */
static int
add_token(uint16_t *tokens, int n, int kind, unsigned bits, int count)
{
	const int rest = count > PLAIN_BITS ? count - PLAIN_BITS : 0;
	tokens[n++] = kind << PLAIN_BITS | bits >> rest;
	if (rest)
		tokens[n++] = (RAW | (rest - 1) << 4) << PLAIN_BITS | (bits & ((1 << rest) - 1));
	return n;
}

/* The size of a level goes to the bits of the kind from `shift` on. Negative
 * levels are written as one less (T.81, F.1.2.1). */
static int
add_level(uint16_t *tokens, int n, int kind, int shift, int level)
{
	const int size = bit_length(abs(level));
	return add_token(tokens, n, kind + (size << shift), (level - (level < 0)) & ((1 << size) - 1), size);
}

/* Blocks which end here (T.81, G.1.2.2) */
static int
add_run(uint16_t *tokens, int n, int run)
{
	const int size = bit_length(run) - 1;
	return add_token(tokens, n, size << 4, run - (1 << size), size);
}

/* All levels after the first one, for a scan which has everything */
static int
all_levels(uint16_t *tokens, int n, const int16_t *levels, int set)
{
	int zeros = 0;
	for (int k = 1; k < SQUARE; k++) {
		const int level = levels[PLACE[k]];
		if (!level) {
			zeros++;
			continue;
		}
		for (; zeros > 15; zeros -= 16)
			tokens[n++] = (set | ZEROS) << PLAIN_BITS;
		n = add_level(tokens, n, set | zeros << 4, 0, level);
		zeros = 0;
	}
	if (zeros)
		tokens[n++] = set << PLAIN_BITS;
	return n;
}

/* ---- Scans ---- */

typedef struct {
	enum { MEANS, FIRST, LAST, EVERYTHING } type;
	int component;                 /* if it's only one */
	int from, to;                  /* the levels, in the order of the file */
	int low;                       /* this many last bits come later */
} Plan;

enum { MOST_SCANS = 9, HELD = 64 };

typedef struct {
	const Plan *plan;
	uint32_t counts[KINDS];
	Output tokens;
	int before[COMPONENTS];        /* the last mean levels */
	int run;                       /* blocks that ended without a token for it */
	/* Tokens at the end which wait for this one. The first is its place. */
	int held;
	uint16_t hold[HELD];
} Scan;

/* The first bits of the levels in a band */
static int
first_levels(uint16_t *tokens, int n, const int16_t *levels, const Plan *p, int *run)
{
	int zeros = 0;
	for (int k = p->from; k <= p->to; k++) {
		const int level = levels[PLACE[k]], amount = abs(level) >> p->low;
		if (!amount) {
			zeros++;
			continue;
		}
		if (*run)
			n = add_run(tokens, n, *run);
		*run = 0;
		for (; zeros > 15; zeros -= 16)
			tokens[n++] = ZEROS << PLAIN_BITS;
		n = add_level(tokens, n, zeros << 4, 0, level < 0 ? -amount : amount);
		zeros = 0;
	}
	if (zeros && ++*run == MOST_RUN) {
		n = add_run(tokens, n, *run);
		*run = 0;
	}
	return n;
}

/* Bits for levels which already have others */
typedef struct {
	uint64_t bits;
	int count;
} LastBits;

static int
add_bits(uint16_t *tokens, int n, LastBits *b)
{
	while (b->count) {
		const int now = b->count < PLAIN_BITS ? b->count : PLAIN_BITS;
		b->count -= now;
		tokens[n++] = (LAST_RAW + LAST_COUNT * (now - 1)) << PLAIN_BITS | (b->bits >> b->count & ((1 << now) - 1));
	}
	return n;
}

/* A token with as many bits as possible, and then the others. first is the
 * sign, or 0 bits. */
static int
add_last(uint16_t *tokens, int n, int id, int first, int size, LastBits *b)
{
	const int now = b->count < MOST_LAST ? b->count : MOST_LAST;
	b->count -= now;
	tokens[n++] = (id + LAST_COUNT * now) << PLAIN_BITS | (first << (now * size)) | (b->bits >> b->count & ((1 << now) - 1));
	return add_bits(tokens, n, b);
}

/* Write the token for the blocks which ended. If tokens follow it already, it has a place. */
static int
end_run(uint16_t *tokens, int n, Scan *s, int *place)
{
	const int size = bit_length(s->run) - 1, rest = size > PLAIN_BITS ? size - PLAIN_BITS : 0, bits = s->run - (1 << size);
	const int at = *place < 0 ? n++ : *place;
	tokens[at] = (LAST_ENDS + size) << PLAIN_BITS | bits >> rest;
	if (rest)
		tokens[n++] = (LAST_RAW + LAST_COUNT * (rest - 1)) << PLAIN_BITS | (bits & ((1 << rest) - 1));
	s->run = 0;
	*place = -1;
	return n;
}

/* One more bit for all levels (T.81, G.1.2.3). Levels which are still zero
 * without it are like those of other scans, and may get their sign now. The
 * others get their bit after the next token for such a level. */
static int
last_levels(uint16_t *tokens, int n, const int16_t *levels, Scan *s, int *place)
{
	const Plan *const p = s->plan;
	int end = p->from - 1;
	for (int k = p->from; k <= p->to; k++)
		if (abs(levels[PLACE[k]]) >> p->low == 1)
			end = k;
	if (end >= p->from && s->run)
		n = end_run(tokens, n, s, place);
	LastBits b = { 0 };
	int zeros = 0;
	for (int k = p->from; k <= p->to; k++) {
		const int level = levels[PLACE[k]], amount = abs(level) >> p->low;
		if (amount > 1) {
			b.bits = b.bits << 1 | (amount & 1);
			b.count++;
		}
		else if (amount) {
			n = add_last(tokens, n, zeros, level > 0, 1, &b);
			zeros = 0;
		}
		else if (++zeros == 16 && k < end) {
			n = add_last(tokens, n, LAST_ZEROS, 0, 0, &b);
			zeros = 0;
		}
	}
	if (end == p->to)
		return n;
	/* The place for the token of a run has only room for a short one. */
	if (b.count && *place < 0 && s->run >= SHORT_RUN)
		n = end_run(tokens, n, s, place);
	s->run++;
	if (b.count && *place < 0)
		*place = n++;
	n = add_bits(tokens, n, &b);
	if (s->run == (*place < 0 ? MOST_RUN : SHORT_RUN))
		n = end_run(tokens, n, s, place);
	return n;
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
find_bits(uint32_t *bits, const Code *codes, int last)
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
		const Meaning m = meaning_of(kind, last);
		const uint32_t e = entries[m.code][m.symbol];
		bits[kind] = (e >> 8 << m.plain) << 8 | ((e & 255) + m.plain);
	}
}

/* ---- The file ---- */

typedef struct {
	Output *out;
	uint64_t bits;                 /* the lowest `count` ones aren't written yet */
	int count;                     /* less than 8 */
} BitWriter;

/* A zero follows each byte with the value 255, because these begin markers. */
static int
add_bytes(Output *out, const uint8_t *data, int n)
{
	size_t room, size = 0;
	uint8_t *const p = output_space(out, 2 * n, &room);
	if (!p)
		return 0;
	for (int i = 0; i < n; i++) {
		p[size++] = data[i];
		if (data[i] == 255)
			p[size++] = 0;
	}
	output_used(out, size);
	return 1;
}

static int
write_tokens(BitWriter *w, const uint16_t *tokens, int n, const uint32_t *bits)
{
	enum { AT_ONCE = 1024 };
	while (n) {
		uint8_t bytes[3 * AT_ONCE + 1];
		const int now = n < AT_ONCE ? n : AT_ONCE;
		int size = 0;
		for (int i = 0; i < now; i++) {
			const uint32_t e = bits[tokens[i] >> PLAIN_BITS];
			w->bits = w->bits << (e & 255) | e >> 8 | (tokens[i] & ((1 << PLAIN_BITS) - 1));
			for (w->count += e & 255; w->count > 7; w->count -= 8)
				bytes[size++] = (uint8_t) (w->bits >> (w->count - 8));
		}
		if (!add_bytes(w->out, bytes, size))
			return 0;
		tokens += now;
		n -= now;
	}
	return 1;
}

/* The last byte is filled with ones (T.81, F.1.2.3). */
static int
end_bits(BitWriter *w)
{
	const uint8_t last = (uint8_t) (w->bits << (8 - w->count) | 255 >> w->count);
	return !w->count || add_bytes(w->out, &last, 1);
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
	/* For a row of MCUs: all blocks of brightness, row by row, then those of
	 * both colors */
	int8_t *samples;
	int16_t *levels;
	uint16_t *tokens;              /* for one row of blocks, or for the MCUs */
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
	const int rows = w->set->height - first < side ? w->set->height - first : side;
	const size_t stride = 4 * (size_t) width;
	for (int y = 0; y < rows; y += 2) {
		uint8_t *const p = w->pixels + (first + y) * stride;
		const int more = y + 1 < rows;
		int8_t *const samples[COMPONENTS] = {
			w->samples + SQUARE * w->per * w->mcus * (y / SIDE) + SIDE * (y % SIDE),
			w->samples + SQUARE * first_block(w, 1) + SIDE * (y / w->per),
			w->samples + SQUARE * first_block(w, 2) + SIDE * (y / w->per),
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
			repeat_row(w->samples + SQUARE * w->per * w->mcus * y, w->per * w->mcus, ready - SIDE * y);
	if (ready / w->per < SIDE)
		repeat_row(w->samples + SQUARE * first_block(w, 1), 2 * w->mcus, ready / w->per);
}

/* An MCU can have blocks outside of the picture. They take the least room if
 * they have the mean of the block before them in the file, and nothing else. */
static void
fill_blocks(const Writer *w, int row)
{
	const int across = w->per * w->mcus;
	const int down = w->down - w->per * row < w->per ? w->down - w->per * row : w->per;
	for (int y = 0; y < w->per; y++)
		for (int x = y < down ? w->across : 0; x < across; x++) {
			int16_t *const levels = w->levels + SQUARE * (y * across + x);
			const int16_t *const before = y < down ? levels - SQUARE : w->levels + SQUARE * ((down - 1) * across + (x | 1));
			memset(levels, 0, SQUARE * sizeof(*levels));
			levels[0] = before[0];
		}
}

static void
make_levels(Writer *w, int row)
{
	read_row(w, row);
	const int brightness = first_block(w, 1);
	find_levels(w->samples, &w->division[0], brightness, w->levels);
	find_levels(w->samples + SQUARE * brightness, &w->division[1], 2 * w->mcus, w->levels + SQUARE * brightness);
	fill_blocks(w, row);
}

/* ---- The tokens of a row ---- */

/* The blocks of an MCU in the order of the file: brightness row by row, then
 * both colors */
static const int16_t *
block_of(const Writer *w, int mcu, int i)
{
	const int bright = w->per * w->per;
	return w->levels + SQUARE * (i < bright ? i / w->per * w->per * w->mcus + w->per * mcu + i % w->per
		: first_block(w, 1 + i - bright) + mcu);
}

/* A scan with all components */
static int
mcu_tokens(const Writer *w, Scan *s)
{
	int n = 0;
	const int bright = w->per * w->per;
	for (int mcu = 0; mcu < w->mcus; mcu++)
		for (int i = 0; i < bright + 2; i++) {
			const int component = i < bright ? 0 : 1 + i - bright, set = component ? COLORS : 0;
			const int16_t *const levels = block_of(w, mcu, i);
			n = add_level(w->tokens, n, set | MEAN, 4, levels[0] - s->before[component]);
			s->before[component] = levels[0];
			if (s->plan->type == EVERYTHING)
				n = all_levels(w->tokens, n, levels, set);
		}
	return n;
}

/* A row of blocks of the only component in this scan */
static int
block_tokens(const Writer *w, Scan *s, const int16_t *levels, int blocks)
{
	int n = 0;
	if (s->plan->type == FIRST) {
		for (int i = 0; i < blocks; i++)
			n = first_levels(w->tokens, n, levels + SQUARE * i, s->plan, &s->run);
		return n;
	}
	/* Go on with what the last row has left. */
	int place = s->held ? 0 : -1;
	memcpy(w->tokens, s->hold, s->held * sizeof(*s->hold));
	n = s->held;
	for (int i = 0; i < blocks; i++)
		n = last_levels(w->tokens, n, levels + SQUARE * i, s, &place);
	if (place >= 0 && n - place > HELD)
		n = end_run(w->tokens, n, s, &place);
	s->held = place < 0 ? 0 : n - place;
	memcpy(s->hold, w->tokens + n - s->held, s->held * sizeof(*s->hold));
	return n - s->held;
}

/* What is left after the last row */
static int
last_tokens(const Writer *w, Scan *s)
{
	if (!s->run)
		return 0;
	if (s->plan->type == FIRST)
		return add_run(w->tokens, 0, s->run);
	int place = s->held ? 0 : -1;
	memcpy(w->tokens, s->hold, s->held * sizeof(*s->hold));
	return end_run(w->tokens, s->held, s, &place);
}

/* ---- */

/* Where tokens go: they are always counted first. Then they either wait, or
 * another pass makes them again. */
typedef struct {
	int keep;
	BitWriter *bits;               /* in the second pass */
	const uint32_t *codes;
} Goal;

static int
use_tokens(const Writer *w, Scan *s, int n, const Goal *g)
{
	if (g->bits)
		return write_tokens(g->bits, w->tokens, n, g->codes);
	for (int i = 0; i < n; i++)
		s->counts[w->tokens[i] >> PLAIN_BITS]++;
	return !g->keep || output_write(&s->tokens, w->tokens, n * sizeof(*w->tokens));
}

/* All tokens of a scan for this row of MCUs, or for the end after the last one */
static int
scan_row(const Writer *w, Scan *s, int row, const Goal *g)
{
	const int component = s->plan->component;
	if (s->plan->type == MEANS || s->plan->type == EVERYTHING)
		return row == w->rows || use_tokens(w, s, mcu_tokens(w, s), g);
	if (row == w->rows)
		return use_tokens(w, s, last_tokens(w, s), g);
	/* Only blocks with a part of the picture (T.81, A.2.2) */
	const int across = component ? w->mcus : w->across;
	const int down = component ? 1 : w->down - w->per * row < w->per ? w->down - w->per * row : w->per;
	for (int y = 0; y < down; y++) {
		const int16_t *const levels = w->levels + SQUARE * (first_block(w, component) + y * w->per * w->mcus);
		if (!use_tokens(w, s, block_tokens(w, s, levels, across), g))
			return 0;
	}
	return 1;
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
		if (!write_tokens(bits, (const uint16_t *) p->data, p->size / sizeof(uint16_t), codes))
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
	s->run = s->held = 0;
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
	const int last = s->plan->type == LAST;
	uint32_t counts[CODES + 1][256] = { 0 }, bits[KINDS];
	Code codes[CODES] = { 0 };
	for (int kind = 0; kind < KINDS; kind++) {
		const Meaning m = meaning_of(kind, last);
		counts[m.code][m.symbol] += s->counts[kind];
	}
	for (int c = 0; c < CODES; c++)
		make_code(&codes[c], counts[c]);
	find_bits(bits, codes, last);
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
	w->samples = malloc(blocks * SQUARE);
	w->levels = malloc(blocks * SQUARE * sizeof(*w->levels));
	w->tokens = malloc((blocks * MOST_TOKENS + 2 * HELD) * sizeof(*w->tokens));
	return w;
}

static void
drop_writer(Writer *w)
{
	free(w->samples);
	free(w->levels);
	free(w->tokens);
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
	const int fine = w->samples && w->levels && w->tokens && write_file(w, out);
	drop_tokens(w);
	drop_writer(w);
	return fine;
}
