/* Guess how many bytes a picture takes, without losses and with them. This takes a few percent of the
 * time for one of these files. */
#include "webp-choice.h"
#include <math.h>
#include <string.h>
#include <wasm_simd128.h>

/* All numbers here fit our two writers for public pictures. If one of the writers changes, they may
 * have to change as well. */
enum {
	LOOK = 4096,                 /* A first look at so many pixels is enough for most photos, */
	LEAST = 8192, ROWS = 32,     /* and at so many pixels and rows for all others. */
	TINY = 2048,                 /* For so few pixels, both guesses are rough, and a second file takes little time. */
	LARGE = 250000,
	VERY_LARGE = 500000,         /* For more pixels, no lossless file follows a lossy one, */
	LARGEST = 1000000,           /* and for even more, no lossy one follows a lossless one, if no guess was very wrong. */
	SOME_BYTES = 100,            /* in each lossless file, for its codes, */
	FEWER_BYTES = 50,            /* and so many fewer if the picture is tiny */
	LOSSY_BYTES = 150,           /* in each lossy file, */
	SMALLEST_FRAME = 40,         /* and in each lossy frame */
	SOME_SQUARES = 8,            /* If a frame has more macroblocks than this, look at some of them, */
	SQUARES_APART = 4,           /* one of so many. */
	WHOLE = 8,                   /* A macroblock takes so much more than the squares in it that somebody sees. */
};
/* What the levels of a lossy file take, compared with level_bits() */
#define LOSSY_SCALE 1.6f
/* A photo takes so many bits for each pixel, or so many times the bytes of a lossy file. */
#define PHOTO_BITS 6
#define PHOTO 3
/* A picture repeats if fewer than one of so many pixels have a new color, or if so many times as many
 * pixels as those are parts of copies. */
#define FEW_NEW 100
/* Next to alpha, new colors don't count if fewer than one of so many pixels have one. */
#define CALM 50
#define COPIES 16
/* In an even gradient, fewer than one of so many new colors are a surprise. The guess can't know how short such a file is. */
#define EVEN 3
/* It is short enough with less than a byte for so many pixels. */
#define EVEN_AREA 128
/* In a smooth picture, at least one of so many pixels has a step before it, and so many of a hundred steps are small. Then a
 * lossless file takes this many bytes, for each step that isn't like above, for each new color, and for how much the steps vary.
 * With many steps in a row, they are more alike. */
#define SOME_STEPS 100
#define SMALL_STEPS 50
#define SMOOTH_BYTES 1600
#define ODD_STEP 0.45f
#define NEW_COLOR 0.25f
#define CLOSE_STEPS 2
/* In an even gradient, fewer than one of so many steps are those above, moved by a pixel. */
#define MOVED_STEPS 50
/* After a lossy file, it is worth its time if this guess is so many times as large. */
#define SMOOTH_PAYS 0.8f
/* The guess for a lossless file knows little about copies. So then it can be so many times too large. */
#define PATTERN 4
/* With copies, a file without losses can have less than a byte for so many pixels. A lossy one doesn't get there. */
#define THIN 200
/* Without a photo, a lossless file has less than a byte for so many pixels. */
#define PHOTO_AREA 6
/* With fewer colors, a lossless file has about this part of the bytes. Its time grows with the guess for all colors, from the
 * time for START bytes on. It's worth so many bytes to have no file at all: half as many for a file that is half as large. */
#define SIMPLER 0.62f
#define START 2500
#define WORTH 100000
/* A guess was wrong if the file is so many times as large, and this much more, */
#define WRONG 3
#define LITTLE 1000
/* and has a byte for so many pixels. */
#define DENSE 16
/* In a smooth picture, the guess for the lossy file can be six times too large, too, if there is a fine grid. So there are both
 * files if the lossless one is so many times as large as its guess, or has a byte for DENSE pixels. */
#define ROUGH 2
/* If alpha takes one of so many bytes in a lossless file, it also takes many in a lossy one. */
#define SOME_ALPHA 100
/* Rows are compared with those up to so many rows above. */
#define APART 64
#define PARTS 8

/* A shape with a single color, for example. Then a lossy file is little more than the alpha, which
 * has no losses there either. So a lossless one has about the same size, or less. */
static int
only_alpha(const Guess *g)
PROMISE(needs(object(g, sizeof(Guess))) writes())
{
	return g->transparent && (g->repeats || g->calm) && g->lossy < 2 * LOSSY_BYTES;
}

int
lossless_first(const Guess *g)
{
	if (g->few || g->even || only_alpha(g))
		return 1;
	/* The guess for a lossy file leaves out its alpha. */
	if (g->repeats)
		return (g->large && g->transparent) || g->lossless < 2 * g->lossy || g->lossless < (float) (g->area / THIN);
	/* In a smooth picture, the guess for a lossy file can be twice as large as the file. If this one isn't the first, it can
	 * still follow, but not in a huge picture. */
	return g->lossless < (g->smooth && !g->huge ? SMOOTH_PAYS / 2 : 0.6f) * g->lossy;
}

int
lossless_enough(const Guess *g, size_t lossless)
{
	/* The rows for the guess can be unlike all others. Then the rules that don't compare two files say nothing. In a file
	 * with few bytes for each pixel, there is little to save. Next to a small photo, a large page has few bytes for each pixel,
	 * but a lossy file can be much shorter. */
	const int wrong = lossless > WRONG * g->lossless + LITTLE && lossless > (size_t) g->area / DENSE;
	if (g->even && lossless < (size_t) g->area / EVEN_AREA)
		return 1;
	if (g->smooth && (lossless > ROUGH * g->lossless || lossless > (size_t) g->area / DENSE))
		return 0;
	if (!wrong && (only_alpha(g) || (g->area > LARGEST && !g->even && lossless < (size_t) g->area / PHOTO_AREA && lossless < g->lossy)))
		return 1;
	/* The guess for a lossy file leaves out its alpha. In a drawing, that is much of it, and a second large file takes long. */
	if (!wrong && g->large && g->repeats && g->alpha > g->lossless / SOME_ALPHA)
		return 1;
	/* Otherwise it is about right without photos in the picture. */
	const int sure = g->few || g->repeats || g->transparent;
	return lossless < (g->area <= TINY ? 0.7f : sure ? 0.9f : 0.5f) * g->lossy;
}

int
lossless_pays(const Guess *g, size_t lossy)
{
	if (g->area <= TINY)
		return g->lossless - FEWER_BYTES < lossy;
	/* With a higher guess, the lossless file is rarely smaller, and not by enough for the time it takes. */
	return !g->huge && g->lossless < (g->repeats ? PATTERN : g->smooth ? SMOOTH_PAYS : 1.1f) * lossy;
}

int
fewer_colors_pay(const Guess *g, size_t lossy, size_t exact)
{
	const float all = exact ? (float) exact : g->lossless;
	/* Fewer colors would show in a smooth picture. */
	return !g->huge && !g->smooth && (all + START) * lossy < WORTH * (lossy - SIMPLER * all);
}

/* How long does a conversion take on an EPYC 9V74 until now, and with fewer colors and one more
 * file? From 225 screenshots and drawings: half of the estimates are off by less than 0.4 ms, but some by 2 ms. So this counts more for
 * the new work than its mean. More work must not end too late, and what takes longer anyway is late without it. If the new file is
 * made `instead` of an exact one, that would have taken about ONE_FILE. */
#define ENOUGH_TIME (TIME_LIMIT - 0.8f)
#define LATE (TIME_LIMIT + 0.6f)
#define ONE_FILE 0.8f
static int
has_time(const Guess *g, Took took, size_t lossy, size_t exact, int instead)
{
	const float area = g->area / 1e6f;
	const float until = 0.5f + 0.73f * took.ms + (lossy ? 0.9f * area + 4e-5f * lossy : 0) + (exact ? 1.5f * area + 6.3e-5f * exact : 0);
	const float more = 0.3f + 5 * area + 8e-5f * g->lossless - (instead ? ONE_FILE : 0);
	/* A picture this small never takes long. So its file doesn't depend on that of the source. */
	const float room = TIMES_USUAL(took.more);
	return g->area <= LOOK || room == INFINITY || (took.ms > 0 && (until + more < ENOUGH_TIME * room || until > LATE * room));
}

/* The guess with fewer colors has to be so much smaller than the one before to do without the exact file, */
#define LESS 0.97f
/* and the file isn't made if its guess is so many times as large as the best one: such guesses are too large. */
#define TOO_MUCH 1.4f
/* Without a guess for fewer colors, they rarely save more than half. */
#define SAVED 2
/* Where a lossless file takes a byte for fewer pixels than this, there are too many colors. Of 71 such pictures, none got smaller. */
#define COLORFUL 2

int
may_simplify(const Guess *g, Took took, size_t lossy, size_t exact)
{
	const int colorful = g->area > TINY && COLORFUL * g->lossless > g->area;
	if (g->huge || g->simpler)
		return 0;
	if (!lossy)
		return !colorful && g->area <= VERY_LARGE && has_time(g, took, 0, 0, 0);
	if (g->smooth)
		return 0;
	const float all = exact ? (float) exact : g->lossless, best = exact && exact < lossy ? exact : lossy;
	const int instead = !exact && lossless_pays(g, lossy), wins = exact && exact + exact / 50 <= lossy;
	if (!colorful && (instead || all < SAVED * best) && has_time(g, took, lossy > g->saved ? lossy - g->saved : lossy, exact, instead))
		return 1;
	return !instead && !wins && fewer_colors_pay(g, lossy, exact);
}

/* A file without losses that takes more bytes for each pixel that moves hardly gets smaller. Of 239 such drawings and screenshots, this leaves out 77,
 * and 63 of them would have kept their files. All together, they lose 1 % of what fewer colors save. */
#define BYTES_FOR_A_MOVE 14

uint32_t
simplifies_from(const Guess *g)
{
	const float least = g->lossless / BYTES_FOR_A_MOVE;
	return least < (float) UINT32_MAX / 2 ? (uint32_t) least : UINT32_MAX;
}

int
simpler_is_smaller(const Guess *g, const Guess *simpler, size_t lossy, size_t exact)
{
	if (!lossy)
		return simpler->lossless < LESS * g->lossless;
	const float guess = exact ? simpler->lossless * exact / g->lossless : simpler->lossless;
	const float best = exact && exact < lossy ? exact : lossy;
	return g->area <= TINY || (!exact && lossless_pays(g, lossy)) || guess < TOO_MUCH * best;
}

/* So much of the guess for a lossy file counts next to a file with fewer colors. */
#define NOT_EXACT 0.8f

void
take_simpler(Guess *g, const Guess *simpler)
{
	g->simpler = 1;
	g->lossy = NOT_EXACT * (simpler->lossy < g->lossy ? simpler->lossy : g->lossy);
}

/* ---- Next to an AVIF file ---- */

/* The guess for a lossy file is of little use here: in pictures with large areas of one color, an AVIF file can have a tenth of these bytes, or
 * nine times as many. But when a lossless file grows, the AVIF file does so more slowly, and also with the sides of the picture. So a
 * lossless file is the better one below some size, which only depends on the sides. These numbers fit our writers for 1290 results from
 * public screenshots, drawings and charts with quality "auto". They are nearly as good from Q55 to Q78 for AVIF. */
/* The guess has to be smaller than this for each pixel of a side of a square with as many pixels, */
#define SHORT_GUESS 7.5f
/* or than this with few colors, because then the guess is far too large if parts repeat, */
#define SHORT_WITH_FEW 50
/* and the file itself smaller than this. */
#define SHORT_FILE 39
/* If an AVIF file is late, it has to be much smaller. */
#define SURE 0.9f
#define SIMPLER_THAN_AVIF 0.55f
/* A guess can be so many times too large, also in a picture that repeats, such as a pattern of lines or a drawing with large shapes. Files of these take
 * little time. */
#define ROUGHLY 3
#define ROUGHLY_WITH_COPIES 8
/* A file with fewer colors rarely has less than one of so many bytes of the exact one. */
#define MOST_SAVED 3

int
lossless_before_avif(const Guess *g, int late)
{
	return late ? lossless_first(g) : g->even || g->lossless < (g->few ? SHORT_WITH_FEW : SHORT_GUESS) * sqrtf(g->area);
}

int
lossless_beats_avif(const Guess *g, size_t lossless, int late)
{
	/* The guess for a lossy file leaves out its alpha. Shapes without a background take many bytes for that as AVIF. */
	return late ? g->transparent || lossless < SURE * g->lossy : lossless < SHORT_FILE * sqrtf(g->area);
}

int
lossless_will_do(const Guess *g, size_t lossless)
{
	return lossless < 2 * SHORT_FILE * sqrtf(g->area);
}

int
lossless_may_fit(const Guess *g, size_t most)
{
	return g->even || g->lossless < (g->repeats ? ROUGHLY_WITH_COPIES : ROUGHLY) * (float) most;
}

int
fewer_colors_may_fit(const Guess *g, size_t most, size_t exact)
{
	return !g->smooth && (exact ? (float) exact : g->lossless) < MOST_SAVED * (float) most;
}

/* From so many bytes of the AVIF file on, one with fewer colors is worth its time. This is fewer_colors_pay(), solved for the size of
 * the lossy file. `all` is that of the lossless one. */
static float
fewer_colors_from(const Guess *g, float all)
{
	const float room = WORTH - START - all;
	return g->huge || g->smooth || room <= 0 ? (float) UINT32_MAX : WORTH * SIMPLER_THAN_AVIF * all / room;
}

int
fewer_colors_beat_avif(const Guess *g, size_t avif, size_t exact)
{
	return avif > fewer_colors_from(g, exact ? (float) exact : g->lossless);
}

uint32_t
avif_pays_until(const Guess *g, size_t exact)
{
	/* This is lossless_pays(), solved in the same way. */
	const float whole = exact ? (float) exact : g->huge ? (float) UINT32_MAX : g->lossless / (g->repeats ? PATTERN : g->smooth ? SMOOTH_PAYS : 1.1f);
	const float fewer = fewer_colors_from(g, exact ? (float) exact : g->lossless), least = fewer < whole / DEARER ? fewer : whole / DEARER;
	return least < 1 ? 1 : least < (float) UINT32_MAX / 2 ? (uint32_t) least : 0;
}

/* ---- The lossless file ---- */

/* What a pixel is like: the one to its left, the one above, one in the cache, or nothing yet */
enum { LEFT, ABOVE, KNOWN, NEW, KINDS };
enum { SEEN_BITS = 12 };

typedef struct {
	uint32_t pixels, opaque;     /* how many, and all of them together */
	uint32_t hidden;             /* the bits in the colors of transparent ones */
	uint32_t uneven;             /* how many new ones aren't the one to the left and the one above, together, without the corner between them */
	/* A step is a pixel that isn't like the one to its left. How many are the same as above, how many as above and a pixel
	 * further, and all others. Then how many are small. */
	uint32_t steps[4], small;
	uint32_t copied;             /* how many end 32 pixels that were there before, and aren't like a neighbor */
	uint32_t next[KINDS][KINDS]; /* kinds, for each one before */
	uint32_t places[256];        /* in the cache */
	uint32_t differences[4][256], colors[4][256]; /* new ones, with a prediction and without */
	uint32_t cache[256];
	uint32_t last;               /* a number for the last 32 pixels, without most of those in runs */
	uint32_t seen[1 << SEEN_BITS]; /* such numbers from before */
} Survey;

/* x * log2(x), nearly, up to 1 << 26 */
static inline v128_t
weights(v128_t x)
{
	const v128_t f = wasm_f32x4_convert_i32x4(x);
	const v128_t m = wasm_v128_or(wasm_v128_and(f, wasm_i32x4_splat(0x7fffff)), wasm_i32x4_splat(0x3f800000));
	const v128_t curve = wasm_f32x4_add(wasm_f32x4_mul(wasm_f32x4_add(wasm_f32x4_mul(m, wasm_f32x4_splat(-1.0f / 3)), wasm_f32x4_splat(2)), m), wasm_f32x4_splat(-5.0f / 3 - 127));
	const v128_t log = wasm_f32x4_add(wasm_f32x4_convert_i32x4(wasm_u32x4_shr(f, 23)), curve);
	return wasm_f32x4_mul(f, log);
}

static inline float
sum_of_four(v128_t v)
{
	const v128_t two = wasm_f32x4_add(v, wasm_i32x4_shuffle(v, v, 2, 3, 0, 1));
	return wasm_f32x4_extract_lane(two, 0) + wasm_f32x4_extract_lane(two, 1);
}

/* How many bits the best code takes for things that come so often. There are n of them, 4 or 256. */
static float
code_bits(const uint32_t *counts, int n)
PROMISE(needs((n == 4 || n == 256) && object(counts, 4 * n)) writes())
{
	v128_t all = wasm_i32x4_splat(0), sum = all;
	for (int i = 0; i < n; i += 4)
	LOOP(writes(i, all, sum) keeps(i >= 0 && i <= n && i % 4 == 0) lessens(n - i))
	{
		const v128_t v = wasm_v128_load(counts + i);
		if (!wasm_v128_any_true(v))
			continue;
		all = wasm_i32x4_add(all, v);
		sum = wasm_f32x4_add(sum, weights(v));
	}
	all = wasm_i32x4_add(all, wasm_i32x4_shuffle(all, all, 2, 3, 0, 1));
	all = wasm_i32x4_add(all, wasm_i32x4_shuffle(all, all, 1, 0, 3, 2));
	return wasm_f32x4_extract_lane(weights(all), 0) - sum_of_four(sum);
}

/* Whether the pixel above differs less from the one to its left than that from the one below. Then this
 * one is probably more like the one to its left. */
static inline int
is_like_left(uint32_t left, uint32_t above, uint32_t corner)
{
	const v128_t both = wasm_i32x4_make(left, above, 0, 0), old = wasm_i32x4_make(corner, corner, 0, 0);
	const v128_t apart = wasm_v128_or(wasm_u8x16_sub_sat(both, old), wasm_u8x16_sub_sat(old, both));
	const v128_t sums = wasm_u32x4_extadd_pairwise_u16x8(wasm_u16x8_extadd_pairwise_u8x16(apart));
	return wasm_i32x4_extract_lane(sums, 1) < wasm_i32x4_extract_lane(sums, 0);
}

/* The sums of the four bytes, each without its carry */
static inline uint32_t
add_parts(uint32_t a, uint32_t b)
{
	return ((a & 0x7f7f7f7f) + (b & 0x7f7f7f7f)) ^ ((a ^ b) & 0x80808080);
}

/* Whether each part of a color changes from the one to the left just as above. This is so where red follows the columns and
 * green the rows, but not in a slanted gradient, whose parts are rounded sums. */
static inline int
is_even(uint32_t now, uint32_t left, uint32_t above, uint32_t corner)
{
	return add_parts(now, corner) == add_parts(left, above);
}

/* Count the parts of a color, or of a difference. Red and blue are relative to green. */
static inline void
count_parts(uint32_t counts[4][256], uint32_t color, uint32_t from)
PROMISE(needs(object(counts, 4 * 256 * sizeof(uint32_t))) writes(whole(counts)))
{
	const uint32_t green = (color >> 8) - (from >> 8);
	counts[0][green & 255]++;
	counts[1][((color >> 16) - (from >> 16) - green) & 255]++;
	counts[2][(color - from - green) & 255]++;
	counts[3][((color >> 24) - (from >> 24)) & 255]++;
}

/* The color of a transparent pixel, which nobody sees */
static inline uint32_t
hidden_color(uint32_t pixel)
{
	return pixel >> 24 ? 0 : pixel;
}

/* Whether no part of a color changes by more than 3, or 4 downwards */
static inline int
is_small(uint32_t now, uint32_t left)
{
	/* The differences of the four bytes, without their borrows */
	const uint32_t apart = ((now | 0x80808080) - (left & 0x7f7f7f7f)) ^ ((now ^ ~left) & 0x80808080);
	return !(add_parts(apart, 0x04040404) & 0xf8f8f8f8);
}

enum { STAYS, MOVES, OTHERS };
/* Count a step. `up` are four pixels: the one above is the third one. In a gradient, each row has the steps
 * of the one above, or they move a bit. If all move by a pixel, they take nothing, but if some do and some don't, a lossless file has to say which. */
static inline void
count_step(Survey *s, uint32_t now, uint32_t left, const uint32_t *up)
PROMISE(needs(object(s, sizeof(Survey)) && object(up, 4 * sizeof(uint32_t))) writes(*s))
{
	const int moves = (now == up[3] && left == up[2]) || (now == up[1] && left == up[0]);
	const int kind = is_even(now, left, up[2], up[1]) ? STAYS : moves ? MOVES : OTHERS;
	s->steps[kind]++;
	s->small += is_small(now, left);
}

/* Returns its kind. */
static inline unsigned
survey_pixel(Survey *s, unsigned before, uint32_t now, uint32_t left, uint32_t above, uint32_t corner, int first)
PROMISE(needs(object(s, sizeof(Survey)) && before < KINDS) writes(*s) gives(returned < KINDS))
{
	const uint32_t place = now * 0x1e35a7bdu >> 24;
	unsigned kind = LEFT;
	if (now != left)
		kind = now == above ? ABOVE : s->cache[place] == now ? KNOWN : NEW;
	/* Each step shifts the number by a bit. The end of 32 pixels that were there before is a part of a copy, which
	 * takes nearly nothing. In a gradient with few colors, eight pixels are often like others by chance. */
	s->last = s->last * (0x9e3779b1u << 1) + now * 0x1e35a7bdu;
	uint32_t *const seen = &s->seen[s->last >> (32 - SEEN_BITS)];
	if (kind >= KNOWN && *seen == s->last) {
		s->copied++;
		if (kind == NEW)
			kind = LEFT;
	}
	*seen = s->last;
	if (kind == KNOWN)
		s->places[place]++;
	if (kind == NEW) {
		/* The first pixel of a row has none to its left. */
		s->uneven += !first && !is_even(now, left, above, corner);
		count_parts(s->differences, now, is_like_left(left, above, corner) ? left : above);
		count_parts(s->colors, now, 0);
		s->cache[place] = now;
	}
	s->opaque &= now;
	s->hidden |= hidden_color(now) | hidden_color(above) | hidden_color(corner);
	s->next[before][kind]++;
	return kind;
}

/* The pixels from `at` on, of w ones in each row. The first row has none above. */
static void
survey_row(Survey *s, const uint32_t *pixels, uint32_t size, uint32_t at, int w)
PROMISE(
	needs(object(s, sizeof(Survey)) && w >= 1 && w <= 8192 && size <= 1 << 26 && object(pixels, 4 * size))
	needs((uint32_t) w <= size && at <= size - w && (at == 0 || at >= (uint32_t) w))
	writes(*s)
)
{
	const uint32_t *const row = pixels + at, *const up = at ? row - w : row;
	uint32_t left = at ? up[0] : 0, corner = left;
	unsigned kind = LEFT;
	for (int x = 0; x < w;)
	LOOP(writes(x, left, corner, kind, whole(s)) keeps(x >= 0 && x <= w && kind < KINDS) lessens(w - x))
	{
		/* Most drawings have long runs of a color. */
		if (kind == LEFT && x >= 1 && x <= w - 4 && wasm_i32x4_all_true(wasm_i32x4_eq(wasm_v128_load(row + x), wasm_v128_load(row + x - 1)))) {
			s->next[LEFT][LEFT] += 4;
			corner = at ? up[x + 3] : left;
			x += 4;
			continue;
		}
		const uint32_t above = at ? up[x] : left;
		if (at && row[x] != left && x >= 2 && x < w - 1)
			count_step(s, row[x], left, up + x - 2);
		kind = survey_pixel(s, kind, row[x], left, above, corner, !x);
		left = row[x];
		corner = above;
		x++;
	}
	s->pixels += w;
}

/* Which one of so many rows to look at. If it were always the same one, all of them could be alike in a
 * pattern. Multiples of the golden ratio are spread evenly. */
static inline int
row_of(unsigned band, int rows)
PROMISE(needs(rows >= 1 && rows <= 1 << 16) writes() gives(returned >= 0 && returned < rows))
{
	return ((band + 1) * 0x9e3779b1u >> 16) * (unsigned) rows >> 16;
}

/* One of so many rows */
static void
survey_rows(Survey *s, const uint32_t *pixels, int w, int h, int every)
PROMISE(
	needs(object(s, sizeof(Survey)) && w >= 1 && w <= 8192 && h >= 1 && h <= 8192 && every >= 1 && every <= 1 << 16)
	needs(PRODUCT(h, w) <= 1 << 26 && object(pixels, 4 * PRODUCT(h, w)))
	writes(*s)
)
{
	unsigned band = 0;
	for (int top = 0; top < h; top += every, band++)
	LOOP(writes(top, band, whole(s)) keeps(top >= 0 && top <= h + every) lessens(h + every - top))
	{
		const int wanted = top + row_of(band, every), y = wanted < h ? wanted : h - 1;
		(void) product(y, w);
		if (y)
			inside(y - 1, 1, h, w);
		survey_row(s, pixels, product(h, w), line_start(y, h, w), w);
	}
}

/* What the survey says about all of these pixels: the bits for each one, too. `once` becomes those for each one
 * if the rest repeats what it saw. */
static float
guess_lossless(Guess *g, const Survey *s, int area, uint32_t *new, float *once)
PROMISE(
	needs(object(g, sizeof(Guess)) && object(s, sizeof(Survey)) && object(new, 4) && object(once, 4))
	writes(*g, *new, *once)
)
{
	const uint32_t (*const next)[KINDS] = s->next;
	*new = next[LEFT][NEW] + next[ABOVE][NEW] + next[KNOWN][NEW] + next[NEW][NEW];
	const float kinds = code_bits(next[LEFT], KINDS) + code_bits(next[ABOVE], KINDS) + code_bits(next[KNOWN], KINDS) + code_bits(next[NEW], KINDS);
	const float alpha_differences = code_bits(s->differences[3], 256), alphas = code_bits(s->colors[3], 256);
	const float differences = code_bits(s->differences[0], 256) + code_bits(s->differences[1], 256) + code_bits(s->differences[2], 256) + alpha_differences;
	const float colors = code_bits(s->colors[0], 256) + code_bits(s->colors[1], 256) + code_bits(s->colors[2], 256) + alphas;
	const float values = differences < colors ? differences : colors, bits = (kinds + code_bits(s->places, 256) + values) / s->pixels;
	const float copied = values / s->pixels + 1.0f / 8;
	*once = copied < bits ? copied : bits;
	g->lossless = bits / 8 * area + SOME_BYTES;
	g->alpha = (differences < colors ? alpha_differences : alphas) / s->pixels / 8 * area;
	/* If nearly all pixels are parts of copies, the rest of the picture has no new ones. */
	const int copies = s->copied / COPIES > *new;
	if (copies)
		g->lossless = *once / 8 * s->pixels + SOME_BYTES;
	g->repeats = copies || *new < s->pixels / FEW_NEW;
	g->calm = *new < s->pixels / CALM;
	g->even = EVEN * s->uneven < *new;
	const uint32_t steps = s->steps[STAYS] + s->steps[MOVES] + s->steps[OTHERS];
	const float each = (float) area / (s->pixels + CLOSE_STEPS * steps), varied = (ODD_STEP * s->steps[OTHERS] + code_bits(s->steps, 4) / 8) * each;
	const float smooth = varied + NEW_COLOR * *new * each + SMOOTH_BYTES;
	g->smooth = SOME_STEPS * steps > s->pixels && 100ull * s->small > (uint64_t) SMALL_STEPS * steps && smooth < g->lossless;
	if (g->smooth) {
		/* New colors say little here, and a few of them don't mean that the picture repeats. */
		g->lossless = smooth;
		g->repeats = 0;
		/* Where red follows the columns and green the rows, nearly all steps are those above, also with lines on it. In a slanted
		 * gradient, more of them move. */
		const int straight = 4ull * s->steps[STAYS] > 3ull * steps && (uint64_t) MOVED_STEPS * s->steps[MOVES] < steps;
		g->even = straight || varied < (float) (area / EVEN_AREA / 4);
	}
	g->transparent = s->opaque >> 24 != 255;
	g->hidden = s->hidden != 0;
	/* A file that is probably almost that short is worth its time. */
	g->huge = area >= VERY_LARGE && !copies && g->lossless > (float) (area / EVEN_AREA * 2);
	return bits;
}

/* Are the w pixels from `one` on like those from `other` on? Transparent ones are, whatever their colors: the survey before
 * may not have seen that there are hidden ones. */
static int
rows_alike(const uint32_t *pixels, uint32_t size, uint32_t one, uint32_t other, int w)
PROMISE(
	needs(w >= 1 && w <= 8192 && size <= 1 << 26 && object(pixels, 4 * size))
	needs((uint32_t) w <= size && one <= size - w && other <= size - w)
	writes()
)
{
	for (int x = 0; x < w; x++)
	COUNTS(x, w)
	{
		const uint32_t here = pixels[one + x], there = pixels[other + x];
		if (here != there && (here | there) >> 24)
			return 0;
	}
	return 1;
}

/* The part of a row with this number, of so many. `one` and `other` are the first pixels of two rows. */
static int
parts_alike(const uint32_t *pixels, uint32_t size, uint32_t one, uint32_t other, int w, int part)
PROMISE(
	needs(w >= PARTS && w <= 8192 && size <= 1 << 26 && object(pixels, 4 * size) && part >= 0 && part < PARTS)
	needs((uint32_t) w <= size && one <= size - w && other <= size - w)
	writes()
)
{
	const int start = part * w / PARTS;
	return rows_alike(pixels, size, one + start, other + start, (part + 1) * w / PARTS - start);
}

/* In promises: `most` rows and two more fit behind each of the first ones that have been found. */
#define FITS_BEHIND(rows, k, found, size, behind) ((k) >= (found) || rows[k] <= (size) - (behind))
#define ALL_FIT(rows, found, size, behind) (FITS_BEHIND(rows, 0, found, size, behind) && FITS_BEHIND(rows, 1, found, size, behind) && \
	FITS_BEHIND(rows, 2, found, size, behind) && FITS_BEHIND(rows, 3, found, size, behind) && FITS_BEHIND(rows, 4, found, size, behind) && \
	FITS_BEHIND(rows, 5, found, size, behind) && FITS_BEHIND(rows, 6, found, size, behind) && FITS_BEHIND(rows, 7, found, size, behind))
/* How many rows it takes until they repeat, or 0. This looks at two rows in each of eight parts of the picture, and at eight
 * parts of these. More than half of them have to repeat: a photo may cover some, but if there is only a table below a large
 * one, most of the picture isn't like the table. A quarter has to change from the first row to the second one: calm rows are
 * the same as many others, also between noisy ones. `others` becomes how many of the PARTS * PARTS don't repeat. */
static int
rows_repeat(const uint32_t *pixels, int w, int h, int *others)
PROMISE(
	needs(w >= 1 && w <= 8192 && h >= 16 && h <= 8192 && PRODUCT(h, w) <= 1 << 26 && object(pixels, 4 * PRODUCT(h, w)))
	needs(object(others, sizeof(int)))
	writes(*others)
	gives(returned >= 0 && returned <= APART)
)
{
	const int most = h / 2 < APART ? h / 2 : APART, room = h - 2 - most;
	const uint32_t size = product(h, w);
	uint32_t rows[PARTS];
	uint8_t uneven[PARTS][PARTS];
	int several = 0;
	if (w < PARTS)
		return 0;
	inside(0, most + 2, h, w);
	inside(0, 2, most + 2, w);
	for (int i = 0; i < PARTS; i++)
	LOOP(
		writes(i, several, whole(rows), whole(uneven))
		keeps(i >= 0 && i <= PARTS && several >= 0 && several <= PARTS * i && ALL_FIT(rows, i, size, PRODUCT(most + 2, w)))
		lessens(PARTS - i)
	)
	{
		rows[i] = lines_start(i * room / PARTS + row_of(i, room / PARTS + 1), most + 2, h, w);
		for (int k = 0; k < PARTS; k++)
		LOOP(writes(k, several, whole(uneven)) keeps(k >= 0 && k <= PARTS && several >= 0 && several <= PARTS * i + k) lessens(PARTS - k))
			several += uneven[i][k] = !parts_alike(pixels, size, rows[i], rows[i] + w, w, k);
	}
	for (int n = 2; 4 * several >= PARTS * PARTS && n <= most; n++)
	LOOP(writes(n, *others) keeps(n >= 2 && n <= APART + 1) lessens(APART + 1 - n))
	{
		const uint32_t further = product(n, w);
		int unlike = 0, telling = 0;
		inside(n, 2, most + 2, w);
		for (int i = 0; i < PARTS && 2 * unlike < PARTS * PARTS; i++)
		LOOP(writes(i, unlike, telling) keeps(i >= 0 && i <= PARTS && unlike >= 0 && unlike <= PARTS * i && telling >= 0 && telling <= 255 * PARTS * i) lessens(PARTS - i))
			for (int k = 0; k < PARTS; k++)
			LOOP(writes(k, unlike, telling) keeps(k >= 0 && k <= PARTS && unlike >= 0 && unlike <= PARTS * i + k && telling >= 0 && telling <= 255 * (PARTS * i + k)) lessens(PARTS - k))
				if (parts_alike(pixels, size, rows[i], rows[i] + further, w, k) && parts_alike(pixels, size, rows[i] + w, rows[i] + further + w, w, k))
					telling += uneven[i][k];
				else
					unlike++;
		if (2 * unlike < PARTS * PARTS && 4 * telling >= PARTS * PARTS) {
			*others = unlike;
			return n;
		}
	}
	return 0;
}

/* ---- The lossy file ---- */

/* The bits for the quantized levels of these four numbers, nearly: 1.5 + 2 log2(1 + x) for those above 1/2 */
static inline v128_t
level_bits(v128_t v, v128_t per_step)
{
	const v128_t x = wasm_f32x4_mul(wasm_f32x4_convert_i32x4(wasm_i32x4_abs(v)), per_step);
	const v128_t exponents = wasm_i32x4_sub(wasm_f32x4_add(x, wasm_f32x4_splat(1)), wasm_i32x4_splat(127 << 23));
	const v128_t bits = wasm_f32x4_add(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(exponents), wasm_f32x4_splat(2.0f / (1 << 23))), wasm_f32x4_splat(1.5f));
	return wasm_v128_and(bits, wasm_f32x4_gt(x, wasm_f32x4_splat(0.5f)));
}

/* Sums and differences of four rows */
#define SUMS(a, b, c, d) do { \
	const v128_t e = wasm_i32x4_add(a, b), f = wasm_i32x4_sub(a, b), g = wasm_i32x4_add(c, d), i = wasm_i32x4_sub(c, d); \
	a = wasm_i32x4_add(e, g), b = wasm_i32x4_add(f, i), c = wasm_i32x4_sub(e, g), d = wasm_i32x4_sub(f, i); \
} while (0)
/* Columns become rows. */
#define TURN(a, b, c, d) do { \
	const v128_t e = wasm_i32x4_shuffle(a, b, 0, 4, 1, 5), f = wasm_i32x4_shuffle(c, d, 0, 4, 1, 5); \
	const v128_t g = wasm_i32x4_shuffle(a, b, 2, 6, 3, 7), i = wasm_i32x4_shuffle(c, d, 2, 6, 3, 7); \
	a = wasm_i64x2_shuffle(e, f, 0, 2), b = wasm_i64x2_shuffle(e, f, 1, 3); \
	c = wasm_i64x2_shuffle(g, i, 0, 2), d = wasm_i64x2_shuffle(g, i, 1, 3); \
} while (0)

/* The same for 4 x 4 numbers, after a transform and without their mean */
static inline v128_t
square_bits(v128_t a, v128_t b, v128_t c, v128_t d, v128_t per_step)
{
	SUMS(a, b, c, d);
	TURN(a, b, c, d);
	SUMS(a, b, c, d);
	a = wasm_v128_and(a, wasm_i32x4_make(0, -1, -1, -1));
	return wasm_f32x4_add(wasm_f32x4_add(level_bits(a, per_step), level_bits(b, per_step)), wasm_f32x4_add(level_bits(c, per_step), level_bits(d, per_step)));
}

/* Nobody sees the color of transparent pixels, so they take one of the others. Returns 0 if there is none. */
static int
fill_square(v128_t p[4])
PROMISE(needs(object(p, 64)) writes(whole(p)))
{
	uint32_t v[16], seen = 0;
	memcpy(v, p, 64);
	for (int i = 0; i < 16; i++)
		seen = v[i] >> 24 ? v[i] : seen;
	for (int i = 0; i < 16; i++)
		v[i] = v[i] >> 24 ? v[i] : seen;
	memcpy(p, v, 64);
	return seen != 0;
}

static inline int
square_seen(v128_t p[4])
{
	const v128_t all = wasm_v128_and(wasm_v128_and(p[0], p[1]), wasm_v128_and(p[2], p[3]));
	return wasm_i32x4_all_true(wasm_u32x4_shr(all, 24)) || fill_square(p);
}

static inline v128_t
part(v128_t p, int shift)
{
	return wasm_v128_and(wasm_u32x4_shr(p, shift), wasm_i32x4_splat(255));
}

static inline v128_t
light(v128_t p)
{
	return wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_add(part(p, 16), part(p, 0)), wasm_i32x4_shl(part(p, 8), 1)), 2);
}

static inline v128_t
red_or_blue(v128_t p)
{
	return wasm_i32x4_shr(wasm_i32x4_sub(part(p, 16), part(p, 0)), 1);
}

static inline v128_t
green(v128_t p)
{
	return wasm_i32x4_shr(wasm_i32x4_sub(wasm_i32x4_add(part(p, 16), part(p, 0)), wasm_i32x4_shl(part(p, 8), 1)), 2);
}

static inline v128_t
light_bits(v128_t p[4], v128_t per_step)
{
	return square_seen(p) ? square_bits(light(p[0]), light(p[1]), light(p[2]), light(p[3]), per_step) : wasm_i32x4_splat(0);
}

/* Bits for a square of 8 x 8 pixels: the upper half of its brightness counts twice, and its colors have half
 * the size. The pixels are the first ones in a picture with rows of this width. */
static v128_t
place_bits(const uint32_t *pixels, int w, v128_t per_step)
PROMISE(needs(w >= 8 && w <= 8192 && object(pixels, 4 * (7 * w + 8))) writes())
{
#define ROW(r) wasm_v128_load(pixels + (r) * w)
#define REST(r) wasm_v128_load(pixels + (r) * w + 4)
#define HALF(r) wasm_i32x4_shuffle(ROW(r), REST(r), 0, 2, 4, 6)
	v128_t one[4] = { ROW(0), ROW(1), ROW(2), ROW(3) }, two[4] = { REST(0), REST(1), REST(2), REST(3) };
	v128_t both[4] = { HALF(0), HALF(2), HALF(4), HALF(6) };
	const v128_t lights = wasm_f32x4_add(light_bits(one, per_step), light_bits(two, per_step));
	v128_t colors = wasm_i32x4_splat(0);
	if (square_seen(both))
		colors = wasm_f32x4_add(square_bits(red_or_blue(both[0]), red_or_blue(both[1]), red_or_blue(both[2]), red_or_blue(both[3]), per_step),
			square_bits(green(both[0]), green(both[1]), green(both[2]), green(both[3]), per_step));
	return wasm_f32x4_add(wasm_f32x4_add(lights, lights), colors);
}

/* All of them side by side */
static v128_t
places_bits(const uint32_t *pixels, uint32_t size, uint32_t at, int w, v128_t per_step)
PROMISE(
	needs(w >= 8 && w <= 8192 && size <= 1 << 26 && object(pixels, 4 * size) && 8 * (uint32_t) w <= size && at <= size - 8 * w)
	writes()
)
{
	v128_t sum = wasm_i32x4_splat(0);
	for (int x = 0; x <= w - 8; x += 8)
	LOOP(writes(x, sum) keeps(x >= 0 && x <= w && x % 8 == 0) lessens(w - x))
		sum = wasm_f32x4_add(sum, place_bits(pixels + at + x, w, per_step));
	return sum;
}

/* A lossy file with this quantizer, without its alpha, from one of so many rows of squares */
static float
guess_lossy(const uint32_t *pixels, int w, int h, int step, int every)
PROMISE(
	needs(w >= 1 && w <= 8192 && h >= 1 && h <= 8192 && step >= 0 && step <= 127 && every >= 8 && every <= 64)
	needs(PRODUCT(h, w) <= 1 << 26 && object(pixels, 4 * PRODUCT(h, w)))
	writes()
)
{
	const v128_t per_step = wasm_f32x4_splat(1 / (3.08f * (step + 4)));
	v128_t sum = wasm_i32x4_splat(0);
	int rows = 0;
	unsigned band = 0;
	for (int top = 0; w >= 8 && top <= h - 8; top += every, band++)
	LOOP(writes(top, band, sum, rows) keeps(top >= 0 && top <= h + every && rows >= 0 && rows <= top) lessens(h + every - top))
	{
		const int wanted = top + row_of(band, every - 7), y = wanted <= h - 8 ? wanted : h - 8;
		sum = wasm_f32x4_add(sum, places_bits(pixels, product(h, w), lines_start(y, 8, h, w), w, per_step));
		rows++;
	}
	if (!rows)
		return LOSSY_BYTES;
	return LOSSY_BYTES + sum_of_four(sum) * LOSSY_SCALE / 8 * ((float) w * h / (64.0f * (w / 8) * rows));
}

/* The quarter of a macroblock of which the most is seen. If several are the same, this is the first one from `first` on. */
static inline int
seen_quarter(unsigned squares, int first)
PROMISE(needs(first >= 0 && first <= 3) writes() gives(returned >= 0 && returned <= 3))
{
	int best = first, most = -1;
	for (int i = 0; i < 4; i++)
	LOOP(writes(i, best, most) keeps(i >= 0 && i <= 4 && best >= 0 && best <= 3) lessens(4 - i))
	{
		const int quarter = (first + i) & 3, seen = __builtin_popcount(squares >> (8 * (quarter >> 1) + 2 * (quarter & 1)) & 0x33);
		best = seen > most ? quarter : best;
		most = seen > most ? seen : most;
	}
	return best;
}

/* The same for a rectangle of a frame, of which nobody sees some squares, from one quarter of at most so many macroblocks */
size_t
guess_seen(const uint32_t *frame, int w, int h, Rect r, const Unseen *hidden, int step, int most)
{
	const int across = (r.w + 15) >> 4, all = across * ((r.h + 15) >> 4);
	int seen = all;
	WIDE_LOOP
	for (int i = 0; hidden && i < all; i++)
	LOOP(writes(i, seen) keeps(i >= 0 && i <= all && seen >= all - i && seen <= all) lessens(all - i))
		seen -= (hidden[i] & UNSEEN_ALL) == UNSEEN_ALL;
	if (w < 8 || h < 8 || seen < 1)
		return SMALLEST_FRAME;
	/* A square takes a part of the time that its macroblock needs in the encoder. */
	const int spread = seen >= SOME_SQUARES * SQUARES_APART ? SQUARES_APART : seen / SOME_SQUARES + 1, few = (seen + most - 1) / most, every = few > spread ? few : spread;
	const v128_t per_step = wasm_f32x4_splat(1 / (3.08f * (step + 4)));
	v128_t sum = wasm_i32x4_splat(0);
	int taken = 0, next = every / 2;
	for (int i = 0; i < all; i++)
	LOOP(writes(i, sum, taken, next) keeps(i >= 0 && i <= all && taken >= 0 && taken <= i && next >= 0 && next < every) lessens(all - i))
	{
		if (hidden && (hidden[i] & UNSEEN_ALL) == UNSEEN_ALL)
			continue;
		if (next--)
			continue;
		next = every - 1;
		const unsigned squares = hidden ? ~hidden[i] & 0xffff : 0xffff;
		const int quarter = seen_quarter(squares, row_of(taken++, 4)), x = r.x + i % across * 16 + (quarter & 1) * 8, y = r.y + i / across * 16 + (quarter >> 1) * 8;
		const v128_t bits = place_bits(frame + lines_start(y <= h - 8 ? y : h - 8, 8, h, w) + (x <= w - 8 ? x : w - 8), w, per_step);
		sum = wasm_f32x4_add(sum, wasm_f32x4_mul(bits, wasm_f32x4_splat(WHOLE + __builtin_popcount(squares))));
	}
	/* A macroblock has 16 squares, and four quarters. */
	return SMALLEST_FRAME + (size_t) (sum_of_four(sum) * (4.0f / (WHOLE + 16)) * LOSSY_SCALE / 8 * seen / taken);
}

/* ---- Both ---- */

void
guess_sizes(Guess *g, const uint32_t *pixels, int w, int h, int step)
{
	Survey s;
	memset(&s, 0, sizeof(s));
	s.opaque = ~0u;
	const int area = product(h, w), wide = area / LEAST, all = wide <= 1 ? 1 : wide < h / ROWS ? wide : h / ROWS + 1;
	const int few = area / LOOK > 8 * all ? area / LOOK : 8 * all, squares = area < 2 * LEAST ? 8 : area < 32 * LEAST ? 32 : 64;
	uint32_t new;
	float once;
	*g = (Guess) { .large = area >= LARGE, .area = area };
	/* First a few rows, which are enough for photos. */
	if (few <= h / 2) {
		survey_rows(&s, pixels, w, h, few);
		const float bits = guess_lossless(g, &s, area, &new, &once);
		int others = 0;
		const int apart = new + s.copied > s.pixels / 4 ? rows_repeat(pixels, w, h, &others) : 0;
		if (apart) {
			/* If few colors are new in these rows, they can all be in a calm part. */
			if (new <= s.pixels / 4) {
				survey_rows(&s, pixels, w, h, all);
				(void) guess_lossless(g, &s, area, &new, &once);
			}
			/* The rows until then can have copies, too. And what doesn't repeat takes as much as the rows of the survey. */
			const float rows = once / 8 * (w * apart + (float) others / (PARTS * PARTS) * area) + SOME_BYTES;
			g->lossless = rows < g->lossless ? rows : g->lossless;
			g->lossy = guess_lossy(pixels, w, h, step, squares);
			g->repeats = 1;
			g->huge = 0;
			return;
		}
		const int colorful = new > s.pixels / 4 && s.copied <= new / 2;
		if (colorful && bits > PHOTO_BITS)
			return;
		g->lossy = guess_lossy(pixels, w, h, step, squares);
		if (colorful && g->lossless > PHOTO * g->lossy)
			return;
	} else
		g->lossy = guess_lossy(pixels, w, h, step, squares);
	survey_rows(&s, pixels, w, h, all);
	(void) guess_lossless(g, &s, area, &new, &once);
}
