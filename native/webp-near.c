/* Most colors of a drawing or a screenshot are at its edges, where two areas mix. Nobody sees whether such a pixel is a
 * few levels off, but a lossless file without most of these colors is much smaller. */
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include "planned.h"
#include "simd.h"
#include "webp-near.h"

enum {
	MOST_SHADES = 8192,          /* photos have more, and there this would take long and save little */
	PLACES = 2 * MOST_SHADES,
	EDGE = 16,                   /* levels between two neighbours */
	FAR = 6,                     /* levels that a color at an edge may move, as one sees it */
	WIDE = 16,                   /* the same for quality "auto", if a palette can hold the colors after that */
	PALETTE = 256,
	ALPHA_FAR = 8,               /* and the same for one that gets another alpha, which also moves by up to so many levels */
	CALM_FAR = 2,                /* the same for one that is also anywhere else, such as in a gradient */
	FEW_ALPHAS = 1024,           /* If fewer than one of so many pixels would get another alpha, all keep theirs. */
	COMMON = 256,                /* a color with more pixels stays */
	DRIFT = 1,                   /* levels that the mean of 8 x 8 pixels may change. Below Q100, a lossy file may change it by 1.5, */
	WIDE_DRIFT = 2,              /* and by 2.2 at Q88, the highest quality that "auto" chooses */
	POWER = 500,                 /* the largest sum of the squares of all changes in 8 x 8 pixels, for any quality: see most_power() */
	WIDE_POWER = 3500,
	STEPS = 2,                   /* looks at colors for each pixel, at most: then a picture has too many near ones, or the same places */
	CELLS = 4096
};

/* The test counts the looks. */
#ifndef LOOK
#define LOOK()
#endif

typedef struct {
	uint32_t color, to;
	uint32_t count;              /* pixels */
	uint16_t next[2];            /* in the lists of its cells, or first of its count */
	uint8_t calm;                /* Has it a pixel that isn't at an edge? */
	uint16_t square;             /* of the change of its brightness or colors, see square_of() */
} Shade;

/* Shades have numbers from 1 on, and 0 is none. So shades[0] and sums[0] are never used. */
typedef struct {
	Shade shades[MOST_SHADES + 1];
	vec sums[MOST_SHADES + 1];   /* what the color shows in front of black, in 1/255, and 255 times its alpha */
	uint16_t places[PLACES];     /* shades by their color */
	uint16_t cells[2 * CELLS];   /* those that stay, by what they show in front of black: large cells, and behind them small ones */
	uint16_t counts[COMMON + 1]; /* the others by their number of pixels */
	int count;
	int wide;                    /* Do colors move by up to WIDE levels? */
	int mixed;                   /* Is a color neither opaque nor invisible? */
	int alpha;                   /* May alpha move? */
	int steps;                   /* that are left. Without a limit, 25600 pixels could take 7 ms. */
} Shades;

/* All numbers of shades are inside of the table. */
#define IS_SHADE(n) ((n) <= MOST_SHADES)
#define PLACES_RIGHT(s) whichever(any_place, PLACES, IS_SHADE((s)->places[any_place]))
#define CELLS_RIGHT(s) whichever(any_cell, 2 * CELLS, IS_SHADE((s)->cells[any_cell]))
#define COUNTS_RIGHT(s) whichever(any_count, COMMON + 1, IS_SHADE((s)->counts[any_count]))
#define LISTS_RIGHT(s) whichever(any_shade, MOST_SHADES + 1, IS_SHADE((s)->shades[any_shade].next[0]) && IS_SHADE((s)->shades[any_shade].next[1]))
#define SHADES_RIGHT(s) ((s)->count >= 0 && (s)->count <= MOST_SHADES && PLACES_RIGHT(s) && CELLS_RIGHT(s) && COUNTS_RIGHT(s) && LISTS_RIGHT(s))
#define SHADES(s) (object(s, sizeof(Shades)) && SHADES_RIGHT(s))
#ifdef CBMC
anything(any_place);
anything(any_cell);
anything(any_count);
anything(any_shade);
#endif

/* Proof: choose */
INLINE unsigned
shade_at(const Shades *s, unsigned place)
PROMISE(needs(object(s, sizeof(Shades)) && place < PLACES && PLACES_RIGHT(s) && choose(any_place, place)) writes() gives(IS_SHADE(returned)))
{
	return s->places[place];
}

/* Proof: choose */
INLINE unsigned
shade_in_cell(const Shades *s, unsigned cell)
PROMISE(needs(object(s, sizeof(Shades)) && cell < 2 * CELLS && CELLS_RIGHT(s) && choose(any_cell, cell)) writes() gives(IS_SHADE(returned)))
{
	return s->cells[cell];
}

/* Proof: choose */
INLINE unsigned
shade_with_count(const Shades *s, unsigned n)
PROMISE(needs(object(s, sizeof(Shades)) && n <= COMMON && COUNTS_RIGHT(s) && choose(any_count, n)) writes() gives(IS_SHADE(returned)))
{
	return s->counts[n];
}

/* Proof: choose */
INLINE unsigned
shade_behind(const Shades *s, unsigned shade, int calm)
PROMISE(needs(object(s, sizeof(Shades)) && IS_SHADE(shade) && calm >= 0 && calm <= 1 && LISTS_RIGHT(s) && choose(any_shade, shade)) writes() gives(IS_SHADE(returned)))
{
	return s->shades[shade].next[calm];
}

INLINE unsigned
first_place(uint32_t color)
{
	return (color * 2654435761u) >> 18;
}

/* The place of this color, or of nothing if it's new. At least half of the places are empty. Proof: z3 */
static unsigned
place_of(const Shades *s, uint32_t color)
PROMISE(needs(SHADES(s)) writes() gives(returned < PLACES))
{
	unsigned at = first_place(color);
	for (int left = PLACES; left; left--)
	LOOP(writes(left, at) keeps(left >= 0 && at < PLACES) lessens(left))
	{
		const unsigned shade = shade_at(s, at);
		if (!shade || s->shades[shade].color == color)
			break;
		LOOK();
		at = (at + 1) % PLACES;
	}
	return at;
}

/* Which of these pixels differ a lot from one of their neighbours, as four bits */
INLINE int
edges_of(vec c, vec left, vec right, vec above, vec below)
{
	vec most = wasm_v128_or(wasm_u8x16_sub_sat(c, left), wasm_u8x16_sub_sat(left, c));
	most = wasm_u8x16_max(most, wasm_v128_or(wasm_u8x16_sub_sat(c, right), wasm_u8x16_sub_sat(right, c)));
	most = wasm_u8x16_max(most, wasm_v128_or(wasm_u8x16_sub_sat(c, above), wasm_u8x16_sub_sat(above, c)));
	most = wasm_u8x16_max(most, wasm_v128_or(wasm_u8x16_sub_sat(c, below), wasm_u8x16_sub_sat(below, c)));
	return wasm_i32x4_bitmask(wasm_i32x4_ne(wasm_u8x16_ge(most, wasm_i8x16_splat(EDGE)), wasm_i32x4_splat(0)));
}

/* Is a color neither opaque nor invisible? */
INLINE int
is_mixed(uint32_t color)
{
	return color >> 24 && color >> 24 < 255;
}

/* Returns the shade of this color, or 0 if there are too many or it took too many steps. Proof: z3 */
static unsigned
count_color(Shades *s, uint32_t color)
PROMISE(needs(SHADES(s)) writes(*s) gives(SHADES_RIGHT(s) && IS_SHADE(returned)))
{
	const unsigned at = place_of(s, color);
	/* change_rows() goes the same ways again, and no others. */
	s->steps -= (at - first_place(color)) % PLACES;
	if (s->steps < 0)
		return 0;
	if (!shade_at(s, at)) {
		if (s->count == MOST_SHADES)
			return 0;
		s->count++;
		s->shades[s->count] = (Shade) { .color = color, .to = color };
		s->mixed |= is_mixed(color);
		s->places[at] = s->count;
	}
	return shade_at(s, at);
}

/* The row of w pixels from `at` on, and how far away the rows above and below are: 0 if there is none */
#define ROW_OF(pixels, size, at, up, down, w) \
	(w >= 1 && w <= 8192 && size <= 1 << 26 && object(pixels, 4 * size) && (uint32_t) w <= size && at <= size - w && \
	(up == 0 || (up == w && at >= (uint32_t) w)) && (down == 0 || (down == w && size >= 2 * (uint32_t) w && at <= size - 2 * w)))

/* Which of up to four pixels from x on are at an edge, as four bits */
INLINE int
edges_at(const uint32_t *pixels, uint32_t size, uint32_t at, int up, int down, int w, int x)
PROMISE(needs(ROW_OF(pixels, size, at, up, down, w) && x >= 0 && x < w) writes() gives(returned >= 0 && returned <= 15))
{
	(void) size;
	const uint32_t *const row = pixels + at, *const above = row - up, *const below = row + down;
	if (x && x + 5 <= w)
		return edges_of(wasm_v128_load(row + x), wasm_v128_load(row + x - 1), wasm_v128_load(row + x + 1), wasm_v128_load(above + x), wasm_v128_load(below + x));
	uint32_t c[4], l[4], r[4], u[4], d[4];
	for (int k = 0; k < 4; k++) {
		const int i = x + k < w ? x + k : w - 1;
		c[k] = row[i];
		l[k] = row[i ? i - 1 : 0];
		r[k] = row[i + 1 < w ? i + 1 : i];
		u[k] = above[i];
		d[k] = below[i];
	}
	return edges_of(wasm_v128_load(c), wasm_v128_load(l), wasm_v128_load(r), wasm_v128_load(u), wasm_v128_load(d));
}

/* Where a run of this color ends in a row, or up to 15 pixels before that. Most pixels of a drawing are in long runs. Proof: z3 */
static int
run_end(const uint32_t *row, int w, int x, uint32_t color)
PROMISE(needs(w >= 1 && w <= 8192 && x >= 0 && x <= w && object(row, 4 * w)) writes() gives(returned >= x && returned <= w))
{
	const vec c = wasm_i32x4_splat((int) color);
	for (; x + 16 <= w; x += 16)
	LOOP(writes(x) keeps(x >= entered(x) && x <= w) lessens(w - x))
	{
		const vec a = wasm_v128_or(wasm_v128_xor(wasm_v128_load(row + x), c), wasm_v128_xor(wasm_v128_load(row + x + 4), c));
		const vec b = wasm_v128_or(wasm_v128_xor(wasm_v128_load(row + x + 8), c), wasm_v128_xor(wasm_v128_load(row + x + 12), c));
		if (wasm_v128_any_true(wasm_v128_or(a, b)))
			break;
	}
	return x;
}

/* Returns 0 if there are too many colors, or no steps left. Proof: z3 */
static int
count_row(Shades *s, const uint32_t *pixels, uint32_t size, uint32_t at, int up, int down, int w)
PROMISE(needs(SHADES(s)) needs(ROW_OF(pixels, size, at, up, down, w)) writes(*s) gives(SHADES_RIGHT(s)))
{
	const uint32_t *const row = pixels + at;
	unsigned last = 0;
	for (int x = 0, n; x < w; x += n)
	LOOP(writes(x, n, last, whole(s)) keeps(x >= 0 && x <= w && IS_SHADE(last) && SHADES_RIGHT(s)) lessens(w - x))
	{
		n = w - x < 4 ? w - x : 4;
		if (last && n == 4 && !wasm_v128_any_true(wasm_v128_xor(wasm_v128_load(row + x), wasm_i32x4_splat((int) s->shades[last].color)))) {
			if (!s->shades[last].calm)
				s->shades[last].calm = edges_at(pixels, size, at, up, down, w, x) != 15;
			else
				n = run_end(row, w, x + 4, s->shades[last].color) - x;
			s->shades[last].count += n;
			continue;
		}
		const int edges = edges_at(pixels, size, at, up, down, w, x);
		for (int k = 0; k < n; k++)
		LOOP(writes(k, last, whole(s)) keeps(k >= 0 && k <= n && IS_SHADE(last) && SHADES_RIGHT(s)) lessens(n - k))
		{
			if (!last || s->shades[last].color != row[x + k])
				last = count_color(s, row[x + k]);
			if (!last)
				return 0;
			s->shades[last].count++;
			s->shades[last].calm |= !(edges >> k & 1);
		}
	}
	return 1;
}

static vec
sums_of(uint32_t c)
{
	const int a = c >> 24;
	return wasm_i32x4_make((int) (c & 255) * a, (int) (c >> 8 & 255) * a, (int) (c >> 16 & 255) * a, 255 * a);
}

/* How far each channel moves if the sums change like this, in front of black or white, whichever is more. In front of white, each one
 * moves by so much less as more of the white is hidden. Every other ground is between both. */
INLINE vec
reach_of(vec changes)
{
	return wasm_i32x4_max(wasm_i32x4_abs(changes), wasm_i32x4_abs(wasm_i32x4_sub(changes, wasm_i32x4_shuffle(changes, changes, 3, 3, 3, 3))));
}

/* Can this color find others with another alpha? Then its large cells have 16 of them. */
INLINE int
finds_alphas(const Shades *s, uint32_t color, int calm)
{
	return s->alpha && !calm && is_mixed(color);
}

/* May colors with these alphas become each other? */
INLINE int
alphas_match(const Shades *s, uint32_t a, uint32_t b, int calm)
{
	return !((a ^ b) >> 24) || (finds_alphas(s, a, calm) && is_mixed(b));
}

INLINE unsigned
alpha_of_cell(const Shades *s, uint32_t color, int calm)
{
	return color >> (finds_alphas(s, color, calm) ? 28 : 24);
}

/* The cell for these three numbers and alpha_of_cell(). Colors of other cells may be there, too. */
INLINE unsigned
cell_of(int calm, unsigned blue, unsigned green, unsigned red, unsigned alpha)
PROMISE(needs(1) writes() gives(returned < CELLS))
{
	return (calm ? ((blue | green << 6 | red << 12) * 2654435761u) >> 20 : (blue & 15) | (green & 15) << 4 | (red & 15) << 8) ^ (alpha * 2654435761u) >> 20;
}

/* The logarithm of the side of a cell: more than twice the limit, so that near colors are in two cells for each channel */
INLINE int
side_of(const Shades *s, int calm)
{
	return calm ? 10 : s->wide ? 13 : 12;
}

/* Proof: z3 */
static void
keep_shade(Shades *s, unsigned shade)
PROMISE(needs(SHADES(s) && IS_SHADE(shade)) writes(*s) gives(SHADES_RIGHT(s) && s->count == before(s->count)))
{
	for (int calm = 0; calm < 2; calm++)
	LOOP(writes(calm, whole(s)) keeps(calm >= 0 && calm <= 2 && SHADES_RIGHT(s) && s->count == entered(s->count)) lessens(2 - calm))
	{
		const vec at = wasm_u32x4_shr(s->sums[shade], side_of(s, calm));
		const unsigned cell = CELLS * calm + cell_of(calm, wasm_i32x4_extract_lane(at, 0), wasm_i32x4_extract_lane(at, 1), wasm_i32x4_extract_lane(at, 2), alpha_of_cell(s, s->shades[shade].color, calm));
		s->shades[shade].next[calm] = shade_in_cell(s, cell);
		s->cells[cell] = shade;
	}
}

/* Returns the color that is nearest to this one, or itself. If no steps are left after that, it may not be the nearest. Proof: z3 */
static uint32_t
nearest(Shades *s, unsigned shade, int calm)
PROMISE(needs(SHADES(s) && IS_SHADE(shade) && calm >= 0 && calm <= 1) writes(s->steps))
{
	_Static_assert(ALPHA_FAR <= 8 && 255 * 2 * CALM_FAR < 1 << 10 && 255 * 2 * FAR < 1 << 12 && 255 * 2 * WIDE < 1 << 13, "cells are large enough");
	const vec sums = s->sums[shade], place = wasm_u32x4_shr(sums, side_of(s, calm) - 1);
	/* The other cell of each channel is on the side where the color is nearer to the border. */
	const vec one = wasm_i32x4_splat(1), here = wasm_u32x4_shr(place, 1), other = wasm_i32x4_add(here, wasm_i32x4_sub(wasm_i32x4_shl(wasm_v128_and(place, one), 1), one));
	const unsigned blue[2] = { wasm_i32x4_extract_lane(here, 0), wasm_i32x4_extract_lane(other, 0) }, green[2] = { wasm_i32x4_extract_lane(here, 1), wasm_i32x4_extract_lane(other, 1) },
		red[2] = { wasm_i32x4_extract_lane(here, 2), wasm_i32x4_extract_lane(other, 2) };
	const uint32_t color = s->shades[shade].color;
	/* Also the next 16 alphas, on the side that is nearer */
	const int cells = finds_alphas(s, color, calm) ? 16 : 8;
	const unsigned alphas[2] = { alpha_of_cell(s, color, calm), (color >> 28) + (color >> 27 & 1 ? 1 : -1) };
	uint32_t to = color;
	int best = 255 * (calm ? CALM_FAR : s->wide ? WIDE : FAR) + 1, left = s->steps;
	for (int n = 0; n < cells; n++)
	LOOP(writes(n, best, left, to) keeps(n >= 0 && n <= cells) lessens(cells - n))
	{
		unsigned k = shade_in_cell(s, CELLS * calm + cell_of(calm, blue[n & 1], green[n >> 1 & 1], red[n >> 2 & 1], alphas[n >> 3]));
		for (; k && left > 0; k = shade_behind(s, k, calm))
		LOOP(writes(k, best, left, to) keeps(IS_SHADE(k)) lessens(left > 0 ? left : 0))
		{
			LOOK();
			left--;
			const vec most = reach_of(wasm_i32x4_sub(s->sums[k], sums));
			if (wasm_v128_any_true(wasm_i32x4_ge(most, wasm_i32x4_splat(best))) || !alphas_match(s, s->shades[k].color, color, calm))
				continue;
			if ((s->shades[k].color ^ color) >> 24 && wasm_v128_any_true(wasm_i32x4_gt(most, wasm_i32x4_splat(255 * ALPHA_FAR))))
				continue;
			const vec half = wasm_i32x4_max(most, wasm_i32x4_shuffle(most, most, 2, 3, 0, 1));
			best = wasm_i32x4_extract_lane(wasm_i32x4_max(half, wasm_i32x4_shuffle(half, half, 1, 0, 3, 2)), 0);
			to = s->shades[k].color;
		}
	}
	s->steps = left;
	return to;
}

/* The rules of Loss.lean are about brightness and both differences of color (Colors.lean). None of these three changes by more than
 * the root of this, for a color whose channels change by so many 1/255 levels. So a sum of these for some pixels is never less than
 * what a rule counts. The largest channel would be simpler, but for most colors that is far more. This is in 1/255, because whole
 * numbers would be far too much for faint pixels. It's at most 255 * WIDE * WIDE, so the sum for a square fits, too.
 * With another alpha, this is the most in front of any color: brightness changes most on black or white, and a difference of color in front of
 * those that are the farthest from gray, which are as far in both directions. */
static int
square_of(vec changes)
PROMISE(needs(1) writes())
{
	const double b = wasm_i32x4_extract_lane(changes, 0), g = wasm_i32x4_extract_lane(changes, 1), r = wasm_i32x4_extract_lane(changes, 2), y = 299 * r + 587 * g + 114 * b;
	const double hidden = wasm_i32x4_extract_lane(changes, 3), light = (fabs(y - 500 * hidden) + 500 * fabs(hidden)) / 255e3;
	const double blue = (fabs(1000 * b - y) + 886 * fabs(hidden)) / (255 * 1772.), red = (fabs(1000 * r - y) + 701 * fabs(hidden)) / (255 * 1402.);
	const double most = light > blue ? light : blue, far = most > red ? most : red;
	return (int) ceil(255 * far * far);
}

/* The more pixels a color has, the sooner it may stay. For the others, the sums become what changes. Returns how many
 * these are, or 0 if it would take too long. Proof: z3 */
static int
merge_shades(Shades *s)
PROMISE(needs(SHADES(s)) writes(*s) gives(SHADES_RIGHT(s) && returned >= 0 && returned <= MOST_SHADES))
{
	for (int i = s->count; i > 0; i--)
	LOOP(writes(i, whole(s)) keeps(i >= 0 && i <= MOST_SHADES && SHADES_RIGHT(s)) lessens(i))
	{
		const uint32_t color = s->shades[i].color, count = s->shades[i].count;
		s->sums[i] = sums_of(color);
		if (!(color >> 24) || count > COMMON)
			keep_shade(s, i);
		else {
			s->shades[i].next[0] = shade_with_count(s, count);
			s->counts[count] = i;
		}
	}
	int merged = 0, left = s->count;   /* all lists together have so many shades, at most */
	for (int n = COMMON; n; n--)
	LOOP(writes(n, merged, left, whole(s)) keeps(n >= 0 && n <= COMMON && left >= 0 && merged >= 0 && merged <= MOST_SHADES - left && SHADES_RIGHT(s)) lessens(n))
	{
		unsigned k = shade_with_count(s, n);
		for (unsigned next; k && left; k = next)
		LOOP(writes(k, next, merged, left, whole(s)) keeps(IS_SHADE(k) && left >= 0 && merged >= 0 && merged <= MOST_SHADES - left && SHADES_RIGHT(s)) lessens(left))
		{
			left--;
			next = shade_behind(s, k, 0);
			const uint32_t to = nearest(s, k, !!s->shades[k].calm);
			if (s->steps <= 0)
				return 0;
			if (to == s->shades[k].color)
				keep_shade(s, k);
			else {
				s->shades[k].to = to;
				s->sums[k] = wasm_i32x4_sub(sums_of(to), s->sums[k]);
				s->shades[k].square = square_of(s->sums[k]);
				merged++;
			}
		}
	}
	return merged;
}

/* How much brighter or darker a lossy file may make a square, in levels: the allowance of Lossy.lean, without the error
 * that our reduction and the way to brightness and colors have anyway */
INLINE double
free_allowance(int quality)
{
	return (quality > 95 ? 1.5 : 11 - 0.1 * quality) - 0.52;
}

/* The largest sum of square_of() for all changes in a square with n pixels of the picture. By rule 2 of Loss.lean, a lossy
 * file may have the square of 8 + (1.75 allowances - 1) * sqrt(n). A square at the right or lower end can have only 1. */
static uint32_t
most_power(int quality, int n, int wide)
PROMISE(needs(n >= 0) writes())
{
	const double side = 8 + (1.75 * free_allowance(quality) - 0.61) * sqrt(n), most = side * side, limit = wide ? WIDE_POWER : POWER;
	return 255 * (most < limit ? most : limit);
}

/* The same for the whole picture. By rule 3, this is the square of the allowance for each pixel, less for transparent ones. The
 * room for other errors is that the rule also allows what the rounding of JPEG files loses. */
INLINE int64_t
most_seen(double seen, int quality)
{
	const double each = free_allowance(quality) + 0.52;
	return (int64_t) (each * each * seen / 255);
}

/* `seen` is the sum of the squares of all alphas. */
static int64_t
most_in_all(const Shades *s, int quality)
PROMISE(needs(SHADES(s)) writes())
{
	double seen = 0;
	for (int i = 1; i <= s->count; i++)
	LOOP(writes(i, seen) keeps(i >= 1 && i <= s->count + 1) lessens(s->count + 1 - i))
	{
		const double alpha = s->shades[i].color >> 24;
		seen += s->shades[i].count * (alpha * alpha);
	}
	return most_seen(seen, quality);
}

/* Does one of these changes, in 1/255 levels, go farther than this in front of some color? */
INLINE int
above(vec changes, int most)
{
	return wasm_v128_any_true(wasm_i32x4_gt(reach_of(changes), wasm_i32x4_splat(most)));
}

/* What changes in a square of 8 x 8 pixels */
typedef struct {
	vec drift;                   /* the sum of all changes */
	uint32_t power;              /* and of square_of() */
	uint32_t moved;              /* only for move_alphas(): how many pixels have another alpha */
} Square;

/* So many pixels have n squares. */
#define ACROSS(w) (((w) + 7) >> 3)
#define ROW(w) (w >= 1 && w <= 8192)

/* Change the pixels of a row, or only those that move by up to FAR levels. Returns whether any may be different. Proof: z3 */
static int
change_row(const Shades *s, uint32_t *row, int w, Square *squares, int all)
PROMISE(
	needs(SHADES(s) && ROW(w) && object(row, 4 * w) && object(squares, sizeof(Square) * ACROSS(w)))
	writes(bytes(row, 4 * w), whole(squares))
)
{
	uint32_t last = row[0];
	unsigned shade = shade_at(s, place_of(s, last));
	int changed = 0;
	for (int x = 0; x < w; x++)
	LOOP(writes(x, last, shade, changed, bytes(row, 4 * w), whole(squares)) keeps(x >= 0 && x <= w && IS_SHADE(shade)) lessens(w - x))
	{
		if (row[x] != last) {
			last = row[x];
			shade = shade_at(s, place_of(s, last));
		} else if (!(x & 15) && s->shades[shade].to == last) {
			const int end = run_end(row, w, x + 1, last);
			if (end > x + 1) {
				x = end - 1;
				continue;
			}
		}
		if (s->shades[shade].to != last && (all || !above(s->sums[shade], 255 * FAR))) {
			row[x] = s->shades[shade].to;
			squares[x >> 3].drift = wasm_i32x4_add(squares[x >> 3].drift, s->sums[shade]);
			squares[x >> 3].power += s->shades[shade].square;
			changed = 1;
		}
	}
	return changed;
}

#define ROWS(rows, w) (ROW(w) && rows >= 1 && rows <= 8 && PRODUCT(rows, w) <= 8 * w)

/* Give square i its old pixels back. */
static void
restore_square(uint32_t *pixels, const uint32_t *old, int w, int rows, int i)
PROMISE(
	needs(ROWS(rows, w) && i >= 0 && i < ACROSS(w) && object(pixels, 4 * PRODUCT(rows, w)) && object(old, 8 * 4 * w))
	writes(bytes(pixels, 4 * PRODUCT(rows, w)))
)
{
	const int n = w - 8 * i < 8 ? w - 8 * i : 8;
	for (int y = 0; y < rows; y++)
	LOOP(writes(y, bytes(pixels, 4 * PRODUCT(rows, w))) keeps(y >= 0 && y <= rows) lessens(rows - y))
	{
		const uint32_t at = line_start(y, rows, w) + 8 * i;
		memcpy(pixels + at, old + at, 4 * n);
	}
}

/* May a square change like this? `left` is what the picture may still change, and becomes less then. */
static int
may_change(const Square *square, uint32_t most, int wide, int64_t *left)
PROMISE(needs(object(square, sizeof(Square)) && object(left, 8)) writes(*left))
{
	if (square->power > most || square->power > *left || above(square->drift, (wide ? WIDE_DRIFT : DRIFT) * 255 * 64))
		return 0;
	*left -= square->power;
	return 1;
}

/* Change only what moves by up to FAR levels in square i, which has its old pixels. */
static void
change_less(const Shades *s, uint32_t *pixels, int w, int rows, int i, Square *square)
PROMISE(
	needs(SHADES(s) && ROWS(rows, w) && i >= 0 && i < ACROSS(w) && object(pixels, 4 * PRODUCT(rows, w)) && object(square, sizeof(Square)))
	writes(bytes(pixels, 4 * PRODUCT(rows, w)), *square)
)
{
	const int n = w - 8 * i < 8 ? w - 8 * i : 8;
	*square = (Square) { 0 };
	for (int y = 0; y < rows; y++)
	LOOP(writes(y, *square, bytes(pixels, 4 * PRODUCT(rows, w))) keeps(y >= 0 && y <= rows) lessens(rows - y))
		change_row(s, pixels + line_start(y, rows, w) + 8 * i, n, square, 0);
}

/* Change the pixels in some rows of squares of 8 x 8, except for squares that would become lighter or darker, or get
 * another tint, or would change too much, also as a part of the picture: `left` is what may still change there. Their pixels
 * come back from `old`. If colors move far, those that only move a bit still may. Returns whether any pixel may be different. */
static int
change_rows(const Shades *s, uint32_t *pixels, int w, int rows, int quality, uint32_t *old, Square *squares, int64_t *left)
PROMISE(
	needs(SHADES(s) && ROWS(rows, w) && object(pixels, 4 * PRODUCT(rows, w)) && object(old, 8 * 4 * w))
	needs(object(squares, sizeof(Square) * ACROSS(w)) && object(left, 8))
	writes(bytes(pixels, 4 * PRODUCT(rows, w)), whole(old), whole(squares), *left)
)
{
	const int across = ACROSS(w);
	const uint32_t most = most_power(quality, 8 * rows, s->wide), last_most = most_power(quality, (w - 8 * (across - 1)) * rows, s->wide);
	int changed = 0;
	memcpy(old, pixels, 4 * product(rows, w));
	memset(squares, 0, across * sizeof(Square));
	for (int y = 0; y < rows; y++)
	LOOP(writes(y, changed, bytes(pixels, 4 * PRODUCT(rows, w)), whole(squares)) keeps(y >= 0 && y <= rows) lessens(rows - y))
		changed |= change_row(s, pixels + line_start(y, rows, w), w, squares, 1);
	for (int i = 0; changed && i < across; i++)
	LOOP(writes(i, *left, whole(squares), bytes(pixels, 4 * PRODUCT(rows, w))) keeps(i >= 0 && i <= across) lessens(across - i))
	{
		const uint32_t here = i + 1 < across ? most : last_most;
		if (may_change(&squares[i], here, s->wide, left))
			continue;
		restore_square(pixels, old, w, rows, i);
		if (!s->wide)
			continue;
		change_less(s, pixels, w, rows, i, &squares[i]);
		if (!may_change(&squares[i], here, 1, left))
			restore_square(pixels, old, w, rows, i);
	}
	return changed;
}

/* Forget what merge_shades() did, but not the numbers of pixels. Proof: z3 */
static void
separate_shades(Shades *s)
PROMISE(needs(SHADES(s)) writes(*s) gives(SHADES_RIGHT(s) && s->count == before(s->count)))
{
	memset(s->cells, 0, sizeof(s->cells));
	memset(s->counts, 0, sizeof(s->counts));
	for (int i = s->count; i > 0; i--)
	LOOP(writes(i, whole(s)) keeps(i >= 0 && i <= MOST_SHADES && SHADES_RIGHT(s) && s->count == entered(s->count)) lessens(i))
		s->shades[i].to = s->shades[i].color;
}

/* How many pixels have a color that moves, or only those whose alpha does */
static uint32_t
moving_pixels(const Shades *s, int alpha)
PROMISE(needs(SHADES(s)) writes())
{
	uint32_t pixels = 0;
	for (int i = s->count; i > 0; i--)
	LOOP(writes(i, pixels) keeps(i >= 0 && i <= MOST_SHADES) lessens(i))
		pixels += (s->shades[i].to ^ s->shades[i].color) >> (alpha ? 24 : 0) ? s->shades[i].count : 0;
	return pixels;
}

/* Merge the colors of a picture with so many pixels, as far as they may move. If that takes too long, or few pixels would get another alpha, alpha stays.
 * If colors move far, and still are too many for a palette or take too long to compare, they move less. Returns the number of those
 * that move. Proof: z3 */
static int
merge_colors(Shades *s, uint32_t size)
PROMISE(needs(SHADES(s)) writes(*s) gives(SHADES_RIGHT(s) && returned >= 0 && returned <= MOST_SHADES))
{
	const int steps = s->steps;
	int merged = merge_shades(s);
	for (int tries = 2; tries; tries--)
	LOOP(writes(tries, merged, whole(s)) keeps(tries >= 0 && tries <= 2 && merged >= 0 && merged <= MOST_SHADES && SHADES_RIGHT(s)) lessens(tries))
	{
		if (s->alpha && (s->steps <= 0 || moving_pixels(s, 1) < size / FEW_ALPHAS + 1))
			s->alpha = 0;
		else if (s->wide && (s->steps <= 0 || s->count - merged > PALETTE))
			s->wide = 0;
		else
			break;
		separate_shades(s);
		s->steps = steps;
		merged = merge_shades(s);
	}
	return merged;
}

/* Proof: z3 */
int
simplify_colors(const Image *img, Settings *config, int alpha, uint32_t least, uint32_t *copy)
{
	const int w = img->width, h = img->height;
	uint32_t *const pixels = (uint32_t *) img->frame;
	Shades *const s = try_calloc(1, planned_first(sizeof(Shades)));
	if (!s)
		return 0;
	int few = 1, changed = 0;
	s->wide = !!config->look;
	exchanged(w, h);
	const uint32_t size = product(h, w);
	s->steps = STEPS * size;
	for (int y = 0; few && y < h; y++)
	LOOP(writes(y, few, whole(s)) keeps(y >= 0 && y <= h && SHADES_RIGHT(s)) lessens(h - y))
	{
		if (y)
			inside(y - 1, 1, h, w);
		inside(y, 1, h, w);
		few = count_row(s, pixels, size, line_start(y, h, w), y ? w : 0, y + 1 < h ? w : 0, w);
	}
	s->alpha = alpha && s->mixed;
	const int merged = few ? merge_colors(s, size) : 0;
	if (merged && moving_pixels(s, 0) >= least) {
		Square *const squares = try_malloc(planned_first(ACROSS(w) * sizeof(Square)));
		uint32_t *const old = try_malloc(planned_first(8 * 4 * (size_t) w));
		if (squares && old) {
			settle_quality(config, img);
			int64_t left = most_in_all(s, config->quality);
			if (copy)
				memcpy(copy, pixels, 4 * (size_t) size);
			(void) product(8, w);
			for (int y = 0; y < h; y += 8)
			LOOP(writes(y, changed, left, whole(pixels), whole(old), whole(squares)) keeps(y >= 0 && y <= h + 7) lessens(h + 7 - y))
			{
				const int rows = h - y < 8 ? h - y : 8;
				inside(y, rows, h, w);
				inside(0, rows, 8, w);
				changed |= change_rows(s, pixels + line_start(y, h, w), w, rows, config->quality, old, squares, &left);
			}
		}
		free(squares);
		free(old);
	}
	/* Who didn't ask for other alpha may have no copy of the pixels. So the promise needs `alpha` here, although s->alpha is 0 then, too. */
	const int moved = alpha && s->alpha ? ALPHA_MOVED : 1;
	free(s);
	return changed ? moved : 0;
}

/* ---- Only alpha, for a file with losses ---- */

#define SLOPING 0.5

/* How many pixels have each alpha */
static void
count_alphas(const uint8_t *plane, uint32_t size, uint32_t *counts)
PROMISE(needs(size >= 1 && size <= 1 << 26 && object(plane, size) && object(counts, 256 * 4)) writes(bytes(counts, 256 * 4)))
{
	memset(counts, 0, 256 * 4);
	for (uint32_t i = 0; i < size; i++)
	LOOP(writes(i, bytes(counts, 256 * 4)) keeps(i <= size) lessens(size - i))
	{
		const uint32_t a = plane[i];
		/* Most are opaque or invisible, like their neighbours. */
		if (i + 16 <= size && (!a || a == 255) && wasm_i8x16_all_true(wasm_i8x16_eq(wasm_v128_load(plane + i), wasm_i8x16_splat(a)))) {
			counts[a] += 16;
			i += 15;
			continue;
		}
		counts[a]++;
	}
}

/* Is alpha mostly gentle slopes, as in soft shadows, and not edges? The writer describes slopes by their steps, and these are all alike. If some
 * pixels moved, such a file would be larger. */
static int
is_sloping(const uint8_t *plane, int w, int h)
PROMISE(needs(w >= 1 && w <= 8192 && h >= 1 && h <= 8192 && PRODUCT(h, w) <= 1 << 26 && object(plane, PRODUCT(h, w))) writes())
{
	uint32_t gentle = 0, steep = 0;
	(void) product(h, w);
	for (int y = 1; y < h; y++)
	LOOP(writes(y, gentle, steep) keeps(y >= 1 && y <= h) lessens(h - y))
	{
		inside(y - 1, 1, h, w);
		inside(y, 1, h, w);
		const uint8_t *const row = plane + line_start(y, h, w), *const above = row - w;
		for (int x = 1; x + 16 <= w; x += 16)
		LOOP(writes(x, gentle, steep) keeps(x >= 1 && x <= w) lessens(w - x))
		{
			const vec a = wasm_v128_load(row + x), l = wasm_v128_load(row + x - 1), u = wasm_v128_load(above + x);
			const vec ends = wasm_v128_or(wasm_i8x16_eq(a, wasm_i8x16_splat(0)), wasm_i8x16_eq(a, wasm_i8x16_splat(-1)));
			if (wasm_i8x16_all_true(ends))
				continue;
			const vec step = wasm_u8x16_max(wasm_v128_or(wasm_u8x16_sub_sat(a, l), wasm_u8x16_sub_sat(l, a)), wasm_v128_or(wasm_u8x16_sub_sat(a, u), wasm_u8x16_sub_sat(u, a)));
			const unsigned far = wasm_i8x16_bitmask(wasm_v128_andnot(wasm_u8x16_gt(step, wasm_i8x16_splat(ALPHA_FAR)), ends));
			const unsigned any = wasm_i8x16_bitmask(wasm_v128_andnot(wasm_i8x16_ne(step, wasm_i8x16_splat(0)), ends));
			steep += __builtin_popcount(far);
			gentle += __builtin_popcount(any & ~far);
		}
	}
	return gentle > SLOPING * (gentle + steep);
}

/* Give each rare alpha the nearest one that stays: the more pixels one has, the sooner it may. Returns how many pixels would change. */
static uint32_t
merge_alphas(const uint32_t *counts, int farthest, uint8_t *to)
PROMISE(needs(object(counts, 256 * 4) && object(to, 256) && farthest >= 1 && farthest <= ALPHA_FAR) writes(bytes(to, 256)))
{
	enum { WAITS, STAYS, MOVES };
	uint8_t state[256] = { 0 };
	uint32_t pixels = 0;
	for (int i = 0; i < 256; i++)
	LOOP(writes(i, bytes(to, 256)) keeps(i >= 0 && i <= 256) lessens(256 - i))
		to[i] = i;
	for (int left = 254; left; left--)
	LOOP(writes(left, pixels, whole(state), bytes(to, 256)) keeps(left >= 0 && left <= 254) lessens(left))
	{
		int a = 0;
		uint32_t most = 0;
		for (int i = 1; i < 255; i++)
		LOOP(writes(i, a, most) keeps(i >= 1 && i <= 255 && a >= 0 && a < 255) lessens(255 - i))
			if (counts[i] > most && state[i] == WAITS) {
				most = counts[i];
				a = i;
			}
		if (!a)
			break;
		state[a] = STAYS;
		for (int far = 1; most <= COMMON && far <= farthest && state[a] == STAYS; far++)
		LOOP(writes(far, whole(state), bytes(to, 256)) keeps(far >= 1 && far <= farthest + 1) lessens(farthest + 1 - far))
		{
			const int other = a > far && state[a - far] == STAYS ? a - far : a + far < 255 && state[a + far] == STAYS ? a + far : a;
			if (other != a) {
				state[a] = MOVES;
				to[a] = other;
			}
		}
		pixels += state[a] == MOVES ? most : 0;
	}
	return pixels;
}

/* Is any of up to 8 alphas neither 0 nor 255? All bits of these two are the same. */
static int
any_mixed(const uint8_t *alphas, int n)
PROMISE(needs(n >= 1 && n <= 8 && object(alphas, n)) writes())
{
	uint64_t all = 0;
	if (n == 8)
		memcpy(&all, alphas, 8);
	else
		memcpy(&all, alphas, n);
	return ((all ^ all >> 1) & 0x7f7f7f7f7f7f7f7f) != 0;
}

/* Move the alpha of a square by up to `far` levels where it is at an edge, and say what one sees of that. The square begins in column `left`,
 * and its alpha is still the one of the pixels. */
static Square
move_alphas(const uint32_t *pixels, int w, int h, int top, int left, const uint8_t *to, int far, uint8_t *plane)
PROMISE(
	needs(w >= 1 && w <= 8192 && h >= 1 && h <= 8192 && PRODUCT(h, w) <= 1 << 26 && object(pixels, 4 * PRODUCT(h, w)) && object(plane, PRODUCT(h, w)))
	needs(top >= 0 && top < h && left >= 0 && left < w && object(to, 256))
	writes(whole(plane))
)
{
	const uint32_t size = product(h, w);
	Square square = { 0 };
	for (int y = top; y < h && y < top + 8; y++)
	LOOP(writes(y, square, whole(plane)) keeps(y >= top && y <= h && y <= top + 8) lessens(h - y))
	{
		if (y)
			inside(y - 1, 1, h, w);
		inside(y, 1, h, w);
		const uint32_t at = line_start(y, h, w);
		if (!any_mixed(plane + at + left, w - left < 8 ? w - left : 8))
			continue;
		for (int x = left, edges = 0; x < w && x < left + 8; x++)
		LOOP(writes(x, edges, square, whole(plane)) keeps(x >= left && x <= w && x <= left + 8) lessens(w - x))
		{
			const uint32_t color = pixels[at + x], alpha = to[color >> 24];
			const int by = (int) alpha - (int) (color >> 24);
			if (!(x & 3))
				edges = -1;
			if (!by || by > far || -by > far)
				continue;
			if (edges < 0)
				edges = edges_at(pixels, size, at, y ? w : 0, y + 1 < h ? w : 0, w, x & ~3);
			if (!(edges >> (x & 3) & 1))
				continue;
			const vec change = wasm_i32x4_sub(sums_of((color & 0xffffff) | alpha << 24), sums_of(color));
			square.drift = wasm_i32x4_add(square.drift, change);
			square.power += square_of(change);
			square.moved++;
			plane[at + x] = alpha;
		}
	}
	return square;
}

/* Give a square the alpha of its pixels again. */
static void
restore_alphas(const uint32_t *pixels, int w, int h, int top, int left, uint8_t *plane)
PROMISE(
	needs(w >= 1 && w <= 8192 && h >= 1 && h <= 8192 && PRODUCT(h, w) <= 1 << 26 && object(pixels, 4 * PRODUCT(h, w)) && object(plane, PRODUCT(h, w)))
	needs(top >= 0 && top < h && left >= 0 && left < w)
	writes(whole(plane))
)
{
	(void) product(h, w);
	for (int y = top; y < h && y < top + 8; y++)
	LOOP(writes(y, whole(plane)) keeps(y >= top && y <= h && y <= top + 8) lessens(h - y))
	{
		inside(y, 1, h, w);
		const uint32_t at = line_start(y, h, w);
		for (int x = left; x < w && x < left + 8; x++)
		LOOP(writes(x, whole(plane)) keeps(x >= left && x <= w && x <= left + 8) lessens(w - x))
			plane[at + x] = pixels[at + x] >> 24;
	}
}

/* Proof: z3 */
uint32_t
simplify_alpha(Image *img, const Settings *config, uint8_t *plane)
{
	const int w = img->width, h = img->height, wide = !!config->look, farthest = wide ? ALPHA_FAR : FAR;
	uint32_t *const pixels = (uint32_t *) img->frame;
	exchanged(w, h);
	const uint32_t size = product(h, w);
	uint32_t counts[256];
	uint8_t to[256];
	count_alphas(plane, size, counts);
	if (config->quality == 100 || is_sloping(plane, w, h) || merge_alphas(counts, farthest, to) < size / FEW_ALPHAS + 1)
		return 0;
	/* Nobody sees the colors of transparent pixels, so they don't make an edge. Resizing removes them. */
	if (!img->resized) {
		WIDE_LOOP
		for (uint32_t i = 0; i < size; i++)
		COUNTS(i, size, whole(pixels))
			pixels[i] = pixels[i] >> 24 ? pixels[i] : 0;
	}
	double seen = 0;
	for (int i = 1; i < 256; i++)
	LOOP(writes(i, seen) keeps(i >= 1 && i <= 256) lessens(256 - i))
		seen += counts[i] * (double) (i * i);
	int64_t left = most_seen(seen, config->quality);
	uint32_t changed = 0;
	for (int y = 0; y < h; y += 8)
	LOOP(writes(y, changed, left, whole(plane)) keeps(y >= 0 && y <= h + 7) lessens(h + 7 - y))
		for (int x = 0; x < w; x += 8)
		LOOP(writes(x, changed, left, whole(plane)) keeps(x >= 0 && x <= w + 7) lessens(w + 7 - x))
		{
			const int across = w - x < 8 ? w - x : 8, rows = h - y < 8 ? h - y : 8;
			const uint32_t most = most_power(config->quality, across * rows, wide);
			for (int far = farthest; far >= FAR; far -= ALPHA_FAR - FAR)
			LOOP(writes(far, changed, left, whole(plane)) keeps(far >= FAR - (ALPHA_FAR - FAR) && far <= ALPHA_FAR) lessens(far))
			{
				const Square square = move_alphas(pixels, w, h, y, x, to, far, plane);
				if (!square.power)
					break;
				if (may_change(&square, most, wide, &left)) {
					changed += square.moved;
					break;
				}
				restore_alphas(pixels, w, h, y, x, plane);
			}
		}
	return changed;
}
