/* Most colors of a drawing or a screenshot are at its edges, where two areas mix. Nobody sees whether such a pixel is a
 * few levels off, but a lossless file without most of these colors is much smaller. */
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
	CALM_FAR = 2,                /* the same for one that is also anywhere else, such as in a gradient */
	COMMON = 256,                /* a color with more pixels stays */
	DRIFT = 1,                   /* levels that the mean of 8 x 8 pixels may change. Below Q100, a lossy file may change it by 1.5. */
	POWER = 500,                 /* the largest sum of the squares of all changes in 8 x 8 pixels, for edges with many colors */
	CELLS = 4096
};

typedef struct {
	uint32_t color, to;
	uint32_t count;              /* pixels */
	uint16_t next[2];            /* in the lists of its cells, or first of its count, plus 1 */
	uint8_t calm;                /* Has it a pixel that isn't at an edge? */
	uint8_t square;              /* of the largest change of a channel, as one sees it */
} Shade;

typedef struct {
	Shade shades[MOST_SHADES];
	vec sums[MOST_SHADES];       /* what the color shows in front of black, in 1/255 */
	uint16_t places[PLACES];     /* shades by their color, plus 1 */
	uint16_t cells[2][CELLS];    /* those that stay, by what they show in front of black: large cells and small ones */
	uint16_t counts[COMMON + 1]; /* the others by their number of pixels */
	int count;
} Shades;

/* The place of this color, or of nothing if it's new */
INLINE unsigned
place_of(const Shades *s, uint32_t color)
{
	unsigned at = (color * 2654435761u) >> 18;
	while (s->places[at] && s->shades[s->places[at] - 1].color != color)
		at = (at + 1) % PLACES;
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

/* Count n pixels of one color. Returns its shade, or NULL if there are too many. */
static Shade *
count_color(Shades *s, uint32_t color)
{
	const unsigned at = place_of(s, color);
	if (!s->places[at]) {
		if (s->count == MOST_SHADES)
			return NULL;
		s->shades[s->count] = (Shade) { .color = color, .to = color };
		s->places[at] = ++s->count;
	}
	return &s->shades[s->places[at] - 1];
}

/* Returns 0 if there are too many colors. */
static int
count_row(Shades *s, const uint32_t *row, const uint32_t *above, const uint32_t *below, int w)
{
	Shade *last = NULL;
	for (int x = 0; x < w; x += 4) {
		uint32_t c[4], l[4], r[4], u[4], d[4];
		int edges;
		const int n = w - x < 4 ? w - x : 4;
		if (x && x + 5 <= w)
			edges = edges_of(wasm_v128_load(row + x), wasm_v128_load(row + x - 1), wasm_v128_load(row + x + 1), wasm_v128_load(above + x), wasm_v128_load(below + x));
		else {
			for (int k = 0; k < 4; k++) {
				const int at = x + k < w ? x + k : w - 1;
				c[k] = row[at];
				l[k] = row[at ? at - 1 : 0];
				r[k] = row[at + 1 < w ? at + 1 : at];
				u[k] = above[at];
				d[k] = below[at];
			}
			edges = edges_of(wasm_v128_load(c), wasm_v128_load(l), wasm_v128_load(r), wasm_v128_load(u), wasm_v128_load(d));
		}
		if (last && n == 4 && !wasm_v128_any_true(wasm_v128_xor(wasm_v128_load(row + x), wasm_i32x4_splat((int) last->color)))) {
			last->count += 4;
			last->calm |= edges != 15;
			continue;
		}
		for (int k = 0; k < n; k++) {
			if (!last || last->color != row[x + k])
				last = count_color(s, row[x + k]);
			if (!last)
				return 0;
			last->count++;
			last->calm |= !(edges >> k & 1);
		}
	}
	return 1;
}

static vec
sums_of(uint32_t c)
{
	const int a = c >> 24;
	return wasm_i32x4_make((int) (c & 255) * a, (int) (c >> 8 & 255) * a, (int) (c >> 16 & 255) * a, 0);
}

/* The cell for these three numbers. Colors of other cells may be there, too. */
INLINE unsigned
cell_of(int calm, unsigned blue, unsigned green, unsigned red)
{
	return calm ? ((blue | green << 6 | red << 12) * 2654435761u) >> 20 : (blue & 15) | (green & 15) << 4 | (red & 15) << 8;
}

/* The logarithm of the side of a cell: more than twice the limit, so that near colors are in two cells for each channel */
INLINE int
side_of(int calm)
{
	return calm ? 10 : 12;
}

static void
keep_shade(Shades *s, int i)
{
	for (int calm = 0; calm < 2; calm++) {
		const vec at = wasm_u32x4_shr(s->sums[i], side_of(calm));
		uint16_t *const cell = &s->cells[calm][cell_of(calm, wasm_i32x4_extract_lane(at, 0), wasm_i32x4_extract_lane(at, 1), wasm_i32x4_extract_lane(at, 2))];
		s->shades[i].next[calm] = *cell;
		*cell = i + 1;
	}
}

/* The color that is nearest to this one, or itself. Returns how far it is, in 1/255 levels. */
static int
nearest(const Shades *s, int i, int calm, uint32_t *to)
{
	_Static_assert(255 * 2 * CALM_FAR < 1 << 10 && 255 * 2 * FAR < 1 << 12, "cells are large enough");
	const vec sums = s->sums[i], place = wasm_u32x4_shr(sums, side_of(calm) - 1);
	/* The other cell of each channel is on the side where the color is nearer to the border. */
	const vec one = wasm_i32x4_splat(1), here = wasm_u32x4_shr(place, 1), other = wasm_i32x4_add(here, wasm_i32x4_sub(wasm_i32x4_shl(wasm_v128_and(place, one), 1), one));
	const unsigned blue[2] = { wasm_i32x4_extract_lane(here, 0), wasm_i32x4_extract_lane(other, 0) }, green[2] = { wasm_i32x4_extract_lane(here, 1), wasm_i32x4_extract_lane(other, 1) },
		red[2] = { wasm_i32x4_extract_lane(here, 2), wasm_i32x4_extract_lane(other, 2) };
	const uint32_t color = s->shades[i].color;
	int best = 255 * (calm ? CALM_FAR : FAR) + 1;
	*to = color;
	for (int n = 0; n < 8; n++)
		for (int k = s->cells[calm][cell_of(calm, blue[n & 1], green[n >> 1 & 1], red[n >> 2])]; k; k = s->shades[k - 1].next[calm]) {
			/* With the same opacity, the differences are the same in front of black and of white. */
			const vec most = wasm_i32x4_abs(wasm_i32x4_sub(sums, s->sums[k - 1]));
			if (wasm_v128_any_true(wasm_i32x4_ge(most, wasm_i32x4_splat(best))) || (s->shades[k - 1].color ^ color) >> 24)
				continue;
			const vec half = wasm_i32x4_max(most, wasm_i32x4_shuffle(most, most, 2, 3, 0, 1));
			best = wasm_i32x4_extract_lane(wasm_i32x4_max(half, wasm_i32x4_shuffle(half, half, 1, 0, 3, 2)), 0);
			*to = s->shades[k - 1].color;
		}
	return best;
}

/* The more pixels a color has, the sooner it may stay. For the others, the sums become what changes. Returns how many
 * these are. */
static int
merge_shades(Shades *s)
{
	for (int i = s->count - 1; i >= 0; i--) {
		Shade *const shade = &s->shades[i];
		s->sums[i] = sums_of(shade->color);
		if (!(shade->color >> 24) || shade->count > COMMON)
			keep_shade(s, i);
		else {
			shade->next[0] = s->counts[shade->count];
			s->counts[shade->count] = i + 1;
		}
	}
	int merged = 0;
	for (int n = COMMON; n; n--)
		for (int k = s->counts[n], next; k; k = next) {
			Shade *const shade = &s->shades[k - 1];
			next = shade->next[0];
			const int far = (nearest(s, k - 1, shade->calm, &shade->to) + 127) / 255;
			shade->square = far * far;
			if (shade->to == shade->color)
				keep_shade(s, k - 1);
			else {
				s->sums[k - 1] = wasm_i32x4_sub(sums_of(shade->to), s->sums[k - 1]);
				merged++;
			}
		}
	return merged;
}

/* Is the mean of these changes in a square more than a level? */
INLINE int
drifts(vec changes)
{
	return wasm_v128_any_true(wasm_i32x4_gt(wasm_i32x4_abs(changes), wasm_i32x4_splat(DRIFT * 255 * 64)));
}

/* Change the pixels in some rows of squares of 8 x 8, except for squares that would become lighter or darker, or get
 * another tint, or would change in too many places. Their pixels come back from `old`. Returns whether any pixel may be different. */
static int
change_rows(const Shades *s, uint32_t *pixels, int w, int rows, uint32_t *old, vec *drift, uint32_t *power)
{
	const int across = (w + 7) >> 3;
	int changed = 0;
	memcpy(old, pixels, 4 * (size_t) w * rows);
	memset(drift, 0, across * sizeof(vec));
	memset(power, 0, across * sizeof(uint32_t));
	uint32_t last = pixels[0];
	const Shade *shade = &s->shades[s->places[place_of(s, last)] - 1];
	for (int y = 0; y < rows; y++) {
		uint32_t *const row = pixels + y * w;
		for (int x = 0; x < w; x++) {
			if (row[x] != last) {
				last = row[x];
				shade = &s->shades[s->places[place_of(s, last)] - 1];
			}
			if (shade->to != last) {
				row[x] = shade->to;
				drift[x >> 3] = wasm_i32x4_add(drift[x >> 3], s->sums[shade - s->shades]);
				power[x >> 3] += shade->square;
				changed = 1;
			}
		}
	}
	for (int i = 0; changed && i < across; i++)
		for (int y = 0; (power[i] > POWER || drifts(drift[i])) && y < rows; y++)
			memcpy(pixels + y * w + 8 * i, old + y * w + 8 * i, 4 * (w - 8 * i < 8 ? w - 8 * i : 8));
	return changed;
}

int
simplify_colors(uint32_t *pixels, int w, int h)
{
	Shades *const s = try_calloc(1, planned_first(sizeof(Shades)));
	int few = s != NULL, changed = 0;
	for (int y = 0; few && y < h; y++) {
		const uint32_t *const row = pixels + line_start(y, h, w);
		few = count_row(s, row, y ? row - w : row, y + 1 < h ? row + w : row, w);
	}
	if (few && merge_shades(s)) {
		/* A sum of vectors and one of squares for each square, and eight rows of pixels */
		const int across = (w + 7) >> 3;
		vec *const drift = try_malloc(planned_first(across * (sizeof(vec) + sizeof(uint32_t)) + 8 * 4 * (size_t) w));
		uint32_t *const power = (uint32_t *) (drift + across);
		for (int y = 0; drift && y < h; y += 8)
			changed |= change_rows(s, pixels + line_start(y, h, w), w, h - y < 8 ? h - y : 8, power + across, drift, power);
		free(drift);
	}
	free(s);
	return changed;
}
