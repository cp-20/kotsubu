/* The search for the smallest files: blocks of all shapes, each of them coded in many ways
 *
 * Squares of 32 x 32 pixels are coded as one block, as two halves, as four squares and in other parts, and the squares inside of them again. The bits and
 * errors of all ways are compared, and the best one stays. Estimates only choose which predictions are really coded. This is included by encoder.c. */
#pragma once
#include "encoder-shapes.h"

enum {
	/* Pixels from one row to the next one. There is room for those above the next superblock, and for writing whole vectors. */
	WIDE_PITCH = 16 + 2 * SIDE + 16,
	WIDE_CORNER = WIDE_PITCH + 16,
	MOST_TRIED = 24,             /* predictions of a block, or twice those of its colors */
	/* A level takes up to 31 words, and a transform about 20 more. There is room for the best way of 32 x 32 pixels in three planes and for another one,
	 * and for both of a quarter and of a quarter of that. */
	SEARCH_WORDS = 288 << 10,
	KEPT_CHANGES = 4,            /* quantizers of superblocks that stay ready */
	LEAST_OF_LEVEL = 3 * 8,      /* No transform with levels costs less. */
	SMOOTH_DOWN = 10, SMOOTH_ACROSS = 11,
};

/* How a square is divided, by the numbers in a file */
enum Division { UNDIVIDED, TWO_ROWS, TWO_COLUMNS, QUARTERS, QUARTERS_FIRST, QUARTERS_LAST, QUARTERS_LEFT, QUARTERS_RIGHT, FOUR_ROWS, FOUR_COLUMNS, DIVISIONS };

/* What the next blocks need to know about one, for each 4 pixels */
typedef struct {
	uint8_t skip, mode, side, palette;
} Near;

/* A square before one of its ways, or after the best one */
typedef struct {
	Near above[AREA / 4], left[AREA / 4];
	uint8_t sums_above[PLANES][AREA / 4], sums_left[PLANES][AREA / 4];
	KnownColors known_above[2][AREA / 4], known_left[2][AREA / 4];
	uint8_t pixels[PLANES][AREA * AREA];
	int before;
} Moment;

/* A prediction: a mode, turned by some steps. A flat one can have a palette: `paint` is its number in the list of a Finder and 1. */
typedef struct {
	int mode, steps, angle, paint;
	int price, rough, about;     /* of its name, and of all that it leaves: roughly by the sizes of the differences, and by their waves */
	int place;                   /* of the differences in a Finder */
} Course;

/* The waves of a block in one plane */
typedef struct {
	int end;
	uint8_t kind;
	int16_t levels[MOST_WAVES] __attribute__((aligned(16)));
} Waves;

/* A block that is coded */
typedef struct {
	int lw, lh, has_colors;
	Course luma, colors;
	int factors[2];
	Waves *waves[PLANES];
} Part;

/* A palette of a block. See encoder-paints.h. */
enum {
	MOST_DIFFERENT = 48,         /* values of the brightness of a block that gets a palette */
	MOST_PAIRS = 16,             /* pairs of colors */
	PLACE_PITCH = 16 + AREA,
	PLACE_CORNER = PLACE_PITCH + 16,
	WORDS_OF_LIST = 192,
	PAINTS = 3,                  /* palettes that are tried for a block */
};

typedef struct {
	int count, x, y;             /* colors, and where the block is in its superblock and plane */
	int price;                   /* of all words, in 1 / 8 bits */
	uint8_t colors[2][MOST_COLORS];
	uint8_t places[(AREA + 1) * PLACE_PITCH + 16] __attribute__((aligned(16))); /* the number of the color of each pixel, with room for those before it */
	uint32_t *end_of_list, *end_of_map;
	uint32_t list[WORDS_OF_LIST + 3], map[AREA * AREA + 16 + 3];
} Paint;

typedef struct Finder {
	uint8_t pixels[PLANES][(SIDE + 1) * WIDE_PITCH + 16] __attribute__((aligned(16)));
	/* For each 4 pixels of a plane, with those above and on the left: whether decoders have them already */
	uint8_t finished[PLANES][SIDE / 4 + 2][2 * SIDE / 4 + 2];
	Near above[AV1_SIDE / 4 + 8], left[SIDE / 4 + 8];
	KnownColors known_above[2][AV1_SIDE / 4 + 8], known_left[2][SIDE / 4 + 8]; /* of the brightness and of the colors */
	Steps steps[KEPT_CHANGES][QUANTIZERS][SHAPES];
	int change_of[KEPT_CHANGES]; /* the change that these steps are for, */
	uint16_t ready[KEPT_CHANGES][QUANTIZERS]; /* and a bit for each shape that has them */
	/* What squares with sides of 4, 8, 16 and 32 found: the best predictions. Modes are 255 if nothing is known. */
	Course found[4][256][2];
	Slope slopes[SIDE / 8][SIDE / 8];
	uint8_t edge[PLANES];        /* the first pixel of the picture, which is the color at its edge if there is only one */
	float weight;                /* of errors in the current block */
	int cost;                    /* of the last square */
	int alone;                   /* what it costs as one block */
	int about;                   /* The estimate for the best prediction of the last block */
	int divided;                 /* and whether it has more than one block */
	Tariff tariffs[SHAPES][2][2];
	Part now;
	Waves *tried, waves[PLANES + 1];
	int16_t rests[MOST_TRIED][LONGEST * LONGEST] __attribute__((aligned(16))); /* what the predictions of a block leave */
	Paint paints[PAINTS + 1];    /* of the last block: of its brightness, and one of its colors */
	uint32_t words[SEARCH_WORDS];
} Finder;

INLINE const Care *
care_of(const Av1 *a)
{
	return a->drawn ? &care_of_drawings : &care_of_photos;
}

INLINE uint8_t *
pixels_of(Av1 *a, int plane, int x, int y)
{
	return a->search->pixels[plane] + WIDE_CORNER + y * WIDE_PITCH + x;
}

INLINE const uint8_t *
original_at(const Av1 *a, int plane, int x, int y)
{
	return a->scene.pixels[plane] + CORNER + y * PITCH + x;
}

INLINE int
halved_in(const Av1 *a, int plane)
{
	return plane ? a->scene.halved : 0;
}

/* w is 4, 8, 16 or 32. */
INLINE void
copy_rows(uint8_t *to, int to_pitch, const uint8_t *from, int from_pitch, int w, int h)
{
	for (; h > 0; h--, to += to_pitch, from += from_pitch)
		w == 4 ? memcpy(to, from, 4) : w == 8 ? memcpy(to, from, 8) : w == 16 ? memcpy(to, from, 16) : memcpy(to, from, 32);
}

/* Where the colors of a block start that is at x or y. Small blocks share them if they are halved. */
INLINE int
place_of_colors(int x, int halved)
{
	return halved ? x / 8 * 4 : x;
}

STEP const Steps *
steps_for(Av1 *a, int which, int lw, int lh)
{
	Finder *const s = a->search;
	const int i = (a->change + MOST_LESS) % KEPT_CHANGES, shape = SHAPE(lw, lh);
	Steps *const q = &s->steps[i][which][shape];
	if (s->change_of[i] != a->change) {
		s->change_of[i] = a->change;
		memset(s->ready[i], 0, sizeof(s->ready[i]));
	}
	if (!(s->ready[i][which] >> shape & 1)) {
		s->ready[i][which] |= 1 << shape;
		const int index = a->quantizer + a->change * STEP_OF_INDEX;
		if (which == OF_COLORS)
			prepare_steps_of(q, in_range(index + a->weights.first), in_range(index + a->weights.others), a->weights.colors, 1, lw, lh);
		else
			prepare_steps_of(q, index, index, which == OF_LUMA ? a->weights.luma : 0, 0, lw, lh);
	}
	return q;
}

INLINE void
set_finished(Av1 *a, int plane, int x, int y, int w, int h, int value)
{
	for (int i = 0; i < h / 4; i++)
		memset(a->search->finished[plane][y / 4 + 1 + i] + x / 4 + 1, value, w / 4);
}

/* ---- The edge of a picture with one color, see code_edge_again() ---- */

/* The sides of a part of a plane that are at the edge of the picture: 1 for the upper one, 2, 4 and 8 for the left, right and lower one */
INLINE int
sides_at_edge(const Av1 *a, int plane, int x, int y, int w, int h)
{
	const int halved = halved_in(a, plane), left = ((a->x >> halved) + x), top = ((a->y >> halved) + y);
	return !top | !left << 1 | (left + w > (a->settings.width - 1 - within_end(a->settings.width)) >> halved) << 2 | (top + h > (a->settings.height - 1 - within_end(a->settings.height)) >> halved) << 3;
}

/* The color at the edge of the picture if it's the only one there and this part is near it, or -1 */
INLINE int
color_of_edge(const Av1 *a, int plane, int x, int y, int w, int h)
{
	return a->framed && sides_at_edge(a, plane, x, y, w, h) ? a->search->edge[plane] : -1;
}

/* How much a pixel counts that is so far from the last one in its row or column, if that is at the edge: 4, 1 or 0. `within` is that of within_end(). */
INLINE int
weight_near_end(int apart, int within, int deep)
{
	return apart < (within ? within : deep) ? 4 : apart < within + deep;
}

/* What it costs that pixels near the edge of the picture don't have its color any longer. They count as far as the smallest usual blocks reach, because
 * the next blocks at the edge go on from them. White and black are always possible, other colors only about. */
STEP int
price_of_stains(const Av1 *a, int plane, int x, int y, int w, int h)
{
	const int edge = color_of_edge(a, plane, x, y, w, h);
	const uint8_t *now = pixels_of((Av1 *) a, plane, x, y), *source = original_at(a, plane, x, y);
	if (edge < 0)
		return 0;
	const int sides = sides_at_edge(a, plane, x, y, w, h), halved = halved_in(a, plane), deep = 8 >> halved;
	const int right = ((a->settings.width - 1 - a->x) >> halved) - x, bottom = ((a->settings.height - 1 - a->y) >> halved) - y;
	const int within_right = (within_end(a->settings.width) + halved) >> halved, within_bottom = (within_end(a->settings.height) + halved) >> halved;
	int count = 0;
	for (int v = 0; v < h && v <= bottom; v++, now += WIDE_PITCH, source += PITCH) {
		const int row = sides & 1 && v < deep ? 4 : sides & 8 ? weight_near_end(bottom - v, within_bottom, deep) : 0;
#pragma clang loop unroll(disable)
		for (int u = 0; u < w && u <= right; u++) {
			const int apart = abs(now[u] - edge), column = sides & 2 && u < deep ? 4 : sides & 4 ? weight_near_end(right - u, within_right, deep) : 0, weight = most_of(row, column);
			if (source[u] == edge && apart)
				count += weight * (a->framed == EXACT ? weight * weight : apart - 1);
		}
	}
	return count * (PRICE_OF_STAIN / 16) << 2 * halved;
}

#include "encoder-paints.h"

/* Predict a part of a block at x, y of a plane. */
STEP void
predict_part(Av1 *a, int plane, int x, int y, int lw, int lh, const Course *c)
{
	Finder *const s = a->search;
	const int halved = halved_in(a, plane), w = 1 << lw, h = 1 << lh;
	if (c->paint) {
		show_paint(&s->paints[c->paint - 1], plane == RED, pixels_of(a, plane, x, y), x, y, w, h);
		return;
	}
	const int has_above = (a->y >> halved) + y > 0, has_left = ((a->x - a->first) >> halved) + x > 0;
	const int right = s->finished[plane][y / 4][(x + w) / 4 + 1], below = s->finished[plane][(y + h) / 4 + 1][x / 4];
	const Origin o = { .mode = c->mode, .angle = c->angle, 
		.known_above = has_above ? at_most(((a->width - a->x) >> halved) - x, w << right) : 0,
		.known_left = has_left ? at_most(((a->height - a->y) >> halved) - y, h << below) : 0 };
	guess(pixels_of(a, plane, x, y), WIDE_PITCH, lw, lh, &o);
}

/* What is left of a part after its prediction */
STEP void
rest_of(const Av1 *a, int plane, int x, int y, int lw, int lh, int16_t *rest)
{
	const uint8_t *from = original_at(a, plane, x, y), *now = pixels_of((Av1 *) a, plane, x, y);
	const int w = 1 << lw, h = 1 << lh;
	const vec zero = wasm_i16x8_const_splat(0);
	for (int i = 0; i < h; i++, from += PITCH, now += WIDE_PITCH, rest += LONGEST) {
		if (w < 8) {
			wasm_v128_store(rest, wasm_i16x8_sub(wasm_u16x8_extend_low_u8x16(wasm_v128_load32_zero(from)), wasm_u16x8_extend_low_u8x16(wasm_v128_load32_zero(now))));
			continue;
		}
		if (w < 16) {
			wasm_v128_store(rest, wasm_i16x8_sub(load_low16(from), load_low16(now)));
			continue;
		}
#pragma clang loop unroll(disable)
		for (int k = 0; k < w; k += 16) {
			const vec a = wasm_v128_load(from + k), b = wasm_v128_load(now + k);
			wasm_v128_store(rest + k, wasm_i16x8_sub(wasm_i8x16_shuffle(a, zero, 0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23), wasm_i8x16_shuffle(b, zero, 0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23)));
			wasm_v128_store(rest + k + 8, wasm_i16x8_sub(wasm_i8x16_shuffle(a, zero, 8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31), wasm_i8x16_shuffle(b, zero, 8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31)));
		}
	}
}

/* And back: the prediction that leaves this */
STEP void
predict_again(Av1 *a, int plane, int x, int y, int lw, int lh, const int16_t *rest)
{
	const uint8_t *from = original_at(a, plane, x, y);
	uint8_t *now = pixels_of(a, plane, x, y);
	for (int i = 0; i < 1 << lh; i++, from += PITCH, now += WIDE_PITCH, rest += LONGEST) {
		const vec first = wasm_i16x8_sub(load_low16(from), wasm_v128_load(rest));
		if (lw == 2)
			wasm_v128_store32_lane(now, wasm_u8x16_narrow_i16x8(first, first), 0);
		else if (lw == 3)
			wasm_v128_store64_lane(now, wasm_u8x16_narrow_i16x8(first, first), 0);
		else
			for (int k = 0; k < 1 << lw; k += 16)
				wasm_v128_store(now + k, wasm_u8x16_narrow_i16x8(wasm_i16x8_sub(load_low16(from + k), wasm_v128_load(rest + k)), wasm_i16x8_sub(load_low16(from + k + 8), wasm_v128_load(rest + k + 8))));
	}
}

INLINE float
sum_of_floats(vec x)
{
	return wasm_f32x4_extract_lane(x, 0) + wasm_f32x4_extract_lane(x, 1) + wasm_f32x4_extract_lane(x, 2) + wasm_f32x4_extract_lane(x, 3);
}

/* What the errors of an area of a plane are worth: the waves of each 8 x 8 pixels, or 4 x 4 if it has a side like that */
STEP int
price_of_part(const Av1 *a, int plane, int x, int y, int w, int h)
{
	const uint8_t *const from = original_at(a, plane, x, y), *const now = pixels_of((Av1 *) a, plane, x, y);
	const int large = w > 4 && h > 4, side = large ? 8 : 4;
	const vec *const factors = a->scene.quantizers[plane > 0][large].cost;
	vec sum = wasm_f32x4_const_splat(0);
	for (int v = 0; v < h; v += side)
		for (int u = 0; u < w; u += side) {
			vec rows[8], waves[8];
			for (int i = 0; i < side; i++)
				rows[i] = wasm_i16x8_sub(load_low16(now + (v + i) * WIDE_PITCH + u), load_low16(from + (v + i) * PITCH + u));
			if (large)
				waves_of_rows8(rows, waves);
			else
				waves_of_rows4(rows[0], rows[1], rows[2], rows[3], waves);
			for (int i = 0; i < (large ? 8 : 2); i++) {
				const vec error = wasm_i16x8_q15mulr_sat(waves[i], factors[i]);
				sum = wasm_f32x4_add(sum, wasm_f32x4_convert_i32x4(wasm_i32x4_dot_i16x8(error, error)));
			}
		}
	return (int) __builtin_fminf(sum_of_floats(sum) * (PRICE_OF_ERROR(8) / 64.0f), 1 << 26);
}

/* ---- Transforms ---- */

/* The kinds of transforms that a shape can have, and their numbers in a file */
static const uint8_t numbers_for_large[TRANSFORMS] = { [COSINES] = 1, [SINES] = 2, [SINE_DOWN] = 3, [SINE_ACROSS] = 4, [PLAIN] = 0 };

INLINE int
kinds_for(int lw, int lh)
{
	return lw > 4 || lh > 4 ? 1 : lw == 4 && lh == 4 ? PLAIN + 1 : TRANSFORMS;
}

/* The word for the kind of a transform. `mode` is that of the block. */
INLINE uint32_t
word_of_kind(enum Transform kind, int lw, int lh, int mode)
{
	if (lw == 4 && lh == 4)
		return nth(WORD(AT_TYPE16 + 26 + mode, 5), numbers_for_large[kind]);
	return nth(WORD(AT_TYPE + 13 * (at_most(lw, lh) - 2) + mode, 7), numbers_of_transforms[kind]);
}

/* And what it costs */
INLINE int
name_of_kind(const Av1 *a, enum Transform kind, int lw, int lh, int mode)
{
	return lw == 4 && lh == 4 ? price_in(a->tables, AT_TYPE16 + 26 + mode, numbers_for_large[kind], 5) :
		price_in(a->tables, AT_TYPE + 13 * (at_most(lw, lh) - 2) + mode, numbers_of_transforms[kind], 7);
}

/* The sums of the levels above a transform and on its left, and what they say about it */
typedef struct {
	uint8_t *above, *left;
	int zero, signs;
} Sides;

STEP Sides
sides_of(Av1 *a, int plane, int x, int y, int lw, int lh)
{
	Sides s = { .above = a->sums_above[plane] + ((a->x >> halved_in(a, plane)) + x) / 4, .left = a->sums_left[plane] + y / 4 };
	int up = 0, before = 0, sum = 0;
	for (int i = 0; i < 1 << (lw - 2); i++) {
		up = most_of(up, s.above[i] & 63);
		sum += (s.above[i] >> 7) - (s.above[i] >> 6 & 1);
	}
	for (int i = 0; i < 1 << (lh - 2); i++) {
		before = most_of(before, s.left[i] & 63);
		sum += (s.left[i] >> 7) - (s.left[i] >> 6 & 1);
	}
	s.signs = sum < 0 ? 1 : sum > 0 ? 2 : 0;
	s.zero = plane ? 7 + !!up + !!before : 0;
	return s;
}

INLINE void
set_sides(const Sides *s, int lw, int lh, int sum)
{
	memset(s->above, sum, 1 << (lw - 2));
	memset(s->left, sum, 1 << (lh - 2));
}

/* The symbols of the waves of a block in one plane. Blocks around it learn about them. `mode` is that of the block. */
STEP uint32_t *
put_piece(Av1 *a, uint32_t *to, const Waves *w, int plane, int x, int y, int lw, int lh, int mode)
{
	const Sides s = sides_of(a, plane, x, y, lw, lh);
	int sum = 0;
	to = put(to, AT_ZERO + 13 * SIZE_OF(lw, lh) + s.zero, !w->end, 2);
	if (w->end) {
		if (!plane && lw < 5 && lh < 5)
			*to++ = word_of_kind(w->kind, lw, lh, mode);
		to = put_shape(to, w->levels, w->end, lw, lh, order_of_kind(w->kind), plane > 0, s.signs, &sum);
	}
	set_sides(&s, lw, lh, sum);
	return to;
}

/* The prices of a shape now */
STEP const Tariff *
tariff_for(Av1 *a, int lw, int lh, int lines, int colors)
{
	Tariff *const t = &a->search->tariffs[SHAPE(lw, lh)][lines][colors];
	if (!t->ready)
		prepare_tariff(t, a->tables, lw, lh, lines, colors);
	return t;
}

/* ---- White and black ground, see code_ground() ---- */

INLINE int
is_area_filled(const uint8_t *at, int pitch, int w, int h, int value)
{
	const vec x = bytes_of(value);
	vec differs = wasm_i8x16_const_splat(0);
	for (int y = 0; y < h; y++, at += pitch)
		for (int u = 0; u < w; u += 16)
			differs = wasm_v128_or(differs, wasm_v128_xor(w == 4 ? wasm_v128_load32_splat(at) : w == 8 ? wasm_v128_load64_splat(at) : wasm_v128_load(at + u), x));
	return !wasm_v128_any_true(differs);
}

/* What all pixels of a part should be exactly, or -1 if they aren't part of a white or black ground */
STEP int
ground_at(const Av1 *a, int plane, int x, int y, int w, int h)
{
	const int halved = halved_in(a, plane);
	const uint8_t *const luma = original_at(a, LUMA, x << halved, y << halved);
	if ((*luma && *luma != 255) || !is_area_filled(luma, PITCH, w << halved, h << halved, *luma))
		return -1;
	return !plane ? *luma : is_area_filled(original_at(a, plane, x, y), PITCH, w, h, 128) ? 128 : -1;
}

/* Make all pixels of a part `ground` with one wave. Returns what that costs, or -1 if it isn't possible. Then the part still has its prediction. */
STEP int
code_ground_piece(Av1 *a, int plane, int x, int y, int lw, int lh, int ground, int16_t *levels)
{
	const int w = 1 << lw, h = 1 << lh, count = column_of_waves(lh) / 8 * kept_of(lw), colors = plane > 0;
	uint8_t *const at = pixels_of(a, plane, x, y), kept[AREA * AREA];
	int least = 255, most = -255;
	for (int v = 0; v < h; v++)
#pragma clang loop unroll(disable)
		for (int u = 0; u < w; u++) {
			const int rest = ground - at[v * WIDE_PITCH + u];
			least = at_most(least, rest);
			most = most_of(most, rest);
		}
	/* Values above white become white. Colors have nothing like that. */
	if (colors && least != most)
		return -1;
	int16_t rest[LONGEST * LONGEST] __attribute__((aligned(16))) = { 0 };
	vec waves[VECTORS];
	const int all = ground ? most : least;
	for (int v = 0; v < h; v++)
#pragma clang loop unroll(disable)
		for (int u = 0; u < w; u++)
			rest[v * LONGEST + u] = all;
	waves_of(rest, lw, lh, COSINES, waves);
	const Steps *const q = steps_for(a, colors ? OF_COLORS : OF_LUMA, lw, lh);
	const int step = *(const int16_t *) q->step, wave = abs(*(const int16_t *) waves), sign = all < 0 ? -1 : 1;
	copy_rows(kept, w, at, WIDE_PITCH, w, h);
	memset(levels, 0, count * sizeof(vec));
	for (int level = (wave << q->halved) / step, turn = 0; turn < 3; turn++, level++) {
		const int value = level * step >> q->halved;
		if (value > 32767)
			break;
		vec values[VECTORS] = { wasm_i16x8_replace_lane(wasm_i16x8_const_splat(0), 0, sign * value) };
		if (!add_waves(at, WIDE_PITCH, lw, lh, values, BY_COSINES, BY_COSINES, at_most(4, kept_of(lw)), at_most(4, kept_of(lh))))
			break;
		if (is_area_filled(at, WIDE_PITCH, w, h, ground)) {
			levels[0] = sign * level;
			return price_of_shape(levels, 1, lw, lh, BOTH_WAYS, tariff_for(a, lw, lh, 0, colors));
		}
		copy_rows(at, WIDE_PITCH, kept, w, w, h);
	}
	return -1;
}

/* Errors of a block count more if it's flat, where they are seen, and less if it's busy. */
STEP float
weight_of_block(Av1 *a, int x, int y, int lw, int lh)
{
	const Care *const care = care_of(a);
	float all = 0;
	int count = 0;
	for (int v = y / 8; v < (y + (1 << lh) + 7) / 8; v++)
		for (int u = x / 8; u < (x + (1 << lw) + 7) / 8; u++, count++)
			all += a->search->slopes[v][u].across + a->search->slopes[v][u].down;
	const float step = ((const int16_t *) steps_for(a, OF_LUMA, 3, 3)->step)[1], busy = all / (float) count / (64 * step * step), flat = (float) care->flat / 100.0f;
	return 1 + (float) care->more_for_flat / 100.0f * (flat - busy) / (flat + busy);
}

/* Code what a prediction leaves of a part, with the best of some kinds of transforms, or with the only one that there is for this mode of colors. Its
 * pixels become those that decoders get. Returns what it costs, about. */
STEP int
code_piece(Av1 *a, int plane, int x, int y, int lw, int lh, int mode, const int16_t *rest, Waves *out)
{
	const Care *const care = care_of(a);
	int *const end = &out->end;
	uint8_t *const kind = &out->kind;
	int16_t *const levels = out->levels;
	vec waves[TRANSFORMS][VECTORS], values[2][VECTORS];
	Halfway halfway[3];
	int16_t own[2][MOST_WAVES] __attribute__((aligned(16)));
	int abouts[TRANSFORMS], names[TRANSFORMS], about = INT_MAX, chosen = -1;
	const int parts = column_of_waves(lh) / 8, columns = kept_of(lw), count = parts * columns, colors = plane > 0;
	const int first = colors && lw < 5 && lh < 5 ? (int) transform_of_colors(mode) : COSINES, last = colors ? first + 1 : kinds_for(lw, lh);
	const Sides s = sides_of(a, plane, x, y, lw, lh);
	const int zero = AT_ZERO + 13 * SIZE_OF(lw, lh) + s.zero, some = price_in(a->tables, zero, 0, 2);
	int ready = 0, least = price_in(a->tables, zero, 1, 2), place = 0;
	const int ground = ground_at(a, plane, x, y, 1 << lw, 1 << lh);
	int stain = 0;
	predict_again(a, plane, x, y, lw, lh, rest);
	if (ground >= 0 && !is_area_filled(pixels_of(a, plane, x, y), WIDE_PITCH, 1 << lw, 1 << lh, ground)) {
		const int price = first == COSINES ? code_ground_piece(a, plane, x, y, lw, lh, ground, levels) : -1;
		if (price >= 0) {
			*end = 1;
			*kind = COSINES;
			return some + price + (last - first < 2 ? 0 : name_of_kind(a, COSINES, lw, lh, mode));
		}
		/* It hardly ever gets that by more waves. */
		stain = PRICE_OF_STAIN;
	}
	for (int k = first; k < last; k++)
		abouts[k] = INT_MAX;
	for (int k = first; k < last; k++) {
		const int down = way_down(k);
		if (!(ready >> down & 1)) {
			waves_down(rest, lw, lh, down, &halfway[down]);
			ready |= 1 << down;
		}
		waves_across(&halfway[down], lw, lh, way_across(k), waves[k]);
		const Steps *const q = steps_for(a, colors ? OF_COLORS : quantizer_of(k), lw, lh);
		if (k == first) {
			least += price_of_rest(waves[first], NULL, q, count, a->search->weight);
			/* No level costs less, with its sign. */
			if (least < some + LEAST_OF_LEVEL)
				break;
		}
		names[k] = last - first < 2 ? 0 : name_of_kind(a, k, lw, lh, mode);
		abouts[k] = about_of(waves[k], q, count) + names[k];
		about = at_most(about, abouts[k]);
	}
	*end = 0;
	*kind = first;
	for (int turn = 0; turn < care->kinds && turn < last - first && least >= some + LEAST_OF_LEVEL; turn++) {
		int k = first;
		for (int i = first + 1; i < last; i++)
			if (abouts[i] < abouts[k])
				k = i;
		if (abouts[k] > about + about * care->near_kinds / 100 + 64)
			break;
		abouts[k] = INT_MAX;
		const Steps *const q = steps_for(a, colors ? OF_COLORS : quantizer_of(k), lw, lh);
		const int order = order_of_kind(k), now = quantize_shape(waves[k], q, orders[SHAPE(lw, lh)][order].number, columns, parts, own[place], values[place]);
		if (!now)
			continue;
		const int cost = some + names[k] + price_of_shape(own[place], now, lw, lh, order, tariff_for(a, lw, lh, order != BOTH_WAYS, colors)) + price_of_rest(waves[k], values[place], q, count, a->search->weight);
		if (cost < least) {
			least = cost;
			chosen = place;
			*end = now;
			*kind = k;
			place = !place;
		}
	}
	if (chosen >= 0) {
		int known_columns = columns, known_rows = kept_of(lh);
		if (order_of_kind(*kind) == BOTH_WAYS) {
			/* No column or row after the diagonal of the last wave has one. */
			const int line = orders[SHAPE(lw, lh)][BOTH_WAYS].line[*end - 1], known = line < 4 ? 4 : line < 8 ? 8 : 16;
			known_columns = at_most(known, columns);
			known_rows = at_most(known, known_rows);
		}
		const int16_t *const numbers = orders[SHAPE(lw, lh)][order_of_kind(*kind)].number;
		while (!add_waves(pixels_of(a, plane, x, y), WIDE_PITCH, lw, lh, values[chosen], way_down(*kind), way_across(*kind), known_columns, known_rows))
			*end = shrink_levels(own[chosen], values[chosen], steps_for(a, colors ? OF_COLORS : quantizer_of(*kind), lw, lh), numbers, count);
		for (int i = 0; i < count; i++)
			wasm_v128_store(levels + 8 * i, wasm_v128_load(own[chosen] + 8 * i));
	}
	return least + stain;
}

/* ---- The brightness of a block ---- */

INLINE int
price_of_name(const Av1 *a, int x, int y, int lw, int lh, const Course *c)
{
	const Finder *const s = a->search;
	int price = price_in(a->tables, AT_MODE + 2 * (5 * s->above[(a->x + x) / 4].mode + s->left[y / 4].mode), c->mode, MODES);
	if (c->mode != FLAT && c->mode <= LAST_DIRECTION && lw + lh > 5)
		price += price_in(a->tables, AT_ANGLE + c->mode - 1, 3 + c->steps, 7);
	if (c->mode == FLAT && lw + lh > 5) {
		const int context = 3 * (lw + lh - 6) + s->above[(a->x + x) / 4].palette + s->left[y / 4].palette;
		price += price_in(a->tables, AT_PALETTE_OF_ALL + context, c->paint > 0, 2) + (c->paint ? s->paints[c->paint - 1].price : 0);
	}
	return price;
}

/* The sum of the sizes of all differences */
STEP int
sum_of_rest(const int16_t *rest, int w, int h)
{
	vec sum = wasm_i32x4_const_splat(0);
	for (int y = 0; y < h; y++, rest += LONGEST)
		for (int x = 0; x < w; x += 8)
			sum = wasm_i32x4_add(sum, wasm_u32x4_extadd_pairwise_u16x8(wasm_i16x8_abs(wasm_v128_load(rest + x))));
	return total(sum);
}

/* Add a prediction to the list, with the differences that it leaves. */
STEP void
add_course(Av1 *a, int x, int y, int lw, int lh, Course list[MOST_TRIED], int *count, Course c)
{
	if (*count == MOST_TRIED)
		return;
	int16_t *const rest = a->search->rests[*count];
	predict_part(a, LUMA, x, y, lw, lh, &c);
	rest_of(a, LUMA, x, y, lw, lh, rest);
	c.price = price_of_name(a, x, y, lw, lh, &c);
	c.rough = c.price + sum_of_rest(rest, 1 << lw, 1 << lh) * PRICE_OF_ROUGH / ((const int16_t *) steps_for(a, OF_LUMA, lw, lh)->step)[1];
	c.place = *count;
	c.about = INT_MAX;
	list[(*count)++] = c;
}

/* About what a prediction costs, with one transform */
STEP void
look_at_course(Av1 *a, int lw, int lh, Course *c)
{
	const int16_t *const rest = a->search->rests[c->place];
	const Steps *const q = steps_for(a, OF_LUMA, lw, lh);
	const int count = column_of_waves(lh) / 8 * kept_of(lw);
	const enum Transform other = lw < 5 && lh < 5 && c->mode != FLAT ? sines_of(c->mode) : COSINES;
	vec waves[VECTORS];
	Halfway h;
	waves_down(rest, lw, lh, way_down(other), &h);
	waves_across(&h, lw, lh, way_across(other), waves);
	int about = about_of(waves, q, count);
	if (other != COSINES) {
		if (way_down(other) != BY_COSINES)
			waves_down(rest, lw, lh, BY_COSINES, &h);
		waves_across(&h, lw, lh, BY_COSINES, waves);
		about = at_most(about, about_of(waves, q, count));
	}
	c->about = c->price + about;
}

INLINE Course
turned_course(int mode, int steps)
{
	static const uint8_t angles[LAST_DIRECTION + 1] = { 0, 90, 180, 45, 135, 113, 157, 203, 67 };
	return (Course) { .mode = mode, .steps = steps, .angle = mode > LAST_DIRECTION ? 0 : angles[mode] + 3 * steps };
}

INLINE int
number_of_square(int x, int y, int log)
{
	return (y >> log) * (SIDE >> log) + (x >> log);
}

INLINE int
is_same_course(const Course *a, const Course *b)
{
	return a->mode == b->mode && a->steps == b->steps && a->paint == b->paint;
}

/* Predictions of the squares around a block and inside of it */
STEP void
inherit_courses(Av1 *a, int x, int y, int lw, int lh, Course list[MOST_TRIED], int *count)
{
	const Finder *const s = a->search;
	const int around = most_of(lw, lh), inside = at_most(lw, lh);
	add_course(a, x, y, lw, lh, list, count, (Course) { .mode = FLAT });
	for (int log = inside; log <= around; log++)
		for (int v = y; v < y + (1 << lh); v += 1 << log)
			for (int u = x; u < x + (1 << lw); u += 1 << log)
				for (int i = 0; i < 2; i++) {
					const Course *const c = &s->found[log - 2][number_of_square(u, v, log)][i];
					int known = c->mode == 255 || (c->steps && lw + lh < 6);
					for (int k = 0; k < *count && !known; k++)
						known = is_same_course(c, &list[k]);
					if (!known)
						add_course(a, x, y, lw, lh, list, count, *c);
				}
}

/* Predictions along the lines of the source */
STEP void
add_slanted_courses(Av1 *a, int x, int y, int lw, int lh, Course list[MOST_TRIED], int *count)
{
	const Care *const care = care_of(a);
	Slope sum = { 0 };
	for (int v = y / 8; v < y / 8 + most_of(1 << lh, 8) / 8; v++)
		for (int u = x / 8; u < x / 8 + most_of(1 << lw, 8) / 8; u++) {
			const Slope *const one = &a->search->slopes[v][u];
			sum.across += one->across, sum.down += one->down, sum.both += one->both;
		}
	if (!is_clear(&sum, 0.2f))
		return;
	const int angle = angle_of(sum), step = lw + lh > 5 ? 3 : 22;
	const int by = lw + lh == 4 ? care->by_slope4 : care->by_slope;
	for (int i = -by; i <= by && angle; i++) {
		int there = angle + i * step, mode, steps;
		if (there < 36 || there > 212 || there == 90 || there == 180)
			continue;
		/* Between the last step of a mode and the first one of the next, there are angles that no mode has. */
		find_direction(there, &mode, &steps);
		while (steps < -3)
			find_direction(--there, &mode, &steps);
		if (step > 3)
			steps = 0;
		if (mode != FROM_ABOVE || steps)
			add_course(a, x, y, lw, lh, list, count, turned_course(mode, steps));
	}
}

/* Bring the cheapest ones to the start. */
INLINE void
sort_courses(Course *list, int count, int most, int by_waves)
{
	for (int i = 0; i < most; i++) {
		int least = i;
		for (int k = i + 1; k < count; k++)
			if (by_waves ? list[k].about < list[least].about : list[k].rough < list[least].rough)
				least = k;
		const Course better = list[least];
		list[least] = list[i];
		list[i] = better;
	}
}

/* The predictions that seem to be the best ones, at the start of `list`. Returns how many there are. */
STEP int
find_courses(Av1 *a, int x, int y, int lw, int lh, Course list[MOST_TRIED])
{
	const Care *const care = care_of(a);
	int count = 0;
	if (lw != lh)
		inherit_courses(a, x, y, lw, lh, list, &count);
	else {
		static const uint8_t modes[] = { FLAT, FROM_ABOVE, FROM_LEFT, NEAREST, SMOOTH, SMOOTH_DOWN, SMOOTH_ACROSS };
		const int inside = a->y + y > 0 && a->x - a->first + x > 0;
		for (int i = 0; i < (!inside ? 3 : lw == 2 ? care->modes4 : 7); i++) {
			if (i == 3) {
				sort_courses(list, count, 1, 0);
				look_at_course(a, lw, lh, &list[0]);
				/* No other one can be much better. */
				if (list[0].about < list[0].price + LEAST_OF_LEVEL)
					return 1;
			}
			add_course(a, x, y, lw, lh, list, &count, turned_course(modes[i], 0));
		}
		if (inside)
			add_slanted_courses(a, x, y, lw, lh, list, &count);
	}
	if (lw + lh > 5 && care->paints > 0) {
		const int paints = find_paints(a, x, y, lw, lh, a->search->paints);
		for (int i = 0; i < paints; i++)
			add_course(a, x, y, lw, lh, list, &count, (Course) { .mode = FLAT, .paint = i + 1 });
	}
	/* Ground at the edge needs other ways more often than estimates know. */
	const int looks = at_most(count, care->looks), most = at_most(looks, care->ways + (color_of_edge(a, LUMA, x, y, 1 << lw, 1 << lh) < 0 ? 0 : 2));
	sort_courses(list, count, looks, 0);
	for (int i = 0; i < looks; i++)
		if (list[i].about == INT_MAX)
			look_at_course(a, lw, lh, &list[i]);
	sort_courses(list, looks, most, 1);
	return most;
}

/* Code the brightness in the best of many ways. Returns what it costs, about. If the estimate for it is more than `most`, that's only the estimate. */
STEP int
search_luma(Av1 *a, int x, int y, Part *p, int most)
{
	const Care *const care = care_of(a);
	Finder *const s = a->search;
	Course list[MOST_TRIED];
	const int lw = p->lw, lh = p->lh, w = 1 << lw, h = 1 << lh;
	int least = INT_MAX;
	uint8_t best[AREA * AREA];
	const int count = find_courses(a, x, y, lw, lh, list);
	s->about = list[0].about;
	if (s->about > most)
		return INT_MAX;
	int second = INT_MAX;
	Course *const found = s->found[lw - 2][number_of_square(x, y, lw)];
	if (lw == lh)
		found[1].mode = 255;
	set_finished(a, LUMA, x, y, w, h, 0);
	for (int i = 0; i < count; i++) {
		if ((float) list[i].about > (float) list[0].about * (1 + care->near / 100.0f) + 64)
			break;
		int cost = list[i].price + code_piece(a, LUMA, x, y, lw, lh, list[i].mode, s->rests[list[i].place], s->tried);
		if (cost < least)
			cost += price_of_stains(a, LUMA, x, y, w, h);
		if (cost < least) {
			Waves *const better = s->tried;
			s->tried = p->waves[LUMA];
			p->waves[LUMA] = better;
			if (lw == lh && i)
				found[1] = p->luma;
			least = cost;
			p->luma = list[i];
			if (lw == lh)
				found[0] = p->luma;
			copy_rows(best, w, pixels_of(a, LUMA, x, y), WIDE_PITCH, w, h);
		}
		else if (lw == lh && cost < second) {
			second = cost;
			found[1] = list[i];
		}
	}
	copy_rows(pixels_of(a, LUMA, x, y), WIDE_PITCH, best, w, w, h);
	set_finished(a, LUMA, x, y, w, h, 1);
	/* Palettes aren't for other blocks. */
	for (int i = 0; i < 2 && lw == lh; i++)
		if (found[i].paint)
			found[i].mode = 255;
	return least;
}

/* ---- Its colors ---- */

/* How much both colors follow the brightness: the factors with the smallest errors. The flat prediction is already there. */
STEP void
find_factors(Av1 *a, int x, int y, int lw, int lh, int factors[2])
{
	const int halved = a->scene.halved, w = 1 << lw, h = 1 << lh;
	const vec zero = SPLAT8(0);
	vec luma[AREA * AREA / 8], *to = luma, sum = zero, square = wasm_f32x4_const_splat(0);
	for (int v = 0; v < h; v++)
		for (int u = 0; u < w; u += 8) {
			const uint8_t *const p = pixels_of(a, LUMA, (x + u) << halved, (y + v) << halved);
			vec row = !halved ? wasm_i16x8_shl(load_low16(p), 3) : wasm_i16x8_shl(wasm_i16x8_add(pairs_of(wasm_v128_load(p)), pairs_of(wasm_v128_load(p + WIDE_PITCH))), 1);
			*to++ = row = w < 8 ? low_halves(row, zero) : row;
			sum = wasm_i32x4_add(sum, wasm_u32x4_extadd_pairwise_u16x8(row));
		}
	const vec mean = wasm_i16x8_splat((total(sum) + w * h / 2) / (w * h)), known = w < 8 ? low_halves(wasm_i8x16_const_splat(-1), zero) : wasm_i8x16_const_splat(-1);
	for (const vec *l = luma; l < to; l++) {
		const vec apart = wasm_v128_and(wasm_i16x8_sub(*l, mean), known);
		luma[l - luma] = apart;
		square = wasm_f32x4_add(square, wasm_f32x4_convert_i32x4(wasm_i32x4_dot_i16x8(apart, apart)));
	}
	for (int k = 0; k < 2; k++) {
		const vec flat = wasm_i16x8_splat(*pixels_of(a, BLUE + k, x, y)), *l = luma;
		vec both = wasm_f32x4_const_splat(0);
		for (int v = 0; v < h; v++)
			for (int u = 0; u < w; u += 8)
				both = wasm_f32x4_add(both, wasm_f32x4_convert_i32x4(wasm_i32x4_dot_i16x8(*l++, wasm_i16x8_sub(load_low16(original_at(a, BLUE + k, x + u, y + v)), flat))));
		factors[k] = nearest_factor(64 * sum_of_floats(both) / (1 + sum_of_floats(square)));
	}
}

INLINE int
price_of_color_name(const Av1 *a, const Part *p, const Course *c, const int factors[2])
{
	int price = price_in(a->tables, AT_COLOR_MODE_LUMA + 2 * p->luma.mode, c->mode, MODES + 1);
	if (c->mode == FROM_LUMA) {
		uint32_t words[3 + 3];
		return price + price_of_words(a->tables, words, put_factors(words, factors));
	}
	if (c->mode != FLAT && c->mode <= LAST_DIRECTION && p->lw + p->lh > 5)
		price += price_in(a->tables, AT_ANGLE + c->mode - 1, 3 + c->steps, 7);
	if (c->mode == FLAT && p->lw + p->lh > 5)
		price += price_in(a->tables, AT_PALETTE_COLOR + (p->luma.paint > 0), c->paint > 0, 2) + (c->paint ? a->search->paints[PAINTS].price : 0);
	return price;
}

/* Predict both colors. */
STEP void
predict_colors(Av1 *a, int x, int y, int lw, int lh, const Course *c, const int factors[2])
{
	Course flat = { .mode = FLAT };
	const int follows = c->mode == FROM_LUMA, halved = a->scene.halved;
	for (int k = 0; k < 2; k++) {
		predict_part(a, BLUE + k, x, y, lw, lh, follows ? &flat : c);
		if (follows && factors[k])
			guess_from_luma(pixels_of(a, BLUE + k, x, y), WIDE_PITCH, pixels_of(a, LUMA, x << halved, y << halved), lw, lh, halved, factors[k]);
	}
}

/* Code the colors of the block at x, y in the best of several ways. They have a side of 4 pixels at least, for all blocks that share them. */
STEP void
search_colors(Av1 *a, int x, int y, int lw, int lh, Part *p)
{
	const Care *const care = care_of(a);
	Finder *const s = a->search;
	Course list[16];
	int count = 0, factors[2] = { 0, 0 }, least = INT_MAX;
	const int w = 1 << lw, h = 1 << lh, halved = a->scene.halved, inside = (a->y >> halved) + y > 0 && ((a->x - a->first) >> halved) + x > 0;
	list[count++] = (Course) { .mode = FLAT };
	predict_colors(a, x, y, lw, lh, &list[0], factors);
	find_factors(a, x, y, lw, lh, factors);
	if (factors[0] || factors[1])
		list[count++] = (Course) { .mode = FROM_LUMA };
	if (p->luma.mode != FLAT && (!p->luma.steps || p->lw + p->lh > 5))
		list[count++] = p->luma;
	static const uint8_t modes[] = { SMOOTH, NEAREST, FROM_ABOVE, FROM_LEFT };
	const int edge = color_of_edge(a, BLUE, x, y, w, h) >= 0;
	for (int i = 0; i < (edge ? 4 : care->color_modes) && inside; i++)
		if (modes[i] != p->luma.mode || p->luma.steps)
			list[count++] = turned_course(modes[i], 0);
	if (care->color_paints && !halved && p->lw + p->lh > 5 && find_color_paint(a, x, y, lw, lh, &s->paints[PAINTS]))
		list[count++] = (Course) { .mode = FLAT, .paint = PAINTS + 1 };
	const Steps *const q = steps_for(a, OF_COLORS, lw, lh);
	for (int i = 0; i < count; i++) {
		predict_colors(a, x, y, lw, lh, &list[i], factors);
		int sum = 0;
		for (int k = 0; k < 2; k++) {
			int16_t *const rest = s->rests[2 * i + k];
			rest_of(a, BLUE + k, x, y, lw, lh, rest);
			sum += sum_of_rest(rest, w, h);
		}
		list[i].price = price_of_color_name(a, p, &list[i], factors);
		list[i].rough = list[i].price + sum * PRICE_OF_ROUGH / ((const int16_t *) q->step)[1];
		list[i].place = 2 * i;
	}
	const int looks = edge ? count : at_most(count, care->color_looks);
	sort_courses(list, count, looks, 0);
	count = looks;
	for (int i = 0; i < count; i++) {
		vec waves[VECTORS];
		list[i].about = list[i].price;
		for (int k = 0; k < 2; k++) {
			waves_of(s->rests[list[i].place + k], lw, lh, list[i].mode < MODES && lw < 5 && lh < 5 ? transform_of_colors(list[i].mode) : COSINES, waves);
			list[i].about += about_of(waves, q, column_of_waves(lh) / 8 * kept_of(lw));
		}
	}
	/* Many errors at the edge are too small for estimates, but not for a page around the picture. */
	const int tries = edge ? count : care->colors;
	uint8_t best[2][AREA * AREA];
	Waves now[2];
	p->factors[0] = factors[0], p->factors[1] = factors[1];
	for (int turn = 0; turn < tries && turn < count; turn++) {
		int i = turn;
		for (int k = turn + 1; k < count; k++)
			if (list[k].about < list[i].about)
				i = k;
		const Course c = list[i];
		list[i] = list[turn];
		int cost = c.price;
		for (int k = 0; k < 2; k++)
			cost += code_piece(a, BLUE + k, x, y, lw, lh, c.mode == FROM_LUMA ? FLAT : c.mode, s->rests[c.place + k], &now[k]);
		if (tries > 1)
			cost += price_of_stains(a, BLUE, x, y, w, h) + price_of_stains(a, RED, x, y, w, h);
		if (cost >= least)
			continue;
		least = cost;
		p->colors = c;
		for (int k = 0; k < 2; k++) {
			Waves *const to = p->waves[BLUE + k];
			to->end = now[k].end, to->kind = now[k].kind;
			memcpy(to->levels, now[k].levels, 2 * column_of_waves(lh) * kept_of(lw));
			copy_rows(best[k], w, pixels_of(a, BLUE + k, x, y), WIDE_PITCH, w, h);
		}
	}
	for (int k = 0; k < 2; k++) {
		copy_rows(pixels_of(a, BLUE + k, x, y), WIDE_PITCH, best[k], w, w, h);
		set_finished(a, BLUE + k, x, y, w, h, 1);
	}
}

/* ---- Blocks ---- */

INLINE uint32_t *
put_all(uint32_t *to, const uint32_t *words, const uint32_t *end)
{
	memcpy(to, words, (end - words) * sizeof(*to));
	return to + (end - words);
}

/* The next lists of colors refer to these. x and y are in 4 pixels. */
STEP void
know_paints(Finder *s, int x, int y, int lw, int lh, const Paint *paint, const Paint *colors)
{
	const Paint *const paints[2] = { paint, colors };
	for (int k = 0; k < 2; k++) {
		KnownColors now = { .count = paints[k] ? paints[k]->count : 0 };
		if (now.count)
			memcpy(now.colors, paints[k]->colors[0], MOST_COLORS);
		for (int i = 0; i < 1 << (lw - 2); i++)
			s->known_above[k][x + i] = now;
		for (int i = 0; i < 1 << (lh - 2); i++)
			s->known_left[k][y + i] = now;
	}
}

/* Everything about a block in the order of a file, section 5.11.7. x and y are its place in the superblock. */
STEP uint32_t *
put_part(Av1 *a, uint32_t *to, const Part *p, int x, int y)
{
	Finder *const s = a->search;
	Near *const above = s->above + (a->x + x) / 4, *const left = s->left + y / 4;
	const int lw = p->lw, lh = p->lh, halved = a->scene.halved, mode = p->luma.mode;
	const int clw = most_of(lw - halved, 2), clh = most_of(lh - halved, 2), cx = place_of_colors(x, halved), cy = place_of_colors(y, halved);
	const int any = p->waves[LUMA]->end || (p->has_colors && (p->waves[BLUE]->end || p->waves[RED]->end));
	to = put(to, AT_SKIP + above->skip + left->skip, !any, 2);
	if (!x && !y)
		to = put_change(a, to);
	to = put(to, AT_MODE + 2 * (5 * above->mode + left->mode), mode, MODES);
	if (lw + lh > 5)
		to = put_angle(to, mode, p->luma.steps);
	if (p->has_colors) {
		to = put(to, AT_COLOR_MODE_LUMA + 2 * mode, p->colors.mode, MODES + 1);
		if (p->colors.mode == FROM_LUMA)
			to = put_factors(to, p->factors);
		else if (lw + lh > 5)
			to = put_angle(to, p->colors.mode, p->colors.steps);
	}
	const Paint *const paint = p->luma.paint ? &s->paints[p->luma.paint - 1] : NULL, *const color_paint = p->has_colors && p->colors.paint ? &s->paints[PAINTS] : NULL;
	if (lw + lh > 5) {
		if (mode == FLAT)
			to = put(to, AT_PALETTE_OF_ALL + 3 * (lw + lh - 6) + above->palette + left->palette, !!paint, 2);
		if (paint)
			to = put_all(to, paint->list, paint->end_of_list);
		if (p->has_colors && p->colors.mode == FLAT)
			to = put(to, AT_PALETTE_COLOR + !!paint, !!color_paint, 2);
		if (color_paint)
			to = put_all(to, color_paint->list, color_paint->end_of_list);
		if (paint)
			to = put_all(to, paint->map, paint->end_of_map);
		if (color_paint)
			to = put_all(to, color_paint->map, color_paint->end_of_map);
	}
	if (a->drawn)
		know_paints(s, (a->x + x) / 4, y / 4, lw, lh, paint, color_paint);
	for (int i = 0; i < 1 << (lw - 2); i++)
		above[i] = (Near) { .skip = !any, .mode = mode_groups[mode], .side = lw, .palette = !!paint };
	for (int i = 0; i < 1 << (lh - 2); i++)
		left[i] = (Near) { .skip = !any, .mode = mode_groups[mode], .side = lh, .palette = !!paint };
	if (!any) {
		for (int k = 0; k < (p->has_colors ? PLANES : 1); k++) {
			memset(a->sums_above[k] + (k ? (a->x >> halved) + cx : a->x + x) / 4, 0, 1 << ((k ? clw : lw) - 2));
			memset(a->sums_left[k] + (k ? cy : y) / 4, 0, 1 << ((k ? clh : lh) - 2));
		}
		return to;
	}
	to = put_piece(a, to, p->waves[LUMA], LUMA, x, y, lw, lh, mode);
	for (int k = BLUE; k < PLANES && p->has_colors; k++)
		to = put_piece(a, to, p->waves[k], k, cx, cy, clw, clh, 0);
	return to;
}

/* Code the best way for a block, or return NULL if its brightness already costs more than `most`. If colors are halved, the last one of small blocks
 * has those of all. */
STEP uint32_t *
code_part(Av1 *a, uint32_t *to, int x, int y, int lw, int lh, int most, int most_about)
{
	Part *const p = &a->search->now;
	const int halved = a->scene.halved;
	p->lw = lw, p->lh = lh;
	a->search->weight = weight_of_block(a, x, y, lw, lh);
	p->has_colors = a->planes > 1 && (!halved || ((lw > 2 || x & 4) && (lh > 2 || y & 4)));
	a->search->cost = search_luma(a, x, y, p, most_about);
	if (a->search->cost > most)
		return NULL;
	if (p->has_colors)
		search_colors(a, place_of_colors(x, halved), place_of_colors(y, halved), most_of(lw - halved, 2), most_of(lh - halved, 2), p);
	return put_part(a, to, p, x, y);
}

/* ---- Squares ---- */

STEP void
keep_moment(Av1 *a, Moment *k, int x, int y, int log, int back)
{
	Finder *const s = a->search;
#define KEEP(kept, now, bytes) copy_there_or_back(kept, now, bytes, back)
	const int places = 1 << (log - 2);
	KEEP(k->above, s->above + (a->x + x) / 4, places * sizeof(Near));
	KEEP(k->left, s->left + y / 4, places * sizeof(Near));
	for (int i = 0; i < a->planes; i++) {
		const int halved = halved_in(a, i), n = 1 << log >> halved;
		KEEP(k->sums_above[i], a->sums_above[i] + ((a->x + x) >> halved) / 4, n / 4);
		KEEP(k->sums_left[i], a->sums_left[i] + (y >> halved) / 4, n / 4);
		uint8_t *const now = pixels_of(a, i, x >> halved, y >> halved);
		if (back)
			copy_rows(now, WIDE_PITCH, k->pixels[i], n, n, n);
		else
			copy_rows(k->pixels[i], n, now, WIDE_PITCH, n, n);
	}
	for (int i = 0; i < 2 && a->drawn; i++) {
		KEEP(k->known_above[i], s->known_above[i] + (a->x + x) / 4, places * sizeof(KnownColors));
		KEEP(k->known_left[i], s->known_left[i] + y / 4, places * sizeof(KnownColors));
	}
	KEEP(&k->before, &a->before, sizeof(int));
#undef KEEP
}

STEP void
code_words(Av1 *a, const uint32_t *from, const uint32_t *to)
{
	if (to > from && reserve(a, to - from)) {
		a->at = code_symbols(&a->coder, a->tables, from, to, a->at);
		memset(a->search->tariffs, 0, sizeof(a->search->tariffs));
	}
}

/* Section 5.11.4. At the edge of the picture there are only two ways. */
STEP uint32_t *
put_division(Av1 *a, uint32_t *to, int x, int y, int log, enum Division way)
{
	const Finder *const s = a->search;
	const int half = 1 << log >> 1, columns = x + half < a->right, rows = y + half < a->bottom;
	const int context = 2 * (s->left[y / 4].side < log) + (s->above[(a->x + x) / 4].side < log), at = AT_SPLIT16 + 2 * (4 * (log - 4) + context);
	if (log == 3)
		return put(to, AT_SPLIT8 + context, way, 4);
	if (columns && rows)
		return put(to, at, way, 10);
	if (!columns && !rows)
		return to;
	/* All words before this one are already coded. */
	uint16_t *const table = a->tables + 8 * at;
	static const uint8_t kinds[2][6] = { { 1, 3, 4, 5, 6, 8 }, { 2, 3, 4, 6, 7, 9 } };
	int sum = 0;
	for (int i = 0; i < 6; i++) {
		const int kind = kinds[columns][i];
		sum += table[kind] - table[kind + 1];
	}
	uint16_t only[8] __attribute__((aligned(16))) = { COUNTER, sum };
	const uint32_t word = nth(WORD(0, 2), 1);
	if (reserve(a, 1))
		a->at = code_symbols(&a->coder, only, &word, &word + 1, a->at);
	return to;
}

/* The blocks of all divisions but the one into squares: their places and how much shorter their sides are */
typedef struct {
	uint8_t x, y, w, h;          /* x and y in quarters of the side, w and h as logarithms of what it's divided by */
} Share;
static const Share divisions[DIVISIONS][4] = {
	[UNDIVIDED] = { { 0, 0, 0, 0 } }, [TWO_ROWS] = { { 0, 0, 0, 1 }, { 0, 2, 0, 1 } }, [TWO_COLUMNS] = { { 0, 0, 1, 0 }, { 2, 0, 1, 0 } },
	[QUARTERS] = { { 0, 0, 1, 1 }, { 2, 0, 1, 1 }, { 0, 2, 1, 1 }, { 2, 2, 1, 1 } },
	[QUARTERS_FIRST] = { { 0, 0, 1, 1 }, { 2, 0, 1, 1 }, { 0, 2, 0, 1 } }, [QUARTERS_LAST] = { { 0, 0, 0, 1 }, { 0, 2, 1, 1 }, { 2, 2, 1, 1 } },
	[QUARTERS_LEFT] = { { 0, 0, 1, 1 }, { 0, 2, 1, 1 }, { 2, 0, 1, 0 } }, [QUARTERS_RIGHT] = { { 0, 0, 1, 0 }, { 2, 0, 1, 1 }, { 2, 2, 1, 1 } },
	[FOUR_ROWS] = { { 0, 0, 0, 2 }, { 0, 1, 0, 2 }, { 0, 2, 0, 2 }, { 0, 3, 0, 2 } }, [FOUR_COLUMNS] = { { 0, 0, 2, 0 }, { 1, 0, 2, 0 }, { 2, 0, 2, 0 }, { 3, 0, 2, 0 } },
};
static const uint8_t counts_of_divisions[DIVISIONS] = { 1, 2, 2, 4, 3, 3, 3, 3, 4, 4 };

INLINE void
set_square_finished(Av1 *a, int x, int y, int side, int value)
{
	for (int k = 0; k < a->planes; k++) {
		const int halved = halved_in(a, k);
		set_finished(a, k, x >> halved, y >> halved, side >> halved, side >> halved, value);
	}
}

/* What is known about a square when other divisions could be tried */
typedef struct {
	int one, four, finished;     /* costs of one and of four blocks, and how many of them cost less than one */
	int quarters[4], halves[2][2]; /* of the quarters as one block each, and of the halves */
	int best[4];                 /* of the quarters in their best ways */
	int colors;                  /* of one block */
	float scale;                 /* the estimate for its brightness, by what that costs */
	int busy;                    /* whether the quarters come first */
	int divided;                 /* how many of them are divided */
	int least;
} Prospects;

INLINE int
is_tried(const Av1 *a, const Prospects *k, enum Division way, int log)
{
	const Care *const care = care_of(a);
	if (way == UNDIVIDED)
		return !k->busy || k->divided <= care->whole;
	if (way == QUARTERS)
		return k->busy || k->one > care->enough[log - 3];
	if (log < 4 && way > QUARTERS)
		return 0;
	if (k->divided > care->whole || k->one <= care->enough[log - 3] || k->finished < care->quarters[log - 3])
		return 0;
	if (way < QUARTERS || way >= FOUR_ROWS)
		return 100.0f * (float) k->four >= (float) (way < QUARTERS ? care->halves : care->stripes)[log - 3] * (float) k->one;
	/* Divisions into both kinds cost about the same as their parts in the others. */
	const int across = way >= QUARTERS_LEFT, last = way == QUARTERS_LAST || way == QUARTERS_RIGHT, next = across ? 2 : 1, first = last ? 3 - next : 0;
	const float all = (float) k->quarters[first] + (float) k->quarters[first + next] + (float) k->halves[across][!last];
	return 100.0f * all < (float) care->thirds * (float) k->least;
}

/* About what the parts after number n of a division cost: as much as the same pixels in quarters */
STEP int
rest_after(const Prospects *k, enum Division way, int n)
{
	int sum = 0;
	while (++n < counts_of_divisions[way]) {
		const Share *const p = &divisions[way][n];
		for (int y = p->y; y < p->y + (4 >> p->h); y++)
			for (int x = p->x; x < p->x + (4 >> p->w); x++)
				sum += k->best[y / 2 * 2 + x / 2];
	}
	return sum / 4;
}

/* Code a square of the superblock in the best way. */
STEP uint32_t *
search_square(Av1 *a, uint32_t *to, int x, int y, int log)
{
	const Care *const care = care_of(a);
	const int side = 1 << log;
	static const uint8_t ways[DIVISIONS] = { UNDIVIDED, QUARTERS, TWO_ROWS, TWO_COLUMNS, QUARTERS_FIRST, QUARTERS_LAST, QUARTERS_LEFT, QUARTERS_RIGHT, FOUR_ROWS, FOUR_COLUMNS };
	Moment before, best;
	Finder *const s = a->search;
	Prospects k = { .least = INT_MAX, .halves = { { INT_MAX, INT_MAX }, { INT_MAX, INT_MAX } } };
	uint32_t *middle = to;
	int divided = 0;
	keep_moment(a, &before, x, y, log, 0);
	if (log > 3) {
		float all = 0;
		for (int v = y / 8; v < (y + side) / 8; v++)
			for (int u = x / 8; u < (x + side) / 8; u++)
				all += s->slopes[v][u].across + s->slopes[v][u].down;
		const float step = ((const int16_t *) steps_for(a, OF_LUMA, 3, 3)->step)[1];
		k.busy = 100 * all > (float) (care->busy * side * side) * step * step;
	}
	for (int i = 0; i < DIVISIONS; i++) {
		const enum Division way = ways[i < 2 ? i ^ k.busy : i];
		if (!is_tried(a, &k, way, log))
			continue;
		if (i)
			keep_moment(a, &before, x, y, log, 1);
		set_square_finished(a, x, y, side, 0);
		uint32_t *end = put_division(a, middle, x, y, log, way);
		int cost = price_of_words(a->tables, middle, end), complete = 1;
		for (int n = 0; n < counts_of_divisions[way] && complete; n++) {
			const Share *const p = &divisions[way][n];
			const int u = x + p->x * side / 4, v = y + p->y * side / 4, lw = log - p->w, lh = log - p->h;
			uint32_t *const start = end;
			const int until_here = cost, rest = way == QUARTERS ? 0 : rest_after(&k, way, n);
			if (way == QUARTERS && log > 3) {
				end = search_square(a, end, u, v, log - 1);
				cost += s->cost;
				k.quarters[n] = s->alone;
				k.best[n] = s->cost;
				k.divided += s->divided;
			}
			else {
				const int colors = k.colors >> (p->w + p->h);
				const int most = way == UNDIVIDED ? k.busy ? k.least + k.least / 2 : INT_MAX : k.least - cost - care->patience * (rest + colors) / 100;
				end = code_part(a, end, u, v, lw, lh, most, k.scale > 0 ? (int) __builtin_fminf(k.scale * (float) most * 100.0f / (float) care->trust, 1 << 30) : INT_MAX);
				if (!end) {
					complete = 0;
					break;
				}
				const int luma = s->cost;
				cost += price_of_words(a->tables, start, end) + price_of_part(a, LUMA, u, v, 1 << lw, 1 << lh);
				cost += price_of_stains(a, LUMA, u, v, 1 << lw, 1 << lh);
				if (s->now.has_colors)
					for (int plane = BLUE; plane < PLANES; plane++) {
						const int halved = a->scene.halved, cx = place_of_colors(u, halved), cy = place_of_colors(v, halved), w = most_of(1 << lw >> halved, 4), h = most_of(1 << lh >> halved, 4);
						cost += price_of_part(a, plane, cx, cy, w, h);
						cost += price_of_stains(a, plane, cx, cy, w, h);
					}
				if (way == UNDIVIDED) {
					k.colors = most_of(cost - luma, 0);
					k.scale = (float) s->about / (float) most_of(luma, 1);
				}
				if (way == QUARTERS)
					k.best[n] = cost - until_here;
			}
			if (way == TWO_ROWS || way == TWO_COLUMNS)
				k.halves[way - TWO_ROWS][n] = cost - until_here;
			/* Nothing that costs more after some of its parts gets better. */
			complete = cost + care->patience * rest / 100 < k.least;
			if (way == QUARTERS)
				k.finished += complete;
		}
		if (way == UNDIVIDED) {
			k.one = cost;
			/* Until more is known */
			for (int n = 0; n < 4 && !k.busy; n++)
				k.best[n] = cost / 6;
		}
		if (way == QUARTERS)
			k.four = complete ? cost : INT_MAX;
		if (!complete)
			continue;
		k.least = cost;
		divided = way != UNDIVIDED;
		keep_moment(a, &best, x, y, log, 0);
		memmove(to, middle, (end - middle) * sizeof(*to));
		middle = to + (end - middle);
	}
	s->cost = k.least;
	s->alone = k.one;
	s->divided = divided;
	keep_moment(a, &best, x, y, log, 1);
	set_square_finished(a, x, y, side, 1);
	return middle;
}

/* Code a square, or those inside of it if it's too large or not all of it is in the picture. */
STEP uint32_t *
search_in(Av1 *a, uint32_t *to, int x, int y, int log)
{
	Finder *const s = a->search;
	const int side = 1 << log;
	if (x >= a->right || y >= a->bottom)
		return to;
	if (log == 6 || x + side > a->right || y + side > a->bottom) {
		to = put_division(a, to, x, y, log, QUARTERS);
		for (int i = 0; i < 4; i++) {
			code_words(a, s->words, to);
			to = search_in(a, s->words, x + (i & 1) * side / 2, y + (i >> 1) * side / 2, log - 1);
		}
		code_words(a, s->words, to);
		return s->words;
	}
	return search_square(a, to, x, y, log);
}

/* Code the current superblock, whose pixels are in the scene. They become those that decoders get. */
STEP void
search_superblock(Av1 *a)
{
	Finder *const s = a->search;
	const Plan *const plan = &a->scene.plan;
	memset(s->finished, 0, sizeof(s->finished));
	for (int i = 0; i < PLANES; i++)
		s->now.waves[i] = &s->waves[i];
	s->tried = &s->waves[PLANES];
	for (int k = 0; k < a->planes; k++) {
		const int halved = halved_in(a, k), side = SIDE >> halved, across = at_most(2 * side, plan->across >> halved), down = at_most(side, plan->down >> halved);
		const uint8_t *const from = a->scene.pixels[k] + CORNER;
		if (!a->x && !a->y)
			s->edge[k] = *from;
		if (plan->has_above) {
			memcpy(pixels_of(a, k, 0, -1), plan->above[k], across);
			memset(s->finished[k][0] + 1, 1, across / 4);
		}
		*pixels_of(a, k, -1, -1) = plan->corner[k];
		for (int y = 0; y < side; y++)
			*pixels_of(a, k, -1, y) = from[y * PITCH - 1];
		for (int y = 0; y < down / 4; y++)
			s->finished[k][y + 1][0] = plan->has_left;
	}
	for (int log = 0; log < 4; log++)
		for (int i = 0; i < 256; i++)
			s->found[log][i][0].mode = s->found[log][i][1].mode = 255;
	for (int y = 0; y < a->bottom; y += 8)
		for (int x = 0; x < a->right; x += 8)
			s->slopes[y / 8][x / 8] = slope_of(original_at(a, LUMA, x, y));
	search_in(a, s->words, 0, 0, 6);
	for (int k = 0; k < a->planes; k++) {
		const int halved = halved_in(a, k), side = SIDE >> halved;
		for (int y = 0; y < side; y++)
			memcpy(a->scene.pixels[k] + CORNER + y * PITCH, pixels_of(a, k, 0, y), side);
	}
}
