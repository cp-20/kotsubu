/* Which blocks and transforms a picture gets
 *
 * The source is transformed with all sizes before anything is coded. What is left of these waves after a prediction decides
 * about the sizes. The pixels around a block are those of the source then, unless they are already coded. */
#pragma once
#include "encoder-modes.h"
#include "encoder-palette.h"

enum { AREA = 32 };              /* planned at once, the side of the largest blocks */

/* How the brightness of 8 x 8 pixels is coded: with one transform, four, or
 * without a loss */
enum Parts { WHOLE, SPLIT, WITH_PALETTE };
enum { MOST_COST = 1 << 24 };    /* more than any block costs */

/* What the plan knows about 8 x 8 pixels: the best straight modes for one transform and for four, how much less one costs, and how
 * the brightness changes */
typedef struct {
	uint8_t mode, mode_of_four;
	int gain;
	Slope slope;
	int angle;                   /* of lines there */
	int tried;                   /* 1 if many ways will be tried then */
} Known;

/* An area has 16 blocks of 8 x 8 pixels in the order of a file: the four in each
 * quarter follow each other. */
typedef struct {
	vec of4[16][8], of8[16][8], of16[4][32], of32[32];
	uint8_t log[16];             /* of the side of the block there */
	uint8_t parts[16];           /* enum Parts for blocks of 8 x 8 pixels */
	Known known[16];             /* about 8 x 8 pixels, for when it's their turn */
	/* Slanted predictions of the blocks, or 0. The largest ones have none. */
	uint8_t angle8[16], angle16[4];
	Palette palettes[16];
	LargePalette large_palettes[4];
	uint8_t has_large[4];        /* 1 if a quarter has one palette */
	/* Around the superblock, for each plane: the pixels above it, and the one before these. How much of the tile starts at the
	 * same place, and if there is something of the tile above and on the left */
	const uint8_t *above[PLANES];
	uint8_t corner[PLANES];
	int across, down, has_above, has_left;
	const Search *search;
	int drawn;                   /* a screenshot, logo or chart, see av1_is_drawn() */
	int framed;                  /* whether all pixels at the edge of the picture are the same */
	int photo;                   /* another still picture */
	int as_one[5], as_four[5];   /* For the four quarters and the area: the cost of one block there, and that of smaller ones */
	int least_tried;             /* Blocks that cost more are tried in many ways then. */
	/* Blocks for which a palette was searched since the last one that had one, for the brightness and for the colors */
	unsigned misses, misses_of_pairs;
} Plan;

/* The cost of all waves but the first one, for 2, 8 or 32 vectors. Each lane adds 32 bytes at most. */
STEP int
cost_of(const vec *waves, int count, const vec *factors)
{
	vec sum = pairs_of(costs_of(wasm_v128_and(waves[0], WITHOUT_FIRST), waves[1], factors));
	if (count == 2)
		return sum16(sum);
	int i = 2;
	do {
#pragma clang loop unroll(full)
		for (int j = i; j < i + 6; j += 2)
			sum = wasm_i16x8_add(sum, pairs_of(costs_of(waves[j], waves[j + 1], factors + j)));
		i += 6;
	} while (i < count);
	return sum16(sum);
}

INLINE int
cost_with_first(const vec *waves, int count, const vec *factors)
{
	const vec first = wasm_v128_andnot(waves[0], WITHOUT_FIRST);
	return cost_of(waves, count, factors) + sum16(pairs_of(costs_of(first, wasm_i16x8_const_splat(0), factors)));
}

/* Whether a smooth prediction costs less than the one in `m`, whose change becomes that of this one then. `rest` gets the waves that it leaves. */
STEP int
is_smooth_better(Straight *m, const Edges *e, const vec *source, int log, const vec *factors, vec *rest)
{
	const int count = log == 3 ? 8 : 32;
	find_smooth_waves(e, m->above, m->left, log, rest);
	for (int i = 0; i < count; i++)
		rest[i] = wasm_i16x8_sub(source[i], rest[i]);
	const int change = cost_with_first(rest, count, factors) + COST_OF_SMOOTH - cost_of(source, count, factors);
	if (change >= m->change)
		return 0;
	m->change = change;
	return 1;
}

/* Is a square of the superblock coded before the one at x, y? Both are at multiples of their side. */
INLINE int
is_before(int left, int top, int x, int y)
{
	/* The first bit that differs decides, and that of the row counts more. */
	const int across = left ^ x, down = top ^ y;
	return down < across && down < (down ^ across) ? left < x : top < y;
}

/* What decoders know around the block at x, y of the superblock when it's its turn */
INLINE Around
around_of(const Plan *p, const uint8_t *at, int x, int y, int side)
{
	const int more_above = y ? x + side < SIDE && is_before(x + side, y - side, x, y) : 1;
	const int more_left = y + side < SIDE && (!x || is_before(x - side, y + side, x, y));
	return (Around) {
		.above = y ? at - PITCH : p->above[LUMA] + x,
		.corner = x || y ? at[-PITCH - 1] : p->corner[LUMA],
		.known_above = at_most(side << more_above, p->across - x),
		.known_left = at_most(side << more_left, p->down - y),
	};
}

/* The same for one of the colors, from what is known around the brightness of the block */
INLINE Around
around_color(const Plan *p, const Around *luma, const uint8_t *at, int plane, int x, int y, int halved)
{
	return (Around) {
		.above = y ? at - PITCH : p->above[plane] + (x >> halved),
		.corner = x || y ? at[-PITCH - 1] : p->corner[plane],
		.known_above = luma->known_above >> halved,
		.known_left = luma->known_left >> halved,
	};
}

INLINE Slope
sum_of_slopes(const Known k[4])
{
	Slope sum = { 0 };
	for (int i = 0; i < 4; i++) {
		sum.across += k[i].slope.across;
		sum.down += k[i].slope.down;
		sum.both += k[i].slope.both;
	}
	return sum;
}

/* The squares of all pixels of a block, as differences from their mean */
INLINE int
contrast_in(const vec *waves, int count)
{
	const vec first = wasm_v128_and(waves[0], WITHOUT_FIRST);
	vec sum = wasm_i32x4_dot_i16x8(first, first);
	for (int i = 1; i < count; i++)
		sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(waves[i], waves[i]));
	/* Those of the waves are 64 times as much. */
	return total(sum) / 64;
}

/* What a block with one transform costs with this prediction */
INLINE int
cost_of_guess(const uint8_t *guess, const vec *source, int log, const vec *factors)
{
	const int count = log == 3 ? 8 : 32;
	vec waves[32];
	forward(guess, waves, log);
	for (int i = 0; i < count; i++)
		waves[i] = wasm_i16x8_sub(source[i], waves[i]);
	return cost_with_first(waves, count, factors) + COST_OF_SLANTED;
}

/* and one with four of them */
STEP int
cost_of_slanted_split(const uint8_t *at, const vec *source, int angle, const Around *around, const vec *factors)
{
	uint8_t guess[8 * PITCH];
	vec waves[8], sum = wasm_i16x8_const_splat(0);
	for (int i = 0; i < 4; i++) {
		const int from = (i & 1) * 4 + (i >> 1) * 4 * PITCH;
		const Around quarter = quarter_of(around, at + from, i);
		fill_slanted(guess + from, at + from, 4, angle, &quarter);
	}
	forward4(guess, waves);
	forward4(guess + 4 * PITCH, waves + 4);
	for (int i = 0; i < 8; i += 2)
		sum = wasm_i16x8_add(sum, pairs_of(costs_of(wasm_i16x8_sub(source[i], waves[i]), wasm_i16x8_sub(source[i + 1], waves[i + 1]), factors)));
	return sum16(sum) + COST_OF_SLANTED;
}

/* Whether a block looks for a palette if it's this many blocks since the last one was found */
INLINE int
is_palette_likely(const Plan *p, unsigned misses)
{
	return misses < MOST_MISSES || !(p->photo ? misses % SELDOM_IN_PHOTO : misses % SELDOM);
}

/* Returns what the best way to code the 8 x 8 pixels at x, y of the superblock costs. */
STEP int
plan8(Plan *p, const uint8_t *at, int number, int x, int y, const Quantizer q[SIZES])
{
	vec *const small = p->of4[number], *const large = p->of8[number];
	const int has_above = p->has_above || y, has_left = p->has_left || x;
	forward4(at, small);
	forward4(at + 4 * PITCH, small + 4);
	forward8(at, large);
	vec sum = wasm_i16x8_const_splat(0);
	for (int i = 0; i < 8; i += 2)
		sum = wasm_i16x8_add(sum, pairs_of(costs_of(wasm_v128_and(small[i], WITHOUT_FIRST), small[i + 1], q[0].cost)));
	int parts = sum16(sum) + 4 * COST_OF_4, whole = cost_of(large, 8, q[1].cost) + COST_OF_8;
	p->log[number] = 3;
	int angle = 0, slanted_parts = 0, slanted_whole = 0;
	Known *const k = &p->known[number];
	*k = (Known) { 0 };
	if (at_most(parts, whole) > LEAST_FOR_PREDICTION) {
		Edges e;
		Straight m;
		int change;
		load_edges(&e, at, 8, has_above, has_left);
		find_straight(&m, &e, large, 3, q[1].cost, has_above, has_left);
		k->mode_of_four = mode_of_split(&e, at, small, q[0].cost + 2, &change);
		vec rest[8];
		if (p->search->thorough && has_above && has_left && is_smooth_better(&m, &e, large, 3, q[1].cost, rest))
			m.mode = SMOOTH;
		k->mode = m.mode;
		whole += m.change;
		parts += change;
		k->tried = at_most(parts, whole) > p->least_tried;
		if (k->tried || at_most(parts, whole) > p->search->least8) {
			k->slope = slope_of(at);
			k->angle = angle_of(k->slope);
		}
		angle = has_above && has_left && is_clear(&k->slope, p->search->clear) ? k->angle : 0;
		if (angle && k->tried) {
			/* Lines will be found when it's the turn of the block. They save about this much. */
			whole -= whole * LESS_FOR_LINES / 100;
			parts -= parts * LESS_FOR_LINES / 100;
		}
		else if (angle) {
			const Around around = around_of(p, at, x, y, 8);
			uint8_t guess[8 * PITCH];
			angle = best_angle(guess, at, 8, angle, &around, p->search->steps, (int) (p->search->most_errors * (float) contrast_in(large, 8)));
			if (angle) {
				const int as_whole = cost_of_guess(guess, large, 3, q[1].cost) + COST_OF_8;
				const int as_parts = cost_of_slanted_split(at, small, angle, &around, q[0].cost) + 4 * COST_OF_4;
				slanted_whole = as_whole < whole;
				slanted_parts = as_parts < parts;
				whole = at_most(whole, as_whole);
				parts = at_most(parts, as_parts);
			}
		}
	}
	int least = parts < whole ? parts : whole;
	k->gain = parts - whole;
	p->parts[number] = parts < whole ? SPLIT : WHOLE;
	p->angle8[number] = (parts < whole ? slanted_parts : slanted_whole) ? angle : 0;
	/* Where the last blocks had no palettes, only some are searched. The count is 0 if there are too many colors, also for a larger block. */
	p->palettes[number].count = 1;
	if (least > least_for_palette(at, q->usual / 8) && is_palette_likely(p, ++p->misses)) {
		Palette *const palette = &p->palettes[number];
		find_palette(palette, at, 0);
		if (!palette->count) {
			/* Values close to each other become one color. The error of that costs about half as much as the same error of waves. */
			find_palette(palette, at, q->usual / 8);
			if (palette->count && p->framed)
				keep_most_values(palette, palette->places, at, 8);
			if (palette->count)
				palette->cost += (int) (83.2f * 64 * (float) fill_palette(palette, (uint8_t *) at, 0) / ((float) q->usual * q->usual));
		}
		if (palette->count > 1 && palette->cost < least) {
			p->parts[number] = WITH_PALETTE;
			p->angle8[number] = 0;
			p->misses = 0;
			least = palette->cost;
		}
	}
	return least + COST_OF_BLOCK;
}

/* What the waves of a larger block cost with the best prediction that isn't slanted */
STEP int
plan_large(const uint8_t *at, const vec *source, int log, int has_above, int has_left, const Quantizer *q)
{
	int cost = cost_of(source, 32, q->cost);
	if (cost > LEAST_FOR_PREDICTION) {
		Edges e;
		Straight m;
		load_edges(&e, at, 1 << log, has_above, has_left);
		find_straight(&m, &e, source, log, q->cost, has_above, has_left);
		cost += m.change;
	}
	return cost;
}

/* `parts` is the cost of the smaller blocks there. */
STEP int
plan16(Plan *p, const uint8_t *at, int quarter, int x, int y, int parts, const Quantizer *q)
{
	const vec *const source = p->of16[quarter];
	const int has_above = p->has_above || y, has_left = p->has_left || x;
	forward16(at, p->of16[quarter]);
	int cost = plan_large(at, source, 4, has_above, has_left, q);
	p->angle16[quarter] = 0;
	/* Slanted predictions rarely help blocks that cost much more than their parts. */
	if (cost > p->search->least16 && has_above && has_left && cost < 2 * parts) {
		const Slope slope = sum_of_slopes(p->known + 4 * quarter);
		int angle = is_clear(&slope, p->search->clear) ? angle_of(slope) : 0;
		if (angle) {
			const Around around = around_of(p, at, x, y, 16);
			uint8_t guess[16 * PITCH];
			angle = best_angle(guess, at, 16, angle, &around, p->search->steps, (int) (p->search->most_errors * (float) contrast_in(source, 32)));
			const int slanted = angle ? cost_of_guess(guess, source, 4, q->cost) : cost;
			if (slanted < cost) {
				cost = slanted;
				p->angle16[quarter] = angle;
			}
		}
	}
	return cost + COST_OF_16 + COST_OF_BLOCK;
}

/* The squares of waves that the largest blocks can't have. All squares together are 64 times those of the pixels, or 16 times for
 * the waves of a largest block. In an animation, these are differences of up to 255. So a sum for 16 x 16 pixels, or for all of
 * the largest block, is at most 1024 * 255 * 255 * 16 = 1,065,369,600, and fits into 31 bits. Two of them may not.
 *
 * First those in the faster half of either direction, which are the same for the quarters of a block, */
INLINE vec
fast_waves(const vec waves[32])
{
	vec sum = wasm_i32x4_const_splat(0);
	for (int i = 0; i < 16; i += 2) {
		sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(waves[i + 1], waves[i + 1]));
		sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(waves[16 + i], waves[16 + i]));
		sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(waves[17 + i], waves[17 + i]));
	}
	return sum;
}

/* and those which are too late in a file. */
INLINE vec
late_waves(const vec waves[32])
{
	vec sum = wasm_i32x4_const_splat(0);
	for (int i = 0; i < 32; i++) {
		const vec late = wasm_v128_and(waves[i], wasm_i16x8_eq(wasm_v128_load(order32 + 8 * i), wasm_i16x8_const_splat(0)));
		sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(late, late));
	}
	return sum;
}

/* What the errors cost that come from both kinds, by the waves of a block and its quarters */
STEP int
cost_of_lost(const vec *whole, const vec quarters[4][32], const Quantizer *q)
{
	uint64_t lost = 4 * (uint64_t) total(late_waves(whole));
	for (int i = 0; i < 4; i++)
		lost += total(fast_waves(quarters[i]));
	const float most = 1 << 20, cost = q->lost * (float) lost;
	return (int) (cost < most ? cost : most);
}

STEP int
plan32(Plan *p, const uint8_t *at, int x, int y, const Quantizer *q)
{
	forward32(at, p->of32);
	return plan_large(at, p->of32, 5, p->has_above || y, p->has_left || x, q) + cost_of_lost(p->of32, p->of16, q) + COST_OF_32 + COST_OF_BLOCK;
}

/* Whether all pixels of an area with a side of 8 or 16 are the same */
INLINE int
is_one_color(const uint8_t *at, int n)
{
	const vec first = wasm_v128_load8_splat(at);
	vec other = wasm_i8x16_const_splat(0);
#pragma clang loop unroll(disable)
	for (int i = 0; i < n; i++)
		other = wasm_v128_or(other, wasm_v128_xor(n > 8 ? wasm_v128_load(at + i * PITCH) : wasm_v128_load64_splat(at + i * PITCH), first));
	return !wasm_v128_any_true(other);
}

/* Whether the colors of 16 x 16 pixels cost at least `most` more in one block than in four */
STEP int
is_large_worse(uint8_t *const at[PLANES], int halved, const Quantizer q[SIZES], int most)
{
	const int half = 8 >> halved, large = halved ? 1 : 2, count = halved ? 2 : 8;
	int more = 0;
	vec waves[32];
	for (int k = BLUE; k <= RED; k++) {
		forward(at[k], waves, 2 + large);
		more += cost_of(waves, 4 * count, q[large].cost);
	}
	/* Each small block takes something from that, so most areas are clear before all of them. */
	for (int i = 0; i < 8 && more >= most; i++) {
		forward(at[BLUE + (i & 1)] + (i >> 1 & 1) * half + (i >> 2) * half * PITCH, waves, 1 + large);
		more -= cost_of(waves, count, q[large - 1].cost);
	}
	return more >= most;
}

/* Whether the colors of a drawn picture want small blocks for the 16 x 16 pixels at x, y of an area, where the brightness costs `more` in them.
 * `colors` are as in plan_area(). */
INLINE int
want_small_blocks(uint8_t *const planes[PLANES], int colors, int x, int y, const Quantizer q[SIZES], int more)
{
	if (!colors)
		return 0;
	const int halved = colors - 1, from = (y >> halved) * PITCH + (x >> halved);
	uint8_t *const at[PLANES] = { NULL, planes[BLUE] + from, planes[RED] + from };
	/* Many areas of a drawing have none, or only one. */
	if (is_one_color(at[BLUE], 16 >> halved) && is_one_color(at[RED], 16 >> halved))
		return 0;
	return is_large_worse(at, halved, q, more * 100 / COLORS_OF_DRAWN);
}

/* Whether the largest blocks keep the colors of an area: no pixel is far from
 * the mean of the two next to it, in both directions. */
STEP int
has_smooth_colors(uint8_t *const at[PLANES], int side, vec most)
{
	vec worst = wasm_i8x16_const_splat(0);
	for (int plane = BLUE; plane <= RED; plane++) {
		const uint8_t *row = at[plane];
#define FAR(p, step) do { \
	const vec here = wasm_v128_load(p), mean = wasm_u8x16_avgr(wasm_v128_load((p) - (step)), wasm_v128_load((p) + (step))); \
	worst = wasm_u8x16_max(worst, wasm_v128_or(wasm_u8x16_sub_sat(here, mean), wasm_u8x16_sub_sat(mean, here))); \
} while (0)
		for (int y = 0; y < side; y++, row += PITCH) {
			FAR(row + 1 - (side < AREA), 1);
			if (side == AREA)
				FAR(row + 15, 1);
			if (y > 0 && y < side - 1) {
				FAR(row, PITCH);
				if (side == AREA)
					FAR(row + 16, PITCH);
			}
		}
#undef FAR
	}
	return !wasm_v128_any_true(wasm_u8x16_sub_sat(worst, most));
}

/* Where block number i of 8 x 8 pixels is in an area */
INLINE int
across_of(int i)
{
	return (i & 1) * 8 + (i >> 2 & 1) * 16;
}

INLINE int
down_of(int i)
{
	return (i >> 1 & 1) * 8 + (i >> 3) * 16;
}

/* What 16 x 16 pixels cost as one block with a palette, or MOST_COST if they have too many colors */
STEP int
plan_large_palette(LargePalette *p, const uint8_t *at, int step, int framed)
{
	find_large_palette(p, at, 0);
	if (!p->list.count) {
		find_large_palette(p, at, step / 8);
		if (p->list.count && framed)
			keep_most_values(&p->list, p->places, at, 16);
		if (p->list.count)
			p->list.cost += (int) (83.2f * 64 * (float) fill_large_palette(p, (uint8_t *) at, 0) / ((float) step * (float) step));
	}
	return p->list.count > 1 ? p->list.cost + COST_OF_BLOCK : MOST_COST;
}

/* The area is at left, top of the superblock. `colors` is 1 if there are any, or 2 if they are halved. `width` and `height` say how much of the area is inside of the
 * picture. */
STEP void
plan_area(Plan *p, uint8_t *const planes[PLANES], int colors, int left, int top, int width, int height, const Quantizer (*quantizers)[SIZES])
{
	const uint8_t *const at = planes[LUMA];
	const Quantizer *const q = quantizers[OF_LUMA];
	const int thorough = p->search->thorough;
	int all = 0, large = 0;
	for (int quarter = 0; quarter < 4; quarter++) {
		const int x = across_of(4 * quarter), y = down_of(4 * quarter);
		if (x >= width || y >= height)
			continue;
		int parts = 0, small = 0, with = 0, too_many = 0;
		for (int i = 4 * quarter; i < 4 * quarter + 4; i++) {
			if (across_of(i) < width && down_of(i) < height)
				parts += plan8(p, at + down_of(i) * PITCH + across_of(i), i, left + across_of(i), top + down_of(i), q);
			small += p->parts[i] != WHOLE;
			with += p->parts[i] == WITH_PALETTE;
			too_many |= !p->palettes[i].count;
		}
		p->has_large[quarter] = 0;
		if (x + 16 <= width && y + 16 <= height && (small <= MOST_SMALL || with || thorough)) {
			const uint8_t *const here = at + y * PITCH + x;
			int whole = small > MOST_SMALL && !thorough ? MOST_COST : plan16(p, here, quarter, left + x, top + y, parts, &q[2]);
			p->as_one[quarter] = whole, p->as_four[quarter] = parts;
			if (p->drawn)
				whole += whole * LARGE_IN_DRAWN / 100;
			const int palette = with && !too_many && (thorough || p->drawn) ? plan_large_palette(&p->large_palettes[quarter], here, q->usual, p->framed) : MOST_COST;
			if (palette < whole) {
				p->has_large[quarter] = 1;
				p->as_one[quarter] = whole = palette;
			}
			if (whole < parts && !(p->drawn && want_small_blocks(planes, colors, x, y, quantizers[OF_COLORS], parts - whole))) {
				memset(p->log + 4 * quarter, 4, 4);
				large++;
				parts = whole;
			}
		}
		all += parts;
	}
	if (width < AREA || height < AREA || !(large == 4 || thorough))
		return;
	const int whole = p->as_one[4] = plan32(p, at, left, top, &q[3]);
	p->as_four[4] = all;
	if (large == 4 && (p->photo ? whole < all * MOST_OF_LARGEST / 100 : whole < all && (!colors || has_smooth_colors(planes, AREA >> (colors - 1), q[3].smooth))))
		memset(p->log, 5, 16);
}
