/* How 8 x 8 pixels are coded, by what is left of them after predictions from the pixels that decoders get
 *
 * The plan only knows the pixels of the source around a block. When it's the turn of a block, the ones that decoders get are known,
 * and much depends on them. So some ways are compared again: the best straight prediction and a slanted one, one transform or
 * four, and different kinds of them. All of it stays in registers, with 128 less in each pixel. */
#pragma once
#include "encoder-lines.h"
#include "encoder-plan.h"
#include "encoder-prices.h"
#include "encoder-transforms.h"

/* What a prediction comes from: a mode, turned by some steps, and for a slanted one also the number of its angle */
typedef struct {
	int mode, steps, number;     /* the last one is -1 for others */
	int price;                   /* of the mode */
} Guess;

/* Transforms for a guess */
enum { MOST_KINDS = 7 };

/* A block to try ways with */
typedef struct {
	const uint16_t *tables;
	const PriceList *prices;
	const Quantizer (*q)[SIZES];
	int kinds;                   /* of transforms to try: 2, or 5 with those that leave out a cosine, or 7 with all sines */
	int drawn;                   /* 1 to look at four transforms with each prediction, and at all angles in a thorough search */
	int most;                    /* A way has to cost less. */
	int no_above, no_left;       /* 1 if there is nothing */
	int corner, flat;
	vec above, left;             /* 16 pixels of each, where the last known one goes on */
	vec own[4], quarters[4];     /* two rows in each vector, and the four parts of 4 x 4 pixels */
	vec views[VIEWS];
} Trial;

/* A way to code the block */
typedef struct {
	int cost, split;
	Guess guess;
	int ends[4];
	uint8_t transforms[4];
	vec pixels[4];               /* what decoders get, in the quarters of 4 x 4 pixels, or the prediction of all */
	int16_t levels[64];          /* or the waves for one transform */
} Way;

INLINE int
price_of_mode(const Trial *t, int context, int mode, int steps)
{
	return PRICE_OF_NAME(price_in(t->tables, context, mode, MODES) + (mode && mode <= LAST_DIRECTION ? price_in(t->tables, AT_ANGLE + mode - 1, 3 + steps, 7) : 0));
}

/* The transforms to try for a prediction, the most likely ones first, and what their names cost */
INLINE void
load_kinds(const Trial *t, const Guess *g, int log, uint8_t kinds[MOST_KINDS], int prices[MOST_KINDS])
{
	kinds[0] = COSINES;
	kinds[1] = g->number < 0 ? sines_of(g->mode) : SINES;
	kinds[2] = PLAIN, kinds[3] = COSINE_DOWN, kinds[4] = COSINE_ACROSS;
	kinds[5] = kinds[1] == SINES ? SINE_DOWN : SINES, kinds[6] = kinds[1] == SINE_ACROSS ? SINE_DOWN : SINE_ACROSS;
	for (int k = 0; k < t->kinds; k++)
		prices[k] = PRICE_OF_NAME(price_in(t->tables, AT_TYPE + 13 * (log - 2) + g->mode, numbers_of_transforms[kinds[k]], 7));
}

/* 16 waves in 1 / 8 of their steps */
INLINE vec
eighths(vec a, vec b, const vec factors[2])
{
	return wasm_u8x16_narrow_i16x8(times(wasm_i16x8_abs(a), factors[0]), times(wasm_i16x8_abs(b), factors[1]));
}

/* What is around quarter number i of the block, if these are the ones before it */
INLINE int
look_around(const Trial *t, const vec *done, int i, vec *above, vec *left)
{
	const vec last_column = KEPT8(3, 7, 11, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15);
	if (i == 0) {
		*above = t->above;
		*left = t->left;
		return t->corner;
	}
	if (i == 1) {
		*above = pick8(t->above, 4, 5, 6, 7, 8, 9, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11);
		*left = pick(done[0], last_column);
		return wasm_i8x16_extract_lane(t->above, 3);
	}
	if (i == 2) {
		*above = wasm_i32x4_shuffle(done[0], done[1], 3, 7, 7, 7);
		*left = pick8(t->left, 4, 5, 6, 7, 8, 9, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11);
		return wasm_i8x16_extract_lane(t->left, 3);
	}
	*above = pick8(done[1], 12, 13, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15);
	*left = pick(done[2], last_column);
	return wasm_i8x16_extract_lane(done[0], 15);
}

/* 4 x 4 pixels from both sides at once */
STEP vec
quarter_from_both(vec above, vec left, int corner, int mode)
{
	uint8_t guess[4 * PITCH];
	Edges e;
	vec all = wasm_i8x16_const_splat(0);
	e.above[0] = wasm_v128_xor(above, SPLAT8(-128)), e.left[0] = wasm_v128_xor(left, SPLAT8(-128));
	fill_from_both(guess, 2, mode, &e, corner + 128);
	all = wasm_v128_load32_lane(guess, all, 0), all = wasm_v128_load32_lane(guess + PITCH, all, 1);
	all = wasm_v128_load32_lane(guess + 2 * PITCH, all, 2), all = wasm_v128_load32_lane(guess + 3 * PITCH, all, 3);
	return wasm_v128_xor(all, SPLAT8(-128));
}

/* Predict 4 x 4 pixels, which are quarter number i. */
STEP vec
guess_quarter(const Trial *t, const vec *done, const Guess *g, int i)
{
	vec above, left;
	const int corner = look_around(t, done, i, &above, &left);
	if (g->number >= 0) {
		const Direction *const d = &directions8[g->number];
		return follow_table(view_of(d->view, above, left, corner), &d->of4);
	}
	if (g->mode >= SMOOTH)
		return quarter_from_both(above, left, corner, g->mode);
	/* Places in both sides, and the mean after them */
	static const int8_t places[3][16] __attribute__((aligned(16))) = {
		{ 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8 }, { 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3 }, { 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7 },
	};
	vec sides = zip_low32(above, left), means = sides;
	if (__builtin_expect(t->no_above | t->no_left, 0)) {
		/* A side that doesn't exist has the first pixel of the other one, and doesn't count for the mean. */
		const int none_above = t->no_above && i < 2, none_left = t->no_left && !(i & 1);
		if (none_above && i)
			sides = zip_low32(wasm_i8x16_splat(wasm_i8x16_extract_lane(left, 0)), left);
		if (none_left && i)
			sides = zip_low32(above, wasm_i8x16_splat(wasm_i8x16_extract_lane(above, 0)));
		means = none_above && none_left ? wasm_i8x16_const_splat(0) : none_above ? zip_low32(left, left) : none_left ? zip_low32(above, above) : sides;
	}
	const vec sums = wasm_i32x4_extadd_pairwise_i16x8(wasm_i16x8_extadd_pairwise_i8x16(means));
	const int mean = (wasm_i32x4_extract_lane(sums, 0) + wasm_i32x4_extract_lane(sums, 1) + 4) >> 3;
	return pick(wasm_i8x16_replace_lane(sides, 8, mean), wasm_v128_load(places[g->mode]));
}

/* The waves of all kinds for what is left of two quarters, which are side by side in rows then */
STEP void
waves_of_quarters(const vec *own, const vec *guess, const uint8_t *kinds, int count, vec waves[MOST_KINDS][4])
{
	const vec a = zip_low32(own[0], own[1]), b = zip_high32(own[0], own[1]), c = zip_low32(guess[0], guess[1]), d = zip_high32(guess[0], guess[1]);
	const vec rest[4] = {
		wasm_i16x8_sub(wasm_i16x8_extend_low_i8x16(a), wasm_i16x8_extend_low_i8x16(c)), wasm_i16x8_sub(wasm_i16x8_extend_high_i8x16(a), wasm_i16x8_extend_high_i8x16(c)),
		wasm_i16x8_sub(wasm_i16x8_extend_low_i8x16(b), wasm_i16x8_extend_low_i8x16(d)), wasm_i16x8_sub(wasm_i16x8_extend_high_i8x16(b), wasm_i16x8_extend_high_i8x16(d)),
	};
	waves_of_rows4(rest[0], rest[1], rest[2], rest[3], waves[0]);
	waves_with_sines4(rest, waves[1], kinds[1]);
	if (count > 2)
		waves_of_others4(rest, waves + 2);
	for (int k = 5; k < count; k++)
		waves_with_sines4(rest, waves[k], kinds[k]);
}

/* The sum of the bytes of each vector */
INLINE vec
four_sums(const vec x[4])
{
	const vec one = SPLAT16(1);
#define SUMS(i) wasm_i32x4_dot_i16x8(pairs_of(x[i]), one)
	const vec a = SUMS(0), b = SUMS(1), c = SUMS(2), d = SUMS(3);
#undef SUMS
	const vec e = wasm_i32x4_add(zip_low32(a, b), zip_high32(a, b)), f = wasm_i32x4_add(zip_low32(c, d), zip_high32(c, d));
	return wasm_i32x4_add(low_halves(e, f), high_halves(e, f));
}

/* About what four transforms cost with this prediction. Inside of the block, it comes from the pixels of the source here. */
STEP int
cost_of_four(const Trial *t, const Guess *g)
{
	uint8_t kinds[MOST_KINDS];
	int prices[MOST_KINDS];
	vec guess[4], waves[2][MOST_KINDS][4], least = wasm_i32x4_const_splat(INT_MAX);
	load_kinds(t, g, 2, kinds, prices);
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++)
		guess[i] = guess_quarter(t, t->quarters, g, i);
	for (int i = 0; i < 2; i++)
		waves_of_quarters(t->quarters + 2 * i, guess + 2 * i, kinds, t->kinds, waves[i]);
	for (int k = 0; k < t->kinds; k++) {
		const vec *const factors = t->q[quantizer_of(kinds[k])][0].cost;
		const vec costs[4] = { costs_of(waves[0][k][0], waves[0][k][1], factors), costs_of(waves[0][k][2], waves[0][k][3], factors),
			costs_of(waves[1][k][0], waves[1][k][1], factors), costs_of(waves[1][k][2], waves[1][k][3], factors) };
		least = wasm_i32x4_min(least, wasm_i32x4_add(four_sums(costs), wasm_i32x4_splat(prices[k])));
	}
	return total(least) + g->price + COST_OF_FOUR;
}

/* About the same more quickly: each transform has cosines in both directions, or in none of them. */
STEP int
quick_cost_of_four(const Trial *t, const Guess *g)
{
	const vec *const usual = t->q[quantizer_of(COSINES)][0].cost, *const other = t->q[quantizer_of(PLAIN)][0].cost;
	const int at = AT_TYPE + g->mode;
	vec guess[4], waves[4], costs[2][4];
	for (int i = 0; i < 4; i++)
		guess[i] = guess_quarter(t, t->quarters, g, i);
	for (int i = 0; i < 4; i += 2) {
		vec rest[2][2];          /* of both quarters */
#pragma clang loop unroll(full)
		for (int k = 0; k < 2; k++) {
			const vec *const a = &t->quarters[i + k], *const b = &guess[i + k];
			rest[k][0] = wasm_i16x8_sub(wasm_i16x8_extend_low_i8x16(*a), wasm_i16x8_extend_low_i8x16(*b));
			rest[k][1] = wasm_i16x8_sub(wasm_i16x8_extend_high_i8x16(*a), wasm_i16x8_extend_high_i8x16(*b));
			/* Without a cosine, a wave is 8 times the difference. All but the first one have the same steps, so their order doesn't matter. */
			costs[1][i + k] = costs_of(wasm_i16x8_shl(rest[k][0], 3), wasm_i16x8_shl(rest[k][1], 3), other);
		}
		waves_of_rows4(low_halves(rest[0][0], rest[1][0]), high_halves(rest[0][0], rest[1][0]), low_halves(rest[0][1], rest[1][1]), high_halves(rest[0][1], rest[1][1]), waves);
		costs[0][i] = costs_of(waves[0], waves[1], usual);
		costs[0][i + 1] = costs_of(waves[2], waves[3], usual);
	}
	return total(wasm_i32x4_min(wasm_i32x4_add(four_sums(costs[0]), wasm_i32x4_splat(PRICE_OF_NAME(price_in(t->tables, at, numbers_of_transforms[COSINES], 7)))),
		wasm_i32x4_add(four_sums(costs[1]), wasm_i32x4_splat(PRICE_OF_NAME(price_in(t->tables, at, numbers_of_transforms[PLAIN], 7)))))) + g->price;
}

/* Put the best predictions of a quick estimate to the front, and return how many these are. */
STEP int
keep_best(const Trial *t, Guess *guesses, int count, int most)
{
	int costs[MOST_GUESSES];
	for (int i = 0; i < count; i++)
		costs[i] = quick_cost_of_four(t, &guesses[i]);
	for (int i = 0; i < most; i++) {
		int least = i;
		for (int k = i + 1; k < count; k++)
			least = costs[k] < costs[least] ? k : least;
		const Guess better = guesses[least];
		guesses[least] = guesses[i];
		guesses[i] = better;
		costs[least] = costs[i];
	}
	return most;
}

/* Quantize the waves of one quarter, and add what is left to its prediction. Returns the end of its levels, or a negative number if the
 * fast functions can't be used. */
STEP int
code_quarter(const Quantizer (*q)[SIZES], const vec *waves, enum Transform kind, vec guess, int16_t *levels, vec *pixels)
{
	vec values[2], first, last;
	const int end = quantize4(waves, &q[quantizer_of(kind)][0], is_lines(kind) ? order_lines4 : order4, levels, values);
	*pixels = guess;
	if (end <= 0)
		return end;
	if (kind == COSINES)
		rest_of_waves4(values, &first, &last);
	else
		rest_of_others4(values, &first, &last, kind);
	*pixels = wasm_i8x16_narrow_i16x8(wasm_i16x8_add(wasm_i16x8_extend_low_i8x16(guess), first), wasm_i16x8_add(wasm_i16x8_extend_high_i8x16(guess), last));
	return end;
}

/* Code the block with four transforms, each predicted from the pixels that the ones before it left. Stops when that costs more than
 * `least`. Returns 0 then, or if it can't be done. */
STEP int
code_four(const Trial *t, const Guess *g, int least, Way *w)
{
	uint8_t kinds[MOST_KINDS];
	int prices[MOST_KINDS];
	load_kinds(t, g, 2, kinds, prices);
	w->cost = g->price;
	w->split = 1;
	w->guess = *g;
	for (int i = 0; i < 4; i++) {
		vec waves[MOST_KINDS][4];
		const vec guess = guess_quarter(t, w->pixels, g, i), own[2] = { t->quarters[i], t->quarters[i] }, same[2] = { guess, guess };
		waves_of_quarters(own, same, kinds, t->kinds, waves);
		int cost = INT_MAX, chosen = 0;
		for (int k = 0; k < t->kinds; k++) {
			const vec x = eighths(waves[k][0], waves[k][1], t->q[quantizer_of(kinds[k])][0].cost);
			const int now = price4(x, &t->prices->of[0][is_lines(kinds[k])], is_lines(kinds[k])) + prices[k];
			if (now < cost) {
				cost = now;
				chosen = k;
			}
		}
		w->cost += cost;
		w->transforms[i] = kinds[chosen];
		w->ends[i] = w->cost >= least ? -1 : code_quarter(t->q, waves[chosen], kinds[chosen], guess, w->levels + 16 * i, &w->pixels[i]);
		if (w->ends[i] < 0)
			return 0;
	}
	return 1;
}

/* Predict all 8 x 8 pixels. */
INLINE void
guess_all(const Trial *t, const Guess *g, vec *to)
{
	if (g->number >= 0) {
		follow8(to, t->views, &directions8[g->number]);
		return;
	}
	if (g->mode >= SMOOTH) {
		uint8_t guess[8 * PITCH];
		Edges e;
		e.above[0] = wasm_v128_xor(t->above, SPLAT8(-128)), e.left[0] = wasm_v128_xor(t->left, SPLAT8(-128));
		fill_from_both(guess, 3, g->mode, &e, t->corner + 128);
		for (int i = 0; i < 4; i++)
			to[i] = wasm_v128_xor(wasm_v128_load64_lane(guess + (2 * i + 1) * PITCH, wasm_v128_load64_zero(guess + 2 * i * PITCH), 1), SPLAT8(-128));
		return;
	}
	const vec row = g->mode == FLAT ? wasm_i8x16_splat(t->flat - 128) : low_halves(t->above, t->above);
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++)
		to[i] = row;
	if (g->mode == FROM_LEFT) {
		const vec a = zip_low8(t->left, t->left), b = zip_low16(a, a), c = zip_high16(a, a);
		to[0] = zip_low32(b, b), to[1] = zip_high32(b, b), to[2] = zip_low32(c, c), to[3] = zip_high32(c, c);
	}
}

/* One transform with a prediction, before it's coded */
typedef struct {
	const Guess *guess;
	int about;                   /* what the cheapest one costs, about */
	int abouts[MOST_KINDS];
	uint8_t kinds[MOST_KINDS];
	int prices[MOST_KINDS];
	vec pixels[4], waves[MOST_KINDS][8], x[MOST_KINDS][4]; /* the last ones in 1 / 8 of their steps */
} One;

STEP void
look_at_one(const Trial *t, const Guess *g, One *o)
{
	vec rows[8];
	o->guess = g;
	o->about = INT_MAX;
	load_kinds(t, g, 3, o->kinds, o->prices);
	guess_all(t, g, o->pixels);
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++) {
		rows[2 * i] = wasm_i16x8_sub(wasm_i16x8_extend_low_i8x16(t->own[i]), wasm_i16x8_extend_low_i8x16(o->pixels[i]));
		rows[2 * i + 1] = wasm_i16x8_sub(wasm_i16x8_extend_high_i8x16(t->own[i]), wasm_i16x8_extend_high_i8x16(o->pixels[i]));
	}
	waves_of_rows8(rows, o->waves[0]);
	waves_with_sines8(rows, o->waves[1], o->kinds[1]);
	if (t->kinds > 2)
		waves_of_others8(rows, o->waves + 2);
	for (int k = 5; k < t->kinds; k++)
		waves_with_sines8(rows, o->waves[k], o->kinds[k]);
	for (int k = 0; k < t->kinds; k++) {
		const vec *const factors = t->q[quantizer_of(o->kinds[k])][1].cost, *const waves = o->waves[k];
		vec sum = wasm_i16x8_const_splat(0);
#pragma clang loop unroll(full)
		for (int i = 0; i < 4; i++) {
			const vec x = o->x[k][i] = eighths(waves[2 * i], waves[2 * i + 1], factors + 2 * i);
			sum = wasm_i16x8_add(sum, pairs_of(cost_of_eighths(x)));
		}
		o->abouts[k] = g->price + o->prices[k] + sum16(sum);
		o->about = at_most(o->about, o->abouts[k]);
	}
}

/* Keep it if it's better than the best way until now. Kinds that seem to cost more than `most` aren't looked at. */
STEP void
keep_one(const Trial *t, const One *o, int most, Way *best)
{
	int chosen = -1;
	for (int k = 0; k < t->kinds; k++) {
		if (o->abouts[k] > most)
			continue;
		const int lines = is_lines(o->kinds[k]), cost = o->guess->price + o->prices[k] + price8(o->x[k], &t->prices->of[1][lines], lines);
		if (cost < best->cost) {
			best->cost = cost;
			chosen = k;
		}
	}
	if (chosen < 0)
		return;
	best->split = 0;
	best->guess = *o->guess;
	best->transforms[0] = o->kinds[chosen];
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++)
		best->pixels[i] = o->pixels[i];
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++)
		wasm_v128_store(best->levels + 8 * i, o->waves[chosen][i]);
}

INLINE void
store_rows(uint8_t *at, const vec *rows)
{
	const vec sign = SPLAT8(-128);
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++) {
		const vec x = wasm_v128_xor(rows[i], sign);
		wasm_v128_store64_lane(at + 2 * i * PITCH, x, 0);
		wasm_v128_store64_lane(at + (2 * i + 1) * PITCH, x, 1);
	}
}

/* Load the block at `at` and what is around it. */
STEP void
load_trial(Trial *t, const uint8_t *at, const Around *around)
{
	const vec sign = SPLAT8(-128), places = KEPT8(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
	Edges e;
	load_edges(&e, at, 8, !t->no_above, !t->no_left);
	t->flat = flat_value(&e, 8, !t->no_above, !t->no_left);
	t->corner = around->corner - 128;
	vec above = e.above[0], left = e.left[0];
	int known_above = 8, known_left = 8;
	if (!t->no_above && around->known_above > 8) {
		known_above = 16;
		above = wasm_v128_load64_lane(around->above + 8, above, 1);
	}
	if (!t->no_left && around->known_left > 8) {
		known_left = 16;
		left = low_halves(left, column_of(at + 8 * PITCH - 1, 8));
	}
	t->above = wasm_v128_xor(pick(above, wasm_u8x16_min(places, wasm_i8x16_splat(known_above - 1))), sign);
	t->left = wasm_v128_xor(pick(left, wasm_u8x16_min(places, wasm_i8x16_splat(known_left - 1))), sign);
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++)
		t->own[i] = wasm_v128_xor(wasm_v128_load64_lane(at + (2 * i + 1) * PITCH, wasm_v128_load64_zero(at + 2 * i * PITCH), 1), sign);
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i += 2) {
		t->quarters[i] = wasm_i32x4_shuffle(t->own[i], t->own[i + 1], 0, 2, 4, 6);
		t->quarters[i + 1] = wasm_i32x4_shuffle(t->own[i], t->own[i + 1], 1, 3, 5, 7);
	}
}

/* Quantize the waves of one transform with 8 x 8 of them, and add what is left to the prediction at `at`. Returns the end of the levels, or
 * a negative number if the fast functions can't be used. */
STEP int
code_one(const Quantizer (*q)[SIZES], const vec *waves, enum Transform kind, int16_t *levels, uint8_t *at)
{
	vec values[8];
	const int end = quantize8(waves, &q[quantizer_of(kind)][1], is_lines(kind) ? order_lines8 : order8, levels, values);
	if (end > 0 && kind == COSINES)
		inverse(values, at, 3, end);
	else if (end > 0)
		inverse_other8(values, at, kind);
	return end;
}

/* Find the best way for the 8 x 8 pixels at `at`, and replace them by what decoders get. `context` is the table for the mode. The way is
 * one of `ways`, and its levels are in `levels`. Returns NULL if there is none. */
STEP const Way *
try_block(Trial *t, uint8_t *at, const Known *k, int context, const Around *around, const Search *search, Way ways[2], int16_t *levels)
{
	Guess guesses[MOST_GUESSES];
	int count = 1;
	load_trial(t, at, around);
#define STRAIGHT(m) (Guess) { m, 0, -1, price_of_mode(t, context, m, 0) }
	guesses[0] = STRAIGHT(k->mode);
	if (!t->no_above && !t->no_left && is_clear(&k->slope, search->clear_enough)) {
		load_views(t->views, t->above, t->left, t->corner);
		Guess *const g = &guesses[count++];
		g->number = t->drawn && search->thorough ? best_of_all_angles(t->own, t->views) : near_angle(t->own, t->views, k->angle);
		find_direction(all_angles[g->number], &g->mode, &g->steps);
		g->price = price_of_mode(t, context, g->mode, g->steps);
	}
	for (int m = 0; search->predictions && m < 3; m++)
		if (m != k->mode)
			guesses[count++] = STRAIGHT(m);
	if (search->predictions && !t->no_above && !t->no_left) {
		if (search->thorough && k->mode != SMOOTH)
			guesses[count++] = STRAIGHT(SMOOTH);
		guesses[count++] = STRAIGHT(NEAREST);
	}
	if (search->predictions && count > search->predictions)
		count = keep_best(t, guesses, count, search->predictions);
	Way *best = &ways[0], *next = &ways[1];
	best->cost = INT_MAX;
	if (search->predictions) {
		/* The estimates show which predictions and kinds of transforms are close to the best ones. */
		One ones[MOST_GUESSES];
		int fours[MOST_GUESSES], least = INT_MAX;
		for (int i = 0; i < count; i++) {
			look_at_one(t, &guesses[i], &ones[i]);
			least = at_most(least, ones[i].about);
		}
		const int close = t->drawn ? INT_MAX : least + least * CLOSE_PART / 100 + CLOSE_BITS;
		for (int i = 0; i < count; i++) {
			fours[i] = ones[i].about <= close ? cost_of_four(t, &guesses[i]) : INT_MAX;
			least = at_most(least, fours[i]);
		}
		const int most = least + least * CLOSE_PART / 100 + CLOSE_BITS;
		for (int i = 0; i < count; i++)
			if (ones[i].about <= most)
				keep_one(t, &ones[i], most, best);
		for (int i = 0; i < count; i++) {
			if (fours[i] > most || !code_four(t, &guesses[i], best->cost, next))
				continue;
			Way *const worse = best;
			best = next;
			next = worse;
		}
	}
	else {
		/* The estimates choose the predictions, and whether one transform or four are clearly better. */
		One ones[2];
		int as_one = INT_MAX / 2, as_four = INT_MAX / 2, better = 0, better_four = 0;
		if (k->gain >= search->least_for_one)
			for (int i = 0; i < count; i++) {
				look_at_one(t, &guesses[i], &ones[i]);
				if (ones[i].about < as_one) {
					as_one = ones[i].about;
					better = i;
				}
			}
		Guess fours[2] = { guesses[0], guesses[1] };
		if (k->gain < search->most_for_four) {
			if (k->mode_of_four != k->mode)
				fours[0] = STRAIGHT(k->mode_of_four);
			for (int i = 0; i < count; i++) {
				const int cost = cost_of_four(t, &fours[i]);
				if (cost < as_four) {
					as_four = cost;
					better_four = i;
				}
			}
		}
		if (as_one <= as_four + SURE)
			keep_one(t, &ones[better], INT_MAX, best);
		if (as_four < as_one + SURE && code_four(t, &fours[better_four], best->cost, next))
			best = next;
	}
#undef STRAIGHT
	if (best->cost >= t->most)
		return NULL;
	if (best->split) {
		vec rows[4];
#pragma clang loop unroll(full)
		for (int i = 0; i < 4; i += 2) {
			rows[i] = zip_low32(best->pixels[i], best->pixels[i + 1]);
			rows[i + 1] = zip_high32(best->pixels[i], best->pixels[i + 1]);
		}
		store_rows(at, rows);
		memcpy(levels, best->levels, sizeof(best->levels));
		return best;
	}
	store_rows(at, best->pixels);
	best->ends[0] = code_one(t->q, (const vec *) best->levels, best->transforms[0], levels, at);
	best->ends[1] = best->ends[2] = best->ends[3] = 0;
	best->transforms[1] = best->transforms[2] = best->transforms[3] = COSINES;
	if (best->ends[0] >= 0)
		return best;
	store_rows(at, t->own);
	return NULL;
}
