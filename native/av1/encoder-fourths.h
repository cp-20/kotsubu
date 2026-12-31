/* 8 x 8 pixels as four blocks, each with a prediction of its own
 *
 * Letters and thin lines can go in another direction in each corner. Four transforms with one prediction can't follow that. Such small blocks
 * have no palettes and no steps between the directions, sections 5.11.7 and 5.11.42. */
#pragma once
#include "encoder-tries.h"

enum { MOST_FOR_FOURTH = 11 };   /* predictions */

/* The predictions that such a block can have, without their prices. Only straight ones don't need pixels on both sides. */
STEP int
list_for_fourth(int no_above, int no_left, Guess list[MOST_FOR_FOURTH])
{
	static const uint8_t modes[] = { FLAT, FROM_ABOVE, FROM_LEFT, SMOOTH, NEAREST };
	const int straight = no_above | no_left;
	int count = 0;
	for (int i = 0; i < (straight ? 3 : 5); i++)
		list[count++] = (Guess) { modes[i], 0, -1, 0 };
	/* Each mode has 7 angles, and the one in the middle has no steps. */
	for (int i = 3; i < ANGLES && !straight; i += 7) {
		Guess g = { .number = i };
		find_direction(all_angles[i], &g.mode, &g.steps);
		if (g.mode != FROM_ABOVE && g.mode != FROM_LEFT)
			list[count++] = g;
	}
	return count;
}

/* The best way for quarter number i of a block, if `done` are the ones before it, and `at` is the table for its mode. The quarter gets what
 * decoders see. Returns the end of the levels, or a negative number if the fast functions can't be used. */
STEP int
code_fourth(const Trial *t, vec *done, int i, int at, const Guess *list, int count, Guess *found, uint8_t *transform, int16_t *levels)
{
	/* What they leave of the quarter, first with an estimate. Only the ones close to the best get exact prices. */
	struct {
		int prices[MOST_KINDS], abouts[MOST_KINDS];
		uint8_t kinds[MOST_KINDS];
		vec guess, waves[MOST_KINDS][2], x[MOST_KINDS];
	} ways[MOST_FOR_FOURTH];
	int least = INT_MAX;
	for (int m = 0; m < count; m++) {
		const Guess *const g = &list[m];
		vec waves[MOST_KINDS][4];
		const int price = PRICE_OF_NAME(price_in(t->tables, at, g->mode, MODES));
		load_kinds(t, g, 2, ways[m].kinds, ways[m].prices);
		const vec guess = ways[m].guess = guess_quarter(t, done, g, i), own[2] = { t->quarters[i], t->quarters[i] }, same[2] = { guess, guess };
		waves_of_quarters(own, same, ways[m].kinds, t->kinds, waves);
		for (int k = 0; k < t->kinds; k++) {
			ways[m].waves[k][0] = waves[k][0], ways[m].waves[k][1] = waves[k][1];
			ways[m].x[k] = eighths(waves[k][0], waves[k][1], t->q[quantizer_of(ways[m].kinds[k])][0].cost);
			ways[m].prices[k] += price;
			ways[m].abouts[k] = ways[m].prices[k] + sum16(pairs_of(cost_of_eighths(ways[m].x[k])));
			least = at_most(least, ways[m].abouts[k]);
		}
	}
	const int most = least + least * CLOSE_PART / 100 + CLOSE_BITS;
	int mode = 0, kind = 0;
	least = INT_MAX;
	for (int m = 0; m < count; m++)
		for (int k = 0; k < t->kinds; k++) {
			if (ways[m].abouts[k] > most)
				continue;
			const int lines = is_lines(ways[m].kinds[k]), cost = ways[m].prices[k] + price4(ways[m].x[k], &t->prices->of[0][lines], lines);
			if (cost < least) {
				least = cost;
				mode = m;
				kind = k;
			}
		}
	*found = list[mode];
	*transform = ways[mode].kinds[kind];
	return code_quarter(t->q, ways[mode].waves[kind], *transform, ways[mode].guess, levels, &done[i]);
}
