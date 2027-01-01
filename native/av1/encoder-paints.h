/* Palettes for blocks of all shapes, for the smallest files
 *
 * A palette is one more prediction: each pixel has one of up to 8 colors, and transforms add what is left. The colors come from those of the block, where
 * the closest ones become one until there are few. This is included by encoder-search.h. */
#pragma once
#include "encoder-palette.h"

/* Groups of values that become one color: of the brightness, or of both other planes */
typedef struct {
	float weight, mean[2];
	float most;                  /* the largest weight of one value, and that value */
	uint8_t value[2];
} Group;

/* How much the squares of the errors grow if two groups get the same color */
INLINE float
loss_of_both(const Group *a, const Group *b)
{
	const float x = a->mean[0] - b->mean[0], y = a->mean[1] - b->mean[1];
	return a->weight * b->weight / (a->weight + b->weight) * (x * x + y * y);
}

INLINE void
join_groups(Group *a, const Group *b)
{
	const float all = a->weight + b->weight;
	for (int i = 0; i < 2; i++)
		a->mean[i] = (a->mean[i] * a->weight + b->mean[i] * b->weight) / all;
	a->weight = all;
	if (b->most > a->most) {
		a->most = b->most;
		memcpy(a->value, b->value, sizeof(a->value));
	}
}

/* The color of a group: what at least half of its pixels have, like those of a ground, or the mean. At the edge of a picture that has only one color there, a
 * group with that color has to keep it. */
INLINE int
color_of_group(const Group *g, int second)
{
	return 2 * g->most >= g->weight ? g->value[second] : (int) (g->mean[second] + 0.5f);
}

/* The weight that makes a value the color of its group */
INLINE float
weight_for_edge(const Av1 *a, int w, int h)
{
	return a->framed ? (float) (w * h) : 0;
}

/* The words for which color each pixel has, from the numbers in `places` */
STEP void
map_paint(Paint *p, int lw, int lh, int colors)
{
	const vec first = KEPT8(-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
	const int w = 1 << lw, h = 1 << lh;
	uint8_t symbols[AREA * AREA + 16], all[AREA * AREA + 16];
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x += 16) {
			const uint8_t *const at = p->places + PLACE_CORNER + y * PLACE_PITCH + x;
			const vec now = wasm_v128_load(at), edge = x ? wasm_i8x16_const_splat(0) : first;
			vec left = wasm_v128_load(at - 1), above = left, corner = left;
			if (y) {
				above = wasm_v128_load(at - PLACE_PITCH);
				left = wasm_v128_bitselect(above, left, edge);
				corner = wasm_v128_bitselect(above, wasm_v128_load(at - PLACE_PITCH - 1), edge);
			}
			vec table, other;
			const vec symbol = symbols_of(now, left, above, corner, &table, &other);
			/* Pixels at the edges have a table of their own. */
			table = y ? wasm_v128_andnot(table, edge) : wasm_i8x16_const_splat(0);
			const vec both = wasm_v128_or(wasm_i16x8_shl(table, 3), symbol);
			w > 8 ? wasm_v128_store(symbols + y * w + x, both) : w > 4 ? wasm_v128_store64_lane(symbols + y * w, both, 0) : wasm_v128_store32_lane(symbols + y * w, both, 0);
		}
	int n = 0;
	for (int line = 1; line < w + h - 1; line++)
#pragma clang loop unroll(disable)
		for (int x = at_most(line, w - 1); x >= 0 && line - x < h; x--)
			all[n++] = symbols[(line - x) * w + x];
	all[n] = 0;
	p->end_of_map = put_places(p->map, all, n, p->count, p->places[PLACE_CORNER], colors);
}

/* The numbers of all pixels of a plane by a table for their values, and what's below the table if there are two planes */
STEP void
place_pixels(const Av1 *a, Paint *p, int x, int y, int w, int h, const uint8_t *table)
{
	const uint8_t *from = original_at(a, LUMA, x, y);
	for (int v = 0; v < h; v++, from += PITCH)
#pragma clang loop unroll(disable)
		for (int u = 0; u < w; u++)
			p->places[PLACE_CORNER + v * PLACE_PITCH + u] = table[from[u]];
}

/* Finish a palette whose colors and places are known. */
STEP void
finish_paint(Av1 *a, Paint *p, int x, int y, int lw, int lh, int colors)
{
	const Finder *const s = a->search;
	static const KnownColors none = { 0 };
	const int i = colors > 0;
	p->x = x, p->y = y;
	uint32_t *to = put(p->list, AT_PALETTE_SIZE_OF_ALL + 7 * i + lw + lh - 6, p->count - 2, 7);
	to = put_colors(to, p->colors[0], p->count, y ? &s->known_above[i][(a->x + x) / 4] : &none, a->x > a->first || x ? &s->known_left[i][y / 4] : &none, i);
	p->end_of_list = i ? put_partners(to, p->colors[1], p->count) : to;
	map_paint(p, lw, lh, i);
	p->price = price_of_words(a->tables, p->list, p->end_of_list) + price_of_words(a->tables, p->map, p->end_of_map);
}

/* Palettes for the brightness of a block: with all colors if there are few, and with fewer ones. Returns how many there are. */
STEP int
find_paints(Av1 *a, int x, int y, int lw, int lh, Paint *list)
{
	const Care *const care = care_of(a);
	const int w = 1 << lw, h = 1 << lh;
	uint16_t counts[256] = { 0 };
	uint64_t known[4] = { 0 };
	const uint8_t *from = original_at(a, LUMA, x, y);
	for (int v = 0; v < h; v++, from += PITCH)
#pragma clang loop unroll(disable)
		for (int u = 0; u < w; u++) {
			counts[from[u]]++;
			known[from[u] / 64] |= (uint64_t) 1 << from[u] % 64;
		}
	int n = 0;
	for (int i = 0; i < 4; i++)
		n += __builtin_popcountll(known[i]);
	if (n < 2 || n > MOST_DIFFERENT)
		return 0;
	Group groups[MOST_DIFFERENT];
	const int edge = color_of_edge(a, LUMA, x, y, w, h);
	uint8_t last[MOST_DIFFERENT]; /* value of each group */
	n = 0;
	for (int i = 0; i < 4; i++)
		for (uint64_t rest = known[i]; rest; rest &= rest - 1, n++) {
			last[n] = 64 * i + __builtin_ctzll(rest);
			groups[n] = (Group) { counts[last[n]], { last[n], 0 }, counts[last[n]], { last[n] } };
			if (last[n] == edge)
				groups[n].most += weight_for_edge(a, w, h);
		}
	const float step = ((const int16_t *) steps_for(a, OF_LUMA, 3, 3)->step)[1], worth = PRICE_OF_ERROR(8.0f) / (step * step) * 8;
	float loss = 0, least[PAINTS];
	int found = 0;
	for (;;) {
		if (n <= MOST_COLORS) {
			/* About what this palette costs. Keep the best ones. */
			const float cost = loss * worth + (float) (n * 8 * 8) + (float) (w * h) * 0.01f * (float) care->price_of_places * (float) (n - 1);
			int at = found < care->paints ? found++ : care->paints;
			for (; at > 0 && cost < least[at - 1]; at--)
				if (at < care->paints) {
					least[at] = least[at - 1];
					list[at].count = list[at - 1].count;
					memcpy(list[at].colors, list[at - 1].colors, sizeof(list[at].colors));
					memcpy(list[at].places, list[at - 1].places, MOST_COLORS);
				}
			if (at < care->paints) {
				least[at] = cost;
				list[at].count = n;
				for (int i = 0; i < n; i++) {
					list[at].colors[0][i] = color_of_group(&groups[i], 0);
					list[at].places[i] = last[i];
				}
			}
		}
		if (n == 2)
			break;
		int best = 0;
		float smallest = loss_of_both(&groups[0], &groups[1]);
		for (int i = 1; i < n - 1; i++) {
			const float more = loss_of_both(&groups[i], &groups[i + 1]);
			if (more < smallest)
				smallest = more, best = i;
		}
		loss += smallest;
		join_groups(&groups[best], &groups[best + 1]);
		last[best] = last[best + 1];
		n--;
		for (int i = best + 1; i < n; i++)
			groups[i] = groups[i + 1], last[i] = last[i + 1];
	}
	for (int i = 0; i < found; i++) {
		Paint *const p = &list[i];
		uint8_t table[256], ends[MOST_COLORS];
		memcpy(ends, p->places, sizeof(ends));
		for (int k = 0, value = 0; k < p->count; k++)
			for (const int end = k == p->count - 1 ? 255 : ends[k]; value <= end; value++)
				table[value] = k;
		place_pixels(a, p, x, y, w, h, table);
		finish_paint(a, p, x, y, lw, lh, 0);
	}
	return found;
}

/* A palette for both colors of a block, if there are few pairs. Returns whether there is one. */
STEP int
find_color_paint(Av1 *a, int x, int y, int lw, int lh, Paint *p)
{
	const int w = 1 << lw, h = 1 << lh;
	uint16_t pairs[MOST_PAIRS];
	Group groups[MOST_PAIRS] = { 0 };
	uint8_t numbers[AREA * AREA], joined[MOST_PAIRS];
	int n = 0, all;
	for (int v = 0, last = 0; v < h; v++) {
		const uint8_t *const blue = original_at(a, BLUE, x, y + v), *const red = original_at(a, RED, x, y + v);
		for (int u = 0; u < w; u++) {
			const int pair = blue[u] << 8 | red[u];
			if (!n || pairs[last] != pair)
				for (last = 0; last < n && pairs[last] != pair; last++)
					;
			if (last == n) {
				if (n == MOST_PAIRS)
					return 0;
				pairs[n] = pair;
				groups[n++] = (Group) { 0, { blue[u], red[u] }, 0, { blue[u], red[u] } };
			}
			groups[last].weight++;
			groups[last].most++;
			numbers[v * w + u] = last;
		}
	}
	if (n < 2)
		return 0;
	all = n;
	const int edge = color_of_edge(a, BLUE, x, y, w, h);
	for (int i = 0; i < n; i++) {
		joined[i] = i;
		if (edge >= 0 && groups[i].value[0] == edge && groups[i].value[1] == a->search->edge[RED])
			groups[i].most += weight_for_edge(a, w, h);
	}
	while (n > MOST_COLORS) {
		int first = 0, second = 1;
		float smallest = loss_of_both(&groups[0], &groups[1]);
		for (int i = 0; i < n; i++)
			for (int k = i + 1; k < n; k++) {
				const float more = loss_of_both(&groups[i], &groups[k]);
				if (more < smallest)
					smallest = more, first = i, second = k;
			}
		join_groups(&groups[first], &groups[second]);
		groups[second] = groups[--n];
		for (int i = 0; i < all; i++)
			joined[i] = joined[i] == second ? first : joined[i] == n ? second : joined[i];
	}
	/* In the order of the first plane */
	uint8_t order[MOST_COLORS], places[MOST_COLORS];
	for (int i = 0; i < n; i++) {
		int at = i;
		for (; at > 0 && color_of_group(&groups[order[at - 1]], 0) > color_of_group(&groups[i], 0); at--)
			order[at] = order[at - 1];
		order[at] = i;
	}
	p->count = n;
	for (int i = 0; i < n; i++) {
		places[order[i]] = i;
		for (int k = 0; k < 2; k++)
			p->colors[k][i] = color_of_group(&groups[order[i]], k);
	}
	for (int v = 0; v < h; v++)
		for (int u = 0; u < w; u++)
			p->places[PLACE_CORNER + v * PLACE_PITCH + u] = places[joined[numbers[v * w + u]]];
	finish_paint(a, p, x, y, lw, lh, 1);
	return 1;
}

/* Predict a part of a block with a palette. x and y are its place in the plane of the superblock. */
STEP void
show_paint(const Paint *p, int second, uint8_t *to, int x, int y, int w, int h)
{
	const vec colors = wasm_v128_load64_zero(p->colors[second]);
	const uint8_t *from = p->places + PLACE_CORNER + (y - p->y) * PLACE_PITCH + x - p->x;
	for (int v = 0; v < h; v++, to += WIDE_PITCH, from += PLACE_PITCH)
		for (int u = 0; u < w; u += 16) {
			const vec row = wasm_i8x16_swizzle(colors, wasm_v128_load(from + u));
			w > 8 ? wasm_v128_store(to + u, row) : w > 4 ? wasm_v128_store64_lane(to, row, 0) : wasm_v128_store32_lane(to, row, 0);
		}
}
