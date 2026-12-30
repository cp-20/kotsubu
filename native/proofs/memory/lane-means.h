/* The first coefficients after the lane differences have been recovered.
 * Each position is checked against its immediate predecessor, including
 * the transition to the next MCU. This characterizes the whole prefix,
 * without choosing a group length or unrolling it. */
#pragma once

anything(any_lane_mean);
anything(any_lane_address);

#define CHANGE_END ((n - 1) * parts + blocks)
#define CHANGE_INDEX ((unsigned) any_lane_mean < (unsigned) CHANGE_END ? (int) any_lane_mean : 0)
#define CHANGE_PRIOR(k) (!(k) ? 0 : (k) % parts ? (k) - 1 : (k) - parts + blocks - 1)
#define CHANGE_BASE(k, initial) ((k) ? changes[CHANGE_PRIOR(k)] : (int16_t) (initial))
#define CHANGE_CHAIN(was, initial, first, end, k) (changes[k] == \
	((k) < (first) || (k) >= (end) || (k) % parts >= blocks ? was(changes[k]) : \
	(int16_t) (CHANGE_BASE(k, initial) + was(changes[k]))))
#define CHANGE_SAME(was, first, k) ((k) >= (first) || changes[CHANGE_PRIOR(k)] == was(changes[CHANGE_PRIOR(k)]))

/* Within one component row, the only places that can change are the
 * first levels of these blocks. Thus the other column of a pair, the
 * AC coefficients and the blocks outside the run are all left alone. */
#define MEAN_BLOCK ((unsigned) any_lane_mean < (unsigned) n ? (int) any_lane_mean : 0)
#define MEAN_AT(i) ((const int16_t *) row)[FIRST_OF(i, scale, x, step)]
#define MEAN_SOURCE(i) from[(i) * parts]
#define MEAN_BASE(i, initial) ((i) ? MEAN_AT((i) ? (i) - 1 : 0) : (int16_t) (initial))
#define MEAN_CHAIN(initial, end) (MEAN_BLOCK >= (end) || MEAN_AT(MEAN_BLOCK) == \
	(int16_t) (MEAN_BASE(MEAN_BLOCK, initial) + MEAN_SOURCE(MEAN_BLOCK)))
#define MEAN_COPY(end) (MEAN_BLOCK >= (end) || MEAN_AT(MEAN_BLOCK) == MEAN_SOURCE(MEAN_BLOCK))
#define ROW_LEVEL ((uint32_t) any_lane_address < (uint32_t) stride << (2 * scale) ? (uint32_t) any_lane_address : 0)
#define ROW_COLUMN (ROW_LEVEL >> (2 * scale))
#define MEAN_TOUCHED(end) (!(ROW_LEVEL & ((1u << (2 * scale)) - 1)) && ROW_COLUMN >= (unsigned) x && \
	ROW_COLUMN < (unsigned) (x + (end) * step) && !((ROW_COLUMN - x) & (step - 1)))
#define MEAN_UNTOUCHED(was, end) (MEAN_TOUCHED(end) || ((const int16_t *) row)[ROW_LEVEL] == was(((const int16_t *) row)[ROW_LEVEL]))

/* The four-MCU path packs the luma predictor in eight equal halves,
 * and a pair of chroma predictors in each word. The four sums can be
 * checked in their actual rows before the next component is written. */
#define FOUR_HALF(v, i) ((uint16_t) wasm_i16x8_extract_lane(v, i))
#define FOUR_SPLAT(v) (FOUR_HALF(v, 0) == FOUR_HALF(v, 2) && FOUR_HALF(v, 0) == FOUR_HALF(v, 4) && FOUR_HALF(v, 0) == FOUR_HALF(v, 6) && \
	FOUR_HALF(v, 1) == FOUR_HALF(v, 3) && FOUR_HALF(v, 1) == FOUR_HALF(v, 5) && FOUR_HALF(v, 1) == FOUR_HALF(v, 7))
/* The eight lanes continue one or two independent modular sums. */
#define PLUS_HALF(j, by) (FOUR_HALF(returned, j) == (uint16_t) (before(wasm_i16x8_extract_lane(v, j)) + \
	((j) < (by) ? before(wasm_i16x8_extract_lane(*last, j)) : FOUR_HALF(returned, ((j) - (by)) & 7))))
#define PLUS_EIGHT(by, splat) (!splat(before(*last)) || (PLUS_HALF(0, by) && PLUS_HALF(1, by) && PLUS_HALF(2, by) && PLUS_HALF(3, by) && \
	PLUS_HALF(4, by) && PLUS_HALF(5, by) && PLUS_HALF(6, by) && PLUS_HALF(7, by)))
#define EIGHT_SPLAT(v) (FOUR_SPLAT(v) && FOUR_HALF(v, 0) == FOUR_HALF(v, 1))
#define FOUR_ADDED(now, prior, k) ((int16_t) (now) == (int16_t) ((int) (prior) + (int) in[k]))
#define FOUR_PREV(j) ((j) ? (j) - 1 : 0)
#define FOUR_PLANE(row, j, k, base, c) (FOUR_ADDED((row)[i + (j)], (j) ? (row)[i + FOUR_PREV(j)] : (base), (j) * parts + (k)) && \
	(uint16_t) (row)[i + 3] == FOUR_HALF(last_colors, c))
#define FOUR_TOP(j, side) top[2 * (i + (j)) + (side)]
#define FOUR_BOTTOM(j, side) bottom[2 * (i + (j)) + (side)]
#define FOUR_TAIL(j) (parts == 6 ? FOUR_BOTTOM(j, 1) : FOUR_TOP(j, 1))
#define FOUR_LIGHT(j, base) (FOUR_ADDED(FOUR_TOP(j, 0), (j) ? FOUR_TAIL(FOUR_PREV(j)) : (base), (j) * parts) && \
	FOUR_ADDED(FOUR_TOP(j, 1), FOUR_TOP(j, 0), (j) * parts + 1) && (parts != 6 || \
	(FOUR_ADDED(FOUR_BOTTOM(j, 0), FOUR_TOP(j, 1), (j) * parts + 2) && FOUR_ADDED(FOUR_BOTTOM(j, 1), FOUR_BOTTOM(j, 0), (j) * parts + 3))) && \
	(uint16_t) FOUR_TAIL(3) == FOUR_HALF(last, 0))
#define FOUR_ROWS_APART (parts == 4 || p->row + 16 <= below->row || below->row + 16 <= p->row)
#define FOUR_COLORS_APART (p->component != color[0].component && p->component != color[1].component && color[0].component != color[1].component)
