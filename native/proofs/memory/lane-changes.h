/* Recovery of the DC differences in an arbitrary group of MCUs. A
 * watched block may be in any of the groups of eight, or the short tail.
 * The narrow path uses the table, the wide one adjacent running sums.
 * LONG_CHANGE in either path asks for the code at the block's first bit. */
#pragma once

anything(any_lane_delta);
#define DELTA_AT(n) ((uint32_t) any_lane_delta < (uint32_t) (n) ? (uint32_t) any_lane_delta : 0)
#define DELTA_REST(x) ((x) >> AT_SEEN & (TABLE - 1))
#define DELTA_PART(old, i) (out[DELTA_AT(n)] == (DELTA_AT(n) % parts == part && DELTA_AT(n) < (i) ? \
	changes[DELTA_REST(list[DELTA_AT(n)])] : old(out[DELTA_AT(n)])))
#define DELTA_FULL(from, n) lane_lists[(from) + DELTA_AT(n)]
#define DELTA_SLOT(n) (lanes.tables[DELTA_AT(n) % lanes.parts & 15] & 1)
#define DELTA_SHORT(from, n) (((const int16_t *) (lane_steps + 8 * TABLE))[DELTA_SLOT(n) * TABLE + DELTA_REST(DELTA_FULL(from, n))])
#define DELTA_SUM(i) ((uint16_t) (lane_lists[i] >> WIDE_SUM))
#define DELTA_WIDE(from, n) ((int16_t) (DELTA_SUM((from) + DELTA_AT(n) + 1) - DELTA_SUM((from) + DELTA_AT(n))))
#define DELTA_VECTOR(v, k) wasm_i16x8_extract_lane(v, (k) & 7)
#define DELTA_LIVE(v, i, j) ((uint32_t) (j) - (i) >= 8 || (uint16_t) DELTA_VECTOR(v, (uint32_t) (j) - (i)) == DELTA_SUM(from + (j)))
#define DELTA_STILL(v, i) (DELTA_LIVE(v, i, DELTA_AT(n)) && DELTA_LIVE(v, i, DELTA_AT(n) + 1))
#define DELTA_BIT(x) (FIRST_PLACE - ITEM_PLACE(x, LANES_WIDE))
#define DELTA_TABLE(x) PART_DC(lane_part[X_BLOCK(x, LANES_WIDE)])
#define DELTA_WINDOW(x) LANE_WINDOW((LANE_TOP - 64 - DELTA_BIT(x)) & PLACE_MASK)
#define DELTA_EXTEND(bits, size) EXTENDED(EXTRA(bits, said.length, size), (int) (size))
#define DELTA_SYMBOL(c, bits, v) (!SAID(c, bits) || SAID_SYMBOL(c, bits) > MOST_DC || (v) == DELTA_EXTEND(bits, SAID_SYMBOL(c, bits)))
#define DELTA_LONG(x, v) (DELTA_BIT(x) > LANE_TOP - 64 || DELTA_SYMBOL(DELTA_TABLE(x), DELTA_WINDOW(x), v))
#define DELTA_RIGHT(x, raw, v) ((raw) == LONG_CHANGE ? DELTA_LONG(x, v) : (v) == (raw))
#define DELTA_FOUND(found) ((found) >> (watch & 7) & 1)
#define DELTA_BATCH(old, found) (watch >= 8 || watch >= (uint32_t) n || (DELTA_VECTOR(changes, watch) == LONG_CHANGE ? \
	DELTA_FOUND(found) || DELTA_LONG(lane_lists[from + (watch & 7)], out[watch & 7]) : \
	!DELTA_FOUND(found) && out[watch & 7] == old(out[watch & 7])))
