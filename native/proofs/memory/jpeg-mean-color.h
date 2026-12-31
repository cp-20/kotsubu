/* Row order of the DC-only scan. A brightness token uses the
 * preceding brightness block, even between the rows of a 2x2
 * group. A color token uses the previous MCU of that color. */
#pragma once
#include "jpeg-mean-field.h"

#ifdef DC_HALVED
#define DC_CASE(w) needs((w)->per == 1 + DC_HALVED)
#else
#define DC_CASE(w)
#endif

anything(any_dc_mcu);
anything(any_dc_item);
#define DC_MCU (any_dc_mcu & 511)
#define DC_ITEM (any_dc_item & 7)
#define DC_LIGHT(w) ((w)->per == 2 ? 4 : 1)
#define DC_STRIDE(w) (DC_LIGHT(w) + 2)
#define DC_OF(w, j) ((j) < DC_LIGHT(w) || (j) >= DC_STRIDE(w) ? 0 : (j) - DC_LIGHT(w) + 1)
#define DC_AT(w, m, j) ((j) >= DC_LIGHT(w) ? (j) * (w)->mcus + (m) : \
	(w)->per == 2 ? 2 * ((m) + ((j) >> 1) * (w)->mcus) + ((j) & 1) : (m))
#define DC_MEAN(w, m, j) ((w)->blocks.means[DC_AT(w, m, j)])
#define DC_PREV(w, from, i, c, old) ((i) ? (int) DC_MEAN(w, (from) + (i) - 1, DC_LIGHT(w) - 1 + (c)) : (int16_t) (old))
#define DC_BASE(w, from, i, j, old) ((j) && (j) < DC_LIGHT(w) ? DC_MEAN(w, (from) + (i), (j) - 1) : \
	DC_PREV(w, from, i, DC_OF(w, j), old))
#define DC_WRITTEN(w, from, n, end, old) (DC_MCU >= (n) || DC_MCU >= (end) || DC_ITEM >= DC_STRIDE(w) || \
	MEAN_CORRECT((w)->tokens + DC_MCU * DC_STRIDE(w) + DC_ITEM, DC_OF(w, DC_ITEM) != 0, \
		DC_BASE(w, from, DC_MCU, DC_ITEM, old), DC_MEAN(w, (from) + DC_MCU, DC_ITEM)))
#define DC_PRIOR(w, from, i, s, c, v, k) (wasm_i16x8_extract_lane(v, k) == DC_PREV(w, from, i, c, (s)->before[c]))
#define DC_AFTER(w, from, n, s, c) ((s)->before[c] == DC_MEAN(w, (from) + (n) - 1, DC_LIGHT(w) - 1 + (c)))
