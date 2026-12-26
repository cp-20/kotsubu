/* The predictions of lossless WebP pictures: https://www.rfc-editor.org/rfc/rfc9649#section-4.1
 * A pixel is predicted from its neighbours on the left, above, above left and above
 * right. The data only has the differences. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "lines.h"
#include "vp8l-colors.h"
#include "vp8l-rows.h"

/* So many rows are computed together. */
enum { PREDICTED_ROWS = 8 };

/* Compute `count` rows from y on, a multiple of 8. They follow the row `above`, which has
 * the last results, unless y is 0. The start of each one is `stride` bytes behind the one
 * before. All of the 8 rows can change, and the one above them. There is a mode for each
 * tile of 1 << shift pixels, and the next line of tiles has the next `across` modes.
 *
 * Each byte is negated in the data, and inverted in the results. In this form, the
 * averages, which round down, are the ones of the processor, which round up. */
void undo_predictions(uint8_t *above, size_t stride, int w, int y, int count, const uint8_t *modes, int across, int shift)
PROMISE(
	needs(ROW_SIZE(w, stride) && object(above, (1 + PREDICTED_ROWS) * stride))
	needs(count >= 1 && count <= MOST_ROWS_TOGETHER && y % PREDICTED_ROWS == 0 && TILES_RIGHT(w, y, count, across, shift))
	needs(PRODUCT(TILE_LINES(y, count, shift), across) <= 1 << 25 && object(modes, PRODUCT(TILE_LINES(y, count, shift), across)))
	writes(whole(above))
);
