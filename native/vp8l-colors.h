/* Transforms of lossless WebP pictures which change the colors of single pixels:
 * https://www.rfc-editor.org/rfc/rfc9649#section-4
 * Unless something else is written there, up to 3 pixels behind the end of each row are
 * read and change. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "lines.h"
#include "vp8l-rows.h"

/* What a tile adds: green to blue and red, and then the new red to blue. These are
 * factors with 8 bits behind the point. */
typedef struct {
	int16_t green_to_blue, green_to_red, red_to_blue, zero;
} CrossColor;

CrossColor cross_color(uint32_t pixel)
PROMISE(needs(1) writes());

/* A line has `across` tiles with 1 << shift pixels. */
typedef struct {
	const CrossColor *tiles;
	int across, shift;
} CrossTiles;
/* In promises: there are tiles for `count` rows from y on. */
#define TILE_LINES(y, count, shift) ((((y) + (count) - 1) >> (shift)) + 1)
#define TILES_RIGHT(w, y, count, across, shift) ((shift) >= 2 && (shift) <= 9 && (across) >= 1 && (across) <= 1 << 12 && (w) <= (across) << (shift) && \
	(y) >= 0 && (y) <= (VP8L_MOST_SIDE) - (count))
#define CROSS_RIGHT(cross, w, y, count) (object(cross, sizeof(CrossTiles)) && TILES_RIGHT(w, y, count, (cross)->across, (cross)->shift) && \
	PRODUCT(TILE_LINES(y, count, (cross)->shift), (cross)->across) <= 1 << 25 && \
	object((cross)->tiles, sizeof(CrossColor) * PRODUCT(TILE_LINES(y, count, (cross)->shift), (cross)->across)))

/* What the first step can do at its end */
typedef enum { NO_CHANGE, NEGATE, ADD_GREEN } Last;

/* The first step for `count` rows from y on: copy the pixels, and add cross colors
 * unless `cross` is NULL. The bytes can also come in the order green, red, blue, alpha.
 * Both places can be the same. */
void take_colors(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int y, int count,
	const CrossTiles *cross, int reorder, Last last)
PROMISE(
	needs(RESULT_ROWS(to, stride, w, count))
	needs(from_stride == stride ? points(from, to) : INPUT_ROWS(from, from_stride, 4 * w, count))
	needs(cross ? CROSS_RIGHT(cross, w, y, count) : missing(cross))
	writes(whole(to))
);

/* The first step if there are only the green bytes. Everything else is constant. */
void take_green(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int count, uint32_t constant)
PROMISE(
	needs(RESULT_ROWS(to, stride, w, count) && INPUT_ROWS(from, from_stride, w, count))
	writes(whole(to))
);

/* The first step if these are numbers of colors. Each byte has 1 << shift pixels. Up to
 * 15 pixels behind the end of each row are written, and as many as fit into 16 bytes
 * are read. For a single row, the numbers can also be at the end of this row. The
 * stride is 0 then. */
#define NUMBERS_SIZE(w, shift) (((w) + (1 << (shift)) - 1) >> (shift))
void look_up_colors(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int count, const uint32_t *colors, int shift)
PROMISE(
	needs(shift >= 0 && shift <= 3 && RESULT_ROWS(to, stride, w, count))
	needs(from_stride ? INPUT_ROWS(from, from_stride, NUMBERS_SIZE(w, shift), count) :
		count == 1 && within(to, from, to + stride - 16 - NUMBERS_SIZE(w, shift)))
	needs(object(colors, 1024))
	writes(whole(to))
);

/* The same if only the green parts of the colors matter. These are single bytes. */
void look_up_levels(uint8_t *to, size_t stride, const uint8_t *from, size_t from_stride, int w, int count, const uint32_t *colors, int shift)
PROMISE(
	needs(shift >= 0 && shift <= 3 && RESULT_ROWS(to, stride, w, count) && INPUT_ROWS(from, from_stride, NUMBERS_SIZE(w, shift), count))
	needs(object(colors, 1024))
	writes(whole(to))
);

/* Move the green bytes of a row together. It reads and changes up to 15 pixels behind the
 * end. */
void keep_green(uint8_t *row, int w)
PROMISE(
	needs(w >= 1 && w <= VP8L_MOST_SIDE && object(row, 4 * w + ROW_SLACK))
	writes(whole(row))
);

/* Subtract all bytes from 0 or 255. */
void subtract_colors(uint8_t *rows, size_t stride, int w, int count, int from)
PROMISE(needs(RESULT_ROWS(rows, stride, w, count)) writes(whole(rows)));

/* Add green to blue and red. The bytes can be inverted, but not those of the result. */
void add_green(uint8_t *rows, size_t stride, int w, int count, int inverted)
PROMISE(needs(RESULT_ROWS(rows, stride, w, count)) writes(whole(rows)));
