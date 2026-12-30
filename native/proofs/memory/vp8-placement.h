/* One definition of the layout used by the reader, the compiled checks and
 * Vp8PlacementFollowed.lean. The two products are bytes to the selected
 * macroblock row and the number of bytes in one line times the number of rows of blocks, respectively. */
#pragma once
#include <stdint.h>

#define VP8_PUT_PLACE(row_bytes, x) (16 * (row_bytes) + 16 * (uint32_t) (x))
#define VP8_PUT_COLOR(row_bytes, plane_bytes, x) (16 * (plane_bytes) + 4 * (row_bytes) + 8 * (uint32_t) (x))
#define VP8_PUT_APART(plane_bytes) (4 * (plane_bytes))
#define VP8_AT_OFFSETS(place, color, apart, stride, row_bytes, plane_bytes, x, step) \
	((place) == VP8_PUT_PLACE(row_bytes, x) && (color) == VP8_PUT_COLOR(row_bytes, plane_bytes, x) && \
	(apart) == VP8_PUT_APART(plane_bytes) && (stride) == (step))

#ifdef VP8_LAYOUT_WORDS
/* VP8_GETS_PLACE with the two products evaluated. */
static uint32_t
vp8_says_offsets(uint32_t place, uint32_t color, uint32_t apart, uint32_t stride,
	uint32_t row_bytes, uint32_t plane_bytes, uint32_t x, uint32_t step)
{
	return VP8_AT_OFFSETS(place, color, apart, stride, row_bytes, plane_bytes, x, step);
}

/* The samples read or written by put_smoothed fit three disjoint ranges.
 * Count four rows before the top edge, including the row only read. */
static uint32_t
vp8_says_room(uint32_t pointer, uint32_t place, uint32_t color, uint32_t apart, uint32_t half, uint32_t left, uint32_t above)
{
	const uint32_t stride = 2 * half;
	const uint32_t start = above ? 4 * stride : left ? 4 : 0;
	const uint32_t other = above ? 4 * half : left ? 4 : 0;
	return half >= 16 && half <= 16384 && place <= 1u << 30 && color <= 1u << 30 && apart <= 1u << 30 &&
		place >= start && color >= place + 15 * stride + 16 + other && apart >= 7 * half + 8 + other &&
		(uint64_t) pointer + color + apart + 7 * half + 8 <= (1ull << 32);
}
#endif
