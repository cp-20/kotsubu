/* The samples for which the levels of a JPEG file stand, for judge.mjs. The writer's own code
 * makes them. */
#include <emscripten.h>
#include "../../jpeg-writer.c"
#include "../jpeg-behind.h"

/* How far white and black samples of a plane of brightness are behind these. Both sides are whole
 * squares of 8 × 8 samples, and `behind` has no gaps between its rows. */
void
plane_behind(const uint8_t *plane, int stride, int across, int down, int quality, uint8_t *behind)
{
	for (int y = 0; y < down; y += SIDE)
		for (int x = 0; x < across; x += SIDE) {
			int8_t block[SQUARE];
			block_behind(plane + y * stride + x, stride, quality, block);
			for (int i = 0; i < SQUARE; i++)
				behind[(y + i / SIDE) * across + x + i % SIDE] = abs(block[i]);
		}
}

/* Brightness, then both colors. Each has complete squares of 8 × 8 samples. The last plane is as
 * large as the first one, and says how far its white and black samples are behind these. */
EMSCRIPTEN_KEEPALIVE uint8_t *
jpeg_planes(uint8_t *bgra, int w, int h, int quality)
{
	const JpegSettings settings = { .width = w, .height = h, .quality = quality };
	Writer *const writer = new_writer(&settings, bgra, NULL);
	uint8_t *const all = malloc(4 * ROUND16(w) * ROUND16(h));
	if (!writer || !all)
		abort();
	uint8_t *plane[COMPONENTS] = { all };
	int across[COMPONENTS], down[COMPONENTS];
	for (int i = 0; i < COMPONENTS; i++) {
		const int per = i ? writer->per : 1;
		across[i] = (w + SIDE * per - 1) / (SIDE * per) * SIDE;
		down[i] = (h + SIDE * per - 1) / (SIDE * per) * SIDE;
		if (i)
			plane[i] = plane[i - 1] + across[i - 1] * down[i - 1];
	}
	for (int row = 0; row < writer->rows; row++) {
		fill_strip(writer, row);
		for (int i = 0; i < COMPONENTS; i++) {
			const int rows = i ? SIDE : SIDE * writer->per;
			for (int y = 0; y < rows && row * rows + y < down[i]; y++)
				memcpy(plane[i] + (row * rows + y) * across[i], writer->strip[i] + y * writer->stride[i], across[i]);
		}
	}
	plane_behind(all, across[0], across[0], down[0], quality, plane[2] + across[2] * down[2]);
	drop_writer(writer);
	return all;
}
