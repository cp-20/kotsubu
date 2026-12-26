/* The samples for which the levels of a JPEG file stand, for judge.mjs. The writer's own code
 * makes them. */
#include <emscripten.h>
#include "../../jpeg-writer.c"

/* Brightness, then both colors. Each has complete squares of 8 × 8 samples. */
EMSCRIPTEN_KEEPALIVE uint8_t *
jpeg_planes(uint8_t *bgra, int w, int h, int quality)
{
	const JpegSettings settings = { .width = w, .height = h, .quality = quality };
	Writer *const writer = new_writer(&settings, bgra, NULL);
	uint8_t *const all = malloc(3 * ROUND16(w) * ROUND16(h));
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
	drop_writer(writer);
	return all;
}
