/* What the package does between a source and its result, for judge.mjs: the weights for
 * smaller pictures, and the planes for which the levels of a lossy WebP file stand. */
#include <emscripten.h>
#include <stdlib.h>
/* Two headers have a Pair. */
#define Pair CodePair
#include "../../vp8/encoder.c"
#undef Pair
#include "../../areas.h"
#include "../../resize.h"
#include "judge.h"

/* How many pixels go into one block before Lanczos, in a row or in a column */
EMSCRIPTEN_KEEPALIVE int
block_side(int w, int h, int out_w, int out_h, int down)
{
	const PixelBlock block = resize_block(w, h, out_w, out_h);
	return down ? block.h : block.w;
}

/* The weights for all new samples, and for blocks of so many pixels */
EMSCRIPTEN_KEEPALIVE uint8_t *
weights(int kernel, int from, int to, int most, int side)
{
	Pair *table;
	int pairs;
	if (kernel == LANCZOS) {
		const Lanczos axis = blocks_axis(from, to, 0, side, most);
		from = axis.from;
		pairs = lanczos_table(&axis, &table);
	}
	else {
		const Areas axis = areas_axis(from, to, kernel == TWO_POINTS, most);
		pairs = areas_table(&axis, &table);
	}
	Evidence b = { 0 };
	put_table(&b, table, pairs, from, to);
	free(table);
	return finish_block(&b);
}

/* The step for waves of brightness at this quality. An animation leaves out changes that are small next to it. */
EMSCRIPTEN_KEEPALIVE int
step(int quality)
{
	return vp8_step(quality);
}

/* The planes of a picture in complete macroblocks: brightness, then both colors. Like for vp8_add(), alpha is NULL if
 * all pixels are opaque, and frames of an animation are `moving`. */
EMSCRIPTEN_KEEPALIVE uint8_t *
planes(const uint8_t *bgra, const uint8_t *alpha, int w, int h, int moving)
{
	/* Where each sample of a macroblock goes in its planes */
	uint8_t bright[256], color[128], light[256], places[128];
	Blocks b;
	for (int i = 0; i < 256; i++)
		bright[i] = i;
	for (int i = 0; i < 128; i++)
		color[i] = i;
	import_planes(&b, bright, color, color + 64, 16);
	memcpy(light, b.luma, 256);
	memcpy(places, b.chroma, 128);

	const int columns = (w + 15) / 16, rows = (h + 15) / 16, stride = 16 * columns;
	uint8_t *const y = calloc(VP8_PLANES(w, h), 1), *const u = y + VP8_BRIGHTNESS(w, h), *const v = u + VP8_BRIGHTNESS(w, h) / 4;
	if (!y)
		abort();
	const Picture s = { .bgra = bgra, .alpha = alpha, .moving = moving, .stride = 4 * w, .width = w, .height = h, .bytes = (size_t) 4 * w * h, .alpha_bytes = (size_t) w * h };
	for (int row = 0; row < rows; row++) {
		Unseen unseen[COLUMNS] = { 0 };
		Strip strip;
		if (!strip_of(&s, row, &strip))
			abort();
		if (alpha)
			find_unseen(&strip, unseen);
		for (int column = 0; column < columns; column++) {
			load_pixels(&b, &strip, column, unseen[column] & UNSEEN_CLEAR);
			for (int i = 0; i < 256; i++)
				y[(16 * row + light[i] / 16) * stride + 16 * column + light[i] % 16] = ((const uint8_t *) b.luma)[i];
			for (int i = 0; i < 128; i++) {
				const int at = places[i] % 64;
				(places[i] < 64 ? u : v)[(8 * row + at / 8) * (stride / 2) + 8 * column + at % 8] = ((const uint8_t *) b.chroma)[i];
			}
		}
	}
	return y;
}
