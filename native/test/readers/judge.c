/* What the package does between a source and its result, for judge.mjs: the weights for
 * smaller pictures, and the planes for which the levels of a lossy WebP file stand. */
#include <emscripten.h>
#include <stdlib.h>
/* Two headers have a Pair. */
#define Pair CodePair
#include "../../vp8/encoder.c"
#undef Pair
#include "../../areas.h"
#include "../../lanczos.h"

/* The weights for each new sample, as proofs/Judge.lean reads them: the first old one, how
 * many there are, and one for each of them. The number of values is in front of all.
 * `kernel` is 0 for averages, 1 for Lanczos, and 2 for two points. */
EMSCRIPTEN_KEEPALIVE int32_t *
weights(int kernel, int from, int to, int most)
{
	Pair *table;
	int pairs;
	if (kernel == 1) {
		const Lanczos axis = lanczos_axis(from, to, 8 * from, 8 * to, 0, most);
		pairs = lanczos_table(&axis, &table);
	}
	else {
		const Areas axis = areas_axis(from, to, kernel == 2, most);
		pairs = areas_table(&axis, &table);
	}
	int32_t *const all = pairs ? calloc((size_t) to * (from + 2) + 1, sizeof(int32_t)) : NULL;
	int32_t *const row = malloc(sizeof(int32_t) * (from + 1));
	if (!all || !row)
		abort();
	int32_t *out = all + 1;
	for (int i = 0; i < to; i++) {
		int first = from, end = 0;
		memset(row, 0, sizeof(int32_t) * (from + 1));
		for (const Pair *p = table + i * pairs; p < table + (i + 1) * pairs; p++)
			for (int k = 0; k < 2; k++) {
				const int at = p->offset + k;
				if (!p->weight[k])
					continue;
				row[at] += p->weight[k];
				first = at < first ? at : first;
				end = at >= end ? at + 1 : end;
			}
		*out++ = first;
		*out++ = end - first;
		for (int j = first; j < end; j++)
			*out++ = row[j];
	}
	all[0] = out - all - 1;
	free(row);
	free(table);
	return all;
}

/* The planes of a picture in complete macroblocks: brightness, then both colors */
EMSCRIPTEN_KEEPALIVE uint8_t *
planes(const uint8_t *bgra, const uint8_t *alpha, int w, int h)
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
	for (int row = 0; row < rows; row++) {
		const int height = h - 16 * row < 16 ? h - 16 * row : 16;
		const Strip s = { .bgra = bgra + 64 * w * row, .alpha = alpha + 16 * w * row, .stride = 4 * w, .width = w, .height = height };
		for (int column = 0; column < columns; column++) {
			if (!import_macroblock(&b, &s, column))
				continue;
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
