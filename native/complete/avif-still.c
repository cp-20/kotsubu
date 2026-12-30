/* Still AVIF files for JavaScript: writeAvif() in sequence.mjs calls these in their order here. Our own encoder makes them,
 * so nothing of the libraries in this module works for them. */
#include "../avif-writer.h"
#include "../geometry.h"
#include "../options.h"
#include <emscripten/emscripten.h>
#include <stdlib.h>

enum { MOST_BYTES = 12 << 20 };

static struct {
	uint8_t *pixels;
	int width, height;
	enum AvifInput input;
	Output out;
} still;

/* Where the pixels or planes go, or NULL if the picture is too large */
EMSCRIPTEN_KEEPALIVE
uint8_t *
still_pixels(int width, int height, enum AvifInput input)
{
	if (width < 1 || height < 1 || width > 8192 || height > 8192 || width * height > MOST_RESULT)
		return NULL;
	still.width = width;
	still.height = height;
	still.input = input;
	return still.pixels = malloc(avif_input_size(width, height, input));
}

/* The file, or NULL if memory runs out. The pixels are free after this. `ways` are the options, see options.h: pixels only
 * lose colors if the caller wants that. */
EMSCRIPTEN_KEEPALIVE
const Output *
still_write(int quality, int ways)
{
	const int halved = still.input == AVIF_PIXELS ? COLORS_IN(ways) == COLORS_SIMPLE : still.input == AVIF_HALVED;
	const AvifSettings settings = { .width = still.width, .height = still.height, .quality = quality, .input = still.input, .halved = halved, .frames = 1, .plays = 1,
		.fast = EFFORT_IN(ways) == EFFORT_FAST };
	AvifWriter *const w = avif_new(&settings);
	/* The file of a larger picture without a loss could need too many bytes. */
	const int fits = quality < 100 || still.width * still.height <= MOST_LOSSLESS;
	const int complete = fits && w && avif_add(w, still.pixels, NULL, 1) && avif_finish(w, &still.out) && still.out.size <= MOST_BYTES;
	avif_free(w);
	free(still.pixels);
	still.pixels = NULL;
	return complete ? &still.out : NULL;
}

EMSCRIPTEN_KEEPALIVE
void
still_free(void)
{
	output_clear(&still.out);
}
