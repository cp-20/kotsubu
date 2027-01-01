/* Still AVIF files for JavaScript: writeAvif() in sequence.mjs calls these in their order here. Our own encoder makes them. */
#include "../avif-look.h"
#include "../avif-writer.h"
#include "../geometry.h"
#include "../options.h"
#include <emscripten/emscripten.h>
#include <stdlib.h>

enum { MOST_BYTES = 12 << 20 };

/* What the search for the smallest files takes for each pixel of a photo, in ms on Cloudflare. Who wants them within a shorter time gets the best file
 * without it. Cloudflare stops everything after 30 s, and some pictures take longer than usual, so it's never more than 10 s. */
#define SEARCH_TIME 1.3e-3f
#define MOST_SEARCH_TIME 1e4f

static int
has_time_for_search(int pixels, int time)
{
	const float most = time == NO_LIMIT ? MOST_SEARCH_TIME : __builtin_fminf((float) time / 10, MOST_SEARCH_TIME);
	return SEARCH_TIME * (float) pixels <= most;
}

static struct {
	uint8_t *pixels;
	int width, height;
	enum AvifInput input;
	size_t colors_size;
	Output out;
} still;

/* Where the pixels or planes go, or NULL if the picture is too large. Behind them, there is room for the bytes that say what the colors mean, see
 * avif-writer.h. */
EMSCRIPTEN_KEEPALIVE
uint8_t *
still_pixels(int width, int height, enum AvifInput input, size_t colors_size)
{
	if (width < 1 || height < 1 || width > 8192 || height > 8192 || width * height > MOST_RESULT)
		return NULL;
	still.width = width;
	still.height = height;
	still.input = input;
	still.colors_size = colors_size;
	return still.pixels = malloc(avif_input_size(width, height, input) + colors_size);
}

/* The file, or NULL if memory runs out. The pixels are free after this. `ways` are the options, see options.h: pixels only
 * lose colors if the caller wants that. `both` is the quality, and how dense the screen is. */
EMSCRIPTEN_KEEPALIVE
const Output *
still_write(int both, int ways)
{
	int quality = QUALITY_IN(both);
	const int halved = still.input == AVIF_PIXELS ? COLORS_IN(ways) == COLORS_SIMPLE : still.input == AVIF_HALVED;
	static const enum LookInput inputs[] = { [AVIF_PIXELS] = LOOK_RGBA, [AVIF_HALVED] = LOOK_HALVED, [AVIF_WHOLE] = LOOK_WHOLE };
	const int searched = EFFORT_IN(ways) == EFFORT_SMALL && has_time_for_search(still.width * still.height, TIME_IN(ways));
	if (LOOK_IN(ways) && quality < 100)
		quality = avif_quality(&(Looks) { still.pixels, inputs[still.input], still.width, still.height, still.input != AVIF_PIXELS, { NULL }, seen_together(DENSE_IN(both)) }, halved, 0, EFFORT_IN(ways), searched, usual_quality(quality, DENSE_IN(both)));
	const AvifSettings settings = { .width = still.width, .height = still.height, .quality = quality, .input = still.input, .halved = halved, .frames = 1, .plays = 1,
		.effort = EFFORT_IN(ways), .searched = searched,
		.colors = still.pixels + avif_input_size(still.width, still.height, still.input), .colors_size = still.colors_size };
	AvifWriter *const w = avif_new(&settings);
	/* The file of a larger picture without a loss could need too many bytes. */
	const int fits = quality < 100 || still.width * still.height <= MOST_LOSSLESS;
	const int complete = fits && w && avif_add(w, still.pixels, NULL, 0, 0, 1) && avif_finish(w, &still.out) && still.out.size <= MOST_BYTES;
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
