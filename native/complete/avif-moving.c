/* Animated AVIF files for JavaScript: encodeAvif() in sequence.mjs calls these in their order here. */
#include "../avif-look.h"
#include "../avif-writer.h"
#include "../geometry.h"
#include "../options.h"
#include <emscripten/emscripten.h>
#include <stdlib.h>

/* The most pixels of a result: even noise with alpha fits into the memory then, at any quality below 100. */
enum { MOST_MOVING = 2400000 };
/* The quality for all frames is a bit higher than that of the first one as a still picture. If it needs more than this, later ones
 * could look too bad, so they get the highest one. */
enum { MOST_FIRST = 65 };

/* The frames take turns in both buffers: the encoder compares each one with the last one. */
static struct {
	AvifSettings settings;
	AvifWriter *writer;
	uint8_t *pixels[2], *colors;
	int number, look;
	Output out;
} moving;

EMSCRIPTEN_KEEPALIVE
void
moving_free(void)
{
	avif_free(moving.writer);
	moving.writer = NULL;
	for (int i = 0; i < 2; i++) {
		free(moving.pixels[i]);
		moving.pixels[i] = NULL;
	}
	free(moving.colors);
	moving.colors = NULL;
	moving.number = 0;
	output_clear(&moving.out);
}

/* `plays` is how often the animation is shown, or 0 if it never ends, and `ways` are the options, see options.h. So many bytes at
 * moving_colors() say what the colors mean, see avif-writer.h. If it has to be `opaque`, moving_add() refuses other pixels. Returns 0 if the animation is too large or memory runs out. */
EMSCRIPTEN_KEEPALIVE
int
moving_start(int width, int height, int quality, int ways, int frames, unsigned plays, size_t colors_size, int opaque)
{
	if (width < 1 || height < 1 || width > 8192 || height > 8192 || width * height > MOST_MOVING || frames < 2 || frames > MOST_FRAMES)
		return 0;
	moving.colors = malloc(colors_size + 1);
	moving.settings = (AvifSettings) { .width = width, .height = height, .quality = quality, .input = AVIF_PIXELS, .halved = COLORS_IN(ways) == COLORS_SIMPLE,
		.frames = frames, .plays = plays, .effort = EFFORT_IN(ways), .colors = moving.colors, .colors_size = colors_size, .opaque = opaque };
	moving.look = LOOK_IN(ways) && quality < 100;
	for (int i = 0; i < 2; i++)
		moving.pixels[i] = malloc(avif_input_size(width, height, AVIF_PIXELS));
	return moving.colors && moving.pixels[0] && moving.pixels[1];
}

EMSCRIPTEN_KEEPALIVE
uint8_t *
moving_colors(void)
{
	return moving.colors;
}

/* Where the RGBA pixels of the next frame go */
EMSCRIPTEN_KEEPALIVE
uint8_t *
moving_pixels(void)
{
	return moving.pixels[moving.number & 1];
}

/* The first frame is there. Returns 0 if memory runs out. */
static int
first_frame(void)
{
	AvifSettings *const s = &moving.settings;
	if (moving.look) {
		const int first = avif_quality(&(Looks) { moving.pixels[0], LOOK_RGBA, s->width, s->height, 0 }, s->halved, 1, s->effort, s->quality);
		if (first <= MOST_FIRST && first < s->quality)
			s->quality = first + 1;
	}
	moving.writer = avif_new(s);
	return moving.writer != NULL;
}

/* The frame there is shown for some milliseconds, at least one. It only differs from the last one in rows from `top` to before
 * `bottom`. Returns 0 if it is refused, the file gets too large or memory runs out. */
EMSCRIPTEN_KEEPALIVE
int
moving_add(unsigned duration, int top, int bottom)
{
	const int number = moving.number++;
	return (number || first_frame()) && avif_add(moving.writer, moving.pixels[number & 1], number ? moving.pixels[~number & 1] : NULL, top, bottom, duration) && avif_size(moving.writer) <= MOST_MOVIE;
}

/* The file, or NULL if memory runs out */
EMSCRIPTEN_KEEPALIVE
const Output *
moving_finish(void)
{
	return avif_finish(moving.writer, &moving.out) ? &moving.out : NULL;
}
