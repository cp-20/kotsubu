/* Animated AVIF files for JavaScript: encodeAvif() in sequence.mjs calls these in their order here. */
#include "../avif-look.h"
#include "../avif-writer.h"
#include "../geometry.h"
#include "../options.h"
#include <emscripten/emscripten.h>
#include <stdlib.h>

/* The most pixels of a result: even noise with alpha fits into the memory then, at any quality below 100. */
enum { MOST_MOVING = 2400000 };
/* After so many looks, the quality stays. The second look is after so many 64ths of the rows changed. */
enum { MOST_LOOKS = 12, LOOK_AGAIN = 13 };

/* The frames take turns in both buffers: the encoder compares each one with the last one. */
static struct {
	AvifSettings settings;
	AvifWriter *writer;
	uint8_t *pixels[2], *colors;
	int number, look, looks;
	int changed;                 /* since the last look, in 64ths of the picture */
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
	moving.number = moving.looks = moving.changed = 0;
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

/* The quality for this frame and those after it: what the first one needs, or a higher one if a later frame needs that. A part that didn't change since
 * the last look can't tell anything new, so each look waits for twice as much as the one before. webp.c does the same. */
static void
choose_quality(int rows)
{
	AvifSettings *const s = &moving.settings;
	if (!moving.look || moving.looks == MOST_LOOKS)
		return;
	moving.changed += rows * 64 / s->height;
	if (moving.looks && moving.changed < LOOK_AGAIN << (moving.looks - 1))
		return;
	const int quality = avif_quality(&(Looks) { moving.pixels[moving.number & 1], LOOK_RGBA, s->width, s->height, 0, { NULL } }, s->halved, 1, s->effort, 0, s->quality);
	if (!moving.looks || quality > s->quality) {
		s->quality = quality;
		if (moving.writer)
			avif_set_quality(moving.writer, quality);
	}
	moving.looks++;
	moving.changed = 0;
}

/* The frame there is shown for some milliseconds, at least one. It only differs from the last one in rows from `top` to before
 * `bottom`. Without any, the last one can be longer instead. Returns 2 then, 1 if the file has one more frame, and 0 if this one is refused, the file gets
 * too large or memory runs out. */
EMSCRIPTEN_KEEPALIVE
int
moving_add(unsigned duration, int top, int bottom)
{
	if (moving.number && bottom <= top && avif_longer(moving.writer, duration))
		return 2;
	choose_quality(moving.number ? bottom - top : moving.settings.height);
	if (!moving.number)
		moving.writer = avif_new(&moving.settings);
	const int number = moving.number++;
	return moving.writer && avif_add(moving.writer, moving.pixels[number & 1], number ? moving.pixels[~number & 1] : NULL, top, bottom, duration) && avif_size(moving.writer) <= MOST_MOVIE;
}

/* How often the animation is shown, if only the end of the source could tell */
EMSCRIPTEN_KEEPALIVE
void
moving_plays(unsigned plays)
{
	avif_set_plays(moving.writer, plays);
}

/* The file, or NULL if memory runs out */
EMSCRIPTEN_KEEPALIVE
const Output *
moving_finish(void)
{
	return avif_finish(moving.writer, &moving.out) ? &moving.out : NULL;
}
