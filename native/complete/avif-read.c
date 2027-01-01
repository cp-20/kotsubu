/* AVIF files for JavaScript, or HEIC files: readAvif() in render.mjs calls these in their order here. */
#include "../avif-reader.h"
#include "../cut.h"
#include "../options.h"
#include <emscripten/emscripten.h>
#include <stdlib.h>

static struct {
	int status;
	AvifStill still;
} result;

#ifndef HEIC
static struct {
	int status;
	AvifMovie movie;
} moving;
#endif

/* What is in the file, reduced to at most these sides unless they are 0. The words are the status and then an AvifStill.
 * A status of 409 means that it's an animation. With `first`, that is only so if its first frame needs others. */
EMSCRIPTEN_KEEPALIVE
const void *
read_still(const uint8_t *data, uint32_t size, int bound_w, int bound_h, int ways, int first)
{
	result.still = (AvifStill) { .bound_w = BOUND_IN(bound_w), .bound_h = BOUND_IN(bound_h), .place_x = POINT_IN(bound_w), .place_y = POINT_IN(bound_h), .first = first, .kernel = EFFORT_IN(ways) == EFFORT_FAST ? KERNEL_SHORT : KERNEL_LANCZOS };
	result.status = read_avif(&result.still, data, size);
	return &result;
}

#ifndef HEIC
/* An animation, up to so many frames. The words are the status and then an AvifMovie. */
EMSCRIPTEN_KEEPALIVE
const void *
read_movie(const uint8_t *data, uint32_t size, uint32_t most)
{
	moving.status = open_avif_movie(&moving.movie, data, size, most);
	return &moving;
}

/* The next frame of it. Returns the status. */
EMSCRIPTEN_KEEPALIVE
int
read_frame(void)
{
	return next_avif_frame(&moving.movie);
}
#endif

EMSCRIPTEN_KEEPALIVE
void
read_free(void)
{
	free(result.still.pixels);
	result.still.pixels = NULL;
#ifndef HEIC
	close_avif_movie(&moving.movie);
#endif
}
