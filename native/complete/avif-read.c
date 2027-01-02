/* AVIF files for JavaScript, or HEIC files: readAvif() in render.mjs calls these in their order here. */
#include "../avif-cell.h"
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

static AvifStill
wanted(int bound_w, int bound_h, int ways, int first)
{
	return (AvifStill) { .bound_w = BOUND_IN(bound_w), .bound_h = BOUND_IN(bound_h), .place_x = POINT_IN(bound_w), .place_y = POINT_IN(bound_h), .first = first, .kernel = EFFORT_IN(ways) == EFFORT_FAST ? KERNEL_SHORT : KERNEL_LANCZOS };
}

/* What is in the file, reduced to at most these sides unless they are 0. The words are the status and then an AvifStill.
 * A status of 409 means that it's an animation. With `first`, that is only so if its first frame needs others. */
EMSCRIPTEN_KEEPALIVE
const void *
read_still(const uint8_t *data, uint32_t size, int bound_w, int bound_h, int ways, int first)
{
	result.still = wanted(bound_w, bound_h, ways, first);
	result.status = read_avif(&result.still, data, size);
	return &result;
}

#ifdef HEIC
/* ---- For share() in share.mjs ---- */

static struct {
	int status;
	JoinedStill joined;
} sharing;

/* The same for a file whose cells other threads decode, or that isn't all here yet: see join_open() and `most`. The words are the status and then a JoinedStill, which begins with an AvifStill. */
EMSCRIPTEN_KEEPALIVE
const void *
share_open(const uint8_t *data, uint32_t here, uint32_t size, int bound_w, int bound_h, int ways, uint32_t most)
{
	/* Fewer cells or pixels aren't worth the way to other threads. */
	enum { LEAST_CELLS = 4, LEAST_PIXELS = 2 << 20 };
	JoinedStill *const s = &sharing.joined;
	*s = (JoinedStill) { .still = wanted(bound_w, bound_h, ways, 0), .most = most };
	sharing.status = join_open(s, data, here, size);
	if (!sharing.status && ((s->to - s->from) * (s->end - s->row) < LEAST_CELLS || s->still.source_w * s->still.source_h < LEAST_PIXELS))
		sharing.status = 415;
	return &sharing;
}

EMSCRIPTEN_KEEPALIVE
int
share_cell(int row, int i)
{
	return join_cell(&sharing.joined, row, i);
}

EMSCRIPTEN_KEEPALIVE
int
share_fits(uint32_t size)
{
	return join_fits(&sharing.joined, size);
}

EMSCRIPTEN_KEEPALIVE
int
share_rows(int there)
{
	return join_rows(&sharing.joined, there);
}

EMSCRIPTEN_KEEPALIVE
int
share_take(int i, void *cell, uint32_t size)
{
	return join_take(&sharing.joined, i, cell, size);
}

EMSCRIPTEN_KEEPALIVE
void
share_close(void)
{
	join_close(&sharing.joined);
}

/* One of them, with what describes it. Returns a WholeCell, which the caller has to free, or NULL. Then the first word has the status. */
EMSCRIPTEN_KEEPALIVE
void *
share_decode(const uint8_t *data, uint32_t size, const uint8_t *sets, uint32_t sets_size, int w, int h, int rough, int less)
{
	WholeCell *c;
	sharing.status = cell_whole(&c, data, size, (Choice) { sets, sets_size, NULL }, w, h, rough, less);
	return c;
}
#endif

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
