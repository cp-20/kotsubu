/* Reads AVIF files. Still pictures become smaller at the same time. */
#pragma once
#include "resize.h"

/* What the samples mean: an ICC profile in the file, or the numbers of the primary colors and of the curve in ITU-T H.273. */
typedef struct {
	const uint8_t *data;
	uint32_t size;
	uint8_t numbers[2];
} AvifMeaning;

typedef struct {
	/* What the caller wants: the longest sides, or 0, and how to reduce a photo */
	int bound_w, bound_h;
	enum Kernel kernel;
	/* The sides of the picture in the file and in `pixels`, after it was turned. Small pictures aren't reduced yet, because
	 * it depends on all of their pixels which way is best. */
	int source_w, source_h, width, height;
	/* RGBA */
	uint8_t *pixels;
	/* This stays as long as the file and this structure. */
	AvifMeaning colors;
	/* What the caller wants, too: where the part is that the result shows, see cut.h. JavaScript doesn't read these words. */
	int place_x, place_y;
	/* And whether the first frame of an animation is fine, too. Then this tells afterwards whether it was one. */
	int first;
} AvifStill;

/* Returns 0, 409 for an animation or if its first frame needs others, 413, 415 for other files, or 422 for damaged ones. The caller has to free the pixels. */
int read_avif(AvifStill *still, const uint8_t *data, uint32_t size);


/* An animation */
typedef struct {
	/* The number of repetitions is 0 for endless ones. */
	int width, height, frames, loops;
	/* The current frame, in RGBA, and how long it's shown */
	uint8_t *pixels;
	uint32_t ms;
	struct Reader *reader;
	AvifMeaning colors;
} AvifMovie;

/* The data has to stay there until the end. Both return the same numbers, and leave something to close in any case.
 * An animation with more frames than `most` ends after so many. */
int open_avif_movie(AvifMovie *m, const uint8_t *data, uint32_t size, uint32_t most);
int next_avif_frame(AvifMovie *m);
void close_avif_movie(AvifMovie *m);
