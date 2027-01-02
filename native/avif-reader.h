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

#ifdef HEIC
/* A still picture whose cells other threads decode, see cell_whole() in avif-cell.h */
typedef struct {
	AvifStill still;
	/* What the caller wants, too: a row of cells may take so many bytes, or any number if this is 0. */
	uint32_t most;
	/* Somebody has to decode the cells from column `from` and row `row` on, before `to` and `end`, with this size, and in this way. */
	int from, to, row, end, cell_w, cell_h, rough, less;
	/* The data of a cell, and what describes it */
	const uint8_t *data, *sets;
	uint32_t size, sets_size;
	uint8_t *copy;
	struct Reader *reader;
} JoinedStill;

/* All of these return 0, or a status for which read_avif() should have a try: that one knows all files, and tells what is wrong. The file has to stay until
 * join_close(), which is necessary in any case. Of its `size` bytes, only `here` have to be there. If join_open() needs more, it returns 103, and can begin again later,
 * also after join_close(). */
int join_open(JoinedStill *s, const uint8_t *data, uint32_t here, uint32_t size);
/* Finds the data of a cell. Without a copy, it's in the file, also if it isn't here yet. */
int join_cell(JoinedStill *s, int row, int i);
/* A small file could take a minute if many cells have the same data. Is that right if the file has this size? For those who have only guessed it before */
int join_fits(const JoinedStill *s, uint32_t size);
/* join_rows() makes the rows of the result that are possible, and returns 102 until all are done. Then the next row of cells has to come: join_take() for each of them,
 * and join_rows() again, which gets whether they are `there`. */
int join_rows(JoinedStill *s, int there);
struct WholeCell;
int join_take(JoinedStill *s, int i, struct WholeCell *c, uint32_t size);
void join_close(JoinedStill *s);
#endif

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
