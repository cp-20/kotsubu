/* A picture in an AVIF file, or a cell of one: decoded in the way that it needs, and with the size that the file says */
#pragma once
#include "av1/decoder.h"

typedef struct {
	/* One of these has the frame. The first one is only for the usual still pictures, and never has all of it in memory. */
	Decoder *still;
	Movie *movie;
	/* The rows that are ready */
	const Shown *shown;
	/* A frame that had another size, and its planes */
	Shown fit;
	uint8_t *planes[3];
} Cell;

/* What to show of the data: one of the choices of layers in it, and the layer, or -1 for the last one of these */
typedef struct {
	int point, layer;
} Choice;

/* The next frame of an animation. The first one also begins with zeros, and without cell_open(). */
int cell_frame(Cell *c, const uint8_t *data, uint32_t size, Choice choice, int w, int h);

/* Before the first row. The data has to stay there. A rough picture is decoded without the filters that smooth it. All
 * of these return 0, 413, 415 or 422. */
int cell_open(Cell *c, const uint8_t *data, uint32_t size, Choice choice, int w, int h, int rough);
/* At most MOST_NEW_ROWS more rows */
int cell_next(Cell *c);
void cell_close(Cell *c);
