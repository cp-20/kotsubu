/* A picture in an AVIF or HEIC file, or a cell of one: decoded in the way that it needs, and with the size that the file says. With HEIC defined,
 * all that reads AVIF files is for HEIC files instead. */
#pragma once
#include "av1/decoder.h"

#ifdef HEIC
typedef struct {
	struct HevcDecoder *decoder;
	/* The rows that are ready, or NULL */
	const Shown *shown;
	Shown about;
	/* For each plane: the last rows that are still waiting for a filter, and the next ones */
	uint8_t *memory[3];
	/* The next row of the decoder, and how many it makes at once. What is shown begins at `left` and `top`, and ends before `bottom`.
	 * The rows before `end` were shown already. */
	int at, step, left, top, bottom, end;
} Cell;

/* What describes the data: the content of a box */
typedef struct {
	const uint8_t *sets;
	uint32_t sets_size;
	/* Another open cell, which is probably of the same kind, or NULL */
	const Cell *like;
} Choice;

/* Write averages of the new rows before `end`, one row after the other. 1 << less rows and columns become one sample with 14 bits, in all planes. */
void average_rows(const Shown *s, int plane, int less, int end, uint8_t *to, int stride, int w);

/* All of a cell in one piece, so that another thread can have it: this, and then the samples of its planes, or averages of them if `less` isn't 0 */
typedef struct WholeCell {
	uint32_t size;
	Shown shown;
} WholeCell;
/* A cell has at most this many pixels then. */
enum { MOST_CELL = 1 << 22 };
/* Returns NULL if it can't be decoded, or if there isn't enough memory. */
WholeCell *cell_whole(const uint8_t *data, uint32_t size, Choice choice, int w, int h, int rough, int less);
/* Says where the planes are in this copy of it, and how long it has to be for a cell of this size. */
uint32_t find_planes(WholeCell *c, int w, int h, int less);
#else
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
#endif

/* Before the first row. The data has to stay there. A rough picture is decoded without the filters that smooth it. All
 * of these return 0, 413, 415 or 422. */
int cell_open(Cell *c, const uint8_t *data, uint32_t size, Choice choice, int w, int h, int rough);
/* At most MOST_NEW_ROWS more rows */
int cell_next(Cell *c);
void cell_close(Cell *c);
