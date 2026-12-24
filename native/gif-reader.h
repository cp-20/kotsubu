/* Decodes the frames of a GIF one after the other to complete canvases. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "rect.h"

typedef struct Gif Gif;

typedef struct {
	unsigned delay;            /* in units of 10 ms */
	/* Only these pixels can differ from the frame before. */
	Rect changed;
	/* Four bytes per pixel, all zero or opaque, and 16 bytes behind the last
	 * one. Only valid until the next frame. */
	const uint8_t *canvas;
	/* Which of them really do, see marks.h: MARK_WORDS(width) words for each
	 * row of the canvas. Those without any column of the rectangle are
	 * unknown. At least one word follows the last row. */
	const uint16_t *marks;
} GifFrame;

/* The number of plays in this application extension, 0 for ever, or -1 if
 * it holds something else. p points to its label. */
int gif_plays(const uint8_t *p, size_t size);
/* Whether the canvas from before the next frame is needed again after it,
 * according to this extension */
int gif_restores(const uint8_t *p, size_t size);

/* data starts with the complete header and global palette. The canvas is
 * BGRA, or RGBA if rgba is set. Returns NULL if memory runs out. */
Gif *gif_new(const uint8_t *data, int rgba);
void gif_free(Gif *g);
/* Allocate everything that any of its frames can need. One of them can restore
 * an earlier canvas if restores is set. Returns an HTTP status, or 0. Without
 * this call, memory is allocated when a frame needs it. */
int gif_reserve(Gif *g, int restores);
/* The file can have moved and grown since the last call. The next frame must
 * be complete. Returns an HTTP status, or 0. */
int gif_read(Gif *g, const uint8_t *data, size_t size, GifFrame *frame);
/* The same for the first frame, but without a canvas: gif_row() writes its
 * rows, before any other file is read. This takes a sixth of the memory. */
int gif_read_rows(Gif *g, const uint8_t *data, size_t size);
/* The most colors that the canvas can have */
unsigned gif_colors(const Gif *g);
void gif_row(const Gif *g, int y, uint8_t *row);
