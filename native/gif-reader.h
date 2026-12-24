/* Decodes the frames of a GIF one after the other to complete canvases. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "rect.h"

typedef struct Gif Gif;

/* A color for planes, whose sums stay small enough for fast averages: 12 bits
 * for brightness in units of 1/16, and ten bits for each of the others in
 * units of 1/4. All of them count from 16, the least value in video. The
 * brightness is divided, so that both parts of a word are less than 2^16.
 *
 *   26 to 31: the upper half of the brightness     16 to 25: U
 *   10 to 15: the lower half                        0 to  9: V */
uint32_t video_color(uint32_t bgra);

/* What a canvas has for each pixel: four bytes, all of them zero or opaque, a
 * byte for one of 256 colors, or the word from video_color() */
typedef enum { GIF_COLORS, GIF_INDICES, GIF_WORDS } GifCanvas;

typedef struct {
	unsigned delay;            /* in units of 10 ms */
	/* Only these pixels can differ from the frame before. */
	Rect changed;
	GifCanvas kind;
	/* 16 bytes follow the last pixel, or 32 if it has words. Only valid until the next frame. */
	const uint8_t *canvas;
	const uint32_t *words, *bgra; /* the 256 colors for indices */
	/* Which of them really do, see marks.h: MARK_WORDS(width) words for each
	 * row of the canvas. Those without any column of the rectangle are
	 * unknown. At least one word follows the last row. With indices, some
	 * can be marked that look the same. */
	const uint16_t *marks;
} GifFrame;

/* The number of plays in this application extension, 0 for ever, or -1 if
 * it holds something else. p points to its label. */
int gif_plays(const uint8_t *p, size_t size);
/* Whether the canvas from before the next frame is needed again after it,
 * according to this extension */
int gif_restores(const uint8_t *p, size_t size);

typedef enum {
	GIF_BGRA, GIF_RGBA,
	/* Indices or words, if all of the first frame is opaque. Otherwise, the
	 * canvas is BGRA. */
	GIF_VIDEO,
} GifPixels;

/* data starts with the complete header and global palette. Returns NULL if
 * memory runs out. */
Gif *gif_new(const uint8_t *data, GifPixels pixels);
void gif_free(Gif *g);
/* Allocate everything that any of its frames can need. One of them can restore
 * an earlier canvas if restores is set. Returns an HTTP status, or 0. Without
 * this call, memory is allocated when a frame needs it. */
int gif_reserve(Gif *g, int restores);
/* The file can have moved and grown since the last call. The next frame must
 * be complete. Returns an HTTP status, or 0. It is GIF_OTHER if a
 * pixel of a canvas for video becomes transparent. Then the file has to be read
 * again as GIF_BGRA. */
enum { GIF_OTHER = 415 };
int gif_read(Gif *g, const uint8_t *data, size_t size, GifFrame *frame);
/* The same for the first frame, but without a canvas: gif_row() writes its
 * rows, before any other file is read. This takes a sixth of the memory. */
int gif_read_rows(Gif *g, const uint8_t *data, size_t size);
/* The most colors that the canvas can have */
unsigned gif_colors(const Gif *g);
void gif_row(const Gif *g, int y, uint8_t *row);
