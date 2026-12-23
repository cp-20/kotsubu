/* Reads WebP pictures by rows, with the decoder of libwebp. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include <webp/demux.h>
#include "rect.h"

/* Takes the next rows of BGRA pixels, which are stride bytes apart. */
typedef void TakeRows(void *to, const uint8_t *rows, int stride, int count);

/* Decode a still picture or a frame of an animation. Only a few rows of it are
 * in memory at a time, and for lossless data the last two million pixels. The
 * result is 0, 413 or 422. */
int webp_read(const uint8_t *data, size_t size, TakeRows *take, void *to);

/* An animation, whose frames are drawn on the same canvas */
typedef struct {
	WebPDemuxer *file;
	int w, h, frames, plays;     /* 0 is for ever. */
	uint32_t background;
	uint32_t *canvas;            /* after the last frame */
	int index;                   /* of the next frame */
	/* The private state: is the canvas RGBA, the area of the last frame,
	 * does it disappear, and is there nothing around it? */
	int rgba, gone, alone;
	Rect last;
} Webp;

/* The file must stay where it is. Close the animation in any case. */
int webp_open(Webp *a, const uint8_t *data, size_t size, int rgba);
void webp_close(Webp *a);
/* Draw the next frame. duration is in ms. */
int webp_next(Webp *a, int *duration);
