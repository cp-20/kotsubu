/* PNG, JPEG, GIF and WebP files inside of an SVG file */
#pragma once
#include "values.h"

typedef struct {
	uint8_t *file;              /* or NULL after its pixels have been read */
	size_t length;
	int width, height;          /* of the picture, as it is shown */
	uint32_t *pixels;           /* multiplied with alpha */
	int across, down;           /* how many of them */
	int asked_across, asked_down;
} Picture;

/* Read a URL. document.c only leaves those that start with "data:image/" or
 * with "#". Returns whether there is a picture in it. Call close_picture() in
 * any case. */
int open_picture(Picture *p, Text url);
/* Get its pixels, with about this size if that is smaller than the picture.
 * Returns an HTTP status, or 0. This is only possible once. */
int load_picture(Picture *p, int across, int down);
void close_picture(Picture *p);

/* The first frame of a file in a box, with straight alpha. Takes over the
 * file. Returns an HTTP status, or 0. The other modules have the
 * decoders, see complete/codec.c. */
int decode_picture(uint8_t *file, size_t length, int across, int down, Picture *p);
