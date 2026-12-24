/* Write PNG files. See https://www.w3.org/TR/png-3/ */
#pragma once
#include "output.h"

typedef struct {
	const uint8_t *pixels;         /* BGRA with straight alpha, no gaps between rows */
	int w, h;
	const uint8_t *profile;        /* the ICC profile for RGB, if it has a size */
	size_t profile_size;
	int channels;                  /* write all four of them, for the frames of an animation */
} PngPicture;

/* Returns 0 if there is not enough memory. */
int png_write(const PngPicture *p, Output *out);
