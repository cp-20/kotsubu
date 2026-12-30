/* Reads AVIF files with a still picture, and makes it smaller */
#pragma once
#include "resize.h"

typedef struct {
	/* What the caller wants: the longest sides, or 0, and how to reduce a photo */
	int bound_w, bound_h;
	enum Kernel kernel;
	/* The sides of the picture in the file and in `pixels`, after it was turned. Small pictures aren't reduced yet, because
	 * it depends on all of their pixels which way is best. */
	int source_w, source_h, width, height;
	/* RGBA */
	uint8_t *pixels;
} AvifStill;

/* Returns 0, 413, 415 for what this can't read, or 422 for damaged files. The caller has to free the pixels. */
int read_avif(AvifStill *still, const uint8_t *data, uint32_t size);
