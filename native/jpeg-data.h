/* What the application data in a JPEG file says about its picture: how to turn
 * it, and its color profile */
#pragma once
#include <stdint.h>
#include "codec.h"

typedef struct {
	int orientation;             /* 0 as long as nothing says it */
	/* The parts of the profile: how many there are, or -1 if they don't fit
	 * together, and where each of them is in the file */
	int parts;
	uint32_t start[256];
	uint16_t size[256];
} JpegData;

/* Look at a segment in front of the first scan. Its n bytes begin at `start`. */
void take_jpeg_data(JpegData *d, int marker, const uint8_t *file, uint32_t start, int n);

/* Keep the profile, if there is a complete one. Returns a status. */
int keep_jpeg_profile(const JpegData *d, Image *img);
