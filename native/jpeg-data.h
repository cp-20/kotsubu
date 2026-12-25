/* What the application data in a JPEG file says about its picture: how to turn
 * it, and its color profile */
#pragma once
#include <stdint.h>
#include "codec.h"
#include "contracts.h"

typedef struct {
	int orientation;             /* 0 as long as nothing says it */
	/* The parts of the profile: how many there are, or -1 if they don't fit
	 * together, and where each of them is in the file */
	int parts;
	uint32_t start[256];
	uint16_t size[256];
} JpegData;

/* Whether the data of a segment APP2 has a part of a color profile */
int has_jpeg_profile(const uint8_t *data, int n)
PROMISE(needs(n >= 0 && n < 1 << 16 && object(data, n)) writes() gives(!returned || n >= 14));

/* Look at a segment in front of the first scan. Its n bytes begin at `start`. */
void take_jpeg_data(JpegData *d, int marker, const uint8_t *file, uint32_t start, int n)
PROMISE(
	needs(object(d, sizeof(*d)) && n >= 0 && n < 1 << 16 && object(file, (uint64_t) start + n))
	writes(*d)
);

/* Keep the profile, if there is a complete one. Returns a status. */
int keep_jpeg_profile(const JpegData *d, Image *img)
PROMISE(
	needs(object(d, sizeof(*d)) && object(img, sizeof(*img)) && object(img->src, img->len))
	needs(PROFILE(img->profile))
	writes(img->profile, heap)
	gives(PROFILE_THEN(img->profile))
);
