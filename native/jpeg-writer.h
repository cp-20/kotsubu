/* Write JPEG files. Progressive ones are smaller, and show the whole picture
 * early. Baseline files are for programs which can't read those. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "output.h"

/* From this quality on, colors have the full size, and below half of it. */
enum { WHOLE_COLORS = 90 };

typedef struct {
	int width, height;           /* 1 to 65535 */
	int quality;                 /* 1 to 100 */
	int progressive;
	int careful;                 /* needs less memory, and more time */
	const uint8_t *profile;      /* an ICC profile, or NULL */
	size_t profile_size;         /* at most 255 * 65519 */
} JpegSettings;

/* Append a file with these BGRA pixels, whose rows follow each other without
 * gaps. JPEG has no alpha, so the picture stands in front of white. The pixels
 * change on the way. Returns 0 if memory runs out. */
int jpeg_write(const JpegSettings *s, uint8_t *pixels, Output *out);
/* The same for the planes of a photo: brightness, then both colors. Each plane
 * has complete blocks of 16 × 16 pixels, and repeats the last ones of the picture
 * behind it. */
int jpeg_write_planes(const JpegSettings *s, const uint8_t *planes, Output *out);
