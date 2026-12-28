/* Write JPEG files. Progressive ones are smaller, and show the whole picture
 * early. Baseline files are for programs which can't read those. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "lines.h"
#include "options.h"
#include "output.h"

/* From this quality on, colors have the full size, and below half of it. */
enum { LARGE_JPEG = 800 * 256 };  /* pixels: with more, only strong differences of colors are looked for */
enum { WHOLE_COLORS = 90, MOST_JPEG_SIDE = 8192, MOST_JPEG_PROFILE = 255 * 65519 };

typedef struct {
	int width, height;           /* 1 to MOST_JPEG_SIDE */
	int quality;                 /* 1 to 100 */
	int progressive;
	int halved;                  /* one color for 2 × 2 pixels, and not for each. The writer still looks at the quality instead. */
	enum Effort effort;
	int careful;                 /* needs less memory, and more time */
	const uint8_t *profile;      /* an ICC profile, or NULL */
	size_t profile_size;         /* at most MOST_JPEG_PROFILE */
} JpegSettings;
#define JPEG_SETTINGS(s) ((s)->width >= 1 && (s)->width <= MOST_JPEG_SIDE && (s)->height >= 1 && (s)->height <= MOST_JPEG_SIDE && \
	(s)->quality >= 1 && (s)->quality <= 100 && (s)->profile_size <= MOST_JPEG_PROFILE)
#define JPEG_PROFILE(s) ((s)->profile_size == 0 || object((s)->profile, (s)->profile_size))
#define ROUND16(n) (((n) + 15) & ~15)
/* The bytes of planes */
#define JPEG_PLANES(s) (PRODUCT(ROUND16((s)->height), ROUND16((s)->width)) + 2 * ((s)->quality < WHOLE_COLORS ? \
	PRODUCT(ROUND16((s)->height) / 2, ROUND16((s)->width) / 2) : PRODUCT(ROUND16((s)->height), ROUND16((s)->width))))

/* Append a file with these BGRA pixels, whose rows follow each other without
 * gaps. JPEG has no alpha, so the picture stands in front of white. The pixels
 * change on the way. Returns 0 if memory runs out. */
int jpeg_write(const JpegSettings *s, uint8_t *pixels, Output *out)
PROMISE(
	needs(object(s, sizeof(JpegSettings)) && JPEG_SETTINGS(s))
	needs(JPEG_PROFILE(s))
	needs(object(pixels, PRODUCT(s->height, 4 * s->width)) && object(out, sizeof(Output)))
	writes(whole(pixels), *out, heap)
);
/* The same for the planes of a photo: brightness, then both colors. Each plane
 * has complete blocks of 16 × 16 pixels, and repeats the last ones of the picture
 * behind it. */
int jpeg_write_planes(const JpegSettings *s, const uint8_t *planes, Output *out)
PROMISE(
	needs(object(s, sizeof(JpegSettings)) && JPEG_SETTINGS(s))
	needs(JPEG_PROFILE(s))
	needs(object(planes, JPEG_PLANES(s)) && object(out, sizeof(Output)))
	writes(*out, heap)
);
