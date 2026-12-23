/* Lossless WebP pictures with at most 256 colors, and alpha planes. The files
 * are about as small as those of libwebp at a medium effort. And a simple way
 * to write any picture, for which there is always enough memory. See
 * https://developers.google.com/speed/webp/docs/webp_lossless_bitstream_specification */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "output.h"

typedef struct {
	uint8_t *data;
	size_t size, room;
} Buffer;

/* Make room for more bytes. Returns 0 if memory runs out. */
int buffer_reserve(Buffer *b, size_t more);

typedef struct Vp8l Vp8l;
Vp8l *vp8l_new(void);
void vp8l_free(Vp8l *v);
/* Free what it only keeps for the next picture. */
void vp8l_trim(Vp8l *v);

/* These append the payload of a chunk. The result is an HTTP status, or 0.
 * With search, they take more time for smaller files. */
/* An alpha plane. It has other values afterwards. */
int vp8l_alpha(Vp8l *v, uint8_t *plane, int w, int h, int search, Buffer *out);
/* The stride is in pixels. The result is 415 if there are more than 256
 * colors. */
int vp8l_colors(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, int search, Buffer *out);

/* What the simple way writes for a picture. It has at most four bytes per
 * pixel and a few hundred more. */
typedef struct {
	size_t size;                 /* of the payload */
	int alpha;                   /* are there transparent pixels? */
	uint32_t codes[4][280];      /* the prefix codes of the channels */
	uint8_t head[4096];          /* the payload up to the first pixel */
	size_t start;                /* its complete bytes, and further bits */
	uint64_t bits;
	unsigned used;
} Plain;

void vp8l_plan_plain(Plain *p, const uint32_t *pixels, int stride, int w, int h);
/* Append the payload. Returns 0 if memory runs out. */
int vp8l_write_plain(const Plain *p, const uint32_t *pixels, int stride, int w, int h, Output *out);
