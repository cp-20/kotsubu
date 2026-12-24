/* Reads WebP pictures by rows, with the decoder of libwebp. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "lines.h"
#include "planes.h"
#include "webp-file.h"

/* Takes the next rows of BGRA pixels, which are stride bytes apart. */
typedef void TakeRows(void *to, const uint8_t *rows, int stride, int count);

/* Decode a picture in a file. Only a few rows of it are in memory at a time, and
 * for lossless data the last two million pixels. The result is 0, 413 or 422. */
int webp_read(const uint8_t *file, const WebpPicture *p, TakeRows *take, void *to);
/* In promises: the bytes of three planes in complete macroblocks */
#define REDUCED_SIZE(w, h) (PRODUCT(((h) + 15) & ~15, ((w) + 15) & ~15) / 2 * 3)
/* Reduce a lossy picture without transparency to w x h pixels, before its EXIF
 * orientation applies. Brightness and colors stay as they are, and go to `out`,
 * as vp8_add_planes() takes them. */
int webp_read_planes(const uint8_t *file, const WebpPicture *p, int w, int h, int orientation, uint8_t *out)
PROMISE(
	needs(object(p, sizeof(*p)) && PICTURE(*p, 1 << 28) && p->w <= MOST_SAMPLES && p->h <= MOST_SAMPLES)
	needs(object(file, p->data.at + p->data.size) && w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES)
	needs(orientation >= 1 && orientation <= 8 && object(out, REDUCED_SIZE(orientation >= 5 ? h : w, orientation >= 5 ? w : h)))
	writes(whole(out), heap)
);
