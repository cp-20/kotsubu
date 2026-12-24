/* Reads WebP pictures by rows, with the decoder of libwebp. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "webp-file.h"

/* Takes the next rows of BGRA pixels, which are stride bytes apart. */
typedef void TakeRows(void *to, const uint8_t *rows, int stride, int count);

/* Decode a picture in a file. Only a few rows of it are in memory at a time, and
 * for lossless data the last two million pixels. The result is 0, 413 or 422. */
int webp_read(const uint8_t *file, const WebpPicture *p, TakeRows *take, void *to);
