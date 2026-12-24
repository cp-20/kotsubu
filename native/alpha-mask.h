/* The alpha of a frame which only hides whole macroblocks, as the payload of
 * an ALPH chunk */
#pragma once
#include <stdint.h>
#include "vp8l.h"

/* The most bytes for w × h pixels */
#define MASK_BYTES(w, h) (96 + (((h) + 15) >> 4) * (2 * (((w) + 15) >> 4) + 32))

/* Append it. hidden has a byte for each macroblock, row by row: whether its
 * pixels are transparent. The others are opaque. There is at least one of
 * both. Returns 0 if memory runs out. */
int mask_write(const uint8_t *hidden, int w, int h, Buffer *out);
