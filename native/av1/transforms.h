/* Turns coefficients into differences of pixels */
#pragma once
#include "coefficients.h"

/* Add the transform of these values to the pixels, whose samples take 1 or 2
 * bytes. tw and th are the logarithms of its size in units of 4 pixels. The
 * values are 0 again after that. */
void add_transform(uint8_t *pixels, int stride, int16_t *values, const uint32_t *items, const Coefficients *c, int tw, int th, int bits, int lossless);
/* Its part for values that are not `small`, and for blocks without a loss */
void add_wide_transform(uint8_t *pixels, int stride, int16_t *values, const uint32_t *items, const Coefficients *c, int tw, int th, int bits, int lossless);
