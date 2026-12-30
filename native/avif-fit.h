/* Gives planes of samples another size */
#pragma once
#include <stdint.h>

/* A new sample is the average of what it covers if there are fewer than before, or else between the ones next to it. Rows
 * are so many bytes apart, and samples have one byte or two. Returns 0 if there isn't enough memory. */
int fit_samples(const uint8_t *from, int from_stride, int w, int h, uint8_t *to, int to_stride, int to_w, int to_h, int bytes);
