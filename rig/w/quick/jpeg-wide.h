/* The samples of a square in a JPEG file, whatever its levels and steps are.
 * The transforms in jpeg-pixels.h have sums of 16 bits. That is enough for
 * squares which come from a picture, but the format allows others, too. */
#pragma once
#include <stdint.h>
#include "contracts.h"

/* What a proof has to know about the arguments */
#define SQUARE(levels, steps, pitch, n, most, out) \
	(((n) == 1 || (n) == 2 || (n) == 4 || (n) == 8) && ((pitch) == (n) || (pitch) == 8) && ((most) == 255 || (most) == 4095) && \
	object(levels, sizeof(int16_t) * ((pitch) * (n))) && object(steps, sizeof(uint16_t) * ((pitch) * (n))) && \
	object(out, sizeof(uint16_t) * ((n) * (n))))

/* n x n samples from 0 to `most`, for n = 1, 2, 4 or 8. Only the n longest waves
 * in each direction count. levels[pitch * v + u] is the level of the wave with v
 * half periods from the top to the bottom, and u from the left to the right.
 * out[n * y + x] is the sample in row y and column x. Each one is the nearest
 * whole number to the exact value. */
void wide_samples(const int16_t *levels, const uint16_t *steps, int pitch, int n, int most, uint16_t *out)
PROMISE(
	needs(SQUARE(levels, steps, pitch, n, most, out))
	writes(whole(out))
);
