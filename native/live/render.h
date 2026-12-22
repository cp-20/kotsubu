/* Called by the bundled libnsgif compositor, after it applies disposal.
 * Keep its normal path for interlacing, clipping and large subframes. */
#pragma once
#include "indices.h"

static int
live_decode(const uint8_t *data, size_t size, unsigned width, unsigned height,
	unsigned stride, unsigned transparent, const uint32_t *palette, uint32_t *dst)
{
	uint8_t indices[LIVE_PIXELS + LIVE_PAD];
	if (!unpack_indices(data, size, indices, width * height))
		return 0;
	const uint8_t *in = indices;
	if (transparent > 255) {
		for (unsigned y = 0; y < height; ++y, dst += stride, in += width)
			for (unsigned x = 0; x < width; ++x)
				dst[x] = palette[in[x]];
	} else {
		for (unsigned y = 0; y < height; ++y, dst += stride, in += width)
			for (unsigned x = 0; x < width; ++x) {
				const unsigned index = in[x];
				if (transparent != index)
					dst[x] = palette[index];
			}
	}
	return 1;
}
