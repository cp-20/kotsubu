/* The next bit of a DC level in a progressive JPEG. A group starts at
 * the high end of a word. Its blocks are in MCU order, part by part. */
#pragma once
#include <stdint.h>

#define DC_REFINEMENT(word, bit, low) ((bit) >= 64 ? 0u : (uint32_t) (((word) >> (63 - (bit))) & 1u) << (low))
#define DC_GAIN(was) DC_REFINEMENT(was(bits), MEAN_BLOCK * parts, low)
#define DC_REFINED(was, end) (MEAN_BLOCK >= (end) ? MEAN_AT(MEAN_BLOCK) == was(MEAN_AT(MEAN_BLOCK)) : \
	(MEAN_AT(MEAN_BLOCK) == \
	(int16_t) (was(MEAN_AT(MEAN_BLOCK)) | DC_GAIN(was)) && \
	((was(MEAN_AT(MEAN_BLOCK)) % (2 << low)) || MEAN_AT(MEAN_BLOCK) == was(MEAN_AT(MEAN_BLOCK)) + (int) DC_GAIN(was))))
#define DC_AHEAD(was, n) ((n) * parts >= 64 ? 0 : was(bits) << ((n) * parts))
#define DC_ROOM(b) ((int) (b).at * 8 + (int) ((b).count & 63))

#ifdef KNOWS_DC
static uint32_t
jpeg_dc_change(uint64_t word, unsigned block, unsigned parts, unsigned part, unsigned low)
{
	return DC_REFINEMENT(word, block * parts + part, low);
}
#endif
