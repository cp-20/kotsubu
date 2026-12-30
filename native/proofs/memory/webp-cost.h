/* The size checks of an animated WebP, also translated to Lean in
 * WebpCostFollowed. The offsets and sizes are all 32-bit words. */
#pragma once
#include <stdint.h>

#define WEBP_INSIDE(offset, size, total) ((uint64_t) (offset) + (size) <= (total))
#define WEBP_OFFER(offset, size, total) (WEBP_INSIDE(offset, size, total) ? (size) : 0u)
#define WEBP_CHARGE(written, size, profile) ((uint64_t) (written) + 24u + (size) + (profile))

#ifdef WEBP_COUNT_SIZES
static uint32_t
webp_cost_exact(uint32_t offset, uint32_t size, uint32_t total)
{
	return WEBP_OFFER(offset, size, total);
}

static uint64_t
webp_cost_frame(uint32_t written, uint32_t size, uint32_t profile)
{
	return WEBP_CHARGE(written, size, profile);
}
#endif
