/* In webp_next(), a choice about the entire canvas and one about what
 * draw_webp() has to do. WebpAloneFollowed also reads these two rules. */
#pragma once
#include <stdint.h>

#define WEBP_ONLY(index, gone, alone, covered, full, blend, opaque) \
	(!(index) || ((gone) && ((alone) || (covered))) || ((full) && (!(blend) || (opaque))))
#define WEBP_MIX(blend, only) ((blend) && !(only))

#ifdef WEBP_ALONE_CHECK
static uint32_t
webp_alone_next(uint32_t index, uint32_t gone, uint32_t alone, uint32_t covered, uint32_t full, uint32_t blend, uint32_t opaque)
{
	return WEBP_ONLY(index, gone, alone, covered, full, blend, opaque) ? 1u : 0u;
}

static uint32_t
webp_alone_mix(uint32_t blend, uint32_t only)
{
	return WEBP_MIX(blend, only) ? 1u : 0u;
}
#endif
