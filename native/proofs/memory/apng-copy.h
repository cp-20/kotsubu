/* Where a compressed byte of an APNG frame comes from. The number
 * of an fdAT takes four bytes between its type and its payload. */
#pragma once
#include "apng-accepted.h"

#define APNG_ORIGIN(at, name, k) ((at) + ((name) == APNG_FDAT ? 12u : 8u) + (k))

#ifdef APNG_CHECK_COPY
static uint32_t
apng_copy_origin(uint32_t at, uint32_t name, uint32_t k)
{
	return APNG_ORIGIN(at, name, k);
}
#endif
