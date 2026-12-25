/* The ICC profile of a picture. It has memory of its own, or none if there is no profile. */
#pragma once
#include <stdint.h>
#include <stdlib.h>

typedef struct {
	uint8_t *bytes;
	size_t size;
} Profile;

static inline void
profile_free(Profile *p)
{
	free(p->bytes);
	*p = (Profile) { 0 };
}
