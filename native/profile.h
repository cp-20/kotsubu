/* The ICC profile of a picture. It has memory of its own, or none if there is no profile. */
#pragma once
#include <stdint.h>
#include <stdlib.h>
#include "contracts.h"
#include "geometry.h"

typedef struct {
	uint8_t *bytes;
	size_t size;
} Profile;

/* In needs() */
#define PROFILE(p) ((p).size <= MOST_PROFILE && growing((p).bytes, (p).size, (p).size))
/* In gives(), if a function can have added one. The first one stays. */
#define PROFILE_THEN(p) (before((p).size) ? (p).size == before((p).size) && points((p).bytes, before((p).bytes)) : PROFILE(p))

static inline void
profile_free(Profile *p)
{
	free(p->bytes);
	*p = (Profile) { 0 };
}
