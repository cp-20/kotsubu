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

/* Necessary for sRGB: a profile with XYZ values, room for all six color tags and no more entries than known names. */
#define PROFILE_NUMBER(p, i) ((uint32_t) (p)[i] << 24 | (uint32_t) (p)[(i) + 1] << 16 | (uint32_t) (p)[(i) + 2] << 8 | (p)[(i) + 3])
#define COULD_BE_SRGB(p) (((p)[8] == 2 || (p)[8] == 4) && PROFILE_NUMBER(p, 20) == 0x58595a20 && \
	PROFILE_NUMBER(p, 128) >= 6 && PROFILE_NUMBER(p, 128) <= 21 && \
	(PROFILE_NUMBER(p, 12) == 0x6d6e7472 || PROFILE_NUMBER(p, 12) == 0x73636e72 || PROFILE_NUMBER(p, 12) == 0x73706163))
#ifndef SRGB_TABLE
#define SRGB_TABLE
#endif

/* Do all colors with 8 bits look the same with this profile as without one? They may differ by one step of 255 in each channel. This only looks at
 * what the profile says, not at its names. The header is that of an RGB profile with n bytes, and its list of tags fits. */
int profile_is_srgb(const uint8_t *profile, size_t n)
PROMISE(
	needs(n >= 132 && n <= MOST_PROFILE && object(profile, n) && PROFILE_NUMBER(profile, 128) <= (n - 132) / 12)
	writes(SRGB_TABLE)
	gives(!returned || (returned == 1 && COULD_BE_SRGB(profile)))
);

/* Other colors with the curve of sRGB, by the numbers of their primaries in ITU-T H.273. A profile has to say the same as one of them, in the same
 * sense as above. 0 is any other one. */
enum { BT2020 = 9, DISPLAY_P3 = 12 };
int profile_primaries(const uint8_t *profile, size_t n);
/* A short profile for them. Returns its size, which is never more than this, or 0 for other numbers. */
enum { SHORT_PROFILE = 396 };
size_t short_profile(uint8_t *to, int primaries);
/* A short one that says the same as this one: the primary colors are the same, and no sample moves by more than a quarter of a step. Programs add
 * facts about a screen, long tables for simple curves, and texts. 0 if there is none. */
size_t shorten_profile(uint8_t *to, const uint8_t *profile, size_t n);

static inline void
profile_free(Profile *p)
{
	free(p->bytes);
	*p = (Profile) { 0 };
}
