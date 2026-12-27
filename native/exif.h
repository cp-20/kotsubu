#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"

/* exif.c also promises where it ends. */
#ifndef EXIF_WRITES
#define EXIF_WRITES
#define EXIF_ENDS_AS(gives, returned)
#endif

/* How to turn or mirror a picture, as the number from 1 to 8 which is in this
 * EXIF data. It is 1 if there is none, or if it is damaged. */
int exif_orientation(const uint8_t *data, size_t length)
PROMISE(
	needs(length <= 1 << 28 && object(data, length))
	writes(EXIF_WRITES)
	gives(returned >= 1 && returned <= 8)
	EXIF_ENDS_AS(gives, returned)
);
