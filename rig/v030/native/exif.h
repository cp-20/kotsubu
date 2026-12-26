#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"

/* How to turn or mirror a picture, as the number from 1 to 8 which is in this
 * EXIF data. It is 1 if there is none, or if it is damaged. */
int exif_orientation(const uint8_t *data, size_t length)
PROMISE(
	needs(length <= 1 << 28 && object(data, length))
	writes()
	gives(returned >= 1 && returned <= 8)
);
