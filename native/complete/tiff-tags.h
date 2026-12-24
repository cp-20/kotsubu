#pragma once
#include <stddef.h>
#include <stdint.h>
#include "../contracts.h"

/* libtiff keeps a copy of the data of each tag, also of those that it doesn't know. So a
 * small file could need any amount of memory. This changes a file so that it only has tags
 * on which the pixels depend, one of each kind, and a color profile that isn't too large.
 * It returns 0 if one of them has far more values than any picture needs. Files with a
 * damaged directory stay as they are. */
int tiff_tags(uint8_t *file, size_t size)
PROMISE(
	needs(size <= 1 << 28 && object(file, size))
	writes(whole(file))
);
