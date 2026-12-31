/* Write a JPEG file again with fewer bytes and exactly the same pixels */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "options.h"
#include "output.h"

typedef struct {
	int width, height;             /* of the file, before its orientation */
	int turned;                    /* the orientation exchanges width and height */
} RepackedSize;

/* Only the scans and the codes are other ones. The orientation and the color profile stay, unless the profile says the
 * same as sRGB. All other data that isn't part of the picture is left out, such as the camera and previews. Returns 0,
 * or a status if the file has to stay as it is: 409 if nothing smaller was found, if it has a second picture that
 * changes how the first one looks, such as a gain map for bright screens, or if it has too many blocks for the time in
 * `ways`. The caller looks at the size of the file. */
int jpeg_repack(const uint8_t *file, size_t size, int ways, Output *out, RepackedSize *found);
