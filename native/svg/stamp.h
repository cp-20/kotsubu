/* Draw a simple SVG icon. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "../contracts.h"

enum { MOST_STAMP = 128, MOST_STAMP_BYTES = 32768 };

/* pixels gets edge * edge pixels, BGRA with straight alpha. edge has to be from
 * 1 to MOST_STAMP. Returns an HTTP status, or 0. It is 415 for everything that isn't as simple as expected, or
 * not even valid. */
int draw_stamp(const uint8_t *data, size_t length, uint32_t *pixels, int edge)
PROMISE(
	needs(edge >= 1 && edge <= MOST_STAMP && object(pixels, sizeof(uint32_t) * edge * edge))
	needs(object(data, length))
	writes(whole(pixels))
);
