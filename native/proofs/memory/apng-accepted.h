/* Reasons for refusing a frame, and what its image data contributes.
 * ApngAcceptedFollowed translates the same C expressions. */
#pragma once
#include <stdint.h>
#include "apng-walk.h"

#define APNG_CONTROL(n) ((n) == 26)
#define APNG_ROOM(across, down, x, y, w, h) ((w) && (h) && (uint64_t) (x) + (w) <= (across) && (uint64_t) (y) + (h) <= (down))
#define APNG_IDAT APNG_NAMED(73u, 68u, 65u, 84u)
#define APNG_FDAT APNG_NAMED(102u, 100u, 65u, 84u)
#define APNG_SHARED(name, length) ((name) == APNG_IDAT || (name) == APNG_FDAT ? 0u : (length) + 12u)
#define APNG_CUT(name) ((name) == APNG_NAMED_IEND || (name) == APNG_NAMED_FCTL)
#define APNG_SHORT(name, length) ((name) == APNG_FDAT && (length) < 4)
#define APNG_IMAGE_BYTES(name, length) ((name) == APNG_IDAT ? (length) : (name) == APNG_FDAT && (length) >= 4 ? (length) - 4u : 0u)

typedef struct {
	uint32_t bytes;
	int cut, short_number;
} FrameData;

#ifdef APNG_CHECK_FRAME
static int
apng_accept_control(uint32_t size)
{
	return APNG_CONTROL(size);
}

static int
apng_accept_place(uint32_t across, uint32_t down, uint32_t x, uint32_t y, uint32_t w, uint32_t h)
{
	return APNG_ROOM(across, down, x, y, w, h);
}

static int
apng_accept_cut(uint32_t name)
{
	return APNG_CUT(name);
}

static int
apng_accept_short(uint32_t name, uint32_t length)
{
	return APNG_SHORT(name, length);
}

static uint32_t
apng_accept_bytes(uint32_t name, uint32_t length)
{
	return APNG_IMAGE_BYTES(name, length);
}
static uint32_t
apng_accept_shared(uint32_t name, uint32_t length)
{
	return APNG_SHARED(name, length);
}
#endif
