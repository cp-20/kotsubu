/* The two steps followed by place_before(). JpegBeforeFollowed.lean is
 * generated from these definitions. The loop and the return check them
 * separately, so both the file position and the number of bytes count. */
#pragma once
#include <stdint.h>
#include <stddef.h>

typedef struct {
	size_t first, stop, resume;
	uint32_t behind;
	int marker;
} JpegBack;

static uint32_t
jpeg_before_byte(const uint8_t *data, size_t first, size_t stop, size_t p)
{
	if (data[p] != 0xff)
		return p == first || data[p - 1] != 0xff;
	return stop - p >= 2 && data[p + 1] == 0;
}

static size_t
jpeg_before_resume(const uint8_t *data, size_t first, size_t p, int marker)
{
	if (marker && p >= 2 && first <= p - 2 && data[p - 1] && data[p - 2] == 0xff)
		return p - 2;
	return p;
}
