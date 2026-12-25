#include "png-chunks.h"
#include "exif.h"

int
png_orientation(const uint8_t *data, size_t size)
{
	size_t at = 8, n;
	while ((n = chunk_size(data, size, at)) && chunk_type(data + at) != IEND)
	LOOP(
		writes(at, n)
		keeps(at >= 8 && (at == 8 || at <= size))
		lessens(size - at)
	)
	{
		if (chunk_type(data + at) == EXIF)
			return exif_orientation(data + at + 8, n - EMPTY_CHUNK);
		at += n;
	}
	return 0;
}
