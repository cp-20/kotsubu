/* The first partition and the spans behind it, as in Spec/Vp8HeaderPlaces.lean.
 * Keep the input file and the dimensions apart from what the reader stores. */
#pragma once

static struct {
	const uint8_t *data;
	uint32_t size;
	int width, height, kept;
} said_file;

#define VP8_FILE(p, n, w, h) (points(said_file.data, p) && said_file.size == (n) && said_file.width == (w) && said_file.height == (h))
#define VP8_HEADER_SIZE(p) ((p)[0] / 32 + 8 * (p)[1] + 2048 * (p)[2])
#define VP8_DIMENSION(p, i) ((p)[i] + 256 * ((p)[(i) + 1] % 64))
/* The three flag bits are key frame (0), high bit of version (0), visible (1). */
#define VP8_FIRST_PART(p, n, w, h) ((n) < 10 || ((p)[0] & 25) != 16 || (p)[3] != 157 || (p)[4] != 1 || (p)[5] != 42 || \
	VP8_DIMENSION(p, 6) != (w) || VP8_DIMENSION(p, 8) != (h) || VP8_HEADER_SIZE(p) > (n) - 10 ? -1 : VP8_HEADER_SIZE(p))
