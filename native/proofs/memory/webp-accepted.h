/* The tests that must explain an unsuccessful search for an ANMF frame.
 * The same expressions become WebpAcceptedFollowed in Lean. */
#pragma once
#include <stdint.h>

#define WEBP_ANMF_HEADER(size) ((size) >= 16)
#define WEBP_KEY(d, i) (((d)[i] + 256u * (d)[(i) + 1]) % 16384u)
#define WEBP_PICTURE_HEADER(d, n, lossless) ((lossless) ? (n) >= 5 && (d)[0] == 47 : \
	(n) >= 10 && (d)[0] % 2 == 0 && (d)[3] == 157 && (d)[4] == 1 && (d)[5] == 42 && WEBP_KEY(d, 6) && WEBP_KEY(d, 8))
#define WEBP_FRAME_FITS(w, h, x, y, width, height) ((x) + (width) <= (w) && (y) + (height) <= (h))

#ifdef WEBP_CHECK_HEADERS
static int
webp_accept_anmf(uint32_t size)
{
	return WEBP_ANMF_HEADER(size);
}

static int
webp_accept_picture(const uint8_t *d, uint32_t size, int lossless)
{
	return WEBP_PICTURE_HEADER(d, size, lossless);
}

static int
webp_accept_place(int w, int h, int x, int y, int width, int height)
{
	return WEBP_FRAME_FITS(w, h, x, y, width, height);
}
#endif
