/* The deflate reader alone, as read_pixels() uses it, for measurements */
#include <emscripten/emscripten.h>
#include <stdlib.h>
#include <string.h>
#include "zlib-reader.h"
EMSCRIPTEN_KEEPALIVE double
inflate_it(const uint8_t *in, size_t n, size_t total, size_t stride, int check)
{
	const size_t end = (stride > ZLIB_HISTORY ? stride : ZLIB_HISTORY) + 65536;
	uint8_t *const window = malloc(end + ZLIB_SLACK + 600);
	ZlibReader *z = zlib_new();
	size_t out = 0, all = 0;
	uint32_t hash = 1;
	int r;
	for (;;) {
		const size_t start = out;
		const size_t stop = out + (total - all) < end ? out + (total - all) : end;
		r = zlib_read(z, in, n, window, &out, stop);
		if (check)
			for (size_t i = start; i < out; i++)
				hash = (hash ^ window[i]) * 16777619;
		all += out - start;
		if (r != ZLIB_FULL || all >= total)
			break;
		memmove(window, window + out - ZLIB_HISTORY, ZLIB_HISTORY);
		out = ZLIB_HISTORY;
	}
	zlib_free(z);
	free(window);
	return check ? hash + 4294967296.0 * (r + 1) : (double) all;
}
