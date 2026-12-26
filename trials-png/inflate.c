/* Decompress a stream again and again, like the PNG reader does: with the last 32 KB in front of the next rows */
#include ZLIB
#include <emscripten.h>
enum { AHEAD = 65536 };
static uint8_t window[ZLIB_HISTORY + AHEAD + ZLIB_SLACK];
EMSCRIPTEN_KEEPALIVE uint32_t
inflate_all(const uint8_t *data, size_t size, size_t *sum)
{
	ZlibReader *const z = zlib_new();
	size_t out = 0, all = 0;
	uint32_t check = 0;
	for (;;) {
		if (out >= ZLIB_HISTORY + AHEAD) {
			memmove(window, window + out - ZLIB_HISTORY, ZLIB_HISTORY);
			out = ZLIB_HISTORY;
		}
		const size_t before = out;
		const int result = zlib_read(z, data, size, window, &out, ZLIB_HISTORY + AHEAD);
		all += out - before;
		if (sum) for (size_t i = before; i < out; i++) check = check * 31 + window[i];
		if (result != ZLIB_FULL) {
			if (result != ZLIB_END) check = 0;
			break;
		}
	}
	zlib_free(z);
	if (sum) *sum = all;
	return check;
}
