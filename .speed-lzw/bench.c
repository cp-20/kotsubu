/* Only the LZW reader of one version: all images of a GIF file, one after the other, into the same room */
#include <stdint.h>
#include <stdlib.h>
#include <emscripten.h>
#include READER
typedef struct { int at, bits, count; } Image;
static uint8_t *room;
EMSCRIPTEN_KEEPALIVE void *start(void) { room = calloc(1, 60000000); return room; }
EMSCRIPTEN_KEEPALIVE double run(const uint8_t *data, int size, const Image *v, int n, int times) {
	const double t = emscripten_get_now();
	for (int k = 0; k < times; k++) for (int i = 0; i < n; i++) lzw_decode(data, v[i].at, size, v[i].bits, room, v[i].count);
	return emscripten_get_now() - t;
}
EMSCRIPTEN_KEEPALIVE uint32_t check(const uint8_t *data, int size, const Image *v, int n) {
	uint32_t sum = 0;
	for (int i = 0; i < n; i++) { const uint32_t m = lzw_decode(data, v[i].at, size, v[i].bits, room, v[i].count); sum = sum * 31 + m; for (uint32_t k = 0; k < m; k++) sum = sum * 31 + room[LZW_FRONT + k]; }
	return sum;
}
/* 3 cycles for each product */
EMSCRIPTEN_KEEPALIVE double clock_speed(uint32_t x) { const double t = emscripten_get_now(); for (int i = 0; i < 10000000; i++) x = x * 0x01234567 + 1; const double ms = emscripten_get_now() - t; return x == 7 ? 0 : 1e7 * 4 / ms / 1e3; }
