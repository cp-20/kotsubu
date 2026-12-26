/* The lossy encoder alone, for measurements */
#include <emscripten.h>
#include <stdint.h>
static uint32_t stat[64];
#include "vp8/encoder.c"
static Output out;
EMSCRIPTEN_KEEPALIVE uint32_t *stats(void) { return stat; }
/* 4 cycles for each round: a multiplication and an exclusive or that wait for each other */
EMSCRIPTEN_KEEPALIVE unsigned chain(unsigned x, unsigned c, unsigned y, int n) { while (n--) x = (x * c) ^ y; return x; }
/* pixels: BGRA, or planes with complete macroblocks */
EMSCRIPTEN_KEEPALIVE int encode(const uint8_t *pixels, int w, int h, int quality, int planes)
{
	Vp8Tuning t;
	vp8_tuning(&t, quality);
	Vp8 *const v = vp8_new(&t);
	if (!v || !(planes ? vp8_add_planes(v, pixels, w, h) : vp8_add(v, pixels, 4 * w, w, h, NULL, 0)) || !vp8_flush(v)) return 0;
	output_clear(&out);
	vp8_write(v, 0, &out);
	vp8_free(v);
	uint32_t n = 0;
	for (const Piece *q = out.first; q; q = q->next) n += q->size;
	return n;
}
/* A checksum of the last result */
/* The last result as a whole file */
EMSCRIPTEN_KEEPALIVE int file(uint8_t *to)
{
	uint32_t n = 0, all;
	for (const Piece *q = out.first; q; q = q->next) { memcpy(to + 20 + n, q->data, q->size); n += q->size; }
	all = 12 + n + (n & 1);
	memcpy(to, "RIFF", 4); memcpy(to + 4, &all, 4); memcpy(to + 8, "WEBPVP8 ", 8); memcpy(to + 16, &n, 4); to[20 + n] = 0;
	return 8 + all;
}
EMSCRIPTEN_KEEPALIVE unsigned result(void)
{
	unsigned s = 2166136261u;
	for (const Piece *q = out.first; q; q = q->next) for (size_t i = 0; i < q->size; i++) s = (s ^ q->data[i]) * 16777619u;
	return s;
}
