/* Sizes and times of all ways to write a picture, for experiments */
#include <emscripten.h>
#include "vp8l-any.c"
#ifdef WHOLE
#define WHOLE_SIZE , (size_t) w * h
#else
#define WHOLE_SIZE
#endif
static Vp8l *v; static Buffer out;
/* way -1: the real choice with all colors, -2: the same after trying a palette */
EMSCRIPTEN_KEEPALIVE int size_of(const uint32_t *p, int w, int h, int way)
{
	if (!v) v = vp8l_new(0);
	out.size = 0;
	int status = 415;
	if (way == -2) { status = vp8l_colors(v, p, w, w, h, 1, &out); if (status != 415) return status ? -1 : (int) out.size; way = -1; }
	if (way < 0) status = vp8l_any(v, p, w, w, h, &out);
	else {
		Photo s; photo_new(&s, p, VP8L_REACH(w, w, h), w, w, h WHOLE_SIZE);
		status = write_chosen(v, &s, (size_t) w * h, (Choice) { CACHE_BITS, way }, &out);
		free(s.tiles);
	}
	return status ? -1 : (int) out.size;
}
EMSCRIPTEN_KEEPALIVE uint8_t *data(void) { return out.data; }
