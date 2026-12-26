/* Only the calls that a conversion makes, for any version */
#include <emscripten.h>
#include "vp8l.h"
static Vp8l *v; static Buffer out;
EMSCRIPTEN_KEEPALIVE int size_of(const uint32_t *p, int w, int h, int way)
{
	if (!v) v = vp8l_new(NEW);
	out.size = 0;
	int status = vp8l_colors(v, p, w, w, h, 1, &out);
	if (status == 415) status = vp8l_any(v, p, w, w, h, &out);
	return status ? -1 : (int) out.size;
}
EMSCRIPTEN_KEEPALIVE uint8_t *data(void) { return out.data; }
