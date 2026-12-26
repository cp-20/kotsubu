#include <emscripten.h>
#include "vp8l.h"
extern unsigned rounds;
static Vp8l *v; static Buffer out;
EMSCRIPTEN_KEEPALIVE unsigned rounds_of(const uint32_t *p, int w, int h) { if (!v) v = vp8l_new(0); out.size = 0; rounds = 0; if (vp8l_colors(v, p, w, w, h, 1, &out) == 415) vp8l_any(v, p, w, w, h, &out); return rounds; }
