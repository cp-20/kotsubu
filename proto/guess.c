#include <emscripten.h>
#include "../native/webp-choice.c"
#include <stdlib.h>
EMSCRIPTEN_KEEPALIVE void *room(int n) { return malloc(n); }
EMSCRIPTEN_KEEPALIVE float guess(const uint32_t *p, int w, int h, int step, int what)
{
	Guess g;
	guess_sizes(&g, p, w, h, step);
	return what == 0 ? g.lossless : what == 1 ? g.lossy : g.repeats;
}
