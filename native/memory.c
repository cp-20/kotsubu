/* Whether a module could not get more memory. Many libraries report this
 * like a damaged file, or abort. modules.mjs asks for it after a failure. */
#include <emscripten/emscripten.h>
#include <stddef.h>

static int refused;

/* The linker replaces emscripten_resize_heap() with this. */
int __real_emscripten_resize_heap(size_t size);

int
__wrap_emscripten_resize_heap(size_t size)
{
	const int grown = __real_emscripten_resize_heap(size);
	refused |= !grown;
	return grown;
}

EMSCRIPTEN_KEEPALIVE
int
exhausted(void)
{
	return refused;
}
