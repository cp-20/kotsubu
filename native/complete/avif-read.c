/* Still AVIF files for JavaScript: readAvif() in render.mjs calls these in their order here. Our own decoder reads them. */
#include "../avif-reader.h"
#include "../options.h"
#include <emscripten/emscripten.h>
#include <stdlib.h>

static struct {
	int status;
	AvifStill still;
} result;

/* What is in the file, reduced to at most these sides unless they are 0. The words are the status and then an AvifStill.
 * A status of 415 means that the libraries have to try it. */
EMSCRIPTEN_KEEPALIVE
const void *
read_still(const uint8_t *data, uint32_t size, int bound_w, int bound_h, int ways)
{
	result.still = (AvifStill) { .bound_w = bound_w, .bound_h = bound_h, .kernel = EFFORT_IN(ways) == EFFORT_FAST ? KERNEL_SHORT : KERNEL_LANCZOS };
	result.status = read_avif(&result.still, data, size);
	return &result;
}

EMSCRIPTEN_KEEPALIVE
void
read_free(void)
{
	free(result.still.pixels);
	result.still.pixels = NULL;
}
