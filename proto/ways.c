/* What the trial says with bands of several sizes, and the real sizes both ways */
#include "../native/png-writer.c"
#include <emscripten.h>
enum { NUMBERS = 32 };
static uint32_t out[NUMBERS];
static void bands_of(Writer *w, int count, int rows, uint32_t *to)
{
	const int h = w->from.h;
	if (rows * count > h) count = 1, rows = rows < h ? rows : h;
	for (int i = 0; i < count; i++) {
		const int first = (int) ((2ll * i + 1) * (h - rows) / (2 * count));
		to[0] += size_of_band(w, first, rows, NO_FILTER);
		to[1] += size_of_band(w, first, rows, IN_GROUPS);
	}
}
EMSCRIPTEN_KEEPALIVE uint32_t *ways(const uint8_t *px, int width, int height)
{
	static Output file;
	memset(out, 0, sizeof(out));
	output_clear(&file);
	const PngPicture p = { .pixels = px, .w = width, .h = height };
	Writer w = { .from = p, .stride = 4 * (size_t) width, .out = &file, .most = SIZE_MAX, .patient = 1 };
	w.palette = malloc(sizeof(Palette)); w.indices = malloc(INDICES); w.deflater = deflate_new();
	choose_kind(&w); measure_rows(&w);
	if (w.kind != PALETTE && width * height > SMALL && width > BLOCK && height > 1) {
		out[0] = 1 + w.kind; out[1] = rate_filters(&w);
		out[2] = size_of(&w, NO_FILTER); out[3] = size_of(&w, IN_GROUPS);
		bands_of(&w, 4, 8, out + 4); bands_of(&w, 4, 16, out + 6); bands_of(&w, 4, 32, out + 8); bands_of(&w, 8, 8, out + 10); bands_of(&w, 8, 16, out + 12);
		bands_of(&w, 16, 8, out + 14); bands_of(&w, 1, 32, out + 16); bands_of(&w, 2, 16, out + 18);
	}
	deflate_free(w.deflater); free(w.palette); free(w.indices);
	return out;
}
