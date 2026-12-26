/* The real sizes of the pixels with each way, with trials */
#include "../native/png-writer.c"
#include <emscripten.h>
static uint32_t out[32]; static Output file;
static uint32_t real(Writer *w, enum Ways way) { output_clear(&file); w->way = way; w->patient = 1; compress_rows(w, 0, 0); return file.size; }
static uint32_t patient_groups;
EMSCRIPTEN_KEEPALIVE uint32_t *ways(const uint8_t *px, int width, int height)
{
	memset(out, 0, sizeof(out)); output_clear(&file);
	const PngPicture p = { .pixels = px, .w = width, .h = height };
	Writer w = { .from = p, .stride = 4 * (size_t) width, .out = &file, .most = SIZE_MAX, .patient = 1 };
	w.palette = malloc(sizeof(Palette)); w.indices = malloc(INDICES); w.deflater = deflate_new();
	choose_kind(&w); measure_rows(&w); out[0] = 1 + w.kind; out[1] = w.depth; out[2] = w.palette->count;
	if (w.kind == PALETTE) {
		out[3] = real(&w, width * height > SMALL ? IN_GROUPS : NO_FILTER);
		if (w.depth < 8) { w.depth = 8; measure_rows(&w); out[4] = real(&w, width * height > SMALL ? IN_GROUPS : NO_FILTER); }
		w.kind = w.direct; w.depth = 8; measure_rows(&w);
	}
	if (width > BLOCK && height > 1) {
		out[5] = rate_filters(&w); out[6] = real(&w, NO_FILTER); out[7] = real(&w, IN_GROUPS); out[8] = real(&w, EACH_ROW);
		if (height >= 64) for (int i = 0; i < 8; i++) { const int first = (2 * i + 1) * (height - 8) / 16; out[9] += size_of_band(&w, first, 8, NO_FILTER); out[10] += size_of_band(&w, first, 8, IN_GROUPS); out[11] += size_of_band(&w, first, 8, EACH_ROW); }
		out[12] = size_of(&w, NO_FILTER); out[13] = size_of(&w, EACH_ROW);
	}
	(void) patient_groups; deflate_free(w.deflater); free(w.palette); free(w.indices);
	return out;
}
