#include "../native/png-writer.c"
#include <emscripten.h>
static uint32_t out[20]; static Output file; static uint8_t *flat_file;
static uint32_t with(Writer *w, enum Ways way, int patient) { w->patient = patient; const size_t n = size_of(w, way); w->patient = 1; return n; }
EMSCRIPTEN_KEEPALIVE uint8_t *flat(void) { return flat_file; }
EMSCRIPTEN_KEEPALIVE uint32_t *why(const uint8_t *px, int width, int height)
{
	memset(out, 0, sizeof(out)); output_clear(&file);
	const PngPicture p = { .pixels = px, .w = width, .h = height };
	Writer w = { .from = p, .stride = 4 * (size_t) width, .out = &file, .most = SIZE_MAX, .patient = 1 };
	w.palette = malloc(sizeof(Palette)); w.indices = malloc(INDICES); w.deflater = deflate_new();
	choose_layout(&w); out[0] = w.kind; out[1] = w.way;
	choose_kind(&w); measure_rows(&w);
	if (w.kind == PALETTE) { out[5] = with(&w, NO_FILTER, 1); out[6] = with(&w, IN_GROUPS, 0); w.kind = w.direct; w.depth = 8; measure_rows(&w); }
	out[12] = w.kind;
	if (width > BLOCK && height > 1) out[2] = rate_filters(&w);
	if (height >= TALL) for (int i = 0; i < BANDS; i++) { const int first = (2 * i + 1) * (height - BAND) / (2 * BANDS); out[3] += size_of_band(&w, first, BAND, NO_FILTER); out[4] += size_of_band(&w, first, BAND, IN_GROUPS); }
	out[7] = with(&w, NO_FILTER, 1); out[8] = with(&w, NO_FILTER, 0); out[9] = with(&w, IN_GROUPS, 0); out[10] = with(&w, EACH_ROW, 1); out[11] = with(&w, EACH_ROW, 0);
	deflate_free(w.deflater); free(w.palette); free(w.indices);
	output_clear(&file); png_write(&p, &file); free(flat_file); flat_file = malloc(file.size); size_t at = 0;
	for (const Piece *q = file.first; q && at < file.size; q = q->next) { memcpy(flat_file + at, q->data, q->size); at += q->size; }
	out[13] = file.size;
	return out;
}
