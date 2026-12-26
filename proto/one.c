/* One version of the PNG writer, for turns.mjs */
#include <emscripten.h>
#include <png.h>
#include <stdlib.h>
#include <string.h>
#include "png-writer.h"
static Output out;
EMSCRIPTEN_KEEPALIVE int convert(const uint8_t *px, int w, int h) { output_clear(&out); const PngPicture p = { .pixels = px, .w = w, .h = h }; return png_write(&p, &out) ? (int) out.size : -1; }
/* 1 if the file has the same pixels */
EMSCRIPTEN_KEEPALIVE int check(const uint8_t *px, int w, int h)
{
	uint8_t *const file = malloc(out.size), *const back = malloc(4 * w * h); size_t at = 0;
	for (const Piece *q = out.first; q && at < out.size; q = q->next) { memcpy(file + at, q->data, q->size); at += q->size; }
	png_image image = { .version = PNG_IMAGE_VERSION }; int good = png_image_begin_read_from_memory(&image, file, out.size); image.format = PNG_FORMAT_BGRA;
	good = good && (int) image.width == w && (int) image.height == h && png_image_finish_read(&image, NULL, back, 0, NULL);
	for (int i = 0; good && i < w * h; i++) good = !memcmp(back + 4 * i, px + 4 * i, 4) || (!back[4 * i + 3] && !px[4 * i + 3]);
	free(file); free(back);
	return good;
}
EMSCRIPTEN_KEEPALIVE uint8_t *flat(void) { uint8_t *const file = malloc(out.size); size_t at = 0; for (const Piece *q = out.first; q && at < out.size; q = q->next) { memcpy(file + at, q->data, q->size); at += q->size; } return file; }
