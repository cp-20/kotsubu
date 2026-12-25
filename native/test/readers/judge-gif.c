/* The brightness and colors that the package makes of an opaque GIF screen at once, for
 * judge.mjs */
#include <emscripten.h>
#include <stdlib.h>
#include <string.h>
#include "../../gif-planes.h"
#include "../../gif-reader.h"
#include "../../marks.h"

/* A value of brightness for each new pixel, then one of each color for 2 × 2 of them. `grid`
 * is that of planes_new(). */
EMSCRIPTEN_KEEPALIVE uint8_t *
video_planes(const uint32_t *bgra, int w, int h, int out_w, int out_h, int grid)
{
	const int half_w = (out_w + 1) / 2, half_h = (out_h + 1) / 2, bytes = 2 * MARK_WORDS(w) * h;
	uint32_t *const words = malloc(4 * w * h + 32);
	uint16_t *const marks = malloc(bytes);
	uint8_t *const all = malloc(out_w * out_h + 2 * half_w * half_h), *out = all;
	Planes *const p = planes_new(w, h, out_w, out_h, grid);
	if (!words || !marks || !all || !p)
		abort();
	for (int i = 0; i < w * h; i++)
		words[i] = video_color(bgra[i]);
	memset(marks, 0xff, bytes);
	planes_update(p, (const uint8_t *) words, NULL, (Rect) { 0, 0, w, h }, marks);
	const Vp8Planes v = planes_view(p);
	for (int y = 0; y < out_h; y++, out += out_w)
		memcpy(out, v.y + y * v.stride, out_w);
	for (int i = 0; i < 2; i++)
		for (int y = 0; y < half_h; y++, out += half_w)
			memcpy(out, (i ? v.v : v.u) + y * (v.stride / 2), half_w);
	planes_free(p);
	free(words);
	free(marks);
	return all;
}
