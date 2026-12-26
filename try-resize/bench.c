/* The resizers alone, fed like the readers do it */
#include <emscripten.h>
#include <stdlib.h>
#include <string.h>
#include "resize.h"
#include "planes.h"

/* The rows come from a small buffer, as from a reader, because the whole picture isn't in the cache. With `idle`, this only copies them.
 * png: rows in groups of up to 8, and rows that are the same as the one above without a stride */
EMSCRIPTEN_KEEPALIVE int
pixels(int w, int h, int out_w, int out_h, int alpha, int kernel, int png, const uint8_t *in, const uint8_t *same, uint8_t *out, int idle)
{
	Filter *const f = resize_new(w, h, out_w, out_h, 1, alpha, 0, 0, kernel);
	if (!f)
		return 1;
	const int most = png ? 8 : 16, stride = 4 * w + 64;
	uint8_t *const ring = malloc(stride * most);
	for (int y = 0; y < h;) {
		int n = 1;
		while (y + n < h && n < most && (y + n) % most && !(png && same[y + n]))
			n++;
		uint8_t *const at = ring + stride * (y % most);
		for (int i = 0; i < n; i++)
			memcpy(at + stride * i, in + 4 * w * (y + i), 4 * w);
		if (!idle)
			resize_rows(f, at, stride, n, out);
		y += n;
		int again = 0;
		while (png && y + again < h && same[y + again])
			again++;
		if (again && !idle)
			resize_rows(f, at + stride * (n - 1), 0, again, out);
		y += again;
	}
	free(ring);
	resize_free(f);
	return 0;
}

/* A plane of `stride` bytes per row, 16 rows (or 8 for colors) at a time */
EMSCRIPTEN_KEEPALIVE int
plane(int w, int h, int out_w, int out_h, int color, const uint8_t *in, int stride, uint8_t *out, int out_stride, int idle)
{
	const int s = 1 + color;
	const Side x = { w, out_w, 1, s, (w + s - 1) / s }, y = { h, out_h, 1, s, (h + s - 1) / s };
	Plane *const p = plane_new(x, y, 1, color, JPEG_RANGE, NULL, out, out_stride);
	if (!p)
		return 1;
	/* Decoders keep the rows that are still necessary. */
	const int room = plane_window(p) + 3 * 16;
	uint8_t *const ring = malloc(room * stride);
	int first = 0;
	for (int end = 0; end < y.from;) {
		const int next = end + 16 / s < y.from ? end + 16 / s : y.from;
		if (next - first > room) {
			const int keep = idle ? end : plane_next(p) < end ? plane_next(p) : end;
			memmove(ring, ring + (keep - first) * stride, (end - keep) * stride);
			first = keep;
		}
		memcpy(ring + (end - first) * stride, in + end * stride, (next - end) * stride);
		end = next;
		if (!idle)
			plane_rows(p, ring, stride, first, end);
	}
	free(ring);
	plane_free(p);
	return 0;
}

/* The same with rows that arrive in any number at a time */
EMSCRIPTEN_KEEPALIVE int
pieces(int w, int h, int out_w, int out_h, int alpha, int kernel, unsigned seed, const uint8_t *in, uint8_t *out)
{
	Filter *const f = resize_new(w, h, out_w, out_h, 1 + seed % 8, alpha, seed / 8 % 8, seed / 64 % 8, kernel);
	if (!f)
		return 1;
	const int most = seed % 3 ? 1 + seed / 512 % 40 : h;
	for (int y = 0; y < h;) {
		seed = seed * 1664525 + 1013904223;
		const int n = 1 + (seed >> 8) % most, rows = n < h - y ? n : h - y;
		resize_rows(f, in + 4 * w * y, 4 * w, rows, out);
		y += rows;
	}
	resize_free(f);
	return 0;
}
