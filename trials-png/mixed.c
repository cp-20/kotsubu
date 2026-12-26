/* The filters of whole pictures, with the kernels of the reader, and with one for four rows that each have Paeth or the average */
#include <emscripten.h>
#include "../native/png-reader.c"
#include "mixed.h"
static PngReader r;
static uint8_t *ring, *data;
static int height;
EMSCRIPTEN_KEEPALIVE uint8_t *
begin(int w, int h, int type)
{
	free(ring), free(data), free(r.zeros);
	r = (PngReader) { .w = w, .full_w = w, .type = type, .depth = 8 };
	describe_rows(&r);
	height = h;
	ring = malloc(8 * (4 * w + SLACK));
	r.zeros = calloc(4 * w + SLACK, 1);
	return data = calloc(h * r.stride + SLACK, 1);
}
#define SUM() do { if (sum) for (int k = 0; k < n; k++) for (int x = 0; x < 4 * r.w; x++) all = all * 31 + ring[(place + k) * size + x]; } while (0)
/* which: for each pattern of four rows (bit k: row k has the average), whether they go together */
EMSCRIPTEN_KEEPALIVE uint32_t
undo(int which, int sum)
{
	const size_t size = 4 * r.w + SLACK, stride = r.stride;
	const uint8_t *above = r.zeros;
	uint32_t all = 0;
	for (int y = 0, place = 0, n; y < height; y += n, place += n) {
		const uint8_t *const row = data + y * stride, *const in = row + 1;
		const int left = height - y;
#define F(k) row[(k) * stride]
		n = 1;
		if (F(0) >= 3 && left >= 4 && F(1) >= 3 && F(2) >= 3 && F(3) >= 3) {
			const int p = (F(0) == 3) | (F(1) == 3) << 1 | (F(2) == 3) << 2 | (F(3) == 3) << 3;
			if (p == 0 || p == 15 || which >> p & 1)
				n = p == 0 || p == 15 ? 4 : 5;
		}
		if (n == 1 && F(0) >= 3 && left >= 2 && F(1) == F(0))
			n = 2;
		const int kind = n;
		n = n == 5 ? 4 : n;
		if (place + n > 8)
			place = 0;
		uint8_t *const a = ring + place * size;
		if (kind == 5)
			four_mixed_rows(&r, in, above, a, a + size, a + 2 * size, a + 3 * size);
		else if (kind == 4)
			(F(0) == PAETH ? four_paeth_rows : four_average_rows)(&r, in, above, a, a + size, a + 2 * size, a + 3 * size);
		else if (kind == 2)
			(F(0) == PAETH ? paeth_rows : average_rows)(&r, in, above, a, a + size);
		else
			direct_row(&r, in, above, a, F(0));
		above = a + (n - 1) * size;
		SUM();
	}
	return all;
}
