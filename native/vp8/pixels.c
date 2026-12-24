#include "pixels.h"

/* One of the colors at pixel (x, y): 9 / 16 of the nearest sample, 3 / 16 of the
 * next one in each direction, and 1 / 16 of the one behind both. The samples are
 * in the middle of 2 × 2 pixels. */
static int
color_at(const uint8_t *plane, int stride, int w, int h, int x, int y)
{
	const int cw = (w + 1) / 2, ch = (h + 1) / 2, near_x = x / 2, near_y = y / 2;
	int far_x = near_x + (x & 1 ? 1 : -1), far_y = near_y + (y & 1 ? 1 : -1);
	far_x = far_x < 0 || far_x >= cw ? near_x : far_x;
	far_y = far_y < 0 || far_y >= ch ? near_y : far_y;
	const uint8_t *const near = plane + (int64_t) near_y * stride, *const far = plane + (int64_t) far_y * stride;
	return (9 * near[near_x] + 3 * near[far_x] + 3 * far[near_x] + far[far_x] + 8) >> 4;
}

static uint8_t
nearest(int v)
{
	return v < 0 ? 0 : v >> 6 > 255 ? 255 : v >> 6;
}

void
vp8_pixels(const Vp8Rows *rows, int w, int h, int y, int count, const uint8_t *alpha, uint8_t *out, int stride)
{
	/* Row 0 of the colors */
	const int64_t before = (int64_t) (rows->first / 2) * rows->color_stride;
	for (; count--; y++, out += stride)
		for (int x = 0; x < w; x++) {
			const int u = color_at(rows->u - before, rows->color_stride, w, h, x, y);
			const int v = color_at(rows->v - before, rows->color_stride, w, h, x, y);
			const int light = rows->y[(int64_t) (y - rows->first) * rows->stride + x] * 19077 >> 8;
			out[4 * x] = nearest(light + (u * 33050 >> 8) - 17685);
			out[4 * x + 1] = nearest(light - (u * 6419 >> 8) - (v * 13320 >> 8) + 8708);
			out[4 * x + 2] = nearest(light + (v * 26149 >> 8) - 14234);
			out[4 * x + 3] = alpha ? *alpha++ : 255;
		}
}
