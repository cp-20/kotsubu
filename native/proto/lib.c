/* libwebp's lossy encoder with a switch for each of its parts. Knobs: 0 method, 1 segments, 2 sns, 3 filter strength, 4 sharpness of
 * the filter, 5 filter type, 6 partition limit (100: no modes for 4x4 blocks), 7 level of rate-distortion optimization (0 to 3),
 * 8 no part of sns for segments, 9 none for the steps of colors, 10 none for texture in modes, 11 no sharpening of waves,
 * 12 planes as ours: means of 2 x 2 pixels, 13 the exact number instead of a quality curve: steps for a place, 14 passes, 15 our finer steps for means,
 * 16 to 18 modes for 16x16, 4x4, colors: the bits of levels don't count */
#include <emscripten.h>
#include <math.h>
#include <string.h>
#include "src/webp/encode.h"
static float K[80];
static int stats[64];
int lib_rd = -1, lib_segments = 1, lib_colors = 1, lib_texture = 1, lib_sharpen = 1, lib_r16 = 1, lib_r4 = 1, lib_ruv = 1, lib_steps = 0;
EMSCRIPTEN_KEEPALIVE float *knobs(void) { return K; }
EMSCRIPTEN_KEEPALIVE int *numbers(void) { return stats; }
static int knob(int i, int usual) { return K[i] == K[i] ? (int) K[i] : usual; }
static uint8_t rounded(float x) { return x < 0 ? 0 : x > 255 ? 255 : (uint8_t) lrintf(x); }
static uint8_t *place;
static size_t size;
static int put(const uint8_t *data, size_t n, const WebPPicture *p) { memcpy(place + size, data, n); size += n; return 1; }
EMSCRIPTEN_KEEPALIVE int encode(const uint8_t *bgra, int w, int h, int quality, uint8_t *to)
{
	WebPConfig c;
	WebPPicture p;
	WebPConfigInit(&c); WebPPictureInit(&p);
	c.quality = quality; c.method = knob(0, 4); c.segments = knob(1, 4); c.sns_strength = knob(2, 50); c.filter_strength = knob(3, 60);
	c.filter_sharpness = knob(4, 0); c.filter_type = knob(5, 1); c.partition_limit = knob(6, 0); c.pass = knob(14, 1);
	lib_rd = knob(7, -1); lib_segments = !knob(8, 0); lib_colors = !knob(9, 0); lib_texture = !knob(10, 0); lib_sharpen = !knob(11, 0);
	lib_r16 = !knob(16, 0); lib_r4 = !knob(17, 0); lib_ruv = !knob(18, 0); lib_steps = knob(15, 0);
	p.width = w; p.height = h; p.writer = put; place = to; size = 0;
	if (knob(12, 0)) {
		p.use_argb = 0;
		if (!WebPPictureAlloc(&p)) return 0;
		for (int y = 0; y < h; y++) for (int x = 0; x < w; x++) { const uint8_t *q = bgra + 4 * (y * w + x); p.y[y * p.y_stride + x] = rounded(16 + (65.481f * q[2] + 128.553f * q[1] + 24.966f * q[0]) / 255); }
		for (int y = 0; y < (h + 1) / 2; y++) for (int x = 0; x < (w + 1) / 2; x++) {
			float s[3] = { 0 };
			for (int i = 0; i < 4; i++) { const int a = 2 * x + i % 2, b = 2 * y + i / 2; const uint8_t *q = bgra + 4 * ((b < h ? b : h - 1) * w + (a < w ? a : w - 1)); for (int k = 0; k < 3; k++) s[k] += q[k] / 4.f; }
			p.u[y * p.uv_stride + x] = rounded(128 + (-37.797f * s[2] - 74.203f * s[1] + 112.f * s[0]) / 255);
			p.v[y * p.uv_stride + x] = rounded(128 + (112.f * s[2] - 93.786f * s[1] - 18.214f * s[0]) / 255);
		}
	}
	else if (!WebPPictureImportBGRX(&p, bgra, 4 * w)) return 0;
	const int ok = WebPEncode(&c, &p);
	WebPPictureFree(&p);
	return ok ? (int) size : 0;
}
