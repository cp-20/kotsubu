/* Functions of the package for prove.py: with fixed sizes, and with all
 * samples in memory. Compile this once for each subject. */
#define PROVE __attribute__((used, visibility("default"))) void

#if defined(PNG)
#include "../png-reader.c"

static PngReader
reader(int w, int step)
{
	PngReader r = { .w = w, .step = step, .stride = 1 + w * step, .opaque = wasm_i32x4_splat(step == 3 ? 0xff000000 : 0) };
	int8_t order[16];
	for (int i = 0; i < 16; i++)
		order[i] = i / 4 * step + (i % 4 == 3 ? step - 1 : 2 - i % 4);
	r.order = wasm_v128_load(order);
	return r;
}

PROVE
png_row(const uint8_t *in, const uint8_t *above, uint8_t *out, int w, int step, int filter)
{
	const PngReader r = reader(w, step);
	direct_row(&r, in, above, out, filter);
}

PROVE
png_two_rows(const uint8_t *in, const uint8_t *above, uint8_t *a, uint8_t *b, int w, int step)
{
	const PngReader r = reader(w, step);
	paeth_rows(&r, in, above, a, b);
}

#elif defined(JPEG)
#include "../jpeg-pixels.h"

PROVE
jpeg_color(uint8_t *out, const uint8_t *y, const uint8_t *u, const uint8_t *v, int n)
{
	color_row(out, y, u, v, n);
}

PROVE
jpeg_ink(uint8_t *out, const uint8_t *black, int n, int colors, int blacks)
{
	ink_row(out, black, n, colors, blacks);
}

PROVE
jpeg_enlarge(uint8_t *out, const uint8_t *near, const uint8_t *far, int n, int wide, int below, int16_t *sums)
{
	enlarge(out, near, far, n, wide, below, sums);
}

PROVE
jpeg_block(const int16_t *in, const int16_t *quant, uint8_t *out)
{
	inverse_8(in, quant, out, 8);
}

#elif defined(PLANES)
#include "../planes.c"

PROVE
planes_range(const uint8_t *in, uint8_t *out, int n, int color)
{
	convert_row(in, out, n, color);
}

#elif defined(LOSSLESS)
#include "../vp8l.c"

/* What the simple writer stores for four pixels, two in a row */
PROVE
lossless_rests(const uint32_t *restrict pixels, uint32_t *restrict rests)
{
	for (int i = 0; i < 4; i++)
		rests[i] = less_near(pixels + i, 2, i % 2, i / 2);
}

#elif defined(LOSSY)
#include "../vp8/encoder.c"
#define BPS 32               /* as in libwebp's decoder */
#include "../webp-transform.h"

/* A block from the 13 pixels around it, in the order of Edge */
PROVE
lossy_prediction(const uint8_t *edge, uint8_t *out, int mode)
{
	const vec e = wasm_v128_load(edge);
	wasm_v128_store(out, mode == MODE_DC ? predict_dc(e) : mode == MODE_TM ? predict_tm(e) : predict_mode(e, mode));
}

PROVE
lossy_block(const int16_t *pairs, const uint8_t *prediction, uint8_t *out)
{
	const vec p = wasm_v128_load(prediction);
	wasm_v128_store(out, reconstruct(wasm_v128_load(pairs), wasm_v128_load(pairs + 8),
		wasm_u16x8_extend_low_u8x16(p), wasm_u16x8_extend_high_u8x16(p)));
}

PROVE
lossy_decoded(const int16_t *in, uint8_t *pixels, int constant)
{
	if (constant)
		add_constant(in, pixels);
	else
		add_block(in, pixels);
}

PROVE
lossy_second(const int16_t *in, int16_t *out)
{
	second_inverse(in, out);
}

INLINE void
large(const uint8_t *above, const uint8_t *left, int16_t *restrict out, int n, int has_above, int has_left, int mode)
{
	Large p;
	vec v[32];
	large_edges(&p, above, left, n, has_above, has_left);
	large_prediction(&p, (const int[]) { MODE_DC, MODE_TM, MODE_V, MODE_H }[mode], n, v);
	for (int i = 0; i < 2 * n * n; i++)
		wasm_v128_store(out + 8 * i, v[i]);
}

/* A macroblock of brightness, or half as wide for colors, from what is above
 * and, from the bottom to the corner, what is left of it */
PROVE
lossy_large(const uint8_t *above, const uint8_t *left, int16_t *out, int color, int has_above, int has_left, int mode)
{
	if (color)
		large(above, left, out, 2, has_above, has_left, mode);
	else
		large(above, left, out, 4, has_above, has_left, mode);
}

#elif defined(RESIZE)
#include "../resize.c"

PROVE
resize_half(const uint8_t *a, const uint8_t *b, uint8_t *out, int n)
{
	half_opaque(b, a, 0, out, n);
}
#endif
