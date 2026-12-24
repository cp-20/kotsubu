#include "pixels.h"
#include <string.h>
#include "../simd.h"

/* The samples of the colors are in the middle of 2 × 2 pixels. A pixel gets 9 / 16
 * of the nearest one, 3 / 16 of the next one in each direction, and 1 / 16 of the
 * one behind both. So first there are sums of 3 / 4 and 1 / 4 of two rows, and then
 * the same with their neighbours. Nothing is rounded before the colors are RGB. */

/* The sums for eight samples from here on, times 4 */
INLINE vec
sums(const uint8_t *near, const uint8_t *far)
{
	return wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_load8x8(near), SPLAT16(3)), wasm_u16x8_load8x8(far));
}

/* Eight of these sums and what is on both sides of them: the last one of `before`,
 * and the first one of `behind` */
typedef struct {
	vec before, here, behind;
} Sums;

/* A color of 16 pixels, minus 128 and times 256 */
INLINE void
spread(const Sums *s, vec out[2])
{
	const vec most = wasm_i16x8_mul(s->here, SPLAT16(3)), middle = SPLAT16(2048);
	const vec left = wasm_i16x8_add(most, wasm_i16x8_shuffle(s->before, s->here, 7, 8, 9, 10, 11, 12, 13, 14));
	const vec right = wasm_i16x8_add(most, wasm_i16x8_shuffle(s->here, s->behind, 1, 2, 3, 4, 5, 6, 7, 8));
	out[0] = wasm_i16x8_shl(wasm_i16x8_sub(zip_low16(left, right), middle), 4);
	out[1] = wasm_i16x8_shl(wasm_i16x8_sub(zip_high16(left, right), middle), 4);
}

/* Eight values of 64 levels each to bytes. Too large sums stay too large. */
INLINE vec
levels(vec a, vec b)
{
	return wasm_i16x8_shr(wasm_i16x8_add_sat(a, b), 6);
}

/* Sixteen pixels. Brightness goes from 16 to 235 and colors from 16 to 240 (ITU-R
 * BT.601), so the factors are 255 / 219 for brightness, 1.402 and 1.772 times
 * 255 / 224 for red and blue, and for green what is left of the others. */
INLINE void
put_pixels(const uint8_t *light, const Sums *blue, const Sums *red, vec alpha, uint8_t *out)
{
	const vec y = wasm_v128_load(light), zero = wasm_i8x16_const_splat(0);
	vec u[2], v[2], b[2], g[2], r[2];
	spread(blue, u);
	spread(red, v);
	for (int i = 0; i < 2; i++) {
		/* y times 128 */
		const vec half = wasm_u16x8_shr(i ? zip_high8(zero, y) : zip_low8(zero, y), 1);
		/* 16 is black, and 32 is half a level */
		const vec gray = wasm_i16x8_sub(wasm_i16x8_q15mulr_sat(half, SPLAT16(19077)), SPLAT16(1192 - 32));
		b[i] = levels(gray, wasm_i16x8_q15mulr_sat(u[i], SPLAT16(16525)));
		g[i] = levels(gray, wasm_i16x8_add(wasm_i16x8_q15mulr_sat(u[i], SPLAT16(-3209)), wasm_i16x8_q15mulr_sat(v[i], SPLAT16(-6660))));
		r[i] = levels(gray, wasm_i16x8_q15mulr_sat(v[i], SPLAT16(13075)));
	}
	const vec bs = wasm_u8x16_narrow_i16x8(b[0], b[1]), gs = wasm_u8x16_narrow_i16x8(g[0], g[1]), rs = wasm_u8x16_narrow_i16x8(r[0], r[1]);
	const vec bg = zip_low8(bs, gs), ra = zip_low8(rs, alpha), bg2 = zip_high8(bs, gs), ra2 = zip_high8(rs, alpha);
	wasm_v128_store(out, zip_low16(bg, ra));
	wasm_v128_store(out + 16, zip_high16(bg, ra));
	wasm_v128_store(out + 32, zip_low16(bg2, ra2));
	wasm_v128_store(out + 48, zip_high16(bg2, ra2));
}

/* The sums around the last samples of a row, of which there are `left` in `here`
 * and `behind`. The last one goes on. */
static void
end_sums(Sums *s, int left)
{
	int16_t v[16];
	wasm_v128_store(v, s->here);
	wasm_v128_store(v + 8, s->behind);
	for (int i = left; i < 16; i++)
		v[i] = v[left - 1];
	s->here = wasm_v128_load(v);
	s->behind = wasm_v128_load(v + 8);
}

/* A row of w pixels. The rows of colors are the nearest one and the next one. */
STEP void
put_row(const uint8_t *light, const uint8_t *const blue[2], const uint8_t *const red[2], const uint8_t *alpha, int w, uint8_t *out)
{
	const vec opaque = wasm_i8x16_const_splat(-1);
	Sums u, v;
	u.here = sums(blue[0], blue[1]);
	v.here = sums(red[0], red[1]);
	/* The first sample goes on. */
	u.before = wasm_i16x8_shuffle(u.here, u.here, 0, 0, 0, 0, 0, 0, 0, 0);
	v.before = wasm_i16x8_shuffle(v.here, v.here, 0, 0, 0, 0, 0, 0, 0, 0);
	for (int x = 0; x < w; x += 16) {
		const int i = x / 2 + 8, left = (w + 1) / 2 - x / 2;
		u.behind = sums(blue[0] + i, blue[1] + i);
		v.behind = sums(red[0] + i, red[1] + i);
		if (left < 9) {
			end_sums(&u, left);
			end_sums(&v, left);
		}
		if (w - x >= 16)
			put_pixels(light + x, &u, &v, alpha ? wasm_v128_load(alpha + x) : opaque, out + 4 * x);
		else {
			uint8_t last[64], a[16];
			memset(a, 255, 16);
			if (alpha)
				memcpy(a, alpha + x, w - x);
			put_pixels(light + x, &u, &v, wasm_v128_load(a), last);
			memcpy(out + 4 * x, last, 4 * (size_t) (w - x));
		}
		u.before = u.here;
		v.before = v.here;
		u.here = u.behind;
		v.here = v.behind;
	}
}

void
vp8_pixels(const Vp8Rows *rows, int w, int h, int y, int count, const uint8_t *alpha, uint8_t *out, int stride)
{
	for (; count--; y++, out += stride, alpha += alpha ? w : 0) {
		/* Rows in the middle of nothing get the last one twice. */
		const int next = y / 2 + (y & 1 ? 1 : -1), last = (h + 1) / 2 - 1;
		const int64_t near = (int64_t) (y / 2 - rows->first / 2) * rows->color_stride;
		const int64_t far = next < 0 || next > last ? near : near + (next - y / 2) * rows->color_stride;
		put_row(rows->y + (int64_t) (y - rows->first) * rows->stride, (const uint8_t *const[]) { rows->u + near, rows->u + far },
			(const uint8_t *const[]) { rows->v + near, rows->v + far }, alpha, w, out);
	}
}
