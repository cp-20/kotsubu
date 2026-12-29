#include "pixels.h"
#include <string.h>
#include "../simd.h"

/* The samples of the colors are in the middle of 2 × 2 pixels. A pixel gets 9 / 16
 * of the nearest one, 3 / 16 of the next one in each direction, and 1 / 16 of the
 * one behind both. So first there are sums of 3 / 4 and 1 / 4 of two rows, and then
 * the same with their neighbours. Nothing is rounded before the colors are RGB. */

/* The colors of a row begin here in the planes: the nearest ones, and those of the
 * row next to them. */
typedef struct {
	uint32_t near, far;
} Colors;

/* The sums for eight samples from here on, times 4 */
INLINE vec
sums(const uint8_t *planes, Colors rows, uint32_t at)
{
	const uint8_t *const near = planes + rows.near, *const far = planes + rows.far;
	return wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_load8x8(near + at), SPLAT16(3)), wasm_u16x8_load8x8(far + at));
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

/* Sixteen pixels, from colors as spread() makes them. Brightness goes from 16 to 235 and colors from 16 to 240 (ITU-R
 * BT.601), so the factors are 255 / 219 for brightness, 1.402 and 1.772 times
 * 255 / 224 for red and blue, and for green what is left of the others. */
INLINE void
put_colored(const uint8_t *light, const vec u[2], const vec v[2], vec alpha, uint8_t *out)
PROMISE(
	needs(object(light, 16) && object(u, 32) && object(v, 32) && object(out, 64))
	writes(bytes(out, 64))
)
{
	const vec y = wasm_v128_load(light), zero = wasm_i8x16_const_splat(0);
	vec b[2], g[2], r[2];
	for (int i = 0; i < 2; i++) {
		/* y times 128 */
		const vec half = wasm_u16x8_shr(i ? zip_high8(zero, y) : zip_low8(zero, y), 1);
		/* 16 is black, and 32 is half a level */
		const vec gray = wasm_i16x8_sub(times(half, SPLAT16(19077)), SPLAT16(1192 - 32));
		b[i] = levels(gray, times(u[i], SPLAT16(16525)));
		g[i] = levels(gray, wasm_i16x8_add(times(u[i], SPLAT16(-3209)), times(v[i], SPLAT16(-6660))));
		r[i] = levels(gray, times(v[i], SPLAT16(13075)));
	}
	const vec bs = wasm_u8x16_narrow_i16x8(b[0], b[1]), gs = wasm_u8x16_narrow_i16x8(g[0], g[1]), rs = wasm_u8x16_narrow_i16x8(r[0], r[1]);
	const vec bg = zip_low8(bs, gs), ra = zip_low8(rs, alpha), bg2 = zip_high8(bs, gs), ra2 = zip_high8(rs, alpha);
	wasm_v128_store(out, zip_low16(bg, ra));
	wasm_v128_store(out + 16, zip_high16(bg, ra));
	wasm_v128_store(out + 32, zip_low16(bg2, ra2));
	wasm_v128_store(out + 48, zip_high16(bg2, ra2));
}

/* The same, from the sums around their colors */
INLINE void
put_pixels(const uint8_t *light, const Sums *blue, const Sums *red, vec alpha, uint8_t *out)
PROMISE(
	needs(object(light, 16) && object(blue, sizeof(Sums)) && object(red, sizeof(Sums)) && object(out, 64))
	writes(bytes(out, 64))
)
{
	vec u[2], v[2];
	spread(blue, u);
	spread(red, v);
	put_colored(light, u, v, alpha, out);
}

/* The sums around the last samples of a row, of which there are `left` in `here`
 * and `behind`. The last one goes on. */
static void
end_sums(Sums *s, int left)
PROMISE(needs(object(s, sizeof(Sums)) && left >= 1 && left <= 8) writes(*s))
{
	int16_t v[16];
	wasm_v128_store(v, s->here);
	wasm_v128_store(v + 8, s->behind);
	for (int i = left; i < 16; i++)
	COUNTS(i, 16, bytes(v, sizeof(v)))
		v[i] = v[left - 1];
	s->here = wasm_v128_load(v);
	s->behind = wasm_v128_load(v + 8);
}

/* A row of w pixels */
STEP void
put_row(const uint8_t *planes, uint32_t light, Colors blue, Colors red, const uint8_t *alpha, int w, uint8_t *out)
PROMISE(
	needs(w >= 1 && w <= 1 << 14 && light <= 1u << 30 && red.near <= 1u << 30 && red.far <= 1u << 30)
	needs(light + w <= blue.near && blue.near <= red.near && blue.far <= red.far)
	needs(object(planes, (red.near < red.far ? red.far : red.near) + (w + 1) / 2 + 16))
	needs(alpha == NULL || object(alpha, w))
	needs(object(out, 4 * w))
	writes(bytes(out, 4 * w))
)
{
	const vec opaque = wasm_i8x16_const_splat(-1);
	Sums u, v;
	u.here = sums(planes, blue, 0);
	v.here = sums(planes, red, 0);
	/* The first sample goes on. */
	u.before = wasm_i16x8_shuffle(u.here, u.here, 0, 0, 0, 0, 0, 0, 0, 0);
	v.before = wasm_i16x8_shuffle(v.here, v.here, 0, 0, 0, 0, 0, 0, 0, 0);
	for (int x = 0; x < w; x += 16)
	LOOP(writes(x, u, v, bytes(out, 4 * w)) keeps(x >= 0 && x % 16 == 0 && x < w + 16) lessens(w + 16 - x))
	{
		const int left = (w + 1) / 2 - x / 2;
		u.behind = sums(planes, blue, x / 2 + 8);
		v.behind = sums(planes, red, x / 2 + 8);
		if (left < 9) {
			end_sums(&u, left);
			end_sums(&v, left);
		}
		if (w - x >= 16)
			put_pixels(planes + light + x, &u, &v, alpha ? wasm_v128_load(alpha + x) : opaque, out + 4 * x);
		else {
			uint8_t last[64], a[16];
			memset(a, 255, 16);
			if (alpha)
				memcpy(a, alpha + x, w - x);
			put_pixels(planes + light + x, &u, &v, wasm_v128_load(a), last);
			memcpy(out + 4 * x, last, 4 * (size_t) (w - x));
		}
		u.before = u.here;
		v.before = v.here;
		u.here = u.behind;
		v.here = v.behind;
	}
}

/* The colors for row y of the picture in one of the planes. `last` is the last row
 * there. If there is no other row, the nearest one counts twice. */
static Colors
colors_of(const Vp8Rows *rows, uint32_t plane, int y, int last)
PROMISE(
	needs(object(rows, sizeof(*rows)) && VP8_ROWS(rows) && (plane == rows->u || plane == rows->v))
	needs(y >= rows->first && y / 2 <= last && last <= 1 << 13 && y / 2 - rows->first / 2 < rows->room / 2)
	needs(y % 2 == 0 || y / 2 == last || y / 2 + 1 - rows->first / 2 < rows->room / 2)
	needs(rows->first == 0 || y >= rows->first + 2)
	writes()
	gives(returned.near >= plane && returned.near <= plane + rows->u / 4 - rows->color_stride)
	gives(returned.far >= plane && returned.far <= plane + rows->u / 4 - rows->color_stride)
)
{
	const int first = rows->first / 2, next = y / 2 + (y & 1 ? 1 : -1), far = next < 0 || next > last ? y / 2 : next;
	half_planes(rows->room, rows->stride);
	const uint32_t near = line_start(y / 2 - first, rows->room / 2, rows->color_stride);
	return (Colors) { plane + near, plane + line_start(far - first, rows->room / 2, rows->color_stride) };
}

void
vp8_pixels(const Vp8Rows *rows, int w, int h, int y, int count, const uint8_t *alpha, uint8_t *out, int stride)
{
	const int last = (h + 1) / 2 - 1;
	for (int i = 0; i < count; i++)
	COUNTS(i, count, bytes(out, PRODUCT(count, stride)))
		put_row(rows->y, line_start(y + i - rows->first, rows->room, rows->stride), colors_of(rows, rows->u, y + i, last),
			colors_of(rows, rows->v, y + i, last), alpha ? alpha + line_start(i, count, w) : NULL, w, out + line_start(i, count, stride));
}

/* 16 samples of a color, minus 128 and times 256 */
INLINE void
own_colors(const uint8_t *samples, vec out[2])
{
	const vec signs = wasm_v128_xor(wasm_v128_load(samples), SPLAT8(-128)), zero = wasm_i8x16_const_splat(0);
	out[0] = zip_low8(zero, signs);
	out[1] = zip_high8(zero, signs);
}

/* Proof: any-loads */
void
vp8_colored_pixels(const uint8_t *planes, uint32_t size, int plane_stride, int w, int h, uint8_t *out)
{
	const vec opaque = wasm_i8x16_const_splat(-1);
	for (int y = 0; y < h; y++)
	COUNTS(y, h, bytes(out, PRODUCT(h, 4 * w)))
	{
		const uint8_t *const light = planes + line_start(y, h, plane_stride), *const blue = light + size, *const red = blue + size;
		uint8_t *const row = out + line_start(y, h, 4 * w);
		for (int x = 0; x < w; x += 16)
		LOOP(writes(x, bytes(out, PRODUCT(h, 4 * w))) keeps(x >= 0 && x % 16 == 0 && x < w + 16) lessens(w + 16 - x))
		{
			uint8_t last[64];
			const int whole = w - x >= 16;
			vec u[2], v[2];
			own_colors(blue + x, u);
			own_colors(red + x, v);
			put_colored(light + x, u, v, opaque, whole ? row + 4 * x : last);
			if (!whole)
				memcpy(row + 4 * x, last, 4 * (size_t) (w - x));
		}
	}
}
