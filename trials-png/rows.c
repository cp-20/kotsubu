/* Two or four staggered rows of Paeth or averages, on the rows of real files. Built with -DNEW=0.. for each version. */
#include ZLIB
#include <emscripten.h>
#include "simd.h"
enum { AVERAGE = 3, PAETH };
#define SLACK 64
INLINE vec load_pixel(const uint8_t *p) { return wasm_v128_load32_zero(p); }
INLINE vec
paeth(vec left, vec up, vec corner)
{
	const vec low = wasm_i16x8_min(left, up), high = wasm_i16x8_max(left, up);
	const vec t = wasm_i16x8_sub(wasm_i16x8_sub(wasm_i16x8_add(corner, wasm_i16x8_add(corner, corner)), up), left);
	const vec above = wasm_i16x8_gt(t, low), below = wasm_i16x8_gt(high, t);
	const vec end = wasm_v128_or(wasm_v128_andnot(low, below), wasm_v128_andnot(high, above));
	return wasm_v128_or(end, wasm_v128_and(corner, wasm_v128_and(above, below)));
}
INLINE vec
guess_from(const int filter, vec left, vec up, vec corner)
{
	return filter == PAETH ? paeth(left, up, corner) : filter == AVERAGE ? wasm_u16x8_shr(wasm_i16x8_add(left, up), 1) : left;
}
/* raw + guess, with a shorter chain from left to the result */
INLINE vec
restored(const int filter, vec raw, vec left, vec up, vec corner)
{
	if (filter == AVERAGE)
		return wasm_i8x16_add(raw, wasm_u16x8_shr(wasm_i16x8_add(left, up), 1));
	const vec low = wasm_i16x8_min(left, up), high = wasm_i16x8_max(left, up);
	const vec t = wasm_i16x8_sub(wasm_i16x8_sub(wasm_i16x8_add(corner, wasm_i16x8_add(corner, corner)), up), left);
	const vec above = wasm_i16x8_gt(t, low), below = wasm_i16x8_gt(high, t);
#if NEW >= 5
	/* Only integer operations */
	const vec ends = wasm_i16x8_max(wasm_u16x8_sub_sat(wasm_i8x16_add(low, raw), below), wasm_u16x8_sub_sat(wasm_i8x16_add(high, raw), above));
	return wasm_i16x8_max(ends, wasm_u16x8_min(wasm_i8x16_add(corner, raw), wasm_u16x8_min(above, below)));
#endif
	const vec end = wasm_v128_or(wasm_v128_andnot(wasm_i8x16_add(low, raw), below), wasm_v128_andnot(wasm_i8x16_add(high, raw), above));
	return wasm_v128_or(end, wasm_v128_and(wasm_i8x16_add(corner, raw), wasm_v128_and(above, below)));
}
#define WIDE KEPT8(2, -1, 1, -1, 0, -1, 3, -1, 6, -1, 5, -1, 4, -1, 7, -1)
/* The first row is a pixel ahead. */
INLINE void
two_rows(const uint8_t *row, size_t stride, int step, int bytes, vec order, vec opaque, const uint8_t *above, uint8_t *a, uint8_t *b, const int filter)
{
	const uint8_t *in = row, *second = row + stride;
	const vec wide = WIDE;
	vec corner = wasm_u16x8_extend_low_u8x16(load_pixel(above));
	vec left = wasm_i8x16_add(filter == PAETH ? corner : wasm_u16x8_shr(corner, 1), pick(load_pixel(in), wide));
	int x = 0;
#if NEW
	for (; x + 16 <= bytes; x += 16) {
		const vec first = pick(wasm_v128_load(in + step), order), other = pick(wasm_v128_load(second), order), over = wasm_v128_load(above + x + 4);
		in += 4 * step;
		second += 4 * step;
		const vec raw = wasm_i32x4_shuffle(first, other, 0, 4, 1, 5), more = wasm_i32x4_shuffle(first, other, 2, 6, 3, 7);
		const vec up_low = wasm_u16x8_extend_low_u8x16(over), up_high = wasm_u16x8_extend_high_u8x16(over);
		const vec u0 = wasm_i64x2_shuffle(up_low, left, 0, 2);
		const vec n0 = wasm_i8x16_add(wasm_u16x8_extend_low_u8x16(raw), guess_from(filter, left, u0, corner));
		const vec u1 = wasm_i64x2_shuffle(up_low, n0, 1, 2);
		const vec n1 = wasm_i8x16_add(wasm_u16x8_extend_high_u8x16(raw), guess_from(filter, n0, u1, u0));
		const vec u2 = wasm_i64x2_shuffle(up_high, n1, 0, 2);
		const vec n2 = wasm_i8x16_add(wasm_u16x8_extend_low_u8x16(more), guess_from(filter, n1, u2, u1));
		const vec u3 = wasm_i64x2_shuffle(up_high, n2, 1, 2);
		const vec n3 = wasm_i8x16_add(wasm_u16x8_extend_high_u8x16(more), guess_from(filter, n2, u3, u2));
		wasm_v128_store(a + x, wasm_v128_or(opaque, wasm_i32x4_shuffle(wasm_u8x16_narrow_i16x8(left, n0), wasm_u8x16_narrow_i16x8(n1, n2), 0, 2, 4, 6)));
		wasm_v128_store(b + x, wasm_v128_or(opaque, wasm_i32x4_shuffle(wasm_u8x16_narrow_i16x8(n0, n1), wasm_u8x16_narrow_i16x8(n2, n3), 1, 3, 5, 7)));
		left = n3;
		corner = u3;
	}
#endif
	for (; x < bytes; x += 4) {
		in += step;
		const vec raw = pick(wasm_v128_load32_lane(second, load_pixel(in), 1), wide);
		second += step;
		const vec up = low_halves(wasm_u16x8_extend_low_u8x16(load_pixel(above + x + 4)), left);
		const vec next = wasm_i8x16_add(raw, guess_from(filter, left, up, corner));
		const vec done = wasm_v128_or(wasm_u8x16_narrow_i16x8(left, next), opaque);
		wasm_v128_store32_lane(a + x, done, 0);
		wasm_v128_store32_lane(b + x, done, 3);
		corner = up;
		left = next;
	}
}
/* The first row is two pixels ahead. */
INLINE void
two_apart(const uint8_t *row, size_t stride, int step, int bytes, vec order, vec opaque, const uint8_t *above, uint8_t *a, uint8_t *b, const int filter)
{
	const vec wide = WIDE, zero = wasm_i32x4_splat(0);
	const uint8_t *in = row + 2 * step, *second = row + stride;
	/* before: a at x, and b at x - 2. left: one pixel further. The second half is still in front of its row. */
	const vec start = wasm_u16x8_extend_low_u8x16(wasm_v128_load64_zero(above));
	const vec up0 = low_halves(start, zero);
	vec before = low_halves(restored(filter, pick(load_pixel(row), wide), zero, up0, zero), zero);
	vec corner = wasm_i64x2_shuffle(start, zero, 1, 2);
	vec left = low_halves(restored(filter, pick(load_pixel(row + step), wide), before, corner, up0), zero);
	int x = 0;
	for (; x + 16 <= bytes; x += 16) {
		const vec first = pick(wasm_v128_load(in), order), other = pick(wasm_v128_load(second), order), over = wasm_v128_load(above + x + 8);
		in += 4 * step;
		second += 4 * step;
		const vec raw = wasm_i32x4_shuffle(first, other, 0, 4, 1, 5), more = wasm_i32x4_shuffle(first, other, 2, 6, 3, 7);
		const vec up_low = wasm_u16x8_extend_low_u8x16(over), up_high = wasm_u16x8_extend_high_u8x16(over);
		const vec u0 = wasm_i64x2_shuffle(up_low, before, 0, 2);
		const vec n0 = restored(filter, wasm_u16x8_extend_low_u8x16(raw), left, u0, corner);
		const vec u1 = wasm_i64x2_shuffle(up_low, left, 1, 2);
		const vec n1 = restored(filter, wasm_u16x8_extend_high_u8x16(raw), n0, u1, u0);
		const vec u2 = wasm_i64x2_shuffle(up_high, n0, 0, 2);
		const vec n2 = restored(filter, wasm_u16x8_extend_low_u8x16(more), n1, u2, u1);
		const vec u3 = wasm_i64x2_shuffle(up_high, n1, 1, 2);
		const vec n3 = restored(filter, wasm_u16x8_extend_high_u8x16(more), n2, u3, u2);
		const vec p = wasm_u8x16_narrow_i16x8(n0, n1);
		wasm_v128_store(a + x, wasm_v128_or(opaque, wasm_i32x4_shuffle(wasm_u8x16_narrow_i16x8(before, left), p, 0, 2, 4, 6)));
		wasm_v128_store(b + x, wasm_v128_or(opaque, wasm_i32x4_shuffle(p, wasm_u8x16_narrow_i16x8(n2, n3), 1, 3, 5, 7)));
		before = n2;
		left = n3;
		corner = u3;
	}
	for (; x < bytes; x += 4) {
		const vec raw = pick(wasm_v128_load32_lane(second, load_pixel(in), 1), wide);
		in += step;
		second += step;
		const vec up = low_halves(wasm_u16x8_extend_low_u8x16(load_pixel(above + x + 8)), before);
		const vec next = restored(filter, raw, left, up, corner);
		const vec done = wasm_v128_or(wasm_u8x16_narrow_i16x8(before, next), opaque);
		wasm_v128_store32_lane(a + x, done, 0);
		wasm_v128_store32_lane(b + x, done, 3);
		corner = up;
		before = left;
		left = next;
	}
}
#if NEW == 2 || NEW == 4 || NEW == 5
/* Four rows, each a pixel ahead of the next one. Pixels in front of the rows are 0. */
#if NEW >= 4
#define NEXT(raw, left, up, corner) restored(filter, raw, left, up, corner)
#else
#define NEXT(raw, left, up, corner) wasm_i8x16_add(raw, guess_from(filter, left, up, corner))
#endif
#define FOUR_STEP(raw1, raw2, over, high) \
	const vec up1 = wasm_i64x2_shuffle(over, left1, high, 2), up2 = wasm_i64x2_shuffle(left1, left2, 1, 2); \
	const vec next1 = NEXT(raw1, left1, up1, corner1), next2 = NEXT(raw2, left2, up2, corner2); \
	corner1 = up1; corner2 = up2;
INLINE void
four_rows(const uint8_t *row, size_t stride, int step, int bytes, vec order, vec opaque, const uint8_t *above, uint8_t *const out[4], const int filter)
{
	const vec zero = wasm_i32x4_splat(0);
	vec left1 = zero, left2 = zero, corner1 = zero, corner2 = zero;
	const int w = bytes / 4;
	const uint8_t *const in[4] = { row, row + stride, row + 2 * stride, row + 3 * stride };
	int x = 0;                     /* of the first row */
#define SLOW() do { \
		vec px[4]; \
		for (int k = 0; k < 4; k++) px[k] = x - k >= 0 && x - k < w ? load_pixel(in[k] + (x - k) * step) : zero; \
		const vec wide = WIDE, over = x < w ? wasm_u16x8_extend_low_u8x16(load_pixel(above + 4 * x)) : zero; \
		const vec raw1 = pick(wasm_i32x4_shuffle(px[0], px[1], 0, 4, 0, 0), wide), raw2 = pick(wasm_i32x4_shuffle(px[2], px[3], 0, 4, 0, 0), wide); \
		{ FOUR_STEP(raw1, raw2, over, 0) left1 = next1; left2 = next2; } \
		const vec done = wasm_v128_or(wasm_u8x16_narrow_i16x8(left1, left2), opaque); \
		if (x < w) wasm_v128_store32_lane(out[0] + 4 * x, done, 0); \
		if (x >= 1 && x - 1 < w) wasm_v128_store32_lane(out[1] + 4 * (x - 1), done, 1); \
		if (x >= 2 && x - 2 < w) wasm_v128_store32_lane(out[2] + 4 * (x - 2), done, 2); \
		if (x >= 3) wasm_v128_store32_lane(out[3] + 4 * (x - 3), done, 3); \
	} while (0)
	for (; x < 3; x++) SLOW();
	const uint8_t *in0 = in[0] + 3 * step, *in1 = in[1] + 2 * step, *in2 = in[2] + step, *in3 = in[3];
	const uint8_t *up = above + 12;
	uint8_t *o0 = out[0] + 12, *o1 = out[1] + 8, *o2 = out[2] + 4, *o3 = out[3];
	for (; x + 4 <= w; x += 4) {
		const vec a = pick(wasm_v128_load(in0), order), b = pick(wasm_v128_load(in1), order), c = pick(wasm_v128_load(in2), order), d = pick(wasm_v128_load(in3), order);
		in0 += 4 * step; in1 += 4 * step; in2 += 4 * step; in3 += 4 * step;
		const vec over = wasm_v128_load(up), over_low = wasm_u16x8_extend_low_u8x16(over), over_high = wasm_u16x8_extend_high_u8x16(over);
		const vec ab = wasm_i32x4_shuffle(a, b, 0, 4, 1, 5), ab2 = wasm_i32x4_shuffle(a, b, 2, 6, 3, 7), cd = wasm_i32x4_shuffle(c, d, 0, 4, 1, 5), cd2 = wasm_i32x4_shuffle(c, d, 2, 6, 3, 7);
		vec r0, r1, r2, r3, s0, s1, s2, s3;
		{ FOUR_STEP(wasm_u16x8_extend_low_u8x16(ab), wasm_u16x8_extend_low_u8x16(cd), over_low, 0) left1 = r0 = next1; left2 = s0 = next2; }
		{ FOUR_STEP(wasm_u16x8_extend_high_u8x16(ab), wasm_u16x8_extend_high_u8x16(cd), over_low, 1) left1 = r1 = next1; left2 = s1 = next2; }
		{ FOUR_STEP(wasm_u16x8_extend_low_u8x16(ab2), wasm_u16x8_extend_low_u8x16(cd2), over_high, 0) left1 = r2 = next1; left2 = s2 = next2; }
		{ FOUR_STEP(wasm_u16x8_extend_high_u8x16(ab2), wasm_u16x8_extend_high_u8x16(cd2), over_high, 1) left1 = r3 = next1; left2 = s3 = next2; }
		const vec p = wasm_u8x16_narrow_i16x8(r0, r1), q = wasm_u8x16_narrow_i16x8(r2, r3), s = wasm_u8x16_narrow_i16x8(s0, s1), t = wasm_u8x16_narrow_i16x8(s2, s3);
		wasm_v128_store(o0, wasm_v128_or(opaque, wasm_i32x4_shuffle(p, q, 0, 2, 4, 6)));
		wasm_v128_store(o1, wasm_v128_or(opaque, wasm_i32x4_shuffle(p, q, 1, 3, 5, 7)));
		wasm_v128_store(o2, wasm_v128_or(opaque, wasm_i32x4_shuffle(s, t, 0, 2, 4, 6)));
		wasm_v128_store(o3, wasm_v128_or(opaque, wasm_i32x4_shuffle(s, t, 1, 3, 5, 7)));
		up += 16; o0 += 16; o1 += 16; o2 += 16; o3 += 16;
	}
	for (; x < w + 3; x++) SLOW();
}
STEP void paeth4(const uint8_t *row, size_t stride, int step, int bytes, vec order, vec opaque, const uint8_t *above, uint8_t *const out[4]) { four_rows(row, stride, step, bytes, order, opaque, above, out, PAETH); }
STEP void average4(const uint8_t *row, size_t stride, int step, int bytes, vec order, vec opaque, const uint8_t *above, uint8_t *const out[4]) { four_rows(row, stride, step, bytes, order, opaque, above, out, AVERAGE); }
#endif
#if NEW == 3 || NEW == 6
#define TWO two_apart
#else
#define TWO two_rows
#endif
STEP void paeth2(const uint8_t *row, size_t stride, int step, int bytes, vec order, vec opaque, const uint8_t *above, uint8_t *a, uint8_t *b) { TWO(row, stride, step, bytes, order, opaque, above, a, b, PAETH); }
STEP void average2(const uint8_t *row, size_t stride, int step, int bytes, vec order, vec opaque, const uint8_t *above, uint8_t *a, uint8_t *b) { TWO(row, stride, step, bytes, order, opaque, above, a, b, AVERAGE); }

/* All groups of rows with the same filter, `filter`, each below a row of noise. Returns a sum of the output. */
static uint8_t *raw;
static size_t raw_size;
EMSCRIPTEN_KEEPALIVE size_t
unpack(const uint8_t *data, size_t size, size_t most)
{
	ZlibReader *const z = zlib_new();
	size_t done = 0;
	raw = malloc(most + 65536 + ZLIB_SLACK);
	while (zlib_read(z, data, size, raw, &done, most) == 77);
	zlib_free(z);
	return raw_size = done;
}
static uint8_t lines[5][4 * 8192 + 64];
EMSCRIPTEN_KEEPALIVE uint32_t
undo(int w, int step, int filter, int sum, int *rows)
{
	const size_t stride = 1 + w * step;
	const vec order = step == 3 ? KEPT8(2, 1, 0, -1, 5, 4, 3, -1, 8, 7, 6, -1, 11, 10, 9, -1) : KEPT8(2, 1, 0, 3, 6, 5, 4, 7, 10, 9, 8, 11, 14, 13, 12, 15);
	const vec opaque = wasm_i32x4_splat(step == 3 ? 0xff000000 : 0);
	uint32_t total = 0;
	*rows = 0;
	for (size_t at = 0; at + 4 * stride <= raw_size;) {
		if (raw[at] != filter || raw[at + stride] != filter || raw[at + 2 * stride] != filter || raw[at + 3 * stride] != filter) { at += stride; continue; }
#if NEW == 2 || NEW == 4 || NEW == 5
		uint8_t *const out[4] = { lines[1], lines[2], lines[3], lines[4] };
		(filter == PAETH ? paeth4 : average4)(raw + at + 1, stride, step, 4 * w, order, opaque, lines[0], out);
#else
		(filter == PAETH ? paeth2 : average2)(raw + at + 1, stride, step, 4 * w, order, opaque, lines[0], lines[1], lines[2]);
		(filter == PAETH ? paeth2 : average2)(raw + at + 1 + 2 * stride, stride, step, 4 * w, order, opaque, lines[2], lines[3], lines[4]);
#endif
		if (sum) for (int k = 1; k < 5; k++) for (int x = 0; x < 4 * w; x++) total = total * 31 + lines[k][x];
		memcpy(lines[0], lines[4], 4 * w);
		at += 4 * stride;
		*rows += 4;
	}
	return total;
}
