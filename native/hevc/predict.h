/* Predicts blocks from the samples beside them: ITU-T H.265, section 8.4.4.2 */
#pragma once
#include "samples.h"

enum { ROOM = 48 };

/* The samples above a block and on its left. Both begin with the corner at ROOM - 1.
 * Vectors can go beyond both ends. */
typedef struct {
	Sample up[ROOM + 2 * 32 + 32] ALIGNED, down[ROOM + 2 * 32 + 32] ALIGNED;
} NAME(Edges);

/* Section 8.4.4.2.2: if some of them don't exist, others take their places: the next one on the way from the lowest on the
 * left to the corner and then to the right, or the one before. */
INLINE void
NAME(find_edges)(const Block *b, int n, const Sample *p, int stride, const Sample *left, int bits, NAME(Edges) *e)
{
	const Sample *const above = p - stride;
	const int w = b->around & ABOVE ? n + b->right : 0, h = b->around & LEFT ? n + b->below : 0;
	Sample corner;
	if (b->around & CORNER)
		corner = above[-1];
	else
		corner = h ? left[0] : w ? above[0] : b->right ? above[n] : 1 << (bits - 1);
	e->up[ROOM - 1] = e->down[ROOM - 1] = corner;
	NAME(copy)(e->up + ROOM, above, w);
	if (w < 2 * n)
		NAME(fill)(e->up + ROOM + w, e->up[ROOM + w - 1], 2 * n - w);
	if (!w && b->right) {
		/* Only the slice of the blocks on the right is the same. */
		NAME(copy)(e->up + ROOM + n, above + n, b->right);
		NAME(fill)(e->up + ROOM + n + b->right, above[n + b->right - 1], n - b->right);
	}
	NAME(copy)(e->down + ROOM, left, h);
	if (h < 2 * n)
		NAME(fill)(e->down + ROOM + h, e->down[ROOM + h - 1], 2 * n - h);
}

/* ---- Smooth edges: section 8.4.4.2.3 ---- */

/* The average of each sample, which counts twice, and those beside it. The last one
 * of n stays. */
INLINE void
NAME(smooth_side)(Sample *a, int n)
{
	const Sample last = a[n - 1];
	vec before = wasm_v128_load(a - 1);
	for (int i = 0; i < n; i += 16 / sizeof(Sample)) {
		const vec now = wasm_v128_load(a + i), after = wasm_v128_load(a + i + 1), next = wasm_v128_load(a + i + 16 / sizeof(Sample) - 1);
		vec v;
		if (BYTES) {
			const vec odd = wasm_v128_and(wasm_v128_xor(before, after), SPLAT8(1));
			v = wasm_u8x16_avgr(now, wasm_i8x16_sub(wasm_u8x16_avgr(before, after), odd));
		} else {
			v = wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_add(wasm_i16x8_add(before, after), wasm_i16x8_shl(now, 1)), SPLAT16(2)), 2);
		}
		wasm_v128_store(a + i, v);
		before = next;
	}
	a[n - 1] = last;
}

STEP void
NAME(smooth)(NAME(Edges) *e, int n, int strong, int bits)
{
	Sample *const up = e->up + ROOM, *const down = e->down + ROOM;
	const int corner = up[-1];
	if (strong && n == 32) {
		const int first = down[63], last = up[63], limit = 1 << (bits - 5);
		const int below = first + corner - 2 * down[31], right = last + corner - 2 * up[31];
		if (below < limit && below > -limit && right < limit && right > -limit) {
			for (int i = 0; i < 63; i++) {
				down[i] = ((i + 1) * first + (63 - i) * corner + 32) >> 6;
				up[i] = ((63 - i) * corner + (i + 1) * last + 32) >> 6;
			}
			return;
		}
	}
	const int middle = (down[0] + 2 * corner + up[0] + 2) >> 2;
	NAME(smooth_side)(up, 2 * n);
	NAME(smooth_side)(down, 2 * n);
	up[-1] = down[-1] = middle;
}

INLINE int
needs_smooth_edges(const Sequence *s, int plane, int size, int mode)
{
	static const uint8_t distance[4] = { 63, 7, 1, 0 };
	if (s->smooth_never || (plane && s->chroma != 3) || mode == 1)
		return 0;
	const int a = mode < 26 ? 26 - mode : mode - 26, c = mode < 10 ? 10 - mode : mode - 10;
	return (a < c ? a : c) > distance[size - 2];
}

/* ---- Predictions ---- */

/* Section 8.4.4.2.4 */
INLINE void
NAME(planar)(const NAME(Edges) *e, int size, int bits, Sample *p, int stride)
{
	const Sample *const up = e->up + ROOM, *const down = e->down + ROOM;
	const int n = 1 << size, right = up[n], below = down[n];
	if (bits > 10 && n > 8) {
		for (int y = 0; y < n; y++)
			for (int x = 0; x < n; x++)
				p[y * stride + x] = ((n - 1 - x) * down[y] + (x + 1) * right + (n - 1 - y) * up[x] + (y + 1) * below + n) >> (size + 1);
		return;
	}
	for (int x = 0; x < n; x += 8) {
		/* For the first row, and what each row adds */
		const vec places = wasm_i16x8_add(KEPT16(1, 2, 3, 4, 5, 6, 7, 8), wasm_i16x8_splat(x)), above = NAME(wide)(up + x);
		const vec others = wasm_i16x8_sub(wasm_i16x8_splat(n), places), more = wasm_i16x8_sub(wasm_i16x8_splat(below), above);
		vec sum = wasm_i16x8_add(wasm_i16x8_mul(places, wasm_i16x8_splat(right)), wasm_i16x8_splat(n));
		sum = wasm_i16x8_add(sum, wasm_i16x8_add(wasm_i16x8_mul(above, wasm_i16x8_splat(n)), more));
		for (int y = 0; y < n; y++) {
			const vec v = wasm_i16x8_add(sum, wasm_i16x8_mul(others, wasm_i16x8_splat(down[y])));
			NAME(put)(p + y * stride + x, wasm_u16x8_shr(v, size + 1), n);
			sum = wasm_i16x8_add(sum, more);
		}
	}
}

/* Section 8.4.4.2.5 */
INLINE void
NAME(even)(const NAME(Edges) *e, int size, int filter, Sample *p, int stride)
{
	const Sample *const up = e->up + ROOM, *const down = e->down + ROOM;
	const int n = 1 << size;
	vec sums = wasm_i32x4_const_splat(0);
	for (int i = 0; i < n; i += 8) {
		vec both = wasm_i16x8_add(NAME(wide)(up + i), NAME(wide)(down + i));
		if (n == 4)
			both = low_halves(both, wasm_i64x2_const_splat(0));
		sums = wasm_i32x4_add(sums, wasm_u32x4_extadd_pairwise_u16x8(both));
	}
	sums = wasm_i32x4_add(sums, swap_halves(sums));
	const int value = (wasm_i32x4_extract_lane(sums, 0) + wasm_i32x4_extract_lane(sums, 1) + n) >> (size + 1);
	const vec v = NAME(all)(value);
	for (int y = 0; y < n; y++) {
		Sample *const row = p + y * stride;
		if (n * sizeof(Sample) == 4)
			wasm_v128_store32_lane(row, v, 0);
		else if (n * sizeof(Sample) == 8)
			wasm_v128_store64_lane(row, v, 0);
		else
			for (int x = 0; x < n; x += 16 / sizeof(Sample))
				wasm_v128_store(row + x, v);
	}
	if (!filter || n > 16)
		return;
	const vec three = wasm_i16x8_splat(3 * value + 2);
	for (int x = 0; x < n; x += 8)
		NAME(put)(p + x, wasm_u16x8_shr(wasm_i16x8_add(NAME(wide)(up + x), three), 2), n);
	for (int y = 1; y < n; y++)
		p[y * stride] = (down[y] + 3 * value + 2) >> 2;
	p[0] = (down[0] + 2 * value + up[0] + 2) >> 2;
}

/* A part of the way from one sample to the next one. `part` has 32768 for all of it. */
INLINE vec
between(vec a, vec b, vec part)
{
	return wasm_i16x8_add(a, wasm_i16x8_q15mulr_sat(wasm_i16x8_sub(b, a), part));
}

/* Section 8.4.4.2.6 for predictions that go down. `from` has the samples above. */
INLINE void
NAME(downwards)(const Sample *from, int n, int angle, Sample *p, int stride)
{
	for (int y = 0; y < n; y++) {
		const int way = (y + 1) * angle;
		const Sample *const row = from + (way >> 5);
		const vec part = wasm_i16x8_splat((way & 31) << 10);
		for (int x = 0; x < n; x += 16) {
			const vec a = between(NAME(wide)(row + x), NAME(wide)(row + x + 1), part);
			if (n < 16)
				NAME(put)(p + y * stride, a, n);
			else
				NAME(put_two)(p + y * stride + x, a, between(NAME(wide)(row + x + 8), NAME(wide)(row + x + 9), part));
		}
	}
}

/* The same for predictions that go to the right. `from` has the samples on the
 * left. */
INLINE void
NAME(sideways)(const Sample *from, int n, int angle, Sample *p, int stride)
{
	/* For 8 columns each: where the first sample is, the others from there on, and
	 * how far to go to the next ones */
	vec places[4], parts[4];
	int first[4];
	for (int i = 0; i < n; i += 8) {
		const vec way = wasm_i16x8_mul(wasm_i16x8_add(KEPT16(1, 2, 3, 4, 5, 6, 7, 8), wasm_i16x8_splat(i)), wasm_i16x8_splat(angle));
		const int one = (i + 1) * angle >> 5, last = (i + 8) * angle >> 5, low = one < last ? one : last;
		const vec place = wasm_i16x8_sub(wasm_i16x8_shr(way, 5), wasm_i16x8_splat(low));
		first[i >> 3] = low;
		parts[i >> 3] = wasm_i16x8_shl(wasm_v128_and(way, SPLAT16(31)), 10);
		if (BYTES)
			places[i >> 3] = wasm_u8x16_narrow_i16x8(place, wasm_i16x8_add(place, SPLAT16(1)));
		else
			places[i >> 3] = wasm_i16x8_add(wasm_i16x8_mul(place, SPLAT16(0x202)), SPLAT16(0x100));
	}
	for (int y = 0; y < n; y++) {
		vec v[4];
		for (int i = 0; i < n; i += 8) {
			const Sample *const row = from + y + first[i >> 3];
			vec a, b;
			if (BYTES) {
				const vec both = wasm_i8x16_swizzle(wasm_v128_load(row), places[i >> 3]);
				a = wasm_u16x8_extend_low_u8x16(both);
				b = wasm_u16x8_extend_high_u8x16(both);
			} else {
				a = wasm_i8x16_swizzle(wasm_v128_load(row), places[i >> 3]);
				b = wasm_i8x16_swizzle(wasm_v128_load(row + 1), places[i >> 3]);
			}
			v[i >> 3] = between(a, b, parts[i >> 3]);
		}
		if (n < 16)
			NAME(put)(p + y * stride, v[0], n);
		else
			for (int x = 0; x < n; x += 16)
				NAME(put_two)(p + y * stride + x, v[x >> 3], v[(x >> 3) + 1]);
	}
}

/* Copies the samples above to all rows. With `filter`, the first column follows those
 * on the left. */
INLINE void
NAME(straight_down)(const NAME(Edges) *e, int n, int filter, int bits, Sample *p, int stride)
{
	const Sample *const up = e->up + ROOM, *const down = e->down + ROOM;
	for (int y = 0; y < n; y++)
		for (int x = 0; x < n; x += 16)
			if (n < 16)
				NAME(put)(p + y * stride, NAME(wide)(up), n);
			else if (BYTES)
				wasm_v128_store(p + y * stride + x, wasm_v128_load(up + x));
			else
				NAME(put_two)(p + y * stride + x, NAME(wide)(up + x), NAME(wide)(up + x + 8));
	if (filter && n < 32)
		for (int y = 0; y < n; y++)
			p[y * stride] = NAME(limited)(up[0] + ((down[y] - up[-1]) >> 1), bits);
}

INLINE void
NAME(straight_sideways)(const NAME(Edges) *e, int n, int filter, int bits, Sample *p, int stride)
{
	const Sample *const up = e->up + ROOM, *const down = e->down + ROOM;
	for (int y = 0; y < n; y++) {
		const vec v = NAME(all)(down[y]);
		Sample *const row = p + y * stride;
		if (n * sizeof(Sample) == 4)
			wasm_v128_store32_lane(row, v, 0);
		else if (n * sizeof(Sample) == 8)
			wasm_v128_store64_lane(row, v, 0);
		else
			for (int x = 0; x < n; x += 16 / sizeof(Sample))
				wasm_v128_store(row + x, v);
	}
	if (filter && n < 32) {
		const vec first = wasm_i16x8_splat(down[0]), corner = wasm_i16x8_splat(up[-1]), most = wasm_i16x8_splat((1 << bits) - 1);
		for (int x = 0; x < n; x += 8)
			NAME(put)(p + x, NAME(limits)(wasm_i16x8_add(first, wasm_i16x8_shr(wasm_i16x8_sub(NAME(wide)(up + x), corner), 1)), most), n);
	}
}

INLINE void
NAME(angular)(NAME(Edges) *e, int n, int mode, int filter, int bits, Sample *p, int stride)
{
	const int angle = hevc_angles[mode], last = n * angle >> 5;
	Sample *const from = (mode < 18 ? e->down : e->up) + ROOM;
	if (!angle) {
		if (mode < 18)
			NAME(straight_sideways)(e, n, filter, bits, p, stride);
		else
			NAME(straight_down)(e, n, filter, bits, p, stride);
		return;
	}
	/* Continue on the other side of the corner. */
	if (last < -1) {
		const Sample *const other = (mode < 18 ? e->up : e->down) + ROOM;
		for (int i = -1; i >= last; i--)
			from[i - 1] = other[((i * hevc_slopes[mode] + 128) >> 8) - 1];
	}
	if (mode < 18)
		NAME(sideways)(from, n, angle, p, stride);
	else
		NAME(downwards)(from, n, angle, p, stride);
}

/* The prediction for blocks of this size */
INLINE void
NAME(predict)(const Sequence *s, const Block *b, int plane, int size, Sample *p, int stride, const Sample *left)
{
	NAME(Edges) e;
	const int bits = s->bits[plane > 0], mode = b->mode;
	NAME(find_edges)(b, 1 << size, p, stride, left, bits, &e);
	if (needs_smooth_edges(s, plane, size, mode))
		NAME(smooth)(&e, 1 << size, s->strong_smoothing && !plane, bits);
	if (mode == 0)
		NAME(planar)(&e, size, bits, p, stride);
	else if (mode == 1)
		NAME(even)(&e, size, !plane, p, stride);
	else
		NAME(angular)(&e, 1 << size, mode, !plane && !b->plain, bits, p, stride);
}

/* Bytes have a function for each size. */
#ifdef SMALL
#define PREDICTIONS(n, size) \
	STEP void \
	NAME(predict_##n)(const Sequence *s, const Block *b, int plane, Sample *p, int stride, const Sample *left) \
	{ \
		NAME(predict)(s, b, plane, size, p, stride, left); \
	}
PREDICTIONS(4, 2)
PREDICTIONS(8, 3)
PREDICTIONS(16, 4)
PREDICTIONS(32, 5)
#undef PREDICTIONS

INLINE void
NAME(predict_any)(const Sequence *s, const Block *b, int plane, Sample *p, int stride, const Sample *left)
{
	if (b->size == 2)
		NAME(predict_4)(s, b, plane, p, stride, left);
	else if (b->size == 3)
		NAME(predict_8)(s, b, plane, p, stride, left);
	else if (b->size == 4)
		NAME(predict_16)(s, b, plane, p, stride, left);
	else
		NAME(predict_32)(s, b, plane, p, stride, left);
}
#else
STEP void
NAME(predict_any)(const Sequence *s, const Block *b, int plane, Sample *p, int stride, const Sample *left)
{
	NAME(predict)(s, b, plane, b->size, p, stride, left);
}
#endif
