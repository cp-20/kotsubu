/* Filters a row of trees: ITU-T H.265, section 8.7. First the edges of blocks, and then
 * the offsets that an encoder found for samples of some kinds. */
#pragma once
#include "samples.h"
#include "transforms.h"

/* Pictures that become much smaller don't need filters, and those that do need time for more than these. So they are
 * small instead of fast. */
#pragma clang attribute push(__attribute__((minsize)), apply_to = function)

/* ---- Edges ---- */

/* Exchanges rows and columns of 8 x 8 numbers. */
INLINE void
turn_numbers(vec v[8])
{
	const vec a = zip_low16(v[0], v[4]), b = zip_high16(v[0], v[4]), c = zip_low16(v[1], v[5]), d = zip_high16(v[1], v[5]);
	const vec e = zip_low16(v[2], v[6]), f = zip_high16(v[2], v[6]), g = zip_low16(v[3], v[7]), h = zip_high16(v[3], v[7]);
	const vec i = zip_low16(a, e), j = zip_high16(a, e), k = zip_low16(b, f), l = zip_high16(b, f);
	const vec m = zip_low16(c, g), n = zip_high16(c, g), o = zip_low16(d, h), p = zip_high16(d, h);
	v[0] = zip_low16(i, m);
	v[1] = zip_high16(i, m);
	v[2] = zip_low16(j, n);
	v[3] = zip_high16(j, n);
	v[4] = zip_low16(k, o);
	v[5] = zip_high16(k, o);
	v[6] = zip_low16(l, p);
	v[7] = zip_high16(l, p);
}

/* The same for bytes, with two rows in each vector */
INLINE void
turn_bytes(vec v[4])
{
	const vec a = zip_low8(v[0], v[2]), b = zip_high8(v[0], v[2]), c = zip_low8(v[1], v[3]), d = zip_high8(v[1], v[3]);
	const vec e = zip_low8(a, c), f = zip_high8(a, c), g = zip_low8(b, d), h = zip_high8(b, d);
	v[0] = zip_low8(e, g);
	v[1] = zip_high8(e, g);
	v[2] = zip_low8(f, h);
	v[3] = zip_high8(f, h);
}

/* The first or the last of each four numbers, in all of their places */
#define firsts(v) pick8(v, 0, 1, 0, 1, 0, 1, 0, 1, 8, 9, 8, 9, 8, 9, 8, 9)
#define lasts(v) pick8(v, 6, 7, 6, 7, 6, 7, 6, 7, 14, 15, 14, 15, 14, 15, 14, 15)
#define add16 wasm_i16x8_add
#define sub16 wasm_i16x8_sub

INLINE vec
clamped(vec v, vec least, vec most)
{
	return wasm_i16x8_min(wasm_i16x8_max(v, least), most);
}

/* Sections 8.7.2.5.3, 8.7.2.5.6 and 8.7.2.5.7 for 8 lines across an edge, which consist
 * of two parts. Each vector has a sample of each line: 4 of them before the edge, and 4
 * behind it. Returns 0 if they don't change. */
INLINE int
filter_edge(vec v[8], int beta, int tc, int still_before, int still_behind, int bits)
{
	const vec p3 = v[0], p2 = v[1], p1 = v[2], p0 = v[3], q0 = v[4], q1 = v[5], q2 = v[6], q3 = v[7];
	const vec zero = wasm_i16x8_const_splat(0), highest = wasm_i16x8_splat((1 << bits) - 1);
	const vec bent_p = wasm_i16x8_abs(sub16(add16(p2, p0), wasm_i16x8_shl(p1, 1)));
	const vec bent_q = wasm_i16x8_abs(sub16(add16(q2, q0), wasm_i16x8_shl(q1, 1)));
	const vec both_p = add16(firsts(bent_p), lasts(bent_p)), both_q = add16(firsts(bent_q), lasts(bent_q));
	const vec on = wasm_i16x8_gt(wasm_i16x8_splat(beta), add16(both_p, both_q));
	if (!wasm_v128_any_true(on))
		return 0;

	/* Even areas get a strong filter. */
	const vec flat = add16(wasm_i16x8_abs(sub16(p3, p0)), wasm_i16x8_abs(sub16(q0, q3)));
	vec strong = wasm_v128_and(wasm_i16x8_gt(wasm_i16x8_splat(beta >> 3), flat), wasm_i16x8_gt(wasm_i16x8_splat((5 * tc + 1) >> 1), wasm_i16x8_abs(sub16(p0, q0))));
	strong = wasm_v128_and(strong, wasm_i16x8_gt(wasm_i16x8_splat(beta >> 2), wasm_i16x8_shl(add16(bent_p, bent_q), 1)));
	strong = wasm_v128_and(on, wasm_v128_and(firsts(strong), lasts(strong)));

	const vec most = wasm_i16x8_splat(tc), least = wasm_i16x8_splat(-tc);
	const vec a = sub16(q0, p0), b = sub16(q1, p1), three = sub16(add16(wasm_i16x8_shl(a, 1), a), b);
	vec change;
	if (bits > 10) {
		/* Three times this can be too large, so its last 4 bits are apart. */
		const vec high = wasm_i16x8_shr(three, 4), low = wasm_v128_and(three, SPLAT16(15));
		change = add16(add16(wasm_i16x8_shl(high, 1), high), wasm_i16x8_shr(add16(add16(wasm_i16x8_shl(low, 1), low), SPLAT16(8)), 4));
	} else {
		change = wasm_i16x8_shr(add16(add16(wasm_i16x8_shl(three, 1), three), SPLAT16(8)), 4);
	}
	const vec weak = wasm_v128_andnot(wasm_v128_and(on, wasm_i16x8_gt(wasm_i16x8_splat(10 * tc), wasm_i16x8_abs(change))), strong);
	change = wasm_v128_and(clamped(change, least, most), weak);
	/* The samples after the first one only change if their side is even enough. */
	const vec limit = wasm_i16x8_splat((beta + (beta >> 1)) >> 3), half = wasm_i16x8_splat(tc >> 1), minus = wasm_i16x8_splat(-(tc >> 1));
	const vec more_p = wasm_v128_and(weak, wasm_i16x8_gt(limit, both_p)), more_q = wasm_v128_and(weak, wasm_i16x8_gt(limit, both_q));
	const vec c = clamped(wasm_i16x8_shr(add16(sub16(wasm_u16x8_avgr(p2, p0), p1), change), 1), minus, half);
	const vec d = clamped(wasm_i16x8_shr(sub16(sub16(wasm_u16x8_avgr(q2, q0), q1), change), 1), minus, half);
	vec new_p[3] = { clamped(add16(p0, change), zero, highest), clamped(add16(p1, wasm_v128_and(c, more_p)), zero, highest), p2 };
	vec new_q[3] = { clamped(sub16(q0, change), zero, highest), clamped(add16(q1, wasm_v128_and(d, more_q)), zero, highest), q2 };

	if (wasm_v128_any_true(strong)) {
		const vec middle = add16(p0, q0), up = add16(most, most), down = add16(least, least), four = SPLAT16(4);
		const vec p = add16(add16(p1, middle), p2), q = add16(add16(q1, middle), q2);
		const vec s[3] = {
			wasm_i16x8_shr(add16(add16(wasm_i16x8_shl(add16(p1, middle), 1), add16(p2, q1)), four), 3),
			wasm_i16x8_shr(add16(p, SPLAT16(2)), 2),
			wasm_i16x8_shr(add16(add16(p, wasm_i16x8_shl(add16(p3, p2), 1)), four), 3)
		}, t[3] = {
			wasm_i16x8_shr(add16(add16(wasm_i16x8_shl(add16(q1, middle), 1), add16(q2, p1)), four), 3),
			wasm_i16x8_shr(add16(q, SPLAT16(2)), 2),
			wasm_i16x8_shr(add16(add16(q, wasm_i16x8_shl(add16(q3, q2), 1)), four), 3)
		};
		for (int i = 0; i < 3; i++) {
			new_p[i] = wasm_v128_bitselect(clamped(s[i], add16(v[3 - i], down), add16(v[3 - i], up)), new_p[i], strong);
			new_q[i] = wasm_v128_bitselect(clamped(t[i], add16(v[4 + i], down), add16(v[4 + i], up)), new_q[i], strong);
		}
	}
	for (int i = 0; i < 3; i++) {
		if (!still_before)
			v[3 - i] = new_p[i];
		if (!still_behind)
			v[4 + i] = new_q[i];
	}
	return 1;
}

/* An edge between 8 rows and those above. `p` is the first sample below it. */
STEP void
NAME(filter_above)(Sample *p, int stride, int beta, int tc, int still, int bits)
{
	vec v[8];
	for (int i = 0; i < 8; i++)
		v[i] = NAME(wide)(p + (i - 4) * stride);
	if (filter_edge(v, beta, tc, still & 2, still & 1, BYTES ? 8 : bits))
		for (int i = 1; i < 7; i++)
			NAME(put)(p + (i - 4) * stride, v[i], 8);
}

/* An edge between 8 columns and those on the left */
STEP void
NAME(filter_left)(Sample *p, int stride, int beta, int tc, int still, int bits)
{
	vec v[8];
	if (BYTES) {
		vec w[4];
		for (int i = 0; i < 4; i++)
			w[i] = wasm_v128_load64_lane(p - 4 + (2 * i + 1) * stride, wasm_v128_load64_zero(p - 4 + 2 * i * stride), 1);
		turn_bytes(w);
		for (int i = 0; i < 4; i++) {
			v[2 * i] = wasm_u16x8_extend_low_u8x16(w[i]);
			v[2 * i + 1] = wasm_u16x8_extend_high_u8x16(w[i]);
		}
	} else {
		for (int i = 0; i < 8; i++)
			v[i] = wasm_v128_load(p - 4 + i * stride);
		turn_numbers(v);
	}
	if (!filter_edge(v, beta, tc, still & 2, still & 1, BYTES ? 8 : bits))
		return;
	if (BYTES) {
		vec w[4];
		for (int i = 0; i < 4; i++)
			w[i] = wasm_u8x16_narrow_i16x8(v[2 * i], v[2 * i + 1]);
		turn_bytes(w);
		for (int i = 0; i < 4; i++) {
			wasm_v128_store64_lane(p - 4 + 2 * i * stride, w[i], 0);
			wasm_v128_store64_lane(p - 4 + (2 * i + 1) * stride, w[i], 1);
		}
	} else {
		turn_numbers(v);
		for (int i = 0; i < 8; i++)
			wasm_v128_store(p - 4 + i * stride, v[i]);
	}
}

/* Section 8.7.2.5.8 for 8 lines across an edge of colors: only the samples beside it
 * change. `v` has two samples of each line before the edge, and two behind it. */
INLINE void
filter_color_edge(vec v[4], vec tc, int still_before, int still_behind, vec highest)
{
	const vec zero = wasm_i16x8_const_splat(0);
	vec change = add16(add16(wasm_i16x8_shl(sub16(v[2], v[1]), 2), sub16(v[0], v[3])), SPLAT16(4));
	change = clamped(wasm_i16x8_shr(change, 3), wasm_i16x8_neg(tc), tc);
	if (!still_before)
		v[1] = clamped(add16(v[1], change), zero, highest);
	if (!still_behind)
		v[2] = clamped(sub16(v[2], change), zero, highest);
}

STEP void
NAME(filter_colors_above)(Sample *p, int stride, vec tc, int still, int bits)
{
	vec v[4];
	for (int i = 0; i < 4; i++)
		v[i] = NAME(wide)(p + (i - 2) * stride);
	filter_color_edge(v, tc, still & 2, still & 1, wasm_i16x8_splat((1 << bits) - 1));
	NAME(put)(p - stride, v[1], 8);
	NAME(put)(p, v[2], 8);
}

STEP void
NAME(filter_colors_left)(Sample *p, int stride, vec tc, int still, int bits)
{
	vec v[4], w[4];
	if (BYTES) {
		for (int i = 0; i < 2; i++) {
			const Sample *const at = p - 2 + 4 * i * stride;
			w[i] = wasm_v128_load32_zero(at);
			w[i] = wasm_v128_load32_lane(at + stride, w[i], 1);
			w[i] = wasm_v128_load32_lane(at + 2 * stride, w[i], 2);
			w[i] = wasm_v128_load32_lane(at + 3 * stride, w[i], 3);
			w[i] = pick8(w[i], 0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
		}
		const vec a = zip_low32(w[0], w[1]), b = zip_high32(w[0], w[1]);
		v[0] = wasm_u16x8_extend_low_u8x16(a);
		v[1] = wasm_u16x8_extend_high_u8x16(a);
		v[2] = wasm_u16x8_extend_low_u8x16(b);
		v[3] = wasm_u16x8_extend_high_u8x16(b);
	} else {
		for (int i = 0; i < 4; i++)
			w[i] = wasm_v128_load64_lane(p - 2 + (2 * i + 1) * stride, wasm_v128_load64_zero(p - 2 + 2 * i * stride), 1);
		const vec a = zip_low16(w[0], w[1]), b = zip_high16(w[0], w[1]), c = zip_low16(w[2], w[3]), d = zip_high16(w[2], w[3]);
		const vec e = zip_low16(a, b), f = zip_high16(a, b), g = zip_low16(c, d), h = zip_high16(c, d);
		v[0] = low_halves(e, g);
		v[1] = high_halves(e, g);
		v[2] = low_halves(f, h);
		v[3] = high_halves(f, h);
	}
	filter_color_edge(v, tc, still & 2, still & 1, wasm_i16x8_splat((1 << bits) - 1));
	if (BYTES) {
		const vec both = wasm_u8x16_narrow_i16x8(v[1], v[2]), pairs = zip_low8(both, swap_halves(both));
#define PUT(i) wasm_v128_store16_lane(p - 1 + (i) * stride, pairs, i)
		PUT(0), PUT(1), PUT(2), PUT(3), PUT(4), PUT(5), PUT(6), PUT(7);
#undef PUT
	} else {
		const vec a = zip_low16(v[1], v[2]), b = zip_high16(v[1], v[2]);
#define PUT(i, from) wasm_v128_store32_lane(p - 1 + (i) * stride, from, (i) & 3)
		PUT(0, a), PUT(1, a), PUT(2, a), PUT(3, a), PUT(4, b), PUT(5, b), PUT(6, b), PUT(7, b);
#undef PUT
	}
}

/* Section 8.7.2 for the edges of one direction in a row of trees: brightness */
STEP void
NAME(deblock)(const Strip *r, int left)
{
	const Sequence *const s = r->sequence;
	const int bits = BYTES ? 8 : s->bits[0], stride = r->stride[0], mark = left ? EDGE_LEFT : EDGE_ABOVE;
	const int columns = s->w >> 3, rest = (s->h - (r->row << s->block)) >> 3, rows = rest < 1 << (s->block - 3) ? rest : 1 << (s->block - 3);
	for (int y = 0; y < rows; y++) {
		const uint8_t *const marks = r->notes.marks[1 + y], *const others = left ? marks - 1 : r->notes.marks[y];
		const int8_t *const qps = r->notes.qp[1 + y], *const other_qps = left ? qps - 1 : r->notes.qp[y];
		Sample *const row = (Sample *) r->samples[0] + 8 * y * stride;
		for (int x = 0; x < columns; x++) {
			if (!(marks[x] & mark))
				continue;
			const int still = (marks[x] & STILL) / STILL + (others[x] & STILL) / STILL * 2, qp = (qps[x] + other_qps[x] + 1) >> 1;
			const Around *const a = r->notes.here + (x >> (s->block - 3));
			const int beta = hevc_beta(qp + a->beta) << (bits - 8), tc = hevc_tc(qp + 2 + a->tc) << (bits - 8);
			if (!beta || !tc)
				continue;
			if (left)
				NAME(filter_left)(row + 8 * x, stride, beta, tc, still, bits);
			else
				NAME(filter_above)(row + 8 * x, stride, beta, tc, still, bits);
		}
	}
}

/* The same for colors, whose edges are 8 samples apart. Along an edge, 8 samples can
 * belong to two squares of 8 x 8 pixels. */
STEP void
NAME(deblock_colors)(const Strip *r, int plane, int left)
{
	const Sequence *const s = r->sequence;
	const int bits = BYTES ? 8 : s->bits[1], stride = r->stride[plane], mark = left ? EDGE_LEFT : EDGE_ABOVE;
	const int columns = s->w >> 3, rest = (s->h - (r->row << s->block)) >> 3, rows = rest < 1 << (s->block - 3) ? rest : 1 << (s->block - 3);
	const int half_w = s->half_w, half_h = s->half_h, two = left ? half_h : half_w;
	for (int y = 0; y < rows; y += 1 + half_h) {
		Sample *const row = (Sample *) r->samples[plane] + (8 * y >> half_h) * stride;
		for (int x = 0; x < columns; x += 1 + half_w) {
			int tc[2] = { 0, 0 }, still = 0;
			for (int i = 0; i <= two; i++) {
				const int at_x = left ? x : x + i, at_y = left ? y + i : y;
				if (at_x >= columns || at_y >= rows)
					continue;
				const uint8_t *const marks = r->notes.marks[1 + at_y] + at_x, *const others = left ? marks - 1 : r->notes.marks[at_y] + at_x;
				if (!(*marks & mark))
					continue;
				const int8_t *const qps = r->notes.qp[1 + at_y] + at_x, *const other_qps = left ? qps - 1 : r->notes.qp[at_y] + at_x;
				const Around *const a = r->notes.here + (at_x >> (s->block - 3));
				const int qp = hevc_color_qp(s, ((*qps + *other_qps + 1) >> 1) + r->picture->offsets[plane - 1]);
				tc[i] = hevc_tc(qp + 2 + a->tc) << (bits - 8);
				still |= ((*marks & STILL) / STILL + (*others & STILL) / STILL * 2) << (2 * i);
			}
			if (!two) {
				tc[1] = tc[0];
				still |= still << 2;
			}
			if (!(tc[0] | tc[1]))
				continue;
			const uint64_t ones = 0x1000100010001;
			const vec limits[2] = { wasm_i64x2_make(tc[0] * ones, tc[1] * ones), wasm_i64x2_make(tc[0] * ones, 0) };
			Sample *const p = row + (8 * x >> half_w);
			/* If only one of both squares never changes, each of them is on its own. */
			const int alone = (still & 3) != still >> 2;
			for (int i = 0; i <= alone; i++) {
				const vec limit = !alone ? limits[0] : i ? wasm_i64x2_make(0, tc[1] * ones) : limits[1];
				if (left)
					NAME(filter_colors_left)(p, stride, limit, still >> (2 * i) & 3, bits);
				else
					NAME(filter_colors_above)(p, stride, limit, still >> (2 * i) & 3, bits);
			}
		}
	}
}

/* ---- Offsets ---- */

/* The offset of each sample, by the sum of its comparisons with two others. `table` has
 * the offsets for the sums -2 to 2. */
INLINE vec
NAME(edge_offsets)(vec v, vec a, vec b, vec table)
{
	/* Comparisons result in -1 or 0. */
	if (BYTES) {
		const vec less = wasm_i8x16_add(wasm_i8x16_gt(a, v), wasm_i8x16_gt(b, v)), more = wasm_i8x16_add(wasm_i8x16_gt(v, a), wasm_i8x16_gt(v, b));
		return wasm_i8x16_swizzle(table, wasm_i8x16_add(wasm_i8x16_sub(less, more), SPLAT8(2)));
	}
	const vec less = add16(wasm_i16x8_gt(a, v), wasm_i16x8_gt(b, v)), more = add16(wasm_i16x8_gt(v, a), wasm_i16x8_gt(v, b));
	return wasm_i8x16_swizzle(table, add16(wasm_i16x8_mul(sub16(less, more), SPLAT16(0x202)), SPLAT16(0x504)));
}

/* n bytes of a vector: 4, 8, 12 or 16 */
INLINE void
put_bytes(uint8_t *p, vec v, int n)
{
	if (n > 15) {
		wasm_v128_store(p, v);
		return;
	}
	if (n & 8) {
		wasm_v128_store64_lane(p, v, 0);
		p += 8;
		v = swap_halves(v);
	}
	if (n & 4)
		wasm_v128_store32_lane(p, v, 0);
}

/* Adds offsets to n samples, which is a multiple of 4. For kind 1, they depend on the
 * value: 4 ranges from `first` on have one. Otherwise, they depend on the samples at a
 * and b. */
INLINE void
NAME(add_offsets)(const Sample *from, const Sample *a, const Sample *b, int kind, int first, vec table, int bits, Sample *to, int n)
{
	/* With this change, comparisons of bytes and sums with offsets work with signs. */
	const vec sign = SPLAT8(-128), start = NAME(all)(first), most = wasm_i16x8_splat((1 << bits) - 1);
	for (int x = 0; x < n; x += 16 / sizeof(Sample)) {
		const vec v = wasm_v128_load(from + x);
		vec offsets, sum;
		if (BYTES) {
			const vec changed = wasm_v128_xor(v, sign);
			if (kind == 1)
				offsets = wasm_i8x16_swizzle(table, wasm_v128_and(wasm_i8x16_sub(wasm_u8x16_shr(v, 3), start), SPLAT8(31)));
			else
				offsets = NAME(edge_offsets)(changed, wasm_v128_xor(wasm_v128_load(a + x), sign), wasm_v128_xor(wasm_v128_load(b + x), sign), table);
			sum = wasm_v128_xor(wasm_i8x16_add_sat(changed, offsets), sign);
		} else {
			if (kind == 1) {
				const vec range = wasm_v128_and(sub16(wasm_u16x8_shr(v, bits - 5), start), SPLAT16(31));
				offsets = wasm_i8x16_swizzle(table, add16(wasm_i16x8_mul(range, SPLAT16(0x202)), SPLAT16(0x100)));
			} else {
				offsets = NAME(edge_offsets)(v, wasm_v128_load(a + x), wasm_v128_load(b + x), table);
			}
			sum = clamped(add16(v, offsets), wasm_i16x8_const_splat(0), most);
		}
		put_bytes((uint8_t *) (to + x), sum, (n - x) * (int) sizeof(Sample));
	}
}

/* Samples in each row of a copy of a tree. The first one of the tree is number 16. */
enum { COPY = SIDE + 32 };

/* Section 8.7.3: may the filter of a tree look at another one beside it? */
static int
NAME(may_see)(const Strip *r, const Around *here, int column, int row, int x, int y)
{
	const Sequence *const s = r->sequence;
	if (column + x < 0 || column + x >= s->across || row + y < 0 || row + y >= s->down)
		return 0;
	const Around *const other = (row + y == r->row ? r->notes.here : r->notes.above) + column + x;
	if (other->slice != here->slice && !(other->slice > here->slice ? other : here)->across)
		return 0;
	return r->picture->across_tiles || hevc_same_tile(r->picture, column, row, column + x, row + y);
}

/* Section 8.7.3 for the rows from `top` to `end` of a tree. `from` is a copy of the
 * first one of them. */
STEP void
NAME(offset_rows)(const Strip *r, int plane, const Around *here, int column, int row, int top, int end, const Sample *from)
{
	static const int8_t ways[4][2] = { { -1, 0 }, { 0, -1 }, { -1, -1 }, { 1, -1 } };
	const Sequence *const s = r->sequence;
	const int size_x = s->block - shift_w(s, plane), size_y = s->block - shift_h(s, plane), bits = BYTES ? 8 : s->bits[plane > 0], stride = r->stride[plane];
	const int left = column << size_x, rest = (s->w >> shift_w(s, plane)) - left, w = rest < 1 << size_x ? rest : 1 << size_x;
	/* The first and the last row of the tree */
	const int first = (row - r->row) * (1 << size_y), under = (s->h >> shift_h(s, plane)) - (r->row << size_y), last = (first + (1 << size_y) < under ? first + (1 << size_y) : under) - 1;
	const int kind = here->kind[plane], place = here->place[plane];
	int8_t bytes[16] ALIGNED = { 0 };
	int16_t numbers[8] ALIGNED = { 0 };
	for (int i = 0; i < 4; i++)
		bytes[i + (kind == 2 && i > 1)] = numbers[i + (kind == 2 && i > 1)] = here->change[plane][i];
	const vec table = BYTES ? wasm_v128_load(bytes) : wasm_v128_load(numbers);
	Sample *to = (Sample *) r->samples[plane] + top * stride + left;
	if (kind == 1) {
		for (int y = top; y < end; y++, from += COPY, to += stride)
			NAME(add_offsets)(from, from, from, 1, place, table, bits, to, w);
		return;
	}
	/* Which trees around this one matter */
	int sees[3][3];
	for (int y = 0; y < 3; y++)
		for (int x = 0; x < 3; x++)
			sees[y][x] = (y == 1 && x == 1) || NAME(may_see)(r, here, column, row, x - 1, y - 1);
	const int dx = ways[place][0], dy = ways[place][1], other = dy * COPY + dx;
	for (int y = top; y < end; y++, from += COPY, to += stride) {
		/* Rows and columns of trees with the samples that are compared */
		const int up = dy && y == first ? 0 : 1, down = dy && y == last ? 2 : 1;
		if (sees[up][1] && sees[down][1])
			NAME(add_offsets)(from, from + other, from - other, 2, 0, table, bits, to, w);
		else
			continue;
		if (dx && !(dx < 0 ? sees[up][0] : sees[down][0]))
			to[0] = from[0];
		if (dx && !(dx < 0 ? sees[down][2] : sees[up][2]))
			to[w - 1] = from[w - 1];
	}
}

/* Blocks that never change get back their samples. */
static void
NAME(restore)(const Strip *r, int plane, int column, int top, int end, const Sample *from)
{
	const Sequence *const s = r->sequence;
	const int half_w = shift_w(s, plane), half_h = shift_h(s, plane), size = 8 >> half_w;
	const int left = column << (s->block - 3), rest = (s->w >> 3) - left, squares = rest < 1 << (s->block - 3) ? rest : 1 << (s->block - 3);
	for (int y = top; y < end; y++, from += COPY) {
		const uint8_t *const marks = r->notes.marks[y < 0 ? 0 : 1 + (y << half_h >> 3)] + left;
		Sample *const to = (Sample *) r->samples[plane] + y * r->stride[plane] + left * size;
		for (int i = 0; i < squares; i++)
			if (marks[i] & STILL)
				memcpy(to + i * size, from + i * size, size * sizeof(Sample));
	}
}

/* All trees of a row. This works a few rows above their end, because the others aren't
 * final yet. */
STEP void
NAME(offset)(const Strip *r, int plane)
{
	const Sequence *const s = r->sequence;
	const int half_w = shift_w(s, plane), half_h = shift_h(s, plane), size_x = s->block - half_w, size_y = s->block - half_h;
	const int all = s->w >> half_w, late = 4 >> half_h, stride = r->stride[plane], is_last = r->row == s->down - 1;
	const int top = r->row ? -late : 0, end = is_last ? (s->h >> half_h) - (r->row << size_y) : (1 << size_y) - late;
	Sample *const samples = r->samples[plane], *const line = r->line, *const before = r->before[plane];
	/* The tree and the samples around it, before they change. The last trees of a picture come with the late rows above them. */
	Sample copy[SIDE + 4 + 2][COPY] ALIGNED;
	/* The last column of the tree on the left. This one changes it before the next one
	 * needs it. */
	Sample edge[SIDE + 4];
	int changed = 0;
	memcpy(line, samples + (end - 1) * stride, all * sizeof(Sample));
	for (int i = 0; i < s->across; i++) {
		const Around *const here = r->notes.here + i, *const above = r->notes.above + i;
		const int kind = here->kind[plane], kind_above = r->row ? above->kind[plane] : 0;
		if (!kind && !kind_above) {
			changed = 0;
			continue;
		}
		const int left = i << size_x, w = all - left < 1 << size_x ? all - left : 1 << size_x;
		for (int y = r->row ? top - 1 : top; y < end + !is_last; y++) {
			const Sample *const from = y < top ? before + left : samples + left + y * stride;
			Sample *const to = copy[y - top + 1] + 16;
			NAME(copy)(to, from, w + 1);
			if (i)
				to[-1] = changed && y >= top && y < end ? edge[y - top] : from[-1];
			if (y >= top && y < end)
				edge[y - top] = to[w - 1];
		}
		changed = 1;
		if (kind_above)
			NAME(offset_rows)(r, plane, above, i, r->row - 1, top, 0, copy[1] + 16);
		if (kind)
			NAME(offset_rows)(r, plane, here, i, r->row, 0, end, copy[1 - top] + 16);
		if (s->raw_unfiltered || r->picture->bypass)
			NAME(restore)(r, plane, i, top, end, copy[1] + 16);
	}
	memcpy(before, line, all * sizeof(Sample));
}

#pragma clang attribute pop
