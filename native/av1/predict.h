/* Predictions of blocks from the pixels around them, sections 7.11.2, 7.11.4
 * and 7.11.5 of the specification. This file is included for samples of 1 and
 * of 2 bytes, with Sample as their type and NAME() for the names. Everything on
 * the right of a transform is written later, so whole vectors are stored. */

/* How many pixels a vector has */
enum { NAME(LANES) = 16 / sizeof(Sample) };

/* The pixels around a block, if some of them aren't there */
typedef struct {
	Sample above[16 + 64 + 16], left[64];
} NAME(Edges);

/* Pixels that aren't there are like the last one, or like the first one of the
 * other side. */
STEP void
NAME(complete_edges)(NAME(Edges) *e, const Sample *p, int stride, int w, int h, int known_above, int known_left, int bits)
{
	const int half = 1 << (bits - 1);
	for (int i = 0; i < w; i++)
		e->above[16 + i] = known_above ? p[smaller(i, known_above - 1) - stride] : known_left ? p[-1] : half - 1;
	for (int i = 0; i < h; i++)
		e->left[i] = known_left ? p[smaller(i, known_left - 1) * stride - 1] : known_above ? p[-stride] : half + 1;
	e->above[15] = known_above ? p[-stride - (known_left > 0)] : known_left ? p[-1] : half;
}

/* The same number for all pixels */
static void
NAME(fill)(Sample *p, int stride, int w, int h, vec pixels)
{
	for (int x = 0; x < w; x += NAME(LANES)) {
		Sample *to = p + x;
#pragma clang loop unroll_count(4)
		for (int y = h; y > 0; y--, to += stride)
			wasm_v128_store(to, pixels);
	}
}

/* The mean of the pixels that are there */
static int
NAME(mean_of_edges)(const Sample *above, const Sample *left, int step, int w, int h, int have_above, int have_left, int bits)
{
	vec sums = SPLAT8(0);
	int sum = 0, count = 0;
	if (have_above) {
		const vec first = first_bytes(smaller(w * (int) sizeof(Sample), 16));
		for (int x = 0; x < w; x += NAME(LANES))
			sums = wasm_i32x4_add(sums, NAME(add_lanes)(wasm_v128_and(wasm_v128_load(above + x), first)));
		sums = wasm_i32x4_add(sums, swap_halves(sums));
		sum = wasm_i32x4_extract_lane(sums, 0) + wasm_i32x4_extract_lane(sums, 1);
		count = w;
	}
	if (have_left) {
		for (int y = h; y > 0; y--, left += step)
			sum += *left;
		count += h;
	}
	return count ? (sum + (count >> 1)) / count : 1 << (bits - 1);
}

/* The pixels above, or those on the left */
static void
NAME(predict_straight)(Sample *p, int stride, int w, int h, const Sample *above, const Sample *left, int step, int down)
{
	for (int x = 0; x < w; x += NAME(LANES)) {
		const vec pixels = wasm_v128_load(above + x);
		const Sample *from = left;
		Sample *to = p + x;
#pragma clang loop unroll_count(4)
		for (int y = h; y > 0; y--, to += stride, from += step)
			wasm_v128_store(to, down ? pixels : NAME(all)(*from));
	}
}

INLINE void
NAME(smooth_rows)(Sample *p, int stride, int w, int h, const Sample *above, const Sample *left, int step, int mode)
{
	const int bottom = left[(h - 1) * step], right = above[w - 1];
	for (int x = 0; x < w; x += 8) {
		const vec top = NAME(eight)(above + x), across = wasm_u16x8_load8x8(smooth_weights + w + x);
		const Sample *side = left;
		Sample *to = p + x;
		for (int y = 0; y < h; y++, to += stride, side += step)
			NAME(put_eight)(to, NAME(smooth_eight)(top, across, bottom, right, smooth_weights[h + y], *side, mode));
	}
}

static void
NAME(predict_smooth)(Sample *p, int stride, int w, int h, int mode, const Sample *above, const Sample *left, int step)
{
	if (mode == SMOOTH)
		NAME(smooth_rows)(p, stride, w, h, above, left, step, SMOOTH);
	else if (mode == SMOOTH_V)
		NAME(smooth_rows)(p, stride, w, h, above, left, step, SMOOTH_V);
	else
		NAME(smooth_rows)(p, stride, w, h, above, left, step, SMOOTH_H);
}

/* The neighbour that is the nearest to above + left - corner. The numbers here
 * are differences from the corner. */
static void
NAME(predict_paeth)(Sample *p, int stride, int w, int h, const Sample *above, const Sample *left, int step)
{
	const vec corner = wasm_i16x8_splat(above[-1]);
	for (int x = 0; x < w; x += 8) {
		const vec top = wasm_i16x8_sub(NAME(eight)(above + x), corner), to_left = wasm_i16x8_abs(top);
		const Sample *from = left;
		Sample *to = p + x;
		for (int y = h; y > 0; y--, to += stride, from += step) {
			const vec side = wasm_i16x8_splat(*from - above[-1]), to_above = wasm_i16x8_abs(side);
			const vec to_corner = wasm_i16x8_abs(wasm_i16x8_add(top, side));
			const vec other = wasm_v128_andnot(top, wasm_i16x8_gt(to_above, to_corner));
			const vec far = wasm_i16x8_gt(to_left, wasm_i16x8_min(to_above, to_corner));
			NAME(put_eight)(to, wasm_i16x8_add(wasm_v128_bitselect(other, side, far), corner));
		}
	}
}

/* Pieces of 4x2 pixels, each from the seven around it */
static void
NAME(predict_filtered)(Sample *p, int stride, int w, int h, int mode, const Sample *above, const Sample *left, int step, int bits)
{
	for (int y = 0; y < h; y += 2)
		for (int x = 0; x < w; x += 4) {
			Sample *const to = p + y * stride + x;
			const Sample *const up = y ? to - stride : above + x;
			const int16_t near[8] = {
				x ? up[-1] : y ? left[(y - 1) * step] : up[-1], up[0], up[1], up[2], up[3],
				x ? to[-1] : left[y * step], x ? to[stride - 1] : left[(y + 1) * step], 0
			};
			NAME(put_piece)(to, stride, filtered(near, filter_taps[mode], bits));
		}
}

/* Section 7.11.2.4. The directions are the ones of the pixels which are used:
 * 90 for those above, and 180 for those on the left. */
static void
NAME(predict_angle)(Sample *p, int stride, int w, int h, int angle, int known_above, int known_left, int smooth, int filter, int bits)
{
	const int up = angle < 180, side = angle > 90, size = w + h, half = 1 << (bits - 1);
	const int count[2] = { angle < 90 ? size : w, angle > 180 ? size : h };
	const int copied[2] = { smaller(known_above, count[0]), smaller(known_left, count[1]) };
	const int corner = known_above ? p[-stride - (known_left > 0)] : known_left ? p[-1] : half;
	int16_t numbers[4][EDGE_SIZE], *edges[2] = { numbers[0] + EDGE_START, numbers[1] + EDGE_START };
	int doubled[2] = { 0, 0 };
	if (up) {
		for (int i = 0; i < copied[0]; i += 8)
			wasm_v128_store(edges[0] + i, NAME(eight)(p - stride + i));
		const vec last = wasm_i16x8_splat(known_above ? p[copied[0] - 1 - stride] : known_left ? p[-1] : half - 1);
		for (int i = copied[0]; i < count[0] + 9; i += 8)
			wasm_v128_store(edges[0] + i, last);
	}
	if (side) {
		for (int i = 0; i < copied[1]; i++)
			edges[1][i] = p[i * stride - 1];
		const vec last = wasm_i16x8_splat(known_left ? p[(copied[1] - 1) * stride - 1] : known_above ? p[-stride] : half + 1);
		for (int i = copied[1]; i < count[1] + 9; i += 8)
			wasm_v128_store(edges[1] + i, last);
	}
	for (int i = 0; i < 2; i++)
		edges[i][-1] = edges[i][-2] = corner;
	if (filter) {
		if (up && side && size >= 24)
			for (int i = 0; i < 2; i++)
				edges[i][-1] = edges[i][-2] = (edges[1][0] * 5 + corner * 6 + edges[0][0] * 5 + 8) >> 4;
		for (int i = 0; i < 2; i++) {
			const int turn = abs(angle - 90 - 90 * i), strength = edge_strength(size, smooth, turn);
			if (!(i ? side : up))
				continue;
			int16_t *const other = numbers[2 + i] + EDGE_START;
			if (copied[i] && strength) {
				blur_edge(other, edges[i], i ? smaller(h, copied[1]) + count[1] - h : smaller(w, copied[0]) + count[0] - w, count[i], strength);
				edges[i] = other;
			}
			doubled[i] = turn < 40 && size <= (smooth ? 8 : 16);
			if (doubled[i]) {
				int16_t *const more = numbers[edges[i] == other ? i : 2 + i] + EDGE_START;
				double_edge(more, edges[i], count[i], bits);
				edges[i] = more;
			}
		}
	}
	const int dx = angle < 90 ? slopes[angle] : up ? -slopes[180 - angle] : 0, dy = !side ? 0 : up ? -slopes[angle - 90] : slopes[270 - angle];
	for (int y = 0; y < h; y += 8)
		for (int x = 0; x < w; x += 8) {
			const int rows = smaller(h - y, 8);
			Sample *const to = p + y * stride + x;
			vec from_above[8], from_left[8];
			if (up)
				follow_edge(from_above, edges[0], (y + 1) * dx, dx, rows, x, size - 1, doubled[0]);
			if (side) {
				follow_edge(from_left, edges[1], (x + 1) * dy, dy, 8, y, size - 1, doubled[1]);
				turn_eight(from_left);
			}
			for (int i = 0; i < rows; i++) {
				vec pixels = up ? from_above[i] : from_left[i];
				if (up && side) {
					/* The first pixel that is below the ones above the block */
					const int first = (-(y + i + 1) * dx - 1) >> 6;
					pixels = wasm_v128_bitselect(from_left[i], pixels, wasm_i16x8_gt(wasm_i16x8_splat(first - x), KEPT16(0, 1, 2, 3, 4, 5, 6, 7)));
				}
				NAME(put_eight)(to + i * stride, pixels);
			}
		}
}

/* Section 7.11.5: a mean, and differences from the one of luma at the same place.
 * known_w and known_h are the part of the block for which there is luma, and
 * `size` is the logarithm of its number of pixels. */
static void
NAME(add_luma)(Sample *p, int stride, const Sample *luma, int luma_stride, int w, int h, int known_w, int known_h, int half_w, int half_h,
	int size, int alpha, int mean, int bits)
{
	int16_t numbers[32 * 32];
	const vec first = first_bytes(smaller(2 * w, 16));
	vec sums = SPLAT8(0);
	for (int y = 0; y < h; y++) {
		const Sample *const from = luma + (smaller(y, known_h - 1) << half_h) * luma_stride;
		int16_t *const row = numbers + y * w;
		for (int x = 0; x < known_w; x += 8)
			wasm_v128_store(row + x, NAME(eight_of_luma)(from + (x << half_w), half_h ? luma_stride : 0, half_w));
		for (int x = known_w; x < w; x++)
			row[x] = row[known_w - 1];
		for (int x = 0; x < w; x += 8)
			sums = wasm_i32x4_add(sums, wasm_i32x4_extadd_pairwise_i16x8(wasm_v128_and(wasm_v128_load(row + x), first)));
	}
	sums = wasm_i32x4_add(sums, swap_halves(sums));
	const int sum = wasm_i32x4_extract_lane(sums, 0) + wasm_i32x4_extract_lane(sums, 1);
	const vec luma_mean = wasm_i16x8_splat((sum + (1 << size >> 1)) >> size), factor = wasm_i16x8_splat(abs(alpha) << 9);
	const vec sign = wasm_i16x8_splat(alpha >> 31), start = wasm_i16x8_splat(mean), white = wasm_i16x8_splat((1 << bits) - 1);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x += 8) {
			const vec apart = wasm_i16x8_sub(wasm_v128_load(numbers + y * w + x), luma_mean);
			const vec minus = wasm_v128_xor(wasm_i16x8_shr(apart, 15), sign);
			/* (|apart * alpha| + 32) >> 6, and its sign */
			const vec change = wasm_v128_xor(wasm_i16x8_q15mulr_sat(wasm_i16x8_abs(apart), factor), minus);
			NAME(put_eight)(p + y * stride + x, clipped_16(wasm_i16x8_add(start, wasm_i16x8_sub(change, minus)), SPLAT16(0), white));
		}
}

/* Pixels that have the colors of a palette */
static void
NAME(paint)(Sample *p, int stride, int w, int h, const uint8_t *map, const uint16_t *colors)
{
	const vec table = NAME(color_table)(colors);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x += NAME(LANES))
			wasm_v128_store(p + y * stride + x, NAME(look_up)(table, map + y * 64 + x));
}
