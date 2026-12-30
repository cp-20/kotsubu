/* Predictions from other frames, section 7.11.3 of the specification. This file is included
 * for samples of 1 and of 2 bytes, with Sample as their type and NAME() for the names.
 *
 * Everything is done for 8 pixels at once. What is on the right of a narrower block isn't
 * decoded yet, so it can change.
 *
 * Pairs of predictions have 4 more bits than the samples (2 more for samples with 12 bits).
 * NAME(bias) is subtracted from those with 2 bytes, because they wouldn't fit otherwise. */

enum { NAME(bias) = sizeof(Sample) > 1 ? 8192 : 0 };

/* Pixels of a frame from x, y on. Filters also need 3 in front of them and 4 behind. Outside of the frame, the last ones are
 * repeated. */
static const Sample *
NAME(fetch)(const Decoder *d, const Picture *p, int plane, int x, int y, int w, int h, int filtered, int *stride)
{
	const int half_w = plane ? d->sequence->half_w : 0, half_h = plane ? d->sequence->half_h : 0;
	const int all_w = (p->w + half_w) >> half_w, all_h = (p->h + half_h) >> half_h;
	const Sample *const all = (const Sample *) p->rows_of[plane];
	*stride = p->stride[plane] / (int) sizeof(Sample);
	const int front = filtered ? 3 : 0, back = filtered ? 4 : 0;
	if (x >= front && y >= front && x + w + back <= all_w && y + h + back <= all_h)
		return all + y * *stride + x;
	Sample *const to = (Sample *) d->room->edges;
	const int before = limit(3 - x, 0, w + 7), behind = limit(x + w + 4 - all_w, 0, w + 7 - before), inside = w + 7 - before - behind;
	for (int i = 0; i < h + 7; i++) {
		const Sample *const from = all + limit(y - 3 + i, 0, all_h - 1) * *stride;
		Sample *const row = to + i * EDGES;
		for (int j = 0; j < before; j++)
			row[j] = from[0];
		if (inside > 0)
			memcpy(row + before, from + x - 3 + before, inside * sizeof(Sample));
		for (int j = before + inside; j < w + 7; j++)
			row[j] = from[all_w - 1];
	}
	*stride = EDGES;
	return to + 3 * EDGES + 3;
}

/* The sum of pixels which are `step` samples apart times the n middle ones of 8 factors.
 * With samples of one byte, it fits into 16 bits, because the factors are halves. */
INLINE vec
NAME(filter)(const Sample *p, int step, const vec *taps, int n, int shift)
{
	if (sizeof(Sample) == 1) {
		vec sum = wasm_i16x8_splat(1 << shift >> 1);
#pragma clang loop unroll(full)
		for (int i = 4 - n / 2; i < 4 + n / 2; i++)
			sum = wasm_i16x8_add(sum, wasm_i16x8_mul(NAME(eight)(p + (i - 3) * step), taps[i]));
		return wasm_i16x8_shr(sum, shift);
	}
	vec low = wasm_i32x4_splat(1 << shift >> 1), high = low;
#pragma clang loop unroll(full)
	for (int i = 4 - n / 2; i < 4 + n / 2; i += 2) {
		const vec a = NAME(eight)(p + (i - 3) * step), b = NAME(eight)(p + (i - 2) * step), two = zip_low16(taps[i], taps[i + 1]);
		low = wasm_i32x4_add(low, wasm_i32x4_dot_i16x8(zip_low16(a, b), two));
		high = wasm_i32x4_add(high, wasm_i32x4_dot_i16x8(zip_high16(a, b), two));
	}
	return wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(low, shift), wasm_i32x4_shr(high, shift));
}

/* The horizontal filter for rows of numbers with 16 bits */
INLINE void
NAME(filter_rows)(const Sample *p, int stride, int w, int h, const vec *taps, int n, int shift, int16_t *out)
{
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x += 8)
			wasm_v128_store(out + y * MOST_WIDE + x, NAME(filter)(p + y * stride + x, 1, taps, n, shift));
}

/* Where a prediction goes: to samples, or to one of a pair */
typedef struct {
	Sample *samples;
	int stride;
	int16_t *pair;
} NAME(Target);

INLINE void
NAME(put)(const NAME(Target) *t, int x, int y, vec values)
{
	if (t->pair)
		wasm_v128_store(t->pair + y * MOST_WIDE + x, wasm_i16x8_sub(values, wasm_i16x8_splat(NAME(bias))));
	else
		NAME(put_eight)(t->samples + y * t->stride + x, values);
}

/* The vertical filter for the rows of the horizontal one, of which there are 3 before the
 * first one */
INLINE void
NAME(filter_columns)(const int16_t *rows, int w, int h, const vec *taps, int n, int shift, int bits, const NAME(Target) *t)
{
	const vec bias = wasm_i32x4_splat(t->pair ? NAME(bias) : 0), most = wasm_i16x8_splat(t->pair ? 32767 : (1 << bits) - 1);
	const vec least = wasm_i16x8_splat(t->pair ? -32768 : 0);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x += 8) {
			const int16_t *const p = rows + y * MOST_WIDE + x;
			vec low = wasm_i32x4_splat(1 << shift >> 1), high = low;
#pragma clang loop unroll(full)
			for (int i = 4 - n / 2; i < 4 + n / 2; i += 2) {
				const vec a = wasm_v128_load(p + i * MOST_WIDE), b = wasm_v128_load(p + (i + 1) * MOST_WIDE), two = zip_low16(taps[i], taps[i + 1]);
				low = wasm_i32x4_add(low, wasm_i32x4_dot_i16x8(zip_low16(a, b), two));
				high = wasm_i32x4_add(high, wasm_i32x4_dot_i16x8(zip_high16(a, b), two));
			}
			low = wasm_i32x4_sub(wasm_i32x4_shr(low, shift), bias);
			high = wasm_i32x4_sub(wasm_i32x4_shr(high, shift), bias);
			const vec values = wasm_i16x8_max(wasm_i16x8_min(wasm_i16x8_narrow_i32x4(low, high), most), least);
			if (t->pair)
				wasm_v128_store(t->pair + y * MOST_WIDE + x, values);
			else
				NAME(put_eight)(t->samples + y * t->stride + x, values);
		}
}

/* How many of the 8 factors aren't 0 */
static int
NAME(count_taps)(const int8_t *f)
{
	return f[0] | f[7] ? 8 : f[1] | f[6] ? 6 : 4;
}

STEP void
NAME(filter_all_rows)(const Sample *p, int stride, int w, int h, const int8_t *factors, int shift, int16_t *out)
{
	const int n = NAME(count_taps)(factors);
	vec taps[8];
	for (int i = 0; i < 8; i++)
		taps[i] = wasm_i16x8_splat(factors[i]);
	if (n == 8)
		NAME(filter_rows)(p, stride, w, h, taps, 8, shift, out);
	else if (n == 6)
		NAME(filter_rows)(p, stride, w, h, taps, 6, shift, out);
	else
		NAME(filter_rows)(p, stride, w, h, taps, 4, shift, out);
}

STEP void
NAME(filter_all_columns)(const int16_t *rows, int w, int h, const int8_t *factors, int shift, int bits, const NAME(Target) *t)
{
	const int n = NAME(count_taps)(factors);
	vec taps[8];
	for (int i = 0; i < 8; i++)
		taps[i] = wasm_i16x8_splat(factors[i]);
	if (n == 8)
		NAME(filter_columns)(rows, w, h, taps, 8, shift, bits, t);
	else if (n == 6)
		NAME(filter_columns)(rows, w, h, taps, 6, shift, bits, t);
	else
		NAME(filter_columns)(rows, w, h, taps, 4, shift, bits, t);
}

/* A block that moves by whole pixels in one direction, or in both. `more` is how many bits a pair
 * has more than the samples. */
STEP void
NAME(shift_block)(const Sample *p, int stride, int w, int h, int more, const NAME(Target) *t)
{
	enum { AT_ONCE = 16 / sizeof(Sample) };
	if (t->pair) {
		for (int y = 0; y < h; y++)
			for (int x = 0; x < w; x += 8)
				NAME(put)(t, x, y, wasm_i16x8_shl(NAME(eight)(p + y * stride + x), more));
		return;
	}
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x += AT_ONCE)
			wasm_v128_store(t->samples + y * t->stride + x, wasm_v128_load(p + y * stride + x));
}

/* Section 7.11.3.4 for a frame of the same size. The place is in sixteenths of a pixel. */
static void
NAME(predict_same_size)(const Decoder *d, const Picture *p, int plane, int x, int y, int w, int h, const uint8_t *filters, const NAME(Target) *t)
{
	static const uint8_t short_filters[4] = { 4, 5, 4, 3 };
	const int bits = d->sequence->bits, first = bits == 12 ? 5 : 3;
	const int8_t *const across = halves[w > 4 ? filters[1] : short_filters[filters[1]]][x & 15];
	const int8_t *const down = halves[h > 4 ? filters[0] : short_filters[filters[0]]][y & 15];
	int16_t *const rows = d->room->rows;
	int stride;
	const Sample *const from = NAME(fetch)(d, p, plane, x >> 4, y >> 4, w, h, (x | y) & 15, &stride);
	if (!((x | y) & 15)) {
		NAME(shift_block)(from, stride, w, h, 7 - first, t);
		return;
	}
	if (x & 15) {
		NAME(filter_all_rows)(from - 3 * stride, stride, w, h + 7, across, first - 1, rows);
	} else {
		const NAME(Target) all = { .pair = rows };
		for (int i = 0; i < h + 7; i++)
			for (int j = 0; j < w; j += 8)
				wasm_v128_store(all.pair + i * MOST_WIDE + j, wasm_i16x8_shl(NAME(eight)(from + (i - 3) * stride + j), 7 - first));
	}
	/* For whole pixels, this only has the middle one of the factors. */
	NAME(filter_all_columns)(rows, w, h, down, t->pair ? 6 : 13 - first, bits, t);
}

/* The same for a frame of another size, where each pixel can have its own filter */
static void
NAME(predict_scaled)(const Decoder *d, const Picture *p, int plane, int x, int y, int w, int h, const int *scale, const uint8_t *filters, const NAME(Target) *t)
{
	static const uint8_t short_filters[4] = { 4, 5, 4, 3 };
	const int half_w = plane ? d->sequence->half_w : 0, half_h = plane ? d->sequence->half_h : 0, bits = d->sequence->bits;
	const int last_x = ((p->w + half_w) >> half_w) - 1, last_y = ((p->h + half_h) >> half_h) - 1;
	const int64_t base_x = (int64_t) (x + 8) * scale[0] - (8 << 14), base_y = (int64_t) (y + 8) * scale[1] - (8 << 14);
	const int from_x = (base_x < 0 ? -((-base_x + 128) >> 8) : (base_x + 128) >> 8) + 32;
	const int from_y = (base_y < 0 ? -((-base_y + 128) >> 8) : (base_y + 128) >> 8) + 32;
	const int step_x = (scale[0] + 8) >> 4, step_y = (scale[1] + 8) >> 4, first = bits == 12 ? 4 : 2;
	const int all = (((h - 1) * step_y + 1023) >> 10) + 8, second = t->pair ? 6 : 12 - first;
	const int8_t (*const across)[8] = halves[w > 4 ? filters[1] : short_filters[filters[1]]];
	const int8_t (*const down)[8] = halves[h > 4 ? filters[0] : short_filters[filters[0]]];
	int16_t *const rows = d->room->rows;
	for (int i = 0; i < all; i++) {
		const Sample *const row = (const Sample *) p->rows_of[plane] + limit((from_y >> 10) + i - 3, 0, last_y) * (p->stride[plane] / (int) sizeof(Sample));
		for (int j = 0; j < w; j++) {
			const int at = from_x + step_x * j;
			int sum = 1 << first >> 1;
			for (int k = 0; k < 8; k++)
				sum += across[at >> 6 & 15][k] * row[limit((at >> 10) + k - 3, 0, last_x)];
			rows[i * MOST_WIDE + j] = sum >> first;
		}
	}
	for (int i = 0; i < h; i++) {
		const int at = (from_y & 1023) + step_y * i;
		const int16_t *const from = rows + (at >> 10) * MOST_WIDE;
		for (int j = 0; j < w; j++) {
			int sum = 1 << second >> 1;
			for (int k = 0; k < 8; k++)
				sum += down[at >> 6 & 15][k] * from[k * MOST_WIDE + j];
			if (t->pair)
				t->pair[i * MOST_WIDE + j] = (sum >> second) - NAME(bias);
			else
				t->samples[i * t->stride + j] = limit(sum >> second, 0, (1 << bits) - 1);
		}
	}
}

static vec
NAME(sum_pairs)(vec a, vec b)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

/* Sums of eight products with factors that change by `step` from one number to the next one.
 * numbers[i * apart] is the first of the eight for each. */
INLINE vec
NAME(warp_eight)(const void *numbers, int apart, int samples, int at, int step, int shift)
{
	vec sums[8];
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++) {
		const int8_t *const factors = warp_filters[((at + step * i + 512) >> 10) + 64];
		const vec x = samples ? NAME(eight)((const Sample *) numbers + i * apart) : wasm_v128_load((const int16_t *) numbers + i * apart);
		sums[i] = wasm_i32x4_dot_i16x8(x, wasm_i16x8_load8x8(factors));
	}
	const vec half = wasm_i32x4_splat(1 << shift >> 1);
	const vec low = NAME(sum_pairs)(NAME(sum_pairs)(sums[0], sums[1]), NAME(sum_pairs)(sums[2], sums[3]));
	const vec high = NAME(sum_pairs)(NAME(sum_pairs)(sums[4], sums[5]), NAME(sum_pairs)(sums[6], sums[7]));
	/* The first filter has at most 15 bits, and the second one 16 for samples with more than 8. */
	return wasm_i16x8_narrow_i32x4(wasm_i32x4_sub(wasm_i32x4_shr(wasm_i32x4_add(low, half), shift), wasm_i32x4_splat(samples ? 0 : NAME(bias))),
		wasm_i32x4_sub(wasm_i32x4_shr(wasm_i32x4_add(high, half), shift), wasm_i32x4_splat(samples ? 0 : NAME(bias))));
}

/* Section 7.11.3.5: each 8x8 pixels are shifted a little differently in each row and column. */
static void
NAME(predict_warped)(const Decoder *d, const Picture *p, int plane, int x, int y, int w, int h, const int32_t *warp, const NAME(Target) *t)
{
	const int half_w = plane ? d->sequence->half_w : 0, half_h = plane ? d->sequence->half_h : 0, bits = d->sequence->bits;
	const int first = bits == 12 ? 5 : 3, second = t->pair ? 7 : 14 - first;
	const vec most = wasm_i16x8_splat(t->pair ? 32767 : (1 << bits) - 1 - NAME(bias)), least = wasm_i16x8_splat(t->pair ? -32768 : -NAME(bias));
	int shear[4];
	find_shear(warp, shear);
	for (int i = 0; i < h; i += 8)
		for (int j = 0; j < w; j += 8) {
			const int64_t from_x = (int64_t) (x + j + 4) << half_w, from_y = (int64_t) (y + i + 4) << half_h;
			const int64_t to_x = (warp[2] * from_x + warp[3] * from_y + warp[0]) >> half_w, to_y = (warp[4] * from_x + warp[5] * from_y + warp[1]) >> half_h;
			const int whole_x = to_x >> 16, whole_y = to_y >> 16, part_x = to_x & 0xffff, part_y = to_y & 0xffff;
			int stride;
			const Sample *const from = NAME(fetch)(d, p, plane, whole_x - 4, whole_y - 4, 8, 8, 1, &stride);
			int16_t rows[15][8], columns[8][16];
			for (int k = 0; k < 15; k++)
				wasm_v128_store(rows[k], NAME(warp_eight)(from + (k - 3) * stride - 3, 1, 1, part_x - 4 * shear[0] + (k - 7) * shear[1], shear[0], first));
			for (int k = 0; k < 8; k++)
				for (int l = 0; l < 15; l++)
					columns[k][l] = rows[l][k];
			for (int k = 0; k < 8; k++) {
				const vec values = NAME(warp_eight)(columns[0] + k, 16, 0, part_y - 4 * shear[2] + (k - 4) * shear[3], shear[2], second);
				const vec fine = wasm_i16x8_max(wasm_i16x8_min(values, most), least);
				if (t->pair)
					wasm_v128_store(t->pair + (i + k) * MOST_WIDE + j, fine);
				else
					NAME(put_eight)(t->samples + (i + k) * t->stride + j, wasm_i16x8_add(fine, wasm_i16x8_splat(NAME(bias))));
			}
		}
}

/* One prediction: x, y, w and h are pixels of the plane. */
static void
NAME(predict_from)(const Decoder *d, int plane, int x, int y, int w, int h, int reference, Vector v, const uint8_t *filters, const int32_t *warp,
	const NAME(Target) *t)
{
	const Picture *const p = d->references[reference];
	const int half_w = plane ? d->sequence->half_w : 0, half_h = plane ? d->sequence->half_h : 0;
	const int to_x = 16 * x + (2 * v.x >> half_w), to_y = 16 * y + (2 * v.y >> half_h);
	if (warp)
		NAME(predict_warped)(d, p, plane, x, y, w, h, warp, t);
	else if (is_scaled(d, reference))
		NAME(predict_scaled)(d, p, plane, to_x, to_y, w, h, d->scales[reference], filters, t);
	else
		NAME(predict_same_size)(d, p, plane, to_x, to_y, w, h, filters, t);
}

/* Eight weights of a mask for luma, or for a plane where one number is for two in some direction */
INLINE vec
NAME(eight_weights)(const uint8_t *mask, int x, int y, int half_w, int half_h)
{
	const uint8_t *const p = mask + (y << half_h) * MOST_WIDE + (x << half_w);
	if (!half_w)
		return wasm_u16x8_load8x8(p);
	const vec first = wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_load(p));
	if (!half_h)
		return wasm_u16x8_shr(wasm_i16x8_add(first, wasm_i16x8_const_splat(1)), 1);
	const vec second = wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_load(p + MOST_WIDE));
	return wasm_u16x8_shr(wasm_i16x8_add(wasm_i16x8_add(first, second), wasm_i16x8_const_splat(2)), 2);
}

/* The two predictions with weights whose sum is 1 << shift */
INLINE vec
NAME(add_pair)(vec a, vec b, vec weights, vec others, int shift, int more)
{
	const vec half = wasm_i32x4_splat(1 << (shift + more) >> 1);
	const vec low = wasm_i32x4_dot_i16x8(zip_low16(a, b), zip_low16(weights, others)), high = wasm_i32x4_dot_i16x8(zip_high16(a, b), zip_high16(weights, others));
	return wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(wasm_i32x4_add(low, half), shift + more), wasm_i32x4_shr(wasm_i32x4_add(high, half), shift + more));
}

/* Sections 7.11.3.12 and 7.11.3.14 */
STEP void
NAME(mix_pair)(const Decoder *d, const Block *b, int plane, Sample *to, int stride, int w, int h, const int *weights)
{
	const int half_w = plane ? d->sequence->half_w : 0, half_h = plane ? d->sequence->half_h : 0;
	const int bits = d->sequence->bits, more = bits == 12 ? 2 : 4;
	const vec bias = wasm_i16x8_splat(NAME(bias) >> more), most = wasm_i16x8_splat((1 << bits) - 1), zero = wasm_i16x8_const_splat(0);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x += 8) {
			const vec first = wasm_v128_load(d->room->pairs[0] + y * MOST_WIDE + x), second = wasm_v128_load(d->room->pairs[1] + y * MOST_WIDE + x);
			vec sum;
			if (b->mix == MEAN) {
				sum = wasm_i16x8_shr(wasm_i16x8_add_sat(wasm_i16x8_add_sat(first, second), wasm_i16x8_splat(1 << more)), more + 1);
			} else if (b->mix == BY_TIME) {
				sum = NAME(add_pair)(first, second, wasm_i16x8_splat(weights[0]), wasm_i16x8_splat(weights[1]), 4, more);
			} else {
				const vec mask = NAME(eight_weights)(d->room->mask, x, y, half_w, half_h);
				sum = NAME(add_pair)(first, second, mask, wasm_i16x8_sub(wasm_i16x8_const_splat(64), mask), 6, more);
			}
			sum = wasm_i16x8_add(sum, bias);
			NAME(put_eight)(to + y * stride + x, wasm_i16x8_max(wasm_i16x8_min(sum, most), zero));
		}
}

/* Section 7.11.3.12: the farther the predictions are apart, the more one of them counts. */
STEP void
NAME(find_difference)(const Decoder *d, const Block *b)
{
	const int shift = d->sequence->bits == 12 ? 6 : d->sequence->bits - 4;
	for (int y = 0; y < 4 * b->h; y++)
		for (int x = 0; x < 4 * b->w; x += 8) {
			const vec first = wasm_v128_load(d->room->pairs[0] + y * MOST_WIDE + x), second = wasm_v128_load(d->room->pairs[1] + y * MOST_WIDE + x);
			const vec apart = wasm_i16x8_sub(wasm_i16x8_max(first, second), wasm_i16x8_min(first, second));
			const vec sixteenths = wasm_u16x8_shr(wasm_u16x8_shr(wasm_i16x8_add(apart, wasm_i16x8_splat(1 << shift >> 1)), shift), 4);
			const vec mask = wasm_i16x8_min(wasm_i16x8_add(sixteenths, wasm_i16x8_const_splat(38)), wasm_i16x8_const_splat(64));
			const vec fine = b->inverse ? wasm_i16x8_sub(wasm_i16x8_const_splat(64), mask) : mask;
			wasm_v128_store64_lane(d->room->mask + y * MOST_WIDE + x, wasm_u8x16_narrow_i16x8(fine, fine), 0);
		}
}

/* Mix pixels with others that have the rest of 64 as their weight. */
INLINE vec
NAME(mix_eight)(const Sample *to, const Sample *other, vec weights)
{
	const vec there = NAME(eight)(to), rest = wasm_i16x8_sub(wasm_i16x8_const_splat(64), weights);
	if (sizeof(Sample) == 1) {
		const vec sum = wasm_i16x8_add(wasm_i16x8_mul(there, weights), wasm_i16x8_mul(NAME(eight)(other), rest));
		return wasm_u16x8_shr(wasm_i16x8_add(sum, wasm_i16x8_const_splat(32)), 6);
	}
	return NAME(add_pair)(there, NAME(eight)(other), weights, rest, 6, 0);
}

/* Exactly eight pixels */
INLINE void
NAME(put_only_eight)(Sample *p, vec x)
{
	if (sizeof(Sample) == 1)
		wasm_v128_store64_lane(p, wasm_u8x16_narrow_i16x8(x, x), 0);
	else
		wasm_v128_store(p, x);
}

/* The prediction from other frames is in the room, and the one from the pixels around at its place. */
static void
NAME(mix_inner)(const Decoder *d, const Block *b, int plane, Sample *to, int stride, int w, int h)
{
	const int edge = b->mix == INNER_EDGE, half_w = edge && plane ? d->sequence->half_w : 0, half_h = edge && plane ? d->sequence->half_h : 0;
	if (!edge)
		find_inner_mask(d->room->mask, b->inner, w, h);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x += 8)
			NAME(put_only_eight)(to + y * stride + x, NAME(mix_eight)(to + y * stride + x, (const Sample *) d->room->other + y * OTHERS + x,
				NAME(eight_weights)(d->room->mask, x, y, half_w, half_h)));
}

/* A part of a block as it would be with the vector of the one above (`down`) or on the left */
static void
NAME(overlap)(const Decoder *d, int plane, int x, int y, int w, int h, const Motion *m, int down)
{
	const int stride = d->stride[plane] / (int) sizeof(Sample), half_h = plane ? d->sequence->half_h : 0;
	Sample *const to = (Sample *) (d->pixels[plane] + (y - (d->top * 4 >> half_h)) * d->stride[plane]) + x, *const other = (Sample *) d->room->other;
	const NAME(Target) target = { other, OTHERS, 0 };
	const uint8_t *const weights = overlap_weights + (down ? h : w) - 2;
	NAME(predict_from)(d, plane, x, y, w, h, m->references[0], m->vectors[0], m->filters, 0, &target);
	for (int i = 0; i < h; i++)
		for (int j = 0; j < w; j += 8)
			NAME(put_only_eight)(to + i * stride + j, NAME(mix_eight)(to + i * stride + j, other + i * OTHERS + j,
				keep_first(down ? wasm_i16x8_splat(weights[i]) : wasm_u16x8_load8x8(weights + j), w - j)));
}

/* Section 7.11.3.9 */
static void
NAME(overlap_all)(const Decoder *d, const Block *b, int plane)
{
	const int half_w = plane ? d->sequence->half_w : 0, half_h = plane ? d->sequence->half_h : 0;
	const int w = b->w * 4 >> half_w, h = b->h * 4 >> half_h, small = w * h < 64;
	for (int x = b->x, n = 0; b->above && !small && n < smaller(4, b->lw) && x < smaller(d->columns[0], b->x + b->w);) {
		const Motion *const m = d->motions + (b->y - 1 - d->top) * d->motion_stride + (x | 1);
		const int step = limit(1 << m->lw, 2, 16);
		if (m->references[0] > 0) {
			NAME(overlap)(d, plane, x * 4 >> half_w, b->y * 4 >> half_h, smaller(w, step * 4 >> half_w), smaller(h >> 1, 32 >> half_h), m, 1);
			n++;
		}
		x += step;
	}
	for (int y = b->y, n = 0; b->left && n < smaller(4, b->lh) && y < smaller(d->rows[0], b->y + b->h);) {
		const Motion *const m = d->motions + ((y | 1) - d->top) * d->motion_stride + b->x - 1;
		const int step = limit(1 << m->lh, 2, 16);
		if (m->references[0] > 0) {
			NAME(overlap)(d, plane, b->x * 4 >> half_w, y * 4 >> half_h, smaller(w >> 1, 32 >> half_w), smaller(h, step * 4 >> half_h), m, 0);
			n++;
		}
		y += step;
	}
}

/* Pixels with the motion of the block, or of a smaller one before it that shares chroma with it */
static void
NAME(predict_piece)(const Decoder *d, const Block *b, int plane, int x, int y, int w, int h, const Motion *m)
{
	const Frame *const f = d->frame;
	const int half_h = plane ? d->sequence->half_h : 0, pair = m->references[1] > 0, stride = d->stride[plane] / (int) sizeof(Sample);
	Sample *const to = (Sample *) (d->pixels[plane] + (y - (d->top * 4 >> half_h)) * d->stride[plane]) + x;
	for (int i = 0; i <= pair; i++) {
		const int reference = m->references[i], large = w >= 8 && h >= 8 && !f->whole_vectors;
		const int global = b->flags & IS_GLOBAL && d->can_warp[reference];
		const int32_t *const warp = !large ? 0 : b->moves == WARPED && b->warped ? b->warp : global ? f->carried.motion[reference] : 0;
		const NAME(Target) target = {
			b->mix >= INNER_EDGE ? (Sample *) d->room->other : to, b->mix >= INNER_EDGE ? OTHERS : stride, pair ? d->room->pairs[i] : 0
		};
		NAME(predict_from)(d, plane, x, y, w, h, reference, m->vectors[i], m->filters, warp, &target);
	}
	if (pair) {
		int weights[2] = { 0 };
		if (b->mix == DIFFERENCE && !plane)
			NAME(find_difference)(d, b);
		else if (b->mix == BY_TIME)
			find_time_weights(d, m, weights);
		NAME(mix_pair)(d, b, plane, to, stride, w, h, weights);
	}
}

/* Section 5.11.33 for blocks that refer to other frames */
static void
NAME(predict_later)(Decoder *d, const Block *b)
{
	static const uint8_t modes[4] = { DC, V, H, SMOOTH };
	const Motion own = motion_of(b);
	if (b->mix == EDGE || b->mix == INNER_EDGE)
		find_wedge(d->room->mask, b);
	for (int plane = 0; plane < (b->chroma ? 3 : 1); plane++) {
		const int half_w = plane ? d->sequence->half_w : 0, half_h = plane ? d->sequence->half_h : 0;
		const int more_w = half_w && !b->lw, more_h = half_h && !b->lh;
		const int x = (b->x >> half_w) * 4, y = (b->y >> half_h) * 4, w = b->w * 4 >> half_w, h = b->h * 4 >> half_h;
		if (b->mix >= INNER_EDGE) {
			Block inner = *b;
			inner.mode = inner.chroma_mode = modes[b->inner];
			NAME(predict)(d, &inner, plane, x >> 2, y >> 2, 0, 0, b->lw - half_w, b->lh - half_h);
		}
		/* The blocks before a small one can have their own vectors. */
		const Motion *const last = d->motions + (b->y - d->top) * d->motion_stride + b->x;
		int all = more_w || more_h;
		for (int i = 0; i <= more_h; i++)
			for (int j = 0; j <= more_w; j++)
				all &= (!i && !j) || last[-i * d->motion_stride - j].references[0] > 0;
		if (!all) {
			NAME(predict_piece)(d, b, plane, x, y, larger(w, 4), larger(h, 4), &own);
		} else {
			for (int i = more_h; i >= 0; i--)
				for (int j = more_w; j >= 0; j--)
					NAME(predict_piece)(d, b, plane, x + (more_w - j) * w, y + (more_h - i) * h, w, h, i || j ? last - i * d->motion_stride - j : &own);
		}
		if (b->mix >= INNER_EDGE)
			NAME(mix_inner)(d, b, plane, (Sample *) (d->pixels[plane] + (y - (d->top * 4 >> half_h)) * d->stride[plane]) + x,
				d->stride[plane] / (int) sizeof(Sample), w, h);
		if (b->moves == OVERLAPPED)
			NAME(overlap_all)(d, b, plane);
	}
}
