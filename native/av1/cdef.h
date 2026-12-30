/* The filter against ringing, section 7.15 of the specification. This file is
 * included for samples of 1 and of 2 bytes, with Sample as their type and
 * NAME() for the names. */

/* 8x8 pixels which are filtered, or as many of chroma as belong to them */
typedef struct {
	/* The place in the plane, and the size of the plane */
	int x, y, all_w, all_h;
	int w, h;
	/* The strengths along the direction and across it, and how many times they are halved for larger differences */
	int first, second, first_shift, second_shift;
	/* Do both kinds of neighbours far away count as much as the near ones? */
	int odd;
	int direction;
} NAME(Cleaning);

/* As many rows of w pixels as fit into a vector */
INLINE vec
NAME(join_rows)(const Sample *const *rows, int w)
{
	if (sizeof(Sample) * w == 16)
		return wasm_v128_load(rows[0]);
	if (sizeof(Sample) * w == 8)
		return wasm_v128_load64_lane(rows[1], wasm_v128_load64_zero(rows[0]), 1);
	return wasm_v128_load32_lane(rows[3], wasm_v128_load32_lane(rows[2], wasm_v128_load32_lane(rows[1], wasm_v128_load32_zero(rows[0]), 1), 2), 3);
}

INLINE void
NAME(split_rows)(Sample *out, int stride, int w, vec x)
{
	if (sizeof(Sample) * w == 16) {
		wasm_v128_store(out, x);
	} else if (sizeof(Sample) * w == 8) {
		wasm_v128_store64_lane(out, x, 0);
		wasm_v128_store64_lane(out + stride, x, 1);
	} else {
		wasm_v128_store32_lane(out, x, 0);
		wasm_v128_store32_lane(out + stride, x, 1);
		wasm_v128_store32_lane(out + 2 * stride, x, 2);
		wasm_v128_store32_lane(out + 3 * stride, x, 3);
	}
}

/* The columns of the plane, for pixels from x on */
INLINE vec
NAME(inside)(int x, int all_w, int w)
{
	const vec places = wasm_i16x8_add(w == 8 ? KEPT16(0, 1, 2, 3, 4, 5, 6, 7) : KEPT16(0, 1, 2, 3, 0, 1, 2, 3), wasm_i16x8_splat(x));
	const vec lanes = wasm_u16x8_lt(places, wasm_i16x8_splat(all_w));
	return sizeof(Sample) == 1 ? wasm_i8x16_narrow_i16x8(lanes, lanes) : lanes;
}

/* The neighbours of the pixels in rows from i on. At the border of the plane, the pixels themselves take the place of those
 * that aren't there: without a difference, they change nothing. */
STEP vec
NAME(neighbours_there)(const NAME(Cleaning) *c, const Sample *p, int stride, int w, int i, int down, int across, vec own)
{
	const Sample *rows[4];
	for (int k = 0; k < 16 / (w * (int) sizeof(Sample)); k++) {
		const int y = c->y + i + k + down;
		rows[k] = p + (i + k) * stride + (y < 0 || y >= c->all_h ? 0 : down * stride + across);
	}
	return wasm_v128_bitselect(NAME(join_rows)(rows, w), own, NAME(inside)(c->x + across, c->all_w, w));
}

INLINE vec
NAME(neighbours)(const NAME(Cleaning) *c, const Sample *p, int stride, int w, int i, int down, int across, vec own, int border)
{
	if (border)
		return NAME(neighbours_there)(c, p, stride, w, i, down, across, own);
	const Sample *rows[4];
#pragma clang loop unroll(full)
	for (int k = 0; k < 16 / (w * (int) sizeof(Sample)); k++)
		rows[k] = p + (i + k + down) * stride + across;
	return NAME(join_rows)(rows, w);
}

/* Which of the kinds of neighbours change something, and whether some can be beyond the border */
enum { NAME(ALONG) = 1, NAME(ACROSS) = 2, NAME(BORDER) = 4 };

INLINE void
NAME(clean_block)(Sample *out, const Sample *p, int stride, const NAME(Cleaning) *c, int w, int kinds)
{
	static const int8_t ways[8][2][2] = {
		{ { -1, 1 }, { -2, 2 } }, { { 0, 1 }, { -1, 2 } }, { { 0, 1 }, { 0, 2 } }, { { 0, 1 }, { 1, 2 } },
		{ { 1, 1 }, { 2, 2 } }, { { 1, 0 }, { 2, 1 } }, { { 1, 0 }, { 2, 0 } }, { { 1, 0 }, { 2, -1 } }
	};
	const int border = kinds & NAME(BORDER), limited = (kinds & NAME(ALONG)) && (kinds & NAME(ACROSS));
	const vec first = NAME(all)(c->first), second = NAME(all)(c->second);
	for (int i = 0; i < c->h; i += 16 / (w * (int) sizeof(Sample))) {
		const vec own = NAME(neighbours)(c, p, stride, w, i, 0, 0, SPLAT8(0), 0);
		vec most = own, least = own, sums[4];
		sums[0] = sums[1] = sums[2] = sums[3] = SPLAT8(0);
#pragma clang loop unroll(full)
		for (int k = 0; k < 6; k++) {
			/* Along the direction, and then in 45 degrees to it, one and two pixels away */
			const int turn = k >> 1, far = k & 1;
			if (!(kinds & (turn ? NAME(ACROSS) : NAME(ALONG))))
				continue;
			const int8_t *const way = ways[(c->direction + (turn == 1 ? 2 : turn == 2 ? 6 : 0)) & 7][far];
			vec *const sum = sums + (turn ? 2 : 0) + far;
			const vec a = NAME(neighbours)(c, p, stride, w, i, way[0], way[1], own, border);
			const vec b = NAME(neighbours)(c, p, stride, w, i, -way[0], -way[1], own, border);
			if (limited) {
				most = NAME(most)(most, NAME(most)(a, b));
				least = NAME(least)(least, NAME(least)(a, b));
			}
			*sum = NAME(add_weak)(*sum, a, own, turn ? second : first, turn ? c->second_shift : c->first_shift);
			*sum = NAME(add_weak)(*sum, b, own, turn ? second : first, turn ? c->second_shift : c->first_shift);
		}
		vec clean = NAME(add_sixteenth)(own, sums, c->odd);
		if (limited)
			clean = NAME(most)(NAME(least)(clean, most), least);
		NAME(split_rows)(out + i * stride, stride, w, clean);
	}
}

/* 8x8 pixels of luma, or of chroma with 4:4:4 */
STEP void NAME(clean_wide)(Sample *out, const Sample *p, int stride, const NAME(Cleaning) *c) { NAME(clean_block)(out, p, stride, c, 8, NAME(ALONG) | NAME(ACROSS)); }
STEP void NAME(clean_wide_along)(Sample *out, const Sample *p, int stride, const NAME(Cleaning) *c) { NAME(clean_block)(out, p, stride, c, 8, NAME(ALONG)); }
STEP void NAME(clean_wide_across)(Sample *out, const Sample *p, int stride, const NAME(Cleaning) *c) { NAME(clean_block)(out, p, stride, c, 8, NAME(ACROSS)); }
STEP void NAME(clean_wide_border)(Sample *out, const Sample *p, int stride, const NAME(Cleaning) *c) { NAME(clean_block)(out, p, stride, c, 8, NAME(ALONG) | NAME(ACROSS) | NAME(BORDER)); }
STEP void NAME(clean_narrow)(Sample *out, const Sample *p, int stride, const NAME(Cleaning) *c) { NAME(clean_block)(out, p, stride, c, 4, NAME(ALONG) | NAME(ACROSS)); }
STEP void NAME(clean_narrow_border)(Sample *out, const Sample *p, int stride, const NAME(Cleaning) *c) { NAME(clean_block)(out, p, stride, c, 4, NAME(ALONG) | NAME(ACROSS) | NAME(BORDER)); }

/* The direction in which 8x8 pixels change the least, and how clear it is */
STEP int
NAME(find_direction)(const Sample *p, int stride, int bits, int *clear)
{
	vec rows[8];
	for (int y = 0; y < 8; y++) {
		const vec row = NAME(eight)(p + y * stride);
		rows[y] = wasm_i16x8_sub(sizeof(Sample) == 1 ? row : wasm_u16x8_shr(row, bits - 8), SPLAT16(128));
	}
	return best_direction(rows, clear);
}

/* Rows of 8 pixels from unit `from` to `to`. out[] is where they start. */
static void
NAME(clean_rows)(const Decoder *d, uint8_t *const *out, int from, int to)
{
	static const uint8_t chroma_ways[8] = { 7, 0, 2, 4, 5, 6, 6, 6 };
	const Sequence *const q = d->sequence;
	const Frame *const f = d->frame;
	const int squares = (d->columns[0] + 15) >> 4, more = q->bits - 8;
	for (int plane = 0; plane < q->planes; plane++) {
		/* The last row ends before the pixels on the left of the next one. */
		const int half_h = plane ? q->half_h : 0, all = ((to - from) * 4 >> half_h) * d->stride[plane];
		memcpy(out[plane], NAME(place)(d, plane, 0, from >> half_h), all - BEFORE * (int) sizeof(Sample));
	}
	for (int y = from; y < to; y += 2)
		for (int x = 0; x < d->columns[0]; x += 2) {
			const int which = d->strengths[((y - d->top) >> 4) * squares + (x >> 4)];
			if (which < 0 || !d->busy[((y - d->top) >> 1) * d->busy_stride + (x >> 1)])
				continue;
			const int all_luma = f->luma_strength[which], all_chroma = q->planes > 1 ? f->chroma_strength[which] : 0;
			int clear = 0, direction = 0;
			if ((all_luma | all_chroma) >> 2)
				direction = NAME(find_direction)(NAME(place)(d, 0, x, y), d->stride[0] / (int) sizeof(Sample), q->bits, &clear);
			for (int plane = 0; plane < q->planes; plane++) {
				const int half_w = plane ? q->half_w : 0, half_h = plane ? q->half_h : 0, strength = plane ? all_chroma : all_luma;
				const int stride = d->stride[plane] / (int) sizeof(Sample), damping = f->damping + more - (plane > 0);
				int first = (strength >> 2) << more;
				const int second = (strength & 3) == 3 ? 4 << more : (strength & 3) << more;
				const int way = !first ? 0 : !plane || half_w == half_h ? direction : chroma_ways[direction];
				if (!plane) {
					const int size = clear >> 6 ? smaller(31 - __builtin_clz(clear >> 6), 12) : 0;
					first = clear ? (first * (4 + size) + 8) >> 4 : 0;
				}
				if (!(first | second))
					continue;
				const NAME(Cleaning) c = { .x = x * 4 >> half_w, .y = y * 4 >> half_h, .all_w = d->columns[0] * 4 >> half_w, .all_h = d->rows[0] * 4 >> half_h,
					.w = 8 >> half_w, .h = 8 >> half_h, .first = first, .second = second, .odd = first >> more & 1, .direction = way,
					.first_shift = first ? larger(damping - (31 - __builtin_clz(first)), 0) : 0, .second_shift = second ? larger(damping - (31 - __builtin_clz(second)), 0) : 0 };
				const Sample *const p = NAME(place)(d, plane, 0, y >> half_h) + c.x;
				Sample *const to_p = (Sample *) (out[plane] + ((y - from) * 4 >> half_h) * d->stride[plane]) + c.x;
				const int border = c.x < 2 || c.y < 2 || c.x + c.w + 2 > c.all_w || c.y + c.h + 2 > c.all_h;
				if (border)
					(half_w ? NAME(clean_narrow_border) : NAME(clean_wide_border))(to_p, p, stride, &c);
				else if (half_w)
					NAME(clean_narrow)(to_p, p, stride, &c);
				else
					(!first ? NAME(clean_wide_across) : !second ? NAME(clean_wide_along) : NAME(clean_wide))(to_p, p, stride, &c);
			}
		}
}
