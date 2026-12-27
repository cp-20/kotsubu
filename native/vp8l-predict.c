#include "vp8l-predict.h"
#include "simd.h"

/* What is predicted. The rest of these names are averages. */
enum { BLACK, LEFT, ABOVE, ABOVE_RIGHT, ABOVE_LEFT, LEFT_RIGHT_ABOVE, LEFT_CORNER, LEFT_ABOVE, CORNER_ABOVE,
	ABOVE_BOTH, ALL_FOUR, NEARER, GRADIENT, HALF_GRADIENT };

/* ---- One prediction, for four pixels ---- */

INLINE vec
difference(vec a, vec b)
{
	return wasm_v128_or(wasm_u8x16_sub_sat(a, b), wasm_u8x16_sub_sat(b, a));
}

INLINE vec
half(vec a)
{
	return wasm_v128_and(wasm_u16x8_shr(a, 1), SPLAT8(127));
}

/* `corner` is the pixel above left. */
INLINE vec
predicted(int mode, vec left, vec above, vec corner, vec right)
{
	switch (mode) {
	case LEFT: return left;
	case ABOVE: return above;
	case ABOVE_RIGHT: return right;
	case ABOVE_LEFT: return corner;
	case LEFT_RIGHT_ABOVE: return wasm_u8x16_avgr(wasm_u8x16_avgr(left, right), above);
	case LEFT_CORNER: return wasm_u8x16_avgr(left, corner);
	case LEFT_ABOVE: return wasm_u8x16_avgr(left, above);
	case CORNER_ABOVE: return wasm_u8x16_avgr(corner, above);
	case ABOVE_BOTH: return wasm_u8x16_avgr(above, right);
	case ALL_FOUR: return wasm_u8x16_avgr(wasm_u8x16_avgr(left, corner), wasm_u8x16_avgr(above, right));
	case NEARER: {
		/* The one which is nearer to left + above - corner, and above if both are */
		const vec a = wasm_u16x8_extadd_pairwise_u8x16(difference(above, corner));
		const vec b = wasm_u16x8_extadd_pairwise_u8x16(difference(left, corner));
		const vec d = wasm_i16x8_sub(a, b), sign = wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_shl(d, 16), d), 31);
		return wasm_v128_xor(above, wasm_v128_and(wasm_v128_xor(left, above), sign));
	}
	case GRADIENT:
		return wasm_u8x16_sub_sat(wasm_u8x16_add_sat(left, wasm_u8x16_sub_sat(above, corner)), wasm_u8x16_sub_sat(corner, above));
	case HALF_GRADIENT: {
		const vec a = wasm_u8x16_avgr(left, above);
		return wasm_u8x16_sub_sat(wasm_u8x16_add_sat(a, half(wasm_u8x16_sub_sat(a, corner))), half(wasm_u8x16_sub_sat(corner, a)));
	}
	default: return wasm_i32x4_const_splat(0x00ffffff);
	}
}

/* ---- Row by row ---- */

/* All functions get the row above the ones that they change. */
#define TWO_ROWS(above, stride, x, end) (stride <= 1 << 16 && x >= 1 && x <= 1 << 14 && end >= 0 && end <= 1 << 14 && \
	4 * x + 28 <= stride && 4 * end + 28 <= stride && object(above, 2 * stride))
/* A loop over pixels from x to end, where p goes along */
#define ALONG(x, end, step, p, start, ...) LOOP( \
	writes(x, p, ##__VA_ARGS__) \
	keeps(x >= entered(x) && (x == entered(x) || x < end + step) && x % step == 0 && together(p, start) && moved(p, start) == stride + 4 * x) \
	lessens(x < end ? end - x : 0) \
)

INLINE void
pixels(int mode, uint8_t *above, size_t stride, int x, int end)
PROMISE(
	needs(TWO_ROWS(above, stride, x, end))
	writes(whole(above))
)
{
	uint8_t *p = above + stride + 4 * (size_t) x;
	vec left = wasm_v128_load32_zero(p - 4), corner = wasm_v128_load32_zero(p - stride - 4), up = wasm_v128_load32_zero(p - stride);
	for (; x < end; x++, p += 4)
	ALONG(x, end, 1, p, above, left, corner, up, whole(above))
	{
		remember(p, above);
		const vec right = wasm_v128_load32_zero(p - stride + 4);
		left = wasm_i8x16_add(wasm_v128_load32_zero(p), predicted(mode, left, up, corner, right));
		wasm_v128_store32_lane(p, left, 0);
		corner = up;
		up = right;
	}
}

STEP void
some_pixels(int mode, uint8_t *above, size_t stride, int x, int end)
PROMISE(
	needs(TWO_ROWS(above, stride, x, end))
	writes(whole(above))
)
{
	pixels(mode, above, stride, x, end);
}

/* From here on, x and end are multiples of four. */

/* Each pixel is the sum of all differences up to it. */
INLINE void
add_left_pixels(uint8_t *above, size_t stride, int x, int end)
PROMISE(
	needs(TWO_ROWS(above, stride, x, end) && x % 4 == 0)
	writes(whole(above))
)
{
	const vec zero = wasm_i32x4_const_splat(0);
	uint8_t *p = above + stride + 4 * (size_t) x;
	vec left = wasm_v128_load32_splat(p - 4);
	for (; x < end; x += 4, p += 16)
	ALONG(x, end, 4, p, above, left, whole(above))
	{
		remember(p, above);
		vec v = wasm_v128_load(p);
		v = wasm_i8x16_add(v, wasm_i32x4_shuffle(zero, v, 3, 4, 5, 6));
		v = wasm_i8x16_add(v, wasm_i64x2_shuffle(zero, v, 1, 2));
		v = wasm_i8x16_add(v, left);
		wasm_v128_store(p, v);
		left = wasm_i32x4_shuffle(v, v, 3, 3, 3, 3);
	}
}

/* For the modes without the left pixel */
INLINE void
add_row_above(int mode, uint8_t *above, size_t stride, int x, int end)
PROMISE(
	needs(TWO_ROWS(above, stride, x, end) && x % 4 == 0)
	writes(whole(above))
)
{
	const vec none = wasm_i32x4_const_splat(0);
	for (uint8_t *p = above + stride + 4 * (size_t) x; x < end; x += 4, p += 16)
	ALONG(x, end, 4, p, above, whole(above))
	{
		remember(p, above);
		const uint8_t *const up = p - stride;
		wasm_v128_store(p, wasm_i8x16_add(wasm_v128_load(p),
			predicted(mode, none, wasm_v128_load(up), wasm_v128_load(up - 4), wasm_v128_load(up + 4))));
	}
}

/* A part of a row for one of the modes without a wave. x can be anywhere. */
STEP void
part_of_row(int mode, uint8_t *above, size_t stride, int x, int end)
PROMISE(
	needs(TWO_ROWS(above, stride, x, end) && 4 * x + 40 <= stride)
	writes(whole(above))
)
{
	const int whole = (x + 3) & ~3;
	if (x < whole)
		some_pixels(mode, above, stride, x, whole);
	x = whole;
	switch (mode) {
	case LEFT: add_left_pixels(above, stride, x, end); break;
	case ABOVE: add_row_above(ABOVE, above, stride, x, end); break;
	case ABOVE_RIGHT: add_row_above(ABOVE_RIGHT, above, stride, x, end); break;
	case ABOVE_LEFT: add_row_above(ABOVE_LEFT, above, stride, x, end); break;
	case LEFT_RIGHT_ABOVE: pixels(LEFT_RIGHT_ABOVE, above, stride, x, end); break;
	case CORNER_ABOVE: add_row_above(CORNER_ABOVE, above, stride, x, end); break;
	case ABOVE_BOTH: add_row_above(ABOVE_BOTH, above, stride, x, end); break;
	case ALL_FOUR: pixels(ALL_FOUR, above, stride, x, end); break;
	default: add_row_above(BLACK, above, stride, x, end);
	}
}

/* ---- Waves ---- */

/* Most pixels wait for the one on their left. So four or eight rows are computed
 * together, and each one is a pixel behind the one above it. Then a vector has a
 * pixel of each of four rows, and all neighbours are in the vectors of the last
 * two steps.
 *
 * Such a wave starts and ends with a slanted edge, but tiles have straight ones.
 * This tells for a block of four steps which rows take part. The other pixels stay
 * as they are: those on the left are done, and those on the right have to wait. */
enum { NOBODY, EVERYBODY, START, START_OF_ROW, AFTER_CORNER, END, TURNS };
#define ROWS_FROM_TO(a, b) { (a) <= 0 && (b) > 0 ? -1 : 0, (a) <= 1 && (b) > 1 ? -1 : 0, (a) <= 2 && (b) > 2 ? -1 : 0, (a) <= 3 && (b) > 3 ? -1 : 0 }
#define ALL_TURNS(first) { \
	[EVERYBODY] = { ROWS_FROM_TO(first, 4), ROWS_FROM_TO(first, 4), ROWS_FROM_TO(first, 4), ROWS_FROM_TO(first, 4) }, \
	[START] = { ROWS_FROM_TO(first, 1), ROWS_FROM_TO(first, 2), ROWS_FROM_TO(first, 3), ROWS_FROM_TO(first, 4) }, \
	/* The first pixels are done. */ \
	[START_OF_ROW] = { { 0 }, ROWS_FROM_TO(first, 1), ROWS_FROM_TO(first, 2), ROWS_FROM_TO(first, 3) }, \
	[AFTER_CORNER] = { { 0 }, { 0 }, { 0 }, ROWS_FROM_TO(first, 4) }, \
	[END] = { ROWS_FROM_TO(1, 4), ROWS_FROM_TO(2, 4), ROWS_FROM_TO(3, 4), { 0 } }, \
}
/* The first row of a picture has only the mode LEFT, and is done before. */
static const int32_t turns[2][TURNS][4][4] __attribute__((aligned(16))) = { ALL_TURNS(0), ALL_TURNS(1) };

INLINE void
transpose(vec v[4])
{
	const vec a = zip_low32(v[0], v[1]), b = zip_high32(v[0], v[1]), c = zip_low32(v[2], v[3]), d = zip_high32(v[2], v[3]);
	v[0] = low_halves(a, c);
	v[1] = high_halves(a, c);
	v[2] = low_halves(b, d);
	v[3] = high_halves(b, d);
}

/* A pixel of each of four rows, and each one is a pixel further to the left */
INLINE vec
slanted(const uint8_t *p, size_t next)
{
	return wasm_v128_load32_lane(p + 3 * next, wasm_v128_load32_lane(p + 2 * next,
		wasm_v128_load32_lane(p + next, wasm_v128_load32_zero(p), 1), 2), 3);
}

/* NEARER without any difference, as in most of a screenshot. If the left pixel or the one above is the same as the corner,
 * the prediction is the other one. Each pixel waits for the one before, and this way is much shorter. Returns 0,
 * and changes nothing, if a pixel has another corner. */
INLINE int
copy_steps(uint8_t *p, size_t next, vec *left, vec *corner, vec over[4])
{
	vec v[4], l = *left, c = *corner, others = wasm_i32x4_const_splat(-1);
	for (int i = 0; i < 4; i++) {
		const vec above = wasm_i32x4_shuffle(over[i], l, 3, 4, 5, 6);
		others = wasm_v128_and(others, wasm_v128_or(wasm_i32x4_eq(l, c), wasm_i32x4_eq(above, c)));
		l = v[i] = wasm_v128_xor(wasm_v128_xor(l, c), above);
		c = above;
	}
	if (!wasm_i32x4_all_true(others))
		return 0;
	over[0] = *left;
	over[1] = v[0];
	over[2] = v[1];
	over[3] = v[2];
	*left = l;
	*corner = c;
	transpose(v);
	wasm_v128_store(p, v[0]);
	wasm_v128_store(p + next, v[1]);
	wasm_v128_store(p + 2 * next, v[2]);
	wasm_v128_store(p + 3 * next, v[3]);
	return 1;
}

/* Four steps for four rows. The last lane of over[i] has the pixel above the first
 * row for the step i. It becomes the one for the rows below these. */
INLINE void
four_steps(int mode, uint8_t *p, size_t next, vec *left, vec *corner, vec over[4], const int32_t turn[4][4], int everybody)
PROMISE(
	needs(next >= 16 && next <= 1 << 16 && object(p, 3 * next + 16) && object(turn, 4 * sizeof(*turn)))
	needs(object(left, sizeof(*left)) && object(corner, sizeof(*corner)) && object(over, 4 * sizeof(*over)))
	writes(bytes(p, 3 * next + 16), *left, *corner, bytes(over, 4 * sizeof(*over)))
)
{
	vec v[4] = { wasm_v128_load(p), wasm_v128_load(p + next), wasm_v128_load(p + 2 * next), wasm_v128_load(p + 3 * next) };
	if (mode == NEARER && everybody && !wasm_v128_any_true(wasm_v128_or(wasm_v128_or(v[0], v[1]), wasm_v128_or(v[2], v[3]))) && copy_steps(p, next, left, corner, over))
		return;
	transpose(v);
	for (int i = 0; i < 4; i++) {
		const vec above = wasm_i32x4_shuffle(over[i], *left, 3, 4, 5, 6);
		over[i] = *left;
		*left = v[i] = wasm_i8x16_add(v[i], wasm_v128_and(predicted(mode, *left, above, *corner, above), wasm_v128_load(turn[i])));
		*corner = above;
	}
	transpose(v);
	wasm_v128_store(p, v[0]);
	wasm_v128_store(p + next, v[1]);
	wasm_v128_store(p + 2 * next, v[2]);
	wasm_v128_store(p + 3 * next, v[3]);
}

/* The tiles from x to end for four rows, or eight. The lower four of these are
 * another block of four steps behind. */
#define WAVE_RIGHT(above, stride, x, end, start, first, rows) (stride <= 1 << 16 && x >= 0 && x <= end && end <= 1 << 14 && \
	x % 4 == 0 && end % 4 == 0 && 4 * end + 32 <= stride && start >= START && start <= AFTER_CORNER && (start != START || x > 0) && \
	first >= 0 && first <= 1 && object(above, (1 + rows) * stride))
INLINE void
wave(int mode, uint8_t *above, size_t stride, int x, int end, int start, int first, int eight)
PROMISE(
	needs(eight >= 0 && eight <= 1 && WAVE_RIGHT(above, stride, x, end, start, first, (eight ? 8 : 4)))
	writes(whole(above))
)
{
	const size_t next = stride - 4;
	const vec zero = wasm_i32x4_const_splat(0);
	const int count = (end - x) >> 2, late = start != AFTER_CORNER;
	uint8_t *p = above + stride + 4 * (size_t) x;
	vec left = zero, corner = zero, left2 = zero, corner2 = zero;
	if (start == START) {
		left = slanted(p - 4, next);
		corner = slanted(p - 4 - stride, next);
	}
	for (int i = 0; i <= count + eight; i++, p += 16)
	LOOP(
		writes(i, p, left, corner, left2, corner2, whole(above))
		keeps(i >= 0 && i <= count + eight + 1 && together(p, above) && moved(p, above) == stride + 4 * x + 16 * i)
		lessens(count + eight + 1 - i)
	)
	{
		remember(p, above);
		/* If a corner was all of the upper rows, nothing is left there. */
#define TURN(i) ((i) < 0 || (i) > count || !count ? NOBODY : (i) == count ? END : (i) ? EVERYBODY : start)
		const uint8_t *const up = p - stride;
		vec over[4] = { wasm_v128_load32_splat(up), wasm_v128_load32_splat(up + 4),
			wasm_v128_load32_splat(up + 8), wasm_v128_load32_splat(up + 12) };
		four_steps(mode, p, next, &left, &corner, over, turns[first][TURN(i)], !first && TURN(i) == EVERYBODY);
		if (eight) {
			const int k = late ? TURN(i - 1) : i > count ? END : i ? EVERYBODY : start;
			four_steps(mode, p + 4 * next, next, &left2, &corner2, over, turns[0][k], k == EVERYBODY);
		}
#undef TURN
	}
}

#define WAVE(name, mode, eight) \
	STEP void \
	name(uint8_t *above, size_t stride, int x, int end, int start, int first) \
	{ \
		wave(mode, above, stride, x, end, start, first, eight); \
	}
WAVE(left_corner_wave, LEFT_CORNER, 0)
WAVE(left_above_wave, LEFT_ABOVE, 0)
WAVE(gradient_wave, GRADIENT, 0)
/* These two have long chains of operations, so the processor has time for two. */
WAVE(nearer_wave, NEARER, 0)
WAVE(half_gradient_wave, HALF_GRADIENT, 0)
WAVE(nearer_waves, NEARER, 1)
WAVE(half_gradient_waves, HALF_GRADIENT, 1)
#undef WAVE

STEP void
start_wave(int mode, uint8_t *above, size_t stride, int x, int end, int start, int first)
PROMISE(
	needs(WAVE_RIGHT(above, stride, x, end, start, first, 4))
	writes(whole(above))
)
{
	switch (mode) {
	case LEFT_CORNER: left_corner_wave(above, stride, x, end, start, first); break;
	case LEFT_ABOVE: left_above_wave(above, stride, x, end, start, first); break;
	case NEARER: nearer_wave(above, stride, x, end, start, first); break;
	case GRADIENT: gradient_wave(above, stride, x, end, start, first); break;
	default: half_gradient_wave(above, stride, x, end, start, first);
	}
}

/* ---- Tiles ---- */

/* Sets of modes */
enum {
	WAVES = 1 << LEFT_CORNER | 1 << LEFT_ABOVE | 1 << NEARER | 1 << GRADIENT | 1 << HALF_GRADIENT,
	NEED_RIGHT = 1 << ABOVE_RIGHT | 1 << LEFT_RIGHT_ABOVE | 1 << ABOVE_BOTH | 1 << ALL_FOUR,
};

INLINE void
copy_pixel(uint8_t *to, const uint8_t *from)
{
	wasm_v128_store32_lane(to, wasm_v128_load32_zero(from), 0);
}

/* A line of tiles, or eight rows of it. A run of tiles with the same mode is
 * complete before the next one starts. But for some modes, each row also needs a
 * pixel above it from the next tile. So these compute the corner of that tile, too:
 * a pixel of the last row but one, two of the row above that, and so on. */
STEP void
undo_tiles(uint8_t *above, size_t stride, int w, int rows, int first, const uint8_t *modes, int shift)
PROMISE(
	needs(ROW_SIZE(w, stride) && (rows == 4 || rows == 8) && object(above, (1 + rows) * stride) && first >= 0 && first <= 1)
	needs(shift >= (rows == 4 ? 2 : 3) && shift <= 9 && object(modes, ((w - 1) >> shift) + 1))
	writes(whole(above))
)
{
	const int all = (w + 3) & ~3;
#define EACH_LINE(i) LOOP(writes(i, whole(above)) keeps(i >= 0 && i <= rows) lessens(rows - i))
	/* The first pixels are predicted from those above. They are also what is above
	 * right of the last pixels, one row higher. */
	if (first)
		wasm_v128_store32_lane(above, wasm_i32x4_const_splat(0x00ffffff), 0);
	for (int i = 0; i < rows; i++)
	EACH_LINE(i)
	{
		uint8_t *const up = above + start_of_row(i, stride), *const p = up + stride;
		wasm_v128_store32_lane(p, wasm_i8x16_add(wasm_v128_load32_zero(p), wasm_v128_load32_zero(up)), 0);
	}
	if (first)
		part_of_row(LEFT, above, stride, 1, all);
	for (int i = 0; i < rows; i++)
	EACH_LINE(i)
	{
		uint8_t *const up = above + start_of_row(i, stride);
		copy_pixel(up + 4 * (size_t) w, up + stride);
	}
	for (int x = 0, end, corner = 0; x < all; x = end)
	LOOP(
		writes(x, end, corner, whole(above))
		keeps(x >= 0 && x <= all && x % 4 == 0 && (x == all || (x & ((1 << shift) - 1)) == 0) && corner >= 0 && corner <= 1)
		lessens(all - x)
	)
	{
		const int mode = modes[x >> shift] & 15;
		for (end = x + (1 << shift); end < all && (modes[end >> shift] & 15) == mode;)
		LOOP(
			writes(end)
			keeps(end > x && end < all + (1 << shift) && (end & ((1 << shift) - 1)) == 0)
			lessens(all + (1 << shift) - end)
		)
			end += 1 << shift;
		if (end > all)
			end = all;
		if (WAVES >> mode & 1) {
			const int start = !x ? START_OF_ROW : corner ? AFTER_CORNER : START, later = corner && rows > 4 ? x + 4 : x;
			if (rows == 4)
				start_wave(mode, above, stride, x, end, start, first);
			else if (mode == NEARER)
				nearer_waves(above, stride, later, end, start, first);
			else if (mode == HALF_GRADIENT)
				half_gradient_waves(above, stride, later, end, start, first);
			else {
				start_wave(mode, above, stride, later, end, start, first);
				start_wave(mode, above + 4 * stride, stride, x, end, start, 0);
			}
			corner = 0;
			continue;
		}
		const int need_right = NEED_RIGHT >> mode & 1;
		for (int i = first; i < rows; i++)
		EACH_LINE(i)
		{
			uint8_t *const up = above + start_of_row(i, stride);
			const int done = rows - 1 - i;
			/* The row above this could have changed it. */
			if (need_right && end == all)
				copy_pixel(up + 4 * (size_t) w, up + stride);
			part_of_row(mode, up, stride, !x ? 1 : corner ? x + done : x, end);
			if (need_right && end < all)
				some_pixels(modes[end >> shift] & 15, up, stride, end, end + done < w ? end + done : w);
		}
		corner = need_right;
	}
#undef EACH_LINE
}

void
undo_predictions(uint8_t *above, size_t stride, int w, int y, int count, const uint8_t *modes, int across, int shift)
{
	const int line = y >> shift, lines = TILE_LINES(y, count, shift);
	const uint8_t *const now = modes + line_start(line, lines, across);
	if (shift > 2)
		undo_tiles(above, stride, w, 8, !y, now, shift);
	else {
		undo_tiles(above, stride, w, 4, !y, now, shift);
		if (count > 4)
			undo_tiles(above + 4 * stride, stride, w, 4, 0, modes + line_start(line + 1, lines, across), shift);
	}
}
