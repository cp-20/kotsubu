/* The coding of a block up to its levels: choose modes, predict, quantize, and
 * leave the pixels that decoders get */
#pragma once
#include "encoder-angles.h"
#include "encoder-careful.h"
#include "encoder-palette.h"
#include "encoder-plan.h"
#include "encoder-tries.h"

typedef struct {
	uint8_t pixels[PLANES][PLANE_BYTES] __attribute__((aligned(16)));
	const Quantizer (*quantizers)[SIZES]; /* for the brightness and the colors */
	Plan plan;
	int halved;                  /* one color for 2 x 2 pixels */
	/* The brightness of the current block after coding it, as waves */
	vec seen[32];
	int16_t levels[PLANES][256] __attribute__((aligned(16)));
	Palette palettes[2];         /* of the brightness and the colors of the current block */
} Scene;

INLINE void
find_planes(Scene *s, int x, int y, uint8_t *at[PLANES])
{
	at[LUMA] = s->pixels[LUMA] + CORNER + y * PITCH + x;
	x >>= s->halved, y >>= s->halved;
	for (int k = BLUE; k < PLANES; k++)
		at[k] = s->pixels[k] + CORNER + y * PITCH + x;
}

typedef struct {
	int log;                     /* log2 of the side */
	int split;                   /* into transforms of 4 x 4 pixels: only the brightness (1) or everything (2) */
	int has_above, has_left;     /* pixels in the picture */
	int mode, color_mode;
	int angle;                   /* for a slanted mode, or 0 */
	int steps, color_steps;      /* how far these modes are turned */
	Around around;               /* the brightness, for that */
	int factors[2];              /* of the brightness, for both colors */
	/* In a later frame, a block of 16 x 16 pixels can have a transform for each quarter, or four of 4 x 4. Then these are for the
	 * brightness: whether it is so, for which quarters, and the ends of four transforms for each of them. */
	int parted;
	uint8_t quartered[4];
	int ends[PLANES][MOST_PARTS]; /* for each transform, one more than the number of the last wave, or 0 */
	uint8_t transforms[MOST_PARTS]; /* of the brightness, enum Transform */
	const Palette *palettes[2];  /* for flat modes, or NULL */
	const LargePalette *large;   /* the first one, for 16 x 16 pixels */
} Block;

INLINE void
copy_block(uint8_t *to, const uint8_t *from, int n)
{
	for (int y = 0; y < n; y++) {
		if (n == 4)
			memcpy(to + y * PITCH, from + y * PITCH, 4);
		else if (n == 8)
			memcpy(to + y * PITCH, from + y * PITCH, 8);
		else
			for (int x = 0; x < n; x += 16)
				wasm_v128_store(to + y * PITCH + x, wasm_v128_load(from + y * PITCH + x));
	}
}

/* Levels that would need more than 16 bits in a decoder get smaller: first those which do so alone, and then all of them until
 * no sum does. */
STEP int
code_carefully(const Quantizer *q, const int16_t *order, int log, int16_t *levels, vec *values, int end, uint8_t *at)
{
	const int side = log < 4 ? 1 << log : 16;
	for (int i = 0; i < side * side; i++) {
		const int most = 32767 * (1 + q->halved) / ((const int16_t *) q->step)[i];
		levels[i] = levels[i] > most ? most : levels[i] < -most ? -most : levels[i];
	}
	for (int i = 0; i < side * side / 8; i++)
		values[i] = values_of(wasm_v128_load(levels + 8 * i), q->step[i], q->halved);
	while (end && !careful_inverse((const int16_t *) values, log, at, PITCH)) {
		end = 0;
		for (int i = 0; i < side * side; i++) {
			levels[i] = levels[i] * 3 / 4;
			if (levels[i] && order[i] > end)
				end = order[i];
		}
		for (int i = 0; i < side * side / 8; i++)
			values[i] = values_of(wasm_v128_load(levels + 8 * i), q->step[i], q->halved);
	}
	return end;
}

INLINE const int16_t *
order_of(int log)
{
	return log == 2 ? order4 : log == 3 ? order8 : log == 4 ? order16 : order32;
}

/* The end of the levels of a block with sides of 2^log, as quantize() returns it */
INLINE int
quantize_block(const vec *waves, const Quantizer *q, int log, int16_t *levels, vec *values)
{
	return log == 2 ? quantize4(waves, q, order4, levels, values) : log == 3 ? quantize8(waves, q, order8, levels, values) :
		log == 4 ? quantize16(waves, q, levels, values) : quantize32(waves, q, levels, values);
}

/* Quantize the waves of a difference, and add what is left of them to the
 * prediction. Returns the end of the levels. */
INLINE int
code_waves(const Quantizer *q, const vec *waves, int log, int16_t *levels, vec *values, uint8_t *at)
{
	const int end = quantize_block(waves, q, log, levels, values);
	if (__builtin_expect(end < 0, 0))
		return code_carefully(q, order_of(log), log, levels, values, -end, at);
	if (end == 1)
		inverse_flat(wasm_i16x8_extract_lane(values[0], 0), at, log);
	else if (end)
		inverse(values, at, log, end);
	return end;
}

/* Code `waves`, which a prediction left of `source`. The block already has this prediction. */
INLINE void
code_rest(Scene *s, Block *b, uint8_t *at, const vec *source, const vec *waves, int log)
{
	const int count = log == 3 ? 8 : 32;
	vec values[32];
	b->ends[LUMA][0] = code_waves(&s->quantizers[0][log - 2], waves, log, s->levels[LUMA], values, at);
	if (b->ends[LUMA][0]) {
		for (int i = 0; i < count; i++)
			s->seen[i] = wasm_i16x8_add_sat(values[i], wasm_i16x8_sub(source[i], waves[i]));
	}
	else {
		for (int i = 0; i < count; i++)
			s->seen[i] = wasm_i16x8_sub(source[i], waves[i]);
	}
}

/* Predict a block from one side or from the mean, and get the waves of what that leaves. */
INLINE void
predict_straight(uint8_t *at, const vec *source, const Edges *e, const Straight *m, int log, vec *waves)
{
	const int side = log < 4 ? 1 << log : 16, wide = side / 8, count = side * wide;
	/* The waves of the difference: other ones are only in the first row or
	 * column. */
	for (int i = 0; i < count; i++)
		waves[i] = source[i];
	if (m->mode == FROM_LEFT) {
		for (int k = 0; k < wide; k++)
			waves[k] = wasm_i16x8_sub(waves[k], m->left[k]);
	}
	else if (m->mode == FROM_ABOVE) {
#define FIRST_LANE(k, i) wasm_i16x8_sub(waves[(8 * k + i) * wide], \
	wasm_v128_and(wasm_i8x16_shuffle(m->above[k], m->above[k], 2 * i, 2 * i + 1, 2 * i + 2 & 15, 2 * i + 3 & 15, 2 * i + 4 & 15, \
		2 * i + 5 & 15, 2 * i + 6 & 15, 2 * i + 7 & 15, 2 * i + 8 & 15, 2 * i + 9 & 15, 2 * i + 10 & 15, 2 * i + 11 & 15, \
		2 * i + 12 & 15, 2 * i + 13 & 15, 2 * i + 14 & 15, 2 * i + 15 & 15), SPLAT_FIRST))
#define SPLAT_FIRST KEPT16(-1, 0, 0, 0, 0, 0, 0, 0)
#define EIGHT(k) \
		waves[(8 * k + 0) * wide] = FIRST_LANE(k, 0), waves[(8 * k + 1) * wide] = FIRST_LANE(k, 1), \
		waves[(8 * k + 2) * wide] = FIRST_LANE(k, 2), waves[(8 * k + 3) * wide] = FIRST_LANE(k, 3), \
		waves[(8 * k + 4) * wide] = FIRST_LANE(k, 4), waves[(8 * k + 5) * wide] = FIRST_LANE(k, 5), \
		waves[(8 * k + 6) * wide] = FIRST_LANE(k, 6), waves[(8 * k + 7) * wide] = FIRST_LANE(k, 7)
		EIGHT(0);
		if (wide == 2)
			EIGHT(1);
#undef EIGHT
#undef SPLAT_FIRST
#undef FIRST_LANE
	}
	else
		waves[0] = wasm_i16x8_sub(waves[0], m->first);

	fill_mode(at, 1 << log, e, m->mode, m->flat);
}

/* ---- Ground ----
 *
 * A picture is often seen on a page that has the same color as its ground. Then the eye sees the edge of the picture if its ground is only a little
 * darker or brighter. So blocks with a single color have exactly that again, also where the blocks around them don't: then they get one wave. For
 * white and black, it can be larger, because values above white become white. Without that, an error would go on from block to block up to the edge. */

INLINE int
is_filled(const uint8_t *at, int n, int value)
{
	vec differs = wasm_i8x16_const_splat(0);
	for (int y = 0; y < n; y++, at += PITCH)
		for (int x = 0; x < n; x += 16) {
			const vec row = n == 4 ? wasm_v128_load32_splat(at) : n == 8 ? wasm_v128_load64_splat(at) : wasm_v128_load(at + x);
			differs = wasm_v128_or(differs, wasm_v128_xor(row, bytes_of(value)));
		}
	return !wasm_v128_any_true(differs);
}

/* Which prediction makes all pixels of a block these values, for as many planes: a mode, or -1 */
INLINE int
mode_for_ground(const Edges *e, const int *flat, int planes, int n, const int *values, int has_above, int has_left)
{
	int is_flat = 1;
	vec above = wasm_i8x16_const_splat(0), left = above;
	for (int k = 0; k < planes; k++) {
		const int last = n > 16;
		is_flat &= flat[k] == values[k];
		const vec x = bytes_of(values[k]), known = n < 8 ? KEPT8(-1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0) : n < 16 ? wasm_i64x2_const(-1, 0) : wasm_i64x2_const_splat(-1);
		above = wasm_v128_or(above, wasm_v128_and(known, wasm_v128_or(wasm_v128_xor(e[k].above[0], x), wasm_v128_xor(e[k].above[last], x))));
		left = wasm_v128_or(left, wasm_v128_and(known, wasm_v128_or(wasm_v128_xor(e[k].left[0], x), wasm_v128_xor(e[k].left[last], x))));
	}
	return is_flat ? FLAT : has_above && !wasm_v128_any_true(above) ? FROM_ABOVE : has_left && !wasm_v128_any_true(left) ? FROM_LEFT : -1;
}

/* The level of the first wave that makes all pixels `value` if they are `flat` before, or MOST_COST if there is none */
STEP int
level_for_ground(const Quantizer *q, uint8_t *at, int log, int flat, int value)
{
	const int sign = value < flat ? -1 : 1, step = wasm_i16x8_extract_lane(q->step[0], 0), need = abs(value - flat) << (log == 5 ? 7 : 3 + log);
	for (int level = (need << q->halved) / step, turn = 0; turn < 3; turn++, level++) {
		const int wave = level * step >> q->halved;
		if (wave > 32767)
			break;
		fill_flat(at, 1 << log, flat);
		inverse_flat(sign * wave, at, log);
		if (*at == value)
			return sign * level;
	}
	return MOST_COST;
}

/* Code one plane or both colors of a block, if each of them has one value and can get that again. Otherwise the block doesn't change. */
STEP int
fill_ground(Scene *s, Block *b, uint8_t *const at[PLANES], int first, int count)
{
	const int colors = first > LUMA, log = b->log - (colors ? s->halved : 0), n = 1 << log;
	Edges e[2];
	int flat[2], levels[2] = { 0 }, values[2];
	for (int k = 0; k < count; k++) {
		values[k] = *at[first + k];
		if (!is_filled(at[first + k], n, values[k]))
			return 0;
		load_edges(&e[k], at[first + k], n, b->has_above, b->has_left);
		flat[k] = flat_value(&e[k], n, b->has_above, b->has_left);
	}
	const int mode = mode_for_ground(e, flat, count, n, values, b->has_above, b->has_left);
	int possible = 1;
	for (int k = 0; k < count && mode < 0; k++) {
		levels[k] = level_for_ground(&s->quantizers[colors][log - 2], at[first + k], log, flat[k], values[k]);
		possible &= levels[k] != MOST_COST;
	}
	for (int k = 0; k < count; k++) {
		fill_flat(at[first + k], n, values[k]);
		if (!possible)
			continue;
		memset(s->levels[first + k], 0, sizeof(s->levels[first + k]));
		s->levels[first + k][0] = levels[k];
		b->ends[first + k][0] = levels[k] != 0;
	}
	*(colors ? &b->color_mode : &b->mode) = mode < 0 ? FLAT : mode;
	return possible;
}

/* Code a block if it has only one color. Returns how many planes are finished, with the brightness as the first one. */
STEP int
code_ground(Scene *s, Block *b, uint8_t *const at[PLANES], int planes)
{
	if (!fill_ground(s, b, at, LUMA, 1))
		return 0;
	memset(s->seen, 0, sizeof(s->seen));
	return planes > 1 && fill_ground(s, b, at, BLUE, 2) ? PLANES : 1;
}

/* The brightness of a block with one transform. `source` are its waves. */
INLINE void
code_whole(Scene *s, Block *b, uint8_t *at, const vec *source, int log)
{
	const int n = 1 << log;
	const Quantizer *const q = &s->quantizers[0][log - 2];
	Edges e;
	Straight m;
	vec waves[32];
	load_edges(&e, at, n, b->has_above, b->has_left);
	find_straight(&m, &e, source, log, q->cost, b->has_above, b->has_left);
	if (s->plan.search->thorough && b->has_above && b->has_left && is_smooth_better(&m, &e, source, log, q->cost, waves)) {
		m.mode = SMOOTH;
		fill_from_both(at, log, SMOOTH, &e, 0);
	}
	else
		predict_straight(at, source, &e, &m, log, waves);
	b->mode = m.mode;
	code_rest(s, b, at, source, waves, log);
}

/* A block into which lines go on */
STEP void
code_slanted(Scene *s, Block *b, uint8_t *at, const vec *source, int log)
{
	const int count = log == 3 ? 8 : 32;
	vec waves[32];
	fill_slanted(at, at, 1 << log, b->angle, &b->around);
	forward(at, waves, log);
	for (int i = 0; i < count; i++)
		waves[i] = wasm_i16x8_sub(source[i], waves[i]);
	find_direction(b->angle, &b->mode, &b->steps);
	code_rest(s, b, at, source, waves, log);
}

STEP void
code_whole8(Scene *s, Block *b, uint8_t *at, const vec *source)
{
	code_whole(s, b, at, source, 3);
}

STEP void
code_whole16(Scene *s, Block *b, uint8_t *at, const vec *source)
{
	code_whole(s, b, at, source, 4);
}

STEP void
code_whole32(Scene *s, Block *b, uint8_t *at, const vec *source)
{
	code_whole(s, b, at, source, 5);
}

/* 4 waves from 4 pixels, as 32-bit numbers */
INLINE vec
four_waves(vec x)
{
	x = wasm_u16x8_extend_low_u8x16(x);
	const vec sum = wasm_i32x4_add(
		wasm_i32x4_dot_i16x8(wasm_i32x4_shuffle(x, x, 0, 0, 0, 0), KEPT16(8192, 8192, 10703, 4433, 8192, -8192, 4433, -10703)),
		wasm_i32x4_dot_i16x8(wasm_i32x4_shuffle(x, x, 1, 1, 1, 1), KEPT16(8192, 8192, -4433, -10703, -8192, 8192, 10703, -4433)));
	return wasm_i32x4_shr(wasm_i32x4_add(sum, SPLAT32(512)), 10);
}

/* The brightness of 8 x 8 pixels with four transforms */
STEP void
code_split(Scene *s, Block *b, uint8_t *corner, const vec *source)
{
	const Quantizer *const q = &s->quantizers[0][0];
	const vec zero = wasm_i16x8_const_splat(0);
	Edges e;
	load_edges(&e, corner, 8, b->has_above, b->has_left);
	int unused;
	const enum Mode mode = mode_of_split(&e, corner, source, q->cost + 2, &unused);
	b->mode = mode;
	if (b->angle)
		find_direction(b->angle, &b->mode, &b->steps);
#pragma clang loop unroll(disable)
	for (int i = 0; i < 4; i++) {
		uint8_t *const at = corner + (i & 1) * 4 + (i >> 1) * 4 * PITCH;
		const int has_above = i > 1 || b->has_above, has_left = (i & 1) || b->has_left;
		if (b->angle) {
			const Around around = quarter_of(&b->around, at, i);
			vec values[2], waves[2];
			fill_slanted(at, at, 4, b->angle, &around);
			forward(at, waves, 2);
			waves[0] = wasm_i16x8_sub(source[2 * i], waves[0]);
			waves[1] = wasm_i16x8_sub(source[2 * i + 1], waves[1]);
			b->ends[LUMA][i] = code_waves(q, waves, 2, s->levels[LUMA] + 16 * i, values, at);
			continue;
		}
		load_edges(&e, at, 4, has_above, has_left);
		const int flat = mode == FLAT ? flat_value(&e, 4, has_above, has_left) : 0;
		vec waves[2] = { source[2 * i], source[2 * i + 1] }, values[2];
		if (mode == FROM_ABOVE) {
			const vec x = wasm_v128_and(four_waves(e.above[0]), wasm_i32x4_const_splat(0xffff));
			waves[0] = wasm_i16x8_sub(waves[0], zip_low32(x, zero));
			waves[1] = wasm_i16x8_sub(waves[1], zip_high32(x, zero));
		}
		else if (mode == FROM_LEFT)
			waves[0] = wasm_i16x8_sub(waves[0], wasm_i16x8_narrow_i32x4(four_waves(e.left[0]), zero));
		else
			waves[0] = wasm_i16x8_sub(waves[0], wasm_i16x8_replace_lane(zero, 0, 32 * flat));
		fill_mode(at, 4, &e, mode, flat);
		b->ends[LUMA][i] = code_waves(q, waves, 2, s->levels[LUMA] + 16 * i, values, at);
	}
}

INLINE int
nearest_factor(float x)
{
	const int i = (int) __builtin_rintf(x);
	return i < -16 ? -16 : i > 16 ? 16 : i;
}

/* Colors that follow the brightness: whether they cost less than `cost`. Then
 * the factors are in the block, the predictions at `at`, and the waves of the
 * differences in `others`. */
STEP int
follow_luma(Scene *s, Block *b, uint8_t *const at[PLANES], const vec waves[2][32], vec others[2][32], const int flat[2], int cost)
{
	const int log = b->log - s->halved, n = 1 << log, count = log == 2 ? 2 : log == 3 ? 8 : 32;
	const vec zero = wasm_i16x8_const_splat(0), *const factors = s->quantizers[1][log - 2].cost;
	vec *const seen = s->seen;
	if (s->halved) {
		uint8_t means[16 * PITCH];
		for (int y = n - 1; y >= 0; y--) {
			const uint8_t *const p = at[LUMA] + 2 * y * PITCH;
			for (int x = 0; x < n; x += 8) {
				const vec sum = wasm_i16x8_add(wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_load(p + 2 * x)), wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_load(p + 2 * x + PITCH)));
				const vec mean = wasm_u16x8_shr(wasm_i16x8_add(sum, SPLAT16(2)), 2);
				store_low(means + y * PITCH + x, wasm_u8x16_narrow_i16x8(mean, mean));
			}
		}
		forward(means, seen, log);
	}
	else if (b->split)
		forward8(at[LUMA], seen);
	seen[0] = wasm_v128_and(seen[0], WITHOUT_FIRST);
	/* The factors with the least squared error */
	vec square = zero, sums[2] = { zero, zero };
	for (int i = 0; i < count; i += 8) {
		for (int j = i; j < i + (count < 8 ? count : 8); j++) {
			square = wasm_i32x4_add(square, wasm_i32x4_dot_i16x8(seen[j], seen[j]));
			sums[0] = wasm_i32x4_add(sums[0], wasm_i32x4_dot_i16x8(seen[j], waves[0][j]));
			sums[1] = wasm_i32x4_add(sums[1], wasm_i32x4_dot_i16x8(seen[j], waves[1][j]));
		}
	}
	const float scale = 8.0f / (float) (total(square) + 1);
	b->factors[0] = nearest_factor(scale * (float) total(sums[0]));
	b->factors[1] = nearest_factor(scale * (float) total(sums[1]));
	if (!b->factors[0] && !b->factors[1])
		return 0;
	int other = COST_OF_FACTORS;
	for (int k = 0; k < 2; k++) {
		const vec factor = wasm_i16x8_splat(at_most(b->factors[k] * 2048, 32767));
		for (int i = 0; i < count; i += 8) {
			for (int j = i; j < i + (count < 8 ? count : 8); j++) {
				const vec half = times(seen[j], factor);
				others[k][j] = wasm_i16x8_sub_sat(waves[k][j], wasm_i16x8_add_sat(half, half));
			}
		}
		other += cost_of(others[k], count, factors);
	}
	return other < cost && (s->halved ? fill_from_more_luma : fill_from_luma)(at, n, flat, b->factors);
}

/* Both colors of a block in the mode of its brightness */
typedef struct {
	uint8_t guesses[2][16 * PITCH];
	int16_t levels[2][64];
	vec values[2][8];
	int ends[2];
	enum Transform transform;
	int mode;
} SameMode;

/* The waves of what a prediction leaves of 4 x 4 or 8 x 8 pixels, with sines */
STEP void
sines_of_rest(const uint8_t *at, const uint8_t *guess, vec *out, int log, enum Transform transform)
{
	vec rows[8], both[8];
#pragma clang loop unroll(full)
	for (int i = 0; i < 8; i++)
		rows[i] = wasm_i16x8_sub(load_low16(at + i * PITCH), load_low16(guess + i * PITCH));
	if (log == 3)
		waves_with_sines8(rows, out, transform);
	else {
		waves_with_sines4(rows, both, transform);
		out[0] = both[0], out[1] = both[1];
	}
}

/* Lines that go on into a block often do so in its colors, too. So these can have the mode of the brightness. Decoders expect sines for
 * nearly all modes. The others aren't tried, and blocks of 16 x 16 colors only if nothing is left. Returns the cost, or `cost` if this
 * one isn't less. */
STEP int
try_same_mode(Scene *s, const Block *b, int mode, int angle, uint8_t *const at[PLANES], int x, int y, const vec waves[2][32], int cost, SameMode *m)
{
	const int log = b->log - s->halved, n = 1 << log, count = log == 2 ? 2 : log == 3 ? 8 : 32;
	const Quantizer *const q = &s->quantizers[OF_COLORS][log - 2];
	m->transform = transform_of_colors(mode);
	m->mode = mode;
	int own = COST_OF_SAME_MODE;
	if (m->transform == COSINES)
		return cost;
	for (int k = 0; k < 2; k++) {
		vec rest[32];
		uint8_t *const guess = m->guesses[k];
		if (angle) {
			const Around around = around_color(&s->plan, &b->around, at[BLUE + k], BLUE + k, x, y, s->halved);
			fill_slanted(guess, at[BLUE + k], n, angle, &around);
		}
		else {
			Edges e;
			load_edges(&e, at[BLUE + k], n, b->has_above, b->has_left);
			if (mode >= SMOOTH)
				fill_from_both(guess, log, mode, &e, x || y ? at[BLUE + k][-PITCH - 1] : s->plan.corner[BLUE + k]);
			else
				fill_mode(guess, n, &e, mode, 0);
		}
		if (log > 3) {
			forward16(guess, rest);
			for (int i = 0; i < 32; i++)
				rest[i] = wasm_i16x8_sub(waves[k][i], rest[i]);
		}
		else
			sines_of_rest(at[BLUE + k], guess, rest, log, m->transform);
		own += cost_with_first(rest, count, q->cost);
		if (own >= cost)
			return cost;
		if (log > 3) {
			vec values[32];
			m->ends[k] = 0;
			if (quantize16(rest, q, s->levels[BLUE + k], values))
				return cost;
		}
		else
			m->ends[k] = quantize_block(rest, q, log, m->levels[k], m->values[k]);
		if (m->ends[k] < 0)
			return cost;
	}
	return own;
}

STEP void
use_same_mode(Scene *s, Block *b, uint8_t *const at[PLANES], const SameMode *m)
{
	const int log = b->log - s->halved;
	for (int k = 0; k < 2; k++) {
		uint8_t *const to = at[BLUE + k];
		const int end = b->ends[BLUE + k][0] = m->ends[k];
		copy_block(to, m->guesses[k], 1 << log);
		if (!end)
			continue;
		memcpy(s->levels[BLUE + k], m->levels[k], sizeof(m->levels[k]));
		if (log == 3)
			inverse_other8(m->values[k], to, m->transform);
		else {
			vec first, last;
			rest_of_others4(m->values[k], &first, &last, m->transform);
			add_rows4(to, first, last);
		}
	}
	b->color_mode = m->mode;
	b->color_steps = m->mode == b->mode ? b->steps : 0;
}

/* Both colors of a block at x, y of the superblock, after its brightness */
STEP void
code_colors(Scene *s, Block *b, uint8_t *const at[PLANES], int x, int y)
{
	const int log = b->log - s->halved, n = 1 << log, count = log == 2 ? 2 : log == 3 ? 8 : 32;
	const Quantizer *const q = &s->quantizers[1][log - 2];
	int flat[2], cost = 0;
	vec waves[2][32], others[2][32];
	for (int k = 0; k < 2; k++) {
		forward(at[BLUE + k], waves[k], log);
		cost += cost_of(waves[k], count, q->cost);
	}
	SameMode ways[2], *best = &ways[0];
	int same = 0;
	if (b->mode != FLAT && log < 5 && cost > s->plan.search->least_colors) {
		const int own = try_same_mode(s, b, b->mode, b->angle, at, x, y, waves, cost, best);
		same = own < cost;
		cost = own;
	}
	/* The modes from both sides */
	for (int mode = SMOOTH; s->plan.search->thorough && mode <= NEAREST && b->has_above && b->has_left && log < 5 && cost > s->plan.search->least_colors; mode += NEAREST - SMOOTH) {
		SameMode *const next = &ways[best == ways];
		const int own = mode == b->mode ? cost : try_same_mode(s, b, mode, 0, at, x, y, waves, cost, next);
		if (own < cost) {
			same = 1;
			cost = own;
			best = next;
		}
	}
	for (int k = 0; k < 2; k++) {
		flat[k] = flat_color(at[BLUE + k], n, b->has_above, b->has_left);
		waves[k][0] = wasm_i16x8_sub(waves[k][0], wasm_i16x8_replace_lane(wasm_i16x8_const_splat(0), 0, flat[k] << (log == 5 ? 7 : 3 + log)));
	}
	Palette *const palette = &s->palettes[1];
	if (log == 3 && !s->halved && cost > COST_OF_PALETTE && is_palette_likely(&s->plan, ++s->plan.misses_of_pairs)) {
		find_pairs(palette, at[BLUE], at[RED]);
		if (palette->count > 1 && palette->cost < cost) {
			s->plan.misses_of_pairs = 0;
			b->palettes[1] = palette;
			cost = palette->cost;
			same = 0;
		}
	}
	const int follow = cost > COST_OF_FACTORS && follow_luma(s, b, at, waves, others, flat, cost);
	b->color_mode = follow ? FROM_LUMA : FLAT;
	if (follow)
		b->palettes[1] = NULL;
	else if (same)
		use_same_mode(s, b, at, best);
	if (b->palettes[1] || (same && !follow))
		return;
	for (int k = 0; k < 2; k++) {
		vec values[32];
		if (!follow)
			fill_flat(at[BLUE + k], n, flat[k]);
		b->ends[BLUE + k][0] = code_waves(q, follow ? others[k] : waves[k], log, s->levels[BLUE + k], values, at[BLUE + k]);
	}
}
