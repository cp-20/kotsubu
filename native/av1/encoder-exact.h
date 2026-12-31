/* Blocks without any loss. Their transforms have 4 x 4 pixels, section
 * 7.13.2.10 of the specification, and each of them is predicted from the pixels
 * next to it. So all predictions are known before anything is coded. */
#pragma once
#include "encoder-palette.h"

/* Which predictions are exactly right for an area */
enum {
	LUMA_FROM_ABOVE = 1, LUMA_FROM_LEFT = 2, COLORS_FROM_ABOVE = 4, COLORS_FROM_LEFT = 8,
	LUMA_PREDICTED = LUMA_FROM_ABOVE | LUMA_FROM_LEFT, COLORS_PREDICTED = COLORS_FROM_ABOVE | COLORS_FROM_LEFT,
};

/* For areas of a superblock with sides of 8, 16, 32 and 64 pixels */
typedef struct {
	uint8_t of[4][SIDE / 8][SIDE / 8];
} Exact;

INLINE int
is_exact(int predictions)
{
	return (predictions & LUMA_PREDICTED) && (predictions & COLORS_PREDICTED);
}

/* What decoders use instead of pixels above and on the left of a picture or tile:
 * for each transform, the pixel next to its first one on the other side */
STEP void
fill_edges(uint8_t planes[PLANES][PLANE_BYTES], int count, int has_above, int has_left)
{
	for (int k = 0; k < count; k++) {
		uint8_t *const corner = planes[k] + CORNER;
		for (int i = 0; i < SIDE; i++) {
			const int before = (i & ~3) - 1;
			if (!has_above)
				corner[i - PITCH] = before >= 0 || has_left ? corner[before] : 127;
			if (!has_left)
				corner[i * PITCH - 1] = before >= 0 || has_above ? corner[before * PITCH] : 129;
		}
	}
}

/* Find the areas that don't need anything but a prediction. Those outside of
 * the picture never do. */
STEP void
find_exact(Exact *e, uint8_t planes[PLANES][PLANE_BYTES], int count, int right, int bottom)
{
	memset(e->of[0], LUMA_PREDICTED | COLORS_PREDICTED, sizeof(e->of[0]));
	for (int k = 0; k < count; k++) {
		for (int y = 0; y < bottom; y += 8) {
			for (int x = 0; x < right; x += 16) {
				const uint8_t *const at = planes[k] + CORNER + y * PITCH + x;
				const vec zero = wasm_i8x16_const_splat(0);
				vec other_above = zero, other_left = zero, above = wasm_v128_load(at - PITCH);
				for (int i = 0; i < 8; i++) {
					const vec row = wasm_v128_load(at + i * PITCH);
					other_above = wasm_v128_or(other_above, wasm_v128_xor(row, above));
					other_left = wasm_v128_or(other_left, wasm_v128_xor(row, wasm_v128_load(at + i * PITCH - 1)));
					above = row;
				}
				const int ups = wasm_i64x2_bitmask(wasm_i64x2_eq(other_above, zero)), lefts = wasm_i64x2_bitmask(wasm_i64x2_eq(other_left, zero));
				for (int i = 0; i < 2 && x + 8 * i < right; i++) {
					const int found = (ups >> i & 1) | (lefts >> i & 1) << 1;
					e->of[0][y / 8][x / 8 + i] &= k ? found << 2 | LUMA_PREDICTED : found | COLORS_PREDICTED;
				}
			}
		}
	}
	for (int log = 1; log < 4; log++) {
		for (int y = 0; y < SIDE / 8 >> log; y++) {
			for (int x = 0; x < SIDE / 8 >> log; x++) {
				const uint8_t (*const from)[SIDE / 8] = e->of[log - 1] + 2 * y;
				e->of[log][y][x] = from[0][2 * x] & from[0][2 * x + 1] & from[1][2 * x] & from[1][2 * x + 1];
			}
		}
	}
}

/* Two blocks side by side, from their rows. The result is in the order of
 * forward4(). */
INLINE void
forward_exact(vec a, vec b, vec c, vec d, vec *out)
{
	/* The inverse transform rounds, so these are its steps the other way round. */
#define STEPS() do { \
	const vec x = wasm_i16x8_add(a, b), y = wasm_i16x8_sub(d, c), half = wasm_i16x8_shr(wasm_i16x8_sub(x, y), 1); \
	d = wasm_i16x8_sub(half, b); \
	b = wasm_i16x8_sub(half, c); \
	a = wasm_i16x8_sub(x, b); \
	c = wasm_i16x8_add(y, d); \
} while (0)
	STEPS();
	const vec e = zip_low16(a, b), f = zip_high16(a, b), g = zip_low16(c, d), h = zip_high16(c, d);
	const vec i = zip_low32(e, g), j = zip_high32(e, g), k = zip_low32(f, h), l = zip_high32(f, h);
	a = low_halves(i, k), b = high_halves(i, k), c = low_halves(j, l), d = high_halves(j, l);
	STEPS();
#undef STEPS
	out[0] = low_halves(a, b), out[1] = low_halves(c, d);
	out[2] = high_halves(a, b), out[3] = high_halves(c, d);
}

/* Flat, from above and from the left */
enum { MODES_TO_TRY = 3 };

/* About what 16 levels cost, in 1 / 8 bits, as bytes */
INLINE vec
exact_costs(vec a, vec b)
{
	const vec x = wasm_u8x16_narrow_i16x8(wasm_i16x8_abs(a), wasm_i16x8_abs(b)), most = SPLAT8(15);
	return wasm_i8x16_add(pick(kept(small_exact_costs), wasm_u8x16_min(x, most)),
		pick(kept(large_exact_costs), wasm_v128_and(wasm_u16x8_shr(x, 4), most)));
}

/* The waves of 8 x 8 pixels in one mode, in the order of four transforms, and
 * about what they cost */
INLINE int
exact_waves(const uint8_t *at, enum Mode mode, int has_above, int has_left, vec *waves)
{
	vec sum = wasm_i16x8_const_splat(0);
	for (int i = 0; i < 2; i++, at += 4 * PITCH, has_above = 1) {
		vec base[4];
		if (mode == FROM_LEFT) {
			for (int y = 0; y < 4; y++)
				base[y] = wasm_u16x8_extend_low_u8x16(pick8(wasm_v128_load64_zero(at + y * PITCH - 1), 0, 0, 0, 0, 4, 4, 4, 4, -1, -1, -1, -1, -1, -1, -1, -1));
		}
		else if (mode == FROM_ABOVE)
			base[0] = base[1] = base[2] = base[3] = load_low16(at - PITCH);
		else {
			int flat[2];
			for (int k = 0; k < 2; k++) {
				Edges e;
				load_edges(&e, at + 4 * k, 4, has_above, k || has_left);
				flat[k] = flat_value(&e, 4, has_above, k || has_left);
			}
			base[0] = base[1] = base[2] = base[3] = low_halves(wasm_i16x8_splat(flat[0]), wasm_i16x8_splat(flat[1]));
		}
#define ROW(y) wasm_i16x8_sub(load_low16(at + y * PITCH), base[y])
		forward_exact(ROW(0), ROW(1), ROW(2), ROW(3), waves + 4 * i);
#undef ROW
		for (int k = 0; k < 4; k += 2)
			sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(exact_costs(waves[4 * i + k], waves[4 * i + k + 1])));
	}
	return sum16(sum);
}

/* The levels and the ends of four transforms from their waves */
INLINE void
keep_exact(const vec *waves, int16_t *levels, int *ends)
{
	const vec zero = wasm_i16x8_const_splat(0);
	for (int i = 0; i < 4; i++) {
		const vec a = waves[2 * i], b = waves[2 * i + 1];
		wasm_v128_store(levels + 16 * i, a);
		wasm_v128_store(levels + 16 * i + 8, b);
		ends[i] = largest(wasm_i16x8_max(wasm_v128_andnot(wasm_v128_load(order4), wasm_i16x8_eq(a, zero)),
			wasm_v128_andnot(wasm_v128_load(order4 + 8), wasm_i16x8_eq(b, zero))));
	}
}

/* The waves of the difference from the last frame, and about what they cost */
STEP int
exact_change(const uint8_t *at, const uint8_t *before, vec *waves)
{
	vec sum = wasm_i16x8_const_splat(0);
	for (int i = 0; i < 2; i++, at += 4 * PITCH, before += 4 * PITCH) {
#define ROW(y) wasm_i16x8_sub(load_low16(at + y * PITCH), load_low16(before + y * PITCH))
		forward_exact(ROW(0), ROW(1), ROW(2), ROW(3), waves + 4 * i);
#undef ROW
		for (int k = 0; k < 4; k += 2)
			sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(exact_costs(waves[4 * i + k], waves[4 * i + k + 1])));
	}
	return sum16(sum);
}

/* Find the cheapest mode for 8 x 8 pixels of one or two planes. Returns -1 if
 * all of them cost at least as much as a limit, otherwise the mode, with the
 * levels and the end of each transform. The limit becomes its cost. */
STEP int
code_exactly(uint8_t *const *at, int planes, int has_above, int has_left, int *limit, int16_t (*levels)[256], int (*ends)[MOST_PARTS])
{
	int least = *limit;
	vec waves[MODES_TO_TRY][2][8];
	int best = -1;
	for (int mode = 0; mode < MODES_TO_TRY; mode++) {
		int cost = mode == FLAT ? 0 : COST_OF_EXACT_DIRECTION;
#pragma clang loop unroll(full)
		for (int k = 0; k < 2; k++) {
			if (k < planes)
				cost += mode == FLAT ? exact_waves(at[k], FLAT, has_above, has_left, waves[mode][k]) :
					mode == FROM_ABOVE ? exact_waves(at[k], FROM_ABOVE, has_above, has_left, waves[mode][k]) :
					exact_waves(at[k], FROM_LEFT, has_above, has_left, waves[mode][k]);
		}
		if (cost < least) {
			least = cost;
			best = mode;
		}
	}
	if (best < 0)
		return best;
	for (int k = 0; k < planes; k++)
		keep_exact(waves[best][k], levels[k], ends[k]);
	*limit = least;
	return best;
}
