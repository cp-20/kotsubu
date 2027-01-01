/* See encoder-guesses.h. */
#include <stdlib.h>
#include <string.h>
#include "angles.h"
#include "coefficients.h"
#include "encoder-choices.h"
#include "encoder-guesses.h"
#include "kinds.h"
#include "modes.h"

/* Palettes come from the encoder, and only the networks of transforms are used here. */
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-function"
#include "networks.h"
#define Sample uint8_t
#define NAME(x) x##_8
#include "predict.h"
#undef Sample
#undef NAME
#pragma clang diagnostic pop

void
guess(uint8_t *at, int stride, int lw, int lh, const Origin *o)
{
	const int w = 1 << lw, h = 1 << lh;
	if (o->angle && o->angle != 90 && o->angle != 180) {
		predict_angle_8(at, stride, w, h, o->angle, o->known_above, o->known_left, 0, 0, 8);
		return;
	}
	const uint8_t *above = at - stride, *left = at - 1;
	int step = stride;
	Edges_8 e;
	if (!o->known_above || !o->known_left) {
		complete_edges_8(&e, at, stride, w, h, o->known_above, o->known_left, 8);
		above = e.above + 16;
		left = e.left;
		step = 1;
	}
	if (o->angle)
		predict_straight_8(at, stride, w, h, above, left, step, o->angle == 90);
	else if (o->mode >= SMOOTH && o->mode <= SMOOTH_H)
		predict_smooth_8(at, stride, w, h, o->mode, above, left, step);
	else if (o->mode == PAETH)
		predict_paeth_8(at, stride, w, h, above, left, step);
	else
		fill_8(at, stride, w, h, all_8(mean_of_edges_8(above, left, step, w, h, o->known_above > 0, o->known_left > 0, 8)));
}

void
guess_from_luma(uint8_t *at, int stride, const uint8_t *luma, int lw, int lh, int halved, int factor)
{
	add_luma_8(at, stride, luma, stride, 1 << lw, 1 << lh, 1 << lw, 1 << lh, halved, halved, lw + lh, factor, at[0], 8);
}

/* The transforms of a decoder, 8 of them side by side, in the place of their inputs. A search wants all lengths and shapes, but doesn't need the fastest
 * way for each: the longer ones use the shorter ones. */
static void
put_together(vec *t, const vec *even, const vec *odd, int half)
{
	for (int i = 0; i < half; i++) {
		t[i] = wasm_i16x8_add(even[i], odd[half - 1 - i]);
		t[2 * half - 1 - i] = wasm_i16x8_sub(even[i], odd[half - 1 - i]);
	}
}

static void
take_even(vec *even, const vec *t, int half)
{
	for (int i = 0; i < half; i++)
		even[i] = t[2 * i];
}

STEP void
turn_back8(vec *t)
{
	vec even[4], odd[4];
	cosine4(even, t, 2, 4);
	odd4(odd, t + 1, 2, 4);
	put_together(t, even, odd, 4);
}

STEP void
turn_back16(vec *t)
{
	vec even[8], odd[8];
	take_even(even, t, 8);
	turn_back8(even);
	odd8(odd, t + 1, 2, 8);
	put_together(t, even, odd, 8);
}

/* All numbers from the 16th on are 0, see kept_of(). */
STEP void
turn_back32(vec *t)
{
	vec even[16], odd[16];
	take_even(even, t, 16);
	turn_back16(even);
	odd16(odd, t + 1, 2, 8);
	put_together(t, even, odd, 16);
}

STEP void
turn_back(vec *t, int log, int way)
{
	vec out[16];
	if (way == UNCHANGED) {
		/* Times the root of 2, 2, or the root of 8 */
		for (int i = 0; i < 1 << log; i++) {
			const vec twice = wasm_i16x8_add(t[i], t[i]);
			t[i] = log == 3 ? twice : log == 2 ? wasm_i16x8_add(t[i], SCALE(t[i], 5793 - 4096)) : wasm_i16x8_add(twice, SCALE(t[i], 11586 - 8192));
		}
		return;
	}
	if (way == BY_COSINES && log > 2) {
		(log == 3 ? turn_back8 : log == 4 ? turn_back16 : turn_back32)(t);
		return;
	}
	if (way == BY_COSINES)
		cosine4(out, t, 1, 4);
	else if (log == 2)
		sine4(out, t, 1);
	else if (log == 3)
		sine8(out, t, 1);
	else
		sine16(out, t, 1);
	for (int i = 0; i < 1 << log; i++)
		t[i] = out[i];
}

/* Whether the transforms of a decoder keep all numbers within 16 bits. See Coefficients. */
static int
are_small(const vec *waves, int count, int parts, int down, int across, int shift)
{
	vec sum = SPLAT8(0), bits = sum, rows_of[2] = { sum, sum };
	for (int i = 0; i < count; i++) {
		const vec size = wasm_i16x8_abs(waves[i]);
		sum = wasm_i32x4_add(sum, wasm_u32x4_extadd_pairwise_u16x8(size));
		bits = wasm_v128_or(bits, size);
		rows_of[i & (parts - 1)] = wasm_u16x8_add_sat(rows_of[i & (parts - 1)], size);
	}
	sum = wasm_i32x4_add(sum, swap_halves(sum));
	const int all = wasm_i32x4_extract_lane(sum, 0) + wasm_i32x4_extract_lane(sum, 1);
	if (down == UNCHANGED && across == UNCHANGED)
		return !wasm_v128_any_true(wasm_u16x8_gt(bits, wasm_i16x8_splat(MOST_VALUE - 1)));
	if (down == UNCHANGED || across == UNCHANGED)
		return all < MOST_VALUE;
	return all <= MOST_SUM || (all >> shift <= MOST_SUM && !wasm_v128_any_true(wasm_u16x8_gt(wasm_u16x8_max(rows_of[0], rows_of[1]), wasm_i16x8_splat(MOST_SUM))));
}

int
add_waves(uint8_t *at, int stride, int lw, int lh, const vec *waves, int down, int across, int columns, int rows)
{
	const int parts = lh > 3 ? 2 : 1, w = 1 << lw, h = 1 << lh, uneven = lw - lh == 1 || lh - lw == 1, shift = shifts[lh - 2][lw - 2];
	if (!are_small(waves, columns * parts, parts, down, across, shift))
		return 0;
	const vec factor = wasm_i16x8_splat(uneven ? 2896 * 8 : 32767), smaller = wasm_i16x8_splat(shift ? 1 << (15 - shift) : 32767);
	vec all[4][32];
	for (int y = 0; y < rows; y += 8) {
		vec t[32];
		for (int x = columns; x < w; x++)
			t[x] = SPLAT8(0);
		for (int x = 0; x < columns; x++)
			t[x] = uneven ? wasm_i16x8_q15mulr_sat(waves[x * parts + y / 8], factor) : waves[x * parts + y / 8];
		turn_back(t, lw, across);
		for (int x = 0; x < w; x += 8) {
			vec *const to = all[x / 8] + y;
			for (int i = 0; i < 8; i++)
				to[i] = shift ? wasm_i16x8_q15mulr_sat(t[x + i], smaller) : t[x + i];
			turn_eight(to);
		}
	}
	for (int x = 0; x < w; x += 8) {
		for (int y = rows; y < h; y++)
			all[x / 8][y] = SPLAT8(0);
		turn_back(all[x / 8], lh, down);
	}
	/* In units of 1 / 16. Whole rows, because the next step reads 16 pixels at once, and a CPU would wait for two halves. */
	const vec sixteenth = SPLAT16(2048);
	for (int y = 0; y < h; y++, at += stride) {
		const vec change = wasm_i16x8_q15mulr_sat(all[0][y], sixteenth);
		if (lw == 2)
			wasm_v128_store32_lane(at, wasm_u8x16_narrow_i16x8(wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(wasm_v128_load32_zero(at)), change), change), 0);
		else if (lw == 3)
			wasm_v128_store64_lane(at, wasm_u8x16_narrow_i16x8(wasm_i16x8_add(wasm_u16x8_load8x8(at), change), change), 0);
		else
			for (int x = 0; x < w; x += 16) {
				const vec old = wasm_v128_load(at + x), low = wasm_i16x8_q15mulr_sat(all[x / 8][y], sixteenth), high = wasm_i16x8_q15mulr_sat(all[x / 8 + 1][y], sixteenth);
				wasm_v128_store(at + x, wasm_u8x16_narrow_i16x8(wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(old), low), wasm_i16x8_add(wasm_u16x8_extend_high_u8x16(old), high)));
			}
	}
	return 1;
}
