#include "encoder-angles.h"
#include <limits.h>
#include <math.h>
#include "../contracts.h"
#include "slants.h"

Slope
slope_of(const uint8_t *at)
{
	/* Seven differences in each of seven rows, where each one belongs to four pixels */
	const vec seven = KEPT16(-1, -1, -1, -1, -1, -1, -1, 0);
	vec row = wasm_u16x8_load8x8(at), across = wasm_i32x4_const_splat(0), down = across, both = across;
#pragma clang loop unroll(full)
	for (int y = 1; y < 8; y++) {
		const vec next = wasm_u16x8_load8x8(at + y * PITCH), sum = wasm_i16x8_add(row, next), change = wasm_i16x8_sub(next, row);
		const vec x = wasm_v128_and(wasm_i16x8_sub(wasm_i16x8_shuffle(sum, sum, 1, 2, 3, 4, 5, 6, 7, 7), sum), seven);
		const vec y = wasm_v128_and(wasm_i16x8_add(wasm_i16x8_shuffle(change, change, 1, 2, 3, 4, 5, 6, 7, 7), change), seven);
		across = wasm_i32x4_add(across, wasm_i32x4_dot_i16x8(x, x));
		down = wasm_i32x4_add(down, wasm_i32x4_dot_i16x8(y, y));
		both = wasm_i32x4_add(both, wasm_i32x4_dot_i16x8(x, y));
		row = next;
	}
	across = wasm_i32x4_add(wasm_i32x4_shuffle(across, down, 0, 1, 4, 5), wasm_i32x4_shuffle(across, down, 2, 3, 6, 7));
	both = wasm_i32x4_add(both, wasm_i32x4_shuffle(both, both, 2, 3, 0, 1));
	return (Slope) {
		(float) (wasm_i32x4_extract_lane(across, 0) + wasm_i32x4_extract_lane(across, 1)),
		(float) (wasm_i32x4_extract_lane(across, 2) + wasm_i32x4_extract_lane(across, 3)),
		(float) (wasm_i32x4_extract_lane(both, 0) + wasm_i32x4_extract_lane(both, 1)),
	};
}

const uint8_t all_angles[ANGLES] = {
	36, 39, 42, 45, 48, 51, 54, 58, 61, 64, 67, 70, 73, 76, 81, 84, 87, 90, 93, 96, 99, 104, 107, 110, 113, 116, 119, 122,
	126, 129, 132, 135, 138, 141, 144, 148, 151, 154, 157, 160, 163, 166, 171, 174, 177, 180, 183, 186, 189, 194, 197, 200, 203, 206, 209, 212,
};
Direction directions8[ANGLES];

STEP void
prepare_neighbors(Neighbors *n, int count, int side, int angle, int view)
{
	const int up = angle < 180, dx = angle < 90 ? slopes[angle] : up ? -slopes[180 - angle] : 0;
	const int dy = angle <= 90 ? 0 : up ? -slopes[angle - 90] : slopes[270 - angle], last = 2 * side - 1, middle = view == BOTH_SIDES ? 7 : 8;
	for (int i = 0; i < 16 * count; i++) {
		const int x = i % side, y = i / side;
		int at = 64 * x + (y + 1) * dx, left = 0;
		if (!up || (angle > 90 && at >> 6 < -1)) {
			at = 64 * y + (x + 1) * dy;
			left = 1;
		}
		uint8_t *const places = (uint8_t *) n[i / 16].places + 2 * (i % 16), *const parts = (uint8_t *) n[i / 16].parts + 2 * (i % 16);
		for (int k = 0; k < 2; k++) {
			const int from = (at >> 6) + k, place = view == ABOVE_ONLY || view == LEFT_ONLY ? from : left ? middle - 1 - from : middle + 1 + from;
			places[k] = place < 0 ? 0 : smaller(place, view == ABOVE_ONLY || view == LEFT_ONLY ? last : 15);
		}
		parts[1] = at >> 1 & 31;
		parts[0] = 32 - parts[1];
	}
}

void
prepare_directions(void)
{
	if (directions8[0].angle)
		return;
	for (int i = 0; i < ANGLES; i++) {
		Direction *const d = &directions8[i];
		const int angle = d->angle = all_angles[i];
		if (angle == 90 || angle == 180)
			continue;
		d->view = angle < 90 ? ABOVE_ONLY : angle > 180 ? LEFT_ONLY : angle <= 135 ? BOTH_SIDES : BOTH_SIDES + 1;
		prepare_neighbors(d->of8, 4, 8, angle, d->view);
		prepare_neighbors(&d->of4, 1, 4, angle, d->view);
	}
}

/* The angle of a vector in degrees, from -180 to 180. It's wrong by less than 0.1. */
static float
degrees_of(float x, float y)
{
	const float a = fabsf(x), b = fabsf(y), t = (a < b ? a : b) / ((a < b ? b : a) + 1e-9f), s = t * t;
	float angle = (((-0.0464964749f * s + 0.15931422f) * s - 0.327622764f) * s * t + t) * 57.29578f;
	if (b > a)
		angle = 90 - angle;
	if (x < 0)
		angle = 180 - angle;
	return y < 0 ? -angle : angle;
}

/* The modes in the order of their angles, which are 22.5 degrees apart, but rounded down in the first half */
static const struct {
	uint8_t angle, mode;
} directions[8] = { { 45, 3 }, { 67, 8 }, { 90, 1 }, { 113, 5 }, { 135, 4 }, { 157, 6 }, { 180, 2 }, { 203, 7 } };

int
angle_of(Slope s)
{
	/* Lines are at a right angle to the change of brightness. Half of this angle is that of a line, where y goes down. */
	float angle = degrees_of(s.down - s.across, 2 * s.both) / 2;
	if (angle < 0)
		angle += 180;
	if (angle < 34)
		angle += 180;
	const int i = (int) ((angle - 33.75f) / 22.5f), nearest = i < 0 ? 0 : i > 7 ? 7 : i;
	const int steps = (int) rintf((angle - (float) directions[nearest].angle) / 3);
	const int most = steps < -3 ? -3 : steps > 3 ? 3 : steps, found = directions[nearest].angle + 3 * most;
	return found == 90 || found == 180 ? 0 : found;
}

void
find_direction(int angle, int *mode, int *steps)
{
	int i = 0;
	while (i < 7 && angle > directions[i].angle + 9)
		i++;
	*mode = directions[i].mode;
	*steps = (angle - directions[i].angle) / 3;
}

Around
quarter_of(const Around *a, const uint8_t *at, int i)
{
	return (Around) {
		.above = i > 1 ? at - PITCH : a->above + 4 * i,
		.corner = i ? i == 1 ? a->above[3] : at[-PITCH - 1] : a->corner,
		.known_above = i == 0 || i == 2 ? 8 : i == 1 ? smaller(a->known_above - 4, 8) : 4,
		.known_left = i == 0 ? 8 : i == 2 ? smaller(a->known_left - 4, 8) : 4,
	};
}

/* Both edges of a block, with 16 bits for each pixel. The one before them is number -1. */
typedef struct {
	int16_t numbers[2][EDGE_SIZE];
	const int16_t *edges[2];
} Lines;

/* Load what predictions with this angle need. All angles below 90 degrees need the same, and those between 90 and 180, and the others. */
INLINE void
load_lines(Lines *l, const uint8_t *at, int side, int angle, const Around *around)
{
	int16_t *const above = l->numbers[0] + EDGE_START, *const left = l->numbers[1] + EDGE_START;
	l->edges[0] = above;
	l->edges[1] = left;
	above[-1] = above[-2] = left[-1] = left[-2] = around->corner;
	if (angle < 180) {
		const int count = smaller(around->known_above, angle < 90 ? 2 * side : side);
		for (int i = 0; i < count; i += 8)
			wasm_v128_store(above + i, wasm_u16x8_load8x8(around->above + i));
		for (int i = count; i < 2 * side + 9; i += 8)
			wasm_v128_store(above + i, wasm_i16x8_splat(around->above[count - 1]));
	}
	if (angle > 90) {
		const int count = smaller(around->known_left, angle > 180 ? 2 * side : side);
		for (int i = 0; i < count; i += 8)
			wasm_v128_store(left + i, wasm_u16x8_extend_low_u8x16(column_of(at + i * PITCH - 1, 8)));
		for (int i = count; i < 2 * side + 9; i += 8)
			wasm_v128_store(left + i, wasm_i16x8_splat(at[(count - 1) * PITCH - 1]));
	}
}

/* Predict a block with these edges, and return the squares of the errors */
INLINE int
follow_lines(uint8_t *to, const uint8_t *at, int side, int angle, const Lines *l)
{
	static const int doubled[2];
	vec sum = wasm_i32x4_const_splat(0);
	for (int y = 0; y < side; y += 8)
		for (int x = 0; x < side; x += 8) {
			vec pixels[8];
			follow_edges(pixels, l->edges, angle, x, y, 8, 2 * side, doubled);
#pragma clang loop unroll(full)
			for (int i = 0; i < 8; i++) {
				const vec error = wasm_i16x8_sub(wasm_u16x8_load8x8(at + (y + i) * PITCH + x), pixels[i]);
				sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(error, error));
			}
#pragma clang loop unroll(full)
			for (int i = 0; i < 8; i += 2) {
				const vec both = wasm_u8x16_narrow_i16x8(pixels[i], pixels[i + 1]);
				wasm_v128_store64_lane(to + (y + i) * PITCH + x, both, 0);
				wasm_v128_store64_lane(to + (y + i + 1) * PITCH + x, both, 1);
			}
		}
	sum = wasm_i32x4_add(sum, wasm_i32x4_shuffle(sum, sum, 2, 3, 0, 1));
	return wasm_i32x4_extract_lane(sum, 0) + wasm_i32x4_extract_lane(sum, 1);
}

/* Predict up to 8 x 8 pixels with the tables. */
static void
fill_from_table(uint8_t *to, const uint8_t *at, int side, int angle, const Around *around)
{
	const vec sign = SPLAT8(-128), places = KEPT8(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
	int i = 0;
	while (i < 7 && angle > directions[i].angle + 9)
		i++;
	const Direction *const d = &directions8[7 * i + 3 + (angle - directions[i].angle) / 3];
	const int known_above = smaller(around->known_above, 2 * side), known_left = smaller(around->known_left, 2 * side);
	vec above = sign, left = sign;
	if (d->view != LEFT_ONLY) {
		above = wasm_v128_load64_zero(around->above);
		if (known_above > 8)
			above = wasm_v128_load64_lane(around->above + 8, above, 1);
		above = wasm_v128_xor(pick(above, wasm_u8x16_min(places, wasm_i8x16_splat(known_above - 1))), sign);
	}
	if (d->view != ABOVE_ONLY)
		left = wasm_v128_xor(pick(column_of(at - 1, known_left > 8 ? 16 : known_left > 4 ? 8 : 4), wasm_u8x16_min(places, wasm_i8x16_splat(known_left - 1))), sign);
	const vec view = view_of(d->view, above, left, around->corner - 128);
	if (side == 4) {
		const vec all = wasm_v128_xor(follow_table(view, &d->of4), sign);
		wasm_v128_store32_lane(to, all, 0);
		wasm_v128_store32_lane(to + PITCH, all, 1);
		wasm_v128_store32_lane(to + 2 * PITCH, all, 2);
		wasm_v128_store32_lane(to + 3 * PITCH, all, 3);
		return;
	}
#pragma clang loop unroll(full)
	for (int y = 0; y < 8; y += 2) {
		const vec two = wasm_v128_xor(follow_table(view, &d->of8[y / 2]), sign);
		wasm_v128_store64_lane(to + y * PITCH, two, 0);
		wasm_v128_store64_lane(to + (y + 1) * PITCH, two, 1);
	}
}

void
fill_slanted(uint8_t *to, const uint8_t *at, int side, int angle, const Around *around)
{
	if (side <= 8) {
		fill_from_table(to, at, side, angle, around);
		return;
	}
	Lines l;
	load_lines(&l, at, side, angle, around);
	follow_lines(to, at, side, angle, &l);
}

/* The next angle that a block can have, if `way` is 1, or the one before it, if it's -1. 0 is none that needs the same edges. */
INLINE int
next_angle(int angle, int way)
{
	int i = 0;
	while (i < 7 && angle > directions[i].angle + 9)
		i++;
	int next = angle + 3 * way;
	if (next > directions[i].angle + 9 || next < directions[i].angle - 9) {
		if (i + way < 0 || i + way > 7)
			return 0;
		next = directions[i + way].angle - 9 * way;
	}
	return next == 90 || next == 180 ? 0 : next;
}

int
best_angle(uint8_t *to, const uint8_t *at, int side, int angle, const Around *around, int steps, int most)
{
	Lines l;
	uint8_t other[16 * PITCH], *guesses[2] = { to, other };
	load_lines(&l, at, side, angle, around);
	int least = follow_lines(to, at, side, angle, &l);
	if (least > most)
		return 0;
	for (int way = 1; way >= -1; way -= 2) {
		int moved = 0;
		for (; moved < steps; moved++) {
			const int next = next_angle(angle, way), errors = next ? follow_lines(guesses[1], at, side, next, &l) : least;
			if (errors >= least)
				break;
			uint8_t *const worse = guesses[0];
			guesses[0] = guesses[1];
			guesses[1] = worse;
			least = errors;
			angle = next;
		}
		if (moved)
			break;
	}
	if (guesses[0] != to)
		for (int y = 0; y < side; y++)
			wasm_v128_store(to + y * PITCH, wasm_v128_load(guesses[0] + y * PITCH));
	return angle;
}
