/* Slanted predictions of 8 x 8 and 4 x 4 pixels from tables
 *
 * Lines go on into a block from the pixels around it, section 7.11.2.4. Each pixel of the block is a mean of two neighbors there.
 * Which ones, and how much each of them counts, only depends on the angle. So with the pixels around a block in one vector, 16
 * predicted ones need two shuffles and two products. That is fast enough to try many angles.
 *
 * All pixels are 128 less here, because the products have signs. */
#pragma once
#include "encoder-angles.h"
#include "encoder-pixels.h"
#include "encoder-quantizer.h"

INLINE void
load_views(vec views[VIEWS], vec above, vec left, int corner)
{
#pragma clang loop unroll(full)
	for (int i = 0; i < VIEWS; i++)
		views[i] = view_of(i, above, left, corner);
}

/* 8 x 8 pixels, two rows in each vector */
INLINE void
follow8(vec to[4], const vec views[VIEWS], const Direction *d)
{
	const vec around = views[d->view];
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++)
		to[i] = follow_table(around, &d->of8[i]);
}

/* The sum of all differences between a prediction and the pixels */
INLINE int
differences8(const vec *own, const vec *guess)
{
	vec sum = wasm_i16x8_const_splat(0);
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++)
		sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(wasm_i8x16_sub(wasm_i8x16_max(own[i], guess[i]), wasm_i8x16_min(own[i], guess[i]))));
	return sum16(sum);
}

INLINE int
errors_at(const vec *own, const vec views[VIEWS], int number)
{
	vec guess[4];
	follow8(guess, views, &directions8[number]);
	return differences8(own, guess);
}

/* Look at angle number i. Those that go straight down and across have other modes. */
INLINE void
try_angle(const vec *own, const vec views[VIEWS], int i, int *best, int *least)
{
	if (i < 0 || i >= ANGLES || all_angles[i] == 90 || all_angles[i] == 180)
		return;
	const int errors = errors_at(own, views, i);
	if (errors < *least) {
		*least = errors;
		*best = i;
	}
}

/* The number of the best one of all angles, */
STEP int
best_of_all_angles(const vec *own, const vec views[VIEWS])
{
	int best = 0, least = INT_MAX;
	for (int i = 0; i < ANGLES; i++)
		try_angle(own, views, i, &best, &least);
	return best;
}

/* or of some near to this one. 0 looks at the first ones. */
STEP int
near_angle(const vec *own, const vec views[VIEWS], int angle)
{
	int first = 0, best = 0, least = INT_MAX;
	while (first < ANGLES - 1 && all_angles[first] < angle)
		first++;
	try_angle(own, views, first, &best, &least);
	/* Few pixels don't tell the direction well. */
	try_angle(own, views, first + (first < ANGLES / 2 ? 7 : -7), &best, &least);
	for (int step = 2; step; step--) {
		const int middle = best;
		try_angle(own, views, middle - step, &best, &least);
		try_angle(own, views, middle + step, &best, &least);
	}
	return best;
}
