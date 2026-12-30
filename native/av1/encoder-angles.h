/* Slanted predictions: lines go on into a block from the pixels above it or on its left. Section 7.11.2.4 */
#pragma once
#include <stdint.h>
#include "../simd.h"

enum {
	SIDE = 64,                   /* of a superblock */
	PITCH = SIDE + 16,           /* from a row of pixels to the next one, for all blocks */
};

/* The pixels around a block that decoders know */
typedef struct {
	const uint8_t *above;        /* The first one of these comes after `corner`. */
	int corner;
	int known_above, known_left; /* up to twice the side of the block, and at least one */
} Around;

/* Sums for the pixels of a square: how much the brightness changes across and down, squared, and the product of both */
typedef struct {
	float across, down, both;
} Slope;

/* That of 8 x 8 pixels */
Slope slope_of(const uint8_t *at);
/* The angle of the lines in a square, from 36 to 212 degrees: 90 comes from above, and 180 from the left. Or 0 for those, which aren't
 * slanted */
int angle_of(Slope s);
/* Whether so much of all changes of brightness goes in one direction */
INLINE int
is_clear(const Slope *s, float part)
{
	const float x = s->down - s->across, y = 2 * s->both, all = s->down + s->across;
	return x * x + y * y > part * part * all * all;
}

/* The best one of an angle and those next to it, up to so many steps of 3 degrees away, for a block with sides of 8 or 16. Its prediction
 * gets stored, too. Returns 0 if the squares of the errors at the first angle are more than `most`. */
int best_angle(uint8_t *to, const uint8_t *at, int side, int angle, const Around *around, int steps, int most);
/* The number of a mode, and how many steps of 3 degrees an angle is away from it */
void find_direction(int angle, int *mode, int *steps);
/* Predict the block at `at` in a superblock, and store it at `to`. Its side can also be 4. */
void fill_slanted(uint8_t *to, const uint8_t *at, int side, int angle, const Around *around);
/* The same for number i of the 4 x 4 pixels in a block with sides of 8 */
Around quarter_of(const Around *a, const uint8_t *at, int i);

enum {
	ANGLES = 56,                 /* that lines can have, with those straight down and across */
	/* The vectors with the pixels around a block: up to 16 above it or on its left, or those of both sides, from the last one on the
	 * left to the last one above, where the one between them is number 7 or 8 */
	ABOVE_ONLY = 0, BOTH_SIDES = 1, LEFT_ONLY = 3, VIEWS = 4,
};

/* For 16 pixels: the places of two neighbors for each one, and how many parts of 32 they count */
typedef struct {
	vec places[2], parts[2];
} Neighbors;

typedef struct {
	Neighbors of8[4], of4;       /* rows 0 and 1 of 8 x 8 pixels, and so on, or all of 4 x 4 */
	int view;
	int angle;
} Direction;

extern const uint8_t all_angles[ANGLES];
extern Direction directions8[ANGLES];
void prepare_directions(void);

extern const uint8_t all_angles[ANGLES];
extern Direction directions8[ANGLES];
void prepare_directions(void);

/* 16 predicted pixels from those around the block */
INLINE vec
follow_table(vec around, const Neighbors *n)
{
	const vec half = SPLAT16(16);
	const vec first = wasm_i16x8_relaxed_dot_i8x16_i7x16(pick(around, n->places[0]), n->parts[0]);
	const vec last = wasm_i16x8_relaxed_dot_i8x16_i7x16(pick(around, n->places[1]), n->parts[1]);
	return wasm_i8x16_narrow_i16x8(wasm_i16x8_shr(wasm_i16x8_add(first, half), 5), wasm_i16x8_shr(wasm_i16x8_add(last, half), 5));
}

/* The pixels around a block as one vector: those above it, those on its left, and the one between them */
INLINE vec
view_of(int view, vec above, vec left, int corner)
{
	if (view == ABOVE_ONLY || view == LEFT_ONLY)
		return view == ABOVE_ONLY ? above : left;
	if (view == BOTH_SIDES)
		return wasm_i8x16_replace_lane(low_halves(pick8(left, 6, 5, 4, 3, 2, 1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1), above), 7, corner);
	return wasm_i8x16_replace_lane(low_halves(pick8(left, 7, 6, 5, 4, 3, 2, 1, 0, -1, -1, -1, -1, -1, -1, -1, -1), wasm_i64x2_shl(above, 8)), 8, corner);
}

/* n numbers from one column, up to 16, the last one first: then the others
 * need no check of their own. */
INLINE vec
column_of(const uint8_t *p, int n)
{
	vec x = wasm_i8x16_const_splat(0);
#define FROM(i) if (i < n) x = wasm_v128_load8_lane(p + i * PITCH, x, i)
	FROM(15); FROM(14); FROM(13); FROM(12); FROM(11); FROM(10); FROM(9); FROM(8);
	FROM(7); FROM(6); FROM(5); FROM(4); FROM(3); FROM(2); FROM(1); FROM(0);
#undef FROM
	return x;
}
