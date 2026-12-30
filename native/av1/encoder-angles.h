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
/* The angle of the lines in a square, from 36 to 212 degrees: 90 comes from above, and 180 from the left. Or 0 if the
 * pixels have no clear direction, or one that isn't slanted. */
int angle_of(Slope s, float clear);
/* The best one of an angle and those next to it, up to so many steps of 3 degrees away, for a block with sides of 8 or 16. Its prediction
 * gets stored, too. Returns 0 if the squares of the errors at the first angle are more than `most`. */
int best_angle(uint8_t *to, const uint8_t *at, int side, int angle, const Around *around, int steps, int most);
/* The number of a mode, and how many steps of 3 degrees an angle is away from it */
void find_direction(int angle, int *mode, int *steps);
/* Predict the block at `at` in a superblock, and store it at `to`. Its side can also be 4. */
void fill_slanted(uint8_t *to, const uint8_t *at, int side, int angle, const Around *around);
/* The same for number i of the 4 x 4 pixels in a block with sides of 8 */
Around quarter_of(const Around *a, const uint8_t *at, int i);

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
