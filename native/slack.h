/* An animation can leave small changes out. */
#pragma once
#include <stdint.h>
#include "contracts.h"

/* How far values on the screen may be from the new ones, as in slackOf() of Results.lean. With zeros,
 * only equal values stay. */
typedef struct {
	/* For the sum of 8 × 2 values of brightness or of a color of pixels, and at the end for those of
	 * four values of U and V. The second one is no limit. */
	int32_t sums[4];
	uint8_t inside[16];        /* 255 for the values of U, and then of V, that are in the picture */
	uint8_t each;              /* for a value of brightness, or of a color of a pixel */
	uint8_t color;             /* for U and V */
} Slack;

/* For this step of waves of brightness, and so many of four colors in a row */
static inline Slack
slack_of(int step, int colors)
PROMISE(needs(step >= 0 && step <= 1000 && colors >= 0 && colors <= 4) writes())
{
	const int sum = colors * step / 48;
	Slack s = { { step / 3, 1 << 20, sum, sum }, .each = step / 4, .color = step / 8 };
	for (int i = 0; i < colors; i++)
	COUNTS(i, colors, s)
		s.inside[i] = s.inside[4 + i] = 255;
	return s;
}
