/* An animation can leave small changes out. */
#pragma once
#include <stdint.h>
#include "contracts.h"

/* How far values on the screen may be from the new ones. All of it comes from
 * the step for waves of brightness, so it's less than what this quality loses anyway. With zeros, only equal values stay. */
typedef struct {
	/* For the sum of 8 × 2 values of brightness, and also for each four of them in a row and each two above each other. At the end for
	 * those of four values of U and V. The second one is no limit. */
	int32_t sums[4];
	uint8_t outside[16];       /* 255 behind the picture, for four values of U, four of V, and no others */
	uint8_t each;              /* for a value of brightness */
	uint8_t color;             /* for U and V */
	int32_t step;              /* of the waves of brightness: twice the limit for sums of 2 × 2 pixels, and of a color of 8 × 2 */
} Slack;
#define SLACK(s) (object(s, sizeof(Slack)) && (s)->sums[0] >= 0 && (s)->sums[0] <= 1000 && (s)->sums[2] >= 0 && (s)->sums[2] <= 1000 && (s)->step >= 0 && (s)->step <= 1000)

/* For this step of waves of brightness, and so many of four colors in a row */
static inline Slack
slack_of(int step, int colors)
PROMISE(
	needs(step >= 0 && step <= 1000 && colors >= 0 && colors <= 4)
	writes()
	gives(returned.sums[0] >= 0 && returned.sums[0] <= 1000 && returned.sums[2] >= 0 && returned.sums[2] <= 1000 && returned.step >= 0 && returned.step <= 1000)
)
{
	const int sum = colors * step / 32;
	Slack s = { { step / 3, 1 << 20, sum, sum }, .each = step / 4, .color = step / 8, .step = step };
	for (int i = 0; i < 16; i++)
	COUNTS(i, 16, bytes(s.outside, sizeof(s.outside)))
		s.outside[i] = i % 4 < colors && i < 8 ? 0 : 255;
	return s;
}
