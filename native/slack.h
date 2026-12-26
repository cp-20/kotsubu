/* An animation can leave small changes out. */
#pragma once
#include <stdint.h>

/* How far values on the screen may be from the new ones, as in slackOf() of Results.lean. With zeros,
 * only equal values stay. */
typedef struct {
	/* For the sum of 8 × 2 values of brightness or of a color of pixels, and at the end for those of
	 * four values of U and V. The second one is no limit. */
	_Alignas(16) int32_t sums[4];
	uint8_t each;              /* for a value of brightness, or of a color of a pixel */
	uint8_t color;             /* for U and V */
} Slack;

/* For this step of waves of brightness */
static inline Slack
slack_of(int step)
{
	return (Slack) { { step / 2, 1 << 20, step / 4, step / 4 }, step / 4, step / 8 };
}
