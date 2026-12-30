/* Numbers behind the choices of the encoder. They were found by comparing files with the same score (SSIMULACRA2 and
 * butteraugli) of public pictures. Any other values also give right files, and tests replace some of them to see that. */
#pragma once
#include <limits.h>
#include "../options.h"

/* A wave becomes zero up to the first part of its step. The same happens up to the second one if no other wave is close,
 * because then its level would take many bits. In 1 / 100 */
#ifndef WEAK_PART
#define WEAK_PART 57
#define STRONG_PART 70
#endif

/* What blocks cost in 1 / 8 bits, besides their waves */
#ifndef COST_OF_4
#define COST_OF_4 20
#define COST_OF_8 32
#define COST_OF_16 40
#define COST_OF_32 48
#endif
#ifndef COST_OF_BLOCK
#define COST_OF_BLOCK 32
#endif

/* and modes besides a flat one, */
#ifndef COST_OF_DIRECTION
#define COST_OF_DIRECTION 20
#define COST_OF_SLANTED 70
#define COST_OF_SAME_MODE 24
#define COST_OF_FACTORS 56
#endif
/* also without a loss. */
#ifndef COST_OF_EXACT_DIRECTION
#define COST_OF_EXACT_DIRECTION 16
#define COST_OF_EXACT_OTHER 28
#endif

/* For blocks of an animation that are the same as in the last frame, and those with a difference. These need no modes and hardly
 * any bits if little is left, so they are better than their waves say. */
#ifndef COST_OF_SAME
#define COST_OF_SAME 8
#define COST_OF_CHANGE (-48)
#define COST_OF_EXACT_CHANGE 24
#endif

/* A shift of the last frame has to save this much of what the changes cost, in the numbers of encoder-moves.h, and at most this
 * part may stay. Only frames where so many squares of 8 x 8 pixels changed are searched for one. */
#define LEAST_SAVED 500
#define MOST_LEFT 0.875f
#define LEAST_CHANGED 8

/* What isn't tried, because it hardly ever makes a file smaller: predictions of blocks that cost less than this, blocks of
 * 16 x 16 pixels in place of more small transforms or palettes than this, and palettes in most of the blocks after so many
 * without one */
#ifndef LEAST_FOR_PREDICTION
#define LEAST_FOR_PREDICTION 100
#define MOST_SMALL 2
#define MOST_MISSES 24
#endif

/* How thoroughly to look for lines that go on into a block, which takes time and saves bytes */
typedef struct {
	int least8, least16;         /* Blocks with sides of 8 and 16 have to cost this much for a look at slanted lines, */
	int least_colors;            /* and the colors of a block for one at the mode of its brightness. */
	/* Lines are clear if this part of all changes of brightness goes in one direction. */
	float clear;
	/* The squares of the errors of the first try, as a part of those without a prediction. With more, nothing else is tried. */
	float most_errors;
	int steps;                   /* How far the angle can be from the one that the pixels tell, in steps of 3 degrees */
} Search;

static const Search searches[] = {
	[EFFORT_BALANCED] = { 200, 300, 100, 0.8f, 0.5f, 2 },
	[EFFORT_FAST] = { INT_MAX, INT_MAX, INT_MAX, 1, 0, 0 },
	[EFFORT_SMALL] = { 100, 200, 24, 0.5f, 2, 3 },
};

/* A list of colors, each of them, and each pixel that has the most likely one or another one */
#ifndef COST_OF_PALETTE
#define COST_OF_PALETTE 40
#define COST_OF_COLOR 40
#define COST_OF_LIKELY 2
#define COST_OF_OTHER 44
#endif

/* The tables of weights: the steps for fast waves are larger, because nobody sees their errors as well. The more exact a
 * picture is, the more these errors matter, so the steps are less different for small indices. */
#ifndef WEIGHTS_OF_LUMA
#define WEIGHTS_OF_LUMA(index) ((index) < 20 ? 9 : (index) < 44 ? 7 : (index) < 72 ? 5 : 3)
#define WEIGHTS_OF_COLORS(halved) ((halved) ? 3 : 1)
/* How much larger the index of the quantizer is for the first wave of colors, and for their others */
#define FIRST_COLORS(halved) ((halved) ? -20 : 0)
#define OTHER_COLORS(halved) ((halved) ? -20 : 30)
#endif

/* Calm areas show errors more clearly than others, so a superblock gets smaller or larger steps than the picture. For each
 * power of two in the mean variance of its blocks, the index changes by this times STEP_OF_INDEX. CALM is the power without
 * a change. LEAST_CONTRAST is added to each variance. */
#ifndef STEPS_BY_CONTRAST
#define STEPS_BY_CONTRAST 1.0f
#define CALM 7.0f
#define LEAST_CONTRAST 64.0f
#endif

/* Pixels with less alpha than 2 to the power of this are hardly seen. They get a part of their color from the pixels around
 * them. */
#ifndef FAINT_LOG
#define FAINT_LOG 5
#endif
#define FAINT (1 << FAINT_LOG)
