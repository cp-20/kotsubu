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
/* or one from both sides, which only the smallest files get, */
#ifndef COST_OF_SMOOTH
#define COST_OF_SMOOTH 20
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

/* Squares look nearly the same if the mean colors of their quarters are no further apart than this. */
#ifndef MOST_APART
#define MOST_APART 3
#endif
/* One of so many changed squares has to be nearly the same as in an earlier frame for its use. The first use costs some bytes in the
 * header, so it needs more squares than the second number. */
#ifndef PART_BACK
#define PART_BACK 100
#define LEAST_BACK 2
#endif
/* If so many pictures have changed as a whole without any use of an earlier frame, it's a film, and nothing comes back. */
#ifndef MOST_IN_VAIN
#define MOST_IN_VAIN 8
#endif
/* So many bytes of earlier frames are kept. Large pictures with many changes have fewer such frames. */
#ifndef MOST_KEPT
#define MOST_KEPT (8 << 20)
#endif

/* A shift of the last frame has to save this much of what the changes cost, in the numbers of encoder-moves.h, and at most this
 * part may stay. Only frames where so many squares of 8 x 8 pixels changed are searched for one. */
#define LEAST_SAVED 100
#define MOST_LEFT 0.875f
#define LEAST_CHANGED 8
/* The search goes on if a quick one saves more than one of so many parts, and then with quarters of a pixel for the same with whole ones. */
#define FIRST_FOUND 20
#define PART_FOUND 12

/* In photos, the largest blocks are better than their estimate: up to this part of what smaller ones seem to cost, in %, and whatever their colors are. */
#ifndef MOST_OF_LARGEST
#define MOST_OF_LARGEST 143
#endif

/* When it's the turn of a block, some ways to code it are compared by their bits and errors. An error of 1 / 8 step is worth this
 * many 1 / 8 bits: together, both cost least then for the same score. Its square counts. */
#ifndef PRICE_OF_ERROR
#define PRICE_OF_ERROR(error) ((error) * (error) * 16 / 9)
#endif

/* Parts of an animation can move on their own, see encoder-vectors.h. Only frames where so many squares of 8 x 8 pixels changed are
 * searched. A block with a vector costs this much more than its bits say, and one block with four parts so much less than four blocks.
 * They only become one if no more of them than the last number are exactly the same as somewhere: these cost almost nothing on their own. */
#ifndef COST_OF_VECTOR
#define COST_OF_VECTOR 40
#define JOINED_SAVES 60
#define LEAST_GUIDED 16
#define MOST_EXACT 2
#endif
/* How far to look for the vectors of an animation */
typedef struct {
	/* A square of 16 x 16 pixels isn't searched if its difference from the last frame is smaller than the first number. If it's still so large
	 * after the usual search, a grid of far vectors, others between pixels, and others for its quarters are tried. */
	int least, for_grid, for_parts, for_quarters;
	int joins;                   /* Whether one block can have four parts. This costs some quality. */
	/* After a frame in which fewer than one in `worth` of the searched pixels got a vector, the next ones aren't searched: 1, then 3, 7 and so
	 * on, up to `pause`. In half of all animations, nothing moves like that. */
	int worth, pause;
	/* After so many squares, the rest of an animation isn't searched. Each takes up to 4 µs with all that follows from it, and the longest
	 * animations already take seconds. */
	int most;
} Reach;

static const Reach reaches[] = {
	[EFFORT_BALANCED] = { 512, INT_MAX, 256, INT_MAX, 0, 64, 7, 1 << 17 },
	[EFFORT_SMALL] = { 128, 1024, 256, 512, 1, 0, 0, INT_MAX },
};
/* The grid goes this many pixels to each side, in such steps. */
#define MOST_OF_GRID 32
#define STEP_OF_GRID 4
/* The difference that a bit is worth, by the step of the quantizer in 1 / 8, and the bits of a quarter with another vector */
#define PRICE_OF_BIT(step) ((float) (step) / 64.0f)
#define BITS_OF_QUARTER 16.0f

/* What isn't tried, because it hardly ever makes a file smaller: predictions of blocks that cost less than this, blocks of
 * 16 x 16 pixels in place of more small transforms or palettes than this, and palettes in most of the blocks after so many
 * without one: then only one of 4 blocks looks for them, or of 16 in a photo */
#ifndef LEAST_FOR_PREDICTION
#define LEAST_FOR_PREDICTION 100
#define MOST_SMALL 2
#define MOST_MISSES 24
#define SELDOM 4
#define SELDOM_IN_PHOTO 16
#endif

/* In drawn pictures, colors change at edges where the brightness may stay. So the plan adds this part of what the colors cost more in
 * one block of 16 x 16 pixels than in four, in %. And small blocks will find better ways than the plan sees, so the brightness of a
 * large one counts this much more, in %. */
#ifndef COLORS_OF_DRAWN
#define COLORS_OF_DRAWN 50
#define LARGE_IN_DRAWN 25
#endif

/* First, estimates show the best predictions. Four transforms cost this much more than their waves say, and ways that seem to cost at
 * most this much more than the best one get exact prices. */
#ifndef COST_OF_FOUR
#define COST_OF_FOUR 48
#define SURE 80
#endif
/* What the name of a mode or of a kind of transform costs. Tests take any numbers for it. */
#ifndef PRICE_OF_NAME
#define PRICE_OF_NAME(price) (price)
#endif
/* Blocks with clear lines cost this many percent less than the plan sees, because it leaves the search for the lines to later. */
#ifndef LESS_FOR_LINES
#define LESS_FOR_LINES 30
#endif
/* Transforms without a cosine in some direction help letters and drawings, but rarely photos. They are tried in this many blocks,
 * and in some more after each block that takes one, up to a limit. After these, only one of 8 blocks tries them. */
#define FIRST_OTHERS 16
#define MORE_OTHERS 8
#define MOST_OTHERS 64

/* For the smallest files, most areas with sides of 16 and 32 pixels are coded as one block and as four, and the better way stays. Where the
 * plan is sure, only one way is coded: one block if it costs less than the first part of four, in %, and four if it costs more than the
 * second one. In drawn pictures, four blocks are sure sooner, and only areas that cost next to nothing are that sure to be one block. */
#ifndef SURELY_ONE
#define SURELY_ONE(log) ((log) == 4 ? 80 : 110)
#define SURELY_FOUR(log, drawn) ((log) == 4 ? 140 - 10 * (drawn) : 200 - 50 * (drawn))
#define SURELY_FLAT 100
#endif
/* Blocks with sides of 8 are first searched as quickly as in other files. More follows if they cost less than this part of a large one then, in %. */
#ifndef PROMISING
#define PROMISING 105
#endif
/* In drawn pictures, 8 x 8 pixels that cost at least this as one block are also coded as four. */
#ifndef LEAST_FOR_FOURTHS
#define LEAST_FOR_FOURTHS 200
#endif
/* The search looks at all predictions and nearly all transforms, but in photos only at four transforms for the predictions that are good for one.
 * Those get exact prices that seem to cost at most this part more than the best one, in %,
 * and some 1 / 8 bits. */
#ifndef CLOSE_PART
#define CLOSE_PART 5
#define CLOSE_BITS 30
#endif

/* Predictions for a block with sides of 8 at most */
enum { MOST_GUESSES = 6 };

/* How thoroughly to look for better ways, which takes time and saves bytes */
typedef struct {
	int least8, least16;         /* Blocks with sides of 8 and 16 have to cost this much for a look at slanted lines, */
	int least_colors;            /* and the colors of a block for one at the mode of its brightness. */
	/* Lines are clear if this part of all changes of brightness goes in one direction. */
	float clear;
	/* The squares of the errors of the first try, as a part of those without a prediction. With more, nothing else is tried. */
	float most_errors;
	int steps;                   /* How far the angle can be from the one that the pixels tell, in steps of 3 degrees */
	/* Blocks with sides of 8 that cost more than this are tried in many ways when it's their turn. Where the last ones needed a
	 * transform without a cosine, the first limit counts, and otherwise the second one: photos gain less from that. They are tried
	 * with four transforms if the plan doesn't think that one costs so much less, and with one if it doesn't cost so much more. */
	int least_tried, least_usually, most_for_four, least_for_one;
	float clear_enough;          /* what `clear` is for a slanted line there */
	int thorough;                /* 1 to look at all angles, modes and transforms, and to try more than one size of blocks */
	/* Blocks with sides of 8 compare all straight predictions and the one from the nearest pixels, too. So many of them stay after a quick
	 * estimate. Or 0, for only one of them and a slanted one. */
	int predictions;
} Search;

static const Search searches[] = {
	[EFFORT_BALANCED] = { 200, 300, 100, 0.8f, 0.5f, 2, 300, 1500, 150, -400, 0.2f, 0, 0 },
	[EFFORT_FAST] = { INT_MAX, INT_MAX, INT_MAX, 1, 0, 0, INT_MAX, INT_MAX, 0, 0, 1, 0, 0 },
	[EFFORT_SMALL] = { 100, 200, 24, 0.5f, 2, 3, 60, 60, INT_MAX, -INT_MAX, 0, 1, MOST_GUESSES },
};
/* Still pictures get one of these with EFFORT_BALANCED. In photos, slanted lines in blocks of 16 x 16 pixels save 0.3 % and take 3 % of the time,
 * and few blocks gain from many ways. Scans of text do, so some blocks still find out. */
static const Search search_of_photo = { 200, INT_MAX, 100, 0.8f, 0.5f, 2, 300, 2000, 150, -400, 0.2f, 0, 0 };
/* Letters and lines need the best prediction more. */
static const Search search_of_drawn = { 200, 300, 100, 0.8f, 0.5f, 2, 100, 100, 0, 0, 0.2f, 0, 3 };

/* How much encoder-search.h tries for a block. Tests try anything. */
#ifndef SEARCH_SETTING
#define SEARCH_SETTING static const
#endif
typedef struct {
	int ways;                    /* predictions of the brightness that are really coded, by their estimates */
	int colors;                  /* and of the colors */
	int color_modes;             /* predictions of colors besides the flat one, that of the brightness and those that follow it */
	int kinds;                   /* of transforms that are really coded, by their estimates */
	int near, near_kinds;        /* but only predictions and kinds whose estimates are at most so many % above the best one */
	int by_slope, by_slope4;     /* directions to try around the one that the source shows, on both sides, and for blocks of 4 x 4 */
	int modes4;                  /* the other predictions for these */
	int looks, color_looks;      /* how many predictions get estimates by their waves, of the brightness and of the colors */
	int patience;                /* A division is given up if its parts so far and so many % of what the others probably cost are more than the best one, */
	int trust;                   /* and before a part is coded, if so many % of its estimate are too much. */
	int whole;                   /* A busy square is only tried as one block if at most so many of its quarters are divided. */
	int busy;                    /* so many % of the square of a step is a busy change of brightness from pixel to pixel */
	int paints;                  /* palettes for the brightness of a block */
	int color_paints;            /* whether there are some for the colors */
	int price_of_places;         /* what the number of a color costs for each pixel of a palette with n colors, about: this times n - 1, in 1 / 800 bits */
	int flat, more_for_flat;     /* Errors count up to so many % more below this change from pixel to pixel, in % as above, and as much less above it. */
	/* Where divisions often help. Found by trying all of them everywhere. */
	int enough[3];               /* A square that costs at most this as one block isn't divided, with sides of 8, 16 and 32. */
	int halves[3], stripes[3];   /* They are tried if four blocks cost at least so many % of one, */
	int quarters[3];             /* and only if so many of the four blocks together cost less than one. */
	int thirds;                  /* Two quarters and a half are tried if they probably cost less than so many % of the best way. */
} Care;
enum { NEVER = 1 << 20 };
SEARCH_SETTING Care care_of_photos = { .ways = 3, .colors = 1, .color_modes = 2, .kinds = 2, .near = 4, .near_kinds = 6, .by_slope = 2, .by_slope4 = 1, .modes4 = 5, .looks = 4,
	.color_looks = 3, .patience = 50, .trust = 80, .whole = 2, .busy = 50, .flat = 10, .more_for_flat = 20,
	.enough = { 55 * 8, 40 * 8, 40 * 8 }, .halves = { 70, 70, 85 }, .stripes = { NEVER, NEVER, NEVER }, .quarters = { 3, 3, 3 }, .thirds = 101 };
/* Drawn pictures take less time, because large parts of them are flat. So more is tried where there is something. */
SEARCH_SETTING Care care_of_drawings = { .ways = 4, .colors = 3, .color_modes = 4, .kinds = 2, .near = 100, .near_kinds = 25, .by_slope = 2, .by_slope4 = 2, .modes4 = 7, .looks = 8,
	.color_looks = 6, .patience = 50, .trust = 80, .whole = 4, .busy = 50, .paints = 3, .color_paints = 1, .price_of_places = 60, .flat = 10, .more_for_flat = 20,
	.enough = { 16 * 8, 16 * 8, 16 * 8 }, .halves = { 60, 0, 60 }, .stripes = { NEVER, 0, NEVER }, .quarters = { 2, 2, 2 }, .thirds = 101 };

/* What a difference costs, roughly, in 1 / 8 bits for a step of 1 */
enum { PRICE_OF_ROUGH = 96 };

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
#define WEIGHTS_OF_LUMA(index, animated, drawn) ((drawn) ? (index) < 132 ? 9 : (index) < 155 ? 7 : 5 : \
	(animated) ? (index) < 20 ? 9 : (index) < 44 ? 7 : (index) < 72 ? 5 : 3 : (index) < 42 ? 9 : (index) < 48 ? 7 : (index) < 72 ? 5 : 3)
#define WEIGHTS_OF_COLORS(halved, drawn) ((halved) || (drawn) ? 3 : 1)
/* How much larger the index of the quantizer is for the first wave of colors, and for their others */
#define FIRST_COLORS(halved) ((halved) ? -20 : 0)
#define OTHER_COLORS(halved, drawn) ((halved) ? -20 : (drawn) ? 0 : 30)
#endif

/* A still picture is drawn if more than this part of its pixels, in %, are the same as the next one. That's so for screenshots, logos and
 * charts, which are made of letters, lines and flat ground. All of their waves matter, so files get smaller with larger steps that are
 * less different: 5 % at the same score, where photos would get as much larger. Photos of products often have a white ground, too. So
 * where 16 pixels aren't all the same, this part of them has to be the same as the next one: more in planes, because these come
 * from JPEG files, which are mostly photos. */
#ifndef LEAST_DRAWN
#define LEAST_DRAWN 56
#define LEAST_BETWEEN(planes) ((planes) ? 40 : 25)
#endif

/* Whether still pictures get filters. Tests also leave them out, to compare the pixels that the encoder knows with those of a decoder. */
#ifndef FILTERED
#define FILTERED 1
#endif

/* Still pictures with only one color at their edge keep it, see code_ground(). White and black always stay exactly the same. What it costs to leave 8 pixels at
 * the edge with another color, where a prediction can't avoid that, in 1 / 8 bits */
enum { EXACT = 2, PRICE_OF_STAIN = 30 * 8 };

/* How strong the filter between blocks of a drawing is at most */
#define MOST_EDGES 8

/* Calm areas show errors more clearly than others, so a superblock gets smaller or larger steps than the picture. For each
 * power of two in the mean variance of its blocks, the index changes by this times STEP_OF_INDEX. CALM is the power without
 * a change. LEAST_CONTRAST is added to each variance. */
#ifndef STEPS_BY_CONTRAST
#define STEPS_BY_CONTRAST(drawn) ((drawn) ? 0.5f : 1.0f)
#define CALM 7.0f
#define LEAST_CONTRAST 64.0f
#endif

/* Pixels with less alpha than 2 to the power of this are hardly seen. They get a part of their color from the pixels around
 * them. */
#ifndef FAINT_LOG
#define FAINT_LOG 5
#endif
#define FAINT (1 << FAINT_LOG)
