/* The quality of an AVIF picture. The weights fit our writer for public pictures. If it changes, they may have to change as well: about 2.5 points
 * are the usual mistake for photos, and 3 for drawings and screenshots. */
#include "avif-look.h"
#include "av1/encoder.h"

/* So many points more than the target are wanted for drawings with EFFORT_FAST: the weights fit the usual effort, which looks for better predictions. */
#define MORE_FOR_FAST 1.5f
/* At the same quality, still pictures with EFFORT_SMALL get more points than with the usual effort, and even more with the search for the smallest file. They don't need them, so the
 * target is lower by `points`, and all bounds by `steps`. The search gives photos about 1.3 points. Drawings and screenshots get about 2 near the
 * target, but with even lower qualities more of them would lose at least 2 points. */
typedef struct { float points; int steps; } Gain;
static const Gain by_small = { 0.45f, 1 }, by_search = { 1.25f, 2 }, by_drawn_search = { 1.5f, 3 };
/* In drawings and screenshots with fewer macroblocks, some lines of text decide about the points, which is hard to guess. Their files are small. */
#define SMALL_DRAWING 80

typedef struct {
	LookWeights look;
	/* Text and thin lines on flat ground look worse than both of them alone: for flat and busy blocks in one picture, and that times (Q - 72) / 20 */
	float lines[2];
	float very_busy, halved;     /* for the square of busy blocks, and for how rough the second color is if 2 x 2 pixels share it */
} AvifWeights;

/* For still pictures, this is near the lower edge of the points that such pictures have, not in the middle. So kinds of pictures that are hard to guess
 * get a higher quality. The first weight is chosen so that LOOK_TARGET fits to that. */
static float
avif_points(const Look *l, int halved, int animated, int drawn, int quality)
{
	/* Still pictures with the settings for photos and for drawings, and animations */
	static const AvifWeights all[3] = {
		{ { 88.829f, { -7.4607f, 0.23051f, -1.3366f, -2.4257f, -0.30247f, -0.18279f, 0.60935f, -0.57216f }, 45.889f, -201.05f, -6.1363f, -0.78664f, 1.6846f, 0.4537f, -71.935f, 72.228f, -27.34f },
			{ 0.46499f, 0.8337f }, -0.13908f, -0.3237f },
		{ { 91.429f, { 2.72f, -0.4739f, -0.56484f, -3.1261f, 0.019077f, -0.34588f, 0, -0.83134f }, 75.064f, -378.37f, -3.6368f, -1.4973f, 1.6354f, -11.102f, -71.708f, 75.565f, 0 },
			{ -0.40073f, 0.27619f }, 0, 0 },
		{ { 97.567f, { 0.41989f, -1.6995f, -1.084f, -2.5506f, -0.53374f, 0.12658f, -1.1697f, -1.0625f }, -52.789f, -195.85f, -6.0407f, -2.0612f, 1.5591f, 0, 0, 0, 0 },
			{ -1.1369f, 1.1996f }, 0, 0 },
	};
	const AvifWeights *const w = &all[animated ? 2 : drawn ? 1 : 0];
	const float q = (quality - 72) / 20.f, busy = l->facts[1];
	return look_points(l, &w->look, quality, av1_step(quality, halved, drawn)) + (w->lines[0] + w->lines[1] * q) * l->facts[0] * busy
		+ w->very_busy * busy * busy + (halved ? w->halved * l->facts[5] : 0);
}

/* For dense_points(). They are for photos and drawings. */
static const float dense_weights[DENSE_WEIGHTS] = { 78.43f, -3.544f, 1.195f, -4.75f, -3.261f, -1.183f, -4.747f, -0.4028f, 0.8052f,
	7.867f, 3.657f, -0.6508f, -3.599f, 0.2037f, -0.1273f, 0.06561f, -0.3568f,
	-2.445f, -10.14f, -7.703f, -16.66f, 1.278f, -29.78f, -2.619f, -0.398f, 2.708f, -0.415f };

/* Whether the writer will take the settings for drawings. */
static int
is_drawn(const Looks *l)
{
	const Av1Picture p = l->input <= LOOK_RGBA ? (Av1Picture) { .rgba = l->data, .stride = 4 * l->width } : (Av1Picture) { .planes = { l->data }, .stride = (l->width + 15) & ~15 };
	return av1_is_drawn(&p, l->width, l->height, 0);
}

int
avif_quality(const Looks *l, int halved, int animated, enum Effort effort, int searched, int usual)
{
	Look look;
	find_look(&look, l);
	if (!look.known)
		return usual;
	const int drawn = !animated && is_drawn(l);
	const Gain gain = animated || effort != EFFORT_SMALL ? (Gain) { 0, 0 } : !searched ? by_small : drawn ? by_drawn_search : by_search;
	const int most = (animated ? MOST_MOVING_AVIF : halved ? MOST_HALVED_AVIF : MOST_AVIF) - gain.steps;
	const float enough = LOOK_TARGET - gain.points, target = enough + (drawn && effort == EFFORT_FAST ? MORE_FOR_FAST : 0);
	int quality = (drawn && (l->width >> 4) * (l->height >> 4) >= SMALL_DRAWING ? LEAST_DRAWN_AVIF : LEAST_AVIF) - gain.steps;
	while (quality < most && avif_points(&look, halved, animated, drawn, quality) < target) LOOP(lessens(most - quality))
		quality++;
	if (quality > most)
		quality = most;
	if (!IS_DENSE(l) || animated)
		return quality;
	/* Nothing needs more on a dense screen than on others. The steps of the other settings are hardly different, and the weights are for all of them. */
	int seen = least_dense(&look, LEAST_DENSE_AVIF, LEAST_TEXT_AVIF) - gain.steps;
	while (seen < quality && dense_points(&look, dense_weights, l->dense, seen, av1_step(seen, 1, 0)) < enough) LOOP(lessens(quality - seen))
		seen++;
	return seen;
}
