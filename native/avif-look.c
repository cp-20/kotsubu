/* The quality of a still AVIF picture. The weights fit our writer for public pictures. If it changes, they may have to change as well: about 2 points
 * are the usual mistake if the file has halved colors, and 3 if not. */
#include "avif-look.h"
#include "av1/encoder.h"

/* So many points more than the target are wanted for whole colors, because drawings and screenshots are harder to guess. Animations of drawings have
 * smaller steps than still ones. The guess for them has the steps of still photos, and this margin fits to that. */
#define MORE_FOR_WHOLE 2
#define MORE_FOR_ANIMATED 3

static float
avif_points(const Look *l, int halved, int drawn, int quality)
{
	static const LookWeights weights = { 97.567f, { 0.41989f, -1.6995f, -1.084f, -2.5506f, -0.53374f, 0.12658f, -1.1697f, -1.0625f }, -52.789f, -195.85f, -6.0407f, -2.0612f, 1.5591f, 0, 0, 0 };
	/* Text and thin lines on flat ground look worse than both of them alone: for flat and busy blocks in one picture, and that times (Q - 72) / 20 */
	static const float lines[2] = { -1.1369f, 1.1996f };
	return look_points(l, &weights, quality, av1_step(quality, halved, drawn)) + (lines[0] + lines[1] * (quality - 72) / 20.f) * l->facts[0] * l->facts[1];
}

/* Whether the writer will take the settings for drawings. */
static int
is_drawn(const Looks *l)
{
	const Av1Picture p = l->input <= LOOK_RGBA ? (Av1Picture) { .rgba = l->data, .stride = 4 * l->width } : (Av1Picture) { .planes = { l->data }, .stride = (l->width + 15) & ~15 };
	return av1_is_drawn(&p, l->width, l->height, 0);
}

int
avif_quality(const Looks *l, int halved, int animated, int most)
{
	Look look;
	if (most <= LEAST_AVIF)
		return most;
	find_look(&look, l);
	const int drawn = look.known && !animated && is_drawn(l), more = halved ? 0 : animated ? MORE_FOR_ANIMATED : MORE_FOR_WHOLE;
	int quality = LEAST_AVIF;
	while (look.known && quality < most && avif_points(&look, halved, drawn, quality) < LOOK_TARGET + more) LOOP(lessens(most - quality))
		quality++;
	return look.known ? quality : most;
}
