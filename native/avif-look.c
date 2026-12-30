/* The quality of a still AVIF picture. The weights fit our writer for public pictures. If it changes, they may have to change as well: about 2 points
 * are the usual mistake if the file has halved colors, and 3 if not. */
#include "avif-look.h"
#include "av1/encoder.h"

/* So many points more than the target are wanted for whole colors, because drawings and screenshots are harder to guess. That is as good as
 * measuring the file and coding it once more if it's 2 points too low, which would take up to twice the time. */
#define MORE_FOR_WHOLE 3

static float
avif_points(const Look *l, int halved, int quality)
{
	static const LookWeights weights = { 93.954f, { -1.0117f, -1.5555f, -1.0906f, -2.4961f, -0.5371f, 0.14671f, -1.3526f, -0.96566f }, -25.065f, -221.32f, -0.24276f, -2.0207f, 1.0653f };
	return look_points(l, &weights, quality, av1_step(quality, halved));
}

int
avif_quality(const Looks *l, int halved, int most)
{
	Look look;
	if (most <= LEAST_AVIF)
		return most;
	find_look(&look, l);
	int quality = LEAST_AVIF;
	while (look.known && quality < most && avif_points(&look, halved, quality) < LOOK_TARGET + (halved ? 0 : MORE_FOR_WHOLE))
		quality++;
	return look.known ? quality : most;
}
