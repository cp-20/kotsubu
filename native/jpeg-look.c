/* The quality of a JPEG picture. The weights fit our writer for public pictures. If it changes, they may have to change as well. */
#include "jpeg-look.h"

/* This is near the lower edge of the points that such pictures have, not in the middle. So kinds of pictures that are hard to guess get a higher
 * quality. The first weight is chosen so that LOOK_TARGET fits to that. Together with those for flat ground and JPEG files, it also gives photos about
 * as many bytes as quality 75 for all. */
static float
jpeg_points(const Look *l, int halved, int quality)
{
	static const LookWeights all[2] = {
		{ 85.105f, { -3.8474f, -0.58815f, -0.98537f, -3.2488f, -0.20101f, -0.42274f, 0.3f, -0.29826f }, 32.791f, -286.52f, 5.4191f, 1.6091f, 0.10934f, -5.8132f, -37.794f, 58.219f, -20.18f },
		{ 89.92f, { -7.3089f, -1.0736f, -0.70034f, -4.5624f, -0.67157f, -0.96109f, 0.3f, -0.25647f }, 20.267f, -250.14f, 3.3151f, -0.0012959f, 0.16839f, 5.4884f, -37.268f, 74.883f, -32.057f },
	};
	/* Most waves have about this step. */
	const float step = .4f + (quality < 50 ? 700.f / quality : 28 - .28f * quality);
	return look_points(l, &all[halved != 0], quality, step);
}

/* The lowest quality that is good enough, or `most` + 1 */
static int
good_enough(const Look *l, int halved, int most)
PROMISE(
	needs(object(l, sizeof(Look)) && most >= LEAST_JPEG && most < 100)
	writes()
	gives(returned >= LEAST_JPEG && returned <= most + 1)
)
{
	int quality = LEAST_JPEG;
	while (quality <= most && jpeg_points(l, halved, quality) < LOOK_TARGET) LOOP(writes(quality) keeps(quality >= LEAST_JPEG && quality <= most + 1) lessens(most + 1 - quality))
		quality++;
	return quality;
}

int
jpeg_quality(const Looks *l, int *halved, int may_change, int usual)
{
	Look look;
	find_look(&look, l);
	if (!look.known)
		return usual;
	const int most = *halved && may_change ? MOST_SHARED_JPEG : MOST_JPEG;
	int quality = good_enough(&look, *halved, most);
	if (quality <= most)
		return quality;
	if (*halved && may_change) {
		*halved = 0;
		quality = good_enough(&look, 0, MOST_JPEG);
	}
	return quality < MOST_JPEG ? quality : MOST_JPEG;
}
