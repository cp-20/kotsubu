/* The quality of a JPEG picture. The weights fit our writer for public pictures. If it changes, they may have to change as well. */
#include "jpeg-look.h"

/* This is near the lower edge of the points that such pictures have, not in the middle. So kinds of pictures that are hard to guess get a higher
 * quality. The first weight is chosen so that LOOK_TARGET fits to that. Together with those for flat ground and JPEG files, it also gives photos about
 * as many bytes as quality 75 for all. */
static float
jpeg_points(const Look *l, int halved, float dense, int quality)
{
	static const float seen[2][DENSE_WEIGHTS] = {
		{ 69.59f, -4.205f, 0.142f, -11.5f, -1.424f, -0.01151f, -6.978f, 0.6702f, 0.8656f,
		11.79f, 4.374f, -0.5867f, -2.721f, -0.1818f, -0.04304f, -0.384f, -0.3894f,
		-2.94f, -12.93f, -4.935f, -19.02f, -4.659f, -35.87f, -3.118f, -0.294f, 4.062f, 0.1343f },
		{ 71.4f, -3.956f, 0.4429f, -11.59f, -1.839f, -0.1382f, -5.019f, 0.2031f, 0.7065f,
		9.582f, 4.452f, -0.189f, -2.861f, -0.4332f, -0.3562f, -0.5193f, -0.2708f,
		-3.212f, -11.84f, -4.289f, -18.13f, -1.98f, -34.41f, -2.672f, -0.3251f, 3.021f, -0.3236f },
	};
	static const LookWeights all[2] = {
		{ 85.105f, { -3.8474f, -0.58815f, -0.98537f, -3.2488f, -0.20101f, -0.42274f, 0.3f, -0.29826f }, 32.791f, -286.52f, 5.4191f, 1.6091f, 0.10934f, -5.8132f, -37.794f, 58.219f, -20.18f },
		{ 89.92f, { -7.3089f, -1.0736f, -0.70034f, -4.5624f, -0.67157f, -0.96109f, 0.3f, -0.25647f }, 20.267f, -250.14f, 3.3151f, -0.0012959f, 0.16839f, 5.4884f, -37.268f, 74.883f, -32.057f },
	};
	/* Most waves have about this step. */
	const float step = .4f + (quality < 50 ? 700.f / quality : 28 - .28f * quality);
	if (dense > 1)
		return dense_points(l, seen[halved != 0], dense, quality, step);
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
	while (quality <= most && jpeg_points(l, halved, 1, quality) < LOOK_TARGET) LOOP(writes(quality) keeps(quality >= LEAST_JPEG && quality <= most + 1) lessens(most + 1 - quality))
		quality++;
	return quality;
}

int
jpeg_quality(const Looks *l, int *halved, int most_shared, int usual)
{
	Look look;
	find_look(&look, l);
	if (!look.known)
		return usual;
	/* Nothing needs more on a dense screen than on others, and of 2 x 2 pixels, nobody sees the colors of each one there. */
	if (IS_DENSE(l)) {
		const int usually = good_enough(&look, *halved, MOST_JPEG), most = usually < MOST_JPEG ? usually : MOST_JPEG;
		int quality = least_dense(&look, LEAST_DENSE_JPEG, LEAST_TEXT_JPEG);
		while (quality < most && jpeg_points(&look, *halved, l->dense, quality) < LOOK_TARGET) LOOP(writes(quality) keeps(quality >= LEAST_DENSE_JPEG && quality <= most) lessens(most - quality))
			quality++;
		return quality;
	}
	const int most = *halved && most_shared ? most_shared : MOST_JPEG;
	int quality = good_enough(&look, *halved, most);
	if (quality <= most)
		return quality;
	if (*halved && most_shared) {
		*halved = 0;
		quality = good_enough(&look, 0, MOST_JPEG);
	}
	return quality < MOST_JPEG ? quality : MOST_JPEG;
}
