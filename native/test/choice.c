/* How often a second file is made for nothing: lossless files of slanted gradients are larger than lossy ones, but take
 * several times as long. Bytes and pixels don't show that, because the smaller file is always kept. */
/* Some parameters are only for the proofs. */
#pragma clang diagnostic ignored "-Wunused-parameter"
#include "../webp-choice.c"
#include "check.h"

enum { SIDE = 1000 };
static uint32_t pixels[SIDE * SIDE];

typedef struct {
	const char *name;
	int from[3], to[3];
} Colors;
static const Colors all[] = {
	{ "blue", { 30, 60, 160 }, { 120, 200, 250 } }, { "purple", { 102, 126, 234 }, { 118, 75, 162 } },
	{ "sunset", { 250, 90, 60 }, { 90, 30, 120 } }, { "gray", { 240, 240, 245 }, { 200, 205, 215 } },
};

/* As linear-gradient() in CSS */
static void
draw(const Colors *c, int w, int h, int angle)
{
	const double a = angle * 3.14159265358979 / 180, across = sin(a), down = -cos(a), length = fabs(w * across) + fabs(h * down);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			const double t = ((x + 0.5 - w / 2.0) * across + (y + 0.5 - h / 2.0) * down) / length + 0.5;
			uint32_t pixel = 0xff000000;
			for (int k = 0; k < 3; k++)
				pixel |= (uint32_t) floor(c->from[k] + (c->to[k] - c->from[k]) * fmin(1, fmax(0, t)) + 0.5) << 8 * k;
			pixels[y * w + x] = pixel;
		}
}

/* A large page with a small photo: the lossless file has few bytes for each pixel, but the lossy one can be much shorter. */
static void
large_page(void)
{
	const Guess g = { .lossless = 35000, .lossy = 26000, .repeats = 1, .calm = 1, .large = 1, .huge = 1, .area = 1536 * 864 };
	if (!lossless_first(&g) || lossless_enough(&g, 34000))
		fail("no lossy file for a large page with a small photo");
	if (!lossless_enough(&g, 20000))
		fail("also a lossy file for a large page without a photo");
}

int
main(void)
{
	large_page();
	static const int sizes[][2] = { { 500, 500 }, { 1000, 400 }, { 1000, 1000 } }, steps[] = { 4, 12 };
	int pictures = 0, tries = 0;
	for (size_t c = 0; c < sizeof(all) / sizeof(*all); c++)
		for (int s = 0; s < 3; s++)
			for (int angle = 0; angle <= 180; angle += angle == 40 || angle == 130 ? 5 : angle == 45 || angle == 135 ? 5 : 10)
				for (int i = 0; i < 2; i++) {
					const int w = sizes[s][0], h = sizes[s][1], short_one = angle % 90 == 45 || angle == 90;
					Guess g = { 0 };
					draw(&all[c], w, h, angle);
					guess_sizes(&g, pixels, w, h, steps[i]);
					/* At quality 80 and 90, about as many bytes as the lossy files have */
					const int first = lossless_first(&g), pays = lossless_pays(&g, 2000 + w * h / 250);
					pictures++;
					/* In these, each row is the one above, or that moved by a pixel. They have 1,200 to 1,900 bytes without losses. */
					if (short_one && !first && !pays)
						fail("%s, %d x %d, %d degrees: no lossless file, for a guess of %.0f bytes", all[c].name, w, h, angle, g.lossless);
					if (angle % 45 && (first || pays)) {
						tries++;
						fail("%s, %d x %d, %d degrees: a lossless file %s, for a guess of %.0f bytes", all[c].name, w, h, angle, first ? "first" : "after the lossy one", g.lossless);
					}
				}
	printf("choice: %d gradients, %d lossless files for nothing\n", pictures, tries);
	return finish();
}
