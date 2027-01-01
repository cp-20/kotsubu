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

/* A lossy file whose alpha has moved has to be clearly smaller. */
static void
both_files(void)
{
	if (!lossless_wins(5000, 5000, 0) || lossless_wins(5001, 5000, 0) || !lossless_wins(5312, 5000, 9000) || lossless_wins(5313, 5000, 9000) || !lossless_wins(5010, 5000, 40) || lossless_wins(5011, 5000, 40))
		fail("the wrong one of two files");
}

/* When a picture gets fewer colors: not if it is smooth, not twice, and not if that would end too late. */
static void
fewer_colors(void)
{
	const Took soon = { .ms = 1 }, late = { .ms = 4 }, unknown = { 0 };
	Guess g = { .lossless = 12000, .lossy = 9000, .area = 360 * 360 };
	const Guess half = { .lossless = 6000, .lossy = 9000, .area = 360 * 360 }, same = g;
	if (!may_simplify(&g, soon, 9000, 0) || !may_simplify(&g, soon, 9000, 12000) || !may_simplify(&g, soon, 0, 0))
		fail("no fewer colors, although there is time");
	if (may_simplify(&g, late, 0, 0) || may_simplify(&g, unknown, 0, 0) || may_simplify(&g, late, 9000, 8000) || may_simplify(&g, unknown, 9000, 8000))
		fail("fewer colors next to a small file, without time for them");
	const Took patient = { .ms = 4, .more = 1 }, endless = { .more = INFINITY }, hasty = { .ms = 1, .more = -0.5f };
	if (!may_simplify(&g, patient, 0, 0) || !may_simplify(&g, endless, 0, 0) || !may_simplify(&g, endless, 9000, 8000) || may_simplify(&g, hasty, 0, 0))
		fail("the choice of fewer colors doesn't depend on how long a conversion may take");
	if (!simpler_is_smaller(&g, &half, 0, 0) || simpler_is_smaller(&g, &same, 0, 0) || !simpler_is_smaller(&g, &half, 9000, 0) || simpler_is_smaller(&g, &same, 6000, 0))
		fail("a wrong comparison of guesses");
	const Guess instead = { .lossless = 9500, .lossy = 9000, .area = 360 * 360 };
	if (!may_simplify(&instead, soon, 9000, 0) || may_simplify(&instead, late, 9000, 0))
		fail("fewer colors instead of an exact file, without time for them");
	/* Late enough that 12,000 bytes more don't fit */
	Took nearly = { .ms = 0.1f };
	Guess moved = { .lossless = 6000, .lossy = 9000, .area = 300 * 300 };
	while (nearly.ms < 9 && may_simplify(&moved, nearly, 9000, 5000))
		nearly.ms += 0.01f;
	nearly.ms -= 0.5f;
	const int counted = may_simplify(&moved, nearly, 21000, 5000);
	moved.saved = 12000;
	if (nearly.ms < 0.1f || counted || !may_simplify(&moved, nearly, 21000, 5000))
		fail("bytes of alpha that the file doesn't have any more take time");
	g.simpler = 1;
	if (may_simplify(&g, soon, 9000, 8000))
		fail("fewer colors for the second time");
	g.simpler = 0, g.lossless = 70000;
	if (may_simplify(&g, soon, 65000, 0) || may_simplify(&g, soon, 40000, 0) || may_simplify(&g, soon, 0, 0))
		fail("fewer colors in a colorful picture");
	g.lossless = 12000, g.smooth = 1;
	if (may_simplify(&g, soon, 9000, 0))
		fail("fewer colors in a smooth picture");
	g.smooth = 0, g.huge = 1;
	if (may_simplify(&g, soon, 9000, 0) || may_simplify(&g, soon, 0, 0))
		fail("fewer colors in a huge picture");
}

/* Next to an AVIF file: a short lossless file is enough, and a longer one may be a fifth longer. With more time than usual, an AVIF file is always made first. */
static void
next_to_avif(void)
{
	Guess g = { .lossless = 4000, .lossy = 100, .area = 1000 * 1000 };
	const Guess few = { .lossless = 40000, .lossy = 100, .area = 1000 * 1000, .few = 1 }, busy = { .lossless = 400000, .lossy = 900000, .area = 1000 * 1000 };
	if (!lossless_before_avif(&g, 0) || !lossless_before_avif(&few, 0) || lossless_before_avif(&busy, 0))
		fail("a wrong first file next to an AVIF file");
	if (!lossless_beats_avif(&g, 20000, 0) || lossless_beats_avif(&g, 200000, 0))
		fail("a wrong limit for a lossless file without an AVIF file");
	if (!lossless_will_do(&g, 60000) || lossless_will_do(&g, 100000))
		fail("a wrong limit for a lossless file without time for an AVIF file");
	if (!lossless_before_avif(&busy, 1) || lossless_beats_avif(&busy, 850000, 1) || !lossless_beats_avif(&busy, 600000, 1))
		fail("a wrong choice if an AVIF file is late");
	if (avif_pays_until(&g, 5000) >= avif_pays_until(&g, 6000))
		fail("a longer lossless file isn't worse");
	if (!lossless_may_fit(&g, 3000) || lossless_may_fit(&g, 1000) || !fewer_colors_may_fit(&g, 3000, 8000) || fewer_colors_may_fit(&g, 3000, 9000))
		fail("a wrong choice of files after an AVIF file");
	/* The guess for a picture that repeats is too large. */
	g.repeats = 1;
	if (!lossless_may_fit(&g, 600) || lossless_may_fit(&g, 400))
		fail("a wrong choice of files after an AVIF file with a pattern");
	g.repeats = 0;
	g.smooth = 1;
	/* Nobody tries fewer colors here, so this is only about the exact file. */
	const uint32_t most = avif_pays_until(&g, 12000);
	if (most < 9999 || most > 10000)
		fail("an exact file of 12000 bytes counts from an AVIF file of %u bytes on", most);
	if (fewer_colors_may_fit(&g, 3000, 5000))
		fail("fewer colors in a smooth picture, next to an AVIF file");
}

int
main(void)
{
	large_page();
	both_files();
	fewer_colors();
	next_to_avif();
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
