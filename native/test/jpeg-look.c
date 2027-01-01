/* The quality for a JPEG picture has to be the lowest one with which the guess is good enough, and the color of each pixel is only for pictures that need it. look.c in
 * this folder checks what the guess is made of. */
#include <math.h>
#include "check.h"
#include "../jpeg-look.c"

/* How often each way was taken */
static int least, between, highest, changed;

static void
check(void)
{
	const int width = 1 + some(300), height = 1 + some(300), shared = some(3), most_shared = (const int[]) { 0, 76, 82 }[some(3)], usual = 1 + some(100);
	const enum LookInput input = some(2) ? LOOK_BGRA : shared ? LOOK_HALVED : LOOK_WHOLE;
	const size_t blocks = (size_t) ((width + 15) & ~15) * ((height + 15) & ~15), size = input == LOOK_BGRA ? 4 * (size_t) width * height : shared ? blocks / 2 * 3 : 3 * blocks;
	uint8_t *const data = malloc(size);
	const int noise = 1 << some(9), busy = 1 + some(100);
	for (size_t i = 0; i < size; i++)
		data[i] = i / 50 % 100 < (size_t) busy ? some(noise) : 128;
	const Looks l = { data, input, width, height, input != LOOK_BGRA, { NULL }, 0 };
	int halved = shared != 0;
	const int before = halved, quality = jpeg_quality(&l, &halved, most_shared, usual);
	Look look;
	find_look(&look, &l);
	if (!look.known) {
		if (quality != usual || halved != before)
			fail("%d x %d: quality %d instead of %d", width, height, quality, usual);
		free(data);
		return;
	}
	if (halved != before) {
		changed++;
		if (!before || !most_shared)
			fail("%d x %d: other colors than those that it has to have", width, height);
		for (int q = 60; q <= most_shared; q++)
			if (jpeg_points(&look, 1, 1, q) >= 75)
				fail("%d x %d: the color of each pixel, but one for 2 x 2 is good enough at %d", width, height, q);
	}
	const int most = halved && most_shared ? most_shared : 88;
	if (quality < 60 || quality > most)
		fail("%d x %d: quality %d of at most %d", width, height, quality, most);
	else if (quality < most && jpeg_points(&look, halved, 1, quality) < 75)
		fail("%d x %d, halved %d: quality %d of at most %d is too low", width, height, halved, quality, most);
	else if (quality == most && most < 88 && jpeg_points(&look, 1, 1, most) < 75)
		fail("%d x %d: one color for 2 x 2 pixels isn't good enough", width, height);
	for (int q = 60; q < quality; q++)
		if (jpeg_points(&look, halved, 1, q) >= 75)
			fail("%d x %d, halved %d: quality %d is too high", width, height, halved, quality);
	quality == 60 ? least++ : quality < most ? between++ : highest++;
	/* On a dense screen, too: the lowest quality that is good enough, from one on that depends on the flat ground, and never more than on others */
	Looks there = l;
	there.dense = 1 + (1 + some(300)) / 100.f;
	int now = before;
	const int own = jpeg_quality(&there, &now, most_shared, usual);
	if (now != before)
		fail("the colors changed for a dense screen");
	const int first = look.known ? good_enough(&look, before, 88) : 0, plain = first > 88 ? 88 : first;
	Look seen;
	find_look(&seen, &there);
	const int start = seen.facts[0] > 0.701f ? 40 : seen.facts[0] < 0.499f ? 20 : 0, lowest = start ? start : least_dense(&seen, 20, 40);
	if (!seen.known ? own != usual : own < lowest || own > plain)
		fail("%d x %d, density %.2f: quality %d, where %d is the lowest", width, height, there.dense, own, lowest);
	for (int q = lowest; seen.known && q <= own; q++)
		if (q < plain && (jpeg_points(&seen, before, there.dense, q) >= 75) != (q == own))
			fail("%d x %d, density %.2f: quality %d instead of %d", width, height, there.dense, own, q);
	free(data);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 300);
	for (int i = 0; i < 4 * n; i++)
		check();
	if (n >= 20 && (least < n / 20 || between < n / 20 || highest < n / 20 || changed < n / 20))
		fail("some ways are too rare: %d, %d, %d, %d", least, between, highest, changed);
	printf("the look of JPEG: %d pictures\n", 4 * n);
	return finish();
}
