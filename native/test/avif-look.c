/* The quality for an AVIF picture has to be the lowest one with which the guess is good enough. look.c in this folder checks what the guess is made of. */
#include <math.h>
#include "check.h"
#include "../avif-look.c"

/* How often each way was taken */
static int least, between, highest, drawings;

static void
check(void)
{
	const int width = 1 + some(300), height = 1 + some(300), halved = some(2), animated = !some(3), usual = some(4) ? 56 + some(44) : 1 + some(99);
	const enum LookInput input = some(2) ? LOOK_RGBA : halved ? LOOK_HALVED : LOOK_WHOLE;
	const size_t blocks = (size_t) ((width + 15) & ~15) * ((height + 15) & ~15), size = input == LOOK_RGBA ? 4 * (size_t) width * height : halved ? blocks / 2 * 3 : 3 * blocks;
	uint8_t *const data = malloc(size);
	const int noise = 1 << some(8), busy = 1 + some(100);
	for (size_t i = 0; i < size; i++)
		data[i] = i / 50 % 100 < (size_t) busy ? some(noise) : 128;
	const enum Effort effort = some(3);
	const Looks l = { data, input, width, height, input != LOOK_RGBA, { NULL } };
	const int quality = avif_quality(&l, halved, animated, effort, usual);
	Look look;
	find_look(&look, &l);
	const int drawn = !animated && av1_is_drawn(&(Av1Picture) { .rgba = input == LOOK_RGBA ? data : NULL, .planes = { data }, .stride = input == LOOK_RGBA ? 4 * width : (width + 15) & ~15 }, width, height, 0);
	const float target = 75 + (animated && !halved ? 3 : drawn && effort == EFFORT_FAST ? 1.5f : 0);
	const int first = drawn && (width / 16) * (height / 16) >= 80 ? 45 : 55, most = animated ? usual : halved ? 74 : 80;
	if (!look.known || most <= first) {
		if (quality != usual)
			fail("%d x %d: quality %d instead of %d", width, height, quality, usual);
	}
	else {
		if (quality < first || quality > most)
			fail("%d x %d: quality %d of at most %d", width, height, quality, most);
		else if (quality < most && avif_points(&look, halved, animated, drawn, quality) < target)
			fail("%d x %d, halved %d: quality %d of at most %d is too low", width, height, halved, quality, most);
		else if (quality > first && avif_points(&look, halved, animated, drawn, quality - 1) >= target)
			fail("%d x %d, halved %d: quality %d is too high", width, height, halved, quality);
		drawings += drawn;
		quality == first ? least++ : quality < most ? between++ : highest++;
	}
	free(data);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 300);
	for (int i = 0; i < 4 * n; i++)
		check();
	if (n >= 20 && (least < n / 10 || between < n / 10 || highest < n / 10 || drawings < n / 10))
		fail("some ways are too rare: %d, %d, %d, %d", least, between, highest, drawings);
	printf("the look of AVIF: %d pictures\n", 4 * n);
	return finish();
}
