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
	const Looks l = { data, input, width, height, input != LOOK_RGBA, { NULL }, 0 };
	const int searched = some(2), quality = avif_quality(&l, halved, animated, effort, searched, usual);
	Look look;
	find_look(&look, &l);
	const int like_drawn = av1_is_drawn(&(Av1Picture) { .rgba = input == LOOK_RGBA ? data : NULL, .planes = { data }, .stride = input == LOOK_RGBA ? 4 * width : (width + 15) & ~15 }, width, height, 0), drawn = !animated && like_drawn;
	const Gain still = effort != EFFORT_SMALL ? (Gain) { 0, 0 } : !searched ? by_small : like_drawn ? by_drawn_search : by_search;
	const int lower = still.steps, less = animated ? 0 : lower;
	const float target = 75 - (animated ? 0 : still.points) + (drawn && effort == EFFORT_FAST ? 1.5f : 0);
	const int first = (drawn && (width / 16) * (height / 16) >= 80 ? 45 : 55) - less, most = (animated ? 73 : halved ? 74 : 80) - less;
	if (!look.known) {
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
	/* On a dense screen, too: the lowest quality that is good enough, from one on that depends on the flat ground, and never more than on others */
	Looks there = l;
	there.dense = 1 + (1 + some(300)) / 100.f;
	const int own = avif_quality(&there, halved, 0, effort, searched, usual);
	const int plain = avif_quality(&l, halved, 0, effort, searched, usual);
	Look seen;
	find_look(&seen, &there);
	const int start = seen.facts[0] > 0.701f ? 40 : seen.facts[0] < 0.499f ? 25 : 0, lowest = (start ? start : least_dense(&seen, 25, 40)) - lower;
	if (!seen.known ? own != usual : own < lowest || own > plain)
		fail("%d x %d, density %.2f: quality %d, where %d is the lowest", width, height, there.dense, own, lowest);
	for (int q = lowest; seen.known && q <= own; q++)
		if (q < plain && (dense_points(&seen, dense_weights, there.dense, q, av1_step(q, 1, 0)) >= 75 - still.points) != (q == own))
			fail("%d x %d, density %.2f: quality %d instead of %d", width, height, there.dense, own, q);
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
