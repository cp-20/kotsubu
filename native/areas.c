#include "areas.h"
#include <stdlib.h>

Areas
areas_axis(int src, int dst, int grid, int most)
{
	Areas a = { .src = src, .dst = dst };
	const int divisor = common_divisor(src, dst), parts = src / divisor;
	if (grid && src > 2 * dst) {
		a.points = 2;
		a.whole = most / 4 * 2;
	}
	else if (parts <= most)
		a.whole = most / parts * (dst / divisor);
	else
		/* Both ends can be rounded up. */
		a.whole = (most - 1) * dst / src;
	return a;
}

int
areas_start(const Areas *a, int i)
{
	return i * a->src / a->dst;
}

int
areas_end(const Areas *a, int i)
{
	return ((i + 1) * a->src + a->dst - 1) / a->dst;
}

/* Twice the number of points before this place in a new sample, whose length
 * is src. A point which lies there belongs to both sides. */
static int
points_before(const Areas *a, int place)
{
	const int t = place * a->points, rest = t % a->src * 2;
	return 2 * (t / a->src) + (rest > a->src ? 2 : rest == a->src);
}

int
areas_weight(const Areas *a, int i, int j)
{
	/* A source sample has the length dst. */
	const int start = j * a->dst - i * a->src, end = start + a->dst;
	const int from = start > 0 ? start : 0, to = end < a->src ? end : a->src;
	if (from >= to)
		return 0;
	if (a->points)
		return (points_before(a, to) - points_before(a, from)) * (a->whole / 2);
	return ((to - from) * a->whole + a->dst / 2) / a->dst;
}

int
areas_sum(const Areas *a)
{
	return a->points ? a->points * a->whole : a->whole * a->src / a->dst;
}

int
areas_fit(int src, int dst)
{
	return src <= 64 * dst;
}

/* Write the weights of the source samples of new sample i, leaving out pairs
 * that have none. Returns the number of pairs. */
static int
area_pairs(const Areas *a, int i, Pair *out, int most)
{
	int pairs = 0, open = -1;
	const int end = areas_end(a, i);
	for (int j = areas_start(a, i); j < end; j++) {
		const int weight = areas_weight(a, i, j);
		if (!weight)
			continue;
		if (open < 0 || j > open + 1) {
			open = j;
			pairs++;
			if (out)
				out[pairs - 1] = (Pair) { .offset = j };
		}
		if (out)
			out[pairs - 1].weight[j - open] = weight;
	}
	if (out)
		for (int k = pairs; k < most; k++)
			out[k] = (Pair) { .offset = out[0].offset };
	return pairs;
}

int
areas_table(const Areas *a, Pair **out)
{
	int most = 0;
	for (int i = 0; i < a->dst; i++) {
		const int n = area_pairs(a, i, NULL, 0);
		if (n > most)
			most = n;
	}
	if (!(*out = calloc((a->dst + 3 & ~3) * most, sizeof(Pair))))
		return 0;
	for (int i = 0; i < a->dst; i++)
		area_pairs(a, i, *out + i * most, most);
	return most;
}
