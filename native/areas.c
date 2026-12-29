#include "areas.h"
#include <stdlib.h>

/* The limits in this file are never reached. But that takes facts about
 * divisions, which are hard to prove. The safety of memory and the 16 bits of
 * sums rely on the limits. */

Areas
areas_axis(int src, int dst, int most)
{
	Areas a = { .src = src, .dst = dst, .most = most };
	const int divisor = common_divisor(src, dst), parts = src / divisor;
	int whole;
	if (most < MOST_SAMPLES && src > AREA_ROWS * dst) {
		a.points = AREA_ROWS;
		whole = most / AREA_ROWS;
	}
	else if (parts <= most)
		whole = most / parts * (dst / divisor);
	else
		/* Both ends can be rounded up. */
		whole = (most - 1) * dst / src;
	a.whole = between(1, whole, most);
	return a;
}

Window
areas_window(const Areas *a, int i)
{
	const int end = between(1, ((i + 1) * a->src + a->dst - 1) / a->dst, a->src);
	return (Window) { between(0, i * a->src / a->dst, end - 1), end };
}

/* The number of points before this place in a new sample, whose length is src.
 * A point which lies there comes behind it. */
static int
points_before(const Areas *a, int place)
{
	/* Point k is at (2 * k + 1) * src / (2 * points). */
	return ((2 * a->points * place - 1) / a->src + 1) / 2;
}

int
areas_weight(const Areas *a, int i, int j, int sum)
{
	/* A source sample has the length dst. */
	const int start = j * a->dst - i * a->src, end = start + a->dst;
	/* Nearly all samples are complete, and a division takes long. */
	if (!a->points && start >= 0 && end <= a->src)
		return between(0, a->whole, a->most - sum);
	const int from = start > 0 ? start : 0, to = end < a->src ? end : a->src;
	if (from >= to)
		return 0;
	const int weight = a->points ? (points_before(a, to) - points_before(a, from)) * a->whole
		: ((to - from) * a->whole + a->dst / 2) / a->dst;
	return between(0, weight, a->most - sum);
}

int
areas_sum(const Areas *a)
{
	return between(1, a->points ? a->points * a->whole : a->whole * a->src / a->dst, a->most);
}

/* Write the weights of the source samples of new sample i, leaving out pairs
 * that have none. Returns the number of pairs. */
static int
area_pairs(const Areas *a, int i, Pair *out, int most)
PROMISE(
	needs(object(a, sizeof(*a)) && AREAS(*a) && i >= 0 && i < a->dst)
	needs(out == NULL || (most >= 1 && most <= MOST_PAIRS && object(out, sizeof(Pair) * most)))
	writes(IF_ANY(out))
	gives(returned >= 0 && returned <= MOST_PAIRS)
	gives(!out || !returned || out[0].weight[0] > 0)
)
{
	int pairs = 0, open = -1, sum = 0;
	const Window window = areas_window(a, i);
	for (int j = window.start; j < window.end; j++)
	LOOP(
		writes(j, pairs, open, sum; IF_ANY(out))
		keeps(j >= window.start && j <= window.end && sum >= 0 && sum <= a->most && (out == NULL || pairs <= most))
		keeps(open < 0 ? open == -1 && pairs == 0 : pairs >= 1 && pairs <= MOST_PAIRS && open < j && 2 * (pairs - 1) <= open)
		keeps(!out || !pairs || out[0].weight[0] > 0)
		lessens(window.end - j)
	)
	{
		const int weight = areas_weight(a, i, j, sum);
		if (!weight)
			continue;
		sum += weight;
		if (open < 0 || j > open + 1) {
			/* There is always room for as many as were counted before. */
			if (out && pairs == most)
				break;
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
		LOOP(
			writes(k, whole(out))
			keeps(k >= pairs && k <= most && (!pairs || out[0].weight[0] > 0))
			lessens(most - k)
		)
			out[k] = (Pair) { .offset = out[0].offset };
	return pairs;
}

/* The number of pairs for new sample i. Of the samples below a whole area, only the first one and the last
 * one can have no weight. */
static int
count_pairs(const Areas *a, int i)
PROMISE(
	needs(object(a, sizeof(*a)) && AREAS(*a) && i >= 0 && i < a->dst)
	writes()
	gives(returned >= 0 && returned <= MOST_PAIRS)
)
{
	if (a->points)
		return area_pairs(a, i, NULL, 0);
	const Window window = areas_window(a, i);
	const int first = window.start + !areas_weight(a, i, window.start, 0);
	const int end = window.end - (window.end > first && !areas_weight(a, i, window.end - 1, 0));
	return (end - first + 1) / 2;
}

int
areas_table(const Areas *a, Pair **out)
{
	int most = 1;
	for (int i = 0; i < a->dst; i++)
	LOOP(
		writes(i, most)
		keeps(i >= 0 && i <= a->dst && most >= 1 && most <= MOST_PAIRS)
		lessens(a->dst - i)
	)
	{
		const int n = count_pairs(a, i);
		if (n > most)
			most = n;
	}
	/* There are never more: see Weights in proofs/Claims.lean. Memory relies on this line. */
	const int limit = PLAN_AREA_EACH(a->src / a->dst);
	most = most < limit ? most : limit;
	grows(PADDED(a->dst), most, a->dst + 3, limit);
	Pair *const table = calloc(planned_each(product(PADDED(a->dst), most), sizeof(Pair), PLAN_AREA_PAIRS(a->dst, a->src / a->dst)));
	*out = table;
	if (!table)
		return 0;
	for (int i = 0; i < a->dst; i++)
	COUNTS(i, a->dst, whole(table))
		area_pairs(a, i, table + line_start(i, PADDED(a->dst), most), most);
	return most;
}
