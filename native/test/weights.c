/* The tables of weights from lanczos.c and areas.c against the kernels in
 * floating point. The proofs in formulas.mjs are about any weights with a few
 * properties. That real ones have these is checked here. */
#include "../areas.h"
#include "weights.h"

enum { ONE = 1 << 14 };            /* the largest sum of all weights */

static Error errors;               /* of the sum of the first weights, however many */
static double absolute;            /* the largest sum of absolute weights for each unit of their own sum */

/* The weight of each source sample for a new one */
static int *
gather(const Pair *pairs, int count, int from, const char *name)
{
	int *const weights = calloc(from, sizeof(*weights));
	for (int i = 0; i < 2 * count; i++) {
		const int at = pairs[i / 2].offset + i % 2, weight = pairs[i / 2].weight[i % 2];
		if (at < 0 || at >= from + !weight)
			fail("%s: a weight for sample %d", name, at);
		else if (weight)
			weights[at] += weight;
	}
	return weights;
}

/* The new sample to look at after this one. If there are many, that's only
 * the first and the last ones, and some between them. */
static int
following(int i, int to)
{
	return i < 20 || i >= to - 20 ? i + 1 : smaller(i + 1 + some(to / 20), to - 20);
}

/* Weights are the differences of rounded sums. So the first ones always have
 * the nearest sum to the exact one, and all of them have the sum `one`. */
static void
check_lanczos(int from, int to, int num, int den, double before, int one)
{
	char name[120];
	snprintf(name, sizeof(name), "Lanczos, %d samples to %d, step %d/%d, %.1f in front, sum %d", from, to, num, den, before, one);
	const double step = (double) num / den;
	const Lanczos axis = lanczos_axis(from, to, num, den, before, one);
	Pair *table;
	const int pairs = lanczos_table(&axis, &table);
	double *const want = malloc(from * sizeof(*want));
	for (int i = 0; i < to; i = following(i, to)) {
		int *const got = gather(table + i * pairs, pairs, from, name), sum = 0, all = 0;
		double exact = 0;
		lanczos_weights(want, from, (i + .5 - before) * step - .5, step);
		for (int j = 0; j < from; j++) {
			sum += got[j];
			all += abs(got[j]);
			exact += one * want[j];
			if (add_error(&errors, sum - exact) > .5 + 1e-6)
				fail("%s: the weights up to sample %d have the sum %d for %d, not %.3f", name, j, sum, i, exact);
		}
		if (sum != one)
			fail("%s: the weights for %d have the sum %d", name, i, sum);
		/* No sum of products overflows then. */
		if (all > 2 * ONE)
			fail("%s: the absolute weights for %d have the sum %d", name, i, all);
		absolute = fmax(absolute, (double) all / one);
		free(got);
	}
	free(want);
	free(table);
}

/* Means are divided by the sum of the weights. It is the same for all new
 * samples if the weights are exact. */
static void
check_areas(int from, int to, int grid, int most)
{
	char name[120];
	snprintf(name, sizeof(name), "%s, %d samples to %d, sums up to %d", grid ? "points" : "areas", from, to, most);
	const Areas axis = areas_axis(from, to, grid, most);
	Pair *table;
	const int pairs = areas_table(&axis, &table), exact = most >= from;
	double *const want = malloc(from * sizeof(*want));
	for (int i = 0; i < to; i = following(i, to)) {
		int *const got = gather(table + i * pairs, pairs, from, name), sum = 0;
		/* How much the mean of black and white samples can be wrong */
		double wrong = 0;
		area_weights(want, from, to, grid, i);
		for (int j = 0; j < from; j++)
			sum += got[j];
		for (int j = 0; j < from; j++)
			wrong += fabs((double) got[j] / sum - want[j]) / 2;
		if (sum < 1 || sum > most || (exact && sum != areas_sum(&axis)))
			fail("%s: the weights for %d have the sum %d, not %d", name, i, sum, areas_sum(&axis));
		if (wrong > (exact ? 1e-9 : areas_fit(from, to) ? 1 / 190. : 1))
			fail("%s: the weights for %d change a mean by %.5f", name, i, wrong);
		free(got);
	}
	free(want);
	free(table);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 5000);
	for (int i = 0; i < n; i++) {
		const int from = 1 + some(i % 100 ? 60 : MOST_SAMPLES), to = 1 + some(some(4) ? from : (from + 9) / 10);
		check_areas(from, to, some(2), (int[]) { ONE, 257, 254 }[some(3)]);
		/* resize.c: the last sample can be partly behind the picture. */
		check_lanczos(from, to, 8 * from - some(8), 8 * to, 0, ONE);
		/* planes.c: one sample for `per` pixels, and colors with half the size,
		 * of which the first one can be partly in front of the picture. */
		const int color = some(2), per = 1 << some(5);
		check_lanczos((from + per - 1) / per, color ? (to + 1) / 2 : to, from * (1 + color), per * to, color && to % 2 && some(2) ? .5 : 0,
			(int[]) { ONE, 14071, 14392 }[some(3)]);
	}
	printf("weights: %d tables, sums up to %.5f wrong, absolute weights up to %.3f times as large\n", 3 * n, errors.most, absolute);
	return finish();
}
