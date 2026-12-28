/* The tables of weights from lanczos.c and areas.c against the kernels in
 * floating point. The proofs in formulas.mjs are about any weights with a few
 * properties. That real ones have these is checked here. */
#include "../areas.h"
#include "../resize.h"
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
check_lengths(Lanczos usual, int samples, int side, double before, int even)
{
	char name[160];
	const int from = usual.from, to = usual.to, one = usual.one;
	const double step = usual.step * side;
	snprintf(name, sizeof(name), "%d lobes, %d samples in blocks of %d to %d, step %f, %.1f in front, sum %d%s", usual.lobes, samples, side, to, step, before, one, even ? ", even" : "");
	const Lanczos axis = even ? even_pairs(usual) : usual;
	Pair *table;
	const int pairs = lanczos_table(&axis, &table);
	/* span_of() only looks at the first and the last kernel of a strip.
	 * Check all the starts, including those between the samples below. */
	for (int i = 0, previous = 0; even && i < to; i++) {
		const int start = table[i * pairs].offset;
		if (start < previous || start % 2 || start > from + from % 2 - 2 * pairs)
			fail("%s: kernel %d begins at %d after %d", name, i, start, previous);
		previous = start;
		/* The kernels in strips.c only look at the first offset. */
		for (int k = 0; k < pairs; k++) {
			const Pair *const p = &table[i * pairs + k];
			if ((p->weight[0] || p->weight[1]) && p->offset != start + 2 * k)
				fail("%s: pair %d for %d begins at %d, and the first one at %d", name, k, i, p->offset, start);
		}
	}
	double *const want = malloc(samples * sizeof(*want));
	for (int i = 0; i < to; i = following(i, to)) {
		int *const got = gather(table + i * pairs, pairs, from, name), sum = 0, all = 0;
		double exact = 0;
		block_weights(want, samples, side, (i + .5 - before) * step - .5, step, usual.lobes);
		for (int j = 0; j < from; j++) {
			sum += got[j];
			all += abs(got[j]);
			for (int k = block_start(samples, side, from, j); k < block_start(samples, side, from, j + 1); k++)
				exact += one * want[k];
			if (add_error(&errors, sum - exact) > .5 + 1e-6)
				fail("%s: the weights up to sample %d have the sum %d for %d, not %.3f", name, j, sum, i, exact);
		}
		if (sum != one)
			fail("%s: the weights for %d have the sum %d", name, i, sum);
		/* No sum of products overflows then. */
		if (all > 1.6 * one + pairs)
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
		/* column_in_order() only looks at the first offset. */
		for (int k = 1; !grid && k < pairs; k++) {
			const Pair *const p = table + i * pairs;
			if ((p[k].weight[0] || p[k].weight[1]) && p[k].offset != p->offset + 2 * k)
				fail("%s: pair %d for %d begins at %d, and the first one at %d", name, k, i, p[k].offset, p->offset);
		}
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

/* Rows with translucent pixels can add 1 too much to alpha. All of them together may add at most 3/8 for each weight:
 * then alpha is less than 255.5 and never becomes 256, see resize_finish in formulas.mjs. This looks at all heights
 * that resize.c reduces like this. Rows have at least the weight 3, except for both ends of a new one. */
static void
check_alpha(void)
{
	enum { CLEAR_MOST = 254 };
	for (int from = 2; from <= MOST_SAMPLES; from++)
		for (int to = 1; to < from; to++)
			for (int grid = 0; grid < 2; grid++) {
				if (!grid && !areas_fit(from, to))
					continue;
				const Areas axis = areas_axis(from, to, grid, CLEAR_MOST);
				/* Each of both ends can be rounded by half. */
				const int least = axis.points ? axis.whole / 2 : axis.whole, sum = axis.points ? 2 * axis.whole : axis.whole * from / to - 1;
				const int most_rows = 2 + sum / least;
				if (least < 3 || 3 * (long) sum < 8 * (long) most_rows || (axis.points ? sum : axis.whole * from / to) > CLEAR_MOST)
					fail("%d rows to %d: alpha can be rounded to 256", from, to);
			}
}

/* Both kernels */
static void
check_lanczos(Lanczos usual, int samples, int side, double before, int even)
{
	check_lengths(usual, samples, side, before, even);
	check_lengths(with_lobes(usual, 2), samples, side, before, even);
}

int
main(int argc, char **argv)
{
	check_alpha();
	const int n = rounds(argc, argv, 5000);
	/* For some sizes, such as 27 to 23, a kernel ends exactly at a sample. All calculations have to agree about that. */
	for (int from = 1; from <= 64; from++)
		for (int to = 1; to <= from; to++)
			check_lanczos(lanczos_axis(from, to, from, to, 0, ONE), from, 1, 0, 1);
	/* Colors with half the size have up to twice as many old samples for a new one as their sides say. */
	for (int to = 1; to <= 64; to++)
		check_lanczos(lanczos_axis(MOST_SAMPLES / 2, (to + 1) / 2, 2 * MOST_SAMPLES, 2 * to, 0, ONE), MOST_SAMPLES / 2, 1, 0, 0);
	for (int i = 0; i < n; i++) {
		const int from = 1 + some(i % 100 ? 60 : MOST_SAMPLES), to = 1 + some(some(4) ? from : (from + 9) / 10);
		check_areas(from, to, some(2), (int[]) { ONE, 257, 254 }[some(3)]);
		/* resize.c: the last sample can be partly behind the picture. */
		check_lanczos(lanczos_axis(from, to, 8 * from - some(8), 8 * to, 0, ONE), from, 1, 0, some(2));
		/* Blocks have a larger sum, but there are at least two of them for each new sample. */
		const PixelBlock block = resize_block(from, from, to, to);
		check_lanczos(blocks_axis(from, to, some(8), block.w, block.one), from, block.w, 0, 1);
		/* planes.c: one sample for `per` pixels, and colors with half the size,
		 * of which the first one can be partly in front of the picture. */
		const int color = some(2), per = 1 << some(5);
		const double before = color && to % 2 && some(2) ? .5 : 0;
		const int all = (from + per - 1) / per;
		check_lanczos(lanczos_axis(all, color ? (to + 1) / 2 : to, from * (1 + color), per * to, before, (int[]) { ONE, 14071, 14392, 19077, 18651 }[some(5)]), all, 1, before, 0);
	}
	printf("weights: %d tables, sums up to %.5f wrong, absolute weights up to %.3f times as large\n", 7 * n, errors.most, absolute);
	return finish();
}
