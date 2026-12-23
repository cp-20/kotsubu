#include "lanczos.h"
#include <stdlib.h>

int
common_divisor(int a, int b)
{
	while (b) {
		const int rest = a % b;
		a = b;
		b = rest;
	}
	return a;
}

/* sin(pi x) for x from -3 to 3, by its series around the nearest integer */
static double
sine(double x)
{
	const double n = __builtin_rint(x), t = x - n, s = t * t;
	const double y = t * (3.141592653589793 + s * (-5.16771278004997 + s * (2.550164039877345 +
		s * (-.5992645293207921 + s * (.08214588661112823 + s * (-.00737043094571435 + s * .000466302805767612))))));
	return (int) n & 1 ? -y : y;
}

static double
lanczos(double x)
{
	const double t = 3.141592653589793 * x;
	return x > -1e-6 && x < 1e-6 ? 1 : 3 * sine(x) * sine(x / 3) / (t * t);
}

Lanczos
lanczos_axis(int from, int to, int num, int den, double before, int one)
{
	const double step = (double) num / den;
	return (Lanczos) { .from = from, .to = to, .one = one, .step = step, .first = (.5 - before) * step - .5,
		.scale = step > 1 ? step : 1, .period = den / common_divisor(num, den) };
}

static double
center(const Lanczos *a, int i)
{
	return a->first + i * a->step;
}

int
lanczos_start(const Lanczos *a, int i)
{
	const double start = __builtin_ceil(center(a, i) - 3 * a->scale);
	return start > 0 ? start : 0;
}

int
lanczos_end(const Lanczos *a, int i)
{
	const int end = (int) __builtin_floor(center(a, i) + 3 * a->scale) + 1;
	return end < a->from ? end : a->from;
}

/* Write the weights for new sample i, whose entry in the table is out. */
static void
weigh_samples(const Lanczos *a, int i, Pair *out, int pairs)
{
	const int start = lanczos_start(a, i), n = lanczos_end(a, i) - start;
	if (i >= a->period) {
		/* At the edges, a part of the kernel is missing. */
		const int before = i - a->period, step = __builtin_rint(a->period * a->step);
		if (lanczos_start(a, before) == start - step && lanczos_end(a, before) == start - step + n) {
			for (int k = 0; k < pairs; k++) {
				out[k] = out[k - a->period * pairs];
				out[k].offset += step;
			}
			return;
		}
	}
	/* The rounded sums are exact, so flat areas keep their color. */
	const double middle = center(a, i);
	double total = 0, sum = 0;
	for (int j = 0; j < n; j++)
		total += lanczos((start + j - middle) / a->scale);
	int previous = 0;
	for (int k = 0; k < pairs; k++) {
		out[k] = (Pair) { .offset = 2 * k < n ? start + 2 * k : start };
		for (int j = 2 * k; j < 2 * k + 2 && j < n; j++) {
			sum += lanczos((start + j - middle) / a->scale);
			const int next = __builtin_rint(sum / total * a->one);
			out[k].weight[j & 1] = next - previous;
			previous = next;
		}
	}
}

int
lanczos_table(const Lanczos *a, Pair **out)
{
	int most = 0;
	for (int i = 0; i < a->to; i++) {
		const int n = lanczos_end(a, i) - lanczos_start(a, i);
		if (n > most)
			most = n;
	}
	const int pairs = (most + 1) / 2;
	if (!(*out = calloc(((a->to + 3) & ~3) * pairs, sizeof(Pair))))
		return 0;
	for (int i = 0; i < a->to; i++)
		weigh_samples(a, i, *out + i * pairs, pairs);
	return pairs;
}
