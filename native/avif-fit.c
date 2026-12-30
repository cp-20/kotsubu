/* Few files need this, so it's short and not fast. */
#include "avif-fit.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>

/* If n samples become `to`, where the middle of a new one is between them */
static double
middle(int new, int n, int to)
{
	const double at = (new + .5) * n / to - .5;
	return at < 0 ? 0 : at > n - 1 ? n - 1 : at;
}

/* The first one that counts for a new one. Others follow as long as they have a share. */
static int
first_old(int new, int n, int to)
{
	return to < n ? (int64_t) new * n / to : (int) middle(new, n, to);
}

static double
share(int old, int new, int n, int to)
{
	if (to >= n)
		return 1 - fabs(middle(new, n, to) - old);
	const double wide = (double) n / to;
	return (fmin(old + 1, (new + 1) * wide) - fmax(old, new * wide)) / wide;
}

static void
add_row(const uint8_t *row, int w, float *sums, int to_w, int bytes, double weight)
{
	for (int x = 0; x < to_w; x++) {
		double sum = 0, part;
		for (int i = first_old(x, w, to_w); i < w && (part = share(i, x, w, to_w)) > 0; i++)
			sum += part * (bytes > 1 ? ((const uint16_t *) row)[i] : row[i]);
		sums[x] += weight * sum;
	}
}

int
fit_samples(const uint8_t *from, int from_stride, int w, int h, uint8_t *to, int to_stride, int to_w, int to_h, int bytes)
{
	float *const sums = malloc(to_w * sizeof(float));
	if (!sums)
		return 0;
	for (int y = 0; y < to_h; y++) {
		uint8_t *const row = to + y * to_stride;
		double part;
		memset(sums, 0, to_w * sizeof(float));
		for (int i = first_old(y, h, to_h); i < h && (part = share(i, y, h, to_h)) > 0; i++)
			add_row(from + i * from_stride, w, sums, to_w, bytes, part);
		for (int x = 0; x < to_w; x++) {
			const int sample = sums[x] + .5f;
			if (bytes > 1)
				((uint16_t *) row)[x] = sample;
			else
				row[x] = sample;
		}
	}
	free(sums);
	return 1;
}
