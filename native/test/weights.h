/* The kernels of the resizers by their definition, in floating point: the
 * weights of all source samples for a new one */
#pragma once
#include "check.h"

static inline double
sinc(double x)
{
	return fabs(x) < 1e-12 ? 1 : sin(M_PI * x) / (M_PI * x);
}

/* The new sample has its center there and `step` samples of the source to
 * itself. */
static inline void
lanczos_weights(double *w, int from, double center, double step)
{
	const double scale = fmax(step, 1);
	double sum = 0;
	for (int j = 0; j < from; j++) {
		const double x = (j - center) / scale;
		sum += w[j] = fabs(x) < 3 + 1e-12 ? sinc(x) * sinc(x / 3) : 0;
	}
	for (int j = 0; j < from; j++)
		w[j] /= sum;
}

/* The average for new sample i. grid: take only the samples below the centers
 * of both halves if the reduction is larger than two. A center between two
 * samples takes half of each. */
static inline void
area_weights(double *w, int from, int to, int grid, int i)
{
	const double step = (double) from / to, start = i * step, end = start + step;
	memset(w, 0, from * sizeof(*w));
	for (int j = floor(start + 1e-9); j < ceil(end - 1e-9); j++) {
		if (!grid || from <= 2 * to) {
			w[j] = (fmin(end, j + 1) - fmax(start, j)) / step;
			continue;
		}
		for (int k = 1; k < 4; k += 2) {
			const double at = start + step * k / 4;
			if (fabs(at - round(at)) < 1e-9)
				w[j] += j == lround(at) || j == lround(at) - 1 ? 0.25 : 0;
			else
				w[j] += j == floor(at) ? 0.5 : 0;
		}
	}
}

/* The height that keeps the shape of a picture */
static inline int
usual_height(int w, int h, int out_w)
{
	return smaller((2 * h * out_w + w) / (2 * w) + (2 * h * out_w < w), h);
}

/* Reduce a picture with `channels` values per pixel. x and y hold the
 * weights for each new column and row. */
static inline double *
weigh(const double *src, int w, int h, int channels, const double *x, int out_w, const double *y, int out_h)
{
	double *const rows = calloc((size_t) h * out_w * channels, sizeof(double));
	double *const out = calloc((size_t) out_h * out_w * channels, sizeof(double));
	for (int v = 0; v < h; v++)
		for (int i = 0; i < out_w; i++)
			for (int u = 0; u < w; u++)
				if (x[i * w + u] != 0)
					for (int c = 0; c < channels; c++)
						rows[(v * out_w + i) * channels + c] += x[i * w + u] * src[(v * w + u) * channels + c];
	for (int i = 0; i < out_h; i++)
		for (int v = 0; v < h; v++)
			if (y[i * h + v] != 0)
				for (int u = 0; u < out_w * channels; u++)
					out[i * out_w * channels + u] += y[i * h + v] * rows[v * out_w * channels + u];
	free(rows);
	return out;
}
