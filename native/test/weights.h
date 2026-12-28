/* The kernels of the resizers by their definition, in floating point: the
 * weights of all source samples for a new one */
#pragma once
#include "check.h"

static inline double
sinc(double x)
{
	return fabs(x) < 1e-12 ? 1 : sin(M_PI * x) / (M_PI * x);
}

/* The kernel with three lobes, or the short one with two */
static inline double
kernel_at(double x, int lobes)
{
	const double u = fabs(x) - 1;
	return fabs(x) < lobes + 1e-12 ? sinc(x) * sinc(x / 3) + (lobes == 2 && u > 0 ? u * u * (1 - u) / 5 : 0) : 0;
}

/* The new sample has its center there and `step` samples of the source to
 * itself. */
static inline void
lanczos_weights(double *w, int from, double center, double step, int lobes)
{
	const double scale = fmax(step, 1);
	double sum = 0;
	for (int j = 0; j < from; j++) {
		const double x = (j - center) / scale;
		sum += w[j] = kernel_at(x, lobes);
	}
	for (int j = 0; j < from; j++)
		w[j] /= sum;
}

/* The same for large reductions: all samples in a block of n count like its middle. The blocks are around
 * the middle of all samples, so both ends of the first and the last one can stick out equally far. */
static inline void
block_weights(double *w, int from, int n, double center, double step, int lobes)
{
	const double scale = fmax(step, 1);
	const int count = (from + n - 1) / n, blocks = n % 2 && count % 2 != from % 2 ? count + 1 : count, out = (blocks * n - from) / 2;
	double sum = 0;
	for (int j = 0; j < from; j++) {
		const int block = (j + out) / n, start = block ? block * n - out : 0, end = smaller(from, (block + 1) * n - out);
		const double middle = (start + end - 1) / 2.;
		const double x = (middle - center) / scale;
		sum += w[j] = kernel_at(x, lobes);
	}
	for (int j = 0; j < from; j++)
		w[j] /= sum;
}

/* So many samples are a block, so that at least two blocks remain for each new sample. It is odd for an odd number. */
static inline int
usual_block(int from, int to)
{
	const int most = from < 4 * to ? 1 : smaller(from / (2 * to), 11);
	return from % 2 && most % 2 == 0 ? most - 1 : most;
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

/* How much rounding the weights may change these results. The definitions in
 * native/proofs/Spec/Resize.lean have the same rules. A sum of the first
 * Lanczos weights, however many, is wrong by at most half a unit of 1 / 2^14,
 * so each step from one sample to the next one counts at most so much. An area
 * average only has rounded weights for rows, for the first and the last one. */
static inline double *
slack(const double *src, int w, int h, int channels, const double *x, int out_w, const double *y, int out_h, int lanczos)
{
	double *const out = calloc((size_t) out_h * out_w * channels, sizeof(double));
	for (int down = 0; down < 2; down++) {
		if (!down && !lanczos)
			continue;
		/* Samples along the axis whose weights are rounded, and lines of them */
		const int n = down ? h : w, lines = down ? w : h, to = down ? out_h : out_w;
		const double *const along = down ? y : x, *const other = down ? x : y;
		const int step = channels * (down ? w : 1), next = channels * (down ? 1 : w);
		for (int i = 0; i < to; i++) {
			int first = n, last = -1;
			for (int j = 0; j < n; j++)
				if (along[i * n + j] != 0) {
					first = smaller(first, j);
					last = j;
				}
			for (int line = 0; line < lines; line++)
				for (int c = 0; c < channels; c++) {
					const double *const p = src + line * next + c;
					double steps = 0, low = p[first * step], high = low;
					for (int j = first + 1; j <= last; j++) {
						steps += fabs(p[j * step] - p[(j - 1) * step]);
						low = fmin(low, p[j * step]);
						high = fmax(high, p[j * step]);
					}
					const double most = lanczos ? steps / (1 << 14) : (high - low) / 190;
					for (int k = 0; most > 0 && k < (down ? out_w : out_h); k++)
						out[(down ? i * out_w + k : k * out_w + i) * channels + c] += fabs(other[k * lines + line]) * most;
				}
		}
	}
	return out;
}
