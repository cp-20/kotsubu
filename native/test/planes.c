/* planes.c against the kernel in floating point */
#include "../planes.h"
#include "weights.h"

enum Kind { FLAT, SMOOTH, BLACK_AND_WHITE, NOISE, KINDS };

/* The number of samples for this many pixels */
static int
samples(const Side *s, int pixels)
{
	return (pixels * s->samples + s->per - 1) / s->per;
}

static Error errors[5];            /* for each range */
static int windows;

/* Pass the source rows in groups. Only those which are still necessary are
 * there, in a block of exactly that size. */
static void
reduce(Plane *p, const uint8_t *src, int w, int h, const char *name)
{
	const int window = plane_window(p), stride = w + 15;
	windows += window > 1;
	for (int first = 0, end = 0; end < h;) {
		end = smaller(end + 1 + some(17), h);
		uint8_t *const rows = malloc((size_t) stride * (end - first + 1));
		memset(rows, 200, (size_t) stride * (end - first + 1));
		for (int y = first; y < end; y++)
			memcpy(rows + (y - first) * stride, src + y * w, w);
		plane_rows(p, rows, stride, first, end);
		free(rows);
		const int next = plane_next(p);
		if (next < first)
			fail("%s: needs row %d again", name, next);
		if (end < h && end - next >= window)
			fail("%s: row %d and %d are both needed, but the window has %d", name, next, end, window);
		first = smaller(next, end);
	}
}

/* The weights for each new sample along an axis. With half the size, there is a
 * new sample for two pixels. flip: the result starts at the other end of the
 * picture, which can be in the middle of its last sample. */
static double *
axis(const Side *s, int from, int to, int half, int flip, int lobes)
{
	double *const w = malloc((size_t) from * to * sizeof(double));
	const double extent = (double) s->before * s->samples / s->per, step = extent / s->after * (half ? 2 : 1);
	for (int i = 0; i < to; i++) {
		const double at = (i + 0.5) * step;
		lanczos_weights(w + i * from, from, (flip ? extent - at : at) - 0.5, step, lobes);
	}
	return w;
}

/* An exact sample in the range of the result */
static double
in_range(double sample, enum Range range)
{
	switch (range) {
	case FROM_BRIGHTNESS: return fmin(fmax((sample - 16) * 255 / 219, 0), 255);
	case FROM_COLORS: return fmin(fmax(128 + (sample - 128) * 255 / 224, 0), 255);
	case WEBP_BRIGHTNESS: return fmin(fmax(16 + sample * 219 / 255, 16), 235);
	case WEBP_COLORS: return fmin(fmax(128 + (sample - 128) * 224 / 255, 0), 255);
	default: return fmin(fmax(sample, 0), 255);
	}
}

static void
check(Side x, Side y, int half, enum Range range, int orientation, int lobes)
{
	const enum Kind kind = some(KINDS);
	const int w = samples(&x, x.before), h = samples(&y, y.before);
	const int new_w = half ? (x.after + 1) / 2 : x.after, new_h = half ? (y.after + 1) / 2 : y.after;
	/* The result with its orientation, in complete macroblocks */
	const int turned = orientation >= 5, out_w = turned ? new_h : new_w, out_h = turned ? new_w : new_h;
	const int block = half ? 8 : 16, stride = (out_w + block - 1) / block * block, rows = (out_h + block - 1) / block * block;
	char name[200];
	snprintf(name, sizeof(name), "%dx%d (%dx%d samples) to %dx%d%s, range %d, orientation %d, %d lobes, kind %d",
		x.before, y.before, w, h, x.after, y.after, half ? " with half the size" : "", range, orientation, lobes, kind);

	uint8_t *const src = malloc((size_t) w * h), *const out = malloc((size_t) stride * rows);
	double *const in = malloc((size_t) w * h * sizeof(double));
	const int flat = some(256);
	for (int i = 0; i < w * h; i++)
		in[i] = src[i] = kind == FLAT ? flat : kind == SMOOTH ? 3 * (i % w) + 2 * (i / w) : kind == NOISE ? some(256) : 255 * some(2);
	memset(out, 77, (size_t) stride * rows);
	/* This one copies the weights of another one, unless something is different there. Usually that is the same plane. */
	const int change = some(8), wide = 2 * (x.after + y.after) + 32;
	uint8_t *const again = malloc((size_t) wide * wide);
	Side other_x = x, other_y = y;
	other_x.after = change == 5 ? 1 + some(x.after) : x.after;
	other_y.before += change == 6;
	Plane *const other = plane_new(other_x, other_y, change == 1 ? 1 + some(8) : orientation, change == 2 ? !half : half,
		change == 3 ? some(3) : range, change == 7 ? 5 - lobes : lobes, NULL, again, change == 1 || change == 2 || change == 5 ? wide & ~15 : stride);
	Plane *const p = plane_new(x, y, orientation, half, range, lobes, other, out, stride);
	reduce(p, src, w, h, name);
	if (change == 0) {
		reduce(other, src, w, h, name);
		if (memcmp(out, again, (size_t) stride * rows))
			fail("%s: another result with the same weights", name);
	}
	plane_free(other);
	plane_free(p);
	free(again);

	const int mirrored = orientation == 2 || orientation == 3 || orientation == 7 || orientation == 8;
	const int upside_down = orientation == 3 || orientation == 4 || orientation == 6 || orientation == 7;
	double *const across = axis(&x, w, new_w, half, mirrored, lobes), *const down = axis(&y, h, new_h, half, upside_down, lobes);
	double *const want = weigh(in, w, h, 1, across, new_w, down, new_h);
	for (int b = 0; b < rows; b++)
		for (int a = 0; a < stride; a++) {
			const int value = out[b * stride + a];
			if (a >= out_w || b >= out_h) {
				/* The edge is repeated. */
				if (value != out[smaller(b, out_h - 1) * stride + smaller(a, out_w - 1)])
					fail("%s: wrong value %d behind the edge at %d,%d", name, value, a, b);
				continue;
			}
			const double e = in_range(want[turned ? a * new_w + b : b * new_w + a], range);
			/* Flat areas don't change, except for the range. */
			if (add_error(&errors[range], value - e) > (kind != FLAT ? 0.6 : range == JPEG_RANGE ? 1e-6 : 0.51))
				fail("%s: %d at %d,%d, not %.3f", name, value, a, b, e);
		}
	free(src);
	free(in);
	free(out);
	free(across);
	free(down);
	free(want);
}

/* The decoder leaves at least as many samples as the result has, unless the file
 * has less. */
static void
choose_samples(Side *s, int half)
{
	s->samples = 1;
	s->per = 1 << some(5);
	while (s->per > 1 && samples(s, s->before) < (half ? (s->after + 1) / 2 : s->after) && some(20))
		s->per /= 2;
	s->from = samples(s, s->before);
	/* Only the ratio matters. */
	s->samples *= 3;
	s->per *= 3;
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 2500);
	for (int i = 0; i < n; i++) {
		const int most = i % 50 ? 60 : 300, half = some(2);
		Side x = { .before = 1 + some(most) }, y = { .before = 1 + some(most) };
		x.after = 1 + some(x.before);
		y.after = 1 + some(y.before);
		switch (some(4)) {
		case 0:
			/* The size stays, so often nothing is reduced. */
			x.after = x.before;
			y.after = y.before;
			break;
		case 1:
		case 2:
			y.after = usual_height(x.before, y.before, x.after);
		}
		/* Then a plane has a single sample with half the size and without. */
		if (!some(20))
			x.after = y.after = 1;
		choose_samples(&x, half);
		choose_samples(&y, half);
		check(x, y, half, some(5), some(2) ? 1 : 1 + some(8), 2 + some(2));
	}
	printf("planes: %d planes, %d of them reduced, errors up to %.3f (%.3f on average) for JPEG files, and %.3f (%.3f) and %.3f (%.3f) for WebP files\n",
		n, windows, errors[JPEG_RANGE].most, root_mean_square(&errors[JPEG_RANGE]), errors[WEBP_BRIGHTNESS].most,
		root_mean_square(&errors[WEBP_BRIGHTNESS]), errors[WEBP_COLORS].most, root_mean_square(&errors[WEBP_COLORS]));
	return finish();
}
