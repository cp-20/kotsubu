/* The transform for JPEG squares with levels and steps of any size, against the
 * sums of cosines in ITU-T T.81, A.3.3 */
#include "../jpeg-wide.h"
#include <math.h>
#include <stdio.h>
#include <jpeglib.h>
#include "check.h"

void jpeg_idct_islow(j_decompress_ptr, jpeg_component_info *, JCOEFPTR, JSAMPARRAY, JDIMENSION);
void jpeg12_idct_4x4(j_decompress_ptr, jpeg_component_info *, JCOEFPTR, J12SAMPARRAY, JDIMENSION);

static int16_t levels[64];
static uint16_t steps[64];

/* Squares like those of pictures, and others with some levels of any size */
static void
make(int pitch, int n)
{
	const int most = 1 << some(16), wide = some(2), rare = 1 + some(8);
	for (int i = 0; i < pitch * n; i++) {
		levels[i] = some(rare) ? 0 : (int) some(2 * most + 1) - most;
		steps[i] = 1 + some(wide ? 65535 : 255);
	}
	if (!some(4))
		levels[some(pitch * n)] = some(2) ? 32767 : -32768;
}

/* Wave u with n samples, at sample x */
static double
wave(int u, int x, int n)
{
	return u ? cos((2 * x + 1) * u * M_PI / (2 * n)) / 2 : sqrt(1. / 8);
}

/* How far a number between 0 and `most` is from the exact sample */
static double
distance(int given, int x, int y, int pitch, int n, int most)
{
	double v = (most + 1) / 2;
	for (int i = 0; i < n; i++)
		for (int k = 0; k < n; k++)
			v += (double) levels[pitch * i + k] * steps[pitch * i + k] * wave(i, y, n) * wave(k, x, n);
	return fabs(given - fmin(fmax(v, 0), most));
}

static void
check_squares(int count)
{
	/* With sums of 32 bits and of 64 bits */
	Error errors[2] = { 0 };
	int ends = 0;
	for (int i = 0; i < count; i++) {
		const int n = 1 << some(4), pitch = some(2) ? 8 : n, most = some(2) ? 255 : 4095;
		make(pitch, n);
		uint16_t *const out = malloc(sizeof(*out) * n * n);
		wide_samples(levels, steps, pitch, n, most, out);
		double strengths = 0;
		for (int k = 0; k < pitch * n; k++)
			strengths += k % pitch < n ? fabs((double) levels[k] * steps[k]) : 0;
		const int exact = strengths > 1 << 17;
		for (int k = 0; k < n * n; k++) {
			const double d = add_error(errors + exact, distance(out[k], k % n, k / n, pitch, n, most));
			if (d > (exact ? 0.501 : 0.53))
				fail("sample %d of %d x %d is %f away from its exact value", k, n, n, d);
			ends += out[k] == 0 || out[k] == most;
		}
		free(out);
	}
	const long others = errors[0].count + errors[1].count - ends;
	if (ends < count || others < count || errors[0].count < count || errors[1].count < count)
		fail("too few samples of one kind: %d are at an end, %ld aren't, %ld are usual, %ld aren't", ends, others, errors[0].count, errors[1].count);
	printf("wide: %d squares, at most %.5f from the exact samples, %.5f for unusual ones\n", count, errors[0].most, errors[1].most);
}

/* Each first level alone gives the same sample everywhere, and the nearest one. */
static void
check_flat_squares(void)
{
	uint16_t out[64];
	memset(levels, 0, sizeof(levels));
	for (int n = 1; n <= 8; n *= 2)
		for (int i = 0; i < 1 << 16; i++) {
			const int level = i - (1 << 15), most = some(2) ? 255 : 4095;
			levels[0] = level;
			steps[0] = some(2) ? 1 + some(16) : 1 + some(65535);
			wide_samples(levels, steps, n, n, most, out);
			const double exact = fmin(fmax((most + 1) / 2 + (double) level * steps[0] / 8, 0), most);
			for (int k = 0; k < n * n; k++)
				if (out[k] != out[0] || fabs(out[k] - exact) > 0.5)
					fail("sample %d of a flat square with %d x %d is %d instead of %f", k, n, n, out[k], exact);
		}
}

/* The functions which libjpeg calls. A part without any data is gray. */
static void
check_library(void)
{
	enum { WIDTH = 24 };
	const int n = 1 << some(4), left = some(WIDTH - 8), missing = !some(20);
	JQUANT_TBL table = { 0 };
	jpeg_component_info part = { .DCT_scaled_size = n, .quant_table = missing ? NULL : &table };
	make(8, 8);
	memcpy(table.quantval, steps, sizeof(steps));
	JSAMPLE samples[8][WIDTH];
	J12SAMPLE samples_12[8][WIDTH];
	JSAMPROW rows[8];
	J12SAMPROW rows_12[8];
	for (int y = 0; y < 8; y++) {
		rows[y] = samples[y];
		rows_12[y] = samples_12[y];
		for (int x = 0; x < WIDTH; x++)
			samples[y][x] = samples_12[y][x] = 77;
	}
	jpeg_idct_islow(NULL, &part, levels, rows, left);
	jpeg12_idct_4x4(NULL, &part, levels, rows_12, left);
	if (missing)
		memset(levels, 0, sizeof(levels));
	for (int y = 0; y < 8; y++)
		for (int x = 0; x < WIDTH; x++) {
			const int a = samples[y][x], b = samples_12[y][x];
			if (y >= n || x < left || x >= left + n) {
				if (a != 77 || b != 77)
					fail("something outside of the square changes");
			}
			else if (distance(a, x - left, y, 8, n, 255) > 0.53 || distance(b, x - left, y, 8, n, 4095) > 0.53)
				fail("libjpeg gets a wrong sample in row %d and column %d", y, x);
		}
}

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 5000);
	check_squares(count);
	check_flat_squares();
	for (int i = 0; i < count / 10; i++)
		check_library();
	return finish();
}
