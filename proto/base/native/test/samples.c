/* The rows of TIFF files, from any bytes to samples and pixels, against the rules of TIFF 6.0
 * for a single number. tiff.c compares whole files with what libtiff reads. */
#include "../tiff-pixels.h"
#include "../tiff-samples.h"
#include "check.h"

static long rows_read;

static const char *
describe(const Tiff *t)
{
	static char text[200];
	snprintf(text, sizeof(text), "%d pixels, colors %d, %d of %d samples with %d bits, predictor %d, big %d, inverted %d, alpha %d", t->part_w, t->colors,
		t->channels, t->samples, t->bits, t->predictor, t->big, t->inverted, t->alpha);
	return text;
}

/* A kind of picture without shared colors, with the colors of a palette in its file */
static Tiff
random_kind(const uint8_t *file, size_t size)
{
	static const enum TiffColors colors[5] = { TIFF_GRAY, TIFF_RGB, TIFF_PALETTE, TIFF_CMYK, TIFF_LAB };
	static const int channels[5] = { 1, 3, 1, 4, 3 };
	const int kind = some(5);
	Tiff t = { .file = file, .size = size, .big = some(2), .colors = colors[kind], .channels = channels[kind], .compression = TIFF_LZW };
	t.part_w = 1 + some(some(4) ? 70 : 700);
	t.bits = 1 << some(6);
	if (kind == 4)
		t.bits = 8 << some(2);
	else if (kind == 3 && t.bits > 16)
		t.bits = 16;
	else if (kind == 2 && t.bits > 8)
		t.bits = 8;
	t.real = t.bits == 32;
	t.predictor = !some(3) ? 1 : t.real && some(2) ? 3 : 2;
	t.inverted = kind == 0 && some(2);
	const int more = some(2) ? 0 : 1 + some(3);
	t.samples = t.channels + more;
	t.alpha = more ? some(3) : TIFF_OPAQUE;
	t.skip = t.alpha ? some(more) : 0;
	t.palette = (TiffValues) { .count = 3 << (t.bits < 8 ? t.bits : 8), .type = 3, .shift = 1 };
	t.w = t.part_w;
	t.across_y = t.down_y = 1;
	if (tiff_measure(&t))
		fail("a row is too long: %d pixels with %d samples", t.part_w, t.samples);
	return t;
}

/* ---- Samples ---- */

static uint32_t
number(const Tiff *t, const uint8_t *p, int size)
{
	uint32_t v = 0;
	for (int i = 0; i < size; i++)
		v |= (uint32_t) p[i] << 8 * (t->big ? size - 1 - i : i);
	return v;
}

/* Sample i of a row before its prediction is undone */
static uint32_t
stored(const Tiff *t, const uint8_t *raw, int i)
{
	if (t->bits < 8)
		return raw[i * t->bits / 8] >> (8 - t->bits - i * t->bits % 8) & ((1 << t->bits) - 1);
	return number(t, raw + i * (t->bits / 8), t->bits / 8);
}

/* The numbers of a row. Those of floating point are the bits of a float. */
static void
exact_numbers(const Tiff *t, const uint8_t *raw, uint32_t *v, int count)
{
	const int step = t->samples;
	if (t->predictor == 3) {
		uint8_t *const sums = malloc(4 * count);
		for (int i = 0; i < 4 * count; i++)
			sums[i] = raw[i] + (i < step ? 0 : sums[i - step]);
		for (int i = 0; i < count; i++)
			v[i] = (uint32_t) sums[i] << 24 | sums[count + i] << 16 | sums[2 * count + i] << 8 | sums[3 * count + i];
		free(sums);
		return;
	}
	const uint32_t mask = t->bits == 32 ? UINT32_MAX : (1u << t->bits) - 1;
	for (int i = 0; i < count; i++)
		v[i] = (stored(t, raw, i) + (t->predictor == 2 && i >= step ? v[i - step] : 0)) & mask;
}

/* Is this the level for a number? */
static int
is_level(const Tiff *t, uint32_t v, int level)
{
	if (t->bits == 32) {
		float f;
		memcpy(&f, &v, 4);
		/* The sums are floats, too. */
		return f > 0 ? fabs(level - 255. * fmin(f, 1)) < 0.5001 : level == 0;
	}
	const int most = (1 << t->bits) - 1;
	return level == (t->colors == TIFF_PALETTE ? (int) v : (int) lround(255. * v / most));
}

/* ---- Pixels ---- */

static uint16_t
sample_word(const uint8_t *s, int i)
{
	uint16_t word;
	memcpy(&word, s + 2 * i, 2);
	return word;
}

/* The color of a pixel: red, green, blue and alpha */
static void
exact_color(const Tiff *t, const uint8_t *s, int color[4])
{
	const int count = 1 << (t->bits < 8 ? t->bits : 8);
	const int inks = t->colors == TIFF_CMYK && t->bits == 16;
	for (int k = 0; k < 3; k++)
		switch (t->colors) {
		case TIFF_GRAY:
			color[k] = t->inverted ? 255 - s[0] : s[0];
			break;
		case TIFF_PALETTE:
			color[k] = s[0] >= count ? 0 : lround(number(t, t->file + 2 * (k * count + s[0]), 2) * 255. / 65535);
			break;
		case TIFF_CMYK:
			color[k] = inks ? lround(255. * (1 - sample_word(s, k) / 65535.) * (1 - sample_word(s, 3) / 65535.)) :
				lround((255 - s[k]) * (255 - s[3]) / 255.);
			break;
		default:
			color[k] = s[k];
		}
	const int scale = t->colors == TIFF_PALETTE ? 255 / (count - 1) : 1;
	const int at = t->channels + t->skip;
	const int a = color[3] = !t->alpha ? 255 : inks ? lround(sample_word(s, at) / 257.) : s[at] * scale;
	if (t->alpha == TIFF_ASSOCIATED && a)
		for (int k = 0; k < 3; k++)
			color[k] = fmin(lround(color[k] * 255. / a), 255);
}

static void
check_pixels(const Tiff *t, const uint8_t *samples)
{
	TiffPixels *const p = calloc(1, sizeof(*p));
	uint8_t *const out = malloc(4 * (t->part_w + 16));
	if (tiff_pixels_start(p, t))
		fail("no colors for %s", describe(t));
	tiff_pixels(p, samples, out, t->part_w);
	for (int x = 0; x < t->part_w; x++) {
		int color[4];
		const int bytes = t->colors == TIFF_CMYK && t->bits == 16 ? 2 : 1;
		exact_color(t, samples + bytes * t->samples * x, color);
		const uint8_t *const o = out + 4 * x;
		if (o[2] != color[0] || o[1] != color[1] || o[0] != color[2] || o[3] != color[3]) {
			fail("%d %d %d %d instead of %d %d %d %d at %d: %s", o[2], o[1], o[0], o[3], color[0], color[1], color[2], color[3], x, describe(t));
			break;
		}
	}
	free(out);
	free(p);
}

/* ---- Rows ---- */

/* Bytes of any kind, or with many that are the same or nearly the same */
static void
fill(const Tiff *t, uint8_t *raw, size_t size)
{
	const int kind = some(4);
	for (size_t i = 0; i < size; i++)
		raw[i] = kind == 0 ? some(256) : kind == 1 ? some(3) - 1 : kind == 2 && i ? raw[i - 1] : some(4) ? 0 : 255 - some(2);
	if (t->bits < 32 || t->predictor == 3 || !some(3))
		return;
	/* Random bytes are nearly never between 0 and 1. */
	for (size_t i = 0; i + 4 <= size; i += 4) {
		const float f = some(16) ? some(1 << 20) / (float) (1 << 20) : some(2) ? 1 : some(2) ? NAN : -1;
		uint32_t v;
		memcpy(&v, &f, 4);
		for (int k = 0; k < 4; k++)
			raw[i + k] = v >> 8 * (t->big ? 3 - k : k);
	}
}

static void
check_row(const Tiff *t)
{
	const int count = t->part_w * t->samples;
	const size_t row = t->row_bytes;
	uint8_t *const raw = malloc(row + TIFF_SLACK), *const line = malloc(TIFF_LINE_ROOM(t));
	uint32_t *const v = malloc(4 * count);
	fill(t, raw, row + TIFF_SLACK);
	exact_numbers(t, raw, v, count);
	const uint8_t *const samples = tiff_samples(t, raw, line);
	const int wide = (t->colors == TIFF_LAB || t->colors == TIFF_CMYK) && t->bits == 16;
	for (int i = 0; i < count; i++) {
		uint16_t word = samples[i];
		if (wide)
			memcpy(&word, samples + 2 * i, 2);
		if (wide ? word != v[i] : !is_level(t, v[i], word)) {
			fail("sample %d is %d for %#x: %s", i, word, v[i], describe(t));
			break;
		}
	}
	/* tiff.c checks the colors of L*a*b*, which don't have any vectors. */
	if (t->colors != TIFF_LAB)
		check_pixels(t, samples);
	rows_read++;
	free(v);
	free(line);
	free(raw);
}

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 60000);
	enum { COLORS = 2 * 3 * 256 };
	uint8_t *const file = malloc(COLORS);
	for (int i = 0; i < count; i++) {
		const int small = !some(4);
		for (int k = 0; k < COLORS; k++)
			file[k] = some(256);
		const Tiff t = random_kind(file, COLORS);
		/* A very dark palette */
		for (int k = !t.big; small && k < COLORS; k += 2)
			file[k] = 0;
		check_row(&t);
	}
	free(file);
	printf("samples: %ld rows compared\n", rows_read);
	return finish();
}
