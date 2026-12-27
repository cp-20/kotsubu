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
	snprintf(text, sizeof(text), "%d pixels, colors %d, %d of %d samples with %d bits, predictor %d, big %d, inverted %d, alpha %d, %u levels", t->part_w, t->colors,
		t->channels, t->samples, t->bits, t->predictor, t->big, t->inverted, t->alpha, t->black_white.count);
	return text;
}

/* Where the file has the colors of a palette, black and white, the weights of red, green and blue, and the white point */
enum { LEVELS = 2 * 3 * 256, LUMA = LEVELS + 8 * 8, WHITE = LUMA + 3 * 8, FILE_SIZE = WHITE + 2 * 8 };
/* The same numbers without the file */
static double levels[8], luma[3], white[2];

static void
write_number(const Tiff *t, uint8_t *p, uint32_t v)
{
	for (int i = 0; i < 4; i++)
		p[i] = v >> 8 * (t->big ? 3 - i : i);
}

/* A fraction, or its nearest double */
static double
write_fraction(const Tiff *t, uint8_t *p, int type, uint32_t over, uint32_t under)
{
	const double v = over / (double) under;
	uint64_t bits;
	memcpy(&bits, &v, 8);
	write_number(t, p, type == 5 ? over : t->big ? bits >> 32 : bits);
	write_number(t, p + 4, type == 5 ? under : t->big ? bits : bits >> 32);
	return v;
}

/* Fractions as black and white for each color. They can be less than one level apart, and white can be below black. */
static void
random_levels(Tiff *t, uint8_t *file)
{
	const int ink = t->colors == TIFF_CMYK, pairs = ink ? some(2) ? 4 : 1 : 3, narrow = some(4);
	const uint32_t most = t->real ? 1 : (1u << t->bits) - 1, under = 1 + some(UINT32_MAX / (most + 1) - 1);
	const int type = some(3) ? 5 : 12;
	t->black_white = (TiffValues) { .at = LEVELS, .count = 2 * pairs, .type = type, .shift = 3 };
	for (int i = 0; i < pairs; i++) {
		uint32_t level[2] = { some(most * under), some(most * under) };
		if (i == narrow || (pairs == 1 && !narrow))
			level[0] = (level[1] = (some(most) + 1) * under - some(2)) - 1 - some(2);
		else if (t->colors == TIFF_YCC) {
			/* Not so narrow that a sum depends on how far the largest numbers go */
			level[0] = some(under * 100);
			level[1] = level[0] + under * 100;
		}
		const int turned = some(4) == 0;
		for (int k = 0; k < 2; k++)
			levels[2 * i + k] = write_fraction(t, file + LEVELS + 16 * i + 8 * k, type, level[k ^ turned], under);
	}
}

/* The weights of the colors in the brightness, and the white of L*a*b*. Both are usually missing. */
static void
random_weights(Tiff *t, uint8_t *file)
{
	static const double usual[3] = { 0.299, 0.587, 0.114 }, paper[2] = { 96.4250 / (96.4250 + 100 + 82.4680), 100 / (96.4250 + 100 + 82.4680) };
	const int own = some(2), red = 100 + some(300), blue = 50 + some(200);
	memcpy(luma, usual, sizeof(luma));
	memcpy(white, paper, sizeof(white));
	if (own && t->colors == TIFF_YCC) {
		t->luma = (TiffValues) { .at = LUMA, .count = 3, .type = 5, .shift = 3 };
		for (int i = 0; i < 3; i++)
			luma[i] = write_fraction(t, file + LUMA + 8 * i, 5, i == 0 ? red : i == 2 ? blue : 1000 - red - blue, 1000);
	}
	if (own && t->colors == TIFF_LAB) {
		t->white = (TiffValues) { .at = WHITE, .count = 2, .type = 5, .shift = 3 };
		for (int i = 0; i < 2; i++)
			white[i] = write_fraction(t, file + WHITE + 8 * i, 5, 3000 + some(1000), 10000);
	}
}

/* A kind of picture without shared colors. Its file has what random_levels() and a palette need. */
static Tiff
random_kind(uint8_t *file, size_t size)
{
	static const enum TiffColors colors[7] = { TIFF_GRAY, TIFF_RGB, TIFF_PALETTE, TIFF_CMYK, TIFF_LAB, TIFF_LIGHTNESS, TIFF_YCC };
	static const int channels[7] = { 1, 3, 1, 4, 3, 1, 3 };
	const int kind = some(7);
	Tiff t = { .file = file, .size = size, .big = some(2), .colors = colors[kind], .channels = channels[kind], .compression = TIFF_LZW };
	t.part_w = 1 + some(some(4) ? 70 : 700);
	t.bits = 1 << some(6);
	if (kind == 4)
		t.bits = 8 << some(2);
	else if (kind == 3 && t.bits > 16)
		t.bits = 16;
	else if (kind == 2 && t.bits > 8)
		t.bits = 8;
	else if (kind > 4)
		t.bits = 8;
	t.real = t.bits == 32 || (kind < 2 && t.bits == 16 && !some(3));
	t.predictor = !some(3) ? 1 : t.real && some(2) ? 3 : 2;
	t.inverted = kind == 0 && some(2);
	const int more = some(2) ? 0 : 1 + some(3);
	t.samples = t.channels + more;
	t.alpha = more ? some(3) : TIFF_OPAQUE;
	t.skip = t.alpha ? some(more) : 0;
	t.palette = (TiffValues) { .count = 3 << (t.bits < 8 ? t.bits : 8), .type = 3, .shift = 1 };
	if ((kind == 1 || kind == 3 || kind == 6) && some(2))
		random_levels(&t, file);
	random_weights(&t, file);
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
		const int size = t->bits / 8;
		uint8_t *const sums = malloc(size * count);
		for (int i = 0; i < size * count; i++)
			sums[i] = raw[i] + (i < step ? 0 : sums[i - step]);
		for (int i = 0; i < count; i++) {
			v[i] = 0;
			for (int k = 0; k < size; k++)
				v[i] = v[i] << 8 | sums[k * count + i];
		}
		free(sums);
		return;
	}
	const uint32_t mask = t->bits == 32 ? UINT32_MAX : (1u << t->bits) - 1;
	for (int i = 0; i < count; i++)
		v[i] = (stored(t, raw, i) + (t->predictor == 2 && i >= step ? v[i - step] : 0)) & mask;
}

/* Do the samples have 16 bits when they become colors? */
static int
is_wide(const Tiff *t)
{
	return t->bits >= 16 && (t->colors == TIFF_LAB || t->colors == TIFF_CMYK || t->black_white.count || (t->alpha == TIFF_ASSOCIATED && t->colors != TIFF_PALETTE));
}

/* A number of floating point. Technical note 3 has those with 16 bits. */
static double
exact_real(const Tiff *t, uint32_t v)
{
	if (t->bits == 16) {
		const int exponent = v >> 10 & 31, fraction = v & 1023;
		const double size = exponent == 31 ? fraction ? NAN : INFINITY : exponent ? ldexp(1024 + fraction, exponent - 25) : ldexp(fraction, -24);
		return v >> 15 ? -size : size;
	}
	float f;
	memcpy(&f, &v, 4);
	return f;
}

/* Is this the level for a number? */
static int
is_level(const Tiff *t, uint32_t v, int level)
{
	if (t->real) {
		const int wide = is_wide(t);
		const double most = wide ? 65535 : 255;
		const double f = exact_real(t, v);
		/* The sums are floats, too. */
		return f > 0 ? fabs(level - most * fmin(f, 1)) < (wide ? 0.51 : 0.5001) : level == 0;
	}
	const int most = (1 << t->bits) - 1;
	return level == (t->colors == TIFF_PALETTE ? (int) v : (int) lround(255. * v / most));
}

/* ---- Pixels ---- */

static double
sample(const Tiff *t, const uint8_t *s, int i)
{
	uint16_t word = s[i];
	if (is_wide(t))
		memcpy(&word, s + 2 * i, 2);
	if (t->colors == TIFF_LAB && (i == 1 || i == 2))
		return is_wide(t) ? (int16_t) word : (int8_t) word;
	return word;
}

static double
clamp(double v, double low, double high)
{
	return fmin(fmax(v, low), high);
}

/* Number i of the levels, for samples from 0 to 255 or 65535 */
static double
exact_level(const Tiff *t, int i)
{
	return is_wide(t) ? levels[i] * (t->real ? 65535 : 1) : levels[i] * 255 / ((1 << t->bits) - 1);
}

/* How far a sample is from the first to the second level of its color. Inks have no ink first. */
static double
part_of_range(const Tiff *t, double v, int k)
{
	if (!t->black_white.count)
		return v / (is_wide(t) ? 65535 : 255);
	const int first = t->black_white.count == 2 ? 0 : 2 * k;
	const double from = exact_level(t, first), to = exact_level(t, first + 1);
	return clamp((v - from) / (to - from), 0, 1);
}

/* Section 21 */
static void
exact_ycc(const Tiff *t, const uint8_t *s, double color[4])
{
	static const double usual[6] = { 0, 255, 128, 255, 128, 255 };
	double part[3];
	for (int i = 0; i < 3; i++) {
		const double from = t->black_white.count ? exact_level(t, 2 * i) : usual[2 * i];
		const double to = t->black_white.count ? exact_level(t, 2 * i + 1) : usual[2 * i + 1];
		part[i] = (s[i] - from) * (i ? 127 : 255) / (to - from);
	}
	const double red = part[0] + (2 - 2 * luma[0]) * part[2], blue = part[0] + (2 - 2 * luma[2]) * part[1];
	color[0] = clamp(red, 0, 255);
	color[1] = clamp((part[0] - luma[0] * red - luma[2] * blue) / luma[1], 0, 255);
	color[2] = clamp(blue, 0, 255);
}

/* The light of a screen, from 0 to 100, as levels like those of libtiff. The table there and here has steps. */
static double
screen(double light, double change)
{
	return 255 * pow((clamp(light + change, 1, 100) - 1) / 99, 1 / 2.4);
}

/* Section 23. The result is one color of the screen from 0 to 100. */
static double
exact_lab(double l, double a, double b, int k)
{
	static const double matrix[3][3] = { { 3.2410, -1.5374, -0.4986 }, { -0.9692, 1.8760, 0.0416 }, { 0.0556, -0.2040, 1.0570 } };
	const double whole[3] = { 100 * white[0] / white[1], 100, 100 * (1 - white[0] - white[1]) / white[1] };
	const double y = l < 8.856 ? l * 100 / 903.292 : 100 * pow((l + 16) / 116, 3), root = l < 8.856 ? 7.787 * y / 100 + 16 / 116. : (l + 16) / 116;
	const double roots[3] = { root + a / 500, root, root - b / 200 };
	double sum = 0;
	for (int i = 0; i < 3; i++) {
		const double v = roots[i];
		sum += matrix[k][i] * (i == 1 ? y : v < 0.2069 ? whole[i] * (v - 0.13793) / 7.787 : whole[i] * v * v * v);
	}
	return sum;
}

static double
exact_lightness(double l)
{
	const double y = l <= 8 ? l / 903.3 : pow((l + 16) / 116, 3);
	return 255 * (y <= 0.0031308 ? 12.92 * y : 1.055 * pow(y, 1 / 2.4) - 0.055);
}

/* The color of a pixel: red, green, blue and alpha. off: how far it can be from that. Section 18: associated samples are
 * multiplied by the opacity, whatever they mean. The colors of a palette are, too. If samples are proportional to light,
 * the order doesn't matter, and with 8 bits the opacity goes out of the rounded colors. This is also so if 0 is white: other programs agree on that. */
static void
exact_color(const Tiff *t, const uint8_t *s, double color[4], double off[4])
{
	const int count = 1 << (t->bits < 8 ? t->bits : 8), at = t->channels + t->skip;
	const double most = is_wide(t) ? 65535 : 255, scale = t->colors == TIFF_PALETTE ? 255 / (count - 1) : 1;
	const double a = t->alpha ? sample(t, s, at) * scale / most : 1;
	const int associated = t->alpha == TIFF_ASSOCIATED && a > 0;
	const int linear = (t->colors == TIFF_GRAY || t->colors == TIFF_RGB || t->colors == TIFF_YCC) && !is_wide(t);
	const double times = associated && !linear ? 1 / a : 1;
	double v[4] = { 0 };
	for (int k = 0; k < t->channels; k++) {
		const double full = t->colors == TIFF_RGB || t->colors == TIFF_CMYK ? part_of_range(t, sample(t, s, k), k) : sample(t, s, k) / most;
		v[k] = clamp(full * times, -1, 1);
	}
	if (t->colors == TIFF_YCC)
		exact_ycc(t, s, color);
	for (int k = 0; k < 3; k++) {
		off[k] = 0.501;
		switch (t->colors) {
		case TIFF_GRAY:
			color[k] = 255 * fmin((t->inverted ? 1 - sample(t, s, 0) / most : sample(t, s, 0) / most) * times, 1);
			break;
		case TIFF_PALETTE:
			color[k] = s[0] >= count ? 0 : fmin(number(t, t->file + 2 * (k * count + s[0]), 2) * 255. / 65535 * times, 255);
			break;
		case TIFF_CMYK:
			color[k] = 255 * (1 - v[k]) * (1 - v[3]);
			break;
		case TIFF_LIGHTNESS:
			color[k] = exact_lightness(100 / 255. * (associated ? lround(fmin(255. * s[0] / s[at], 255)) : s[0]));
			break;
		case TIFF_LAB: {
			/* 127 and 255 are the largest numbers for 8 bits, or 256 times as much. */
			const double unit = is_wide(t) ? 65535 / 256. : 255;
			const double light = exact_lab(100 * v[0], clamp(unit * v[1], -128, 128), clamp(unit * v[2], -128, 128), k);
			const double low = screen(light, -0.08), high = screen(light, 0.08);
			color[k] = (low + high) / 2;
			off[k] = (high - low) / 2 + 0.6;
			break;
		}
		case TIFF_RGB:
			color[k] = 255 * v[k];
			break;
		case TIFF_YCC:
			break;
		}
		if (associated && linear) {
			const int exact = !t->black_white.count && t->colors != TIFF_YCC;
			const double seen = fmax(lround(255 * a), 1);
			color[k] = fmin((exact ? lround(color[k]) : color[k]) * 255 / seen, 255);
			off[k] = exact ? 0.501 : 0.501 + 0.501 * 255 / seen;
		}
	}
	color[3] = 255 * a;
	off[3] = 0.501;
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
		double c[4], off[4];
		const uint8_t *const o = out + 4 * x;
		exact_color(t, samples + (is_wide(t) ? 2 : 1) * t->samples * x, c, off);
		const int seen[4] = { o[2], o[1], o[0], o[3] };
		int bad = fabs(seen[3] - c[3]) > off[3];
		/* What color a pixel would have that nobody sees doesn't matter. */
		for (int k = 0; k < 3 && seen[3]; k++)
			bad |= fabs(seen[k] - c[k]) > off[k];
		if (bad) {
			fail("%d %d %d %d instead of %.3f %.3f %.3f %.3f at %d: %s", seen[0], seen[1], seen[2], seen[3], c[0], c[1], c[2], c[3], x, describe(t));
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
	if (!t->real || t->predictor == 3 || !some(3))
		return;
	/* Random bytes are nearly never between 0 and 1. For half floats, this is so for one in four of them. */
	for (size_t i = 0; t->bits == 32 && i + 4 <= size; i += 4) {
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
	const int wide = is_wide(t);
	for (int i = 0; i < count; i++) {
		uint16_t word = samples[i];
		if (wide)
			memcpy(&word, samples + 2 * i, 2);
		if (wide && !t->real ? word != v[i] : !is_level(t, v[i], word)) {
			fail("sample %d is %d for %#x: %s", i, word, v[i], describe(t));
			break;
		}
	}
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
	uint8_t *const file = malloc(FILE_SIZE);
	for (int i = 0; i < count; i++) {
		const int small = !some(4);
		for (int k = 0; k < FILE_SIZE; k++)
			file[k] = some(256);
		const Tiff t = random_kind(file, FILE_SIZE);
		/* A very dark palette */
		for (int k = !t.big; small && k < LEVELS; k += 2)
			file[k] = 0;
		check_row(&t);
	}
	free(file);
	printf("samples: %ld rows compared\n", rows_read);
	return finish();
}
