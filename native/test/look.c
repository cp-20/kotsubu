/* The guess of a quality against plain code for the same formulas, with random pictures and planes: smooth ones, noise, flat areas and edges */
#include "../look.c"
#include "check.h"

enum { SIDE = 1100 };
static uint32_t *pixels;
static uint8_t *planes;

/* The squares of the 16 waves of a block, by the definition of the cosine transform. The first one stays as it is. */
static double
waves(double out[16], const double in[16])
{
	double all = 0;
	for (int v = 0; v < 4; v++)
		for (int u = 0; u < 4; u++) {
			double sum = 0;
			for (int y = 0; y < 4; y++)
				for (int x = 0; x < 4; x++)
					sum += in[4 * y + x] * cos((2 * x + 1) * u * M_PI / 8) * cos((2 * y + 1) * v * M_PI / 8);
			sum *= (u ? sqrt(0.5) : 0.5) * (v ? sqrt(0.5) : 0.5);
			out[4 * v + u] = u || v ? sum * sum : sum;
			all += u || v ? sum * sum : 0;
		}
	return all;
}

static void
lose(double sum[STEPS], const double x[16], double all, double first)
{
	for (int s = 0; s < STEPS; s++, first *= 4) {
		double lost = 0;
		for (int i = 1; i < 16; i++)
			lost += x[i] < 0.36 * first ? x[i] : first / 12;
		sum[s] += lost / (2 * all + 936);
	}
}

/* A sample of brightness (0) or of a color, as the picture is seen on white */
static double
value(const Looks *l, int kind, int x, int y)
{
	const int stride = (l->width + 15) & ~15, rows = (l->height + 15) & ~15;
	if (l->input == LOOK_WEBP_PLANES || l->input == LOOK_HALVED) {
		const int narrow = l->input == LOOK_WEBP_PLANES;
		return !kind ? (l->data[y * stride + x] - (narrow ? 16 : 0)) * (narrow ? 255 / 219. : 1) : (l->data[stride * rows + (kind - 1) * (stride / 2) * (rows / 2) + y * (stride / 2) + x] - 128) * (narrow ? 255 / 224. : 1);
	}
	if (l->input == LOOK_WHOLE) {
		const uint8_t *const p = l->data + kind * stride * rows;
		return !kind ? p[y * stride + x] : (p[2 * y * stride + 2 * x] + p[2 * y * stride + 2 * x + 1] + p[(2 * y + 1) * stride + 2 * x] + p[(2 * y + 1) * stride + 2 * x + 1]) / 4. - 128;
	}
	const int blue = l->input == LOOK_RGBA ? 16 : 0;
	double sum = 0;
	for (int i = 0; i < (kind ? 4 : 1); i++) {
		const uint32_t p = ((const uint32_t *) l->data)[(kind ? 2 * y + i / 2 : y) * l->width + (kind ? 2 * x + i % 2 : x)];
		const double a = (p >> 24) / 255., b = (p >> blue & 255) * a + 255 * (1 - a), g = (p >> 8 & 255) * a + 255 * (1 - a), r = (p >> (16 - blue) & 255) * a + 255 * (1 - a), light = 0.299 * r + 0.587 * g + 0.114 * b;
		sum += !kind ? light : kind == 1 ? (b - light) * 0.5643 / 4 : (r - light) * 0.7133 / 4;
	}
	return sum;
}

static void
near(const char *what, double got, double right, double most, const Looks *l)
{
	if (!(fabs(got - right) <= most))
		fail("%s: %.6f instead of %.6f for %d x %d, input %d", what, got, right, l->width, l->height, l->input);
}

static void
compare(const Looks *l)
{
	const int across = l->width / 16, down = l->height / 16, all = across * down, apart = all < 200 ? 1 : all / 100, moved = apart < 3 ? 1 : (382 * apart + 500) / 1000;
	double lost[STEPS] = { 0 }, means[STEPS] = { 0 }, flat = 0, dark = 0, busy = 0, every = 0, fine = 0, rough[2] = { 0 }, colors[STEPS] = { 0 }, strong_waves[STEPS] = { 0 }, strong_means[STEPS] = { 0 };
	int count = 0;
	for (int j = 0; j < down; j++)
		for (int i = 0; i < across; i++) {
			if ((i + moved * j) % apart)
				continue;
			count++;
			double mean[16], x[16], own[STEPS] = { 0 }, own_means[STEPS] = { 0 }, e;
			for (int b = 0; b < 16; b++) {
				double in[16];
				mean[b] = 0;
				for (int k = 0; k < 16; k++)
					mean[b] += (in[k] = value(l, 0, 16 * i + b % 4 * 4 + k % 4, 16 * j + b / 4 * 4 + k / 4)) / 16;
				e = waves(x, in);
				lose(own, x, e, 9);
				/* At a limit, both answers are right. */
				flat += fabs(e - 16) < 1e-3 ? 0.5 : e < 16;
				dark += fabs(x[0] - 160) < 1e-3 ? 0.5 : x[0] < 160;
				busy += log(e + 16);
				every += e;
				fine += x[10] + x[11] + x[14] + x[15];
			}
			e = waves(x, mean);
			lose(own_means, x, e, 9 / 16.);
			for (int k = 0; k < STEPS; k++) {
				lost[k] += own[k];
				means[k] += own_means[k];
				strong_waves[k] += pow(own[k] / 16, 4);
				strong_means[k] += pow(own_means[k], 4);
			}
			for (int b = 0; b < 8; b++) {
				double in[16];
				for (int k = 0; k < 16; k++)
					in[k] = value(l, 1 + b / 4, 8 * i + b % 2 * 4 + k % 4, 8 * j + b / 2 % 2 * 4 + k / 4);
				e = waves(x, in);
				lose(colors, x, e, 9);
			}
			for (int c = 0; c < 2; c++)
				for (int k = 0; k < 16; k++) {
					double v[4], m = 0;
					for (int n = 0; n < 4; n++)
						m += (v[n] = value(l, 1 + c, 8 * i + k % 4 * 2 + n % 2, 8 * j + k / 4 * 2 + n / 2)) / 4;
					for (int n = 0; n < 4; n++)
						rough[c] += (v[n] - m) * (v[n] - m);
				}
		}
	Sums s;
	look_around(l, &s);
	if (s.count != count)
		fail("%d macroblocks instead of %d for %d x %d", s.count, count, l->width, l->height);
	const double blocks = 16 * count;
	for (int k = 0; k < STEPS; k++) {
		near("waves", sum_of(s.waves[k]) / blocks, lost[k] / blocks, 2e-3, l);
		near("means", sum_of(s.means[k]) / count, means[k] / count, 2e-3, l);
	}
	Look look;
	find_look(&look, l);
	for (int k = 0; k < STEPS && look.known; k++) {
		near("colors", look.colors[k], colors[k] / (4 * count), 2e-3, l);
		near("strong waves", look.strong_waves[k], pow(strong_waves[k] / count, 0.25), 4e-3, l);
		near("strong means", look.strong_means[k], pow(strong_means[k] / count, 0.25), 4e-3, l);
	}
	near("flat", sum_of(s.flat) / blocks, flat / blocks, 0.03, l);
	near("dark", sum_of(s.dark) / blocks, dark / blocks, 0.03, l);
	near("busy", sum_of(s.busy) / blocks, busy / blocks, 0.01, l);
	near("all", sum_of(s.all) / (every + 1), every / (every + 1), 1e-3, l);
	near("fine", sum_of(s.fine) / (every + 1), fine / (every + 1), 1e-3, l);
	for (int c = 0; c < 2; c++)
		near("rough", s.rough[c] / (rough[c] + count), rough[c] / (rough[c] + count), 1e-3, l);
}

static int
draw(int kind, int x, int y, int channel, int strength)
{
	const int slope = (x * (1 + channel) + y * 2) / 7, noise = strength ? (int) some(strength) : 0;
	const int v = kind == 0 ? slope + noise : kind == 1 ? noise * 4 : kind == 2 ? (x / 24 + y / 24) % 2 * 230 + noise / 8 : kind == 3 ? 200 - channel * 40 : x % 37 < 2 || y % 29 < 2 ? 0 : 250 - noise / 16;
	return v & 255;
}

int
main(int argc, char **argv)
{
	const int rounds = argc > 1 ? atoi(argv[1]) : 60;
	seed ^= argc > 2 ? strtoull(argv[2], NULL, 10) * 0x9e3779b97f4a7c15 : 0;
	int below = 0, more = 0;
	for (int round = 0; round < rounds; round++) {
		const int large = round % 12 == 11, w = 1 + some(large ? SIDE : 420), h = 1 + some(large ? SIDE : 420), kind = some(5), strength = 1 << some(8), clear = !some(3);
		const int stride = (w + 15) & ~15, rows = (h + 15) & ~15;
		/* The blocks are exactly as large as they have to be, so the sanitizer sees each access behind them. */
		pixels = malloc(4 * w * h);
		const int size = round & 1 ? stride * rows * 3 : stride * rows / 2 * 3;
		planes = malloc(size);
		for (int y = 0; y < h; y++)
			for (int x = 0; x < w; x++)
				pixels[y * w + x] = (uint32_t) (clear ? draw(some(8) ? 3 : 1, x, y, 0, 60) : 255) << 24 | draw(kind, x, y, 0, strength) << 16 | draw(kind, x, y, 1, strength) << 8 | draw(kind, x, y, 2, strength);
		for (int i = 0; i < size; i++)
			planes[i] = some(9) ? 16 + draw(kind, i % stride, i / stride, 0, strength) * 219 / 255 : some(256);
		const Looks both[] = { { .data = (const uint8_t *) pixels, .input = some(2) ? LOOK_BGRA : LOOK_RGBA, .width = w, .height = h },
			{ .data = planes, .input = round & 1 ? LOOK_WHOLE : some(2) ? LOOK_WEBP_PLANES : LOOK_HALVED, .width = w, .height = h, .compressed = some(2) } };
		for (int k = 0; k < 2; k++) {
			if (w >= 16 && h >= 16)
				compare(&both[k]);
			const int usual = 1 + some(100), quality = webp_quality(&both[k], usual, some(2)), small = w / 16 * (h / 16) < SMALLEST;
			if (small ? quality != usual : quality < LEAST_WEBP || quality > MOST_WEBP)
				fail("quality %d for %d x %d, where %d is usual", quality, w, h, usual);
			/* Nothing needs more on a dense screen than on others. */
			Looks dense = both[k];
			dense.dense = 1 + (1 + some(300)) / 100.f;
			const int still = webp_quality(&both[k], usual, 0), seen = webp_quality(&dense, usual, 0);
			if (small ? seen != usual : seen < LEAST_DENSE_WEBP || seen > still)
				fail("quality %d for %d x %d and density %.2f, where %d is enough for others", seen, w, h, dense.dense, still);
			/* The canvas of an animation has its colors somewhere else. */
			if (k && both[1].input == LOOK_WEBP_PLANES) {
				const int half = stride / 2, lines = (h + 1) / 2;
				uint8_t *const apart[2] = { malloc(half * lines), malloc(half * lines) };
				for (int c = 0; c < 2; c++)
					memcpy(apart[c], planes + stride * rows + c * (half * (rows / 2)), half * lines);
				Looks other = both[1];
				other.colors[0] = apart[0], other.colors[1] = apart[1];
				Look here, there;
				find_look(&here, &both[1]), find_look(&there, &other);
				if (memcmp(&here, &there, sizeof(here)))
					fail("other facts for %d x %d if the colors are apart", w, h);
				free(apart[0]), free(apart[1]);
			}
			below += !small && quality < 60;
			more += !small && quality > 80;
		}
		free(pixels);
		free(planes);
	}
	if (!below || !more)
		fail("%d pictures need little, and %d much", below, more);
	return finish();
}
