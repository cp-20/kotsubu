/* There are several ways to write a picture without losses. The writer chooses one by a quick look, or by a trial
 * with some of the rows. Here, made pictures of sizes around each limit are written in all ways, and the chosen one
 * must not be far from the best. Whether the files are right is checked by lossless.c. */
#include "../vp8l-any.c"
#include "check.h"

static Vp8l *writer;
static Buffer out;
static long pictures, worst;

static uint32_t
color(uint32_t i)
{
	i = (i ^ i >> 15) * 0x2c1b3c6du;
	i = (i ^ i >> 12) * 0x297a2d39u;
	return (i ^ i >> 15) | 0xff000000;
}

static uint32_t
rgb(int r, int g, int b)
{
	return 0xff000000 | (r & 255) << 16 | (g & 255) << 8 | (b & 255);
}

/* The size of what was written, or a large number */
static size_t
taken(int status)
{
	const size_t size = out.size;
	out.size = 0;
	return status ? SIZE_MAX / 4 : size;
}

static void
check_choice(const char *name, size_t size, size_t best, int percent)
{
	const long more = (long) size - (long) (best * percent / 100);
	pictures++;
	worst = more > worst ? more : worst;
	/* In a tiny file, some codes more or less count. And the part for a trial can lack the one thing in a slope. */
	if (more > (percent > 150 ? 300 : percent > 110 ? 110 : 20))
		fail("%s: %zu bytes, but %zu are possible", name, size, best);
}

/* The least that a picture takes without a table of colors */
static size_t
best_way(const uint32_t *pixels, int w, int h)
{
	static const int ways[] = { DRAWING, PHOTOGRAPH, GRADIENT, ROW_GRADIENT };
	const size_t n = (size_t) w * h;
	size_t best = SIZE_MAX;
	for (size_t k = 0; k < sizeof(ways) / sizeof(*ways); k++) {
		Photo s;
		if (!photo_new(&s, pixels, n, w, w, h, n, EFFORT_BALANCED))
			abort();
		const size_t other = taken(write_chosen(writer, &s, n, (Choice) { .cache_bits = CACHE_BITS, .way = ways[k] }, &out));
		best = other < best ? other : best;
		free(s.tiles);
	}
	return best;
}

/* Any number of colors */
static void
check_any(const char *name, const uint32_t *pixels, int w, int h)
{
	const size_t size = taken(vp8l_any(writer, pixels, w, w, h, 0, &out)), best = best_way(pixels, w, h);
	check_choice(name, size, size < best ? size : best, 160);
}

/* Up to 256 colors: a table of them, or predictions */
static void
check_colors(const char *name, const uint32_t *pixels, int w, int h, int percent)
{
	const size_t size = taken(vp8l_colors(writer, pixels, w, w, h, 1, &out)), best = best_way(pixels, w, h);
	check_choice(name, size, size < best ? size : best, percent);
}

/* Indices, each in a value of its own, and how many percent of the best size are right */
static void
check_indices(const char *name, const uint32_t *indices, int w, int h, int percent)
{
	const size_t n = (size_t) w * h, most = 5 * n + VP8L_MORE;
	uint8_t symbols[LITERALS];
	for (int i = 0; i < LITERALS; i++)
		symbols[i] = i;
	if (!make_tables(writer, n, n + 8))
		abort();
	size_t sizes[3];
	for (int k = 0; k < 3; k++) {
		for (size_t i = 0; i < n; i++)
			writer->tokens[i] = indices[i] << 8;
		if (!buffer_reserve(&out, 64))
			abort();
		const Bits head = { out.data, 0, 0 };
		sizes[k] = taken(k < 2 ? write_with_care(writer, n, w, 0, symbols, head, 0, most, k | WITH_GROUPS, &out) : vp8l_indices(writer, n, w, 0, symbols, head, 0, most, &out));
	}
	check_choice(name, sizes[2], sizes[0] < sizes[1] ? sizes[0] : sizes[1], percent);
}

/* Slopes whose colors repeat more or less often, alone and with other things */
static uint32_t
slope(int kind, int x, int y, int w, int h)
{
	const double t = (x + y) / (double) (w + h), far = hypot(x - w * 0.4, y - h * 0.5) / w;
	switch (kind) {
	case 0: return rgb(118, x, y);
	case 1: return rgb(x + 2 * y, x + y, y);
	case 2: return (uint32_t) (x & 255) << 24 | (rgb(x, y, 3 * x + 7 * y) & 0xffffff);
	case 3: return rgb(x % 131, 0, y % 97);
	case 4: return rgb(abs(x % 510 - 255), abs(y % 510 - 255), 90);
	case 5: return rgb(255 * t, 220 - 170 * t, 60 + 100 * t);
	case 6: return rgb(x, y, 101 + (color(y * 9973 + x) & 1));
	case 7: return x > w / 4 && x < w / 2 && y > h / 4 && y < h / 2 ? 0xffffffff : rgb(118, x, y);
	case 8: return y % 32 == 17 ? color(0) : rgb(x + 2 * y, x + y, y);
	case 9: return x % 40 && y % 40 ? rgb(118, x, y) : color(1);
	case 10: return rgb(80 + 90 * x / w, 120 + 70 * y / h, 200 - 50 * (x + y) / (w + h));
	case 11: return y < h / 8 ? rgb(118, x, y) : rgb(250, 250, 250);
	case 12: return rgb(250 * far, 230 - 200 * far, 128 * far);
	case 13: return y < h / 2 ? rgb(118, x, y) : color((x >> 3) * 31 + (y >> 3) * 1013);
	case 14: return color(x % 40 + 40 * (y % 40));
	default: return color((x >> 2) * 31 + (y >> 2) * 1013);
	}
}

/* Patterns, and drawings that look like one if only few pixels are compared */
static uint32_t
index_at(int kind, int x, int y, int w, int count)
{
	static const char pattern[] = "110343111003122313511151";
	const double far = hypot(x - w / 2, y - w / 2), edge = 0.35 * w - far;
	switch (kind) {
	case 0: return (x + 3 * y) % count;
	case 1: return color(y % 23 * 37 + x % 37) % 3 ? 0 : color(y % 23 * 41 + x % 37 + 5000) % count;
	case 2: return (pattern[((size_t) y * w + x) % 24] - '0') * 31 % count;
	case 3: return color((y >> 3) * 1013 + (x >> 3)) % count;
	case 4: return (x + y) / 7 % count;
	/* a checkerboard with several pixels in an index */
	case 6: return y % count;
	/* a bird: smooth edges of several round shapes */
	case 5: {
		const double wing = 0.2 * w - hypot(x - 0.3 * w, y - 0.4 * w), cut = 0.25 * w - hypot(x - 0.3 * w, (y - 0.2 * w) * 1.3);
		const double shape = fmin(fmax(edge, wing), -cut);
		return fmin(fmax(shape + 0.5, 0), 1) * (count - 1) + 0.5;
	}
	default: return fmin(fmax(edge + 0.5, 0), 1) * (count - 1) + 0.5;
	}
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 60);
	/* The limits: rows for a trial, tiny and small pictures, those that get all the work, and how many of the colors
	 * were there before in the rows that are looked at: a third of them for a width of 385. */
	static const int sizes[][2] = {
		{ 600, 64 }, { 600, 65 }, { 600, 96 }, { 600, 97 }, { 600, 128 }, { 600, 129 }, { 128, 128 }, { 129, 128 },
		{ 256, 256 }, { 257, 256 }, { 384, 400 }, { 385, 400 }, { 400, 400 }, { 401, 400 }, { 768, 300 }, { 1100, 260 },
	};
	static const int counts[] = { 2, 3, 4, 5, 9, 16, 17, 64, 65, 200 };
	enum { SIZES = sizeof(sizes) / sizeof(*sizes), COUNTS_OF = sizeof(counts) / sizeof(*counts) };
	char name[100];
	uint32_t *const pixels = malloc(1200 * 500 * sizeof(uint32_t));
	writer = vp8l_new(0, EFFORT_BALANCED);
	for (int i = 0; i < 16 * SIZES + n; i++) {
		const int random = i >= 16 * SIZES, kind = random ? some(16) : i / SIZES;
		const int w = random ? 100 + some(1000) : sizes[i % SIZES][0], h = random ? 40 + some(400) : sizes[i % SIZES][1];
		for (int k = 0; k < w * h; k++)
			pixels[k] = slope(kind, k % w, k / w, w, h);
		snprintf(name, sizeof(name), "slope %d, %dx%d", kind, w, h);
		check_any(name, pixels, w, h);
	}
	for (int i = 0; i < 8 * COUNTS_OF * 3 + n; i++) {
		const int random = i >= 8 * COUNTS_OF * 3, kind = random ? some(8) : i / (COUNTS_OF * 3);
		const int count = random ? 2 + some(200) : counts[i / 3 % COUNTS_OF], w = random ? 20 + some(500) : (int[]) { 100, 200, 411 }[i % 3];
		for (int k = 0; k < w * w; k++)
			pixels[k] = index_at(kind, k % w, k / w, w, count);
		snprintf(name, sizeof(name), "indices %d, %d values, %dx%d", kind, count, w, w);
		check_indices(name, pixels, w, w, 150);
	}
	/* Blocks of black and white with eight pixels in an index: nearly all new indices end a row of eight that was there
	 * before, and yet this is no pattern. */
	for (int w = 40; w <= 200; w += 40) {
		for (int k = 0; k < w * 400; k++)
			pixels[k] = color((k / w >> 3) * 1013 + k % w) % 2;
		snprintf(name, sizeof(name), "blocks, %dx400", w);
		check_indices(name, pixels, w, 400, 110);
	}
	/* Black and white in turns, with eight pixels in an index. A copy has at most 4096 of these, and the careful search
	 * doesn't go on with the same distance. So this takes 658 bytes instead of 146. */
	for (int k = 0; k < 200 * 900; k++)
		pixels[k] = k / 200 % 2 ? 170 : 85;
	check_indices("a checkerboard", pixels, 200, 900, 450);
	/* A slope of 220 colors. The table is chosen because they repeat, and takes three times as much as predictions. */
	for (int k = 0; k < 360 * 360; k++) {
		const double t = (k % 360 * 2 + k / 360) / 1080.0;
		pixels[k] = rgb(255 - 80 * t, 120 + 60 * t, 180 - 100 * t);
	}
	check_colors("a slanted slope", pixels, 360, 360, 300);
	/* Gray photos with more or less noise. What is left of a prediction is all in one channel. */
	for (int noise = 6; noise <= 30; noise += 4) {
		for (int k = 0; k < 400 * 300; k++) {
			const int x = k % 400, y = k / 400;
			const double light = 128 + 50 * sin(x * 0.031 + y * 0.011) + 40 * cos(y * 0.043 - x * 0.007) + (int) (color(k) >> 8 & 255) * noise / 255.0 - noise / 2.0;
			pixels[k] = rgb(light, light, light);
		}
		snprintf(name, sizeof(name), "gray, noise %d", noise);
		check_colors(name, pixels, 400, 300, 110);
	}
	free(pixels);
	vp8l_free(writer);
	free(out.data);
	printf("ways: %ld pictures, at most %ld bytes more than is right\n", pictures, worst);
	return finish();
}
