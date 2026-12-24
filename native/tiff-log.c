#include "tiff-log.h"
#include <math.h>
#include <string.h>

/* The colors of 24-bit pixels are numbered row by row in the plane of u' and v'. Each row
 * begins at the limit of visible colors, here in millionths, and has so many colors.
 * This table is from libtiff's uvcode.h, by Greg Ward Larson, Silicon Graphics. */
enum { COLOR_ROWS = 163, ALL_COLORS = 16289 };
static const struct { uint32_t start; uint8_t count; } color_rows[COLOR_ROWS] = {
	{ 247663, 4 }, { 243779, 6 }, { 241684, 7 }, { 237874, 9 }, { 235906, 10 }, { 232153, 12 },
	{ 228352, 14 }, { 226259, 15 }, { 222371, 17 }, { 220410, 18 }, { 214710, 21 }, { 212714, 22 },
	{ 210721, 23 }, { 204976, 26 }, { 202986, 27 }, { 199245, 29 }, { 195525, 31 }, { 193560, 32 },
	{ 189878, 34 }, { 186216, 36 }, { 186216, 36 }, { 182592, 38 }, { 179003, 40 }, { 175466, 42 },
	{ 172001, 44 }, { 172001, 44 }, { 168612, 46 }, { 168612, 46 }, { 163575, 49 }, { 158642, 52 },
	{ 158642, 52 }, { 158642, 52 }, { 153815, 55 }, { 153815, 55 }, { 149097, 58 }, { 149097, 58 },
	{ 142746, 62 }, { 142746, 62 }, { 142746, 62 }, { 138270, 65 }, { 138270, 65 }, { 138270, 65 },
	{ 132166, 69 }, { 132166, 69 }, { 126204, 73 }, { 126204, 73 }, { 126204, 73 }, { 120381, 77 },
	{ 120381, 77 }, { 120381, 77 }, { 120381, 77 }, { 112962, 82 }, { 112962, 82 }, { 112962, 82 },
	{ 107450, 86 }, { 107450, 86 }, { 107450, 86 }, { 107450, 86 }, { 100343, 91 }, { 100343, 91 },
	{ 100343, 91 }, { 95126, 95 }, { 95126, 95 }, { 95126, 95 }, { 95126, 95 }, { 88276, 100 },
	{ 88276, 100 }, { 88276, 100 }, { 88276, 100 }, { 81523, 105 }, { 81523, 105 }, { 81523, 105 },
	{ 81523, 105 }, { 74861, 110 }, { 74861, 110 }, { 74861, 110 }, { 74861, 110 }, { 68290, 115 },
	{ 68290, 115 }, { 68290, 115 }, { 68290, 115 }, { 63573, 119 }, { 63573, 119 }, { 63573, 119 },
	{ 63573, 119 }, { 57219, 124 }, { 57219, 124 }, { 57219, 124 }, { 57219, 124 }, { 50985, 129 },
	{ 50985, 129 }, { 50985, 129 }, { 50985, 129 }, { 50985, 129 }, { 44859, 134 }, { 44859, 134 },
	{ 44859, 134 }, { 44859, 134 }, { 40571, 138 }, { 40571, 138 }, { 40571, 138 }, { 40571, 138 },
	{ 36339, 142 }, { 36339, 142 }, { 36339, 142 }, { 36339, 142 }, { 32139, 146 }, { 32139, 146 },
	{ 32139, 146 }, { 32139, 146 }, { 27947, 150 }, { 27947, 150 }, { 27947, 150 }, { 23739, 154 },
	{ 23739, 154 }, { 23739, 154 }, { 23739, 154 }, { 19504, 158 }, { 19504, 158 }, { 19504, 158 },
	{ 16976, 161 }, { 16976, 161 }, { 16976, 161 }, { 16976, 161 }, { 12639, 165 }, { 12639, 165 },
	{ 12639, 165 }, { 9991, 168 }, { 9991, 168 }, { 9991, 168 }, { 9016, 170 }, { 9016, 170 },
	{ 9016, 170 }, { 6217, 173 }, { 6217, 173 }, { 5097, 175 }, { 5097, 175 }, { 5097, 175 },
	{ 3909, 177 }, { 3909, 177 }, { 2340, 177 }, { 2389, 170 }, { 1068, 164 }, { 1653, 157 },
	{ 717, 150 }, { 1614, 143 }, { 270, 136 }, { 484, 129 }, { 1103, 123 }, { 1242, 115 }, { 1188, 109 },
	{ 1011, 103 }, { 709, 97 }, { 301, 89 }, { 2416, 82 }, { 3251, 76 }, { 3246, 69 }, { 4141, 62 },
	{ 5963, 55 }, { 8839, 47 }, { 10490, 40 }, { 16994, 31 }, { 23659, 21 },
};
#define COLOR_SIZE (double) 0.0035f
#define FIRST_ROW (double) 0.01694f

void
tiff_log_start(TiffLog *l, enum LogKind kind)
{
	l->kind = kind;
	l->brightness[0] = 0;
	for (int i = 1; i < 1024; i++)
	LOOP(writes(i, bytes(l->brightness, sizeof(l->brightness))) keeps(i >= 1 && i <= 1024) lessens(1024 - i))
		l->brightness[i] = exp2((i + 0.5) / 64 - 12);
	for (int i = 0; i < 256; i++)
	COUNTS(i, 256, bytes(l->part, sizeof(l->part)))
		l->part[i] = exp2((i + 0.5) / 256);
	int sum = 0;
	for (int i = 0; i < COLOR_ROWS; i++)
	LOOP(
		writes(i, sum, bytes(l->before, sizeof(l->before)))
		keeps(i >= 0 && i <= COLOR_ROWS && sum >= 0 && sum <= 255 * i)
		lessens(COLOR_ROWS - i)
	)
	{
		l->before[i] = sum;
		sum += color_rows[i].count;
	}
	l->before[COLOR_ROWS] = sum;
}

/* The brightness of a logarithm with 16 bits, whose first bit is the sign */
static double
brightness(const TiffLog *l, unsigned v)
PROMISE(needs(object(l, sizeof(TiffLog))) writes())
{
	const unsigned size = v & 0x7fff;
	if (!size || v & 0x8000)
		return 0;
	/* 2 ^ (size / 256 - 64) */
	const uint64_t bits = (uint64_t) ((size >> 8) - 64 + 1023) << 52;
	double power;
	memcpy(&power, &bits, 8);
	return power * l->part[size & 255];
}

/* The usual curve of screens is about a square root. */
static uint8_t
byte_of_light(double v)
PROMISE(needs(1) writes())
{
	return !(v > 0) ? 0 : v >= 1 ? 255 : (uint8_t) (256 * sqrt(v));
}

/* L is the brightness, and u and v are the color in CIE 1976 UCS. */
static void
to_rgb(uint8_t *out, double L, double u, double v)
PROMISE(needs(object(out, 3)) writes(bytes(out, 3)))
{
	if (L <= 0) {
		out[0] = out[1] = out[2] = 0;
		return;
	}
	const double s = 1 / (6 * u - 16 * v + 12), x = 9 * u * s, y = 4 * v * s;
	const float X = x / y * L, Y = L, Z = (1 - x - y) / y * L;
	out[0] = byte_of_light(2.690 * X - 1.276 * Y - 0.414 * Z);
	out[1] = byte_of_light(-1.022 * X + 1.978 * Y + 0.044 * Z);
	out[2] = byte_of_light(0.061 * X - 0.224 * Y + 1.163 * Z);
}

static void
short_pixel(const TiffLog *l, const uint8_t *in, uint8_t *out)
PROMISE(needs(object(l, sizeof(TiffLog)) && object(in, 3) && object(out, 3)) writes(bytes(out, 3)))
{
	const unsigned color = (in[1] & 63) << 8 | in[2];
	/* white, for numbers without a color */
	double u = 0.210526316, v = 0.473684211;
	if (color < ALL_COLORS) {
		int row = 0;
		for (int step = 128; step; step /= 2)
			if (row + step < COLOR_ROWS && l->before[row + step] <= color)
				row += step;
		u = (float) (color_rows[row].start / 1e6) + (color - l->before[row] + 0.5) * COLOR_SIZE;
		v = FIRST_ROW + (row + 0.5) * COLOR_SIZE;
	}
	to_rgb(out, l->brightness[in[0] << 2 | in[1] >> 6], u, v);
}

/* The first bytes of all pixels of a row come first, then the second ones, and so on.
 * Each of these groups consists of runs, which don't pass its end. */
static size_t
unpack_group(const uint8_t *in, size_t size, uint8_t *out, int w)
PROMISE(
	needs(size <= 1 << 28 && object(in, size) && w >= 1 && w <= 1 << 22 && object(out, w))
	writes(bytes(out, w))
	gives(returned <= size)
)
{
	size_t at = 0;
	for (int x = 0; x < w;)
	LOOP(writes(x, at, bytes(out, w)) keeps(x >= 0 && x <= w && at <= size) lessens(size - at))
	{
		if (size - at < 2)
			return 0;
		const int code = in[at++], run = code >= 128, count = run ? code - 126 : code;
		int n = count < w - x ? count : w - x;
		if (run)
			memset(out + x, in[at++], n);
		else {
			if (size - at < (size_t) n)
				return 0;
			memcpy(out + x, in + at, n);
			at += n;
		}
		x += n;
	}
	return at;
}

size_t
tiff_log_row(const TiffLog *l, const uint8_t *in, size_t size, uint8_t *bytes, uint8_t *out, int w)
{
	if (l->kind == LOG_COLORS24) {
		if (size / 3 < (size_t) w)
			return 0;
		for (int x = 0; x < w; x++)
		COUNTS(x, w, whole(out))
			short_pixel(l, in + 3 * x, out + 3 * x);
		return 3 * (size_t) w;
	}
	const int groups = l->kind == LOG_GRAY ? 2 : 4;
	size_t at = 0;
	for (int i = 0; i < groups; i++)
	LOOP(writes(i, at, whole(bytes)) keeps(i >= 0 && i <= groups && at <= size) lessens(groups - i))
	{
		const size_t n = unpack_group(in + at, size - at, bytes + (size_t) i * w, w);
		if (!n)
			return 0;
		at += n;
	}
	for (int x = 0; x < w; x++)
	COUNTS(x, w, whole(out))
	{
		const double L = brightness(l, bytes[x] << 8 | bytes[w + x]);
		if (l->kind == LOG_GRAY)
			out[x] = byte_of_light(L);
		else
			to_rgb(out + 3 * x, L, (bytes[2 * w + x] + 0.5) / 410, (bytes[3 * w + x] + 0.5) / 410);
	}
	return at;
}
