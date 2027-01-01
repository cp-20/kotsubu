/* vp8/encoder.c against the decoder of libwebp. Each block is predicted from
 * the ones before it, so any difference between both goes on to the lowest row.
 * There, the pixels have to be the same. The others can only be as far from the
 * source as rounding with their quantizers allows. */
#include <webp/decode.h>
#include "../vp8/encoder.c"
#include "check.h"

enum Kind { FLAT, AREAS, SMOOTH, DRAWING, BLACK_AND_WHITE, MIXED, NOISE, KINDS };

typedef struct {
	int w, h, planar, opaque;
	uint8_t *pixels, *alpha, *planes;
	Above *lowest;                 /* what the encoder would predict a next row from */
} Source;

static Error errors[2][2];         /* brightness and colors, with fine quantizers and all others */
static long pictures;
/* Draw only large pictures of noise */
static int only_noise;

static uint8_t
value_at(enum Kind kind, int x, int y, int channel, unsigned base)
{
	switch (kind) {
	case FLAT: return base >> 8 * channel;
	/* Some macroblocks in there are the same as those above or to the left. */
	case AREAS: return (base >> 5 * (x >> 6 & 3) & 31) * (2 * (y >> 5) + channel + 3) * 11;
	case SMOOTH: return 128 + 100 * sin((x + (channel + 1) * 0.3 * y) * (1 + (base & 7)) / 40 + channel);
	case DRAWING: return ((x >> 3) + (y >> 2) & 3) * 80 + (x * y % 23 < 3 ? channel * 7 : 0);
	case BLACK_AND_WHITE: return 255 * some(2);
	/* Each macroblock has its own strength and brightness. */
	case MIXED: {
		const unsigned own = ((x >> 4) * 73 + (y >> 4) * 151 + base) * 2654435761u >> 20;
		return 30 + (own >> 4 & 127) + (channel ? 0 : some(1 + (own & 15 ? 1 << (own & 7) : 0)) / 2);
	}
	default: return some(256);
	}
}

static Source
draw(void)
{
	Source p = { .planar = some(2), .opaque = some(2) };
	/* Enough rows for several runs, or enough columns for a full block of memory */
	const int shape = some(20);
	const enum Kind kind = only_noise ? NOISE : shape == 4 || shape == 5 ? MIXED : some(KINDS);
	const unsigned base = some(1 << 24);
	p.w = 1 + some(shape < 2 ? 700 : 80);
	p.h = 1 + some(shape == 2 ? 400 : 80);
	/* The modes of a picture with more than 800 macroblocks are chosen in another way. */
	if (shape == 3 && !some(5)) {
		p.w = 420 + some(100);
		p.h = 420 + some(100);
	}
	/* Small pictures have the same steps everywhere. */
	if (kind == MIXED && shape < 6) {
		p.opaque = 1;
		p.w = 160 + some(100);
		p.h = 160 + some(100);
	}
	if (only_noise)
		p.w = p.h = 96;
	if (some(2))
		p.h = (p.h + 15) & ~15;
	const int stride = vp8_stride(p.w), rows = vp8_rows(p.h);
	if (p.planar) {
		p.planes = malloc((size_t) stride * rows * 3 / 2);
		for (int y = 0; y < rows; y++)
			for (int x = 0; x < stride; x++)
				p.planes[y * stride + x] = 16 + value_at(kind, x, y, 0, base) * 219 / 255;
		for (int i = 0; i < 2; i++)
			for (int y = 0; y < rows / 2; y++)
				for (int x = 0; x < stride / 2; x++)
					p.planes[(stride * rows) + (i * rows / 2 + y) * stride / 2 + x] = 16 + value_at(kind, x, y, 1 + i, base) * 224 / 255;
		return p;
	}
	p.pixels = malloc(4 * (size_t) p.w * p.h);
	p.alpha = malloc((size_t) p.w * p.h);
	for (int i = 0; i < p.w * p.h; i++) {
		for (int c = 0; c < 3; c++)
			p.pixels[4 * i + c] = value_at(kind, i % p.w, i / p.w, c, base);
		p.alpha[i] = p.pixels[4 * i + 3] = p.opaque || i / p.w / 9 % 3 ? 255 : some(3) ? 0 : some(256);
	}
	return p;
}

static void
drop(Source *p)
{
	free(p->pixels);
	free(p->alpha);
	free(p->planes);
	free(p->lowest);
}

/* How much a pixel counts for the color that it shares with others. Nobody sees
 * one that is zero. */
static int
share_of(int alpha)
{
	return (alpha + 7) / 8;
}

/* ---- Colors for 2 x 2 pixels, one pixel after the other ---- */

/* Blue, green or red of an opaque picture. Behind an edge, the last pixel goes on. */
static int
channel_at(const Source *p, int x, int y, int c)
{
	return p->pixels[4 * ((y < 0 ? 0 : smaller(y, p->h - 1)) * p->w + (x < 0 ? 0 : smaller(x, p->w - 1))) + c];
}

static int
alpha_at(const Source *p, int x, int y)
{
	return p->opaque ? 255 : p->alpha[(y < 0 ? 0 : smaller(y, p->h - 1)) * p->w + (x < 0 ? 0 : smaller(x, p->w - 1))];
}

/* The largest alpha of the 2 x 2 pixels of a color */
static int
most_of_group(const Source *p, int x, int y)
{
	int most = 0;
	for (int k = 0; k < 4; k++) {
		const int alpha = alpha_at(p, 2 * x + k % 2, 2 * y + k / 2);
		most = alpha > most ? alpha : most;
	}
	return most;
}

/* A pixel gets 3 quarters of the colors of its own column of groups, and a quarter of the one that is nearer. At an edge, there isn't
 * any, so it gets this quarter from its own one, too. This is how many quarters it gets from a column, and the same for rows. */
static int
quarters_of(int pixel, int group, int size)
{
	const int own = pixel / 2, next = pixel % 2 ? own + 1 : own - 1, there = next >= 0 && next <= (size - 1) / 2 ? next : own;
	return 3 * (own == group) + (there == group);
}

/* Does this pixel show more of the color of a group than that one's own pixels, whose largest alpha is `most`? */
static int
shows_more(int w, int h, int px, int py, int x, int y, int alpha, int most)
{
	return (px / 2 != x || py / 2 != y) && alpha * quarters_of(px, x, w) * quarters_of(py, y, h) > 9 * most;
}

/* What libwebp adds to its brightness for each color, and the parts of blue, green and red in the luminance */
static const double SHOWN[3][2] = { { 33050 / 16384., 0 }, { -6418 / 16384., -13319 / 16384. }, { 0, 26149 / 16384. } }, PARTS[3] = { 9 / 128., 92 / 128., 27 / 128. };

static double
light_at(double value)
{
	return value * value;
}

/* Is some color in a macroblock very different from the one beside it? In a picture with more than 800 macroblocks, only the colors of
 * groups count, and only if they are twice as different. */
static int
has_uneven_colors(const Source *p, int left, int top, const uint8_t plain[2][8][8])
{
	const int large = (p->w + 15) / 16 * ((p->h + 15) / 16) > 800, limit = large ? 42 : 21;
	for (int y = -1; y < 16 && !large; y++)
		for (int x = -1; x < 16; x++)
			for (int c = 0; c < 4; c++) {
				const int down = c & 1, x2 = x + !down, y2 = y + down, channel = c & 2;
				const int across = x < 0 || x2 > 15, along = y < 0 || y2 > 15;
				/* The corners don't count. In a group, the lower two pixels aren't compared with each other. Across an
				 * edge, there have to be 16 columns, or both rows of a group. */
				if ((across && along) || (across ? down : along ? !down : down ? y & 1 : x & 1 || y & 1))
					continue;
				if (!alpha_at(p, left + x, top + y) || !alpha_at(p, left + x2, top + y2))
					continue;
				/* Pictures with transparent parts go on behind their edges here. */
				if (p->opaque && (left + x < 0 || top + y < 0 || (across && left + x2 >= p->w) || (along && (top + y2 >= p->h || left + 16 > p->w)) || (across && top + (y | 1) >= p->h)))
					continue;
				const int a = channel_at(p, left + x, top + y, channel) - channel_at(p, left + x, top + y, 1);
				const int b = channel_at(p, left + x2, top + y2, channel) - channel_at(p, left + x2, top + y2, 1);
				if (abs(a - b) > 48)
					return 1;
			}
	/* Zero stands for a group that nobody sees. */
	for (int c = 0; c < 2; c++)
		for (int i = 0; i < 64; i++) {
			const int own = plain[c][i / 8][i % 8], next = i % 8 < 7 ? plain[c][i / 8][i % 8 + 1] : 0, below = i < 56 ? plain[c][i / 8 + 1][i % 8] : 0;
			if (own && ((next && abs(own - next) > limit) || (below && abs(own - below) > limit)))
				return 1;
		}
	return 0;
}

/* Blue, green and red, times 2^15 */
static const int TINTS[2][3] = { { 14392, -9535, -4857 }, { -2340, -12052, 14392 } };

/* The color of a group from four times each of its channels, in eighths of a level. There is half a level more to round. */
static int
eighths_of(const double four[3], int second)
{
	double sum = 4 * 255 * 16512;
	for (int c = 0; c < 3; c++)
		sum += four[c] * TINTS[second][c];
	return floor(sum / (1 << 14));
}

/* The same in whole levels */
static int
tint_of(const double four[3], int second)
{
	return eighths_of(four, second) >> 3;
}

/* Four times the mean of a channel in a group, or in its light. Each one counts by its opacity. Returns 0 if nobody sees the group. */
static int
add_group(const Source *p, int x, int y, double plain[3], double light[3])
{
	int sums[3] = { 0 }, squares[3] = { 0 }, all = 0;
	for (int k = 0; k < 4; k++) {
		const int alpha = alpha_at(p, x + k % 2, y + k / 2), share = share_of(alpha);
		all += share;
		for (int c = 0; c < 3; c++) {
			const int value = channel_at(p, x + k % 2, y + k / 2, c);
			sums[c] += share * value;
			squares[c] += share * value * value;
		}
	}
	for (int c = 0; c < 3 && all; c++) {
		plain[c] = 4. * sums[c] / all;
		light[c] = floor(2 * sqrt((int) ((float) (4 * squares[c]) / all)) + 0.5);
	}
	return all;
}

/* The same for the 4 x 4 pixels around a group, each by its alpha, if one that isn't its own shows more of its color. Otherwise,
 * this returns 0. */
static int
add_around(const Source *p, int x, int y, double plain[3], double light[3])
{
	int sums[3] = { 0 }, squares[3] = { 0 }, all = 0, more = 0;
	for (int k = 0; k < 16; k++) {
		const int px = 2 * x + k % 4 - 1, py = 2 * y + k / 4 - 1;
		if (p->opaque || px < 0 || py < 0 || px >= p->w || py >= p->h)
			continue;
		const int alpha = alpha_at(p, px, py);
		more |= shows_more(p->w, p->h, px, py, x, y, alpha, most_of_group(p, x, y));
		all += alpha;
		for (int c = 0; c < 3; c++) {
			const int value = channel_at(p, px, py, c);
			sums[c] += alpha * value;
			squares[c] += alpha * value * value;
		}
	}
	for (int c = 0; c < 3 && more; c++) {
		plain[c] = (int) ((float) (4 * sums[c]) / (float) all + 0.5f);
		light[c] = floor(2 * sqrt((int) ((float) (4 * squares[c]) / (float) all)) + 0.5);
	}
	return more;
}

/* Are all pixels in two rows of a macroblock and beside it opaque? Then the encoder compares their exact colors. */
static int
is_opaque(const Source *p, int left, int y)
{
	int all = 255;
	for (int i = 0; i < 40; i++)
		all = smaller(all, alpha_at(p, left - 2 + i % 20, y + i / 20));
	return all == 255;
}

/* The squares of how far both colors of a group are from gray: 16 times that in levels, exactly, from its pixels. Or 64 times
 * from eighths of a level */
static void
find_strength(const Source *p, int x, int y, int exact, const double plain[3], const double light[3], double far[2])
{
	double mean[2][3] = { { 0 } };
	for (int c = 0; c < 3; c++) {
		for (int k = 0; k < 4; k++) {
			const int value = channel_at(p, x + k % 2, y + k / 2, c);
			mean[0][c] += value;
			mean[1][c] += value * value;
		}
		mean[1][c] = 2 * sqrt(mean[1][c]);
	}
	for (int i = 0; i < 2; i++) {
		const double *const m = mean[i], gray = 0.114 * m[0] + 0.587 * m[1] + 0.299 * m[2];
		const double u = exact ? (m[0] - gray) / 1.772 : eighths_of(i ? light : plain, 0) - 1028, v = exact ? (m[2] - gray) / 1.402 : eighths_of(i ? light : plain, 1) - 1028;
		far[i] = u * u + v * v;
	}
}

/* Is a comparison of such squares too close to say, because the encoder has floats with 24 digits? */
static int
is_close(const double far[2], double difference)
{
	return fabs(difference) < 2e-6 * (far[0] + far[1]);
}

/* Is one of the groups in and around a macroblock about as far from gray by both means, so that rounding could decide, but with different
 * colors? Then the macroblock keeps the usual samples. Behind an edge, the last pixels go on. */
static int
has_ties(const Source *p, int left, int top, int *close)
{
	int tied = 0;
	for (int i = 0; i < 100; i++) {
		const int x = left + 2 * (i % 10) - 2, y = top + 2 * (i / 10) - 2, exact = is_opaque(p, left, y);
		double plain[3], light[3], far[2];
		if (!add_group(p, x, y, plain, light))
			continue;
		for (int c = 0; c < 3; c++)
			plain[c] = floor(plain[c] + 0.5);
		if (hypot(eighths_of(plain, 0) - eighths_of(light, 0), eighths_of(plain, 1) - eighths_of(light, 1)) <= 8 * 6)
			continue;
		find_strength(p, x, y, exact, plain, light, far);
		const double doubt = (exact ? 4 * 0.02 : 8 * 0.375) * sqrt(2 * (far[0] + far[1]));
		tied |= fabs(far[1] - far[0]) <= doubt;
		*close |= is_close(far, fabs(far[1] - far[0]) - doubt);
	}
	return tied;
}

/* Behind the edges of the picture, the last color goes on, and not that of the last pixel. */
static void
repeat_last(const Source *p, int left, int top, uint8_t color[2][8][8])
{
	for (int i = 0; i < 128; i++) {
		const int x = smaller(i % 8, (p->w + 1 - left) / 2 - 1), y = smaller(i / 8 % 8, (p->h + 1 - top) / 2 - 1);
		color[i / 64][i / 8 % 8][i % 8] = color[i / 64][y][x];
	}
}

/* The colors that a decoder mixes for each pixel of the last macroblock of right_samples(), less 128 */
static double mixtures[16][16][2];
/* The colors of its groups and of those around it, less 128 */
static int tints[2][10][10];

/* The brightness of a pixel with its own color, as the encoder rounds it */
static int
usual_brightness(const Source *p, int x, int y)
{
	int sum = 0;
	for (int c = 0; c < 4; c++)
		sum += SHADES.bright[c & 1][c / 2] * (c == 3 ? 255 : channel_at(p, x, y, c));
	return sum >> 15;
}

/* The colors of a picture, and the brightness of each pixel before it's rounded, for a macroblock. A color that nobody
 * sees is zero, and their brightness has no meaning. Returns whether these aren't the usual samples, or -1 if that's too close
 * to say, because the encoder calculates with fewer digits. `shown` can have the colors of the macroblock that a decoder gets, in the
 * order of its blocks. The brightness depends on these. `doubt` has what that can change in the brightness. It is 0 only for pixels
 * that keep the usual brightness. */
static int
right_samples(const Source *p, int left, int top, double light[16][16], double doubt[16][16], uint8_t color[2][8][8], const uint8_t *shown)
{
	const int columns = (p->w + 1) / 2, rows = (p->h + 1) / 2;
	int seen[10][10], weights[10][10], close = 0;
	for (int y = 0; y < 8; y++)
		for (int x = 0; x < 8; x++) {
			double four[3], ignored[3];
			const int some = add_group(p, left + 2 * x, top + 2 * y, four, ignored);
			for (int c = 0; c < 2; c++) {
				color[c][y][x] = some ? tint_of(four, c) : 0;
				double more = 1e-4 * (1 << 17) / 14392, up[3] = { four[0] + more, four[1], four[2] + more }, down[3] = { four[0] - more, four[1], four[2] - more };
				close |= some && !p->opaque && tint_of(up, c) != tint_of(down, c);
			}
		}
	const int uneven = has_uneven_colors(p, left, top, color) && !has_ties(p, left, top, &close);
	for (int y = 0; y < 10; y++)
		for (int x = 0; x < 10; x++) {
			/* Behind an edge, the last group goes on. */
			const int column = left / 2 + x - 1, row = top / 2 + y - 1;
			const int px = 2 * (column < 0 ? 0 : smaller(column, columns - 1)), py = 2 * (row < 0 ? 0 : smaller(row, rows - 1));
			double plain[3] = { 0 }, by_light[3] = { 0 };
			seen[y][x] = add_group(p, px, py, plain, by_light) > 0;
			/* Faint groups get a part of the colors around them later, so they count less. */
			weights[y][x] = smaller(8, (3 * most_of_group(p, px / 2, py / 2) + 31) / 32);
			for (int c = 0; c < 3; c++)
				plain[c] = floor(plain[c] + 0.5);
			double far[2];
			find_strength(p, px, py, is_opaque(p, left, py), plain, by_light, far);
			close |= uneven && seen[y][x] && is_close(far, far[1] - far[0]) && (tint_of(plain, 0) != tint_of(by_light, 0) || tint_of(plain, 1) != tint_of(by_light, 1));
			const double *const four = far[1] > far[0] ? by_light : plain;
			for (int c = 0; c < 2; c++) {
				tints[c][y][x] = seen[y][x] ? tint_of(four, c) - 128 : 0;
				if (uneven && x > 0 && x < 9 && y > 0 && y < 9)
					color[c][y - 1][x - 1] = seen[y][x] ? tints[c][y][x] + 128 : 0;
			}
			const int i = (px - left) / 2, j = (py - top) / 2;
			for (int c = 0; c < 2 && shown && px >= left && i < 8 && py >= top && j < 8; c++) {
				tints[c][y][x] = shown[64 * c + 16 * (j / 4 * 2 + i / 4) + i % 4 * 4 + j % 4] - 128;
				weights[y][x] = 8;
			}
		}
	for (int y = 0; y < 16; y++)
		for (int x = 0; x < 16; x++) {
			double value[3], mixed[2], luminance = 0, m = 0, squares = 0;
			for (int c = 0; c < 3; c++) {
				value[c] = channel_at(p, left + x, top + y, c);
				luminance += PARTS[c] * light_at(value[c]);
			}
			light[y][x] = 16 + 219 / 255. * (0.114 * value[0] + 0.587 * value[1] + 0.299 * value[2]);
			doubt[y][x] = 0;
			const int i = x / 2 + 1, j = y / 2 + 1, beside = x & 1 ? i + 1 : i - 1, other = y & 1 ? j + 1 : j - 1;
			/* Groups that nobody sees take no part. */
			const int w[4] = { 9 * weights[j][i], 3 * weights[j][beside], 3 * weights[other][i], weights[other][beside] }, parts = w[0] + w[1] + w[2] + w[3];
			int other_tint = 0;
			for (int c = 0; c < 2; c++) {
				mixed[c] = mixtures[y][x][c] = trunc((w[0] * tints[c][j][i] + w[1] * tints[c][j][beside] + w[2] * tints[c][other][i] + w[3] * tints[c][other][beside]) * 16.0 / (parts ? parts : 1)) / 16;
				const double own = (value[0] * TINTS[c][0] + value[1] * TINTS[c][1] + value[2] * TINTS[c][2]) / (1 << 15);
				other_tint |= own - mixed[c] < -1 || own - mixed[c] >= 1;
			}
			if (!uneven || !other_tint)
				continue;
			double added[3];
			for (int c = 0; c < 3; c++) {
				added[c] = SHOWN[c][0] * mixed[0] + SHOWN[c][1] * mixed[1];
				m += PARTS[c] * added[c];
				squares += PARTS[c] * added[c] * added[c];
			}
			/* The mean of (gray + added)^2 is (gray + m)^2 + squares - m^2. */
			const double rest = luminance - squares + m * m, gray = sqrt(fmax(0, rest)) - m;
			/* The factors of the encoder have 15 digits, and its floats 24. Near zero, the root makes that larger. */
			const double off = 0.01 + (fabs(mixed[0]) + fabs(mixed[1])) * sqrt(squares) / (1 << 15);
			doubt[y][x] = 1e-9 + 219 / 255. * (sqrt(fmax(0, rest + off)) - sqrt(fmax(0, rest - off)));
			/* The encoder cuts off fractions, so for numbers below 0, it adds up to 1 more. */
			if (16 + 219 / 255. * gray < 0)
				doubt[y][x] += 1;
			light[y][x] = fmin(255, fmax(0, 16 + 219 / 255. * gray));
		}
	for (int y = 0; y < 8; y++)
		for (int x = 0; x < 8; x++) {
			double plain[3], by_light[3], far[2];
			if (left / 2 + x >= columns || top / 2 + y >= rows || !add_around(p, left / 2 + x, top / 2 + y, plain, by_light))
				continue;
			find_strength(p, 0, 0, 0, plain, by_light, far);
			for (int c = 0; c < 2; c++)
				color[c][y][x] = tint_of(uneven && far[1] > far[0] ? by_light : plain, c);
		}
	repeat_last(p, left, top, color);
	return close ? -1 : uneven;
}

/* A macroblock of a still picture, as the encoder loads it */
static void
load_still(Blocks *b, const Source *p, int column, int row, float allowed)
{
	const Picture picture = { .allowed = allowed, .bgra = p->pixels, .alpha = p->opaque ? NULL : p->alpha, .alpha_bytes = p->w * p->h, .stride = 4 * p->w, .width = p->w, .height = p->h, .bytes = 4 * p->w * p->h };
	Strip strip;
	strip_of(&picture, row, &strip);
	int least = 255, most = 0;
	for (int i = 0; i < 256; i++) {
		const int alpha = alpha_at(p, 16 * column + i % 16, 16 * row + i / 16);
		least = smaller(least, alpha);
		most = most > alpha ? most : alpha;
	}
	load_pixels(b, &strip, column, (least < 255 ? UNSEEN_CLEAR : 0) | (most ? 0 : UNSEEN_LIGHT));
}

/* What the encoder did for the light of the groups in all macroblocks: how many have moved colors, how many have smaller moves than usual
 * because of their colors or their brightness, and how many keep their colors because of the brightness */
typedef struct {
	long moved, less_color, less_light, kept;
} Corrected;

/* Does the encoder correct the light of the groups in a macroblock with uneven colors? Only if it and the two pixels around it are
 * opaque. In a picture with transparent parts, there have to be such pixels on its left and right. */
static int
is_corrected(const Source *p, int left, int top)
{
	if (!p->opaque && (!left || left > p->w - 18 || top + 16 > p->h))
		return 0;
	for (int i = 0; i < 400; i++)
		if (alpha_at(p, left - 2 + i % 20, top - 2 + i / 20) < 255)
			return 0;
	return 1;
}

/* A number with a fraction that floats could round to another whole number */
static int
is_unsure(double value, double most)
{
	return fabs(value - floor(value + 0.5)) < most;
}

static int
limited(int move, int farthest)
{
	return move > farthest ? farthest : move < -farthest ? -farthest : move;
}

static int
sum_of_squares(const int move[64], int farthest)
{
	int sum = 0;
	for (int i = 0; i < 64; i++)
		sum += limited(move[i], farthest) * limited(move[i], farthest);
	return sum;
}

/* Correct the samples that right_samples() has found, with its mixtures. A decoder should show as much light of each channel in each group as there is
 * in the source, so the colors move by up to 3, and the brightness with them. Returns 0 if they stay, and -1 if that's too close to say. */
static int
correct(const Source *p, int left, int top, double allowed, double light[16][16], double doubt[16][16], uint8_t color[2][8][8], Corrected *found)
{
	if (allowed <= 0)
		return 0;
	static const double WEIGHTS[2][3] = { { 112, -74.203, -37.797 }, { -18.214, -93.786, 112 } };
	int move[2][64], unsure = 0;
	double by[2][64];
	for (int i = 0; i < 64; i++) {
		double missing[3], root[3];
		for (int c = 0; c < 3; c++) {
			double source = 0, shown = 0;
			for (int k = 0; k < 4; k++) {
				const int x = i % 8 * 2 + k % 2, y = i / 8 * 2 + k / 2, value = channel_at(p, left + x, top + y, c);
				/* In eighths of a level: 9539 is 8 / 32 * 255 / 219 with 15 digits. */
				const int bright = doubt[y][x] > 0 ? floor(light[y][x] + 0.5) : usual_brightness(p, left + x, top + y);
				const double gray = floor(32. * (bright - 16) * 9539 / 32768 + 0.5);
				const double u = 16 * mixtures[y][x][0], v = 16 * mixtures[y][x][1];
				const double added = c == 0 ? u + floor(u * 282 / 32768 + 0.5) : c == 1 ? floor(u * -6418 / 32768 + 0.5) + floor(v * -13319 / 32768 + 0.5) : floor(v * 26149 / 32768 + 0.5);
				const double got = fmin(255, fmax(0, floor((gray + added + 4) / 8)));
				unsure |= doubt[y][x] > 0 && is_unsure(light[y][x] + 0.5, 1e-3 + doubt[y][x]);
				source += value * value;
				shown += got * got;
			}
			root[c] = sqrt(shown);
			missing[c] = sqrt(source) - root[c];
		}
		for (int c = 0; c < 2; c++) {
			double sum = 0;
			for (int k = 0; k < 3; k++)
				sum += 0.35 / 255 * WEIGHTS[c][k] * missing[k];
			unsure |= fabs(sum) < 3 && is_unsure(sum + 0.5, 1e-4);
			int same = 1;
			for (int k = 0; k < 8; k++)
				same &= tints[k / 4][i / 8 + 1][i % 8 + 1] == tints[k / 4][i / 8 + 1 + (k % 4 - 1) % 2][i % 8 + 1 + (k % 4 - 2) % 2];
			move[c][i] = same ? 0 : limited(floor(sum + 0.5), 3);
		}
		/* The light is a sum of squares: how much more of each channel one level of a color adds, against one level of brightness. In 1/16 */
		const double all = 9 * root[0] + 92 * root[1] + 27 * root[2] + 1;
		for (int c = 0; c < 2; c++)
			by[c][i] = -16 * 219 / 255. * (9 * root[0] * SHOWN[0][c] + 92 * root[1] * SHOWN[1][c] + 27 * root[2] * SHOWN[2][c]) / all;
	}
	if (sum_of_squares(move[0], 3) + sum_of_squares(move[1], 3) < 64)
		return unsure ? -1 : 0;
	for (int farthest = 3; farthest; farthest /= 2) {
		uint8_t to[2][8][8];
		int less = 0, lit[64], sums[4] = { 0 }, fuzz = 0, too_much = 0;
		for (int c = 0; c < 2; c++) {
			int own = farthest;
			while (own && sum_of_squares(move[c], own) > floor(36 * allowed * allowed + 1e-3))
				own--;
			less |= own < farthest;
			for (int i = 0; i < 64; i++)
				to[c][i / 8][i % 8] = 128 + limited(color[c][i / 8][i % 8] - 128 + limited(move[c][i], own), 112);
		}
		repeat_last(p, left, top, to);
		for (int i = 0; i < 64; i++) {
			double sum = 0;
			for (int c = 0; c < 2; c++)
				sum += (to[c][i / 8][i % 8] - color[c][i / 8][i % 8]) * by[c][i];
			lit[i] = trunc(sum);
			fuzz += sum != 0 && is_unsure(sum, 1e-3) ? 2 * abs(lit[i]) + 1 : 0;
			sums[i / 32 * 2 + i / 4 % 2] += lit[i] * lit[i];
		}
		for (int k = 0; k < 4; k++) {
			const double over = sums[k] - 64 * floor(24 * allowed * allowed + 1e-3);
			too_much |= over > 0;
			unsure |= fabs(over) <= fuzz;
		}
		if (too_much)
			continue;
		if (unsure)
			return -1;
		for (int i = 0; i < 256; i++) {
			const int x = i % 16, y = i / 16;
			double sum = 0;
			for (int k = 0; k < 4; k++) {
				/* The own group, and those that are nearest. What is behind an edge is like the last group, and others stay. */
				const int gx = left / 2 + x / 2 + (k & 1 ? x % 2 * 2 - 1 : 0), gy = top / 2 + y / 2 + (k & 2 ? y % 2 * 2 - 1 : 0);
				const int i = (gx < 0 ? 0 : smaller(gx, (p->w + 1) / 2 - 1)) - left / 2, j = (gy < 0 ? 0 : smaller(gy, (p->h + 1) / 2 - 1)) - top / 2;
				sum += i >= 0 && i < 8 && j >= 0 && j < 8 ? (double[4]) { 9, 3, 3, 1 }[k] / 256 * lit[8 * j + i] : 0;
			}
			light[y][x] = fmin(255, fmax(0, light[y][x] + sum));
			doubt[y][x] += sum ? 0.51 : 0;
		}
		memcpy(color, to, sizeof(to));
		found->moved++;
		found->less_color += less;
		found->less_light += farthest < 3;
		return 1;
	}
	found->kept += !unsure;
	return unsure ? -1 : 0;
}

/* The samples of a macroblock as the encoder loads it, and those of the plain code, see right_samples() */
static int
find_samples(const Source *p, int column, int row, float allowed, Blocks *b, double light[16][16], double doubt[16][16], uint8_t color[2][8][8], Corrected *found)
{
	const int left = 16 * column, top = 16 * row, corrected = is_corrected(p, left, top);
	load_still(b, p, column, row, allowed);
	const int uneven = right_samples(p, left, top, light, doubt, color, p->opaque || corrected ? NULL : (const uint8_t *) b->chroma);
	return uneven > 0 && corrected && correct(p, left, top, allowed, light, doubt, color, found) < 0 ? -1 : uneven;
}

/* How far a wave with this step can be from the source, as webpPrecision in Lossy.lean says: `part` of a step, and a bit for the numbers
 * of the encoder */
static double
wave_error(double part, int step)
{
	return part * step + 0.55 * step * step / (1 << 14) + 0.62;
}

/* The largest error of a sample that rounding can lead to, and of the root of the sum of the squares in 4 x 4 of them */
typedef struct {
	double sample, block;
} Worst;

/* All waves of a block have their largest error here, with the sign that adds up in one of its samples. EFFORT_SMALL gives stronger waves
 * of brightness no level, and even more of them in a large picture. */
static Worst
worst_errors(const Vp8Tuning *t, int color, int large)
{
	const double least = t->effort != EFFORT_SMALL ? 0.55 : large ? 0.6 : 0.565;
	static const double at[2][4] = { { 1, 1.30657, 1, 0.5412 }, { 1, 0.5412, 1, 1.30657 } };    /* a wave in the first or the second sample */
	const int ac = vp8_ac_steps[t->step], place = clamp(t->step + t->second, 0, 127), second = vp8_ac_steps[place] * 155 / 100;
	const int dc = vp8_dc_steps[clamp(t->step + (color ? t->chroma_mean : t->mean), 0, color ? 117 : 127)];
	/* The mean of a block can also come from 16 waves of means. */
	const double means = (wave_error(0.55, 2 * vp8_dc_steps[place]) + 15 * wave_error(0.55, second < 8 ? 8 : second)) / 8 + 0.5;
	const double own = wave_error(0.55, dc), mean = color ? own : fmax(own, means);
	/* A quotient can be wrong by step / 2^14 of it, and the difference of two blocks is 4 * 255 at most. Then samples are
	 * rounded, here and in the decoder. */
	const double rest = 1020. * (color ? ac > dc ? ac : dc : fmax(ac, fmax(second, 2 * vp8_dc_steps[place]))) / (1 << 14), rounded = 1.1;
	Worst w = { 0, 0 };
	for (int i = 0; i < 4; i++) {
		double sum = 0, squares = 0;
		for (int k = 0; k < 16; k++) {
			const int waves = k % 4 + k / 4;
			const double error = !k ? mean : wave_error(color ? 0.55 : least + 0.08 * (waves - 1), ac);
			sum += at[i % 2][k % 4] * at[i / 2][k / 4] / 8 * error;
			squares += error * error / 4;
		}
		w = (Worst) { fmax(w.sample, sum + rest + rounded), sqrt(squares) + rest + 4 * rounded };
	}
	return w;
}

/* Add the error of a sample, and compare it with the largest one that can be. */
static void
judge_sample(const char *name, Error *all, double *squares, double error, Worst worst)
{
	add_error(all, error);
	*squares += error * error;
	if (fabs(error) > worst.sample)
		fail("%s: a sample is wrong by %.1f, but rounding can only change it by %.1f", name, fabs(error), worst.sample);
	else if (*squares > worst.block * worst.block)
		fail("%s: a block is wrong by %.1f, but rounding can only change it by %.1f", name, sqrt(*squares), worst.block);
}

static void
compare(const char *name, const Source *p, const uint8_t *payload, size_t size, int fine, const Vp8Tuning *tuning)
{
	uint8_t *const file = calloc(1, size + 21);
	memcpy(file, "RIFF\0\0\0\0WEBPVP8 ", 16);
	const uint32_t whole = 12 + size + (size & 1), part = size;
	memcpy(file + 4, &whole, 4);
	memcpy(file + 16, &part, 4);
	memcpy(file + 20, payload, size);
	WebPDecoderConfig c;
	WebPInitDecoderConfig(&c);
	c.options.bypass_filtering = 1;    /* so that these are the pixels which predict others */
	c.output.colorspace = MODE_YUV;
	pictures++;
	if (WebPDecode(file, whole + 8, &c) != VP8_STATUS_OK || c.output.width != p->w || c.output.height != p->h) {
		fail("%s: not decodable", name);
		free(file);
		return;
	}
	const WebPYUVABuffer *const got = &c.output.u.YUVA;
	const int stride = vp8_stride(p->w), rows = vp8_rows(p->h);
	const int exact = !p->planar;
	double (*const light)[16][16] = malloc(exact ? sizeof(*light) * (stride / 16) * (rows / 16) : 1);
	uint8_t (*const tints)[2][8][8] = malloc(exact ? sizeof(*tints) * (stride / 16) * (rows / 16) : 1);
	double (*const doubt)[16][16] = malloc(exact ? sizeof(*doubt) * (stride / 16) * (rows / 16) : 1);
	double *const squares = calloc(stride / 4 * (rows / 4) * 2, sizeof(double));
	const int large = stride / 16 * (rows / 16) > LARGE_PICTURE;
	const Worst bright = worst_errors(tuning, 0, large), colored = worst_errors(tuning, 1, large);
	uint8_t *const close = calloc(stride / 16, rows / 16);
	Corrected corrected = { 0 };
	for (int i = 0; exact && i < stride / 16 * (rows / 16); i++) {
		const int column = i % (stride / 16), row = i / (stride / 16);
		Blocks b;
		close[i] = find_samples(p, column, row, tuning->allowed, &b, light[i], doubt[i], tints[i], &corrected) < 0;
	}
	for (int y = 0; y < p->h; y++)
		for (int x = 0; x < p->w; x++) {
			if (!p->planar && !p->opaque && !p->alpha[y * p->w + x])
				continue;
			const int at = y / 16 * (stride / 16) + x / 16;
			if (close[at])
				continue;
			const double want = p->planar ? p->planes[y * stride + x] : light[at][y % 16][x % 16], unsure = p->planar ? 0 : doubt[at][y % 16][x % 16];
			judge_sample(name, &errors[0][!fine], &squares[y / 4 * (stride / 4) + x / 4], got->y[y * got->y_stride + x] - want, (Worst) { bright.sample + unsure, bright.block + 4 * unsure });
		}
	for (int i = 0; i < 2; i++)
		for (int y = 0; y < (p->h + 1) / 2; y++)
			for (int x = 0; x < (p->w + 1) / 2; x++) {
				const double want = p->planar ? p->planes[stride * rows + (i * rows / 2 + y) * stride / 2 + x] :
					tints[y / 8 * (stride / 16) + x / 8][i][y % 8][x % 8];
				if (want < 0 || (exact && (!want || close[y / 8 * (stride / 16) + x / 8])))
					continue;
				double *const sum = &squares[stride / 4 * (rows / 4) + i * (stride / 8) * (rows / 8) + y / 4 * (stride / 8) + x / 4];
				judge_sample(name, &errors[1][!fine], sum, (i ? got->v : got->u)[y * got->u_stride + x] - want, colored);
			}
	if (p->h % 16 == 0) {
		const int half = (p->w + 1) / 2, last = p->h / 2 - 1;
		if (memcmp(got->y + (p->h - 1) * got->y_stride, p->lowest->y, p->w) || memcmp(got->u + last * got->u_stride, p->lowest->u, half) ||
			memcmp(got->v + last * got->v_stride, p->lowest->v, half))
			fail("%s: the encoder predicts from other pixels", name);
	}
	WebPFreeDecBuffer(&c.output);
	free(file);
	free(light);
	free(tints);
	free(doubt);
	free(squares);
	free(close);
}

static uint8_t *
copy_plane(const uint8_t *p, int stride, int w, int h, int distance)
{
	uint8_t *const out = malloc((size_t) distance * (h - 1) + w);
	for (int y = 0; y < h; y++)
		memcpy(out + (size_t) y * distance, p + (size_t) y * stride, w);
	return out;
}

/* Nothing is there behind the last column and row of these planes. */
static int
add_exact_planes(Vp8 *v, const Source *p)
{
	const int from = vp8_stride(p->w), stride = from + 16 * some(3), w = (p->w + 1) / 2, h = (p->h + 1) / 2;
	const uint8_t *const colors = p->planes + from * vp8_rows(p->h);
	uint8_t *const y = copy_plane(p->planes, from, p->w, p->h, stride), *const a = copy_plane(colors, from / 2, w, h, stride / 2);
	uint8_t *const b = copy_plane(colors + from * vp8_rows(p->h) / 4, from / 2, w, h, stride / 2);
	const int added = vp8_add_visible_planes(v, &(Vp8Planes) { y, a, b, stride }, p->w, p->h, NULL);
	free(y);
	free(a);
	free(b);
	return added;
}

static int
add(Vp8 *v, const Source *p)
{
	/* Nothing may depend on what is behind the rows. */
	const int stride = p->w + some(9);
	if (p->planar && some(2))
		return vp8_add_planes(v, p->planes, p->w, p->h);
	if (p->planar)
		return add_exact_planes(v, p);
	uint8_t *const pixels = malloc(4 * ((size_t) stride * (p->h - 1) + p->w));
	for (int y = 0; y < p->h; y++)
		memcpy(pixels + 4 * (size_t) y * stride, p->pixels + 4 * (size_t) y * p->w, 4 * p->w);
	const int added = vp8_add(v, pixels, 4 * stride, p->w, p->h, p->opaque ? NULL : p->alpha, 0);
	free(pixels);
	return added;
}

/* Many macroblocks have 16 modes, also some without any levels. But next to a few
 * modes, these cost too much. */
static void
change_choices(Vp8 *v)
{
	v->settings.penalty = -(1 << 16);
	for (int above = 0; above < SUBMODES; above++)
		for (int left = 0; left < SUBMODES; left++)
			if (!some(8))
				for (int mode = 0; mode < SUBMODES; mode++)
					v->prices.score[above][left][mode] = 1 << 24 | mode;
	find_least(&v->prices);
}

/* How many queues had several tables of probabilities, and the macroblocks with each kind of steps */
static int divided_queues;
static long kinds_seen[STEP_KINDS];

/* Does the file say for as many macroblocks as the encoder has counted which steps they have? */
static void
compare_kinds(const char *name, const Vp8 *v, const Frame *f)
{
	uint32_t found[STEP_KINDS] = { 0 }, n;
	for (Run r = f->modes; r.symbols; skip_symbols(&r, n)) {
		const uint32_t *const symbol = next_symbols(&r, &n);
		for (uint32_t i = 0; i < n; i++) {
			const int row = symbol[i] >> 8 & 255;
			if (row >= ROW_STEPS && row < ROW_STEPS + 2 * STEP_KINDS && symbol[i] >> 24 == VEC_FIXED)
				found[(row - ROW_STEPS) / 2]++;
		}
	}
	if ((v->has_flat || v->has_varied) && memcmp(found, f->kinds, sizeof(found)))
		fail("%s: %u, %u, %u and %u macroblocks with each kind of steps, but %u, %u, %u and %u were chosen", name,
			found[0], found[1], found[2], found[3], f->kinds[0], f->kinds[1], f->kinds[2], f->kinds[3]);
}

/* Small pictures of the same queue share their probabilities, and all pictures share nothing else. */
static void
check(int round)
{
	Vp8Tuning t;
	vp8_tuning(&t, some(101));
	t.effort = some(3);
	const int fine = some(4);
	if (fine)
		t.step = some(6);
	if (some(2))
		vp8_tune_photo(&t);
	t.varied = some(2);
	t.guesses = some(2);
	t.parts = some(3) ? 0 : 1 << some(4);
	/* Large pictures are coded in several runs. */
	if (some(2))
		t.symbols = 3000;
	Vp8 *const v = vp8_new(&t);
	if (!some(4))
		change_choices(v);
	const int count = only_noise ? VP8_QUEUE : 1 + some(some(4) ? 3 : VP8_QUEUE);
	for (int again = 0; again < 2; again++) {
		Source list[VP8_QUEUE];
		for (int i = 0; i < count; i++) {
			list[i] = draw();
			if (!add(v, &list[i]))
				fail("round %d: out of memory", round);
			list[i].lowest = malloc(sizeof(Above));
			*list[i].lowest = v->above;
			compare_kinds("a new picture", v, &v->frames[i]);
		}
		if (v->count != count || !vp8_flush(v))
			fail("round %d: cannot code %d pictures", round, count);
		divided_queues += v->tables > 1;
		for (int i = 0; i < count; i++) {
			const size_t size = vp8_size(v, i);
			uint8_t *const payload = malloc(size);
			Output out = { 0 };
			vp8_write(v, i, &out);
			uint8_t *to = payload;
			for (const Piece *p = out.first; p; to += p->size, p = p->next)
				memcpy(to, p->data, p->size);
			output_clear(&out);
			char name[100];
			snprintf(name, sizeof(name), "round %d, picture %d of %d, %dx%d%s, step %d", round, i, count, list[i].w, list[i].h,
				list[i].planar ? ", planes" : list[i].opaque ? "" : ", alpha", t.step);
			/* The largest errors are those of the coarser steps. */
			Vp8Tuning coarsest = v->tuning;
			coarsest.step = v->steps[v->frames[i].kinds[COARSER_STEPS] ? COARSER_STEPS : USUAL_STEPS];
			for (int k = 0; k < STEP_KINDS; k++)
				kinds_seen[k] += v->frames[i].kinds[k];
			compare(name, &list[i], payload, size, fine, &coarsest);
			free(payload);
			drop(&list[i]);
		}
	}
	vp8_free(v);
}

/* What finer steps are worth in a macroblock, with whole numbers and with fractions, and that a finer step is finer */
static void
check_worth(int count)
{
	double most = 0;
	for (int round = 0; round < count; round++) {
		int16_t light[256] __attribute__((aligned(16)));
		double squares = 0, all = 0, sum = 0;
		const int middle = 16 + some(220), noise = 1 << some(8), areas = 1 << some(8);
		for (int i = 0; i < 16; i++) {
			double part = 0, own = 0;
			const int base = middle + (int) some(areas);
			for (int k = 0; k < 16; k++) {
				const int x = light[16 * i + k] = smaller(255, base + some(noise));
				part += x;
				own += x * x;
			}
			squares += (own - part * part / 16) / 256;
			all += own;
			sum += part;
		}
		const double variance = squares * 255 * 255 / 219 / 219, fine = fmin(log2(1 + variance), 10), level = fmin(fmax((sum / 256 - 16) * 255 / 219, 16), 240);
		const double first = fine < 4 ? 0.42 + (1.35 - 0.42) * fine / 4 : 1.35 + (-1.77 - 1.35) * (fine - 4) / 6;
		const double second = level < 80 ? -0.23 + 0.85 * (level - 16) / 64 : level < 160 ? 0.62 - 0.48 * (level - 80) / 80 : 0.14 - 0.67 * (level - 160) / 80;
		const float found = worth_of((const vec *) light);
		if ((all - sum * sum / 256) / 256 * 256 * 256 < 3600 ? found != NO_WORTH : fabs(found - first - second) > 1e-3)
			fail("finer steps are worth %.4f instead of %.4f", found, first + second);
		else if (found != NO_WORTH)
			most = fmax(most, fabs(found - first - second));
	}
	for (int step = 0; step < 128; step++) {
		const int finer = finer_step(step), coarser = coarser_step(step);
		const double less = vp8_ac_steps[finer] / (double) vp8_ac_steps[step], more = vp8_ac_steps[coarser] / (double) vp8_ac_steps[step];
		if (less < 27 / 32. || (finer && vp8_ac_steps[finer - 1] >= 27 / 32. * vp8_ac_steps[step]) || more > 37 / 32. || (coarser < 127 && vp8_ac_steps[coarser + 1] <= 37 / 32. * vp8_ac_steps[step]))
			fail("step %d has the finer one %d and the coarser one %d", step, finer, coarser);
	}
	printf("the worth of finer steps is at most %.6f off\n", most);
}

/* Flat areas between others, with coarse steps: a decoder gets nearly all of their colors right. Pictures without such an area don't say anything
 * about the steps of a macroblock. */
static void
check_flat(int count)
{
	long tinted = 0, blocks = 0, with = 0, without = 0, early = 0;
	for (int round = 0; round < count; round++) {
		Vp8Tuning t;
		vp8_tuning(&t, 1 + some(78));
		if (some(2))
			vp8_tune_photo(&t);
		t.effort = some(3);
		t.varied = some(2);
		const int large = some(8) == 0, across = 1 + some(large ? 40 : 12), down = 1 + some(large ? 60 : 12), w = 16 * across, h = 16 * down, pictures = large ? 1 : 1 + some(3);
		if (large)
			t.symbols = 500;
		Vp8 *const v = vp8_new(&t);
		uint8_t *planes[3], *flat[3];
		for (int k = 0; k < pictures; k++) {
			const int kind = some(4), busy = kind ? 2 + some(8) : 1;
			uint8_t color[3];
			planes[k] = malloc(w * h * 3 / 2);
			flat[k] = malloc(across * down);
			for (int row = 0; row < down; row++)
				for (int column = 0; column < across; column++) {
					if ((!row && !column) || some(30) == 0)
						for (int c = 0; c < 3; c++)
							color[c] = 20 + some(210);
					/* The first pictures of some rows have no flat macroblock, so a large one can begin without any. */
					flat[k][row * across + column] = some(busy) && !(kind == 1 && row < down / 2);
					for (int c = 0; c < 3; c++) {
						const int side = c ? 8 : 16, stride = c ? w / 2 : w, noise = some(2);
						uint8_t *const p = planes[k] + (c ? w * h + (c - 1) * w * h / 4 : 0) + row * side * stride + column * side;
						for (int i = 0; i < side * side; i++)
							p[i / side * stride + i % side] = flat[k][row * across + column] ? color[c] + (noise ? some(2) : 0) : some(256);
					}
				}
			if (!vp8_add_planes(v, planes[k], w, h))
				fail("flat areas: out of memory");
			compare_kinds("flat areas", v, &v->frames[k]);
		}
		early += v->begun;
		if (!vp8_flush(v))
			fail("flat areas: cannot code the pictures");
		for (int k = 0; k < pictures; k++) {
			const size_t size = vp8_size(v, k);
			Output out = { 0 };
			vp8_write(v, k, &out);
			uint8_t *const file = malloc(20 + size + 1), *to = file + 20;
			const uint32_t sizes[2] = { 12 + size + (size & 1), size };
			memcpy(file, "RIFF    WEBPVP8 ", 16);
			memcpy(file + 4, &sizes[0], 4);
			memcpy(file + 16, &sizes[1], 4);
			file[20 + size] = 0;
			for (const Piece *p = out.first; p; to += p->size, p = p->next)
				memcpy(to, p->data, p->size);
			output_clear(&out);
			WebPDecoderConfig d;
			WebPInitDecoderConfig(&d);
			d.options.bypass_filtering = 1;
			d.output.colorspace = MODE_YUV;
			const int read = WebPDecode(file, 20 + size + (size & 1), &d) == VP8_STATUS_OK && d.output.width == w && d.output.height == h;
			if (!read)
				fail("flat areas: libwebp doesn't read the picture");
			for (int i = 0; read && i < across * down; i++) {
				if (!flat[k][i])
					continue;
				for (int c = 0; c < 2; c++) {
					double error = 0;
					for (int j = 0; j < 64; j++) {
						const int py = i / across * 8 + j / 8, px = i % across * 8 + j % 8;
						error += ((c ? d.output.u.YUVA.v : d.output.u.YUVA.u)[py * d.output.u.YUVA.u_stride + px] - planes[k][w * h + c * w * h / 4 + py * w / 2 + px]) / 64.;
					}
					blocks++;
					tinted += fabs(error) > 1.25;
				}
			}
			with += v->frames[k].kinds[FLAT_STEPS] > 0;
			without += v->one_kind;
			WebPFreeDecBuffer(&d.output);
			free(file);
			free(planes[k]);
			free(flat[k]);
		}
		vp8_free(v);
	}
	if (tinted > blocks / 250)
		fail("flat areas: %ld of %ld colors are more than 1.25 levels off", tinted, blocks);
	if (count >= 100 && (with < count / 4 || without < count / 20 || early < count / 40))
		fail("flat areas: some cases are too rare: %ld, %ld, %ld", with, without, early);
	printf("flat areas: %ld of %ld colors are more than 1.25 levels off, %ld pictures with finer steps, %ld without, %ld in several runs\n", tinted, blocks, with, without, early);
}

/* Brightness and both colors of a macroblock with a single color are the nearest
 * numbers to the exact ones, but for a tiny part of a level. */
static void
check_colors(void)
{
	static const double exact[3][4] = {        /* for blue, green and red */
		{ 0.114 * 219 / 255, 0.587 * 219 / 255, 0.299 * 219 / 255, 16 },
		{ 0.5 * 224 / 255, -0.587 / 1.772 * 224 / 255, -0.299 / 1.772 * 224 / 255, 128 },
		{ -0.114 / 1.402 * 224 / 255, -0.587 / 1.402 * 224 / 255, 0.5 * 224 / 255, 128 },
	};
	Error error[3] = { 0 };
	Blocks b;
	for (int i = 0; i < 52 * 52 * 52; i++) {
		uint8_t pixels[1024];
		const int color[3] = { i % 52 * 5, i / 52 % 52 * 5, i / 52 / 52 * 5 };
		for (int k = 0; k < 1024; k++)
			pixels[k] = k % 4 == 3 ? 255 : color[k % 4];
		import_pixels(&b, pixels, 64, ALL_COMPARED);
		uint8_t got[3];
		memcpy(got, (uint8_t *) b.luma + some(256), 1);
		for (int c = 0; c < 2; c++)
			memcpy(got + 1 + c, (uint8_t *) (b.chroma + 4 * c) + some(64), 1);
		for (int c = 0; c < 3; c++) {
			double want = exact[c][3];
			for (int k = 0; k < 3; k++)
				want += color[k] * exact[c][k];
			if (add_error(&error[c], got[c] - want) > 0.51)
				fail("channel %d of the color %d %d %d is %d instead of %.3f", c, color[2], color[1], color[0], got[c], want);
		}
	}
	printf("lossy: errors of single colors up to %.3f, %.3f and %.3f\n", error[0].most, error[1].most, error[2].most);
}

/* Samples that nobody sees have the mean of those in the same quarter that somebody
 * sees, or of all if there are none. There are size x size samples. */
static void
check_hidden(const uint8_t *samples, const uint8_t *is_hidden, int size)
{
	int sums[5] = { 0 }, numbers[5] = { 0 };
	for (int i = 0; i < size * size; i++)
		if (!is_hidden[i])
			for (int k = 0; k < 2; k++) {
				const int part = k ? 4 : i / size / (size / 2) * 2 + i % size / (size / 2);
				sums[part] += samples[i];
				numbers[part]++;
			}
	for (int i = 0; i < size * size; i++) {
		const int quarter = i / size / (size / 2) * 2 + i % size / (size / 2), part = numbers[quarter] ? quarter : 4;
		const int mean = (2 * sums[part] + numbers[part]) / (2 * numbers[part]);
		if (is_hidden[i] && samples[i] != mean)
			fail("a hidden sample is %d instead of the mean %d", samples[i], mean);
	}
}

/* What check_macroblock() has found: macroblocks with uneven colors, with transparent parts or opaque, and brightness beyond the usual range */
typedef struct {
	Error error[2];
	long sharp[2], steps, close;
	Corrected corrected;
} Found;

/* A macroblock of a still picture against the plain code. Returns whether its colors are uneven, or -1 if that's too close to say. */
static int
check_macroblock(const Source *p, int column, int row, float allowed, double light[16][16], Found *found)
{
	Blocks b;
	double doubt[16][16];
	uint8_t color[2][8][8];
	const int uneven = find_samples(p, column, row, allowed, &b, light, doubt, color, &found->corrected);
	found->close += uneven < 0;
	if (uneven < 0)
		return uneven;
	found->sharp[p->opaque] += uneven;
	for (int i = 0; i < 256; i++) {
		const int y = i / 64 * 4 + i % 4, x = i / 16 % 4 * 4 + i / 4 % 4, got = ((uint8_t *) b.luma)[i];
		if (!alpha_at(p, 16 * column + x, 16 * row + y))
			continue;
		const int translucent = alpha_at(p, 16 * column + x, 16 * row + y) < 255;
		/* Next to transparent pixels, 0 becomes 1, because zero stands for what nobody sees. */
		const double want = !p->opaque && got == 1 && light[y][x] < 1 ? 1 : light[y][x];
		if (add_error(&found->error[translucent], got - want) > 0.52 + doubt[y][x])
			fail("%d x %d pixels: the brightness at %d, %d is %d instead of %.3f", p->w, p->h, 16 * column + x, 16 * row + y, got, light[y][x]);
		found->steps += got < 16 || got > 235;
	}
	for (int i = 0; i < 128; i++) {
		const int y = i / 32 % 2 * 4 + i % 4, x = i / 16 % 2 * 4 + i / 4 % 4, got = ((uint8_t *) b.chroma)[i];
		if (color[i / 64][y][x] && got != color[i / 64][y][x])
			fail("%d x %d pixels: the color at %d, %d is %d instead of %d", p->w, p->h, 8 * column + x, 8 * row + y, got, color[i / 64][y][x]);
	}
	return uneven;
}

/* Pictures with uneven colors, opaque or with transparent parts, against the plain code. Flat areas keep the usual samples, wherever they are. */
static void
check_sharp(int count)
{
	Found found = { 0 };
	long flat = 0;
	for (int round = 0; round < count; round++) {
		Source p = { .w = 1 + some(52), .h = 1 + some(52), .opaque = some(2) };
		/* Some have about as many macroblocks as the first large ones. */
		if (round % 100 == 0)
			p = (Source) { .w = 16 * 799 + some(32), .h = 1 + some(16), .opaque = p.opaque };
		Vp8Tuning tuning;
		vp8_tuning(&tuning, some(4) ? 80 + some(13) : some(101));
		if (!some(8))
			vp8_tune_photo(&tuning);
		const int size = 1 + some(6), colors = 2 + some(4), kind = some(6);
		uint32_t list[6];
		for (int i = 0; i < 6; i++)
			list[i] = kind == 0 ? some(1 << 24) : kind == 1 ? some(2) * 255 | some(2) * 255 << 8 | some(2) * 255 << 16 :
				kind == 2 ? some(40) | some(40) << 8 | some(40) << 16 : kind == 3 ? 0x808080 + (some(24) | some(24) << 8 | some(24) << 16) :
				kind == 4 ? 0x808080 + some(49) - (some(49) << 16) : 0x808080 + 49 * some(2); /* Here, only the colors of groups can be different enough, or only pixels. */
		p.pixels = malloc(4 * p.w * p.h);
		p.alpha = malloc(p.w * p.h);
		const unsigned mix = some(1 << 20);
		for (int i = 0; i < p.w * p.h; i++) {
			const unsigned area = i % p.w / size * 7 + i / p.w / size * 13;
			const unsigned which = (area * area + mix) / 11 % colors;
			/* Whole areas are transparent, or single pixels are more or less so. */
			p.alpha[i] = p.opaque || (which && some(9)) ? 255 : some(3) ? 0 : some(256);
			const uint32_t color = list[which] | (uint32_t) p.alpha[i] << 24;
			memcpy(p.pixels + 4 * i, &color, 4);
		}
		for (int row = 0; 16 * row < p.h; row++)
			for (int column = 0; 16 * column < p.w; column++) {
				double light[16][16];
				if (check_macroblock(&p, column, row, tuning.allowed, light, &found) < 0)
					continue;
				/* A pixel with only its own color in all groups around its own. Faint ones of these also depend on the pixels beside them, and
				 * colors can move if there are other ones beside them. */
				const int beside = is_corrected(&p, 16 * column, 16 * row) ? 4 : p.opaque ? 2 : 3, across = 2 * beside + 2;
				for (int i = 0; i < 256; i++) {
					const int x = 16 * column + i % 16, y = 16 * row + i / 16;
					if (x >= p.w || y >= p.h || !alpha_at(&p, x, y))
						continue;
					const int px = x / 2 * 2, py = y / 2 * 2;
					int same = 1;
					for (int k = 0; k < across * across && same; k++)
						for (int c = 0; c < 3; c++)
							same &= channel_at(&p, px + k % across - beside, py + k / across - beside, c) == channel_at(&p, x, y, c);
					if (!same)
						continue;
					double usual = 16;
					for (int c = 0; c < 3; c++)
						usual += channel_at(&p, x, y, c) * 219 / 255. * (double[3]) { 0.114, 0.587, 0.299 }[c];
					flat++;
					if (fabs(light[i / 16][i % 16] - usual) > 1e-9)
						fail("a flat area changes");
				}
			}
		free(p.pixels);
		free(p.alpha);
	}
	printf("lossy: errors of sharp colors up to %.4f, and %.4f for translucent pixels, in %ld opaque macroblocks and %ld with transparent parts, with %ld flat pixels and %ld beyond the usual range\n", found.error[0].most, found.error[1].most, found.sharp[1], found.sharp[0], flat, found.steps);
	if (found.sharp[0] < count / 8 || found.sharp[1] < count / 8 || flat < count || found.steps < count / 4)
		fail("too few colors are uneven");
	const Corrected *const c = &found.corrected;
	printf("lossy: %ld macroblocks have moved colors. Because of limits, %ld of them moved less for their colors and %ld for their brightness, and %ld others stay. %ld are too close to say.\n", c->moved, c->less_color, c->less_light, c->kept, found.close);
	if (c->moved < count / 2 || c->less_color < count / 20 || c->less_light < count / 200 || !c->kept || 5 * found.close > found.sharp[0] + found.sharp[1])
		fail("too few colors move, or too few of them reach a limit");
}

/* A picture gets coarser steps if the colors of many macroblocks move: here, those of the first columns. The next one of the same queue keeps them, and
 * a new queue starts again. */
static void
check_coarser(int quality, int photo, int most)
{
	static uint8_t pixels[4 * 160 * 160];
	Vp8Tuning t;
	vp8_tuning(&t, quality);
	if (photo)
		vp8_tune_photo(&t);
	t.varied = 1;
	Vp8 *const v = vp8_new(&t);
	const int steps[3] = { v->steps[USUAL_STEPS], v->steps[USUAL_STEPS] + 1, v->steps[USUAL_STEPS] + 2 };
	for (int columns = 0; columns <= 10; columns++) {
		for (int i = 0; i < 160 * 160; i++) {
			/* Thin red and green lines, and some noise between those and beside the next macroblock */
			const int x = i % 160, line = x < 16 * columns && x % 16 < 14 ? x / 2 % 3 : 2, gray = 100 + some(50);
			for (int c = 0; c < 4; c++)
				pixels[4 * i + c] = c == 3 ? 255 : line == 0 ? (c == 2) * 255 : line == 1 ? (c == 1) * 255 : gray;
		}
		const int want = smaller(most, columns > 2 ? 2 : columns > 0 ? 1 : 0);
		if (!vp8_add(v, pixels, 640, 160, 160, NULL, 0) || v->coarser != want || v->steps[USUAL_STEPS] != steps[want])
			fail("Q%d, %d tenths of a picture with moved colors: %d more for its steps instead of %d", quality, columns, v->coarser, want);
		memset(pixels, 128, sizeof(pixels));
		if (!vp8_add(v, pixels, 640, 160, 160, NULL, 0) || v->coarser != want || !vp8_flush(v))
			fail("the steps change in a queue");
	}
	vp8_free(v);
}

/* Each single pixel around a gray macroblock is enough to make its colors uneven, also next to one that nobody sees */
static void
check_borders(void)
{
	static uint8_t pixels[4 * 48 * 48], alpha[48 * 48];
	const Source p = { .w = 48, .h = 48, .pixels = pixels, .alpha = alpha }, solid = { .w = 48, .h = 48, .pixels = pixels, .opaque = 1 };
	Found found = { 0 };
	for (int i = 0; i < 64; i++) {
		const int along = 16 + i % 16, beside = i & 16 ? 32 : 15, at = i & 32 ? 48 * beside + along : 48 * along + beside;
		double light[16][16];
		memset(pixels, 128, sizeof(pixels));
		memset(alpha, 255, sizeof(alpha));
		/* Red, so that the brightness beside it changes by more than what is rounded */
		pixels[4 * at] = pixels[4 * at + 1] = 0;
		pixels[4 * at + 2] = 255;
		for (int k = 0; k < 48 * 48; k++)
			pixels[4 * k + 3] = 255;
		if (check_macroblock(&solid, 1, 1, 3, light, &found) != 1)
			fail("pixel %d beside an opaque macroblock changes nothing", i);
		alpha[48 * 15 + 15] = pixels[4 * (48 * 15 + 15) + 3] = 0;
		if (check_macroblock(&p, 1, 1, 3, light, &found) != 1)
			fail("pixel %d beside a macroblock changes nothing", i);
	}
}

/* The mixture without the groups that nobody sees: all numbers of parts, and each mixture that they can have */
static void
check_parts(void)
{
	for (int parts = 1; parts <= 16; parts++)
		for (int i = -128 * parts; i <= 127 * parts; i++) {
			const int got = wasm_i16x8_extract_lane(without_hidden(wasm_i16x8_splat(i), wasm_i16x8_splat(parts)), 5);
			if (got != i * 16 / parts || got != wasm_i16x8_extract_lane(without_hidden(wasm_i16x8_splat(i), wasm_i16x8_splat(parts)), 2))
				fail("%d with %d parts is %d instead of %d", i, parts, got, i * 16 / parts);
		}
}

/* Twice the roots of all sums of four squares, and each flat color */
static void
check_roots(void)
{
	for (int sum = 0; sum <= 4 * 255 * 255; sum++) {
		const int got = wasm_i16x8_extract_lane(roots_of(wasm_i32x4_splat(sum), wasm_i32x4_splat(sum)), 0);
		/* (got - 1/2)^2 <= 4 sum <= (got + 1/2)^2 */
		if ((got && 4 * got * got - 4 * got + 1 > 16 * sum) || 4 * got * got + 4 * got + 1 < 16 * sum)
			fail("twice the root of %d is not %d", sum, got);
	}
	for (int value = 0; value < 256; value++) {
		const vec sum = wasm_i32x4_splat(4 * value * value);
		if (wasm_i16x8_extract_lane(roots_of(sum, sum), 7) != 4 * value)
			fail("four times %d aren't its sum", value);
	}
	/* Each color of a flat area is less than 1 from the one that a decoder has. */
	for (int i = 0; i < 1 << 24; i += 4) {
		const vec pixels = wasm_i32x4_add(wasm_i32x4_splat(i | 0xff000000), wasm_i32x4_const(0, 1, 2, 3));
		const vec br = wasm_v128_and(pixels, wasm_i16x8_splat(255)), ga = wasm_u16x8_shr(pixels, 8);
		const vec u = weigh_shades(wasm_i16x8_shl(br, 2), wasm_i16x8_shl(ga, 2), SHADES.first, 17), v = weigh_shades(wasm_i16x8_shl(br, 2), wasm_i16x8_shl(ga, 2), SHADES.second, 17);
		const vec less = wasm_i32x4_splat(128), uv = wasm_v128_or(wasm_v128_and(wasm_i32x4_shl(wasm_i32x4_sub(u, less), 4), wasm_i32x4_splat(0xffff)), wasm_i32x4_shl(wasm_i32x4_sub(v, less), 20));
		if (wasm_v128_any_true(wasm_v128_xor(right_light(pixels, uv, &SHADES), weigh_shades(br, ga, SHADES.bright, 15))))
			fail("one of the four flat colors from %06x on changes", i);
	}
}

/* All means of up to 256 samples */
static void
check_means(void)
{
	for (int number = 1; number <= 256; number++)
		for (int sum = 0; sum <= 255 * number; sum++) {
			const int mean = wasm_i32x4_extract_lane(quarter_means(wasm_i32x4_splat(sum), wasm_i32x4_splat(number)), 0);
			if (mean != (2 * sum + number) / (2 * number))
				fail("the mean of %d samples with a sum of %d is not %d", number, sum, mean);
		}
}

/* The same for macroblocks with transparent parts. Wherever four pixels are
 * opaque, their color has to be the same as in an opaque macroblock. */
static void
check_shares(int count)
{
	static const double luma[4] = { 0.114 * 219 / 255, 0.587 * 219 / 255, 0.299 * 219 / 255, 16 };
	static const double color[2][3] = {        /* for blue, green and red */
		{ 0.5 * 224 / 255, -0.587 / 1.772 * 224 / 255, -0.299 / 1.772 * 224 / 255 },
		{ -0.114 / 1.402 * 224 / 255, -0.587 / 1.402 * 224 / 255, 0.5 * 224 / 255 },
	};
	Error error[2] = { 0 };
	for (int round = 0; round < count; round++) {
		uint8_t alpha[256];
		uint32_t all[256];
		const int kind = some(4), mask = kind == 3 ? 7 : 255, base = some(1 << 24), flat = some(3) ? 0 : 1;
		for (int i = 0; i < 256; i++) {
			alpha[i] = some(1 + kind) == 0 ? some(3) ? 255 : 0 : some(256) & mask;
			if (kind == 0 && i % 16 / 8 + i / 128 * 2 == round % 4)
				alpha[i] = 0;
			all[i] = (uint32_t) alpha[i] << 24 | (flat ? base : some(1 << 24));
		}
		alpha[some(256)] |= 1;
		for (int i = 0; i < 256; i++)
			all[i] = (all[i] & 0xffffff) | (uint32_t) alpha[i] << 24;
		Blocks b, plain;
		import_clear(&b, (const uint8_t *) all, 64, &(Strip) { .bgra = (const uint8_t *) all, .alpha = alpha, .stride = 64,
			.width = 16, .height = 16, .moving = 1 }, 0, 0);
		uint32_t opaque[256];
		for (int i = 0; i < 256; i++)
			opaque[i] = all[i] | 0xff000000;
		import_pixels(&plain, (const uint8_t *) opaque, 64, some(3));
		uint8_t samples[256], is_hidden[256];
		for (int y = 0; y < 16; y++)
			for (int x = 0; x < 16; x++) {
				const uint8_t *const p = (const uint8_t *) (all + 16 * y + x);
				const int at = 16 * (y / 4 * 4 + x / 4) + x % 4 * 4 + y % 4, got = ((uint8_t *) b.luma)[at];
				samples[16 * y + x] = got;
				is_hidden[16 * y + x] = !p[3];
				if (got < 16 || got > 235)
					fail("brightness of %d", got);
				if (((uint16_t *) b.wide_luma)[at] != got)
					fail("a sample is %d, and also %d", got, ((uint16_t *) b.wide_luma)[at]);
				if (p[3] && got != ((uint8_t *) plain.luma)[at])
					fail("a transparent pixel has a brightness of %d instead of %d", got, ((uint8_t *) plain.luma)[at]);
				if (p[3] && add_error(&error[0], got - luma[3] - p[0] * luma[0] - p[1] * luma[1] - p[2] * luma[2]) > 0.51)
					fail("wrong brightness");
			}
		check_hidden(samples, is_hidden, 16);
		for (int c = 0; c < 2; c++) {
			for (int y = 0; y < 8; y++)
				for (int x = 0; x < 8; x++) {
					const int at = 64 * c + 16 * (y / 4 * 2 + x / 4) + x % 4 * 4 + y % 4, got = ((uint8_t *) b.chroma)[at];
					double sum = 0;
					int shares = 0, visible = 0, most = 0;
					for (int k = 0; k < 4; k++) {
						const uint8_t *const p = (const uint8_t *) (all + 16 * (2 * y + k / 2) + 2 * x + k % 2);
						for (int i = 0; i < 3; i++)
							sum += share_of(p[3]) * p[i] * color[c][i];
						shares += share_of(p[3]);
						visible += p[3] == 255;
						most = p[3] > most ? p[3] : most;
					}
					if (got < 16 || got > 240 || ((uint16_t *) b.wide_chroma)[at] != got)
						fail("a color of %d, and also %d", got, ((uint16_t *) b.wide_chroma)[at]);
					if (visible == 4 && got != ((uint8_t *) plain.chroma)[at])
						fail("an opaque color is %d instead of %d", got, ((uint8_t *) plain.chroma)[at]);
					/* check_touching() has the others. */
					if (most >= FAINT && add_error(&error[1], got - 128 - sum / shares) > 0.51)
						fail("a color of %d instead of %.3f", got, 128 + sum / shares);
				}
		}
	}
	printf("lossy: errors with transparency up to %.3f and %.3f\n", error[0].most, error[1].most);
}

static double
pixel_color(uint32_t pixel, int second)
{
	const double b = pixel & 255, g = pixel >> 8 & 255, r = pixel >> 16 & 255;
	return 128 + 224. / 255 * (second ? (-0.114 * b - 0.587 * g) / 1.402 + 0.5 * r : 0.5 * b - (0.587 * g + 0.299 * r) / 1.772);
}

/* The exact color of the 2 x 2 pixels with this one, or 0 if nobody sees them. Returns their largest alpha. */
static int
own_color(const uint32_t *pixels, int w, int h, int x, int y, double out[2])
{
	static const double weights[2][3] = {        /* for blue, green and red */
		{ 0.5 * 224 / 255, -0.587 / 1.772 * 224 / 255, -0.299 / 1.772 * 224 / 255 },
		{ -0.114 / 1.402 * 224 / 255, -0.587 / 1.402 * 224 / 255, 0.5 * 224 / 255 },
	};
	int shares = 0, most = 0;
	out[0] = out[1] = 0;
	for (int k = 0; k < 4; k++) {
		const uint8_t *const p = (const uint8_t *) &pixels[smaller((y & ~1) + k / 2, h - 1) * w + smaller((x & ~1) + k % 2, w - 1)];
		for (int c = 0; c < 2; c++)
			for (int i = 0; i < 3; i++)
				out[c] += share_of(p[3]) * p[i] * weights[c][i];
		shares += share_of(p[3]);
		most = p[3] > most ? p[3] : most;
	}
	for (int c = 0; c < 2; c++)
		out[c] = shares ? 128 + out[c] / shares : 0;
	return most;
}

/* If a pixel around the four pixels of a color shows more of it than they do, it is the mean of all 16, weighted by their alpha. This
 * is also so at the edges of macroblocks and of the picture. */
static void
check_touching(int count)
{
	enum { MOST = 56 };
	static uint32_t pixels[MOST * MOST];
	static uint8_t alpha[MOST * MOST], color[2][MOST / 2 + 8][MOST / 2 + 8];
	long touching = 0, faint = 0;
	for (int round = 0; round < count; round++) {
		const int w = 1 + some(MOST), h = 1 + some(MOST), much = 2 + some(some(2) ? 200 : 6), low = round % 5 ? 255 : 1 + some(80);
		/* A still picture with very different colors has others. */
		const int moving = round % 3 == 0;
		const uint32_t base = some(200) | some(200) << 8 | some(200) << 16;
		for (int i = 0; i < w * h; i++) {
			const int block = i % w / 5 + i / w / 5;
			pixels[i] = moving ? some(1 << 24) : base + (some(24) | some(24) << 8 | some(24) << 16);
			if (!some(much) && !(round & 1 && block % 3))
				pixels[i] |= (1 + some(some(3) ? low : 255)) << 24;
			/* A frame can also keep pixels that aren't transparent. */
			alpha[i] = round % 3 || some(4) ? pixels[i] >> 24 : 0;
		}
		const Picture p = { .bgra = (const uint8_t *) pixels, .alpha = alpha, .moving = moving, .stride = 4 * w, .width = w, .height = h, .bytes = 4 * w * h, .alpha_bytes = w * h };
		for (int row = 0; 16 * row < h; row++)
			for (int column = 0; 16 * column < w; column++) {
				Strip strip;
				Blocks b;
				strip_of(&p, row, &strip);
				unsigned any = 0;
				for (int y = 16 * row; y < smaller(h, 16 * row + 16); y++)
					for (int x = 16 * column; x < smaller(w, 16 * column + 16); x++)
						any |= pixels[y * w + x] >> 24;
				load_pixels(&b, &strip, column, UNSEEN_CLEAR | (any ? 0 : UNSEEN_LIGHT));
				for (int i = 0; i < 128; i++)
					color[i / 64][8 * row + i / 32 % 2 * 4 + i % 4][8 * column + i / 16 % 2 * 4 + i / 4 % 4] = ((uint8_t *) b.chroma)[i];
			}
		for (int y = 0; y < (h + 1) / 2; y++)
			for (int x = 0; x < (w + 1) / 2; x++) {
				double want[2], sums[2] = { 0 }, all = 0;
				const int own_alpha = own_color(pixels, w, h, 2 * x, 2 * y, want);
				int more = 0;
				for (int k = 0; k < 16; k++) {
					const int px = 2 * x + k % 4 - 1, py = 2 * y + k / 4 - 1;
					if (px < 0 || py < 0 || px >= w || py >= h)
						continue;
					more |= shows_more(w, h, px, py, x, y, alpha[py * w + px], own_alpha);
					all += alpha[py * w + px];
					for (int c = 0; c < 2; c++)
						sums[c] += alpha[py * w + px] * pixel_color(pixels[py * w + px], c);
				}
				if (!more && !own_alpha)
					continue;
				for (int c = 0; c < 2; c++) {
					if (more)
						want[c] = sums[c] / all;
					if (fabs(color[c][y][x] - want[c]) > 0.7)
						fail("%d x %d pixels: the color at %d, %d is %d instead of %.3f, with an alpha of %d", w, h, x, y, color[c][y][x], want[c], own_alpha);
				}
				touching += !own_alpha;
				faint += own_alpha && more;
			}
	}
	if (touching < 10 * count || faint < count)
		fail("nothing touches");
}

/* Black pixels that nobody can see, right beside yellow ones. A decoder mixes both colors for the yellow pixels. */
static void
check_faint(void)
{
	enum { SIZE = 32 };
	for (int alpha = 0; alpha <= 7; alpha++)
		for (int edge = 0; edge < 4; edge++) {
			uint32_t pixels[SIZE * SIZE];
			uint8_t plane[SIZE * SIZE];
			for (int i = 0; i < SIZE * SIZE; i++) {
				const int at = edge & 1 ? i / SIZE : i % SIZE, middle = edge & 2 ? 16 : 10;
				pixels[i] = at < middle ? 0xffffff00 : (uint32_t) (alpha & 3) << 24;
				plane[i] = pixels[i] >> 24;
			}
			const Picture p = { .bgra = (const uint8_t *) pixels, .alpha = plane, .stride = 4 * SIZE, .width = SIZE, .height = SIZE,
				.bytes = sizeof(pixels), .alpha_bytes = sizeof(plane), .moving = alpha > 3 };
			double yellow[2];
			own_color(pixels, SIZE, SIZE, 0, 0, yellow);
			Strip strip;
			strip_of(&p, edge == 3, &strip);
			Blocks b;
			load_pixels(&b, &strip, edge == 2, UNSEEN_CLEAR | (edge & 2 && !(alpha & 3) ? UNSEEN_LIGHT : 0));
			/* The first sample behind the last yellow one */
			const int at = edge & 2 ? 0 : 5;
			for (int c = 0; c < 2; c++) {
				const int across = edge & 1 ? 0 : at, down = edge & 1 ? at : 0;
				const int got = ((uint8_t *) b.chroma)[64 * c + 16 * (down / 4 * 2 + across / 4) + across % 4 * 4 + down % 4];
				if (fabs(got - yellow[c]) * 3 / 16 > 1)
					fail("black with an alpha of %d beside yellow has the color %d instead of %.1f, edge %d%s", alpha & 3, got, yellow[c], edge, alpha > 3 ? ", in a frame" : "");
			}
		}
}

/* How a picture chooses its modes: frames only guess the bits if somebody asks for that, and the other efforts don't care. */
static void
check_efforts(void)
{
	static uint32_t pixels[16];
	for (int effort = 0; effort < 3; effort++)
		for (int kind = 0; kind < 8; kind++) {
			const int moving = kind & 1, guesses = kind >> 1 & 1, large = kind >> 2, w = large ? 16 * 90 : 16 * 20, h = 16 * 10;
			const Picture p = { .bgra = (const uint8_t *) pixels, .effort = effort, .moving = moving, .guesses = guesses, .stride = 4 * w, .width = w, .height = h };
			const int usual = moving ? (guesses ? MORE_GUESSES : BY_ERRORS) : large ? BY_ERRORS : MOST_COSTS;
			Strip strip;
			begin_strip(&p, 0, &strip);
			if (strip.effort != (effort == EFFORT_FAST ? BY_ERRORS : effort == EFFORT_SMALL ? ALL_COSTS : usual))
				fail("effort %d, %d x %d%s%s: the modes are chosen in way %d", effort, w, h, moving ? ", a frame" : "", guesses ? ", with guesses" : "", strip.effort);
		}
}

/* The format has 19 bits for the size of the modes. Even with the least likely
 * ones, this is enough for 16231 macroblocks. Then the encoder has to notice. */
static void
check_modes(void)
{
	enum { W = 8192 };
	Vp8Tuning t;
	vp8_tuning(&t, 90);
	t.effort = EFFORT_FAST;    /* Others don't look at the modes of blocks without any error. */
	Vp8 *const v = vp8_new(&t);
	for (int i = 0; i < 4; i++)
		v->settings.large_score[i] = 1 << 28;
	for (int above = 0; above < SUBMODES; above++)
		for (int left = 0; left < SUBMODES; left++)
			for (int mode = 0; mode < SUBMODES; mode++)
				v->prices.score[above][left][mode] = ((1 << 20) - 100 * submode_cost[above][left][mode]) << 4 | mode;
	find_least(&v->prices);
	for (int rows = 31; rows <= 45; rows += 14) {
		const int h = 16 * rows, large = W / 16 * rows > 16231;
		uint8_t *const pixels = malloc(4 * W * h);
		for (int i = 0; i < 4 * W * h; i++)
			pixels[i] = i % 4 == 3 ? 255 : 128;
		if (!vp8_add(v, pixels, 4 * W, W, h, NULL, 0))
			fail("%d rows of macroblocks: out of memory", rows);
		if (vp8_flush(v) == large)
			fail("%d rows of macroblocks: %s", rows, large ? "their modes should need too many bits" : "they should fit");
		printf("lossy: %zu bytes for the modes of %d macroblocks\n", part_size(&v->list[mode_part(v, 0)]), W / 16 * rows);
		free(pixels);
	}
	vp8_free(v);
}

/* The first picture of a queue can be so large that its first rows are coded before the others are there.
 * It has other numbers of partitions, and others behind it. */
static void
check_early(void)
{
	Vp8Tuning t;
	vp8_tuning(&t, 95);
	for (int kind = 0; kind < 8; kind++) {
		t.symbols = kind & 1 ? 3000 : 1 << 30;
		t.parts = kind & 2 ? 0 : 4;
		Vp8 *const v = vp8_new(&t);
		Source list[3];
		const int count = kind & 4 ? 3 : 1;
		for (int i = 0; i < count; i++) {
			const int w = 40 + 30 * i, h = i ? 48 : 300, stride = vp8_stride(w), rows = vp8_rows(h);
			list[i] = (Source) { .w = w, .h = h, .planar = 1, .planes = malloc((size_t) stride * rows * 3 / 2), .lowest = malloc(sizeof(Above)) };
			for (int k = 0; k < stride * rows * 3 / 2; k++)
				list[i].planes[k] = 60 + some(100);
			if (!add(v, &list[i]))
				fail("out of memory");
			if (!i && (v->begun != 0) != (kind & 1))
				fail("a picture with %d rows of macroblocks is coded in %s", rows / 16, v->begun ? "several runs" : "one run");
			*list[i].lowest = v->above;
		}
		if (!vp8_flush(v))
			fail("cannot code several runs");
		for (int i = 0; i < count; i++) {
			Output out = { 0 };
			const size_t size = vp8_size(v, i);
			uint8_t *const payload = malloc(size), *to = payload;
			vp8_write(v, i, &out);
			for (const Piece *p = out.first; p; to += p->size, p = p->next)
				memcpy(to, p->data, p->size);
			output_clear(&out);
			char name[60];
			snprintf(name, sizeof(name), "picture %d of %d, %s", i, count, kind & 1 ? "several runs" : "one run");
			compare(name, &list[i], payload, size, 0, &v->tuning);
			free(payload);
			drop(&list[i]);
		}
		vp8_free(v);
	}
}

/* Units of a lane are products and sums of a large number, whose first bytes are written
 * soon. Many sums here are as large as possible. Then they add one to bytes that are written
 * already, and to some before these. Some units also add more bits than a code value has. */
static void
check_bytes(int count)
{
	enum { BYTES = 1 << 14 };
	uint8_t *const want = malloc(BYTES), *const got = malloc(BYTES);
	for (int round = 0; round < count; round++) {
		memset(want, 0, BYTES);
		memset(got, 0, BYTES);
		Coder c = coder_start();
		size_t size = 1, bits = 24;      /* a byte for carries, and 16 bits that are never written */
		const int k = some(LANES), most = 2 + some(some(4) ? 24 : 56), kind = some(4);
		while (size < BYTES - 2 * LANE_BYTES) {
			const int from = some(3) ? 0 : some(UNITS + 1), to = some(3) ? UNITS : from + some(UNITS + 1 - from);
			for (int i = 1 + 2 * from; i < 1 + 2 * to; i++) {
				const int grown = some(most);
				const uint64_t all = (uint64_t) 1 << grown, odd = (uint64_t) some(1 << 28) << 28 ^ some(1 << 28);
				const uint64_t sum = kind == 0 || !some(8) ? odd & (all - 1) : kind == 1 && !some(16) ? all : all - 1;
				lanes.halves[i].factor[k] = all;
				lanes.halves[i].sum[k] = sum;
				/* Shift the number, and add the sum behind its last bit. */
				bits += grown;
				for (int at = 0; at < 64; at++)
					if (sum >> at & 1)
						for (size_t b = bits - 1 - at; (want[b / 8] ^= 128 >> b % 8, !(want[b / 8] & 128 >> b % 8)); b--)
							;
			}
			size = write_units(&c, got, size, k, from, to);
		}
		uint8_t last[3];
		const int more = coder_finish(&c, last);
		memcpy(got + size, last, more);
		if (memcmp(got, want, size + more))
			fail("round %d: other bytes with up to %d bits for half a unit", round, most - 1);
	}
	free(want);
	free(got);
}

/* The payload of a square picture of planes, maybe without shortcuts for quiet macroblocks */
static size_t
payload_of(const Vp8Tuning *t, int quiet, const uint8_t *planes, int side, uint8_t *out, size_t most)
{
	Vp8 *const v = vp8_new(t);
	if (!quiet)
		v->settings.quiet = v->settings.quiet_chroma = 0;
	Output o = { 0 };
	if (!vp8_add_planes(v, planes, side, side) || !vp8_flush(v) || !vp8_write(v, 0, &o))
		fail("out of memory");
	size_t size = 0;
	for (const Piece *p = o.first; p; size += p->size, p = p->next)
		if (size + p->size <= most)
			memcpy(out + size, p->data, p->size);
	output_clear(&o);
	vp8_free(v);
	return size;
}

/* A macroblock with a small error skips the transforms. The file has to be the same without this.
 * Each macroblock differs from a flat one by one pattern, which is about as strong as its
 * first level needs. */
static void
check_quiet(int count)
{
	enum { SIDE = 96, MOST = 1 << 18 };
	uint8_t *const planes = malloc(SIDE * SIDE * 3 / 2), *const a = malloc(MOST), *const b = malloc(MOST);
	long quiet = 0, all = 0;
	for (int round = 0; round < count; round++) {
		Vp8Tuning t;
		vp8_tuning(&t, 80);
		t.effort = EFFORT_FAST;    /* The others don't look for modes in quiet squares, so they can get other ones. */
		t.step = round % 128;
		const int ac = vp8_ac_steps[t.step];
		for (int plane = 0; plane < 3; plane++) {
			const int side = plane ? SIDE / 2 : SIDE, size = plane ? 8 : 16;
			uint8_t *const p = planes + (plane ? SIDE * SIDE + (plane - 1) * side * side : 0);
			for (int my = 0; my < side; my += size)
				for (int mx = 0; mx < side; mx += size) {
					/* Whole macroblocks, blocks in turn, or some pixels of a block */
					const int kind = some(4), strong = 1 + some(4 + ac / (kind == 0 ? 6 : kind == 1 ? 4 : 1)), at = some(16);
					for (int y = 0; y < size; y++)
						for (int x = 0; x < size; x++) {
							const int block = y / 4 * 4 + x / 4, in = y % 4 * 4 + x % 4;
							const int more = kind == 0 ? strong : kind == 1 ? (block + block / 4) % 2 * strong
								: kind == 2 ? (block == at && in < 8 ? strong : 0) : some(1 + strong / 8);
							p[(my + y) * side + mx + x] = 80 + (more < 100 ? more : 100);
						}
				}
		}
		const size_t size = payload_of(&t, 1, planes, SIDE, a, MOST), other = payload_of(&t, 0, planes, SIDE, b, MOST);
		if (size != other || memcmp(a, b, size))
			fail("step %d: other levels without the transforms", t.step);
		Vp8 *const v = vp8_new(&t);
		quiet += v->settings.quiet > 0;
		all++;
		vp8_free(v);
	}
	if (2 * quiet < all)
		fail("nothing is quiet");
	free(planes);
	free(a);
	free(b);
}

/* is_drawn() against the same without vectors. About a quarter of the blocks are flat, so each answer is as frequent. */
static void
check_drawn(int n)
{
	static Macroblock m;
	int drawn = 0;
	for (int i = 0; i < n; i++) {
		int flat = 0;
		for (int block = 0; block < 16; block++) {
			int16_t light[16];
			int most = 0;
			const int first = some(256), range = some(4) ? 3 + some(20) : 2;
			for (int k = 0; k < 16; k++) {
				light[k] = k ? clamp(first + some(2 * range + 1) - range, 0, 255) : first;
				most = fmax(most, abs(light[k] - first));
			}
			memcpy(&m.source.wide_luma[2 * block], light, sizeof(light));
			flat += most <= 2;
		}
		drawn += flat >= 4;
		if (is_drawn(&m) != (flat >= 4))
			fail("a macroblock with %d flat blocks is%s drawn", flat, flat >= 4 ? " not" : "");
	}
	if (drawn < n / 8 || drawn > n - n / 8)
		fail("%d of %d macroblocks are drawn", drawn, n);
}

/* cost_of_levels() against the same without vectors: its levels, errors and bits */
static void
check_costs(int n)
{
	Settings s;
	Vp8Tuning t;
	for (int i = 0; i < n; i++) {
		const int type = some(4), context = some(3), strength = 1 << some(15);
		vp8_tuning(&t, some(101));
		set_steps(&s, &t);
		const Matrix *const q = type == 0 ? &s.large : type == 1 ? &s.second : type == 2 ? &s.chroma : &s.small;
		int16_t c[16];
		for (int k = 0; k < 16; k++)
			c[k] = some(3) ? some(2 * strength) - strength : 0;
		if (type == 0)
			c[0] = 0;
		const vec waves[2] = { wasm_v128_load(c), wasm_v128_load(c + 8) };
		vec levels[2];
		if (type == 0 || type == 3)
			put_strong_levels(levels, waves, q);
		else
			put_levels(levels, waves, q);
		int64_t errors = 0, bits = 0;
		int before = context, end = 0;
		for (int k = 0; k < 16; k++) {
			const int e = c[k] - ((const int16_t *) levels)[k] * ((const int16_t *) q->wide)[k];
			errors += (int64_t) e * e;
		}
		/* Type 0 begins with the second place, so an empty one comes last. */
		for (int k = type == 0; k < 16 + (type == 0); k++) {
			const int level = k < 16 ? abs(((const int16_t *) levels)[scans[type != 1][k]]) : 0, kind = level < 2 ? level : 2;
			const LevelBits *const p = &level_bits[type];
			bits += (k == (type == 0) ? p->first : p->later)[4 * before + kind] + p->sizes[level < 15 ? level : 15];
			end = level ? k + (type != 0) : end;
			before = kind;
		}
		bits += level_bits[type].end[end];
		unsigned found;
		const unsigned cost = cost_of_levels(waves, q, type, context, &found);
		const int64_t expected = errors + bits * wasm_i16x8_extract_lane(q->eighth, 0);
		if (cost != expected || found != (end > 0))
			fail("a block of type %d costs %u and not %lld", type, cost, (long long) expected);
		if (expected >= 1 << 29)
			fail("a block of type %d costs so much that 4 times as much could be too much for a number", type);
	}
	for (int i = 0; i < 4; i++)
		for (int k = 0; k < 16; k++)
			for (int j = 0; j < 16; j++) {
				const LevelBits *const p = &level_bits[i];
				if ((k < 3 ? 0 : p->sizes[k]) + (p->first[j] > p->later[j] ? p->first[j] : p->later[j]) > 255)
					fail("the bits of a level are too much for a byte");
			}
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 300);
	for (int i = 0; i < n; i++)
		check(i);
	if (!divided_queues)
		fail("no queue has several tables of probabilities");
	/* More pictures with many coefficients than tables */
	only_noise = 1;
	divided_queues = 0;
	for (int i = 0; i < 3; i++)
		check(n + i);
	if (!divided_queues)
		fail("a queue of noise has a single table of probabilities");
	check_sharp(10 * n);
	check_coarser(80, 0, 2);
	check_coarser(90, 0, 2);
	check_coarser(90, 1, 1);
	check_coarser(80, 1, 0);
	check_coarser(79, 0, 0);
	check_coarser(91, 0, 0);
	check_borders();
	check_roots();
	check_parts();
	check_colors();
	check_shares(10 * n);
	check_touching(10 * n);
	check_faint();
	check_means();
	check_efforts();
	check_modes();
	check_costs(100 * n);
	check_drawn(100 * n);
	check_early();
	check_bytes(n);
	check_quiet(4 * n);
	check_flat(4 * n);
	check_worth(30 * n);
	printf("macroblocks with usual steps: %ld, with finer ones: %ld, with coarser ones: %ld, with those for flat areas: %ld\n", kinds_seen[0], kinds_seen[1], kinds_seen[2], kinds_seen[3]);
	for (int k = 0; k < STEP_KINDS; k++)
		if (n >= 100 && kinds_seen[k] < n)
			fail("steps of kind %d are too rare", k);
	printf("lossy: %ld pictures, errors of brightness up to %.1f (%.2f on average), of colors %.1f (%.2f)\n", pictures,
		errors[0][0].most, root_mean_square(&errors[0][0]), errors[1][0].most, root_mean_square(&errors[1][0]));
	printf("with coarse quantizers %.1f (%.2f) and %.1f (%.2f)\n",
		errors[0][1].most, root_mean_square(&errors[0][1]), errors[1][1].most, root_mean_square(&errors[1][1]));
	return finish();
}
