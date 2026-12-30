/* Section 7.18.3 of the specification */
#include <string.h>
#include "noise.h"
#include "tables.h"

static int
limited(int x, int low, int high)
{
	return x < low ? low : x > high ? high : x;
}

static int
rounded(int x, int bits)
{
	return bits ? (x + (1 << (bits - 1))) >> bits : x;
}

static int
next_random(uint32_t *state, int bits)
{
	const uint32_t r = *state;
	*state = r >> 1 | ((r ^ r >> 1 ^ r >> 3 ^ r >> 12) & 1) << 15;
	return *state >> (16 - bits);
}

/* The noise of a place is similar to that of the ones before it, and to that
 * of luma. */
static int
similar_noise(const Noise *n, const Grain *g, const Sequence *q, int plane, int x, int y)
{
	const int8_t *factor = plane ? g->chroma[plane - 1] : g->luma;
	int sum = 0;
	for (int i = -g->lag; i <= 0; i++)
		for (int j = -g->lag; j <= g->lag && (i || j); j++)
			sum += n->blocks[plane][y + i][x + j] * *factor++;
	if (plane && g->counts[0]) {
		const int half_w = q->half_w, half_h = q->half_h, luma_x = (x - 3) * (1 << half_w) + 3, luma_y = (y - 3) * (1 << half_h) + 3;
		int luma = 0;
		for (int i = 0; i <= half_h; i++)
			for (int j = 0; j <= half_w; j++)
				luma += n->blocks[0][luma_y + i][luma_x + j];
		sum += rounded(luma, half_w + half_h) * *factor;
	}
	return rounded(sum, g->coefficient_shift);
}

/* Lines through the points */
static void
fill_strengths(uint8_t *out, const uint8_t points[][2], int count)
{
	int x = 0;
	for (; x < points[0][0]; x++)
		out[x] = points[0][1];
	for (int i = 0; i < count - 1; i++) {
		const int w = points[i + 1][0] - points[i][0], step = (points[i + 1][1] - points[i][1]) * ((65536 + (w >> 1)) / w);
		for (int j = 0; j < w; j++)
			out[x++] = points[i][1] + ((j * step + 32768) >> 16);
	}
	for (; x < 257; x++)
		out[x] = points[count - 1][1];
}

void
prepare_noise(Noise *n, const Grain *g, const Sequence *q)
{
	static const uint16_t seeds[3] = { 0, 0xb524, 0x49d8 };
	const int half = 128 << (q->bits - 8), shift = 12 - q->bits + g->scale_shift;
	for (int plane = 0; plane < q->planes; plane++) {
		const int w = plane && q->half_w ? 44 : 82, h = plane && q->half_h ? 38 : 73, from = plane && !g->from_luma ? plane : 0;
		/* Chroma that depends on luma is also limited to its range where luma has no noise. */
		n->used[plane] = g->counts[from] > 0 || (plane && g->from_luma);
		if (!g->counts[from])
			continue;
		uint32_t random = g->seed ^ seeds[plane];
		for (int y = 0; y < h; y++)
			for (int x = 0; x < w; x++)
				n->blocks[plane][y][x] = rounded(grain_noise[next_random(&random, 11)], shift);
		for (int y = 3; y < h; y++)
			for (int x = 3; x < w - 3; x++)
				n->blocks[plane][y][x] = limited(n->blocks[plane][y][x] + similar_noise(n, g, q, plane, x, y), -half, half - 1);
		fill_strengths(n->strength[plane], g->points[from], g->counts[from]);
	}
}

/* Where two squares meet, the noise of both is mixed. */
static int
mixed(int old, int new, int weight, int other, int bits)
{
	return limited((old * weight + new * other + 16) >> 5, -(128 << (bits - 8)), (128 << (bits - 8)) - 1);
}

/* One of the 34 rows of noise for 32 rows of luma */
static void
stripe_row(const Noise *n, const Grain *g, const Sequence *q, int plane, int stripe, int row, int width, int16_t *out)
{
	const int half_w = plane ? q->half_w : 0, half_h = plane ? q->half_h : 0;
	uint32_t random = g->seed ^ ((stripe * 37 + 178) & 255) << 8 ^ ((stripe * 173 + 105) & 255);
	for (int x = 0; x < width; x += 32) {
		const int place = next_random(&random, 8), left = half_w ? 6 + (place >> 4) : 9 + 2 * (place >> 4), top = half_h ? 6 + (place & 15) : 9 + 2 * (place & 15);
		const int16_t *const from = n->blocks[plane][top + row] + left;
		int16_t *const to = out + (x >> half_w);
		int first = 0;
		if (x && g->overlap && half_w) {
			to[0] = mixed(to[0], from[0], 23, 22, q->bits);
			first = 1;
		} else if (x && g->overlap) {
			to[0] = mixed(to[0], from[0], 27, 17, q->bits);
			to[1] = mixed(to[1], from[1], 17, 27, q->bits);
			first = 2;
		}
		memcpy(to + first, from + first, ((34 >> half_w) - first) * sizeof(int16_t));
	}
}

void
noise_row(const Noise *n, const Grain *g, const Sequence *q, int plane, int y, int width, int16_t *row)
{
	const int half_w = plane ? q->half_w : 0, half_h = plane ? q->half_h : 0, stripe = y >> (5 - half_h), i = y & ((32 >> half_h) - 1);
	stripe_row(n, g, q, plane, stripe, i, width, row);
	if (!stripe || !g->overlap || i >= 2 >> half_h)
		return;
	const int w = (width + half_w) >> half_w, weight = half_h ? 23 : i ? 17 : 27, other = half_h ? 22 : 44 - weight;
	int16_t *const above = row + width + 34;
	stripe_row(n, g, q, plane, stripe - 1, i + (32 >> half_h), width, above);
	for (int x = 0; x < w; x++)
		row[x] = mixed(above[x], row[x], weight, other, q->bits);
}
