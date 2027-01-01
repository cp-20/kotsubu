/* Guess how good a picture will look at a quality, before it is coded. A few macroblocks tell how much of their waves the steps would
 * lose, and how well the picture hides that. A sum of these numbers gives the points of SSIMULACRA2. Its weights fit our writer for public
 * pictures. If the writer changes, they may have to change as well: about 3 points are the usual mistake. */
#include "look.h"
#include <math.h>
#include <string.h>
#include <wasm_simd128.h>
#include "vp8/encoder.h"

typedef v128_t vec;
enum {
	SAMPLE = 100,                /* Look at so many macroblocks, or up to twice as many, */
	SMALLEST = 16,               /* and if there are fewer than this, the guess would be bad. */
	STEPS = LOOK_STEPS,          /* These numbers are for steps of 3, 6, 12 and 24. Others are between them. */
};
/* A squared error hides next to this much variance, 16 times: SSIM has (0.03 * 255)^2. */
#define SEEN 936
/* A wave below 0.6 of a step is lost. All others are rounded. */
#define WEAK 0.36f

/* The brightness and the colors of a macroblock, from 0 to 255 and around 0. A vector has 4 pixels next to each other. */
typedef struct {
	vec light[16][4];
	vec colors[2][8][2];
} Square;

/* Sums over the macroblocks of the sample */
typedef struct {
	vec waves[STEPS], means[STEPS];
	vec colors[STEPS];           /* what the waves of both colors lose */
	vec flat, busy, all, fine, dark;
	float strong_waves[STEPS];   /* fourth powers of the losses of a macroblock */
	vec strong_means[STEPS];
	float rough[2];
	int count;
} Sums;

static inline vec
all_of(float x)
{
	return wasm_f32x4_splat(x);
}

static inline float
sum_of(vec x)
{
	return wasm_f32x4_extract_lane(x, 0) + wasm_f32x4_extract_lane(x, 1) + wasm_f32x4_extract_lane(x, 2) + wasm_f32x4_extract_lane(x, 3);
}

/* Of each 4 values with a distance of `apart`: a cosine transform that keeps the sum of the squares */
static inline void
turn(vec *x, int apart)
{
	const vec a = wasm_f32x4_add(x[0], x[3 * apart]), b = wasm_f32x4_add(x[apart], x[2 * apart]);
	const vec c = wasm_f32x4_sub(x[0], x[3 * apart]), d = wasm_f32x4_sub(x[apart], x[2 * apart]);
	const vec half = all_of(0.5f), more = all_of(0.65328148f), less = all_of(0.27059805f);
	x[0] = wasm_f32x4_mul(wasm_f32x4_add(a, b), half);
	x[2 * apart] = wasm_f32x4_mul(wasm_f32x4_sub(a, b), half);
	x[apart] = wasm_f32x4_add(wasm_f32x4_mul(c, more), wasm_f32x4_mul(d, less));
	x[3 * apart] = wasm_f32x4_sub(wasm_f32x4_mul(c, less), wasm_f32x4_mul(d, more));
}

/* Each lane is a block of 4 x 4 values. Afterwards x has the squares of the waves, but the first one as it is. Returns their sum without it. */
static inline vec
squares_of_waves(vec x[16])
{
	for (int i = 0; i < 4; i++)
		turn(x + 4 * i, 1);
	for (int i = 0; i < 4; i++)
		turn(x + i, 4);
	vec all = all_of(0);
	for (int i = 1; i < 16; i++) {
		x[i] = wasm_f32x4_mul(x[i], x[i]);
		all = wasm_f32x4_add(all, x[i]);
	}
	return all;
}

/* How much of these blocks each step would change, compared with what hides it. `first` is the square of the first step. */
static inline void
add_losses(vec sum[STEPS], const vec x[16], vec all, float first, vec weight)
{
	const vec share = wasm_f32x4_div(weight, wasm_f32x4_add(wasm_f32x4_add(all, all), all_of(SEEN)));
	for (int s = 0; s < STEPS; s++, first *= 4) {
		const vec weak = all_of(WEAK * first), kept = all_of(first / 12);
		vec lost = all_of(0);
		for (int i = 1; i < 16; i++)
			lost = wasm_f32x4_add(lost, wasm_v128_bitselect(x[i], kept, wasm_f32x4_lt(x[i], weak)));
		sum[s] = wasm_f32x4_add(sum[s], wasm_f32x4_mul(lost, share));
	}
}

/* The natural logarithm of numbers from 1 on, less than 0.01 off */
static inline vec
logarithm(vec x)
{
	const vec power = wasm_f32x4_convert_i32x4(wasm_i32x4_sub(wasm_u32x4_shr(x, 23), wasm_i32x4_splat(127)));
	const vec m = wasm_v128_or(wasm_v128_and(x, wasm_i32x4_splat(0x7fffff)), wasm_i32x4_splat(0x3f800000));
	const vec part = wasm_f32x4_sub(wasm_f32x4_mul(m, wasm_f32x4_sub(all_of(2.02466f), wasm_f32x4_mul(m, all_of(0.34484f)))), all_of(1.67487f));
	return wasm_f32x4_mul(wasm_f32x4_add(power, part), all_of(0.69314718f));
}

static inline vec
bytes_at(vec x, int shift)
{
	return wasm_f32x4_convert_i32x4(wasm_v128_and(wasm_u32x4_shr(x, shift), wasm_i32x4_splat(255)));
}

/* White shows through transparent pixels, as it did when the weights were found. */
static void
load_pixels(Square *q, const uint8_t *p, size_t stride, int red_first)
{
	const vec white = all_of(255), blue_first = red_first ? wasm_i8x16_const(2, 1, 0, 3, 6, 5, 4, 7, 10, 9, 8, 11, 14, 13, 12, 15) : wasm_i8x16_const(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
	vec colors[2][16][2];
	for (int y = 0; y < 16; y++) {
		vec blue[4], red[4];
		for (int i = 0; i < 4; i++) {
			const vec x = wasm_i8x16_swizzle(wasm_v128_load(p + y * stride + 16 * i), blue_first), share = wasm_f32x4_mul(bytes_at(x, 24), all_of(1 / 255.f)), under = wasm_f32x4_sub(white, wasm_f32x4_mul(white, share));
			const vec b = wasm_f32x4_add(wasm_f32x4_mul(bytes_at(x, 0), share), under), g = wasm_f32x4_add(wasm_f32x4_mul(bytes_at(x, 8), share), under);
			const vec r = wasm_f32x4_add(wasm_f32x4_mul(bytes_at(x, 16), share), under);
			const vec light = wasm_f32x4_add(wasm_f32x4_mul(g, all_of(0.587f)), wasm_f32x4_add(wasm_f32x4_mul(b, all_of(0.114f)), wasm_f32x4_mul(r, all_of(0.299f))));
			q->light[y][i] = light;
			blue[i] = wasm_f32x4_mul(wasm_f32x4_sub(b, light), all_of(0.5643f));
			red[i] = wasm_f32x4_mul(wasm_f32x4_sub(r, light), all_of(0.7133f));
		}
		for (int i = 0; i < 2; i++) {
#define PAIRS(x) wasm_f32x4_add(wasm_i32x4_shuffle((x)[2 * i], (x)[2 * i + 1], 0, 2, 4, 6), wasm_i32x4_shuffle((x)[2 * i], (x)[2 * i + 1], 1, 3, 5, 7))
			colors[0][y][i] = PAIRS(blue);
			colors[1][y][i] = PAIRS(red);
#undef PAIRS
		}
	}
	for (int c = 0; c < 2; c++)
		for (int y = 0; y < 8; y++)
			for (int i = 0; i < 2; i++)
				q->colors[c][y][i] = wasm_f32x4_mul(wasm_f32x4_add(colors[c][2 * y][i], colors[c][2 * y + 1][i]), all_of(0.25f));
}

/* Part of a plane. `low` becomes 0. */
static void
load_plane(vec *to, const uint8_t *p, int stride, int side, float low, float scale)
{
	for (int y = 0; y < side; y++)
		for (int i = 0; i < side / 4; i++) {
			const vec x = wasm_v128_load32_zero(p + (size_t) y * stride + 4 * i), wide = wasm_u32x4_extend_low_u16x8(wasm_u16x8_extend_low_u8x16(x));
			*to++ = wasm_f32x4_mul(wasm_f32x4_sub(wasm_f32x4_convert_i32x4(wide), all_of(low)), all_of(scale));
		}
}

/* The means of 2 x 2 values */
static void
halve(vec to[8][2], const vec from[16][4])
{
	for (int y = 0; y < 8; y++)
		for (int i = 0; i < 2; i++) {
			const vec left = wasm_f32x4_add(from[2 * y][2 * i], from[2 * y + 1][2 * i]), right = wasm_f32x4_add(from[2 * y][2 * i + 1], from[2 * y + 1][2 * i + 1]);
			to[y][i] = wasm_f32x4_mul(wasm_f32x4_add(wasm_i32x4_shuffle(left, right, 0, 2, 4, 6), wasm_i32x4_shuffle(left, right, 1, 3, 5, 7)), all_of(0.25f));
		}
}

/* Planes for WebP files have brightness from 16 to 235, and colors from 16 to 240. */
static void
load_planes(Square *q, const Looks *l, int column, int row)
{
	const int stride = (l->width + 15) & ~15, narrow = l->input == LOOK_WEBP_PLANES, side = l->input == LOOK_WHOLE ? 16 : 8;
	const size_t all = LOOKS_BLOCKS(l);
	load_plane(q->light[0], l->data + (size_t) row * 16 * stride + 16 * column, stride, 16, narrow ? 16 : 0, narrow ? 255 / 219.f : 1);
	for (int c = 0; c < 2; c++) {
		const uint8_t *const from = l->colors[0] ? l->colors[c] : l->data + all + c * (all / 256 * side * side);
		const uint8_t *const p = from + (size_t) row * side * (stride / 16 * side) + side * column;
		vec whole[16][4];
		load_plane(side == 16 ? whole[0] : q->colors[c][0], p, stride / 16 * side, side, 128, narrow ? 255 / 224.f : 1);
		if (side == 16)
			halve(q->colors[c], whole);
	}
}

/* Each lane of x gets four values of one of these vectors. */
static inline void
turn_rows(vec x[4], const vec *a, const vec *b, const vec *c, const vec *d)
{
	const vec e = wasm_i32x4_shuffle(*a, *b, 0, 4, 1, 5), f = wasm_i32x4_shuffle(*c, *d, 0, 4, 1, 5);
	const vec g = wasm_i32x4_shuffle(*a, *b, 2, 6, 3, 7), h = wasm_i32x4_shuffle(*c, *d, 2, 6, 3, 7);
	x[0] = wasm_i64x2_shuffle(e, f, 0, 2);
	x[1] = wasm_i64x2_shuffle(e, f, 1, 3);
	x[2] = wasm_i64x2_shuffle(g, h, 0, 2);
	x[3] = wasm_i64x2_shuffle(g, h, 1, 3);
}

/* The sum of the squares that a mean of 2 x 2 colors would lose */
static float
roughness(const vec c[8][2])
{
	vec sum = all_of(0);
	for (int y = 0; y < 8; y += 2)
		for (int i = 0; i < 2; i++) {
			const vec a = c[y][i], b = c[y + 1][i], s = wasm_f32x4_add(a, b), d = wasm_f32x4_sub(a, b);
			/* Both rows of a square: the sums and the differences of its columns */
			const vec e = wasm_i32x4_shuffle(s, d, 0, 2, 4, 6), f = wasm_i32x4_shuffle(s, d, 1, 3, 5, 7), across = wasm_f32x4_sub(e, f), down = wasm_f32x4_add(e, f);
			const vec one = wasm_f32x4_mul(across, across), two = wasm_v128_and(wasm_f32x4_mul(down, down), wasm_i32x4_make(0, 0, -1, -1));
			sum = wasm_f32x4_add(sum, wasm_f32x4_add(one, two));
		}
	return sum_of(sum) / 4;
}

static void
add_square(Sums *s, const Square *q, float mean[4][4])
{
	const vec one = all_of(1);
	vec lost[STEPS] = { 0 };
	for (int part = 0; part < 4; part++) {
		vec x[16];
		for (int i = 0; i < 4; i++) {
			const vec *const r = q->light[4 * part + i];
			turn_rows(x + 4 * i, r, r + 1, r + 2, r + 3);
		}
		const vec all = squares_of_waves(x);
		add_losses(lost, x, all, 9, one);
		s->flat = wasm_f32x4_add(s->flat, wasm_v128_and(one, wasm_f32x4_lt(all, all_of(16))));
		s->dark = wasm_f32x4_add(s->dark, wasm_v128_and(one, wasm_f32x4_lt(x[0], all_of(160))));
		s->busy = wasm_f32x4_add(s->busy, logarithm(wasm_f32x4_add(all, all_of(16))));
		s->all = wasm_f32x4_add(s->all, all);
		s->fine = wasm_f32x4_add(s->fine, wasm_f32x4_add(wasm_f32x4_add(x[10], x[11]), wasm_f32x4_add(x[14], x[15])));
		wasm_v128_store(mean[part], wasm_f32x4_mul(x[0], all_of(0.25f)));
	}
	for (int i = 0; i < STEPS; i++) {
		const float mean = sum_of(lost[i]) / 16, square = mean * mean;
		s->waves[i] = wasm_f32x4_add(s->waves[i], lost[i]);
		s->strong_waves[i] += square * square;
	}
	for (int c = 0; c < 2; c++) {
		vec x[16];
		for (int i = 0; i < 4; i++)
			turn_rows(x + 4 * i, q->colors[c][i], q->colors[c][i] + 1, q->colors[c][i + 4], q->colors[c][i + 4] + 1);
		add_losses(s->colors, x, squares_of_waves(x), 9, one);
		s->rough[c] += roughness(q->colors[c]);
	}
}

/* The same for the means of blocks, in up to 4 macroblocks at once */
static void
add_means(Sums *s, float mean[4][4][4], int count)
{
	vec x[16], lost[STEPS] = { 0 };
	for (int i = 0; i < 16; i++)
		x[i] = wasm_f32x4_make(mean[0][i / 4][i % 4], mean[1][i / 4][i % 4], mean[2][i / 4][i % 4], mean[3][i / 4][i % 4]);
	const vec weight = wasm_f32x4_make(1, count > 1, count > 2, count > 3), all = squares_of_waves(x);
	add_losses(lost, x, all, 9 / 16.f, weight);
	for (int i = 0; i < STEPS; i++) {
		const vec square = wasm_f32x4_mul(lost[i], lost[i]);
		s->means[i] = wasm_f32x4_add(s->means[i], lost[i]);
		s->strong_means[i] = wasm_f32x4_add(s->strong_means[i], wasm_f32x4_mul(square, square));
	}
}

/* Every so many macroblocks, moved from row to row so that they are spread over the picture. Those that aren't complete don't count. */
static void
look_around(const Looks *l, Sums *s)
{
	const int across = l->width / 16, down = l->height / 16, all = across * down, apart = all < 2 * SAMPLE ? 1 : all / SAMPLE;
	const int moved = apart < 3 ? 1 : (382 * apart + 500) / 1000;
	float mean[4][4][4] = { 0 };
	*s = (Sums) { 0 };
	for (int row = 0; row < down; row++) LOOP(lessens(down - row)) {
		for (int column = (int) ((int64_t) (apart - moved % apart) * row % apart); column < across; column += apart) LOOP(lessens(across + apart - column)) {
			Square q;
			if (l->input <= LOOK_RGBA)
				load_pixels(&q, l->data + 4 * ((size_t) row * 16 * l->width + 16 * column), 4 * l->width, l->input == LOOK_RGBA);
			else
				load_planes(&q, l, column, row);
			add_square(s, &q, mean[s->count % 4]);
			if (++s->count % 4 == 0)
				add_means(s, mean, 4);
		}
	}
	if (s->count % 4)
		add_means(s, mean, s->count % 4);
}

/* Between the numbers for two steps, on a line over the logarithm of the step */
static float
loss_at(const float losses[STEPS], float step)
{
	const float place = log2f(step / 3), x = place < 0 ? 0 : place > STEPS - 1 ? STEPS - 1 : place;
	const int i = x < STEPS - 2 ? (int) x : STEPS - 2;
	return losses[i] + (losses[i + 1] - losses[i]) * (x - i);
}

void
find_look(Look *to, const Looks *l)
{
	*to = (Look) { 0 };
	if (l->width / 16 * (l->height / 16) < SMALLEST)
		return;
	Sums s;
	look_around(l, &s);
	const float blocks = 16.f * s.count, share = blocks / 6000, colors = 64.f * s.count, area = 256.f * (l->width / 16) * (l->height / 16);
	*to = (Look) { 1, { sum_of(s.flat) / blocks, sum_of(s.busy) / blocks, logf((sum_of(s.fine) + 100 * share) / (sum_of(s.all) + 1000 * share)),
		sum_of(s.dark) / blocks, logf(s.rough[0] / colors + 0.3f), logf(s.rough[1] / colors + 0.3f), l->compressed != 0, logf(area / 1e5f) }, { 0 }, { 0 }, { 0 }, { 0 }, { 0 } };
	for (int i = 0; i < STEPS; i++) {
		to->waves[i] = sum_of(s.waves[i]) / blocks;
		to->means[i] = sum_of(s.means[i]) / s.count;
		to->colors[i] = sum_of(s.colors[i]) / (4 * s.count);
		to->strong_waves[i] = sqrtf(sqrtf(s.strong_waves[i] / s.count));
		to->strong_means[i] = sqrtf(sqrtf(sum_of(s.strong_means[i]) / s.count));
	}
}

static float
weighted(float weight, const float losses[STEPS], float step)
{
	/* SSIMULACRA2 has this exponent, too. */
	return weight ? weight * powf(loss_at(losses, step), 0.6276f) : 0;
}

float
look_points(const Look *l, const LookWeights *w, int quality, float step)
{
	const float q = (quality - 72) / 20.f;
	float sum = w->first + (w->quality + w->busy * l->facts[1] + w->square * q) * q;
	for (int i = 0; i < LOOK_FACTS; i++)
		sum += w->facts[i] * l->facts[i];
	return sum + weighted(w->waves, l->waves, step) + weighted(w->means + w->busy_means * l->facts[1], l->means, step) + weighted(w->colors, l->colors, step)
		+ weighted(w->strong_waves, l->strong_waves, step) + weighted(w->strong_means, l->strong_means, step);
}

float
dense_points(const Look *l, const float w[DENSE_WEIGHTS], float dense, int quality, float step)
{
	const float *const f = l->facts, by = dense < MOST_DENSE ? dense : MOST_DENSE;
	const float q = (quality - 35) / 20.f, own = step / by, s = log2f(own / 12), d = by - 2;
	float sum = w[0] + w[1] * q + w[2] * q * q + w[3] * s + w[4] * s * s + w[5] * f[1] * s + w[6] * d + w[7] * d * s + w[8] * d * f[1];
	for (int i = 0; i < LOOK_FACTS; i++)
		sum += w[9 + i] * f[i];
	return sum + weighted(w[17], l->waves, own) + weighted(w[18] + w[22] * f[1], l->means, own) + weighted(w[19], l->colors, own) + weighted(w[20], l->strong_waves, own)
		+ weighted(w[21], l->strong_means, own) + w[23] * f[0] * f[1] + w[24] * f[1] * f[1] + w[25] * f[0] * s + w[26] * f[2] * s;
}

static float
webp_points(const Look *l, float dense, int quality)
{
	static const float seen[DENSE_WEIGHTS] = { 75.88f, -0.9616f, 0.05197f, -9.106f, -2.664f, 0.09771f, -1.36f, 0.9454f, 0.2424f,
		7.218f, 4.448f, 0.1911f, -3.447f, -0.03297f, -0.4173f, -0.1784f, -0.5785f,
		-7.997f, -6.435f, -4.904f, -14.02f, 6.881f, -28.95f, -1.791f, -0.2982f, 4.565f, -0.3983f };
	const float step = vp8_step(quality) / 2.f;
	if (dense > 1)
		return dense_points(l, seen, dense, quality, step);
	static const LookWeights weights = { 91.379f, { -3.0655f, -0.42338f, -0.53386f, -3.7486f, -0.32024f, -0.43519f, -1.1572f, -0.72936f }, 9.3591f, -246.06f, 1.7155f, 0.89551f, 0.24956f, -6.9765f, -39.464f, 48.547f, 0 };
	/* A wave of the format is twice as long as here. */
	return look_points(l, &weights, quality, step);
}

int
webp_quality(const Looks *l, int usual, int moving)
{
	Look look;
	find_look(&look, l);
	if (!look.known)
		return usual;
	const float target = LOOK_TARGET + (moving ? MORE_FOR_FRAMES : 0);
	int quality = LEAST_WEBP;
	while (quality < MOST_WEBP && webp_points(&look, 1, quality) < target) LOOP(writes(quality) keeps(quality >= LEAST_WEBP && quality <= MOST_WEBP) lessens(MOST_WEBP - quality))
		quality++;
	if (!IS_DENSE(l))
		return quality;
	/* Nothing needs more on a dense screen than on others. */
	int seen = least_dense(&look, LEAST_DENSE_WEBP, LEAST_TEXT_WEBP);
	while (seen < quality && webp_points(&look, l->dense, seen) < target) LOOP(writes(seen) keeps(seen >= LEAST_DENSE_WEBP && seen <= quality) lessens(quality - seen))
		seen++;
	return seen;
}
