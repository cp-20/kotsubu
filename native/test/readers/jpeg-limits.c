/* What the JPEG writer leaves out, for jpeg-limits.mjs. For each quality, for brightness and colors: how much a square may
 * lose, and its mean, and how precise the division and the waves for square_stays() are. Then for each wave its step, the bits of the first division, and up to
 * which quotient a level is left out. */
#include <stdio.h>
#include "jpeg-writer.c"

/* Wave i of a division: where it is in a square, by rows */
static int
place_of(int i)
{
	return i % 8 * 8 + i / 8;
}

/* All strengths that there are, divided by these steps. Returns by how much more than half a step a level is off at most, or by
 * how much more than the limits say one is left out. */
static double
worst_division(const Division *d, const uint8_t *steps)
{
	double most = 0;
	for (int j = 0; j < SIDE; j++)
		for (int n = -32768; n < 32768; n++) {
			vec kept[SIDE];
			int16_t level[8], keeps[8];
			wasm_v128_store(level, divided(wasm_i16x8_splat((int16_t) n), d, j, kept));
			wasm_v128_store(keeps, kept[j]);
			for (int k = 0; k < 8; k++) {
				const int i = SIDE * j + k, step = steps[place_of(i)];
				const double strength = n / (ACROSS[j] * DOWN[k]), unit = (uint16_t) d->shift[i] / 32768. * step;
				/* A weak level may stay, or be left out. The mean always stays. */
				if (i && keeps[k] >= -1)
					most = fmax(most, fabs(strength) - ((keeps[k] ? d->weak : d->none)[i] + 0.5) * unit);
				if (!i || keeps[k] < 0)
					most = fmax(most, fabs(level[k] * step - strength) - step / 2.);
			}
		}
	return most;
}

/* All waves of samples from -128 - 15 to 127 + 15, as square_stays() has them. How far are they off? That counts twice for
 * those below half a step of the standard: if a level is off to the other side of 0, less is allowed, too. */
static double
worst_wave(const Division *d, const uint8_t *steps)
{
	double most = 0;
	for (int j = 0; j < SIDE; j++)
		for (int n = -32768; n < 32768; n++) {
			int16_t wave[8], level[8], off[8];
			const vec x = divided(wasm_i16x8_splat((int16_t) n), d, j, NULL);
			wasm_v128_store(level, x);
			wasm_v128_store(wave, times(wasm_i16x8_splat((int16_t) n), load_now(d->scale + SIDE * j)));
			wasm_v128_store(off, wasm_i16x8_shl(wasm_i16x8_mul(x, load_now(d->eight + SIDE * j)), 1));
			for (int k = 0; k < 8; k++) {
				const double strength = n / (ACROSS[j] * DOWN[k]);
				if (fabs(strength) > 8 * (128 + 15))
					continue;
				if (off[k] != 16 * level[k] * steps[place_of(SIDE * j + k)])
					return INFINITY;
				most = fmax(most, fabs(wave[k] / 16. - strength) * (fabs(strength) < d->half[SIDE * j + k] / 16. + 1 ? 2 : 1));
			}
		}
	return most;
}

/* Up to n - 1 */
static uint32_t
some(uint32_t n)
{
	static uint64_t state = 1;
	state = state * 6364136223846793005 + 1442695040888963407;
	return (uint32_t) ((state >> 32) * n >> 32);
}

static double cosines[8][8];

/* The waves of a square (T.81, A.3.3), or its values if it has waves */
static void
turn(double *to, const double *from, int back)
{
	double half[SQUARE];
	for (int i = 0; i < 2 * SQUARE; i++) {
		const double *line = i < SQUARE ? from + i % 8 : half + i % 8;
		double sum = 0;
		for (int k = 0; k < 8; k++)
			sum += line[8 * k] * (back ? cosines[k][i / 8 % 8] : cosines[i / 8 % 8][k]);
		(i < SQUARE ? half : to)[i % 8 * 8 + i / 8 % 8] = sum;
	}
}

/* Squares with white and black samples, some of which go behind that, and with levels that are a bit off. If square_stays()
 * takes one, this calculates again what it loses, with exact waves: for the values of the levels, for those without what is
 * behind white and black, and for those between them with the best mean. Returns how much of the limits the worst square
 * needs, and counts those that were taken in taken[0], and those of them that only stay with something in between in taken[1]. */
static double
worst_square(const Division *d, const uint8_t *steps, int quality, int count, int *taken)
{
	for (int k = 0; k < 8; k++)
		for (int i = 0; i < 8; i++)
			cosines[k][i] = k ? cos((2 * i + 1) * k * M_PI / 16) / 2 : sqrt(1 / 8.);
	const double a = 0.1 * allowance(quality), most = 64 * pow(1.75 * a - 0.5 - 2 * 0.52, 2), most_mean = a - 0.5 - 0.52;
	double worst = 0;
	for (int n = 0; n < count; n++) {
		uint8_t samples[SQUARE];
		int16_t level[SQUARE], keeps[SQUARE];
		const int dark = some(256), light = some(3) ? 255 : some(256), rough = some(3) ? 1 : 1 + some(60), across = some(8), down = some(8), noise = some(5) ? 0 : some(12);
		for (int i = 0; i < SQUARE; i++) {
			const int color = ((i % 8 > across) ^ (i / 8 > down && noise % 2)) || !some(rough * 8) ? light : some(4) ? 0 : dark;
			const int sample = color + (int) some(2 * noise + 1) - noise;
			samples[i] = sample < 0 ? 0 : sample > 255 ? 255 : sample;
		}
		vec strengths[SIDE], x[SIDE], kept[SIDE];
		strengths_of(strengths, samples, SIDE);
		if (!values_behind(x, strengths, samples, SIDE, d))
			continue;
		const int part = some(3) ? 8 : some(17), off = some(3);
		for (int j = 0; j < SIDE; j++)
			x[j] = wasm_i16x8_mul(x[j], wasm_i16x8_splat((int16_t) part));
		strengths_behind(x);
		for (int j = 0; j < SIDE; j++)
			x[j] = divided(wasm_i16x8_add_sat(strengths[j], x[j]), d, j, kept);
		memcpy(level, x, sizeof(level));
		for (int i = some(SQUARE); off && i < SQUARE; i += 1 + some(off == 1 ? 63 : 9))
			level[i] += (int) some(3) - 1;
		/* The mean always stays, even if `kept` says that it's below half a step. So here it's another one than 0. */
		const int gray = !some(8), means = d->mean / (16 * steps[0]);
		if (gray) {
			strengths[0] = wasm_i16x8_replace_lane(strengths[0], 0, 0);
			level[0] = (int16_t) ((int) some(2 * means + 1) - means);
		}
		/* Any level can be a weak one here. It only stays if another one is near it. */
		memcpy(keeps, kept, sizeof(keeps));
		if (gray)
			keeps[0] = 0;
		int fits = 1;
		for (int i = 1, weak = some(2) * 12; i < SQUARE; i++) {
			fits &= abs(level[i]) < LARGE;
			if (weak && level[i] && !some(weak))
				keeps[i] = -1;
		}
		memcpy(x, level, sizeof(level));
		memcpy(kept, keeps, sizeof(keeps));
		if (!fits || !square_stays(x, kept, strengths, d))
			continue;
		taken[0]++;
		/* What the file gets, as in store_levels() */
		double file[SQUARE], waves[SQUARE], behind[SQUARE], values[SQUARE], bright[SQUARE];
		for (int k = 0; k < SQUARE; k++) {
			const int place = place_of(PLACE[k]);
			int near = 0;
			for (int by = -2; by <= 2; by++)
				near |= by && k + by > 0 && k + by < SQUARE && keeps[PLACE[k + by]];
			file[place] = !k || keeps[place_of(place)] == -2 || (keeps[place_of(place)] && near) ? level[place_of(place)] * steps[place] : 0;
		}
		turn(values, file, 1);
		for (int i = 0; i < SQUARE; i++) {
			bright[i] = samples[i] - 128;
			values[i] = fmin(fmax(values[i] - 127.5, 0), BEHIND) + fmax(fmin(values[i] + 128.5, 0), -BEHIND);
		}
		turn(waves, bright, 0);
		if (gray)
			waves[0] = 0;
		turn(behind, values, 0);
		double least = INFINITY;
		const double mean = file[0] - waves[0], best = behind[0] ? fmin(1, fmax(0, mean / behind[0])) : 0;
		for (int way = 0; way < 3; way++) {
			const double share = way == 2 ? best : way;
			double sum = 0;
			for (int i = 0; i < SQUARE; i++) {
				const double half = i ? standard_step(0, i, quality) / 40. : 0;
				sum += pow(fmax(fabs(file[i] - share * behind[i] - waves[i]) - fmin(fabs(waves[i]), half), 0), 2);
			}
			const double needs = fmax(sqrt(sum / most), fabs(mean - share * behind[0]) / 8 / most_mean);
			taken[1] += way == 2 && least > 1 && needs <= 1;
			least = fmin(least, needs);
		}
		worst = fmax(worst, least);
	}
	return worst;
}

int
main(void)
{
	for (int quality = 1; quality <= 100; quality++)
		for (int color = 0; color < 2; color++) {
			uint8_t steps[SQUARE];
			Division d;
			find_steps(steps, color, quality, quality < 90);
			prepare_division(&d, steps, color, quality, quality < 90);
			int taken[2] = { 0 };
			const double worst = color ? 0 : worst_square(&d, steps, quality, 20000, taken);
			printf("%d %d %d %d %.6f %.6f %.4f %d %d\n", quality, color, d.rest, d.mean, worst_division(&d, steps), color ? 0 : worst_wave(&d, steps), worst, taken[0], taken[1]);
			if (!color)
				printf("check %d %d\n", d.rest, d.mean);
			for (int place = 0; place < SQUARE; place++) {
				/* The division is in the order of the transform, by columns. */
				const int i = place_of(place);
				printf("%d %d %d %d %d\n", place, steps[place], 15 - __builtin_ctz((unsigned) (uint16_t) d.shift[i]), d.none[i], d.weak[i]);
				printf("tables %d %d %d %d", d.factor[i], d.shift[i], d.none[i], d.weak[i]);
				if (!color)
					printf(" %d %d %d", d.scale[i], d.eight[i], d.half[i]);
				printf("\n");
			}
		}
	return 0;
}
