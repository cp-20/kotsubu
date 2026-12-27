/* What the JPEG writer leaves out, for jpeg-limits.mjs. For each quality, for brightness and colors: how much a square may
 * lose, and its mean, and how precise the division is. Then for each wave its step, the bits of the first division, and up to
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

int
main(void)
{
	for (int quality = 1; quality <= 100; quality++)
		for (int color = 0; color < 2; color++) {
			uint8_t steps[SQUARE];
			Division d;
			find_steps(steps, color, quality);
			prepare_division(&d, steps, color, quality);
			printf("%d %d %d %d %.6f\n", quality, color, d.rest, d.mean, worst_division(&d, steps));
			for (int place = 0; place < SQUARE; place++) {
				/* The division is in the order of the transform, by columns. */
				const int i = place_of(place);
				printf("%d %d %d %d %d\n", place, steps[place], 15 - __builtin_ctz((unsigned) (uint16_t) d.shift[i]), d.none[i], d.weak[i]);
			}
		}
	return 0;
}
