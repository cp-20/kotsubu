/* Compare the two replacements in live/stats.py against the exact version
 * of libwebp linked into the release. The frame encoder updates an entire
 * probability table, so equality of the last nonzero coefficient is not
 * sufficient. Exercise count renormalization as well as the first sample. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "src/enc/cost_enc.h"
#include "residual.h"

#ifdef NDEBUG
#error "The reference checks must run"
#endif

static StatsArray expected[NUM_BANDS], actual[NUM_BANDS];
static unsigned checks;

static void
check(int first, const int16_t *block)
{
	VP8Residual a = { .first = first, .stats = expected };
	VP8Residual b = { .first = first, .stats = actual };
	VP8SetResidualCoeffs(block, &a);
	live_levels(block, &b);
	assert(a.last == b.last && b.coeffs == block);
	for (int ctx = 0; ctx < NUM_CTX; ctx++) {
		int reference = VP8RecordCoeffs(ctx, &a);
		int result = live_count(ctx, &b);
		assert(reference == result);
		assert(!memcmp(expected, actual, sizeof(actual)));
		checks++;
	}
}

int
main(void)
{
	VP8EncDspCostInit();
	/* With no observations, the two branch costs are both zero.
	 * The update would have to also pay for an 8-bit literal. */
	for (int p = 0; p < 256; p++)
		assert(VP8BitCost(0, p) <= VP8BitCost(1, p) + 8 * 256);

	/* Every valid zero mask with first=0 and first=1. Mix both signs
	 * and all branches of the magnitude tree across adjacent slots. */
	static const int16_t values[] = {
		1, -1, 2, -3, 4, -5, 6, -7, 10, -11, 18, -19, 34, -35, 66, -67,
		127, -128, 128, -129, MAX_LEVEL, -MAX_LEVEL
	};
	for (int first = 0; first <= 1; first++)
		for (unsigned mask = 0; mask < 65536; mask += 1u << first) {
			int16_t block[16];
			for (int j = 0; j < 16; j++) {
				unsigned n = (mask + 13 * j) % (sizeof(values) / sizeof(values[0]));
				block[j] = (mask >> j) & 1 ? values[n] : 0;
			}
			check(first, block);
		}

	/* Start close to the counter's rescaling threshold with a mixture
	 * of even and odd set counts. Sweep every representable encoder
	 * level at every valid index, including zero and the two endpoints. */
	for (int b = 0; b < NUM_BANDS; b++)
		for (int c = 0; c < NUM_CTX; c++)
			for (int j = 0; j < NUM_PROBAS; j++)
				expected[b][c][j] = actual[b][c][j] =
					0xfffd0000u + 239 * b + 51 * c + j;
	for (int first = 0; first <= 1; first++)
		for (int j = first; j < 16; j++) {
			int16_t block[16] = { 0 };
			for (int x = -MAX_LEVEL; x <= MAX_LEVEL; x++) {
				block[j] = x;
				check(first, block);
			}
		}
	assert(checks == NUM_CTX * (65536 + 32768 + 31 * (2 * MAX_LEVEL + 1)));
	printf("%u VP8 residual comparisons and 256 update costs passed\n", checks);
	return 0;
}
