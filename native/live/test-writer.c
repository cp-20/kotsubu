/* Compare range and value after each decision, and compare the actual
 * emitted byte stream after each block, including carries across 0xff. */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "src/enc/cost_enc.h"
#include "src/utils/bit_writer_utils.h"
#include "compare.h"

#ifdef NDEBUG
#error "The reference checks must run"
#endif

static VP8BitWriter a, b;
static unsigned decisions, blocks;

static void
same(size_t start)
{
	assert(a.nb_bits == b.nb_bits && a.range == b.range && a.value == b.value);
	assert(a.pos == b.pos && a.run == b.run && !a.error && !b.error);
	assert(a.pos >= start && !memcmp(a.buf + start, b.buf + start, a.pos - start));
}

static void
decision(int range, int pending, int prob, int bit, unsigned value)
{
	/* A carry here has to increment the prior byte and resolve two bytes
	 * that have not been committed yet. */
	a.pos = b.pos = 1;
	a.buf[0] = b.buf[0] = 0x5e;
	a.run = b.run = 2;
	a.nb_bits = b.nb_bits = pending;
	a.range = b.range = range;
	a.value = b.value = value;
	LiveWord w = live_word(&b);
	int ref = prob < 0 ? VP8PutBitUniform(&a, bit) : VP8PutBit(&a, bit, prob);
	int fast = live_bit(&w, &b, bit, prob < 0 ? 128 : prob);
	assert(ref == live_finish_word(&b, &w, fast));
	same(0);
	decisions++;
}

static unsigned seed = 617390;
static unsigned
random_number(void)
{
	seed ^= seed << 13;
	seed ^= seed >> 17;
	seed ^= seed << 5;
	return seed;
}

static void
block(VP8Residual *res, int16_t levels[16], int ctx)
{
	VP8SetResidualCoeffs(levels, res);
	/* A carry can modify the last byte or the pending run. All earlier
	 * bytes were checked when emitted. */
	size_t start = a.pos ? a.pos - 1 : 0;
	int ref = PutCoeffs(&a, ctx, res);
	int fast = local_coeffs(&b, ctx, res);
	assert(ref == fast);
	same(start);
	blocks++;
}

int
main(void)
{
	assert(VP8BitWriterInit(&a, 64) && VP8BitWriterInit(&b, 64));
	for (int range = 127; range <= 254; range++)
		for (int prob = -1; prob <= 255; prob++)
			for (int bit = 0; bit <= 1; bit++)
				for (int n = -8; n <= 0; n++) {
					decision(range, n, prob, bit, 0);
					decision(range, n, prob, bit, (1u << (16 + n)) - 1);
					decision(range, n, prob, bit, (1u << (17 + n)) - (range + 1));
				}
	assert(decisions == 128 * 257 * 2 * 9 * 3);
	VP8BitWriterWipeOut(&a);
	VP8BitWriterWipeOut(&b);

	VP8EncDspCostInit();
	for (int first = 0; first <= 1; first++) {
		ProbaArray probabilities[NUM_BANDS];
		VP8Residual res = { .first = first, .prob = probabilities };
		assert(VP8BitWriterInit(&a, 1) && VP8BitWriterInit(&b, 1));
		for (unsigned mask = 0; mask < 65536; mask += 1u << first) {
			if (mask % 256 == 0)
				for (size_t j = 0; j < sizeof(probabilities); j++)
					((uint8_t *) probabilities)[j] = random_number() & 255;
			int16_t levels[16] = { 0 };
			for (int j = first; j < 16; j++) {
				if (!(mask & (1u << j)))
					continue;
				int v = 1 + random_number() % ((mask >> 8) & 1 ? MAX_LEVEL : 67);
				levels[j] = random_number() & 1 ? v : -v;
			}
			for (int ctx = 0; ctx < NUM_CTX; ctx++)
				block(&res, levels, ctx);
		}
		for (int j = first; j < 16; j++) {
			int16_t levels[16] = { 0 };
			for (int x = -MAX_LEVEL; x <= MAX_LEVEL; x++) {
				levels[j] = x;
				for (int ctx = 0; ctx < NUM_CTX; ctx++)
					block(&res, levels, ctx);
			}
		}
		assert(VP8BitWriterFinish(&a) && VP8BitWriterFinish(&b));
		same(0);
		VP8BitWriterWipeOut(&a);
		VP8BitWriterWipeOut(&b);
	}
	assert(blocks == NUM_CTX * (65536 + 32768 + 31 * (2 * MAX_LEVEL + 1)));
	printf("%u VP8 decisions and %u residual blocks matched\n", decisions, blocks);
	return 0;
}
