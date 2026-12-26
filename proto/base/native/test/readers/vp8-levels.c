/* What vp8_says() knows after a macroblock, for vp8-levels.mjs. It follows the reader that takes
 * one bool after the other. Its numbers are those of blocks() in Spec/Vp8Places.lean.
 *
 * A file has a byte each for: a block for the first levels, any block, and any place in it. With
 * four bytes each, there is a bit for each block of the macroblock above that has levels, the same
 * for the one on the left, and the number of any probability. All probabilities follow, and then the data. */
#include <stdio.h>
#include <stdlib.h>
#include "check.h"
static int any_block, any_place, any_chance, any_probability, any_column, any_part;
#define VP8_SAYS
#define __CPROVER_assert(true, what) ((true) ? (void) 0 : fail("%s\n", what))
#include "vp8/tokens.h"

/* 2 bits for each block, from one bit each */
static Found
spread_bits(uint32_t blocks)
{
	Found found = 0;
	for (int i = 0; i < BLOCKS; i++)
		found |= (Found) (blocks >> i & 1) << 2 * i;
	return found;
}

static void
follow(const uint8_t *file, uint32_t size)
{
	enum { HEAD = 15, CHANCES = KINDS * 8 * 3 * 11 };
	static Chances chances[KINDS][8];
	static int16_t levels[BLOCKS][16];
	uint32_t above, left, number;
	memcpy(&above, file + 3, 4);
	memcpy(&left, file + 7, 4);
	memcpy(&number, file + 11, 4);
	memset(chances, 0, sizeof(chances));
	memset(levels, 0, sizeof(levels));
	for (int i = 0; i < CHANCES; i++)
		chances[i / 264][i / 33 % 8][i / 11 % 3][i % 11] = file[HEAD + i];
	any_block = file[1];
	any_place = VP8_PAIRED(file[2]);
	any_chance = VP8_CHANCE(number / 264, number / 33 % 8, number / 11 % 3, number % 11);
	any_probability = ((const uint8_t *) chances)[any_chance];

	/* The definition begins with 8 bits. */
	Bools b = start_bools(file, HEAD + CHANCES, size);
	fill(&b);
	said_bools.at = b.at;
	said_bools.value = b.value;
	said_bools.range = b.range;
	said_bools.missing = b.missing;
	/* What the neighbours have left for this one */
	uint64_t from_above, from_left, other;
	keep_full(&from_above, &other, spread_bits(above), 1);
	keep_full(&other, &from_left, spread_bits(left), 1);
	const Found found = read_slowly(chances, &b, file[0], from_above + from_left, levels);
	if (found != said_blocks.found || !VP8_BOOLS(&b))
		fail("the reader has found something else\n");
	/* The bits up to the 1 behind them are loaded. */
	const uint32_t bit = 8 * (b.at - HEAD - CHANCES) + ZEROS_BEHIND(b.value) - 55;
	printf("%d %u %u %u ", said_blocks.wrong ? VP8_WRONG : VP8_COMPLETE, bit, b.range, (unsigned) (b.value >> 56));
	for (int i = 0; i < BLOCKS; i++)
		printf("%d", (int) (found >> 2 * i & 3) > 0);
	printf(" %d %s\n", said_blocks.level, b.missing ? "refused" : "accepted");
	if (b.missing && !said_bools.missing)
		fail("the reader refuses data that is there\n");
}

int
main(int count, char **names)
{
	for (int i = 1; i < count; i++) {
		FILE *const f = fopen(names[i], "rb");
		static uint8_t file[1 << 16];
		if (!f)
			return 1;
		const uint32_t size = fread(file, 1, sizeof(file) - 16, f);
		fclose(f);
		follow(file, size);
	}
	return failures > 0;
}
