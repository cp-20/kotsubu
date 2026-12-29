/* What says_step() knows after each code of a square, for squares.mjs. A file has two codes as in a
 * JPEG file, the first level of the square before, a level, and the bits of a square. */
#include <stdio.h>
#include <stdlib.h>
#include "check.h"
static int any_level, any_next, any_length, any_steps, any_component;
static int any_first[17];
#define __CPROVER_assert(true, what) ((true) ? (void) 0 : fail("%s\n", what))
#define JPEG_SAYS
#include "jpeg-reader.c"

/* The numbers of codes for each length, and their symbols. Returns what follows them. */
static const uint8_t *
read_codes(Codes *c, const uint8_t *p)
{
	int all = 0;
	for (int n = 1; n <= 16; n++)
		all += c->counts[n] = *p++;
	memcpy(c->symbols, p, all);
	if (!codes_ready(c) || !CODES_READY(c))
		fail("a code isn't ready\n");
	for (int n = 1; n <= 16; n++)
		any_first[n] = n == 1 ? 0 : 2 * (any_first[n - 1] + c->counts[n - 1]);
	if (!VALID_COUNTS(c))
		fail("a code isn't valid\n");
	return p + all;
}

/* The tables have what the proofs say, for the bits in front of many codes. */
static void
check_tables(const Tables *t, const Codes *dc, const Codes *ac)
{
	for (any_next = some(16); any_next < 1 << 16; any_next += 16) {
		any_length = LENGTH_OF(dc, any_next);
		if (ANY_CODE(dc) != (any_length < 17) || !DC_RIGHT(t->dc, dc))
			fail("the table for first levels is wrong at %x\n", any_next);
		any_length = LENGTH_OF(ac, any_next);
		if (ANY_CODE(ac) != (any_length < 17) || !AC_RIGHT(t->ac, ac, 0, 0, 0))
			fail("the table for other levels is wrong at %x\n", any_next);
	}
}

/* The reader is at the start of these bits. */
static Cursor
start(uint8_t *bytes)
{
	const Cursor in = { .at = bytes + INPUT_TOP };
	memset(&said, 0, sizeof(said));
	said.at = 8 * INPUT_TOP;
	said.window = WINDOW(bytes, said.at);
	return in;
}

/* Where a level is in a block. Levels go through the square in zigzag order, and rows and columns are exchanged. */
static int
block_place(int level, int scale)
{
	const int row = zigzag[level] >> 3, column = zigzag[level] & 7;
	return row < 1 << scale && column < 1 << scale ? 2 * (column << scale | row) : 0;
}

/* The reader has to find the same square, in all sizes. */
static void
compare(uint8_t *bytes, Tables *t, const Codes *codes, int before)
{
	const __typeof__(said) end = said;
	for (int scale = 0; scale <= 3; scale++) {
		int16_t block[64] = { 0 };
		uint32_t sums[4] = { [1] = before };
		const Scan s = { .across = 1, .codes = codes, .coefficients = (uint8_t *) block, .room = sizeof(block), .bits.bytes = bytes };
		const Blocks b = { .dc = t->dc, .skip = t->skip, .ac = t->ac, .to = PLACES_OF(scale), .scale = scale,
			.unused = FOLLOWING(last_index[scale]), .component = 1, .dc_codes = 0, .ac_codes = AC };
		Cursor in = start(bytes);
		sequential_block(&s, &b, &in, sums, 0);
		if (end.status != SQUARE_COMPLETE)
			continue;
		if (POSITION(bytes, in.at, in.count) != end.at || block[0] != (int16_t) end.first || sums[1] != (uint32_t) end.first)
			fail("size %d: bit %d instead of %d, first level %d instead of %d\n", scale, POSITION(bytes, in.at, in.count), end.at, block[0], end.first);
		const int place = block_place(any_level, scale);
		if (b.to[FOLLOWING(any_level)] != place || (place && block[place / 2] != end.level))
			fail("size %d: level %d is %d instead of %d\n", scale, any_level, block[place / 2], end.level);
		if (scale == 3 && (said.status != end.status || said.at != end.at || said.level != end.level))
			fail("the reader says something else\n");
	}
	Cursor in = start(bytes);
	const int change = average(bytes, &in, t, &codes[0], &codes[AC]);
	if (end.status == SQUARE_COMPLETE && (change != end.first - before || POSITION(bytes, in.at, in.count) != end.at))
		fail("an average differs by %d instead of %d\n", change, end.first - before);
}

static void
print_step(void)
{
	if (said.status == SQUARE_WRONG)
		puts("wrong");
	else
		printf("%d %d %d %d %d\n", said.status, 8 * INPUT_TOP - said.at, said.k, said.first, said.level);
}

int
main(int argc, char **argv)
{
	static uint8_t file[1 << 12], bytes[INPUT_ROOM];
	static Codes codes[MOST_CODES];
	static Tables tables;
	for (int i = 1; i < argc; i++) {
		FILE *const f = fopen(argv[i], "rb");
		if (!f)
			return 2;
		const size_t size = fread(file, 1, sizeof(file), f);
		fclose(f);
		const uint8_t *const p = read_codes(&codes[AC], read_codes(&codes[0], file)), *const data = p + 2;
		dc_table(tables.dc, &codes[0]);
		ac_table(tables.ac, &codes[AC], 0, 0, 0);
		skip_table(tables.skip, &codes[AC]);
		check_tables(&tables, &codes[0], &codes[AC]);
		const int before = p[0] * 16 - 2048;
		any_level = 1 + p[1] % 63;
		/* The first bytes are the last ones in memory. */
		memset(bytes, 0, sizeof(bytes));
		for (int k = 0; k < (int) (file + size - data); k++)
			bytes[INPUT_TOP + 7 - k] = data[k];
		start(bytes);
		says_code(&codes[0]);
		says_first(bytes, before);
		print_step();
		while (said.status == SQUARE_RUNNING) {
			says_code(&codes[AC]);
			says_step(bytes);
			print_step();
		}
		compare(bytes, &tables, codes, before);
		puts("");
	}
	return failures > 0;
}
