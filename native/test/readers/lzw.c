/* What lzw_says() knows after each code of a file, for lzw.mjs. A file has the code size, and
 * with four bytes each, the number of pixels, a pixel and a code. The data follows. */
#include <stdio.h>
#include <stdlib.h>
#include "check.h"
static int any_pixel, any_byte;
#define LZW_SAYS
#define __CPROVER_assert(true, what) ((true) ? (void) 0 : fail("%s\n", what))
#include "gif-lzw.h"

static void
print_entry(uint32_t code)
{
	if (code < said.clear || (code > said.clear + 1 && code <= said.n))
		printf("%u %u ", said_start[code], said_length[code]);
	else
		printf("- ");
}

/* Call lzw_says() for each code, and sometimes move the bytes in lzw_flat. The same data is in
 * these blocks, too. */
static void
follow(const uint8_t *data, uint32_t size, const uint8_t *blocks, uint32_t all, unsigned bits, uint32_t count, uint32_t code)
{
	memset(&said, 0, sizeof(said));
	memset(said_start, 0, sizeof(said_start));
	memset(said_length, 0, sizeof(said_length));
	lzw_says_begin(bits, count, blocks, all, 0);
	for (uint32_t c = 0; c < said.clear; c++)
		lzw_says_color(c);
	for (int i = 0; said.status == LZW_RUNNING; i++) {
		if (i % 50 == 0) {
			lzw_says_gone(said.bit / 8 - said.gone);
			const uint32_t left = size - said.gone, now = left < LZW_FILLED ? left : LZW_FILLED;
			memset(lzw_flat, 0, sizeof(lzw_flat));
			memcpy(lzw_flat, data + said.gone, now);
			while (!said.ended && said.size - said.gone < LZW_FLAT)
				lzw_says_block(blocks);
		}
		lzw_says();
		printf("%d %llu %u %u %u ", said.status, (unsigned long long) said.bit, said.n, said.w, said.to);
		print_entry(said.n);
		print_entry(code);
		printf("%u\n", said.source);
	}
}

/* Write the data as sub-blocks, and return their size. */
static uint32_t
divide(const uint8_t *data, uint32_t size, uint8_t *blocks)
{
	uint32_t all = 0;
	for (uint32_t i = 0; i < size; i += 255) {
		const uint32_t n = size - i < 255 ? size - i : 255;
		blocks[all++] = n;
		memcpy(blocks + all, data + i, n);
		all += n;
	}
	blocks[all++] = 0;
	return all;
}

/* The reader has to come to the same end. */
static void
compare(const uint8_t *data, const uint8_t *blocks, uint32_t all, unsigned bits, uint32_t count)
{
	uint8_t *const out = malloc(LZW_FRONT + count + LZW_ROOM);
	const int status = said.status;
	const uint32_t to = said.to, source = said.source;
	const uint64_t bit = said.bit;
	const uint32_t written = lzw_decode(blocks, 0, all, bits, out, count);
	if (said.status != status || said.to != to || said.bit != bit || said.source != source)
		fail("the reader ends with %d at bit %llu\n", said.status, (unsigned long long) said.bit);
	if (written != (status == LZW_COMPLETE ? count : to - LZW_FRONT))
		fail("the reader returns %u\n", written);
	if ((uint32_t) any_pixel < to && out[any_pixel] != out[source])
		fail("pixel %d isn't the same as %u\n", any_pixel, source);
	if (!LZW_BYTES || ((uint32_t) any_byte < said.size && said.byte != data[any_byte]))
		fail("byte %d is another one\n", any_byte);
	if ((uint32_t) any_byte < said.size && said.byte != blocks[said.place])
		fail("byte %d isn't at place %u\n", any_byte, said.place);
	free(out);
}

int
main(int argc, char **argv)
{
	for (int i = 1; i < argc; i++) {
		static uint8_t file[1 << 16], blocks[1 << 17];
		FILE *const f = fopen(argv[i], "rb");
		if (!f)
			return 2;
		const size_t size = fread(file, 1, sizeof(file), f);
		fclose(f);
		uint32_t numbers[3];
		if (size < 13)
			return 2;
		memcpy(numbers, file + 1, 12);
		any_pixel = LZW_FRONT + numbers[1];
		any_byte = size > 13 ? some(size - 13) : 0;
		const uint32_t all = divide(file + 13, size - 13, blocks);
		follow(file + 13, size - 13, blocks, all, file[0], numbers[0], numbers[2]);
		compare(file + 13, blocks, all, file[0], numbers[0]);
		puts("");
	}
	return failures > 0;
}
