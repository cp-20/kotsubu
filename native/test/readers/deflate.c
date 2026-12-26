/* What zlib_says() knows after each step for a stream, for deflate.mjs. A file starts with four
 * bytes for a place in the output. The last line has what the reader gives, which calls
 * zlib_says() itself. */
#include <stdio.h>
#include <stdlib.h>
#include "check.h"
static int any_place, any_byte;
#define ZLIB_SAYS
#define __CPROVER_assert(true, what) ((true) ? (void) 0 : fail("%s\n", what))
#include "zlib-reader.c"

enum { MOST_OUTPUT = 1 << 24 };

static void
follow(const uint8_t *data, uint32_t size)
{
	static uint8_t zeros[8];
	zlib_says_restart();
	memset(said_lengths, 0, sizeof(said_lengths));
	zlib_says_part(size ? data : zeros, size);
	zlib_says_from(0);
	while (said.status == SAYS_RUNNING) {
		zlib_says(data);
		printf("%d %d %d %llu %llu ", said.status, said.next, said.last, (unsigned long long) said.bit, (unsigned long long) said.to);
		if (said.next == SAYS_STORED)
			printf("%u ", said.left);
		if (said.next == SAYS_LENGTHS)
			printf("%u %u %u ", said.count, said.done, said.done ? said_lengths[said.done - 1] : 0);
		if ((uint64_t) any_place < said.to)
			printf("%s%llu", said.copied ? "copy " : "byte ", (unsigned long long) said.source);
		putchar('\n');
	}
}

/* Is the reader where zlib_says() is? What it does with damaged data doesn't matter. */
static void
compare(const ZlibReader *z, int result, const uint8_t *in, const uint8_t *buffer, size_t done, uint64_t gone)
{
	if (said.status == SAYS_WRONG)
		return;
	if (result == ZLIB_ERROR || (result == ZLIB_MORE ? said.status != SAYS_RUNNING || !said.waits : result == ZLIB_END ? said.status != SAYS_COMPLETE :
		said.status != SAYS_RUNNING && said.status != SAYS_COMPLETE))
		fail("the reader returns %d, but the status is %d\n", result, said.status);
	if (gone + done != said.to)
		fail("%llu bytes are there instead of %llu\n", (unsigned long long) (gone + done), (unsigned long long) said.to);
	const uint64_t bit = 8 * (said.gone + z->at) + z->used;
	if (bit != said.bit && (z->state != DONE || bit != (said.bit + 7) / 8 * 8))
		fail("the next bit is %llu instead of %llu\n", (unsigned long long) bit, (unsigned long long) said.bit);
	if (result == ZLIB_END && said.size - zlib_left(z) != (said.bit + 7) / 8)
		fail("%zu bytes are left\n", zlib_left(z));
	const uint64_t source = said.copied ? said.source : 0;
	if ((uint64_t) any_place >= gone && (uint64_t) any_place < said.to && source >= gone &&
		buffer[any_place - gone] != (said.copied ? buffer[source - gone] : said.source))
		fail("byte %d of the output is wrong\n", any_place);
	if ((uint64_t) any_byte >= said.gone && (uint64_t) any_byte < said.gone + z->end && in[any_byte - said.gone] != said.byte)
		fail("byte %d of the data is wrong\n", any_byte);
}

/* Read the stream in pieces, and write it in pieces. The buffer only keeps as much as it has to. */
static void
read_all(const uint8_t *data, uint32_t size)
{
	uint8_t *const all = malloc(MOST_OUTPUT), *buffer = NULL;
	ZlibReader *const z = zlib_new();
	size_t done = 0, total = 0;
	int result = ZLIB_MORE;
	const unsigned pieces = 1 + some(4) * some(100), stops = some(3);
	zlib_says_restart();
	memset(said_lengths, 0, sizeof(said_lengths));
	any_byte = size ? some(size) : 0;
	for (uint32_t at = 0; result == ZLIB_MORE && at <= size;) {
		uint32_t n = pieces == 1 ? size : some(3) ? some(2 * pieces) : some(1000);
		if (n > size - at)
			n = size - at;
		uint8_t *const part = malloc(n + 1);
		memcpy(part, data + at, n);
		do {
			const size_t room = stops == 0 ? MOST_OUTPUT - total : 1 + some(stops == 1 ? 30 : 100000), kept = total < ZLIB_HISTORY ? total : ZLIB_HISTORY;
			const size_t stop = kept + (room < MOST_OUTPUT - total ? room : MOST_OUTPUT - total);
			free(buffer);
			buffer = malloc(stop + ZLIB_SLACK);
			memcpy(buffer, all + total - kept, kept);
			done = kept;
			result = zlib_read(z, part, n, buffer, &done, stop);
			compare(z, result, INPUT(z, part), buffer, done, total - kept);
			if (total + done - kept > MOST_OUTPUT)
				exit(3);
			memcpy(all + total, buffer + kept, done - kept);
			total += done - kept;
		} while (result == ZLIB_FULL);
		free(part);
		at += n;
		if (at == size && n == 0)
			break;
	}
	if (result == ZLIB_END) {
		printf("= %llu ", (unsigned long long) (said.bit + 7) / 8);
		for (size_t i = 0; i < total; i++)
			printf("%02x", all[i]);
		putchar('\n');
	} else
		puts("=");
	zlib_free(z);
	free(buffer);
	free(all);
}

int
main(int argc, char **argv)
{
	for (int i = 1; i < argc; i++) {
		static uint8_t file[1 << 20];
		FILE *const f = fopen(argv[i], "rb");
		if (!f)
			return 2;
		const size_t size = fread(file, 1, sizeof(file), f);
		fclose(f);
		if (size < 4)
			return 2;
		uint8_t *const data = malloc(size - 4 + 1);
		uint32_t place;
		memcpy(&place, file, 4);
		memcpy(data, file + 4, size - 4);
		any_place = place;
		any_byte = 0;
		seed = 88172645463325252 + 7919 * place + size;
		follow(data, size - 4);
		read_all(data, size - 4);
		puts("");
		free(data);
	}
	return failures > 0;
}
