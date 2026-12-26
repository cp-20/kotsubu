/* Run the second program of vp8/modes.c alongside the reader. Print what
 * ShowVp8Modes.lean gives for the same inputs, including the edges and the
 * position in the first partition after each row. */
#include <stdio.h>
#include <stdlib.h>
#include "check.h"
static int any_block, any_place, any_chance, any_probability;
static int any_column, any_part, any_mode_square, any_vp8_step, any_vp8_limit;
#define VP8_SAYS
#define VP8_MODES_SAYS
#define __CPROVER_assert(ok, what) ((ok) ? (void) 0 : fail("%s\n", what))
#include "vp8/decoder.c"

/* Include the first read after the valid ones. Print the full word so a
 * different marker or a lost bit behind the first byte is visible. */
static void
decisions(uint32_t size)
{
	uint8_t data[32];
	for (uint32_t i = 0; i < size; i++)
		data[i] = 37 * i + 3 * size;
	Bools b = start_bools(data, 0, size);
	said_source.data = data;
	said_source.end = size;
	said_bools.at = 0;
	said_bools.value = 1ull << 63;
	said_bools.range = 255;
	said_bools.missing = size == 0;
	said_word.kind = VP8_TAKEN;
	for (uint32_t i = 0; i < 32 * size + 16; i++) {
		const int p = i % 2 ? 128 : (73 * i + 19 * size) % 256;
		const int bit = next_bool(&b, p);
		if (vp8_take_word(VP8_DECISION, p) != bit || !VP8_WORD_NEXT(&b) || said_bools.missing != b.missing)
			fail("a different decision or word\n");
		printf("%s%d %d %u %u %llu", i ? " " : "", bit, b.missing, b.at, b.range, (unsigned long long) b.value);
		if (b.missing)
			break;
	}
	putchar('\n');
}

static void
coder(const Bools *b)
{
	/* The low 1 belongs to the word, not to the value. After the very
	 * last normalization it may already be in the high byte. */
	const unsigned bit = 8 * (b->at - 10) + ZEROS_BEHIND(b->value) - 55;
	printf(" %u %u %u", bit, b->range, (unsigned) ((b->value & (b->value - 1)) >> 56));
	if (!VP8_WORD_NEXT(b) || b->missing || said_bools.missing)
		fail("the first partition had enough bits\n");
}

static void
follow(const uint8_t *input, size_t count)
{
	const uint8_t *const data = input + 8;
	const size_t size = count - 8;
	const int w = little16(input), h = little16(input + 2), keep = little16(input + 4), choice = little16(input + 6);
	any_vp8_limit = any_vp8_step = any_mode_square = choice;
	any_column = w ? choice % ((w + 15) / 16) : 0;
	any_part = choice % 8;
	any_chance = VP8_CHANCE(choice / 264 % 4, choice / 33 % 8, choice / 11 % 3, choice % 11);
	said_file.data = data;
	said_file.size = size;
	said_file.width = w;
	said_file.height = h;
	said_file.kept = keep;

	Vp8Reader d;
	const int status = vp8_open(&d, data, size, w, h, keep);
	printf("%d", status);
	if (status) {
		putchar('\n');
		return;
	}
	if (d.modes.data != data || d.size != size || !VP8_ALL_CHANCES(d.chances) || !VP8_STEPS(&d) ||
		VP8_FILTER_ENTRY(&d).level != said_filter.selected || !VP8_SAVED(&d) || (d.tables != NULL) != (said_memory.tables == KINDS))
		fail("the program and the reader left different settings\n");
	if (any_part > d.last_part && !d.parts[any_part].missing)
		fail("an unused partition must start empty\n");
	printf(" %d %d %d %d %d %d %d %d %u %u 10 %u %d %zu %d", w, d.h, d.across, d.down, d.kept, d.room,
		d.rows.stride, d.rows.color_stride, d.rows.u, d.rows.v, d.modes.end, d.last_part, d.bytes, said_memory.tables);
	for (int i = 0; i < 8; i++) {
		const Bools b = d.parts[i];
		if (!VP8_STARTED(b, data, said_parts.first[i], said_parts.stop[i]))
			fail("a different start of a token partition\n");
		printf(" %u %u %d", b.at, b.end, b.missing);
	}
	printf(" %d", d.has_map);
	if (d.has_map)
		for (int i = 0; i < 3; i++)
			printf(" %d", d.segment_chances[i]);
	printf(" %d %d %d", d.has_skips, d.skip_chance, d.simple);
	for (int i = 0; i < 4; i++)
		for (int j = 0; j < 2; j++) {
			const Smoothing a = d.smoothing[i][j];
			printf(" %d %d %d %d %d", wasm_u8x16_extract_lane(a.outer, 0), wasm_u8x16_extract_lane(a.inner, 0),
				wasm_u8x16_extract_lane(a.interior, 0), wasm_u8x16_extract_lane(a.rough, 0), a.level);
		}
	for (int i = 0; i < 4; i++)
		for (int k = 0; k < KINDS; k++)
			printf(" %d %d", d.steps[i][k][0], d.steps[i][k][1]);
	for (int i = 0; i < KINDS * 8 * 3 * 11; i++)
		printf(" %d", d.chances[i / 264][i / 33 % 8][i / 11 % 3][i % 11]);
	coder(&d.modes);
	for (d.next = 0; d.next < d.down; d.next++) {
		/* The levels reuse said_bools and leave information in the same neighbours. */
		memset(&said_bools, 0, sizeof(said_bools));
		vp8_says_mode_row(&d);
		read_modes(&d);
		if (said_row.y != d.next + 1 || !VP8_SAVED(&d) || !VP8_ROW_RESULT(d.above[any_column].next) ||
			memcmp(said_row.top, d.above[any_column].modes, 4))
			fail("a different column of modes\n");
		for (int x = 0; x < d.across; x++) {
			if (d.above[x].full != (uint64_t) d.next * (x + 1))
				fail("modes changed the level contexts\n");
			d.above[x].full += x + 1;
			const Modes m = d.above[x].next;
			printf(" %d %d %d %d", m.segment, m.skipped, m.brightness, m.color);
			if (m.brightness == MODE_SMALL)
				for (int i = 0; i < 16; i++)
					printf(" %d", m.small[i]);
		}
		for (int x = 0; x < d.across; x++)
			for (int i = 0; i < 4; i++)
				printf(" %d", d.above[x].modes[i]);
		coder(&d.modes);
	}
	putchar('\n');
	vp8_close(&d);
}

int
main(int count, char **names)
{
	if (count == 2 && !strcmp(names[1], "--decisions")) {
		for (int size = 0; size <= 32; size++)
			decisions(size);
		return failures > 0;
	}
	for (int i = 1; i < count; i++) {
		FILE *const f = fopen(names[i], "rb");
		static uint8_t file[1 << 20];
		if (!f)
			return 1;
		const size_t size = fread(file, 1, sizeof(file), f);
		fclose(f);
		if (size < 8 || size == sizeof(file))
			return 1;
		follow(file, size);
	}
	return failures > 0;
}
