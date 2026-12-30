/* What says_step() knows after each code of a square, for squares.mjs. A file has two codes as in a
 * JPEG file, the first level of the square before, a level, and the bits of a square. */
#include <stdio.h>
#include <stdlib.h>
#include "check.h"
static int any_level, any_next, any_length, any_steps, any_component, any_codes, any_bits, any_value, any_typical;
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

/* Try both sides of every boundary between vectors, with restart and stuffed bytes in front. */
static void
check_markers(void)
{
	for (size_t i = 0; i <= 132; i++) {
		uint8_t bytes[136] = { 0 };
		if (i >= 2) {
			bytes[i - 2] = 0xff;
			bytes[i - 1] = i % 2 ? 0xd3 : 0;
		}
		bytes[i] = bytes[i + 2] = 0xff;
		bytes[i + 1] = 0xdb;
		bytes[i + 3] = 0xd9;
		if (skip_scan(bytes, 0, sizeof(bytes)) != i)
			fail("missed the table at byte %zu\n", i);
	}
}

/* Alternate scan headers and tables. Every other table is followed by an
 * empty comment. Test the saved ends and the fallback beyond the last slot. */
static void
check_saved_ends(void)
{
	enum { count = MOST_SCANS + 2 };
	static uint8_t file[4 + 160 * count];
	const uint8_t scan[] = { 0xff, 0xda, 0, 8, 1, 1, 0, 0, 0, 0 };
	const uint8_t comment[] = { 0xff, 0xff, 0xfe, 0, 2 };
	size_t start[count], end[count], pos = 2;
	file[0] = 0xff;
	file[1] = 0xd8;
	for (int i = 0; i < count; i++) {
		memcpy(file + pos, scan, sizeof(scan));
		pos += sizeof(scan);
		start[i] = pos;
		memset(file + pos, 0x42, i % 65);
		pos += i % 65;
		const uint8_t before[] = { 0xff, 0, 0xff, 0xd0 + i % 8, 0xff };
		memcpy(file + pos, before, sizeof(before));
		pos += sizeof(before);
		end[i] = pos;
		const uint8_t table[] = { 0xff, 0xdb, 0, 67, 0 };
		memcpy(file + pos, table, sizeof(table));
		pos += sizeof(table);
		memset(file + pos, i + 1, 64);
		pos += 64;
		if (i & 1) {
			memcpy(file + pos, comment, sizeof(comment));
			pos += sizeof(comment);
		}
	}
	file[pos++] = 0xff;
	file[pos++] = 0xd9;
	const Image img = { .src = file, .len = pos };
	Planned plan[MOST_SCANS];
	JpegReader r = { .buffered = 1, .skipping = 1 };
	if (look_ahead(&r, plan, file, 2, pos) != MOST_SCANS + 1)
		fail("wrong number of saved scans\n");
	any_component = any_steps = 0;
	any_level = 63;
	jpeg_says_file();
	for (int i = 0; i < count; i++) {
		r.scans = i + 1;
		if (i < MOST_SCANS && r.ends_at[i] != end[i])
			fail("wrong end saved for scan %d\n", i);
		for (int saved = i < MOST_SCANS; saved >= 0; saved--) {
			if (!saved && i < MOST_SCANS)
				r.ends_at[i] = 0;
			r.pos = start[i];
			if (read_one_of_scans(&r, &img) || r.pos != end[i])
				fail("wrong marker after scan %d, saved %d\n", i, saved);
			if (read_segment(&r, &img) || r.pos != end[i] + 69 || r.quant[0][63] != i + 1 || said_dqt.wrong || !QUANT_SAID(&r))
				fail("wrong table after scan %d, saved %d\n", i, saved);
			if ((i & 1) && (read_segment(&r, &img) || r.quant[0][63] != i + 1 || said_dqt.wrong || !QUANT_SAID(&r)))
				fail("empty comment changed the table after scan %d\n", i);
			const int last = i + 1 == count;
			const size_t at = last ? pos - 2 : start[i + 1] - sizeof(scan);
			if (r.pos != at || read_segment(&r, &img) != (last ? PICTURE_ENDS : SCAN_STARTS) || r.pos != at)
				fail("wrong marker after the table of scan %d\n", i);
		}
	}
}

/* Start at a segment with a fill byte. A scan has its header only. */
static void
check_segment(JpegReader *r, int marker, const uint8_t *data, int n)
{
	uint8_t file[7 + 65 + 65 + 129] = { 0xff, 0xd8, 0xff, 0xff, marker, (n + 2) >> 8, n + 2 };
	if ((size_t) n > sizeof(file) - 7)
		fail("the test segment is too long\n");
	memcpy(file + 7, data, n);
	const Image img = { .src = file, .len = 7 + n };
	r->pos = 2;
	const int status = read_segment(r, &img);
	if (marker == 0xda) {
		if (status != SCAN_STARTS || r->pos != 3 || segment_size(r, &img) != n ||
			scan_kind(r, r->scan, file + 7, n) || start_scan(r, file + 7, n))
			fail("cannot start scan %u\n", r->scans);
	} else if (status || r->pos != img.len)
		fail("cannot read marker %x\n", marker);
	if (said_dqt.wrong || !QUANT_SAID(r))
		fail("wrong steps or bits at scan %u, component %d, level %d\n", r->scans, any_component, any_level);
}

/* The first two components use table 3 at different times. Give the table back its old
 * values for the later scans of the first component. Check every wave in memory. */
static void
check_steps(void)
{
	const uint8_t frame[] = { 12, 0, 8, 0, 8, 3, 31, 0x11, 3, 7, 0x11, 3, 241, 0x11, 0 };
	const uint8_t first[] = { 1, 31, 0, 0, 0, 2 }, others[] = { 2, 7, 0, 241, 0, 0, 0, 0 };
	const uint8_t more[] = { 1, 31, 0, 1, 63, 3 }, dc[] = { 1, 31, 0, 0, 0, 0x21 }, ac[] = { 1, 31, 0, 1, 63, 0x32 };
	uint8_t tables[65 + 65 + 129] = { [65] = 3, [130] = 0x13 }, later[65] = { 3 };
	for (int i = 0; i < 64; i++) {
		tables[1 + i] = i + 1;
		tables[66 + i] = 2;
		tables[131 + 2 * i] = 0x80;
		tables[132 + 2 * i] = i;
		later[1 + i] = 192 - i;
	}
	Codes codes[MOST_CODES] = { 0 };
	add_typical_codes(codes);
	for (any_component = 0; any_component < 3; any_component++)
		for (int wave = 0; wave < 64; wave++) {
			any_steps = any_component < 2 ? 3 : 0;
			any_level = jpeg_waves[wave];
			Scan scan = { 0 };
			JpegReader r = { .scan = &scan, .codes = codes };
			jpeg_says_file();
			check_segment(&r, 0xdb, tables, sizeof(tables));
			check_segment(&r, 0xc2, frame, sizeof(frame));
			check_segment(&r, 0xda, first, sizeof(first));
			check_segment(&r, 0xdb, later, sizeof(later));
			check_segment(&r, 0xda, others, sizeof(others));
			check_segment(&r, 0xdb, tables, sizeof(tables));
			check_segment(&r, 0xda, more, sizeof(more));
			check_segment(&r, 0xda, dc, sizeof(dc));
			check_segment(&r, 0xda, ac, sizeof(ac));
			const int step = any_component == 0 ? 0x8000 + any_level : any_component == 1 ? 192 - any_level : 1 + any_level;
			const int low = any_component == 0 ? (wave ? 2 : 1) : (wave ? -1 : 0);
			const Component *const c = &r.component[any_component];
			if ((uint16_t) c->quant[8 * (wave % 8) + wave / 8] != step || c->precision[any_level] != low || said_dqt.kept != step || said_dqt.low != low)
				fail("wrong step or bits for component %d, wave %d\n", any_component, wave);
		}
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
	check_markers();
	check_saved_ends();
	check_steps();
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
