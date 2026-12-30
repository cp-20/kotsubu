/* What a JPEG file says about its codes, and about the steps and the levels of its components, for the proofs of
 * ../../jpeg-reader.c.
 *
 * A component gets its steps from the last table with its number in front of its first scan. Each scan
 * says which levels it has, and how many of their bits are still missing. A table with codes says how many
 * there are with each number of bits, and their values. The program here follows any table, any level and
 * any component, and any length and any value of the codes. ../Spec/JpegTables.lean and
 * ../Spec/JpegTablesCodes.lean prove that these are the numbers of the definition. The compiler doesn't see
 * that, and nothing else changes these variables. */
#pragma once
#include <stdint.h>
#include "../../contracts.h"

/* Any of the four tables with steps, any level in the order of the file, and any component of the frame */
anything(any_steps);
anything(any_component);
#ifndef THE_WAVE
/* jpeg-squares.h declares it, too. A second time would change the program of proofs that have nothing to do with this. */
anything(any_level);
#endif

static struct {
	uint32_t at;                 /* the next table of the segment */
	int known, step;             /* Was there a table any_steps, and its number for this level */
	int begun, kept;             /* Had the component a scan, and what its step was then */
	int first, low;              /* the missing bits of its first level and of this one, or -1 for all */
	int wrong;                   /* The file breaks a rule. */
} said_dqt;

#define ANY_OF_TABLES (any_steps >= 0 && any_steps < 4 && any_level >= 0 && any_level < 64)
/* This is true unless the file breaks a rule. */
#define QUANT_KNOWN(...) (said_dqt.wrong || !ANY_OF_TABLES || (__VA_ARGS__))
#define QUANT_WRONG(was) (!was(said_dqt.wrong) || said_dqt.wrong)
/* The reader has the same table, */
#define QUANT_TABLES(r) QUANT_KNOWN(said_dqt.known == ((r)->quant_known >> (any_steps & 3) & 1) && \
	(!said_dqt.known || (r)->quant[any_steps & 3][any_level & 63] == said_dqt.step))
/* place() of the level. The reader has the steps of a component as int16_t, and steps above 32767 are negative there. */
#define STEP_PLACE ((zigzag[any_level & 63] & 7) << 3 | zigzag[any_level & 63] >> 3)
/* and the component has the same step and as many bits. One that isn't in the frame has nothing. */
#define COMPONENT_SAID(r) (any_component < 0 || any_component > 3 || QUANT_KNOWN(any_component >= (r)->components ? \
	!said_dqt.begun && !(r)->component[any_component & 3].seen : SAME_COMPONENT(&(r)->component[any_component & 3])))
#define SAME_COMPONENT(c) (said_dqt.begun == ((c)->seen != 0) && (!said_dqt.begun || ((c)->table & 3) != any_steps || (uint16_t) (c)->quant[STEP_PLACE] == said_dqt.kept) && \
	(c)->precision[0] == said_dqt.first && (c)->precision[any_level & 63] == said_dqt.low)
#define QUANT_SAID(r) (QUANT_TABLES(r) && COMPONENT_SAID(r))
/* What the reader has for jpeg_says_again() */
#define QUANT_NOW(r) (r)->quant_known >> (any_steps & 3) & 1, (r)->quant[any_steps & 3][any_level & 63]
/* A segment with tables doesn't change what is known about the component. */
#define ONLY_TABLES(was) (said_dqt.begun == was(said_dqt.begun) && said_dqt.kept == was(said_dqt.kept) && \
	said_dqt.first == was(said_dqt.first) && said_dqt.low == was(said_dqt.low))
/* The data in a TIFF file goes on with the tables of the reader, and these are right. */
#define jpeg_says_shared(r) do { \
	__CPROVER_assert(QUANT_TABLES(r), "the data gets the steps of the file"); \
	__CPROVER_assert(DHT_SAID((r)->codes), "the data gets the codes of the file"); \
} while (0)

/* DQT: a segment begins. */
static void
jpeg_says_tables(void)
{
	said_dqt.at = 0;
}

/* The next table of the segment, which has n bytes */
static void
jpeg_says_table(const uint8_t *data, uint32_t n)
{
	if (said_dqt.wrong)
		return;
	__CPROVER_assert(said_dqt.at < n, "there is another table");
	const uint32_t size = data[said_dqt.at] >> 4, number = data[said_dqt.at] & 15;
	const uint32_t from = said_dqt.at + 1, left = n - from;
	if (size > 1 || number > 3 || left < (size ? 128 : 64)) {
		said_dqt.wrong = 1;
		return;
	}
	if (number == (uint32_t) any_steps && (uint32_t) any_level < 64) {
		said_dqt.known = 1;
		said_dqt.step = size ? data[from + 2 * (uint32_t) any_level] * 256 + data[from + 2 * (uint32_t) any_level + 1] : data[from + (uint32_t) any_level];
	}
	said_dqt.at = from + (size ? 128 : 64);
}

/* The frame begins. None of its components had a scan. */
static void
jpeg_says_frame(void)
{
	said_dqt.begun = 0;
	said_dqt.first = said_dqt.low = -1;
}

/* A scan with these levels has the component. table: the number of its steps. high: how many bits were missing, or 0 for all */
static void
jpeg_says_component(int component, int table, int first, int last, int high, int low)
{
	if (said_dqt.wrong || component != any_component)
		return;
	if (table == any_steps) {
		if (!said_dqt.known || (said_dqt.begun && said_dqt.kept != said_dqt.step)) {
			said_dqt.wrong = 1;
			return;
		}
		said_dqt.kept = said_dqt.step;
	}
	said_dqt.begun = 1;
	if (first && said_dqt.first < 0) {
		said_dqt.wrong = 1;
		return;
	}
	if (first <= any_level && any_level <= last) {
		if (said_dqt.low != (high ? high : -1)) {
			said_dqt.wrong = 1;
			return;
		}
		said_dqt.low = low;
	}
	if (!first)
		said_dqt.first = low;
}

/* The reader refuses a scan with this component because of this table or level, or of any if it's -1. The
 * program has found the same, if it follows them. So it does for some table and level if a valid file is refused. */
static void
jpeg_says_refused(int component, int table, int level)
{
	__CPROVER_assert(said_dqt.wrong || !ANY_OF_TABLES || component != any_component || (table >= 0 && table != any_steps) ||
		(level >= 0 && level != any_level), "the file breaks a rule");
	said_dqt.wrong = 1;
}

/* ---- DHT ---- */

/* Any table with codes as in `codes` of the reader (four for first levels, then four for others), any number of bits, and any of its values */
anything(any_codes);
anything(any_bits);
anything(any_value);
/* Any byte of the typical codes */
anything(any_typical);

/* The codes of T.81, K.3.3, as they would be in a segment. */
static const uint8_t jpeg_typical[416] = {
	0x00, 0, 1, 5, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0,
	0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b,
	0x10, 0, 2, 1, 3, 3, 2, 4, 3, 5, 5, 4, 4, 0, 0, 1, 125,
	0x01, 0x02, 0x03, 0x00, 0x04, 0x11, 0x05, 0x12, 0x21, 0x31, 0x41, 0x06, 0x13, 0x51, 0x61, 0x07, 0x22, 0x71,
	0x14, 0x32, 0x81, 0x91, 0xa1, 0x08, 0x23, 0x42, 0xb1, 0xc1, 0x15, 0x52, 0xd1, 0xf0, 0x24, 0x33, 0x62, 0x72,
	0x82, 0x09, 0x0a, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x34, 0x35, 0x36, 0x37,
	0x38, 0x39, 0x3a, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59,
	0x5a, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a, 0x83,
	0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9a, 0xa2, 0xa3,
	0xa4, 0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba, 0xc2, 0xc3,
	0xc4, 0xc5, 0xc6, 0xc7, 0xc8, 0xc9, 0xca, 0xd2, 0xd3, 0xd4, 0xd5, 0xd6, 0xd7, 0xd8, 0xd9, 0xda, 0xe1, 0xe2,
	0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9, 0xfa,
	0x01, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0,
	0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b,
	0x11, 0, 2, 1, 2, 4, 4, 3, 4, 7, 5, 4, 4, 0, 1, 2, 119,
	0x00, 0x01, 0x02, 0x03, 0x11, 0x04, 0x05, 0x21, 0x31, 0x06, 0x12, 0x41, 0x51, 0x07, 0x61, 0x71, 0x13, 0x22,
	0x32, 0x81, 0x08, 0x14, 0x42, 0x91, 0xa1, 0xb1, 0xc1, 0x09, 0x23, 0x33, 0x52, 0xf0, 0x15, 0x62, 0x72, 0xd1,
	0x0a, 0x16, 0x24, 0x34, 0xe1, 0x25, 0xf1, 0x17, 0x18, 0x19, 0x1a, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x35, 0x36,
	0x37, 0x38, 0x39, 0x3a, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58,
	0x59, 0x5a, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a,
	0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9a,
	0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba,
	0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7, 0xc8, 0xc9, 0xca, 0xd2, 0xd3, 0xd4, 0xd5, 0xd6, 0xd7, 0xd8, 0xd9, 0xda,
	0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9, 0xfa,
};

enum { CODES_NONE, CODES_READ, CODES_TYPICAL };
static struct {
	uint32_t at;                 /* the next table of the segment */
	int known;                   /* Does the file have the table, or does the reader take a typical one? */
	int count, all, value;       /* its codes with any_bits bits, all of them, and value any_value, if there are more */
	int wrong;                   /* The file breaks a rule. */
} said_dht;

#define ANY_OF_CODES (any_codes >= 0 && any_codes < 8 && any_bits >= 1 && any_bits <= 16 && any_value >= 0 && any_value < 256)
#define DHT_KNOWN(...) (said_dht.wrong || !ANY_OF_CODES || (__VA_ARGS__))
#define DHT_WRONG(was) (!was(said_dht.wrong) || said_dht.wrong)
/* A table in the file has its counts at the same places as Codes. */
typedef struct {
	uint8_t counts[17];
} Counts;
/* A value above 15 of the last table, if it had one, and whether the reader has refused it because of its counts */
static int said_large, said_refused;
/* All codes of that table, how many have any_bits bits, and value any_value. These are what the file has there. That is a fact with a name (see
 * contracts.h), so the proof of a function that only passes it on doesn't have to look into the file, which would take far too much memory. */
static int said_sum, said_count, said_value;
#ifdef CLOSED_TABLES
static _Bool file_says;
#endif
#define SUM_OF_COUNTS(data) ((data)[1] + (data)[2] + (data)[3] + (data)[4] + (data)[5] + (data)[6] + (data)[7] + (data)[8] + \
	(data)[9] + (data)[10] + (data)[11] + (data)[12] + (data)[13] + (data)[14] + (data)[15] + (data)[16])
#define TABLE_READ(data, n) CLOSED(file_says, IN_FILE(data, n))
#define IN_FILE(data, n) (said_sum == SUM_OF_COUNTS(data) && (any_bits < 1 || any_bits > 16 || said_count == (data)[any_bits]) && \
	(any_value < 0 || any_value >= said_sum || said_sum > (n) - 17 || said_value == (data)[17 + any_value]))
/* A table of the reader has the same. The counts stand there as in Codes. */
#define TABLE_SAID said_large, said_refused, said_sum, said_count, said_value ALSO(file_says)
#define TABLE_IS(c) ((c)->known && (any_bits < 1 || any_bits > 16 || (c)->counts[any_bits & 31] == said_count) && \
	(any_value < 0 || any_value >= said_sum || (c)->symbols[any_value & 255] == said_value))
/* Its first byte says which table this is, and there is room for the counts. */
#define TABLE_BEGINS(data, n) ((n) >= 17 && (data)[0] <= 0x1f && ((data)[0] & 15) <= 3)
#define TABLE_PLACE(head) (((head) >> 4 & 1) * 4 + ((head) & 3))
#define DHT_SAID(codes) DHT_KNOWN(SAME_DHT(&(codes)[any_codes & 7]))
/* The reader has the same table. */
#define SAME_DHT(c) (said_dht.known ? (c)->known && (c)->counts[any_bits <= 16 ? any_bits & 31 : 0] == said_dht.count && \
	(any_value >= said_dht.all || (c)->symbols[any_value & 255] == said_dht.value) : !(c)->known)

/* DHT: a segment begins. */
static void
jpeg_says_segment_codes(void)
{
	said_dht.at = 0;
}

/* The next table of the segment, which has n bytes, or a typical one, which isn't in the file */
static void
jpeg_says_codes(const uint8_t *data, uint32_t n, int typical)
{
	if (said_dht.wrong)
		return;
	__CPROVER_assert(said_dht.at < n, "there is another table");
	const uint32_t head = data[said_dht.at], from = said_dht.at + 1, left = n - from;
	if (head / 16 > 1 || head % 16 > 3 || left < 16) {
		said_dht.wrong = 1;
		return;
	}
	const uint32_t all = data[from] + data[from + 1] + data[from + 2] + data[from + 3] + data[from + 4] + data[from + 5] + data[from + 6] + data[from + 7] +
		data[from + 8] + data[from + 9] + data[from + 10] + data[from + 11] + data[from + 12] + data[from + 13] + data[from + 14] + data[from + 15];
	if (all > 256 || left - 16 < all) {
		said_dht.wrong = 1;
		return;
	}
	if (head / 16 * 4 + head % 16 == (uint32_t) any_codes && (uint32_t) any_bits - 1 < 16) {
		said_dht.known = typical ? CODES_TYPICAL : CODES_READ;
		said_dht.count = data[from + (uint32_t) any_bits - 1];
		said_dht.all = all;
		if ((uint32_t) any_value < all)
			said_dht.value = data[from + 16 + (uint32_t) any_value];
	}
	said_dht.at = from + 16 + all;
}

/* A sequential file can leave out these ones. The reader takes them in front of the first scan if the file has no others. data: jpeg_typical */
static void
jpeg_says_typical(const uint8_t *data)
{
	if (said_dht.known)
		return;
	__CPROVER_assert(data[(uint32_t) any_typical % sizeof(jpeg_typical)] == jpeg_typical[(uint32_t) any_typical % sizeof(jpeg_typical)], "these are the same bytes");
	said_dht.at = 0;
	jpeg_says_codes(data, sizeof(jpeg_typical), 1);
	jpeg_says_codes(data, sizeof(jpeg_typical), 1);
	jpeg_says_codes(data, sizeof(jpeg_typical), 1);
	jpeg_says_codes(data, sizeof(jpeg_typical), 1);
}

/* What the fact with that name says */
static void
jpeg_says_table_read(const uint8_t *data, int n)
PROMISE(needs(n >= 17 && n < 1 << 16 && object(data, n) && TABLE_READ(data, n)) writes() gives(IN_FILE(data, n)))
{
	(void) data, (void) n;
}

/* The reader begins with the table that stands here. */
static void
jpeg_says_reads(const uint8_t *data, int n)
{
	said_sum = SUM_OF_COUNTS(data);
	said_count = any_bits >= 1 && any_bits <= 16 ? data[any_bits] : 0;
	said_value = any_value >= 0 && any_value < said_sum && said_sum <= n - 17 ? data[17 + any_value] : 0;
	said_refused = 0;
}

/* It refuses the table that stands here, because the counts break the rule for codes: valid_counts in
 * ../Spec/JpegTablesCodes.lean says that no valid table does. */
#define jpeg_says_bad_codes(data) do { \
	__CPROVER_assert(!VALID_COUNTS((const Counts *) (data)), "the table breaks a rule"); \
	jpeg_says_refuses(); \
} while (0)
static void
jpeg_says_refuses(void)
{
	said_refused = 1;
}

/* It refuses the segment. If the program knows no reason, that was it. */
static void
jpeg_says_refused_codes(void)
{
	__CPROVER_assert(said_dht.wrong || said_refused, "the segment breaks a rule");
	said_dht.wrong = 1;
}

/* The reader has looked at the table that stands at `at` in the segment. size: how long it is, or 0 if it was refused. So the program knows the
 * same table, or that there is none. */
static void
jpeg_says_codes_read(const uint8_t *data, int at, int n, int size)
PROMISE(
	needs(n >= 0 && n < 1 << 16 && object(data, n) && at >= 0 && at < n && size >= 0 && size <= n - at)
	needs(said_dht.wrong || said_dht.at == (uint32_t) at)
	needs(!TABLE_BEGINS(data + at, n - at) || TABLE_READ(data + at, n - at))
	needs(size ? TABLE_BEGINS(data + at, n - at) && size == 17 + said_sum && said_sum <= 256 :
		!TABLE_BEGINS(data + at, n - at) || said_refused || said_sum > n - at - 17 || said_sum > 256)
	writes(said_dht)
	gives(DHT_WRONG(before) && (said_dht.wrong || (size && said_dht.at == (uint32_t) (at + size))))
	gives(said_dht.wrong || !ANY_OF_CODES || (any_codes == TABLE_PLACE(data[at]) ?
		said_dht.known == CODES_READ && said_dht.count == said_count && said_dht.all == said_sum && (any_value >= said_sum || said_dht.value == said_value) :
		said_dht.known == before(said_dht.known) && said_dht.count == before(said_dht.count) && said_dht.all == before(said_dht.all) && said_dht.value == before(said_dht.value)))
)
{
	(void) at;
	jpeg_says_codes(data, n, 0);
	if (!size)
		jpeg_says_refused_codes();
}

/* The same for a typical table */
#define jpeg_says_typical_read(data, n, size) do { \
	jpeg_says_table_read(data, n); \
	if (!(size)) \
		jpeg_says_refused_codes(); \
} while (0)

static void
jpeg_says_large(int i)
{
	said_large = i;
}

/* What the reader has of both kinds of tables is what the file says. */
#define FILE_SAID(r) (QUANT_SAID(r) && DHT_SAID((r)->codes))
#define FILE_WRONG(was) (QUANT_WRONG(was) && DHT_WRONG(was))
#define TABLES_SAY said_dqt, said_dht, TABLE_SAID

/* A file begins, */
static void
jpeg_says_file(void)
{
	said_dqt.at = 0;
	said_dqt.known = said_dqt.step = said_dqt.begun = said_dqt.kept = said_dqt.wrong = 0;
	said_dqt.first = said_dqt.low = -1;
	said_dht.at = 0;
	said_dht.known = said_dht.count = said_dht.all = said_dht.value = said_dht.wrong = 0;
}

/* or it goes on with the tables of another one, which had no picture. known, step: of the table and the level that the program follows */
static void
jpeg_says_again(int known, int step)
{
	jpeg_says_file();
	said_dqt.known = known;
	said_dqt.step = step;
}

/* The same for the table with codes that the program follows */
#define jpeg_says_again_codes(r) jpeg_says_same_codes((r)->codes[any_codes & 7].known != 0, (r)->codes[any_codes & 7].counts[any_bits <= 16 ? any_bits & 31 : 0], \
	SUM_OF_COUNTS((r)->codes[any_codes & 7].counts), (r)->codes[any_codes & 7].symbols[any_value & 255])
static void
jpeg_says_same_codes(int known, int count, int all, int value)
{
	said_dht.at = 0;
	said_dht.wrong = 0;
	said_dht.known = known;
	said_dht.count = count;
	said_dht.all = all;
	said_dht.value = value;
}

/* For Lean */
static int
jpeg_says_typical_byte(int i)
{
	return jpeg_typical[i];
}
