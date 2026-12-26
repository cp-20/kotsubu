/* Exercise the functions proved with NumberWatch, including their observer,
 * against the values of number in Spec/WriterCodes.lean. All four writers
 * have private types, so writers.mjs compiles one at a time. */
#include <inttypes.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#define WRITER_SAYS
#if FAMILY == 1
#include "../../deflate-blocks.c"
#elif FAMILY == 2
#include "../../alpha-mask.c"
#elif FAMILY == 3
#include "../../jpeg-writer.c"
#elif FAMILY == 4
#include "../../vp8l-writer.c"
#endif

/* These are otherwise safe inputs to the loops. A memory check alone
 * cannot tell a missing literal or the wrong starting code. */
static int
reject_bad_inputs(void)
{
#if FAMILY == 1
	Sequence list[2] = { { .literals = 2, .distance = 29 }, { .literals = 1 } };
	Block b = { .list = list, .literal_count = 1 };
	RunRecord runs;
	if (block_runs(&b, &runs))
		return 0;                 /* count = run = 0, one omitted literal */
	b.run = 1;
	if (!block_runs(&b, &runs))
		return 0;
	b.count = 2;
	b.literal_count = 4;
	if (!block_runs(&b, &runs))
		return 0;
	list[0].distance = 30;
	if (block_runs(&b, &runs))
		return 0;
	list[0].distance = 29;
	list[1].literals = 0;
	if (block_runs(&b, &runs))
		return 0;
	list[1].literals = 2;
	if (block_runs(&b, &runs))
		return 0;
#elif FAMILY == 4
	uint16_t symbols[] = { 0, 1, 2 };
	uint8_t lengths[] = { 1, 2, 2 };
	uint32_t counts[16] = { 0 };
	LengthRecord r;
#define CHECK_TABLE() webp_lengths(symbols, 3, lengths, counts, 7, 19, &r, 2)
	if (CHECK_TABLE())
		return 0;                 /* 0, 00, 01 instead of 0, 10, 11 */
	counts[1] = 1;
	counts[2] = 2;
	if (!CHECK_TABLE())
		return 0;
	symbols[1] = 2;
	if (CHECK_TABLE())
		return 0;
	symbols[1] = 3;
	if (CHECK_TABLE())
		return 0;
	symbols[1] = 1;
	symbols[2] = 19;
	if (CHECK_TABLE())
		return 0;
	symbols[2] = 2;
	lengths[0] = 0;
	if (CHECK_TABLE())
		return 0;
	lengths[0] = 8;
	if (CHECK_TABLE())
		return 0;
	lengths[0] = 2;
	counts[1] = 0;
	counts[2] = 3;
	if (CHECK_TABLE())
		return 0;                 /* right histogram, incomplete code */
#undef CHECK_TABLE
#endif
	return 1;
}

/* Compare the pending bits and the final bytes. The initial value of the
 * unused bits in deflate is deliberately nonzero. JPEG's first output
 * piece holds a chunk of exactly 128 bytes in the worst case. */
static int
stream(int compressed, int words, unsigned count, uint64_t value, unsigned size)
{
	uint8_t data[1024];
	if (words < 1 || words > 400 || count > 7 || size > sizeof(data))
		return 0;
	memset(data, 0x67, sizeof(data));
#if FAMILY == 1
	Bits b = { .packed = data, .bits = 0x51ffabe633243c65ull };
#elif FAMILY == 2
	Writer b = { .out = data, .most = sizeof(data) };
#elif FAMILY == 3
	Output o = { 0 };
	BitWriter b = { .out = &o };
	uint8_t *const end = data + sizeof(data), *p = end;
#else
	Bits b = { .out = data };
#endif
	(void) compressed;
	for (int i = 0; i < words; i++) {
		unsigned n;
		uint64_t x;
		if (scanf("%u%" SCNu64, &n, &x) != 2 || n >= 64 || (x >> n))
			return 0;
#if FAMILY == 1
		if (b.size + 8 > sizeof(data) || n + b.count > 58 || (!compressed && n > 32))
			return 0;
		if (compressed)
			b.size = append_code(data + b.size, n ? CODE(x, n) : 0, &b.bits, &b.count) - data;
		else
			add_bits(&b, x, n);
#elif FAMILY == 2
		if (n > 32)
			return 0;
		append_bits(&b, x, n);
#elif FAMILY == 3
		if (p - data < 8 || n + b.count >= 64)
			return 0;
		p = append_bits(&b, p, x, n);
#else
		if (data + sizeof(data) - b.out < 8 || n + b.used >= 64)
			return 0;
		put(&b, x, n);
		spill(&b);
#endif
	}
#if FAMILY == 1 || FAMILY == 3
	if (b.count != count || (count && b.bits >> (64 - count) != value))
		return 0;
#elif FAMILY == 2
	if ((unsigned) b.count != count || b.bits != value)
		return 0;
#else
	if (b.used != count || b.bits != value)
		return 0;
#endif
#if FAMILY == 1
	if (b.size + 8 > sizeof(data))
		return 0;
	if (b.count)
		add_bits(&b, 0, 8 - b.count);
	if (b.size != size)
		return 0;
#elif FAMILY == 2
	append_bits(&b, 0, 7);
	if (b.size != size)
		return 0;
#elif FAMILY == 3
	size_t room;
	if ((b.bits << count) || !output_room(&o, 272, 272, &room) || !add_bytes(&o, p, end - p) || !end_bits(&b) || o.size != size)
		return 0;
	size_t at = 0;
	for (Piece *part = o.first; part; part = part->next) {
		if (at + part->size > size)
			return 0;
		memcpy(data + at, part->data, part->size);
		at += part->size;
	}
	if (at != size || (words > 300 && o.first == o.last))
		return 0;
	output_clear(&o);
#else
	if ((size_t) (b.out - data) + (b.used != 0) != size)
		return 0;
#endif
	for (unsigned i = 0; i < size; i++) {
		unsigned byte;
		if (scanf("%u", &byte) != 1 || byte != data[i])
			return 0;
	}
	return 1;
}

int
main(void)
{
	if (!reject_bad_inputs()) {
		fprintf(stderr, "invalid input accepted by writer %d\n", FAMILY);
		return 1;
	}
	int size, n;
	unsigned count = 0;
	while (scanf("%d%d", &size, &n) == 2) {
		if (!size && !n)
			break;
#if FAMILY == 4
		if (size == -1) {
			uint8_t bytes[8] = { 0 };
			Bits b = { .out = bytes };
			put(&b, 2, 1);
			put(&b, 0, 7);
			spill(&b);
			fprintf(stderr, "dirty input accepted, first byte %02x\n", bytes[0]);
			return 1;
		}
#elif FAMILY == 2
		if (size == -1) {
			uint8_t byte;
			Writer b = { .out = &byte, .most = 1 };
			append_bits(&b, 0, 8);
			append_bits(&b, 1, 8);
			fprintf(stderr, "accepted two bytes in one byte of room\n");
			return 1;
		}
#endif
		uint16_t ids[1304];
#if FAMILY != 3
		uint8_t widths[1304] = { 0 };
#endif
		uint32_t expected[1304];
#if FAMILY == 3
		Code t = { .symbols = n };
		uint32_t out[256];
#elif FAMILY == 4
		uint32_t totals[16] = { 0 }, out[WIDE_SYMBOLS] = { 0 };
#else
		uint16_t out[288] = { 0 };
#endif
		if (size < 1 || size > (FAMILY == 4 ? 1304 : FAMILY == 3 ? 256 : FAMILY == 2 ? 280 : 288) || n < 0 || n > size) {
			fprintf(stderr, "invalid table of %d symbols in %d entries after %u codes\n", n, size, count);
			return 1;
		}
		for (int i = 0; i < n; i++) {
			unsigned s, width;
			if (scanf("%u%u%u", &s, &width, &expected[i]) != 3 || s >= (unsigned) size || !width || width > (FAMILY == 3 ? 16 : 15)) {
				fprintf(stderr, "invalid symbol %d of %d after %u codes\n", i, n, count);
				return 1;
			}
			ids[i] = s;
#if FAMILY == 3
			t.symbol[i] = s;
			t.count[width]++;
#elif FAMILY == 4
			widths[i] = width;
			totals[width]++;
#else
			widths[s] = width;
#endif
		}
#if FAMILY == 4
		/* Exercise the real producer as well as the valid tables sent
		 * from Lean. Include the zero-weight companion of a wide symbol. */
		if (n >= 2) {
			const int limit = size == 19 ? 7 : 15, room = size == 19 ? 32 : WIDE_SYMBOLS;
			uint32_t weights[WIDE_SYMBOLS], histogram[16];
			uint8_t made[WIDE_SYMBOLS];
			LengthRecord r;
			for (int i = 0; i < n; i++)
				weights[i] = !i && n == 2 ? 0 : 1 + (i * 413u + count) % 997;
			make_lengths(weights, n, room, limit, made, histogram);
			if (!webp_lengths(ids, n, made, histogram, limit, size, &r, limit)) {
				fprintf(stderr, "make_lengths returned an invalid table for %d symbols\n", n);
				return 1;
			}
		}
#endif
		for (int i = 0; i < n || (!i && !n); i++) {
			NumberWatch w;
			writer_input = i;
			writer_symbol = n ? ids[i] : 0;
#if FAMILY == 1
			codes_from(widths, size, out, &w);
#elif FAMILY == 2
			order_codes(widths, size, out, &w);
#elif FAMILY == 3
			number_codes(&t, out, &w);
#else
			if (size == 19)
				make_length_codes(ids, n, widths, totals, out, &w);
			else if (size == 256)
				make_byte_codes(ids, n, widths, totals, out, &w);
			else if (size == 280)
				make_token_codes(ids, n, widths, totals, out, &w);
			else
				make_wide_codes(ids, n, widths, totals, out, &w);
#endif
			if (!n && w.seen)
				return 1;
			if (n && (!w.seen || expected[i] != w.word || out[ids[i]] != w.word)) {
				fprintf(stderr, "symbol %d of %d has %u in Lean, %u in the observer and %u in C\n",
					ids[i], size, expected[i], w.word, (unsigned) out[ids[i]]);
				return 1;
			}
		}
		count += n;
	}
	unsigned streams = 0, length, held;
	uint64_t value;
	int compressed;
	while (scanf("%d%d%u%" SCNu64 "%u", &compressed, &n, &held, &value, &length) == 5) {
		if (!stream(compressed, n, held, value, length)) {
			fprintf(stderr, "bit stream %u of family %d disagrees with Lean\n", streams, FAMILY);
			return 1;
		}
		streams++;
	}
	printf("%u %u\n", count, streams);
	return 0;
}
