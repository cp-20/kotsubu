/* zlib-reader.c against zlib-ng */
#include <zlib.h>
#include "../zlib-reader.c"
#include "check.h"

static long streams, complete, built;

/* Data like that of pictures: samples close to their neighbors, repeated
 * rows, runs, noise. One kind needs codes of any length, and the last one has
 * matches of any length and distance. */
static void
fill(uint8_t *p, size_t n)
{
	const int kind = some(7), row = 1 + some(2000), range = 1 + some(255);
	size_t distance = 0, copied = 0;
	for (size_t i = 0; i < n; i++)
		switch (kind) {
		case 0: p[i] = some(256); break;
		case 1: p[i] = i / 300 + i % 4; break;
		case 2: p[i] = some(20) ? i >= (size_t) row ? p[i - row] : 7 : some(256); break;
		case 3: p[i] = some(range) * some(2); break;
		case 4: p[i] = some(40) && i ? p[i - 1] : some(range); break;
		case 5: p[i] = range * __builtin_ctz(some(1 << 20) | 1 << 19); break;
		default:
			if (!copied && i && !some(20)) {
				distance = 1 + some(some(2) ? 20 : ZLIB_HISTORY);
				copied = distance <= i ? 3 + some(some(3) ? 40 : 600) : 0;
			}
			p[i] = copied ? p[i - distance] : some(range);
			copied -= copied > 0;
		}
}

/* Compress with random settings, sometimes in pieces that end at bytes. If
 * it's not valid, some matches start shortly before the data does. */
static uint8_t *
compress_some(uint8_t *data, size_t n, int valid, size_t *size)
{
	static const int flush[] = { Z_NO_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_PARTIAL_FLUSH, Z_BLOCK };
	z_stream s = { 0 };
	if (valid)
		deflateInit2(&s, some(10), Z_DEFLATED, 9 + some(7), 1 + some(9), some(5));
	else
		deflateInit2(&s, 1 + some(9), Z_DEFLATED, -15, 1 + some(9), Z_DEFAULT_STRATEGY);
	const size_t bound = deflateBound(&s, n) + 100000;
	uint8_t *const out = malloc(bound);
	s.next_out = out;
	s.avail_out = bound;
	if (!valid) {
		uint8_t before[300];
		for (int i = 0; i < 300; i++)
			before[i] = some(256);
		deflateSetDictionary(&s, before, 300);
		/* Repeat bytes from there. Often, this is as far away as the
		 * longest distance with the same code. */
		const size_t length = 4 + some(300), back = some(2) ? 1 : 1 + some(300), most = (2 + some(2)) << some(14);
		const size_t at = some(4) && most > back ? most - back : some(n);
		for (size_t i = 0; i < length && at + i < n; i++)
			data[at + i] = i < back ? before[300 - back + i] : data[i - back];
		*s.next_out++ = 0x78;
		*s.next_out++ = 0x9c;
		s.avail_out -= 2;
	}
	for (size_t at = 0; at < n;) {
		const size_t part = some(4) ? n - at : 1 + some(n - at);
		s.next_in = (uint8_t *) data + at;
		s.avail_in = part;
		at += part;
		deflate(&s, flush[some(5)]);
	}
	if (deflate(&s, Z_FINISH) != Z_STREAM_END)
		fail("not enough room");
	/* Raw data has no checksum. These zeros take its place. */
	*size = s.next_out - out + (valid ? 0 : 4);
	memset(s.next_out, 0, 4);
	deflateEnd(&s);
	return out;
}

/* Returns whether all blocks are there. Like the reader, this doesn't look at
 * the checksum behind them. But zlib needs four bytes in its place, so there
 * are always some more. left: how many bytes are behind the last block */
static int
reference(const uint8_t *in, size_t n, uint8_t *out, size_t *size, size_t *left)
{
	uint8_t *const all = calloc(1, n + 4);
	memcpy(all, in, n);
	z_stream s = { .next_in = all, .avail_in = n + 4 };
	inflateInit(&s);
	inflateValidate(&s, 0);
	s.next_out = out;
	s.avail_out = *size;
	const int status = inflate(&s, Z_FINISH);
	*size = s.total_out;
	*left = s.avail_in;
	inflateEnd(&s);
	free(all);
	return status == Z_STREAM_END;
}

/* What the bits of an index tell, one symbol after the other. They tell a symbol
 * if its codeword is within these bits. */
static uint64_t
expected_token(unsigned index)
{
	const uint32_t first = find_symbol(index, litlen_end, litlen_symbol);
	const unsigned bits = first >> 16, symbol = first & 0xffff;
	if (!bits || bits > TOKEN_BITS)
		return bits ? RARE | LONG : RARE;
	if (symbol >= 286 || symbol == LITERALS)
		return RARE | bits | (symbol == LITERALS ? END : 0);
	if (symbol < LITERALS) {
		const uint32_t second = find_symbol(index >> bits, litlen_end, litlen_symbol);
		const unsigned both = bits + (second >> 16);
		return second >> 16 && both <= TOKEN_BITS && (second & 0xffff) < LITERALS ?
			token(WORDS, both, 0, symbol | (second & 0xff) << 8, 2) : token(WORDS, bits, 0, symbol, 1);
	}
	const uint32_t entry = lengths[symbol - LITERALS];
	const unsigned extra = entry & 31, length = (entry >> 18) + (index >> bits & (entry >> 13 & 31));
	const uint64_t rare = token(RARE, bits, extra, entry >> 18, 0);
	if (bits + extra >= TOKEN_BITS || length > TOKEN_BYTES)
		return rare;
	const uint32_t second = find_symbol(index >> (bits + extra), distance_end, distance_symbol);
	const unsigned all = bits + extra + (second >> 16);
	if (!(second >> 16) || all > TOKEN_BITS || (second & 0xffff) >= 30)
		return rare;
	const uint32_t far = distances[second & 0xffff];
	const unsigned distance = far >> 13 & 0x7fff;
	return length > distance ? rare : token(0, all, far >> 28, distance, length);
}

/* Whether all tables and find_symbol() tell the same for some bits */
static void
check_symbols(uint32_t bits)
{
	const uint32_t symbol = find_symbol(bits, litlen_end, litlen_symbol), code = symbol & 0xffff;
	const uint64_t token = tokens[bits & ((1 << TOKEN_BITS) - 1)];
	if (symbol >> 16 > TOKEN_BITS && ((token & KINDS) != LONG || token >> 48 ||
		more_litlen(token, bits >> TOKEN_BITS << SCALE) != litlen_entry(code, (symbol >> 16) - TOKEN_BITS)))
		fail("codeword with %u bits: another entry for symbol %u", symbol >> 16, code);
	const uint32_t far = find_symbol(bits, distance_end, distance_symbol), size = far >> 16;
	uint32_t entry = distance_at(bits << SCALE);
	if (entry & SECOND)
		entry = more_distance(entry, bits >> DISTANCE_BITS << SCALE);
	const uint32_t want = size ? distance_entry(far & 0xffff, size > DISTANCE_BITS ? size - DISTANCE_BITS : size) : STOP | 1;
	if (entry != want)
		fail("distance with %u bits: %08x instead of %08x", size, entry, want);
}

static void
check_tokens(void)
{
	built++;
	for (unsigned i = 0; i < 1 << TOKEN_BITS; i++)
		if ((tokens[i] & RARE && !(tokens[i] >> 48) && (tokens[i] & KINDS) == LONG ? RARE | LONG : tokens[i]) != expected_token(i))
			fail("token %u: %016llx instead of %016llx", i, (unsigned long long) tokens[i], (unsigned long long) expected_token(i));
	/* Random bits hardly ever have the longest codewords. */
	for (int i = 0; i < 100; i++)
		check_symbols(some(1 << MAX_BITS));
	for (int i = 0; i < litlen_end[MAX_BITS]; i++)
		check_symbols(litlen_word[i]);
	for (int i = 0; i < distance_end[MAX_BITS]; i++)
		check_symbols(distance_word[i]);
}

typedef struct {
	const uint8_t *in;
	size_t at, end;                /* in the input */
	int parts;                     /* the size of a part of the input, or 0 for everything at once */
	int window;                    /* how much the output holds beside the history, or 0 for all of it */
	uint8_t *out;
	size_t most, done;
	ZlibReader *z;
	uint8_t *part, *buffer;
	size_t size, next, stop;       /* of the part, and in the buffer */
	int status;
} Decoder;

static Decoder
decoder(const uint8_t *in, size_t n, size_t most, int parts, int window)
{
	const size_t room = window ? ZLIB_HISTORY + (size_t) window : most;
	return (Decoder) {
		.in = in, .end = n, .parts = parts, .window = window, .out = malloc(most), .most = most,
		.z = zlib_new(), .buffer = malloc(room + ZLIB_SLACK), .stop = room, .status = ZLIB_MORE,
	};
}

/* Returns whether there may be more. */
static int
decode(Decoder *d)
{
	if (d->status == ZLIB_MORE) {
		if (d->at == d->end && d->part)
			return 0;
		size_t more = d->parts ? some(3) ? some(d->parts) : some(20) : d->end;
		if (more > d->end - d->at)
			more = d->end - d->at;
		/* The last part is gone, and nothing is behind this one. */
		free(d->part);
		d->part = malloc(more);
		memcpy(d->part, d->in + d->at, more);
		d->size = more;
		d->at += more;
	}
	else if (d->status != ZLIB_FULL || !d->window)
		return 0;
	else if (d->next >= d->stop || !some(20)) {
		const size_t kept = d->next < ZLIB_HISTORY ? d->next : ZLIB_HISTORY;
		memmove(d->buffer, d->buffer + d->next - kept, kept);
		d->next = kept;
	}
	size_t stop = d->stop;
	if (d->window && some(2) && d->next + 1 + d->window < stop)
		stop = d->next + 1 + some(d->window);
	const size_t start = d->next;
	d->z->follows = d->at < d->end && some(2);
	d->status = zlib_read(d->z, d->part, d->size, d->buffer, &d->next, stop);
	if (d->z == owner && d->z->state == CODES && !some(10))
		check_tokens();
	if (d->status == ZLIB_FULL && d->next < stop)
		fail("stops before the output is full");
	const size_t n = d->next - start;
	if (d->done + n > d->most) {
		d->status = ZLIB_ERROR;
		return 0;
	}
	memcpy(d->out + d->done, d->buffer + start, n);
	d->done += n;
	return 1;
}

/* most: the bytes that can come out, or more for damaged data */
static void
check(const char *name, const uint8_t *in, size_t n, size_t most)
{
	uint8_t *const want = malloc(most);
	size_t size = most, left;
	const int fine = reference(in, n, want, &size, &left);
	static const int parts[] = { 0, 70000, 700, 3 };
	for (int i = 0; i < 4 - (n > 2000); i++) {
		/* Both are read at the same time. */
		Decoder both[2] = {
			decoder(in, n, most, parts[i], 0),
			decoder(in, n, most, parts[i], 1 + some(some(2) ? 20000 : 300)),
		};
		for (int going = 3; going;) {
			const int k = some(2);
			if (going >> k & 1 && !decode(&both[k]))
				going -= 1 << k;
		}
		for (int k = 0; k < 2; k++) {
			Decoder *const d = &both[k];
			const int good = d->status == ZLIB_END;
			streams++;
			complete += good;
			/* It doesn't matter what comes out of damaged data. */
			if (fine && !good)
				fail("%s: refused with parts of %d, unlike zlib", name, parts[i]);
			else if (fine && (d->done != size || memcmp(d->out, want, size) || zlib_left(d->z) + (n - d->at) != left))
				fail("%s: different result with parts of %d", name, parts[i]);
			free(d->out);
			free(d->buffer);
			free(d->part);
			zlib_free(d->z);
		}
	}
	free(want);
}

/* ---- Blocks by hand ---- */

typedef struct { uint8_t bytes[2 * ZLIB_HEAD]; int count; } Stream;

static void
add(Stream *s, unsigned value, int bits)
{
	for (int i = 0; i < bits; i++, s->count++)
		s->bytes[s->count / 8] |= ((uint64_t) value >> i & 1) << s->count % 8;
}

/* A block with the codewords 0 for the byte 97 and 1 for its end. Its codewords
 * have 1 or 0 bits. A list of 258 numbers says so, with the codewords 0 for a 1,
 * 1 0 for a run of zeros, and 1 1 for a repetition. Some faults are possible. */
enum Faults { NONE, TOO_MANY, NOTHING_TO_REPEAT };
static void
add_block(Stream *s, int last, enum Faults fault, int count)
{
	add(s, last | 2 << 1, 3);
	add(s, 0, 5);
	add(s, 0, 5);
	add(s, 18 - 4, 4);
	/* 16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1 */
	for (int i = 0; i < 18; i++)
		add(s, i == 0 || i == 2 ? 2 : i == 17, 3);
	/* The codewords for 16 and 18, with the first bit first */
	enum { REPEAT = 1, ZEROS = 3 };
	if (fault == NOTHING_TO_REPEAT)
		add(s, REPEAT | 0 << 2, 4);
	const int start = fault == NOTHING_TO_REPEAT ? 3 : 0;
	add(s, ZEROS | (97 - start - 11) << 2, 9);
	add(s, 0, 1);
	add(s, ZEROS | (138 - 11) << 2, 9);
	add(s, ZEROS | (20 - 11) << 2, 9);
	add(s, 0, 1);
	if (fault == TOO_MANY)
		add(s, ZEROS, 9);
	else
		add(s, 0, 1);
	add(s, 0, count);
	add(s, 1, 1);
}

static void
check_blocks(void)
{
	for (enum Faults fault = NONE; fault <= NOTHING_TO_REPEAT; fault++) {
		Stream s = { { 0x78, 0x9c }, 16 };
		add_block(&s, 1, fault, 5);
		check(fault == NONE ? "a block" : fault == TOO_MANY ? "too many sizes" : "nothing to repeat", s.bytes, s.count / 8 + 5, 100);
		uint8_t out[100];
		size_t size = sizeof(out), left;
		if (reference(s.bytes, s.count / 8 + 5, out, &size, &left) != (fault == NONE))
			fail("the block by hand isn't what it should be");
	}
	/* What comes behind the stop doesn't matter before somebody wants it. */
	for (int count = 1; count < 40; count++) {
		Stream s = { { 0x78, 0x9c }, 16 };
		add_block(&s, 0, NONE, count);
		add(&s, 7, 3);
		ZlibReader *const z = zlib_new();
		uint8_t *const buffer = malloc(count + 1 + ZLIB_SLACK);
		size_t done = 0;
		int status = zlib_read(z, s.bytes, sizeof(s.bytes), buffer, &done, count);
		if (status != ZLIB_FULL || done != (size_t) count)
			fail("%d bytes in front of an error: %d with %zu", count, status, done);
		status = zlib_read(z, s.bytes, sizeof(s.bytes), buffer, &done, count + 1);
		if (status != ZLIB_ERROR || done != (size_t) count)
			fail("the error behind %d bytes: %d with %zu", count, status, done);
		free(buffer);
		zlib_free(z);
	}
}

/* Sizes for a complete code with so many symbols of n: from one codeword without
 * bits, a random one gets another bit, and so becomes two. */
static void
some_code(uint8_t *sizes, int n, int symbols)
{
	uint8_t all[SYMBOLS] = { 0 };
	const int deep = some(2);
	for (int count = 1; count < symbols;) {
		const int i = deep && some(4) ? count - 1 : some(count);
		if (all[i] < MAX_BITS)
			all[count++] = ++all[i];
	}
	memset(sizes, 0, n);
	for (int i = 0, at; i < symbols; i++) {
		do
			at = some(n);
		while (sizes[at]);
		sizes[at] = all[i];
	}
}

/* All tables for random codes, with codewords of any size. Those from zlib hardly
 * ever have more than 14 bits. */
static void
check_codes(void)
{
	ZlibReader z = { .litlen = 257 + some(30), .distances = 1 + some(30) };
	some_code(z.sizes, z.litlen, 2 + some(some(2) ? 30 : z.litlen - 2));
	if (z.distances > 1)
		some_code(z.sizes + z.litlen, z.distances, 2 + some(z.distances - 1));
	else
		z.sizes[z.litlen] = 1;
	if (own_tables(&z))
		check_tokens();
	else
		fail("a complete code is refused");
	owner = NULL;
}

static void
check_copies(void)
{
	for (int distance = 1; distance < 70; distance++)
		for (int length = 1; length <= 258; length++) {
			uint8_t *const from = malloc(distance + length + 63), *const want = malloc(distance + length);
			for (int i = 0; i < distance; i++)
				from[i] = want[i] = some(256);
			for (int i = distance; i < distance + length; i++)
				want[i] = want[i - distance];
			copy(from + distance, distance, length);
			if (memcmp(from, want, distance + length))
				fail("copy: distance %d, length %d", distance, length);
			free(from);
			free(want);
		}
}

/* Some bytes 97, and a match that starts 5 or 6 bytes before their end. That is as
 * far as the matches of this block can go. The bytes can have a block of their own. */
static void
check_start(int count, int distance, int apart)
{
	Stream s = { { 0x78, 0x9c }, 16 };
	if (apart) {
		add(&s, 0, 8);
		add(&s, count, 16);
		add(&s, ~count, 16);
		for (int i = 0; i < count; i++)
			add(&s, 97, 8);
	}
	add(&s, 1 | 2 << 1, 3);
	add(&s, 1, 5);
	add(&s, 4, 5);
	add(&s, 19 - 4, 4);
	/* The numbers from 0 to 15 have four bits each. */
	for (int i = 0; i < 19; i++)
		add(&s, i < 3 ? 0 : 4, 3);
	/* The byte 97 gets the codeword 0, the end of the block 1 0, a length of 3 1 1,
	 * and the distances 5 and 6 get 0. */
	for (int i = 0; i < 258 + 5; i++) {
		const int size = i == 97 || i == 258 + 4 ? 1 : i == 256 || i == 257 ? 2 : 0;
		for (int k = 3; k >= 0; k--)
			add(&s, size >> k & 1, 1);
	}
	add(&s, 0, apart ? 0 : count);
	add(&s, 3, 2);
	add(&s, 0, 1);
	add(&s, distance - 5, 1);
	add(&s, 1, 2);
	/* With enough bytes behind it, this is not near the end of the input. */
	const int more = some(2) * 50;
	uint8_t out[100];
	size_t size = sizeof(out), left;
	if (reference(s.bytes, s.count / 8 + 5 + more, out, &size, &left) != (count >= distance))
		fail("the match by hand isn't what it should be");
	check("a match near the start", s.bytes, s.count / 8 + 5 + more, 100);
}

/* The fixed codes have two lengths and two distances without a meaning. */
static void
check_unused(int symbol, int distance)
{
	Stream s = { { 0x78, 0x9c }, 16 };
	add(&s, 1 | 1 << 1, 3);
	/* The byte 0 is 00110000. */
	for (int i = 0; i < 10; i++)
		add(&s, 3 << 2, 8);
	/* 280 to 287 are 11000000 to 11000111, a length of 3 is 0000001. */
	const int code = distance < 0 ? 0xc0 + symbol - 280 : 1, bits = distance < 0 ? 8 : 7;
	for (int k = bits - 1; k >= 0; k--)
		add(&s, code >> k & 1, 1);
	for (int k = 4; k >= 0 && distance >= 0; k--)
		add(&s, distance >> k & 1, 1);
	add(&s, 0, 13);
	add(&s, 0, 7);
	uint8_t out[1000];
	size_t size = sizeof(out), left;
	if (reference(s.bytes, s.count / 8 + 20, out, &size, &left) != (distance >= 0 && distance < 30))
		fail("symbol %d with distance %d isn't what it should be", symbol, distance);
	check("a symbol without a meaning", s.bytes, s.count / 8 + 20, 1000);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 120);
	check_blocks();
	check_copies();
	for (int i = 0; i < 400; i++)
		check_start(i / 4 % 20, 5 + i % 2, i / 2 % 2);
	check_unused(286, -1);
	check_unused(287, -1);
	for (int distance = 0; distance < 32; distance++)
		if (distance < 7 || distance >= 30)
			check_unused(257, distance);
	for (int i = 0; i < 2 * n; i++)
		check_codes();
	for (int i = 0; i < n; i++) {
		char name[100];
		const size_t size = 1 + some(i % 5 ? 5000 : 150000), most = size + 9000;
		uint8_t *const data = malloc(size);
		fill(data, size);
		size_t length;
		uint8_t *const stream = compress_some(data, size, some(4), &length);
		snprintf(name, sizeof(name), "stream %d with %zu of %zu bytes", i, length, size);
		check(name, stream, length + some(2) * some(50), most);
		snprintf(name, sizeof(name), "stream %d, truncated", i);
		check(name, stream, some(length), most);
		for (int k = 0; k < 3; k++) {
			/* Damage in the tables at the start matters most. */
			const size_t at = some(k && length > 200 ? 200 : length);
			const uint8_t before = stream[at];
			stream[at] ^= 1 << some(8);
			snprintf(name, sizeof(name), "stream %d, damaged at %zu", i, at);
			check(name, stream, length, most);
			stream[at] = before;
		}
		/* Random codes, mostly in a block with tables of its own */
		uint8_t noise[700] = { 0x78, 0x9c };
		const int filled = 3 + some(697);
		for (int k = 2; k < filled; k++)
			noise[k] = some(256);
		noise[2] = (noise[2] & ~7) | (some(6) ? 4 : 2) | some(2);
		snprintf(name, sizeof(name), "noise %d", i);
		check(name, noise, filled, 20000);
		free(data);
		free(stream);
	}
	printf("zlib: %ld runs, %ld of them complete, %ld tables of tokens\n", streams, complete, built);
	return finish();
}
