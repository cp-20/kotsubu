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

/* The place of a longer codeword in the second table is checked by what comes out. */
static void
check_tokens(void)
{
	built++;
	for (unsigned i = 0; i < 1 << TOKEN_BITS; i++)
		if ((tokens[i] & RARE && !(tokens[i] >> 48) && (tokens[i] & KINDS) == LONG ? RARE | LONG : tokens[i]) != expected_token(i))
			fail("token %u: %016llx instead of %016llx", i, (unsigned long long) tokens[i], (unsigned long long) expected_token(i));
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
			/* The room for the reference may not be enough. */
			if (good != fine && (fine || size < most))
				fail("%s: %s with parts of %d, unlike zlib", name, good ? "accepted" : "refused", parts[i]);
			else if (good && fine && (d->done != size || memcmp(d->out, want, size) || zlib_left(d->z) + (n - d->at) != left))
				fail("%s: different result with parts of %d", name, parts[i]);
			free(d->out);
			free(d->buffer);
			free(d->part);
			zlib_free(d->z);
		}
	}
	free(want);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 120);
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
