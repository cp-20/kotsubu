#include "deflate.h"
#include <stdlib.h>
#include <string.h>
#include "checksums.h"
#include "simd.h"

enum {
	LITERALS = 256, STOP = 256,    /* the end of a block */
	SYMBOLS = 288, DISTANCES = 30, CODE_LENGTHS = 19,
	SHORTEST = 3, LONGEST = 258,   /* match */
	LIMIT = 15,                    /* for the lengths of codes */
	HISTORY = 1 << 15,             /* how far back matches can start */
	WINDOW = HISTORY + 2 * DEFLATE_ROOM,
	AHEAD = 32,                    /* what can be read behind the data */
	PLACES = 1 << 12,
	LITERAL_ROOM = 65535,
	SEQUENCES = 1 << 14,
	PACKED = 1 << 12,
	/* What a sequence with SHORT_RUN literals needs, or the start of a block */
	SPARE = 512,
};

/* Bytes as they are, and then a copy of what came before. The last one of a
 * block has no copy. */
typedef struct {
	uint16_t literals, length, distance;
} Sequence;

/* About how many bits everything takes, from the block before */
typedef struct {
	uint8_t literal[LITERALS], length[LONGEST + 1], distance[DISTANCES];
} Costs;

struct Deflater {
	/* The last bytes, and those which are searched next */
	uint8_t window[WINDOW + AHEAD];
	size_t filled, at;
	size_t row, row_at;            /* bytes in a row, and where this one starts */
	int unit;                      /* bytes in a pixel */
	size_t last;                   /* distance */
	/* The low bits of where one pixel was seen last, and two of them */
	uint16_t single[PLACES], couple[PLACES];
	/* The next block */
	uint8_t literals[LITERAL_ROOM + AHEAD];
	Sequence list[SEQUENCES];
	size_t literal_count, count, run;   /* literals since the last match */
	Costs costs;
	/* Compressed data, and the bits that don't fill a byte yet */
	uint8_t packed[PACKED + SPARE];
	size_t size;
	uint64_t bits;
	unsigned bit_count;
	uint32_t crc, adler;
};

/* ---- Output ---- */

/* Add up to 32 bits. The first one is the lowest. */
static void
put(Deflater *d, uint32_t bits, unsigned n)
{
	d->bits |= (uint64_t) bits << d->bit_count;
	d->bit_count += n;
	memcpy(d->packed + d->size, &d->bits, 8);
	d->size += d->bit_count >> 3;
	d->bits >>= d->bit_count & ~7u;
	d->bit_count &= 7;
}

static int
spill(Deflater *d, Output *out)
{
	const size_t n = d->size;
	d->crc = crc_of(d->crc, d->packed, n);
	d->size = 0;
	return output_write(out, d->packed, n);
}

/* ---- Codes ---- */

/* How often each symbol is in a block */
typedef struct {
	uint32_t symbols[SYMBOLS], distances[DISTANCES];
} Uses;

typedef struct {
	uint8_t symbols[SYMBOLS], distances[DISTANCES];
} Lengths;

static int
length_symbol(int length, int *more)
{
	const int x = length - SHORTEST;
	*more = 0;
	if (x < 8)
		return STOP + 1 + x;
	if (length == LONGEST)
		return 285;
	*more = 29 - __builtin_clz(x);
	return STOP + 1 + 4 * *more + (x >> *more);
}

static int
distance_symbol(int distance, int *more)
{
	const int x = distance - 1;
	*more = 0;
	if (x < 4)
		return x;
	*more = 30 - __builtin_clz(x);
	return 2 * *more + (x >> *more);
}

static void
sort(uint32_t *a, int n)
{
	static const int gaps[] = { 57, 23, 10, 4, 1 };
	for (int g = 0; g < 5; g++)
		for (int gap = gaps[g], i = gap; i < n; i++) {
			const uint32_t x = a[i];
			int j = i;
			for (; j >= gap && a[j - gap] > x; j -= gap)
				a[j] = a[j - gap];
			a[j] = x;
		}
}

/* Find the lengths of the best prefix code. Symbols without a use get none,
 * but at least two of them get one. */
static void
make_lengths(const uint32_t *uses, int count, int limit, uint8_t *lengths)
{
	uint32_t key[SYMBOLS + 2], weight[2 * SYMBOLS];
	uint16_t parent[2 * SYMBOLS];
	uint8_t depth[2 * SYMBOLS];
	int of_length[LIMIT + 1] = { 0 }, n = 0;

	memset(lengths, 0, count);
	for (int i = 0; i < count; i++)
		if (uses[i])
			key[n++] = uses[i] << 9 | i;
	for (int i = 0; n < 2; i++)
		if (!uses[i])
			key[n++] = 1 << 9 | i;
	sort(key, n);
	for (int i = 0; i < n; i++)
		weight[i] = key[i] >> 9;
	/* Join the two lightest nodes. The new ones are in order as well. */
	const int root = 2 * n - 2;
	for (int next = n, leaf = 0, node = n; next <= root; next++) {
		uint32_t sum = 0;
		for (int k = 0; k < 2; k++) {
			const int from = leaf < n && (node == next || weight[leaf] <= weight[node]) ? leaf++ : node++;
			sum += weight[from];
			parent[from] = next;
		}
		weight[next] = sum;
	}
	depth[root] = 0;
	for (int i = root - 1; i >= 0; i--) {
		depth[i] = depth[parent[i]] + 1;
		if (i < n)
			of_length[depth[i] > limit ? limit : depth[i]]++;
	}
	/* Codes which were too long took too much space. Shorter ones give some
	 * of theirs. */
	uint32_t space = 0;
	for (int i = 1; i <= limit; i++)
		space += (uint32_t) of_length[i] << (limit - i);
	for (; space > 1u << limit; space--) {
		int i = limit - 1;
		while (!of_length[i])
			i--;
		of_length[limit]--;
		of_length[i]--;
		of_length[i + 1] += 2;
	}
	for (int length = limit, i = 0; length; length--)
		for (int k = of_length[length]; k; k--)
			lengths[key[i++] & 511] = length;
}

/* The bits of each code, in the order of the output */
static void
make_codes(const uint8_t *lengths, int count, uint16_t *codes)
{
	uint32_t next[LIMIT + 2] = { 0 };
	for (int i = 0; i < count; i++)
		next[lengths[i] + 1]++;
	next[1] = 0;
	for (int i = 2; i <= LIMIT; i++)
		next[i] = (next[i] + next[i - 1]) << 1;
	for (int i = 0; i < count; i++) {
		const unsigned length = lengths[i];
		uint32_t x = length ? next[length]++ << (16 - length) : 0;
		x = (x & 0x5555) << 1 | (x >> 1 & 0x5555);
		x = (x & 0x3333) << 2 | (x >> 2 & 0x3333);
		x = (x & 0x0f0f) << 4 | (x >> 4 & 0x0f0f);
		codes[i] = x << 8 | x >> 8;
	}
}

/* The lengths of all codes, as the start of a block has them */
typedef struct {
	uint8_t symbol[SYMBOLS + DISTANCES], extra[SYMBOLS + DISTANCES];
	uint8_t lengths[CODE_LENGTHS];
	int count, symbols, distances, listed;
	uint32_t size;                 /* in bits */
} Header;

static const uint8_t header_order[CODE_LENGTHS] = { 16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15 };

/* Repetitions of a length, and of zeros */
enum { AGAIN = 16, ZEROS = 17, MANY_ZEROS = 18 };

static int
extra_bits(int symbol)
{
	return symbol < AGAIN ? 0 : symbol == AGAIN ? 2 : symbol == ZEROS ? 3 : 7;
}

static void
make_header(Header *h, const Lengths *l)
{
	uint8_t all[SYMBOLS + DISTANCES];
	uint32_t uses[CODE_LENGTHS] = { 0 };
	h->symbols = 286;
	while (h->symbols > STOP + 1 && !l->symbols[h->symbols - 1])
		h->symbols--;
	h->distances = DISTANCES;
	while (h->distances > 1 && !l->distances[h->distances - 1])
		h->distances--;
	memcpy(all, l->symbols, h->symbols);
	memcpy(all + h->symbols, l->distances, h->distances);
	const int n = h->symbols + h->distances;
	h->count = 0;
	for (int i = 0; i < n;) {
		const int length = all[i];
		int same = 1, symbol = length, extra = 0;
		while (i + same < n && all[i + same] == length)
			same++;
		if (!length && same >= 3) {
			same = same < 138 ? same : 138;
			symbol = same < 11 ? ZEROS : MANY_ZEROS;
			extra = same - (same < 11 ? 3 : 11);
		}
		else if (i && all[i - 1] == length && same >= 3) {
			same = same < 6 ? same : 6;
			symbol = AGAIN;
			extra = same - 3;
		}
		else
			same = 1;
		h->symbol[h->count] = symbol;
		h->extra[h->count++] = extra;
		uses[symbol]++;
		i += same;
	}
	make_lengths(uses, CODE_LENGTHS, 7, h->lengths);
	h->listed = CODE_LENGTHS;
	while (h->listed > 4 && !h->lengths[header_order[h->listed - 1]])
		h->listed--;
	h->size = 5 + 5 + 4 + 3 * h->listed;
	for (int i = 0; i < CODE_LENGTHS; i++)
		h->size += uses[i] * (h->lengths[i] + extra_bits(i));
}

static void
write_header(Deflater *d, const Header *h)
{
	uint16_t codes[CODE_LENGTHS];
	put(d, (h->symbols - 257) | (h->distances - 1) << 5 | (h->listed - 4) << 10, 14);
	for (int i = 0; i < h->listed; i++)
		put(d, h->lengths[header_order[i]], 3);
	make_codes(h->lengths, CODE_LENGTHS, codes);
	for (int i = 0; i < h->count; i++) {
		const int symbol = h->symbol[i], length = h->lengths[symbol];
		put(d, codes[symbol] | h->extra[i] << length, length + extra_bits(symbol));
	}
}

/* ---- Blocks ---- */

static void
count_uses(const Deflater *d, Uses *u)
{
	int more;
	*u = (Uses) { .symbols[STOP] = 1 };
	for (size_t i = 0; i < d->literal_count; i++)
		u->symbols[d->literals[i]]++;
	for (size_t i = 0; i < d->count; i++) {
		u->symbols[length_symbol(d->list[i].length, &more)]++;
		u->distances[distance_symbol(d->list[i].distance, &more)]++;
	}
}

/* How many bits a block has with these codes, without its start */
static size_t
block_size(const Uses *u, const Lengths *l)
{
	size_t size = 0;
	for (int i = 0; i < SYMBOLS; i++)
		size += u->symbols[i] * (l->symbols[i] + (i > 264 && i < 285 ? (i - 261) / 4 : 0));
	for (int i = 0; i < DISTANCES; i++)
		size += u->distances[i] * (l->distances[i] + (i > 3 ? i / 2 - 1 : 0));
	return size;
}

static int
write_sequences(Deflater *d, const Lengths *l, Output *out)
{
	uint16_t symbols[SYMBOLS], distances[DISTANCES];
	make_codes(l->symbols, SYMBOLS, symbols);
	make_codes(l->distances, DISTANCES, distances);
	size_t from = 0;
	for (size_t i = 0; i <= d->count; i++) {
		const size_t end = i < d->count ? from + d->list[i].literals : d->literal_count;
		for (; from < end; from++) {
			put(d, symbols[d->literals[from]], l->symbols[d->literals[from]]);
			if (d->size >= PACKED && !spill(d, out))
				return 0;
		}
		if (i == d->count)
			break;
		int more;
		const Sequence s = d->list[i];
		const int length = length_symbol(s.length, &more), used = l->symbols[length];
		put(d, symbols[length] | ((s.length - 3) & ((1 << more) - 1)) << used, used + more);
		const int distance = distance_symbol(s.distance, &more), taken = l->distances[distance];
		put(d, distances[distance] | ((s.distance - 1) & ((1 << more) - 1)) << taken, taken + more);
		if (d->size >= PACKED && !spill(d, out))
			return 0;
	}
	put(d, symbols[STOP], l->symbols[STOP]);
	return 1;
}

/* The bytes as they are */
static int
write_stored(Deflater *d, Output *out)
{
	if (d->bit_count)
		put(d, 0, 8 - d->bit_count);
	put(d, d->literal_count | ~d->literal_count << 16, 32);
	if (!spill(d, out))
		return 0;
	d->crc = crc_of(d->crc, d->literals, d->literal_count);
	return output_write(out, d->literals, d->literal_count);
}

static void
set_costs(Costs *c, const Lengths *l)
{
	int more;
	for (int i = 0; i < LITERALS; i++)
		c->literal[i] = l->symbols[i] ? l->symbols[i] : 12;
	for (int i = SHORTEST; i <= LONGEST; i++) {
		const int length = l->symbols[length_symbol(i, &more)];
		c->length[i] = (length ? length : 10) + more;
	}
	for (int i = 0; i < DISTANCES; i++)
		c->distance[i] = (l->distances[i] ? l->distances[i] : 8) + (i > 3 ? i / 2 - 1 : 0);
}

/* Write everything that was found, in the shortest kind of block. */
static int
write_block(Deflater *d, int last, Output *out)
{
	Uses uses;
	Lengths fixed, best;
	Header header;
	count_uses(d, &uses);
	for (int i = 0; i < SYMBOLS; i++)
		fixed.symbols[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
	memset(fixed.distances, 5, DISTANCES);
	make_lengths(uses.symbols, 286, LIMIT, best.symbols);
	best.symbols[286] = best.symbols[287] = 0;
	make_lengths(uses.distances, DISTANCES, LIMIT, best.distances);
	make_header(&header, &best);
	const size_t usual = block_size(&uses, &fixed), smallest = header.size + block_size(&uses, &best);
	const size_t stored = d->count ? SIZE_MAX : 8 * d->literal_count + 32 + 7;
	int good;
	set_costs(&d->costs, &best);
	if (stored < usual && stored < smallest) {
		put(d, last, 3);
		good = write_stored(d, out);
	}
	else if (usual <= smallest) {
		put(d, last | 1 << 1, 3);
		good = write_sequences(d, &fixed, out);
	}
	else {
		put(d, last | 2 << 1, 3);
		write_header(d, &header);
		good = write_sequences(d, &best, out);
	}
	d->literal_count = d->count = d->run = 0;
	return good && spill(d, out);
}

/* ---- Search ---- */

INLINE size_t
equal_bytes(const uint8_t *a, const uint8_t *b, size_t most)
{
	size_t n = 0;
	while (n < most && a[n] == b[n])
		n++;
	return n;
}

static void
take_literals(Deflater *d, size_t from, size_t end)
{
	memcpy(d->literals + d->literal_count, d->window + from, end - from);
	d->literal_count += end - from;
	d->run += end - from;
}

static void
take_match(Deflater *d, size_t length, size_t distance)
{
	d->last = distance;
	while (length) {
		const size_t now = length <= LONGEST ? length : length < LONGEST + SHORTEST ? length - SHORTEST : LONGEST;
		d->list[d->count++] = (Sequence) { d->run, now, distance };
		d->run = 0;
		length -= now;
	}
}

INLINE uint64_t
eight(const uint8_t *p)
{
	uint64_t x;
	memcpy(&x, p, 8);
	return x;
}

INLINE unsigned
place_of(uint64_t bytes, int n)
{
	return (bytes << (64 - 8 * n)) * 0x9e3779b97f4a7c15 >> 52;
}

typedef struct {
	size_t length, distance;
	int gain;                      /* bits */
} Match;

/* Take this distance if it saves more. */
INLINE void
compare(const Deflater *d, size_t at, size_t distance, Match *best)
{
	if (distance < 1 || distance > HISTORY || distance > at)
		return;
	const uint8_t *const p = d->window + at;
	const size_t n = equal_bytes(p, p - distance, d->filled - at);
	if (n < SHORTEST)
		return;
	int more, gain = -d->costs.length[n < LONGEST ? n : LONGEST] - d->costs.distance[distance_symbol(distance, &more)];
	for (size_t i = 0; i < n && i < 24; i++)
		gain += d->costs.literal[p[i]];
	if (n > 24)
		gain += (n - 24) / 2;
	if (gain > best->gain)
		*best = (Match) { n, distance, gain };
}

/* Find what is a copy of something before. */
INLINE void
search(Deflater *d, const int unit)
{
	const size_t end = d->filled;
	size_t at = d->at, from = at;
	/* A longer list of what is needed for a pixel or two */
	const int one = unit > 2 ? unit : 3, two = unit > 2 ? 2 * unit : unit == 2 ? 6 : 5;
	while (at < end) {
		Match best = { 0 };
		const int start = at == d->row_at;
		compare(d, at, unit, &best);
		compare(d, at, d->row, &best);
		compare(d, at, d->last, &best);
		if (best.length < 32) {
			const uint64_t next = eight(d->window + at);
			uint16_t *const a = d->couple + place_of(next, two), *const b = d->single + place_of(next, one);
			compare(d, at, (uint16_t) (at - *a), &best);
			compare(d, at, (uint16_t) (at - *b), &best);
			*a = *b = at;
		}
		if (!best.length) {
			at += start ? 1 : unit;
			if (at >= d->row_at + d->row)
				d->row_at += d->row;
			continue;
		}
		take_literals(d, from, at);
		take_match(d, best.length, best.distance);
		if (best.length > (size_t) unit && best.distance > (size_t) unit)
			for (size_t i = at + (start ? 1 : unit); i < at + best.length && i < end; i += unit) {
				const uint64_t next = eight(d->window + i);
				d->couple[place_of(next, two)] = d->single[place_of(next, one)] = i;
			}
		from = at += best.length;
		while (at >= d->row_at + d->row)
			d->row_at += d->row;
		if (at > d->row_at)
			at += unit - 1 - (at - d->row_at - 1 + unit - 1) % unit;
		if (at >= d->row_at + d->row)
			d->row_at += d->row;
	}
	take_literals(d, from, end);
	d->at = end;
}

/* ---- Interface ---- */

Deflater *
deflate_new(void)
{
	return malloc(sizeof(Deflater));
}

void
deflate_free(Deflater *d)
{
	free(d);
}

void
deflate_start(Deflater *d, size_t row, int unit, uint32_t crc)
{
	d->filled = d->at = d->row_at = d->last = 0;
	d->row = row;
	d->unit = unit;
	d->literal_count = d->count = d->run = 0;
	d->bits = d->bit_count = 0;
	d->crc = crc;
	d->adler = 1;
	memset(d->single, 0, sizeof(d->single));
	memset(d->couple, 0, sizeof(d->couple));
	memset(d->costs.literal, 7, sizeof(d->costs.literal));
	for (int i = 0; i <= LONGEST; i++)
		d->costs.length[i] = 6;
	for (int i = 0; i < DISTANCES; i++)
		d->costs.distance[i] = 4 + (i > 3 ? i / 2 - 1 : 0);
	/* The kind of compression, and a checksum for it */
	d->packed[0] = 0x78;
	d->packed[1] = 0x5e;
	d->size = 2;
}

uint8_t *
deflate_room(Deflater *d, size_t n)
{
	if (d->filled + n > WINDOW) {
		const size_t gone = d->filled - HISTORY;
		memmove(d->window, d->window + gone, HISTORY);
		d->filled = d->at = HISTORY;
		d->row_at -= gone;
		for (int i = 0; i < PLACES; i++) {
			d->single[i] -= gone;
			d->couple[i] -= gone;
		}
	}
	return d->window + d->filled;
}

int
deflate_push(Deflater *d, size_t n, Output *out)
{
	if ((d->literal_count + n > LITERAL_ROOM || d->count + n / SHORTEST + 1 > SEQUENCES) && !write_block(d, 0, out))
		return 0;
	d->adler = adler_of(d->adler, d->window + d->filled, n);
	d->filled += n;
	switch (d->unit) {
	case 1: search(d, 1); break;
	case 2: search(d, 2); break;
	case 3: search(d, 3); break;
	default: search(d, 4);
	}
	return 1;
}

int
deflate_end(Deflater *d, Output *out)
{
	if (!write_block(d, 1, out))
		return 0;
	if (d->bit_count)
		put(d, 0, 8 - d->bit_count);
	put(d, __builtin_bswap32(d->adler), 32);
	return spill(d, out);
}

uint32_t
deflate_crc(const Deflater *d)
{
	return d->crc;
}
