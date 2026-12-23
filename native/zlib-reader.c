#include "zlib-reader.h"
#include <stdlib.h>
#include <string.h>
#include "simd.h"

enum {
	MAIN_BITS = 11, DISTANCE_BITS = 8, MAX_BITS = 15,
	LITERALS = 256, LITLEN_SYMBOLS = 288, DISTANCE_SYMBOLS = 32,
	/* Longer codes continue in a second table. These are the largest
	 * sizes for any code, from the program enough of zlib. */
	LITLEN_ROOM = 2342, DISTANCE_ROOM = 402,
	/* What a step of read_symbols can read, and read_head. A block starts
	 * with at most 17 + 19 * 3 + 318 * 7 bits, and 7 more for a run. */
	STEP_BYTES = 24, HEAD_BYTES = 289 + STEP_BYTES,
	KEPT = 2 * HEAD_BYTES,
	/* With so much input left, pair_literals saves more than it costs. */
	PAIRS_FROM = 12000,
};

/* Entries of both tables. The first six bits are how many bits a symbol has
 * together with its extra bits. The rest is, for
 * - one or two literals: LITERAL, their number from bit 24, and the bytes
 *   from bit 8.
 * - a length: where its extra bits start from bit 8, a mask for them from
 *   bit 13, and the base from bit 18.
 * - a distance: where its extra bits start from bit 8, the base from bit 13,
 *   and how many extra bits it has from bit 28.
 * - a second table: SECOND, its bits from bit 8, and its first index from
 *   bit 16. */
#define LITERAL 0x80000000u
enum { SECOND = 1 << 6, STOP = 1 << 7 };      /* the end of the block, or no code */

typedef struct {
	uint32_t litlen[LITLEN_ROOM], distance[DISTANCE_ROOM];
} Tables;

struct ZlibReader {
	/* What to read next, in the input or in kept. Some of the first
	 * byte's bits can be used already. */
	const uint8_t *in, *end;
	unsigned used;
	enum { HEAD, BLOCK, STORED, CODES, TAIL, DONE } state;
	int last;                      /* this is the last block */
	unsigned stored;               /* bytes left of a block */
	/* The end of a part, followed by the start of the next one. This goes
	 * on in the part itself, once `in` has passed the seam. */
	const uint8_t *seam, *part, *part_end;
	uint8_t kept[KEPT + STEP_BYTES];
	Tables tables;                 /* while others use the shared ones */
};

/* A fixed address makes each look-up faster. */
static Tables tables;
static ZlibReader *owner;

ZlibReader *
zlib_new(void)
{
	ZlibReader *z = malloc(sizeof(*z));
	if (z) {
		z->in = z->end = z->kept;
		z->part = NULL;
		z->used = 0;
		z->state = HEAD;
	}
	return z;
}

void
zlib_free(ZlibReader *z)
{
	if (owner == z)
		owner = NULL;
	free(z);
}

static void
own_tables(ZlibReader *z)
{
	if (owner && owner != z && owner->state == CODES)
		owner->tables = tables;
	owner = z;
}

/* ---- Tables ---- */

#define L(base, extra) ((uint32_t) (extra) | ((1u << (extra)) - 1) << 13 | (uint32_t) (base) << 18)
static const uint32_t lengths[LITLEN_SYMBOLS - LITERALS] = {
	STOP, L(3, 0), L(4, 0), L(5, 0), L(6, 0), L(7, 0), L(8, 0), L(9, 0), L(10, 0),
	L(11, 1), L(13, 1), L(15, 1), L(17, 1), L(19, 2), L(23, 2), L(27, 2), L(31, 2),
	L(35, 3), L(43, 3), L(51, 3), L(59, 3), L(67, 4), L(83, 4), L(99, 4), L(115, 4),
	L(131, 5), L(163, 5), L(195, 5), L(227, 5), L(258, 0),
};
#undef L
#define D(base, extra) ((uint32_t) (extra) | (uint32_t) (base) << 13 | (uint32_t) (extra) << 28)
static const uint32_t distances[DISTANCE_SYMBOLS] = {
	D(1, 0), D(2, 0), D(3, 0), D(4, 0), D(5, 1), D(7, 1), D(9, 2), D(13, 2),
	D(17, 3), D(25, 3), D(33, 4), D(49, 4), D(65, 5), D(97, 5), D(129, 6), D(193, 6),
	D(257, 7), D(385, 7), D(513, 8), D(769, 8), D(1025, 9), D(1537, 9), D(2049, 10), D(3073, 10),
	D(4097, 11), D(6145, 11), D(8193, 12), D(12289, 12), D(16385, 13), D(24577, 13), STOP, STOP,
};
#undef D

/* A codeword starts with its first bit, which is the lowest one of an index.
 * Returns the next one with as many bits, or one more bit after the last. */
INLINE unsigned
next_code(unsigned code, unsigned size)
{
	const unsigned zeros = code ^ (size - 1);
	if (!zeros)
		return size;
	const unsigned bit = 1u << (31 - __builtin_clz(zeros));
	return (code & (bit - 1)) | bit;
}

/* Build the tables of a complete code. The symbols are sorted by length. An
 * entry is written once for the bits of its code. Doubling the table fills
 * in all the others. */
#define BUILD(name, Entry, ENTRY) \
STEP int \
name(Entry *table, int main_bits, int limit, const uint8_t *sizes, int n) \
{ \
	uint16_t sorted[LITLEN_SYMBOLS]; \
	uint16_t count[MAX_BITS + 1] = { 0 }, at[MAX_BITS + 2]; \
	for (int i = 0; i < n; i++) \
		count[sizes[i]]++; \
	at[1] = 0; \
	unsigned space = 0; \
	for (int i = 1; i <= MAX_BITS; i++) { \
		at[i + 1] = at[i] + count[i]; \
		space = space * 2 + count[i]; \
	} \
	const int used = at[MAX_BITS + 1]; \
	for (int i = 0; i < n; i++) \
		if (sizes[i]) \
			sorted[at[sizes[i]]++] = i; \
	if (space != 1u << MAX_BITS) { \
		/* Only a code for a single symbol may leave space. */ \
		if (used > 1 || (used && !count[1])) \
			return 0; \
		for (int i = 0; i < 1 << main_bits; i++) \
			table[i] = STOP | 1; \
		for (int i = 0; used && i < 1 << main_bits; i += 2) \
			table[i] = ENTRY(sorted[0], 1); \
		return 1; \
	} \
	const uint16_t *symbol = sorted; \
	unsigned code = 0, size = 1; \
	for (int length = 1; length <= main_bits; length++) { \
		/* The last code of the shorter ones had only ones. */ \
		memcpy(table + size, table, size * sizeof(*table)); \
		size *= 2; \
		for (int k = count[length]; k; k--) { \
			const int s = *symbol++; \
			table[code] = ENTRY(s, length); \
			code = next_code(code, size); \
		} \
		if (code == size) { \
			for (; size < 1u << main_bits; size *= 2) \
				memcpy(table + size, table, size * sizeof(*table)); \
			return 1; \
		} \
	} \
	/* The codes with the same first bits share a second table. */ \
	unsigned first = 1u << main_bits, start = 0, bits = 0, prefix = ~0u; \
	for (int length = main_bits + 1; length <= MAX_BITS; length++) { \
		size *= 2; \
		for (int k = count[length]; k; k--) { \
			if ((code & ((1u << main_bits) - 1)) != prefix) { \
				prefix = code & ((1u << main_bits) - 1); \
				start = first; \
				/* Enough bits for all codes which are left here. */ \
				bits = length - main_bits; \
				for (int room = 1 << bits, more = k; (room -= more) > 0; bits++, room *= 2) \
					more = count[main_bits + bits + 1]; \
				first += 1u << bits; \
				if (first > (unsigned) limit) \
					return 0; \
				table[prefix] = SECOND | main_bits | bits << 8 | start << 16; \
			} \
			const int s = *symbol++; \
			for (unsigned i = code >> main_bits; i < 1u << bits; i += 1u << (length - main_bits)) \
				table[start + i] = ENTRY(s, length - main_bits); \
			code = next_code(code, size); \
		} \
	} \
	return 1; \
}

/* read_symbols keeps the next bits above two others. */
enum { SCALE = 2 };
#define LITLEN_ENTRY(s, n) (s < LITERALS ? LITERAL | 1 << 24 | s << 8 | (n) : \
	s < 286 ? lengths[s - LITERALS] + (n) + ((uint32_t) (n + SCALE) << 8) : STOP | 1)
#define DISTANCE_ENTRY(s, n) (distances[s] + (n) + ((uint32_t) (n + SCALE) << 8))
#define SIZE_ENTRY(s, n) ((s) << 8 | (n))
BUILD(build_litlen, uint32_t, LITLEN_ENTRY)
BUILD(build_distances, uint32_t, DISTANCE_ENTRY)
BUILD(build_sizes, uint16_t, SIZE_ENTRY)

/* Combine two literals if the main table has enough bits for both. The
 * second one is at a lower index, which is still unchanged. */
STEP void
pair_literals(uint32_t *table)
{
	for (unsigned i = 1 << MAIN_BITS; i--;) {
		const uint32_t a = table[i], b = table[i >> (a & 31)];
		const uint32_t both = (a & 0xffff) + (b & 63) + ((b & 0xff00) << 8) + (LITERAL | 2 << 24);
		const int fits = ((int32_t) (a & b) < 0) & ((both & 63) <= MAIN_BITS);
		table[i] = fits ? both : a;
	}
}

/* ---- Blocks ---- */

INLINE uint64_t
load64(const uint8_t *p)
{
	uint64_t x;
	memcpy(&x, p, 8);
	return x;
}

INLINE uint64_t
rotate_right(uint64_t x, unsigned n)
{
	return x >> (n & 63) | x << (-n & 63);
}

/* Go on to the first byte with unused bits. Only the last six bits of used
 * count. Those above hold garbage. */
#define ADVANCE() (in += (used & 63) >> 3, used &= 7)
#define DROP(n) (bits >>= (n) & 63, used += (n))

/* Read what a block starts with. It may reach past the end of the input,
 * where it finds zeros, or return 0 for an error there. */
STEP int
read_head(ZlibReader *z, size_t size)
{
	static const uint8_t order[19] = { 16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15 };
	const uint8_t *in = z->in;
	uint64_t bits;
	unsigned used = z->used;
	uint8_t sizes[LITLEN_SYMBOLS + DISTANCE_SYMBOLS + 138];
	uint16_t table[128];
	int ok = 0, litlen = LITLEN_SYMBOLS, distances = DISTANCE_SYMBOLS;
	/* At least 57 bits */
#define REFILL() (ADVANCE(), bits = load64(in) >> used)
#define TAKE(n) ({ const unsigned t_ = bits & ((1u << (n)) - 1); DROP(n); t_; })
	REFILL();
	z->last = TAKE(1);
	const unsigned type = TAKE(2);
	if (type == 0) {
		DROP(-used & 7);
		z->stored = TAKE(16);
		ok = (z->stored ^ TAKE(16)) == 0xffff;
		z->state = STORED;
		goto done;
	}
	if (type == 3)
		goto done;
	z->state = CODES;
	if (type == 1) {
		memset(sizes, 8, 144);
		memset(sizes + 144, 9, 112);
		memset(sizes + 256, 7, 24);
		memset(sizes + 280, 8, 8);
		memset(sizes + LITLEN_SYMBOLS, 5, DISTANCE_SYMBOLS);
	}
	else {
		litlen = 257 + TAKE(5);
		distances = 1 + TAKE(5);
		const int listed = 4 + TAKE(4), n = litlen + distances;
		if (litlen > 286)
			goto done;
		memset(sizes, 0, 19);
		for (int i = 0; i < listed; i++) {
			REFILL();
			sizes[order[i]] = TAKE(3);
		}
		if (!build_sizes(table, 7, 128, sizes, 19))
			goto done;
		for (int i = 0; i < n;) {
			if (in > z->end)
				goto done;
			REFILL();
			/* Each symbol has at most 14 bits. */
			for (int k = 0; k < 4 && i < n; k++) {
				const unsigned entry = table[bits & 127], symbol = entry >> 8;
				if (entry & STOP)
					goto done;
				DROP(entry & 7);
				if (symbol < 16) {
					sizes[i++] = symbol;
					continue;
				}
				if (symbol == 16 && !i)
					goto done;
				const int run = symbol == 16 ? 3 + TAKE(2) : symbol == 17 ? 3 + TAKE(3) : 11 + TAKE(7);
				memset(sizes + i, symbol == 16 ? sizes[i - 1] : 0, run);
				i += run;
				if (i > n)
					goto done;
			}
		}
		/* The end of the block needs a code. */
		if (!sizes[LITERALS])
			goto done;
	}
	own_tables(z);
	ok = build_litlen(tables.litlen, MAIN_BITS, LITLEN_ROOM, sizes, litlen) &&
		build_distances(tables.distance, DISTANCE_BITS, DISTANCE_ROOM, sizes + litlen, distances);
	if (ok && size >= PAIRS_FROM)
		pair_literals(tables.litlen);
#undef REFILL
#undef TAKE
done:
	ADVANCE();
	z->in = in;
	z->used = used;
	return ok;
}

/* Copy a match which overlaps itself within a vector. */
static __attribute__((noinline)) void
repeat(uint8_t *out, unsigned distance, unsigned length)
{
#define R(d) { 0, 1 % d, 2 % d, 3 % d, 4 % d, 5 % d, 6 % d, 7 % d, 8 % d, 9 % d, \
	10 % d, 11 % d, 12 % d, 13 % d, 14 % d, 15 % d }
	static const uint8_t index[16][16] = {
		{ 0 }, R(1), R(2), R(3), R(4), R(5), R(6), R(7), R(8), R(9), R(10), R(11), R(12), R(13), R(14), R(15),
	};
#undef R
	static const uint8_t steps[16] = { 0, 16, 16, 15, 16, 15, 12, 14, 16, 9, 10, 11, 12, 13, 14, 15 };
	const vec pattern = wasm_i8x16_swizzle(wasm_v128_load(out - distance), wasm_v128_load(index[distance]));
	const unsigned step = steps[distance];
	for (unsigned i = 0; i < length; i += step)
		wasm_v128_store(out + i, pattern);
}

/* Decode until the output reaches stop, the input reaches limit, or the
 * block ends. A step reads STEP_BYTES at most. Returns 0 for an error. */
STEP int
read_symbols(ZlibReader *z, const uint8_t *limit, const uint8_t *start, uint8_t **output, const uint8_t *stop)
{
	const uint8_t *in = z->in;
	uint8_t *out = *output;
	unsigned used = z->used;
	int ok = 1;
	/* The two lowest bits are garbage. This makes the bits to read next
	 * the offset of an entry. At least 57 of them are left at first. */
	uint64_t bits;
#define REFILL() (ADVANCE(), bits = rotate_right(load64(in), used - SCALE))
#define LOOK_UP(table, bits, n) (*(const uint32_t *) ((const uint8_t *) (table) + ((bits) & ((1 << (n)) - 1) << SCALE)))
	/* Every look-up waits for the one before. In V8, 32-bit shifts take
	 * one instruction less than others, so this doesn't wait for DROP. */
#define DROP_AND_LOOK_UP(table, n) ({ \
	const uint32_t next_ = LOOK_UP(table, (uint32_t) bits >> (entry & 31), n); \
	DROP(entry); \
	next_; \
})
#define PUT_LITERALS() do { \
	const uint16_t two_ = entry >> 8; \
	memcpy(out, &two_, 2); \
	out += entry >> 24 & 3; \
	entry = DROP_AND_LOOK_UP(tables.litlen, MAIN_BITS); \
} while (0)

	REFILL();
	uint32_t entry = LOOK_UP(tables.litlen, (uint32_t) bits, MAIN_BITS);
	for (;;) {
		/* An entry is read before a refill, so it doesn't wait for that. */
		if ((int32_t) entry < 0) {
			PUT_LITERALS();
			if ((int32_t) entry < 0) {
				PUT_LITERALS();
				if ((int32_t) entry < 0) {
					PUT_LITERALS();
					if ((int32_t) entry < 0)
						PUT_LITERALS();
					goto next;
				}
			}
		}
		if (__builtin_expect(entry & (SECOND | STOP), 0)) {
			if (entry & SECOND) {
				const uint32_t *table = tables.litlen + (entry >> 16);
				const int n = entry >> 8 & 31;
				entry = DROP_AND_LOOK_UP(table, n);
				if ((int32_t) entry < 0) {
					PUT_LITERALS();
					goto next;
				}
			}
			if (entry & STOP) {
				DROP(entry);
				ok = entry >> 8 != 0;
				z->state = z->last ? TAIL : BLOCK;
				break;
			}
		}
		const unsigned length = (entry >> 18) + ((uint32_t) bits >> (entry >> 8 & 31) & (entry >> 13 & 31));
		entry = DROP_AND_LOOK_UP(tables.distance, DISTANCE_BITS);
		REFILL();
		if (__builtin_expect(entry & (SECOND | STOP), 0)) {
			if (entry & SECOND) {
				const uint32_t *table = tables.distance + (entry >> 16);
				const int n = entry >> 8 & 31;
				entry = DROP_AND_LOOK_UP(table, n);
			}
			if (entry & STOP) {
				ok = 0;
				break;
			}
		}
		const unsigned distance = (entry >> 13 & 0x7fff) + ((uint32_t) bits >> (entry >> 8 & 31) & ((1u << (entry >> 28)) - 1));
		DROP(entry);
		entry = LOOK_UP(tables.litlen, (uint32_t) bits, MAIN_BITS);
		if (__builtin_expect(distance > (size_t) (out - start), 0)) {
			ok = 0;
			break;
		}
		if (__builtin_expect(distance < 16, 0))
			repeat(out, distance, length);
		else {
			const uint8_t *from = out - distance;
			wasm_v128_store(out, wasm_v128_load(from));
			wasm_v128_store(out + 16, wasm_v128_load(from + 16));
			for (unsigned i = 32; __builtin_expect(i < length, 0); i += 32) {
				wasm_v128_store(out + i, wasm_v128_load(from + i));
				wasm_v128_store(out + i + 16, wasm_v128_load(from + i + 16));
			}
		}
		out += length;
	next:
		if (out >= stop || in >= limit)
			break;
		REFILL();
	}
	ADVANCE();
	z->in = in;
	z->used = used;
	*output = out;
	return ok;
}

/* ---- The stream ---- */

/* Continue in the kept bytes, with zeros behind them. */
static void
keep_rest(ZlibReader *z)
{
	const size_t n = z->end - z->in;
	memmove(z->kept, z->in, n);
	memset(z->kept + n, 0, STEP_BYTES);
	z->in = z->kept;
	z->end = z->kept + n;
}

void
zlib_input(ZlibReader *z, const uint8_t *in, size_t size)
{
	const size_t kept = z->end - z->in, n = size < KEPT - kept ? size : KEPT - kept;
	if (!kept) {
		z->in = in;
		z->end = in + size;
		return;
	}
	memcpy(z->kept + kept, in, n);
	memset(z->kept + kept + n, 0, STEP_BYTES);
	z->end = z->kept + kept + n;
	z->seam = z->kept + kept;
	z->part = n < size ? in : NULL;
	z->part_end = in + size;
}

size_t
zlib_left(const ZlibReader *z)
{
	return z->part ? z->part_end - z->part + (z->seam - z->in) : z->end - z->in;
}

int
zlib_read(ZlibReader *z, const uint8_t *start, uint8_t **out, uint8_t *stop)
{
	int result = -1;
	if (z->state == CODES && owner != z) {
		own_tables(z);
		tables = z->tables;
	}
	while (result < 0) {
		if (z->state == TAIL && z->used) {
			z->in++;
			z->used = 0;
		}
		if (z->part && z->in >= z->seam) {
			z->in = z->part + (z->in - z->seam);
			z->end = z->part_end;
			z->part = NULL;
		}
		const size_t have = z->end - z->in;
		if (*out >= stop && (z->state == CODES || z->state == STORED)) {
			result = ZLIB_FULL;
			break;
		}
		switch (z->state) {
		case HEAD:
			if (have < 2)
				result = ZLIB_MORE;
			else if ((z->in[0] & 15) != 8 || z->in[0] >> 4 > 7 || z->in[1] & 32 || (z->in[0] << 8 | z->in[1]) % 31)
				result = ZLIB_ERROR;
			else {
				z->in += 2;
				z->state = BLOCK;
			}
			break;
		case BLOCK:
		case CODES: {
			if (z->state == CODES && (z->part || have >= STEP_BYTES)) {
				if (!read_symbols(z, z->part ? z->seam : z->end - STEP_BYTES + 1, start, out, stop))
					result = ZLIB_ERROR;
				break;
			}
			/* Try this again with more input if there is too little. */
			if (!z->part && have < HEAD_BYTES)
				keep_rest(z);
			const uint8_t *const in = z->in;
			uint8_t *const last = *out;
			const unsigned used = z->used;
			const int state = z->state;
			const int ok = state == BLOCK ? read_head(z, zlib_left(z)) : read_symbols(z, in + 1, start, out, last + 1);
			if (z->in + (z->used > 0) > z->end || (!ok && z->end - in < (state == BLOCK ? HEAD_BYTES : STEP_BYTES))) {
				z->in = in;
				z->used = used;
				z->state = state;
				*out = last;
				result = ZLIB_MORE;
			}
			else if (!ok)
				result = ZLIB_ERROR;
			break;
		}
		case STORED: {
			size_t n = z->stored < have ? z->stored : have;
			if (n > (size_t) (stop - *out))
				n = stop - *out;
			memcpy(*out, z->in, n);
			z->in += n;
			*out += n;
			z->stored -= n;
			if (!z->stored)
				z->state = z->last ? TAIL : BLOCK;
			else if (!n)
				result = ZLIB_MORE;
			break;
		}
		case TAIL:
			if (have < 4) {
				result = ZLIB_MORE;
				break;
			}
			z->in += 4;
			z->state = DONE;
			break;
		case DONE:
			result = ZLIB_END;
		}
	}
	if (result == ZLIB_MORE)
		keep_rest(z);
	return result;
}
