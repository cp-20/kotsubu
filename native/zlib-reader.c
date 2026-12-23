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
	/* What a step of read_symbols or read_tokens can read, and read_head.
	 * A block starts with at most 17 + 19 * 3 + 318 * 7 bits, and 7 more
	 * for a run. */
	STEP_BYTES = 24, HEAD_BYTES = 289 + STEP_BYTES,
	KEPT = 2 * HEAD_BYTES,
	TOKEN_BITS = 11,
	/* A block with so much output gets the table of tokens. Building it
	 * takes as long as this did, so a short one can't cost much more. */
	TOKENS_FROM = 2048,
};

/* Entries of both tables. The first six bits are how many bits a symbol has
 * together with its extra bits. The rest is, for
 * - a literal: LITERAL, and the byte from bit 8.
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

/* The symbols of a code, sorted by the length of their codewords */
typedef struct {
	uint16_t end[MAX_BITS + 1];    /* of those with so many bits */
	uint16_t symbol[LITLEN_SYMBOLS], word[LITLEN_SYMBOLS];
} Codes;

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
	enum { NO_TOKENS, LISTED, BUILT } tokens;
	size_t early;                  /* output of this block until the tokens are built */
	size_t reach;                  /* how far back its matches can start */
};

/* A fixed address makes each look-up faster. */
static Tables tables;
static Codes litlen_codes, distance_codes;
static uint64_t tokens[(1 << TOKEN_BITS) + 2] __attribute__((aligned(16)));
static ZlibReader *owner;      /* all of these belong to its block */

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
	if (owner && owner != z && owner->state == CODES) {
		owner->tables = tables;
		owner->tokens = NO_TOKENS;
	}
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

/* Build the tables of a complete code. An entry is written once for the bits
 * of its codeword. Doubling the table fills in all the others. */
#define BUILD(name, Entry, ENTRY) \
STEP int \
name(Entry *table, int main_bits, int limit, Codes *codes, const uint8_t *sizes, int n) \
{ \
	uint16_t count[MAX_BITS + 1] = { 0 }, *const end = codes->end; \
	for (int i = 0; i < n; i++) \
		count[sizes[i]]++; \
	unsigned space = 0; \
	end[0] = end[1] = 0; \
	for (int i = 1; i <= MAX_BITS; i++) { \
		if (i < MAX_BITS) \
			end[i + 1] = end[i] + count[i]; \
		space = space * 2 + count[i]; \
	} \
	for (int i = 0; i < n; i++) \
		if (sizes[i]) \
			codes->symbol[end[sizes[i]]++] = i; \
	const uint16_t *symbol = codes->symbol; \
	uint16_t *word = codes->word; \
	if (space != 1u << MAX_BITS) { \
		/* Only a code for a single symbol may leave space. */ \
		const int used = end[MAX_BITS]; \
		if (used > 1 || (used && !count[1])) \
			return 0; \
		for (int i = 0; i < 1 << main_bits; i++) \
			table[i] = STOP | 1; \
		for (int i = 0; used && i < 1 << main_bits; i += 2) \
			table[i] = ENTRY(symbol[0], 1); \
		word[0] = 0; \
		return 1; \
	} \
	unsigned code = 0, size = 1; \
	for (int length = 1; length <= main_bits; length++) { \
		/* The last code of the shorter ones had only ones. */ \
		memcpy(table + size, table, size * sizeof(*table)); \
		size *= 2; \
		for (int k = count[length]; k; k--) { \
			const int s = *symbol++; \
			*word++ = code; \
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
			*word++ = code; \
			for (unsigned i = code >> main_bits; i < 1u << bits; i += 1u << (length - main_bits)) \
				table[start + i] = ENTRY(s, length - main_bits); \
			code = next_code(code, size); \
		} \
	} \
	return 1; \
}

/* read_symbols keeps the next bits above two others. */
enum { SCALE = 2 };
#define LITLEN_ENTRY(s, n) (s < LITERALS ? LITERAL | s << 8 | (n) : \
	s < 286 ? lengths[s - LITERALS] + (n) + ((uint32_t) (n + SCALE) << 8) : STOP | 1)
#define DISTANCE_ENTRY(s, n) (distances[s] + (n) + ((uint32_t) (n + SCALE) << 8))
#define SIZE_ENTRY(s, n) ((s) << 8 | (n))
BUILD(build_litlen, uint32_t, LITLEN_ENTRY)
BUILD(build_distances, uint32_t, DISTANCE_ENTRY)
BUILD(build_sizes, uint16_t, SIZE_ENTRY)

/* ---- Tokens ---- */

/* A token is what one look-up in another table can tell: a complete match, or
 * one or two literals. An entry has
 * - the number of all bits from bit 0, with the extra bits of the distance
 * - how many bytes come out, from bit 8
 * - a mask for the extra bits from bit 16, and where they start from bit 32
 * - the least distance from bit 48, or WORDS and the literals.
 * All other matches are RARE. Then, this is about their length alone, and the
 * least length is at bit 48. All numbers are 0 if its codeword is too long,
 * and for what is no match either. */
enum { RARE = 1 << 6, WORDS = 1 << 7 };
enum {
	/* The next bits are above three others. */
	TOKEN_SCALE = 3,
	/* A match has one vector at most, and doesn't overlap itself. */
	TOKEN_BYTES = 16,
};

INLINE uint64_t
token(unsigned flags, unsigned bits, unsigned extra, unsigned value, unsigned length)
{
	return flags | (bits + extra) | length << 8 | ((1u << extra) - 1) << 16 |
		(uint64_t) (bits + TOKEN_SCALE) << 32 | (uint64_t) value << 48;
}

/* Like the other tables, this one is doubled for each further bit. */
STEP void
build_tokens(void)
{
	const uint16_t *const symbol = litlen_codes.symbol, *const word = litlen_codes.word;
	const uint16_t *const end = litlen_codes.end;
	uint16_t literals[TOKEN_BITS + 1];      /* where those with so many bits end */
	struct { unsigned word, bits, length; } usual[TOKEN_BYTES];
	int count = 0;
	tokens[0] = RARE;
	for (int bits = 1; bits <= TOKEN_BITS; bits++) {
		memcpy(tokens + (1 << (bits - 1)), tokens, sizeof(*tokens) << (bits - 1));
		/* One symbol. The literals are in front of the others. */
		int i = end[bits - 1];
		for (; i < end[bits] && symbol[i] < LITERALS; i++)
			tokens[word[i]] = token(WORDS, bits, 0, symbol[i], 1);
		literals[bits] = i;
		for (; i < end[bits]; i++) {
			if (symbol[i] == LITERALS || symbol[i] >= 286)
				continue;
			const uint32_t entry = lengths[symbol[i] - LITERALS];
			const unsigned extra = entry & 31, length = entry >> 18;
			tokens[word[i]] = token(RARE, bits, extra, length, 0);
			for (unsigned k = 0; k < 1u << extra && length + k <= TOKEN_BYTES; k++) {
				usual[count].word = word[i] | k << bits;
				usual[count].bits = bits + extra;
				usual[count++].length = length + k;
			}
		}
		/* Two literals */
		for (int first = 1; first < bits; first++)
			for (int a = end[first - 1]; a < literals[first]; a++) {
				const uint64_t entry = token(WORDS, bits, 0, symbol[a], 2);
				for (int b = end[bits - first - 1]; b < literals[bits - first]; b++)
					tokens[word[a] | word[b] << first] = entry | (uint64_t) symbol[b] << 56;
			}
		/* A length and a distance */
		for (int a = 0; a < count; a++) {
			const int first = usual[a].bits, rest = bits - first;
			for (int b = rest > 0 ? distance_codes.end[rest - 1] : 0; rest > 0 && b < distance_codes.end[rest]; b++) {
				const uint32_t entry = distances[distance_codes.symbol[b]];
				const unsigned distance = entry >> 13 & 0x7fff;
				if (!(entry & STOP) && usual[a].length <= distance)
					tokens[usual[a].word | distance_codes.word[b] << first] = token(0, bits, entry >> 28, distance, usual[a].length);
			}
		}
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
read_head(ZlibReader *z)
{
	static const uint8_t order[19] = { 16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15 };
	const uint8_t *in = z->in;
	uint64_t bits;
	unsigned used = z->used;
	uint8_t sizes[LITLEN_SYMBOLS + DISTANCE_SYMBOLS + 138];
	uint16_t table[128];
	int ok = 0, litlen = LITLEN_SYMBOLS, distant = DISTANCE_SYMBOLS;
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
		distant = 1 + TAKE(5);
		const int listed = 4 + TAKE(4), n = litlen + distant;
		if (litlen > 286)
			goto done;
		memset(sizes, 0, 19);
		for (int i = 0; i < listed; i++) {
			REFILL();
			sizes[order[i]] = TAKE(3);
		}
		Codes codes;
		if (!build_sizes(table, 7, 128, &codes, sizes, 19))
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
	ok = build_litlen(tables.litlen, MAIN_BITS, LITLEN_ROOM, &litlen_codes, sizes, litlen) &&
		build_distances(tables.distance, DISTANCE_BITS, DISTANCE_ROOM, &distance_codes, sizes + litlen, distant);
	z->tokens = LISTED;
	z->early = TOKENS_FROM;
	/* The last code for a distance has the longest ones. */
	while (distant && (!sizes[litlen + distant - 1] || distances[distant - 1] & STOP))
		distant--;
	const uint32_t last = distant ? distances[distant - 1] : 0;
	z->reach = distant ? (last >> 13 & 0x7fff) + (1u << (last >> 28)) - 1 : 0;
#undef REFILL
#undef TAKE
done:
	ADVANCE();
	z->in = in;
	z->used = used;
	return ok;
}

/* For matches which overlap themselves within a vector: which of its bytes to
 * repeat for each distance, and how far the next vector is, a multiple of it */
static const uint8_t repeated[16][16] __attribute__((aligned(16))) = {
#define R(d) { 0, 1 % d, 2 % d, 3 % d, 4 % d, 5 % d, 6 % d, 7 % d, 8 % d, 9 % d, \
	10 % d, 11 % d, 12 % d, 13 % d, 14 % d, 15 % d }
	{ 0 }, R(1), R(2), R(3), R(4), R(5), R(6), R(7), R(8), R(9), R(10), R(11), R(12), R(13), R(14), R(15),
#undef R
};
static const uint8_t steps[16] = { 0, 16, 16, 15, 16, 15, 12, 14, 16, 9, 10, 11, 12, 13, 14, 15 };

/* Copy a match. This writes up to 31 bytes more. */
INLINE void
copy(uint8_t *out, unsigned distance, unsigned length)
{
	const uint8_t *from = out - distance;
	const uint8_t *const end = out + length;
	if (distance >= 16) {
		_Pragma("clang loop unroll(disable)")
		do {
			wasm_v128_store(out, wasm_v128_load(from));
			wasm_v128_store(out + 16, wasm_v128_load(from + 16));
			out += 32;
			from += 32;
		} while (out < end);
		return;
	}
	const vec pattern = wasm_i8x16_swizzle(wasm_v128_load(from), wasm_v128_load(repeated[distance]));
	const unsigned step = steps[distance];
	_Pragma("clang loop unroll(disable)")
	do
		wasm_v128_store(out, pattern);
	while ((out += step) < end);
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
#define PUT_LITERAL() do { \
	*out++ = entry >> 8; \
	entry = DROP_AND_LOOK_UP(tables.litlen, MAIN_BITS); \
} while (0)

	REFILL();
	uint32_t entry = LOOK_UP(tables.litlen, (uint32_t) bits, MAIN_BITS);
	for (;;) {
		/* An entry is read before a refill, so it doesn't wait for that. */
		if ((int32_t) entry < 0) {
			PUT_LITERAL();
			if ((int32_t) entry < 0) {
				PUT_LITERAL();
				if ((int32_t) entry < 0) {
					PUT_LITERAL();
					if ((int32_t) entry < 0)
						PUT_LITERAL();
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
					PUT_LITERAL();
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
		copy(out, distance, length);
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

/* The steps for the usual tokens have as few instructions as possible in
 * assembly. The tests with sanitizers see what the C code does instead. */
#if __has_feature(address_sanitizer)
/* Add bytes above the bits which are left. All 61 bits are right then, but
 * those of incomplete bytes are not counted. */
#define FILL() (bits |= load64(in) << (have & 63), in += ((have & 63) ^ 63) >> 3, have |= 56)
#define LOOK_AT_TOKEN() (at = (uint32_t) bits & ((1 << TOKEN_BITS) - 1) << TOKEN_SCALE, entry = tokens[at >> TOKEN_SCALE])
#define PUT_TOKEN() do { \
	const unsigned extra_ = (uint32_t) bits >> (entry >> 32 & 31) & (uint32_t) entry >> 16; \
	const uint8_t *const from_ = entry & WORDS ? (const uint8_t *) tokens + at + 6 : out - (entry >> 48) - extra_; \
	wasm_v128_store(out, wasm_v128_load(from_)); \
	out += entry >> 8 & 31; \
	DROP(entry); \
} while (0)
#else
#define FILL() __asm__ volatile( \
	GET "%[bits]\n" GET "%[in]\ni64.load 0:p2align=0\n" GET "%[have]\ni64.shl\ni64.or\n" SET "%[bits]\n" \
	GET "%[in]\n" GET "%[have]\ni32.wrap_i64\ni32.const 63\ni32.xor\ni32.const 3\ni32.shr_u\ni32.const 7\ni32.and\ni32.add\n" SET "%[in]\n" \
	GET "%[have]\ni64.const 56\ni64.or\n" SET "%[have]\n" \
	: [bits] "+r"(bits), [in] "+r"(in), [have] "+r"(have) : : "memory")
#define LOOK_AT_TOKEN() __asm__ volatile( \
	GET "%[bits]\ni32.wrap_i64\ni32.const %[mask]\ni32.and\n" TEE "%[at]\ni64.load %[tokens]\n" SET "%[entry]\n" \
	: [at] "=r"(at), [entry] "=r"(entry) \
	: [bits] "r"(bits), [mask] "i"(((1 << TOKEN_BITS) - 1) << TOKEN_SCALE), [tokens] "i"(tokens))
/* V8 checks an address only once for loads which end at the same byte. */
#define PUT_TOKEN() do { \
	uint32_t extra_, from_; \
	__asm__ volatile( \
		GET "%[bits]\ni32.wrap_i64\n" GET "%[at]\ni32.load %[start]\ni32.shr_u\n" \
		GET "%[entry]\ni32.wrap_i64\ni32.const 16\ni32.shr_u\ni32.and\n" SET "%[extra]\n" \
		GET "%[bits]\n" GET "%[entry]\ni64.shr_u\n" SET "%[bits]\n" \
		GET "%[at]\ni32.const %[value]\ni32.add\n" \
		GET "%[out]\n" GET "%[at]\ni32.load16_u %[value]\ni32.sub\n" GET "%[extra]\ni32.sub\n" \
		GET "%[entry]\ni32.wrap_i64\ni32.const %[words]\ni32.and\ni32.select\n" SET "%[from]\n" \
		GET "%[out]\n" GET "%[from]\nv128.load 0:p2align=0\nv128.store 0:p2align=0\n" \
		GET "%[entry]\ni32.wrap_i64\ni32.const 8\ni32.shr_u\ni32.const 31\ni32.and\n" GET "%[out]\ni32.add\n" SET "%[out]\n" \
		GET "%[have]\n" GET "%[entry]\ni64.sub\n" SET "%[have]\n" \
		: [bits] "+r"(bits), [have] "+r"(have), [out] "+r"(out), [extra] "=&r"(extra_), [from] "=&r"(from_) \
		: [entry] "r"(entry), [at] "r"(at), [start] "i"((const uint8_t *) tokens + 4), \
			[value] "i"((const uint8_t *) tokens + 6), [words] "i"(WORDS) \
		: "memory"); \
} while (0)
#endif

/* Like read_symbols, but this also stops in front of the end of the block.
 * No match may be able to start before the output does. A call for the rare
 * tokens would slow down the others: their variables had to be in memory. */
STEP int
read_tokens(ZlibReader *z, const uint8_t *limit, uint8_t **output, const uint8_t *stop)
{
	const uint8_t *in = z->in;
	uint8_t *out = *output;
	int ok = 1;
	/* Three bits of garbage, and then the next ones. The last six bits of
	 * `have` count both. Those above hold garbage. */
	uint64_t bits = (uint64_t) (*in++ >> z->used) << TOKEN_SCALE, have = TOKEN_SCALE + 8 - z->used, entry;
	uint32_t at;
#undef DROP
#define DROP(n) (bits >>= (n) & 63, have -= (n))
	FILL();
	while (out < stop && in < limit) {
		/* A token has at most 24 bits, and a rare one 48. So there are
		 * always enough of them for the next look-up. The processor
		 * adds others while it waits for that. */
#define TOKEN(BETWEEN) \
		LOOK_AT_TOKEN(); \
		if (__builtin_expect((uint32_t) entry & RARE, 0)) \
			goto rare; \
		BETWEEN; \
		PUT_TOKEN()
		TOKEN(FILL());
		TOKEN();
		TOKEN(FILL());
		TOKEN();
#undef TOKEN
		continue;
	rare:
		FILL();
		unsigned length = (entry >> 48) + ((uint32_t) bits >> (entry >> 32 & 31) & (uint32_t) entry >> 16);
		uint32_t symbol;
		if (__builtin_expect(!length, 0)) {
			symbol = tables.litlen[bits >> TOKEN_SCALE & ((1 << MAIN_BITS) - 1)];
			if (symbol & SECOND) {
				const unsigned first = symbol >> 16, n = symbol >> 8 & 31;
				symbol = tables.litlen[first + (bits >> (TOKEN_SCALE + MAIN_BITS) & ((1 << n) - 1))];
				if (symbol & STOP)
					break;
				DROP(MAIN_BITS);
			}
			if (symbol & STOP)
				break;
			if ((int32_t) symbol < 0) {
				*out++ = symbol >> 8;
				DROP(symbol & 63);
				continue;
			}
			length = (symbol >> 18) + ((uint32_t) (bits >> (TOKEN_SCALE - SCALE)) >> (symbol >> 8 & 31) & (symbol >> 13 & 31));
			DROP(symbol & 63);
		}
		else
			DROP(entry & 63);
		symbol = tables.distance[bits >> TOKEN_SCALE & ((1 << DISTANCE_BITS) - 1)];
		if (__builtin_expect(symbol & (SECOND | STOP), 0)) {
			if (symbol & SECOND) {
				const unsigned first = symbol >> 16, n = symbol >> 8 & 31;
				DROP(DISTANCE_BITS);
				symbol = tables.distance[first + (bits >> TOKEN_SCALE & ((1 << n) - 1))];
			}
			if (symbol & STOP) {
				ok = 0;
				break;
			}
		}
		const unsigned distance = (symbol >> 13 & 0x7fff) +
			((uint32_t) (bits >> (TOKEN_SCALE - SCALE)) >> (symbol >> 8 & 31) & ((1u << (symbol >> 28)) - 1));
		DROP(symbol & 63);
		copy(out, distance, length);
		out += length;
	}
	/* These are left in front of `in`. */
	const unsigned left = (have & 63) - TOKEN_SCALE;
	z->in = in - (left + 7) / 8;
	z->used = -left & 7;
	*output = out;
	return ok;
}
#undef DROP

/* Like read_symbols, but this may also stop somewhere else. */
static int
read_codes(ZlibReader *z, const uint8_t *limit, const uint8_t *start, uint8_t **out, const uint8_t *stop)
{
	uint8_t *const before = *out;
	const size_t room = stop - before, seen = before - start;
	/* How much has to come first */
	size_t early = z->reach > seen && z->reach - seen > z->early ? z->reach - seen : z->early;
	if (z->tokens == NO_TOKENS)
		early = room;
	if (early) {
		const int ok = read_symbols(z, limit, start, out, early < room ? before + early : stop);
		const size_t done = *out - before;
		z->early -= done < z->early ? done : z->early;
		return ok;
	}
	if (z->tokens == LISTED) {
		build_tokens();
		z->tokens = BUILT;
	}
	return read_tokens(z, limit, out, stop) &&
		(*out >= stop || z->in >= limit || read_symbols(z, limit, start, out, *out + 1));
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
				if (!read_codes(z, z->part ? z->seam : z->end - STEP_BYTES + 1, start, out, stop))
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
			const int ok = state == BLOCK ? read_head(z) : read_symbols(z, in + 1, start, out, last + 1);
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
