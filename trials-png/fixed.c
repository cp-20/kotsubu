#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "../native/contracts.h"
#include "../native/simd.h"

enum {
	TOKEN_BITS = 11, DISTANCE_BITS = 8, SIZE_BITS = 7, MAX_BITS = 15,
	LITERALS = 256, SYMBOLS = 288, DISTANCES = 32,
	/* Longer codes continue in a second table. These are the largest
	 * sizes for any code, from the program enough of zlib. */
	LITLEN_ROOM = 294, DISTANCE_ROOM = 146, SIZE_ROOM = 1 << SIZE_BITS,
	/* A match in a token has one vector at most, and doesn't overlap itself. */
	TOKEN_BYTES = 16,
};

/* Entries of the tables for distances, and of the second one for literals and
 * lengths. The first six bits are how many bits a symbol has together with its
 * extra bits. The rest is, for
 * - a literal: LITERAL, and the byte from bit 8.
 * - a length: where its extra bits start from bit 8, a mask for them from
 *   bit 13, and the base from bit 18.
 * - a distance: where its extra bits start from bit 8, the base from bit 13,
 *   and how many extra bits it has from bit 28.
 * - a part of the second table: SECOND, its bits from bit 8, and its first
 *   index from bit 16. */
#define LITERAL 0x80000000u
enum { SECOND = 1 << 6, STOP = 1 << 7 };      /* the end of the block, or no code */

/* A token is what one look-up tells: a complete match, or one or two literals.
 * An entry has
 * - the number of all bits from bit 0, with the extra bits of the distance
 * - how many bytes come out, from bit 8
 * - a mask for the extra bits from bit 16, and where they start from bit 32
 * - the least distance from bit 48, or WORDS and the literals.
 * Everything else is RARE. For other matches, this is about their length alone,
 * and the least length is at bit 48. If that's 0, bits 8 and 9 tell what it is:
 * END of the block, LONG for a codeword that goes on in the second table (its
 * first index is at bit 16, and its bits at bit 32), or no codeword. */
enum { RARE = 1 << 6, WORDS = 1 << 7, END = 1 << 8, LONG = 2 << 8, KINDS = 3 << 8 };

/* The tables for the current block of one reader. A fixed address makes each
 * look-up faster. An owner of tokens means that the last reader left the
 * tables of the fixed code ready for the next one. */
static const void *owner;
static uint64_t tokens[(1 << TOKEN_BITS) + 2] __attribute__((aligned(16)));
static uint32_t distance_table[1 << DISTANCE_BITS], litlen_more[LITLEN_ROOM], distance_more[DISTANCE_ROOM];
static unsigned litlen_size, distance_size;    /* of the second tables */
static size_t reach;                   /* how far back the matches of this block can start */

/* What they are made of: the symbols of each code, sorted by the length of
 * their codewords, and those codewords. Symbols with n bits end at the index
 * end[n]. The room for symbols is a power of two to limit an index. The third
 * code is for the bits of the codewords in a block. */
enum { SORTED = 512, SIZES = 19 };
static uint16_t litlen_end[MAX_BITS + 1], litlen_symbol[SORTED], litlen_word[SYMBOLS];
static uint16_t distance_end[MAX_BITS + 1], distance_symbol[SORTED], distance_word[DISTANCES];
static uint16_t size_end[MAX_BITS + 1], size_symbol[SORTED], size_word[SIZES];
static uint32_t size_table[SIZE_ROOM];
/* For the tokens: where the literals with n bits end in the sorted symbols. And
 * all lengths which fit into a token, by their bits. The extra bits are a part
 * of the codeword here, and the length is one more than `less`. */
static uint16_t literal_end[TOKEN_BITS + 1];
static struct { uint16_t word; uint8_t less; } fits[TOKEN_BITS][TOKEN_BYTES];
static uint8_t fit_count[TOKEN_BITS];

/* What the innermost loops rely on, as they don't check it for each symbol:
 * - The second tables are inside of the table.
 * - The bits of all symbols of a step are there after one load.
 * - No match is longer than 258 bytes, and none starts further back than
 *   `reach`. */
#define LENGTH_RIGHT(base, mask) ((base) >= 3 && (base) + (mask) <= 258)
#define LITLEN_RIGHT(e, most) (!((e) & SECOND) && ((e) & 63) <= ((e) & LITERAL ? 11 : most) && \
	((e) & (LITERAL | STOP) || LENGTH_RIGHT((e) >> 18, (e) >> 13 & 31)))
#define DISTANCE_RIGHT(e, most) (!((e) & SECOND) && ((e) & 63) <= (most) && \
	((e) & STOP || (((e) >> 13 & 0x7fff) >= 1 && ((e) >> 13 & 0x7fff) + (1u << ((e) >> 28)) - 1 <= reach)))
#define SECOND_RIGHT(start, bits, most, size) ((bits) <= (most) && (start) + (1u << (bits)) <= (size))
#define DISTANCE_FIRST(e) ((e) & SECOND ? ((e) & 63) == DISTANCE_BITS && SECOND_RIGHT((e) >> 16, (e) >> 8 & 31, 7, distance_size) : DISTANCE_RIGHT(e, 21))
#define RARE_RIGHT(e) ((e) >> 48 ? ((e) & 63) <= 16 && ((e) >> 48) + ((e) >> 16 & 0xffff) <= 258 : \
	((e) & KINDS) == LONG ? SECOND_RIGHT((uint32_t) (e) >> 16, (e) >> 32 & 31, 4, litlen_size) : ((e) & 63) <= TOKEN_BITS)
#define TOKEN_RIGHT(e) ((e) & RARE ? RARE_RIGHT(e) : \
	((e) & 63) <= 24 && ((e) >> 8 & 31) >= 1 && ((e) >> 8 & 31) <= TOKEN_BYTES && \
	((e) & WORDS || ((e) >> 48) + ((e) >> 16 & 0xffff) <= reach))
/* That these tables are right as far as they are complete. The first ones grow
 * from no bits to all of them. The proofs look at any index of so many bits,
 * and at any index in the second tables. */
anything(any);
anything(litlen_k);
anything(distance_k);
#define LOWEST(bits) (any & ((1 << (bits)) - 1))
#define DISTANCE_UP_TO(bits) (reach <= ZLIB_HISTORY && DISTANCE_FIRST(distance_table[LOWEST(bits)]))
#define TOKENS_UP_TO(bits) (reach <= ZLIB_HISTORY && TOKEN_RIGHT(tokens[LOWEST(bits)]))
#define LITLEN_MORE(end) (litlen_size <= LITLEN_ROOM && whichever(litlen_k, (int) (end), LITLEN_RIGHT(litlen_more[litlen_k], 9)))
#define DISTANCE_MORE(end) (distance_size <= DISTANCE_ROOM && whichever(distance_k, (int) (end), DISTANCE_RIGHT(distance_more[distance_k], 20)))
#define SIZE_RIGHT(e) (!((e) & RUN) || (((e) >> 20 & 15) >= 3 && ((e) >> 20 & 15) <= 11))
#define SIZES_UP_TO(bits) SIZE_RIGHT(size_table[LOWEST(bits)])
#define TOKENS_RIGHT (TOKENS_UP_TO(TOKEN_BITS) && LITLEN_MORE(litlen_size))
#define DISTANCE_TABLE_RIGHT (DISTANCE_UP_TO(DISTANCE_BITS) && DISTANCE_MORE(distance_size))
#define ORDERED(end, n) every(end##_n, MAX_BITS, end[end##_n] <= end[end##_n + 1] && end[end##_n + 1] <= (n))
#define CODES_RIGHT (ORDERED(litlen_end, SYMBOLS) && ORDERED(distance_end, DISTANCES))
#define TOKEN_TABLES whole(tokens), whole(literal_end), whole(fits), whole(fit_count), whole(litlen_word)
/* What changes with the tables, and what is always true about them */
#define ZLIB_TABLES pointer(owner), reach, litlen_size, whole(litlen_more), whole(litlen_end), whole(litlen_symbol), \
	distance_size, whole(distance_table), whole(distance_more), whole(distance_end), whole(distance_symbol), whole(distance_word), \
	whole(size_table), whole(size_end), whole(size_symbol), whole(size_word), TOKEN_TABLES
#define ZLIB_TABLES_RIGHT (!owner || (CODES_RIGHT && DISTANCE_TABLE_RIGHT && TOKENS_RIGHT))
#include "../native/zlib-reader.h"

enum { HEAD, BLOCK, STORED, CODES, DONE };     /* ZlibReader.state */

ZlibReader *
zlib_new(void)
{
	ZlibReader *z = malloc(sizeof(*z));
	uint8_t *const kept = malloc(ZLIB_KEPT + ZLIB_STEP);
	if (!z || !kept) {
		free(z);
		free(kept);
		return NULL;
	}
	*z = (ZlibReader) { .kept = kept, .waits = 1 };
	return z;
}

void
zlib_free(ZlibReader *z)
{
	if (owner == z)
		owner = z->litlen == ZLIB_LITLEN ? tokens : NULL;
	free(z->kept);
	free(z);
}

void
zlib_restart(ZlibReader *z)
{
	if (owner == z)
		owner = z->litlen == ZLIB_LITLEN ? tokens : NULL;
	memset(&z->at, 0, sizeof(ZlibReader) - offsetof(ZlibReader, at));
	z->waits = 1;
}

/* ---- Tables ---- */

#define L(base, extra) ((uint32_t) (extra) | ((1u << (extra)) - 1) << 13 | (uint32_t) (base) << 18)
static const uint32_t lengths[SYMBOLS - LITERALS] = {
	STOP, L(3, 0), L(4, 0), L(5, 0), L(6, 0), L(7, 0), L(8, 0), L(9, 0), L(10, 0),
	L(11, 1), L(13, 1), L(15, 1), L(17, 1), L(19, 2), L(23, 2), L(27, 2), L(31, 2),
	L(35, 3), L(43, 3), L(51, 3), L(59, 3), L(67, 4), L(83, 4), L(99, 4), L(115, 4),
	L(131, 5), L(163, 5), L(195, 5), L(227, 5), L(258, 0), STOP, STOP,
};
#undef L
#define D(base, extra) ((uint32_t) (extra) | (uint32_t) (base) << 13 | (uint32_t) (extra) << 28)
static const uint32_t distances[DISTANCES] = {
	D(1, 0), D(2, 0), D(3, 0), D(4, 0), D(5, 1), D(7, 1), D(9, 2), D(13, 2),
	D(17, 3), D(25, 3), D(33, 4), D(49, 4), D(65, 5), D(97, 5), D(129, 6), D(193, 6),
	D(257, 7), D(385, 7), D(513, 8), D(769, 8), D(1025, 9), D(1537, 9), D(2049, 10), D(3073, 10),
	D(4097, 11), D(6145, 11), D(8193, 12), D(12289, 12), D(16385, 13), D(24577, 13), STOP, STOP,
};
#undef D

/* Look-ups in the tables that these entries are for find the next bits above two
 * others. */
enum { SCALE = 2 };

/* The entry of a symbol, if its codeword has so many bits in this table. For the
 * third code, that is a number of bits from bit 8. Other symbols are a RUN: a
 * mask for the extra bits from bit 8, how many there are from bit 16, and the
 * least length from bit 20. AGAIN is a run of the last number, others are zeros. */
enum { RUN = 1 << 6, AGAIN = 1 << 24 };
INLINE uint32_t
size_entry(unsigned symbol, unsigned bits)
PROMISE(
	needs(bits >= 1 && bits <= SIZE_BITS)
	writes()
	gives(SIZE_RIGHT(returned))
)
{
	return bits | (symbol < 16 ? symbol << 8 : RUN | (symbol == 16 ? AGAIN | 3 << 20 | 2 << 16 | 3 << 8 :
		symbol == 17 ? 3 << 20 | 3 << 16 | 7 << 8 : 11 << 20 | 7 << 16 | 127 << 8));
}

INLINE uint32_t
litlen_entry(unsigned symbol, unsigned bits)
PROMISE(
	needs(bits >= 1 && bits <= MAX_BITS - TOKEN_BITS)
	writes()
	gives(LITLEN_RIGHT(returned, bits + 5))
)
{
	return symbol < LITERALS ? LITERAL | symbol << 8 | bits :
		symbol < 286 ? lengths[symbol - LITERALS] + bits + ((bits + SCALE) << 8) : STOP | 1;
}

INLINE uint32_t
distance_entry(unsigned symbol, unsigned bits)
PROMISE(
	needs(bits >= 1 && bits <= DISTANCE_BITS && reach <= ZLIB_HISTORY)
	writes(reach)
	gives(reach >= before(reach) && reach <= ZLIB_HISTORY && DISTANCE_RIGHT(returned, bits + 13))
)
{
	const uint32_t entry = distances[symbol & 31];
	const unsigned farthest = (entry >> 13 & 0x7fff) + (1u << (entry >> 28)) - 1;
	if (reach < farthest)
		reach = farthest;
	return entry + bits + ((bits + SCALE) << 8);
}

/* All codewords */
#define SUM(count) (count[1] + count[2] + count[3] + count[4] + count[5] + count[6] + count[7] + count[8] + \
	count[9] + count[10] + count[11] + count[12] + count[13] + count[14] + count[15])

/* How many codewords have so many bits? */
INLINE void
count_sizes(uint16_t *count, const uint8_t *sizes, int n)
PROMISE(
	needs(object(count, sizeof(uint16_t) * (MAX_BITS + 1)) && n >= 0 && n <= SYMBOLS && object(sizes, n))
	writes(whole(count))
	gives(SUM(count) <= n)
)
{
	memset(count, 0, sizeof(uint16_t) * (MAX_BITS + 1));
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, whole(count))
		keeps(i >= 0 && i <= n && SUM(count) <= i)
		lessens(n - i)
	)
		count[sizes[i] & MAX_BITS]++;
}

/* Sort the symbols of a code. Returns whether it is complete. Only one for a
 * single symbol may be incomplete, with a codeword of one bit. This reads the
 * sizes 32 at a time.
 * Proof: unwind sort_symbols.0:16 */
STEP int
sort_symbols(uint16_t *end, uint16_t *symbol, const uint8_t *sizes, int n)
PROMISE(
	needs(object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && object(symbol, sizeof(uint16_t) * SORTED))
	needs(n >= 0 && n <= SYMBOLS && object(sizes, (n + 31) / 32 * 32))
	writes(whole(end), whole(symbol))
	gives(ORDERED(end, n))
)
{
	uint16_t count[MAX_BITS + 1], next[MAX_BITS + 1];
	unsigned space = 0;
	count_sizes(count, sizes, n);
	end[0] = 0;
	for (int i = 1; i <= MAX_BITS; i++) {
		next[i] = end[i - 1];
		end[i] = end[i - 1] + count[i];
		space = space * 2 + count[i];
	}
	for (int i = 0; i < n; i += 32)
	LOOP(writes(i, whole(next), whole(symbol)) keeps(i >= 0 && i <= (n + 31) / 32 * 32 && i % 32 == 0) lessens(n + 32 - i)) {
#define USED(at) wasm_i8x16_bitmask(wasm_i8x16_gt(wasm_v128_load(sizes + (at)), wasm_i8x16_const_splat(0)))
		uint32_t used = USED(i) | (uint32_t) USED(i + 16) << 16;
#undef USED
		if (n - i < 32)
			used &= (1u << (n - i)) - 1;
		for (; used; used &= used - 1)
		LOOP(writes(used, whole(next), whole(symbol)) lessens(used)) {
			const int k = i + __builtin_ctz(used);
			symbol[next[sizes[k] & MAX_BITS]++ & (SORTED - 1)] = k;
		}
	}
	return space == 1 << MAX_BITS || !end[MAX_BITS] || (end[MAX_BITS] == 1 && end[1]);
}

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

/* Append a copy of the first entries of a table. The proofs can't follow a
 * memcpy() of so many bytes. They and the tests with sanitizers see a loop
 * which reads and writes the same ones. */
#if __has_feature(address_sanitizer)
#define COPY_ENTRIES(table, size, ...) \
	for (int i = 0; i < size; i++) \
	LOOP(writes(i, whole(table)) keeps(i >= 0 && i <= size && __VA_ARGS__) lessens(size - i)) \
		table[size + i] = table[i]
#else
/* Tables start with 4 or 8 bytes. Few bytes are not worth a call of memcpy(). */
STEP void
copy_behind(void *table, size_t bytes)
{
	uint8_t *const from = table;
	if (bytes >= 1024)
		memcpy(from + bytes, from, bytes);
	else if (bytes >= 16) {
		size_t i = 0;
		_Pragma("clang loop unroll(disable)")
		do
			wasm_v128_store(from + bytes + i, wasm_v128_load(from + i));
		while ((i += 16) < bytes);
	}
	else if (bytes == 8)
		memcpy(from + 8, from, 8);
	else
		memcpy(from + 4, from, 4);
}
#define COPY_ENTRIES(table, size, ...) copy_behind(table, size * sizeof(*table))
#endif
/* One more bit for a table: the entries for both of its values are the same
 * at first. */
#define TWICE(name, table, BITS, UP_TO) \
INLINE void \
name##_twice(int bits) \
PROMISE( \
	needs(bits >= 0 && bits < BITS && UP_TO(bits)) \
	writes(whole(table)) \
	gives(UP_TO(bits + 1)) \
) \
{ \
	const int size = 1 << bits; \
	COPY_ENTRIES(table, size, UP_TO(bits) && (LOWEST(bits + 1) >= size + i || UP_TO(bits + 1))); \
}

/* Build the first table of a sorted code. An entry is written once for the
 * bits of its codeword, and doubling the table fills in all the others. The
 * names of its functions and arrays start with the name of the code.
 * This one writes the entries for codewords with so many bits, and returns the
 * next codeword. */
#define LEVEL(name, MOST, BITS, UP_TO, ...) \
INLINE unsigned \
name##_level(unsigned code, int bits) \
PROMISE( \
	needs(bits >= 1 && bits <= BITS && ORDERED(name##_end, MOST) && UP_TO(bits)) \
	writes(whole(name##_table), whole(name##_word), ##__VA_ARGS__) \
	gives(UP_TO(bits)) \
) \
{ \
	for (int i = name##_end[bits - 1]; i < name##_end[bits]; i++) \
	LOOP( \
		writes(i, code, whole(name##_table), whole(name##_word), ##__VA_ARGS__) \
		keeps(i >= 0 && i <= MOST && UP_TO(bits)) \
		lessens(MOST - i) \
	) \
	{ \
		name##_word[i] = code; \
		name##_table[code & ((1 << bits) - 1)] = name##_entry(name##_symbol[i], bits); \
		code = next_code(code, 1u << bits); \
	} \
	return code; \
}
#define FIRST_TABLE(name, MOST, BITS, UP_TO, KNOWN, ...) \
INLINE unsigned \
name##_first(void) \
PROMISE( \
	needs(ORDERED(name##_end, MOST) && KNOWN) \
	writes(whole(name##_table), whole(name##_word), ##__VA_ARGS__) \
	gives(UP_TO(BITS)) \
) \
{ \
	unsigned code = 0; \
	name##_table[0] = STOP | 1; \
	for (int bits = 0; bits < BITS; bits++) \
	LOOP( \
		writes(bits, code, whole(name##_table), whole(name##_word), ##__VA_ARGS__) \
		keeps(bits >= 0 && bits <= BITS && UP_TO(bits)) \
		lessens(BITS - bits) \
	) \
	{ \
		name##_twice(bits); \
		code = name##_level(code, bits + 1); \
	} \
	return code; \
}

/* How many bits have the codewords from this one on in common with the first
 * table? Returns enough bits for the rest of all which can follow. */
INLINE int
second_bits(const uint16_t *end, int i, int length, int first)
PROMISE(
	needs(object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && ORDERED(end, SYMBOLS))
	needs(first >= 1 && first < length && length <= MAX_BITS && i >= 0 && i <= end[length])
	writes()
	gives(returned >= 1 && returned <= MAX_BITS - first)
)
{
	int bits = length - first, room = 1 << bits, more = end[length] - i;
	while ((room -= more) > 0 && first + bits < MAX_BITS)
	LOOP(
		writes(bits, room, more)
		keeps(bits >= 1 && bits <= MAX_BITS - first && room >= 1 && room <= 1 << bits && more >= 0 && more <= SYMBOLS)
		lessens(MAX_BITS - bits)
	)
	{
		bits++;
		more = end[first + bits] - end[first + bits - 1];
		room *= 2;
	}
	return bits;
}

/* Append an empty table for so many bits to the second one. */
#define APPEND(name, BITS, ROOM, UP_TO, MORE) \
INLINE void \
name##_append(int bits) \
PROMISE( \
	needs(bits >= 1 && bits <= MAX_BITS - BITS && name##_size + (1u << bits) <= ROOM) \
	needs(UP_TO(BITS) && MORE(name##_size)) \
	writes(whole(name##_more), name##_size) \
	gives(UP_TO(BITS) && MORE(name##_size) && name##_size == before(name##_size) + (1u << bits)) \
) \
{ \
	const unsigned end = name##_size + (1u << bits); \
	for (unsigned i = name##_size; i < end; i++) \
	LOOP( \
		writes(i, whole(name##_more)) \
		keeps(i >= name##_size && i <= end && UP_TO(BITS) && MORE(i)) \
		lessens(end - i) \
	) \
		name##_more[i] = STOP | 1; \
	name##_size = end; \
}
/* The longer codewords with the same first bits share a part of the second
 * table. LINK(start, bits) is the entry for it in the first one. */
#define SECOND_TABLE(name, MOST, BITS, ROOM, UP_TO, MORE, first, LINK, ...) \
STEP int \
name##_second(unsigned code) \
PROMISE( \
	needs(ORDERED(name##_end, MOST) && UP_TO(BITS) && MORE(name##_size)) \
	writes(whole(first), whole(name##_more), name##_size, whole(name##_word), ##__VA_ARGS__) \
	gives(UP_TO(BITS) && MORE(name##_size)) \
) \
{ \
	const unsigned mask = (1 << BITS) - 1; \
	unsigned start = 0, bits = 0, prefix = ~0u; \
	int length = BITS + 1; \
	for (int i = name##_end[BITS]; i < name##_end[MAX_BITS]; i++) \
	LOOP( \
		writes(i, code, start, bits, prefix, length, whole(first), whole(name##_more), name##_size, whole(name##_word), ##__VA_ARGS__) \
		keeps(i >= 0 && i <= MOST && length > BITS && length <= MAX_BITS && bits <= MAX_BITS - BITS) \
		keeps(start <= name##_size && (prefix == ~0u || start + (1u << bits) <= name##_size)) \
		keeps(UP_TO(BITS) && MORE(name##_size)) \
		lessens(MOST - i) \
	) \
	{ \
		while (i >= name##_end[length]) \
		LOOP(writes(length) keeps(length > BITS && length <= MAX_BITS) lessens(MAX_BITS - length)) \
			length++; \
		if ((code & mask) != prefix) { \
			prefix = code & mask; \
			start = name##_size; \
			bits = second_bits(name##_end, i, length, BITS); \
			if (start + (1u << bits) > ROOM) \
				return 0; \
			name##_append(bits); \
			first[prefix] = LINK(start, bits); \
		} \
		const uint32_t entry = name##_entry(name##_symbol[i], length - BITS); \
		name##_word[i] = code; \
		for (unsigned k = code >> BITS; k < 1u << bits; k += 1u << (length - BITS)) \
		LOOP( \
			writes(k, whole(name##_more)) \
			keeps(UP_TO(BITS) && MORE(name##_size)) \
			lessens(k < 1u << bits ? (1u << bits) - k : 0) \
		) \
			name##_more[start + k] = entry; \
		code = next_code(code, 1u << length); \
	} \
	return 1; \
}

TWICE(size, size_table, SIZE_BITS, SIZES_UP_TO)
LEVEL(size, SIZES, SIZE_BITS, SIZES_UP_TO)
FIRST_TABLE(size, SIZES, SIZE_BITS, SIZES_UP_TO, 1)

/* Entries stay right when `reach` grows. */
TWICE(distance, distance_table, DISTANCE_BITS, DISTANCE_UP_TO)
LEVEL(distance, DISTANCES, DISTANCE_BITS, DISTANCE_UP_TO, reach)
FIRST_TABLE(distance, DISTANCES, DISTANCE_BITS, DISTANCE_UP_TO, reach <= ZLIB_HISTORY, reach)
APPEND(distance, DISTANCE_BITS, DISTANCE_ROOM, DISTANCE_UP_TO, DISTANCE_MORE)
#define DISTANCE_LINK(start, bits) (SECOND | DISTANCE_BITS | (bits) << 8 | (start) << 16)
SECOND_TABLE(distance, DISTANCES, DISTANCE_BITS, DISTANCE_ROOM, DISTANCE_UP_TO, DISTANCE_MORE, distance_table, DISTANCE_LINK, reach)

/* ---- Tokens ---- */

/* The next bits are above three others when a token is looked up. */
enum { TOKEN_SCALE = 3 };

INLINE uint64_t
token(unsigned flags, unsigned bits, unsigned extra, unsigned value, unsigned length)
PROMISE(
	needs(bits >= 1 && bits <= TOKEN_BITS && extra <= 13 && value < 1 << 16 && length <= TOKEN_BYTES)
	needs(flags == RARE ? extra <= 5 && value >= 1 && value + (1 << extra) - 1 <= 258 :
		length >= 1 && (flags == WORDS || (!flags && value + (1 << extra) - 1 <= reach)))
	writes()
	gives(TOKEN_RIGHT(returned) && (flags != WORDS || (returned & WORDS && !(returned & RARE))))
)
{
	return flags | (bits + extra) | length << 8 | ((1u << extra) - 1) << 16 |
		(uint64_t) (bits + TOKEN_SCALE) << 32 | (uint64_t) value << 48;
}

#define LITERALS_RIGHT every(literal_n, TOKEN_BITS + 1, literal_end[literal_n] <= SYMBOLS)

/* The next functions write the tokens which have exactly so many bits, those of
 * a distance not counted. This one is for single symbols, first the literals.
 * It returns the next codeword. */
static unsigned
put_symbols(unsigned code, int bits)
PROMISE(
	needs(bits >= 1 && bits <= TOKEN_BITS && CODES_RIGHT && LITERALS_RIGHT)
	needs(TOKENS_UP_TO(bits))
	writes(TOKEN_TABLES)
	gives(TOKENS_UP_TO(bits) && LITERALS_RIGHT)
)
{
	const int end = litlen_end[bits], mask = (1 << bits) - 1;
	int i = litlen_end[bits - 1];
	for (; i < end && litlen_symbol[i] < LITERALS; i++)
	LOOP(
		writes(i, code, whole(tokens), whole(litlen_word))
		keeps(i >= 0 && i <= SYMBOLS && TOKENS_UP_TO(bits))
		lessens(SYMBOLS - i)
	)
	{
		litlen_word[i] = code;
		tokens[code & mask] = token(WORDS, bits, 0, litlen_symbol[i], 1);
		code = next_code(code, 1u << bits);
	}
	literal_end[bits] = i;
	for (; i < end; i++)
	LOOP(
		writes(i, code, whole(tokens), whole(fits), whole(fit_count))
		keeps(i >= 0 && i <= SYMBOLS && TOKENS_UP_TO(bits))
		lessens(SYMBOLS - i)
	)
	{
		const uint32_t entry = lengths[litlen_symbol[i] & (SYMBOLS - LITERALS - 1)];
		const unsigned extra = entry & 31, first = bits + extra, least = entry >> 18;
		if (entry & STOP)
			tokens[code & mask] = RARE | bits | (litlen_symbol[i] == LITERALS ? END : 0);
		else {
			tokens[code & mask] = token(RARE, bits, extra, least, 0);
			for (unsigned k = 0; first < TOKEN_BITS && k < 1u << extra && least + k <= TOKEN_BYTES; k++)
			LOOP(
				writes(k, whole(fits), whole(fit_count))
				keeps(k <= 32)
				lessens(32 - k)
			)
			{
				const int n = fit_count[first]++ & (TOKEN_BYTES - 1);
				fits[first][n].word = code | k << bits;
				fits[first][n].less = least + k - 1;
			}
		}
		code = next_code(code, 1u << bits);
	}
	return code;
}

/* Two literals. The codeword of the first one has `first` bits. */
static void
put_pairs(int bits, int first)
PROMISE(
	needs(first >= 1 && first < bits && bits <= TOKEN_BITS && CODES_RIGHT && LITERALS_RIGHT)
	needs(TOKENS_UP_TO(bits))
	writes(whole(tokens))
	gives(TOKENS_UP_TO(bits))
)
{
	const int rest = bits - first, from = litlen_end[rest - 1], to = literal_end[rest], end = literal_end[first];
	if (from >= to)
		return;
	for (int a = litlen_end[first - 1]; a < end; a++)
	LOOP(
		writes(a, whole(tokens))
		keeps(a >= 0 && a <= SYMBOLS && TOKENS_UP_TO(bits))
		lessens(SYMBOLS - a)
	)
		for (int b = from; b < to; b++)
		LOOP(
			writes(b, whole(tokens))
			keeps(b >= 0 && b <= SYMBOLS && TOKENS_UP_TO(bits))
			lessens(SYMBOLS - b)
		)
			tokens[(litlen_word[a] | litlen_word[b] << first) & ((1 << bits) - 1)] =
				token(WORDS, bits, 0, (litlen_symbol[a] & 255) | (litlen_symbol[b] & 255) << 8, 2);
}

/* A length and a distance. The length with its extra bits has `first` bits. */
static void
put_matches(int bits, int first)
PROMISE(
	needs(first >= 1 && first < bits && bits <= TOKEN_BITS && CODES_RIGHT)
	needs(TOKENS_UP_TO(bits))
	writes(whole(tokens))
	gives(TOKENS_UP_TO(bits))
)
{
	const int rest = bits - first, end = distance_end[rest], count = fit_count[first];
	if (!count)
		return;
	for (int b = distance_end[rest - 1]; b < end; b++)
	LOOP(
		writes(b, whole(tokens))
		keeps(b >= 0 && b <= DISTANCES && TOKENS_UP_TO(bits))
		lessens(DISTANCES - b)
	)
	{
		const uint32_t entry = distances[distance_symbol[b] & (DISTANCES - 1)];
		const unsigned distance = entry >> 13 & 0x7fff, extra = entry >> 28;
		if (entry & STOP || distance + (1u << extra) - 1 > reach)
			continue;
		for (int a = 0; a < count; a++)
		LOOP(
			writes(a, whole(tokens))
			keeps(a >= 0 && a <= count && TOKENS_UP_TO(bits))
			lessens(count - a)
		)
		{
			const unsigned word = fits[first][a & (TOKEN_BYTES - 1)].word;
			const unsigned length = (fits[first][a & (TOKEN_BYTES - 1)].less & (TOKEN_BYTES - 1)) + 1;
			if (length <= distance)
				tokens[(word | (unsigned) distance_word[b] << first) & ((1 << bits) - 1)] = token(0, bits, extra, distance, length);
		}
	}
}

/* Like the other tables, this one is doubled for each further bit. */
TWICE(tokens, tokens, TOKEN_BITS, TOKENS_UP_TO)

/* The tables for distances have to be there. This returns the first codeword
 * which is longer than that of a token. */
STEP unsigned
build_tokens(void)
PROMISE(
	needs(CODES_RIGHT && reach <= ZLIB_HISTORY)
	writes(TOKEN_TABLES)
	gives(TOKENS_UP_TO(TOKEN_BITS))
)
{
	unsigned code = 0;
	/* No codeword has fewer bits. */
	int least = 1;
	memset(literal_end, 0, sizeof(literal_end));
	memset(fit_count, 0, sizeof(fit_count));
	tokens[0] = RARE;
	for (int bits = 1; bits <= TOKEN_BITS; bits++)
	LOOP(
		writes(bits, code, least, TOKEN_TABLES)
		keeps(bits >= 1 && bits <= TOKEN_BITS + 1 && least >= 1 && least <= bits)
		keeps(TOKENS_UP_TO(bits - 1) && LITERALS_RIGHT)
		lessens(TOKEN_BITS + 1 - bits)
	)
	{
		tokens_twice(bits - 1);
		code = put_symbols(code, bits);
		if (!litlen_end[bits])
			least = bits + 1;
		for (int first = least; first < bits; first++)
		LOOP(
			writes(first, whole(tokens))
			keeps(first >= 1 && first <= TOKEN_BITS + 1 && TOKENS_UP_TO(bits))
			lessens(TOKEN_BITS + 1 - first)
		)
		{
			put_pairs(bits, first);
			put_matches(bits, first);
		}
	}
	return code;
}

APPEND(litlen, TOKEN_BITS, LITLEN_ROOM, TOKENS_UP_TO, LITLEN_MORE)
#define LITLEN_LINK(start, bits) (RARE | LONG | (uint64_t) (start) << 16 | (uint64_t) (bits) << 32)
SECOND_TABLE(litlen, SYMBOLS, TOKEN_BITS, LITLEN_ROOM, TOKENS_UP_TO, LITLEN_MORE, tokens, LITLEN_LINK)

/* Build the tables for the block of this reader. Returns 0 if its codes are
 * not right. */
static int
own_tables(const ZlibReader *z)
PROMISE(
	needs(object(z, sizeof(ZlibReader)) && ZLIB_SIZES(z) && ZLIB_TABLES_RIGHT)
	writes(ZLIB_TABLES)
	gives(ZLIB_TABLES_RIGHT)
	gives(returned ? owner == z : owner == NULL)
)
{
	/* A dynamic code has at most 286 symbols. Only the fixed one has 288. */
	if (owner == tokens && z->litlen == ZLIB_LITLEN) {
		owner = z;
		return 1;
	}
	owner = NULL;
	reach = 0;
	litlen_size = distance_size = 0;
	if (!sort_symbols(litlen_end, litlen_symbol, z->sizes, z->litlen) ||
		!sort_symbols(distance_end, distance_symbol, z->sizes + z->litlen, z->distances))
		return 0;
	const unsigned distance = distance_first();
	if (distance_end[DISTANCE_BITS] < distance_end[MAX_BITS] && !distance_second(distance))
		return 0;
	const unsigned litlen = build_tokens();
	if (litlen_end[TOKEN_BITS] < litlen_end[MAX_BITS] && !litlen_second(litlen))
		return 0;
	owner = z;
	return 1;
}

/* ---- Blocks ---- */

/* Where the reader is, and how much can be read from the start of that place */
#define INPUT(z, part) ((z)->place == ZLIB_IN_PART ? (part) : (z)->kept)
#define READABLE(z) ((z)->place == ZLIB_IN_PART ? (z)->size : ZLIB_KEPT + ZLIB_STEP)
/* A reader and the part of the input that belongs to it, even if `at` has
 * passed the end */
#define READS(z, part) (object(z, sizeof(ZlibReader)) && object((z)->kept, ZLIB_KEPT + ZLIB_STEP) && \
	(z)->size <= ZLIB_MOST && object(part, (z)->size) && (z)->used < 8)
#define WRITES_TO(buffer, done, stop) (object(done, sizeof(size_t)) && stop <= ZLIB_MOST && *(done) < (stop) && object(buffer, (stop) + ZLIB_SLACK))
/* A step can start anywhere in front of the limit. */
#define BEFORE(z, limit) ((z)->at < (limit) && (limit) < READABLE(z) && (limit) + ZLIB_STEP <= READABLE(z) + 1)
/* How many bits come before this place */
#define BITS_BEFORE(z) (8 * (z)->at + (z)->used)

INLINE uint64_t
load64(const uint8_t *p)
PROMISE(needs(object(p, 8)) writes())
{
	uint64_t x;
	memcpy(&x, p, 8);
	return x;
}

/* Drop the lowest bits. Only the last six bits of `used` count. Those above
 * hold garbage. */
#define DROP(n) (bits >>= (n) & 63, used += (n))

/* The next bits of a head, at least 57 of them, and n of those */
#define REFILL() (at += used >> 3, used &= 7, bits = load64(in + at) >> used)
#define TAKE(n) ({ const unsigned t_ = bits & ((1u << (n)) - 1); DROP(n); t_; })

/* Proof: choose */
INLINE uint32_t
size_at(uint32_t bits)
PROMISE(
	needs(SIZES_UP_TO(SIZE_BITS) && choose(any, bits & (SIZE_ROOM - 1)))
	writes()
	gives(SIZE_RIGHT(returned))
)
{
	return size_table[bits & (SIZE_ROOM - 1)];
}

/* Read the numbers of bits of n codewords. `place` is how many bits of the input
 * come before them. Returns how many come before the rest, or 0 for an error.
 * No block has more than `left` bytes. A run can write up to 144 bytes more. */
STEP size_t
read_sizes(const uint8_t *in, size_t left, size_t place, uint8_t *sizes, int n)
PROMISE(
	needs(object(in, ZLIB_HEAD) && n >= 1 && n <= ZLIB_LITLEN + ZLIB_DISTANCES && object(sizes, n + 144))
	needs(place >= 1 && place <= 81 && SIZES_UP_TO(SIZE_BITS))
	writes(whole(sizes))
	gives(returned == 0 || (returned >= place && returned <= place + 7 * n))
)
{
	size_t at = place / 8;
	unsigned used = place % 8;
	int i = 0;
	while (i < n)
	LOOP(
		writes(i, at, used, whole(sizes))
		keeps(i >= 0 && i < n + 144 && at < ZLIB_HEAD && used < 64 && 8 * at + used >= place && 8 * at + used <= place + 7 * i)
		keeps(i <= n || 8 * at + used <= place + 7 * n + 14)
		lessens(i < n ? n - i : 0)
	)
	{
		if (at > left)
			return 0;
		at += used >> 3;
		used &= 7;
		uint64_t bits = load64(in + at) >> used;
		/* At least 57 bits are there, and each step takes up to 14. */
		do
		LOOP(
			writes(i, used, bits, whole(sizes))
			keeps(i >= entered(i) && i < n && used <= 43 && 8 * at + used >= place && 8 * at + used <= place + 7 * i)
			lessens(n - i)
		)
		{
			const uint32_t entry = size_at(bits);
			DROP(entry & 7);
			if (!(entry & (RUN | STOP))) {
				sizes[i++] = entry >> 8;
				continue;
			}
			if (entry & STOP || (entry & AGAIN && !i))
				return 0;
			const int run = (entry >> 20 & 15) + (bits & (entry >> 8 & 127));
			const vec same = wasm_i8x16_splat(entry & AGAIN ? sizes[i - 1] : 0);
			DROP(entry >> 16 & 7);
			wasm_v128_store(sizes + i, same);
			_Pragma("clang loop unroll(disable)")
			for (int k = 16; k < run; k += 16)
			LOOP(writes(k, whole(sizes)) keeps(k >= 16 && k <= 144 && k % 16 == 0) lessens(144 - k))
				wasm_v128_store(sizes + i + k, same);
			i += run;
		} while (i < n && used <= 64 - 7 - 14);
	}
	return i == n ? 8 * at + used : 0;
}

/* Read what a block starts with. It may reach past the end of the input,
 * where it finds zeros, or return 0 for an error there. */
STEP int
read_head(ZlibReader *z, const uint8_t *part)
PROMISE(
	needs(READS(z, part) && z->at <= z->end && z->end <= ZLIB_MOST && z->at + ZLIB_HEAD <= READABLE(z) && ZLIB_SIZES(z))
	needs(ZLIB_TABLES_RIGHT)
	writes(ZLIB_TABLES)
	writes(z->at, z->used, z->state, z->last, z->stored, z->litlen, z->distances, bytes(z->sizes, sizeof(z->sizes)))
	gives(ZLIB_TABLES_RIGHT)
	gives(z->used < 8 && z->at >= before(z->at) && z->at - before(z->at) < ZLIB_HEAD)
	gives(BITS_BEFORE(z) > 8 * before(z->at) + before(z->used))
	gives(ZLIB_SIZES(z))
	gives(!returned || (z->state == STORED && z->used == 0) || (z->state == CODES && owner == z))
)
{
	static const uint8_t order[SIZES] = { 16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15 };
	const uint8_t *const in = INPUT(z, part) + z->at;
	const size_t left = z->end - z->at;
	uint64_t bits;
	size_t at = 0;
	unsigned used = z->used;
	uint8_t sizes[ZLIB_LITLEN + ZLIB_DISTANCES + 144];
	int ok = 0, litlen = ZLIB_LITLEN, distant = ZLIB_DISTANCES;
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
		memset(sizes + ZLIB_LITLEN, 5, ZLIB_DISTANCES);
	}
	else {
		litlen = 257 + TAKE(5);
		distant = 1 + TAKE(5);
		const int listed = 4 + TAKE(4), n = litlen + distant;
		if (litlen > 286)
			goto done;
		memset(sizes, 0, 32);
		for (int i = 0; i < listed; i++)
		LOOP(
			writes(i, at, used, bits, bytes(sizes, sizeof(sizes)))
			keeps(i >= 0 && i <= listed && used <= 24 && at < ZLIB_HEAD && 8 * at + used <= z->used + 17 + 3 * i && 8 * at + used > z->used)
			lessens(listed - i)
		)
		{
			REFILL();
			sizes[order[i]] = TAKE(3);
		}
		if (!sort_symbols(size_end, size_symbol, sizes, SIZES))
			goto done;
		size_first();
		const size_t place = read_sizes(in, left, 8 * at + used, sizes, n);
		if (!place)
			goto done;
		at = place / 8;
		used = place % 8;
	}
	/* Another reader may use the tables before this block ends. */
	memcpy(z->sizes, sizes, sizeof(z->sizes));
	z->litlen = litlen;
	z->distances = distant;
	ok = own_tables(z);
done:
	z->at += at + (used >> 3);
	z->used = used & 7;
	return ok;
}
#undef REFILL
#undef TAKE

/* For matches which overlap themselves within a vector: which bytes to repeat
 * for each distance, in the first vector and in the second one. Those from 16
 * on repeat nothing. And how far the next vector is with the bytes of the first
 * one, a multiple of the distance. */
static const uint8_t repeated[17][2][16] __attribute__((aligned(16))) = {
#define V(d, i) (i) % d, (i + 1) % d, (i + 2) % d, (i + 3) % d, (i + 4) % d, (i + 5) % d, (i + 6) % d, (i + 7) % d
#define R(d) { { V(d, 0), V(d, 8) }, { V(d, 16), V(d, 24) } }
	{ { 0 } }, R(1), R(2), R(3), R(4), R(5), R(6), R(7), R(8), R(9), R(10), R(11), R(12), R(13), R(14), R(15), R(16),
#undef R
#undef V
};
static const uint8_t steps[16] = { 0, 16, 16, 15, 16, 15, 12, 14, 16, 9, 10, 11, 12, 13, 14, 15 };

/* Copy a match. This writes up to 63 bytes more. Most have up to 32 bytes. For
 * those, there is no branch, because nothing foretells the distance. */
INLINE void
copy(uint8_t *from, unsigned distance, unsigned length)
PROMISE(
	needs(distance >= 1 && distance <= ZLIB_HISTORY && length >= 1 && length <= 258 && object(from, distance + length + 63))
	writes(bytes(from + distance, length + 63))
)
{
	uint8_t *const start = from + distance, *out = start;
	const uint8_t *const end = start + length;
	if (__builtin_expect(length <= 32, 1)) {
		const uint8_t (*const places)[16] = repeated[distance < 16 ? distance : 16];
		wasm_v128_store(out, pick(wasm_v128_load(from), wasm_v128_load(places[0])));
		wasm_v128_store(out + 16, pick(wasm_v128_load(distance < 16 ? out : from + 16), wasm_v128_load(places[1])));
		return;
	}
	if (distance >= 16) {
		const uint8_t *in = from;
		_Pragma("clang loop unroll(disable)")
		do
		LOOP(
			writes(in, out, bytes(start, length + 63))
			keeps(together(in, from) && together(out, from) && moved(in, from) + distance == moved(out, from))
			keeps(moved(out, from) >= distance && moved(out, from) < distance + length)
			lessens(distance + length + 64 - moved(out, from))
		)
		{
			remember(in, from);
			remember(out, from);
			wasm_v128_store(out, wasm_v128_load(in));
			wasm_v128_store(out + 16, wasm_v128_load(in + 16));
			wasm_v128_store(out + 32, wasm_v128_load(in + 32));
			wasm_v128_store(out + 48, wasm_v128_load(in + 48));
			out += 64;
			in += 64;
		} while (out < end);
		return;
	}
	const vec pattern = pick(wasm_v128_load(from), wasm_v128_load(repeated[distance][0]));
	const unsigned step = steps[distance];
	_Pragma("clang loop unroll(disable)")
	do
	LOOP(
		writes(out, bytes(start, length + 63))
		keeps(together(out, from) && moved(out, from) >= distance && moved(out, from) < distance + length)
		lessens(distance + length + 32 - moved(out, from))
	)
	{
		remember(out, from);
		wasm_v128_store(out, pattern);
		wasm_v128_store(out + step, pattern);
	} while ((out += 2 * step) < end);
}

/* Look-ups for the next bits, which are above two others. Proof: choose */
INLINE uint32_t
distance_at(uint32_t bits)
PROMISE(
	needs(DISTANCE_TABLE_RIGHT && choose(any, bits >> SCALE & ((1 << DISTANCE_BITS) - 1)))
	writes()
	gives(DISTANCE_FIRST(returned))
)
{
	return distance_table[bits >> SCALE & ((1 << DISTANCE_BITS) - 1)];
}

/* The rest of a longer codeword. `first` is what the first table has for it. */
#define DISTANCE_INDEX(first, bits) (((first) >> 16) + ((bits) >> SCALE & ((1u << ((first) >> 8 & 31)) - 1)))
#define LITLEN_INDEX(first, bits) (((uint32_t) (first) >> 16) + ((bits) >> SCALE & ((1u << ((first) >> 32 & 31)) - 1)))

/* Proof: choose */
INLINE uint32_t
more_distance(uint32_t first, uint32_t bits)
PROMISE(
	needs(DISTANCE_TABLE_RIGHT && choose(distance_k, DISTANCE_INDEX(first, bits)))
	needs(first & SECOND && DISTANCE_FIRST(first))
	writes()
	gives(DISTANCE_RIGHT(returned, 20))
)
{
	return distance_more[DISTANCE_INDEX(first, bits)];
}

/* Proof: choose */
INLINE uint32_t
more_litlen(uint64_t first, uint32_t bits)
PROMISE(
	needs(TOKENS_RIGHT && choose(litlen_k, LITLEN_INDEX(first, bits)))
	needs(first & RARE && !(first >> 48) && (first & KINDS) == LONG && TOKEN_RIGHT(first))
	writes()
	gives(LITLEN_RIGHT(returned, 9))
)
{
	return litlen_more[LITLEN_INDEX(first, bits)];
}

/* Find the next symbol without a table, bit by bit. Returns the number of its
 * bits from bit 16, and the symbol. No codeword is like the last symbol. */
STEP uint32_t
find_symbol(uint32_t bits, const uint16_t *end, const uint16_t *symbol)
PROMISE(
	needs(object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && ORDERED(end, SYMBOLS) && object(symbol, sizeof(uint16_t) * SORTED))
	writes()
	gives(returned >> 16 <= MAX_BITS)
)
{
	/* The first codeword with so many bits, as a number */
	unsigned code = 0, first = 0;
	for (int size = 1; size <= MAX_BITS; size++)
	LOOP(
		writes(size, bits, code, first)
		keeps(size >= 1 && size <= MAX_BITS + 1)
		lessens(MAX_BITS + 1 - size)
	)
	{
		code = code * 2 + (bits & 1);
		bits >>= 1;
		first *= 2;
		const unsigned count = end[size] - end[size - 1];
		if (code - first < count)
			return (uint32_t) size << 16 | symbol[(end[size - 1] + code - first) & (SORTED - 1)];
		first += count;
	}
	return SYMBOLS - 1;
}

INLINE void
copy_more(const uint8_t *in, unsigned distance, unsigned length)
{
	uint8_t *out = (uint8_t *) in + distance;
	const uint8_t *const end = out + length;
	in += 64, out += 64;
	_Pragma("clang loop unroll(disable)")
	do {
		wasm_v128_store(out, wasm_v128_load(in));
		wasm_v128_store(out + 16, wasm_v128_load(in + 16));
		wasm_v128_store(out + 32, wasm_v128_load(in + 32));
		wasm_v128_store(out + 48, wasm_v128_load(in + 48));
		out += 64;
		in += 64;
	} while (out < end);
}

/* Read a single symbol, near the end of the input. */
STEP int
read_symbol(ZlibReader *z, const uint8_t *part, uint8_t *buffer, size_t *done)
PROMISE(
	needs(READS(z, part) && z->at < ZLIB_MOST && z->at + 8 <= READABLE(z))
	needs(object(done, sizeof(size_t)) && *done <= ZLIB_MOST + ZLIB_OVER && object(buffer, *done + 258 + 63))
	needs(z->state == CODES && CODES_RIGHT)
	writes(z->at, z->used, z->state, *done, bytes_from(buffer + *done))
	gives(z->used < 8 && BITS_BEFORE(z) >= 8 * before(z->at) + before(z->used) && z->at <= before(z->at) + 7)
	gives(*done >= before(*done) && *done <= before(*done) + 258)
	gives(z->state == CODES ? !returned || *done > before(*done) : z->state == DONE || z->state == BLOCK)
)
{
	uint64_t bits = load64(INPUT(z, part) + z->at) >> z->used;
	unsigned used = z->used;
	uint8_t *const out = buffer + *done;
	uint32_t found = find_symbol(bits, litlen_end, litlen_symbol);
	const unsigned symbol = found & 0xffff;
	int ok = 1;
	DROP(found >> 16);
	if (symbol < LITERALS) {
		*out = symbol;
		++*done;
	}
	else if (symbol == LITERALS)
		z->state = z->last ? DONE : BLOCK;
	else if (symbol >= 286)
		ok = 0;
	else {
		const uint32_t entry = lengths[symbol - LITERALS];
		const unsigned length = (entry >> 18) + (bits & (entry >> 13 & 31));
		DROP(entry & 31);
		found = find_symbol(bits, distance_end, distance_symbol);
		DROP(found >> 16);
		const uint32_t far = (found & 0xffff) < DISTANCES ? distances[found & 0xffff] : STOP;
		const unsigned distance = (far >> 13 & 0x7fff) + (bits & ((1u << (far >> 28)) - 1));
		if (far & STOP || distance > *done)
			ok = 0;
		else {
			DROP(far >> 28);
			copy(out - distance, distance, length);
			*done += length;
		}
	}
	z->at += used >> 3;
	z->used = used & 7;
	return ok;
}

/* The steps for the usual tokens have as few instructions as possible in
 * assembly. The tests with sanitizers and the proofs see what the C code does
 * instead. It reads and writes the same bytes. */
#if __has_feature(address_sanitizer)
/* The token at an offset in the table. Proof: choose */
INLINE uint64_t
token_at(uint32_t at)
PROMISE(
	needs(TOKENS_RIGHT && at >> TOKEN_SCALE < 1 << TOKEN_BITS && choose(any, at >> TOKEN_SCALE))
	writes()
	gives(TOKEN_RIGHT(returned))
)
{
	return tokens[at >> TOKEN_SCALE];
}

/* Where the input starts as a number for `in` */
#define START(input) 0
/* Add bytes above the bits which are left. All 61 bits are right then, but
 * those of incomplete bytes are not counted. */
#define FILL() (bits |= load64(input + in) << (have & 63), in += ((have & 63) ^ 63) >> 3, have |= 56)
#define LOOK_AT_TOKEN() (at = (uint32_t) bits & ((1 << TOKEN_BITS) - 1) << TOKEN_SCALE, entry = token_at(at))
#define PUT_TOKEN() do { \
	const unsigned extra_ = (uint32_t) bits >> (entry >> 32 & 31) & (uint32_t) entry >> 16; \
	const uint8_t *const from_ = entry & WORDS ? (const uint8_t *) tokens + at + 6 : out - (entry >> 48) - extra_; \
	wasm_v128_store(out, wasm_v128_load(from_)); \
	out += entry >> 8 & 31; \
	DROP(entry); \
} while (0)
#else
/* V8 only needs one limit, and so one register, for all accesses which end at
 * the same byte behind their address. So this is 8 less, and a load for 8
 * bytes ends where one for a vector does. */
#define START(input) ((size_t) (input) - 8)
#define FILL() __asm__ volatile( \
	GET "%[bits]\n" GET "%[in]\ni64.load 8:p2align=0\n" GET "%[have]\ni64.shl\ni64.or\n" SET "%[bits]\n" \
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

/* Decode until the output reaches stop, the input is close to the limit, or the
 * block ends. A step reads ZLIB_STEP bytes at most. Returns 0 if a match starts too early. If
 * none can start before the output does, they don't need to be checked. A
 * call for the rare tokens would slow down the others: their variables had to
 * be in memory. And so does each further variable in the loop. */
INLINE int
read_with(ZlibReader *z, const uint8_t *part, size_t limit, uint8_t *buffer, size_t *done, size_t stop, const int checked)
{
	const uint8_t *const input = INPUT(z, part);
	const size_t begin = START(input), last = begin + limit;
	uint8_t *out = buffer + *done;
	const uint8_t *const end = buffer + stop;
	enum { FINE, AT_END, TOO_FAR } how = FINE;
	size_t in = begin + z->at + 1;
	/* Three bits of garbage, and then the next ones. The last six bits of
	 * `have` count both. Those above hold garbage. */
	uint64_t bits = (uint64_t) (input[z->at] >> z->used) << TOKEN_SCALE, have = TOKEN_SCALE + 8 - z->used, entry = 0;
	uint32_t at;
#undef DROP
#define DROP(n) (bits >>= (n) & 63, have -= (n))
#define EXTRA_OF(entry) ((uint32_t) bits >> ((entry) >> 32 & 31) & (uint32_t) (entry) >> 16)
	FILL();
	while (out < end && in < last)
	LOOP(
		writes(in, out, bits, have, entry, at, how, bytes_from(buffer + *done))
		keeps(in > begin + z->at && in <= begin + limit + 20 && how == FINE)
		keeps(together(out, buffer) && moved(out, buffer) >= *done && moved(out, buffer) <= stop + ZLIB_OVER)
		keeps((have & 63) >= 8 && 8 * (in - begin) + TOKEN_SCALE >= BITS_BEFORE(z) + (have & 63))
		lessens(stop + ZLIB_OVER + 1 - moved(out, buffer))
	)
	{
		remember(out, buffer);
		/* A token has at most 24 bits, and a rare one 48. So there are
		 * always enough of them for the next look-up. The processor
		 * adds others while it waits for that. */
#define TOKEN(BETWEEN) \
		LOOK_AT_TOKEN(); \
		if (__builtin_expect((uint32_t) entry & RARE, 0)) \
			goto rare; \
		BETWEEN; \
		if (checked && !(entry & WORDS) & ((entry >> 48) + EXTRA_OF(entry) > (size_t) (out - buffer))) { \
			how = TOO_FAR; \
			break; \
		} \
		PUT_TOKEN()
		TOKEN(FILL());
		TOKEN();
		TOKEN(FILL());
		TOKEN();
#undef TOKEN
		continue;
	rare:
		FILL();
		const uint64_t word = bits, before = have;
		unsigned length = (entry >> 48) + EXTRA_OF(entry);
		if (__builtin_expect(!(entry >> 48), 0)) {
			/* If there is no codeword, read_symbol() finds that again. */
			if ((entry & KINDS) != LONG) {
				how = entry & END ? AT_END : FINE;
				break;
			}
			const uint32_t symbol = more_litlen(entry, bits >> (TOKEN_SCALE - SCALE + TOKEN_BITS));
			if (symbol & STOP) {
				how = symbol >> 8 ? AT_END : FINE;
				entry = TOKEN_BITS + (symbol & 63);
				break;
			}
			DROP(TOKEN_BITS);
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
		uint32_t symbol = distance_at(bits >> (TOKEN_SCALE - SCALE));
		if (__builtin_expect(symbol & (SECOND | STOP), 0)) {
			if (symbol & SECOND) {
				DROP(DISTANCE_BITS);
				symbol = more_distance(symbol, bits >> (TOKEN_SCALE - SCALE));
			}
			if (symbol & STOP) {
				how = TOO_FAR;
				break;
			}
		}
		const unsigned distance = (symbol >> 13 & 0x7fff) +
			((uint32_t) (bits >> (TOKEN_SCALE - SCALE)) >> (symbol >> 8 & 31) & ((1u << (symbol >> 28)) - 1));
		if (checked && distance > (size_t) (out - buffer)) {
			how = TOO_FAR;
			break;
		}
		DROP(symbol & 63);
		uint8_t *to = out + length;
		const uint8_t *const from = out - distance;
		if (__builtin_expect(distance >= 16, 1)) {
			wasm_v128_store(out + 0, wasm_v128_load(from + 0));
			wasm_v128_store(out + 16, wasm_v128_load(from + 16));
			wasm_v128_store(out + 32, wasm_v128_load(from + 32));
			wasm_v128_store(out + 48, wasm_v128_load(from + 48));
			if (length > 64) {
				const unsigned n = (before - have) & 63;
				const uint64_t mask = ((1ull << n) - 1) << TOKEN_SCALE;
				while (to < end && in < last) {
					FILL();
					if ((bits ^ word) & mask)
						break;
					DROP(n);
					to += length;
				}
				if (to - out <= 272) {
					wasm_v128_store(out + 64, wasm_v128_load(from + 64));
					wasm_v128_store(out + 80, wasm_v128_load(from + 80));
					wasm_v128_store(out + 96, wasm_v128_load(from + 96));
					wasm_v128_store(out + 112, wasm_v128_load(from + 112));
					wasm_v128_store(out + 128, wasm_v128_load(from + 128));
					wasm_v128_store(out + 144, wasm_v128_load(from + 144));
					wasm_v128_store(out + 160, wasm_v128_load(from + 160));
					wasm_v128_store(out + 176, wasm_v128_load(from + 176));
					wasm_v128_store(out + 192, wasm_v128_load(from + 192));
					wasm_v128_store(out + 208, wasm_v128_load(from + 208));
					wasm_v128_store(out + 224, wasm_v128_load(from + 224));
					wasm_v128_store(out + 240, wasm_v128_load(from + 240));
					wasm_v128_store(out + 256, wasm_v128_load(from + 256));
				}
				else
					copy_more(out - distance, distance, to - out);
			}
		}
		else {
			if (length > 32) {
				const unsigned n = (before - have) & 63;
				const uint64_t mask = ((1ull << n) - 1) << TOKEN_SCALE;
				while (to < end && in < last) {
					FILL();
					if ((bits ^ word) & mask)
						break;
					DROP(n);
					to += length;
				}
			}
			copy(out - distance, distance, to - out);
		}
		out = to;
	}
	remember(out, buffer);
	/* What comes behind the stop has to wait, like the end of the block. */
	const int over = how == AT_END && out < end;
	if (over)
		DROP(entry & 63);
	/* These are left in front of `in`. */
	const unsigned left = (have & 63) - TOKEN_SCALE;
	z->at = in - (left + 7) / 8 - begin;
	z->used = -left & 7;
	if (over)
		z->state = z->last ? DONE : BLOCK;
	*done = out - buffer;
	return how != TOO_FAR;
}
#undef DROP

#define READS_TOKENS(...) \
PROMISE( \
	needs(READS(z, part) && WRITES_TO(buffer, done, stop) && BEFORE(z, limit)) \
	needs(z->state == CODES && TOKENS_RIGHT) \
	needs(DISTANCE_TABLE_RIGHT __VA_ARGS__) \
	writes(z->at, z->used, z->state, *done, bytes_from(buffer + *done)) \
	gives(z->used < 8 && BITS_BEFORE(z) >= 8 * before(z->at) + before(z->used) && z->at <= limit + ZLIB_STEP - 4) \
	gives(*done >= before(*done) && *done <= stop + ZLIB_OVER) \
	gives(z->state == CODES || z->state == DONE || z->state == BLOCK) \
)
STEP int
read_tokens(ZlibReader *z, const uint8_t *part, size_t limit, uint8_t *buffer, size_t *done, size_t stop)
READS_TOKENS(&& *done >= reach)
{
	return read_with(z, part, limit, buffer, done, stop, 0);
}
STEP int
read_first_tokens(ZlibReader *z, const uint8_t *part, size_t limit, uint8_t *buffer, size_t *done, size_t stop)
READS_TOKENS()
{
	return read_with(z, part, limit, buffer, done, stop, 1);
}

/* The same with at least one symbol */
static int
read_codes(ZlibReader *z, const uint8_t *part, size_t limit, uint8_t *buffer, size_t *done, size_t stop)
PROMISE(
	needs(READS(z, part) && WRITES_TO(buffer, done, stop) && BEFORE(z, limit))
	needs(z->state == CODES && owner == z && ZLIB_TABLES_RIGHT)
	writes(z->at, z->used, z->state, *done, bytes_from(buffer + *done))
	gives(z->used < 8 && BITS_BEFORE(z) >= 8 * before(z->at) + before(z->used) && z->at <= limit + ZLIB_STEP - 4)
	gives(*done >= before(*done) && *done <= stop + ZLIB_OVER)
	gives(z->state == CODES ? !returned || *done > before(*done) || z->at > before(z->at) : z->state == DONE || z->state == BLOCK)
)
{
	const size_t start = *done;
	const int ok = start >= reach ? read_tokens(z, part, limit, buffer, done, stop) :
		read_first_tokens(z, part, limit, buffer, done, stop < reach ? stop : reach);
	return ok && (z->state != CODES || *done > start || z->at >= limit || read_symbol(z, part, buffer, done));
}

/* ---- The stream ---- */

/* Go on with a part of the input, or with its start behind what is left of the
 * last one. */
static void
next_part(ZlibReader *z, const uint8_t *part, size_t size)
PROMISE(
	needs(ZLIB_READER(z) && z->waits && size <= ZLIB_MOST && object(part, size))
	writes(z->at, z->end, z->place, whole(z->kept), z->seam, z->size, z->waits)
	gives(ZLIB_STATE(z) && !z->waits && z->size == size)
)
{
	const size_t left = z->end, n = size < ZLIB_KEPT - left ? size : ZLIB_KEPT - left;
	z->waits = 0;
	z->size = size;
	if (!left) {
		z->end = size;
		z->place = ZLIB_IN_PART;
		return;
	}
	memcpy(z->kept + left, part, n);
	memset(z->kept + left + n, 0, ZLIB_STEP);
	z->end = left + n;
	z->seam = left;
	z->place = n < size ? ZLIB_START_KEPT : ZLIB_ALL_KEPT;
}

/* Continue in the kept bytes, with zeros behind them. */
static void
keep_rest(ZlibReader *z, const uint8_t *part)
PROMISE(
	needs(ZLIB_READER(z) && object(part, z->size) && z->place != ZLIB_START_KEPT && z->end - z->at < ZLIB_HEAD)
	writes(z->at, z->end, z->place, whole(z->kept))
	gives(z->at == 0 && z->end == before(z->end) - before(z->at) && z->place == ZLIB_ALL_KEPT)
)
{
	const size_t n = z->end - z->at;
	memmove(z->kept, INPUT(z, part) + z->at, n);
	memset(z->kept + n, 0, ZLIB_STEP);
	z->at = 0;
	z->end = n;
	z->place = ZLIB_ALL_KEPT;
}

/* How the next steps end, if not with a result of zlib_read */
enum { GOES_ON = -1 };

/* What they need */
#define STREAM(z, part) (ZLIB_READER(z) && (z)->size <= ZLIB_MOST && object(part, (z)->size) && !(z)->waits && \
	((z)->place != ZLIB_START_KEPT || (z)->at < (z)->seam) && OWNED(z))
#define OWNED(z) ((z)->state != CODES || owner == (z))
/* How they get closer to the end: with more output, with less input, or with a
 * state that comes later in a block */
#define CLOSER(z, done) (*(done) > before(*(done)) || (*(done) == before(*(done)) && (BITS_LEFT(z) < before(BITS_LEFT(z)) || \
	(BITS_LEFT(z) == before(BITS_LEFT(z)) && RANK((z)->state) < RANK(before((z)->state))))))
#define BITS_LEFT(z) ((size_t) (8 * (((z)->place == ZLIB_START_KEPT ? (z)->size + (z)->seam : (z)->end) - (z)->at) - (z)->used))
#define RANK(state) ((state) == CODES || (state) == STORED ? 2 : (state) == BLOCK ? 1 : 0)

/* Read the head of a block or one symbol, where the input can end within them.
 * Then this has to start again with more input. */
static int
read_carefully(ZlibReader *z, const uint8_t *part, uint8_t *buffer, size_t *done)
PROMISE(
	needs(STREAM(z, part) && ZLIB_TABLES_RIGHT)
	needs(z->state == BLOCK || (z->state == CODES && z->place != ZLIB_START_KEPT && z->end - z->at < ZLIB_STEP))
	needs(object(done, sizeof(size_t)) && *done <= ZLIB_MOST + ZLIB_OVER && object(buffer, *done + (z->state == CODES ? 258 + 63 : 63)))
	writes(ZLIB_TABLES)
	writes(ZLIB_CHANGES(z), *done, bytes_from(buffer + *done))
	gives(ZLIB_TABLES_RIGHT)
	gives(ZLIB_STATE(z) && !z->waits && z->size == before(z->size) && *done >= before(*done) && *done <= before(*done) + 258)
	gives(before(z->state) == CODES || *done == before(*done))
	gives(returned == GOES_ON ? OWNED(z) && CLOSER(z, done) : returned == ZLIB_ERROR || (returned == ZLIB_MORE && z->place != ZLIB_START_KEPT && z->end - z->at < ZLIB_HEAD))
)
{
	if (z->place != ZLIB_START_KEPT && z->end - z->at < ZLIB_HEAD)
		keep_rest(z, part);
	const size_t at = z->at, have = z->end - at, start = *done;
	const unsigned used = z->used;
	const int state = z->state;
	const int ok = state == BLOCK ? read_head(z, part) : read_symbol(z, part, buffer, done);
	if (z->at + (z->used > 0) <= z->end && (ok || have >= (state == BLOCK ? ZLIB_HEAD : ZLIB_STEP)))
		return ok ? GOES_ON : ZLIB_ERROR;
	z->at = at;
	z->used = used;
	z->state = state;
	*done = start;
	return ZLIB_MORE;
}

static int
go_on(ZlibReader *z, const uint8_t *part, uint8_t *buffer, size_t *done, size_t stop)
PROMISE(
	needs(STREAM(z, part) && ZLIB_TABLES_RIGHT)
	needs(object(done, sizeof(size_t)) && stop <= ZLIB_MOST && *done <= stop + ZLIB_OVER && object(buffer, stop + ZLIB_SLACK))
	writes(ZLIB_TABLES)
	writes(ZLIB_CHANGES(z), *done, bytes_from(buffer + *done))
	gives(ZLIB_TABLES_RIGHT)
	gives(ZLIB_STATE(z) && !z->waits && z->size == before(z->size) && *done >= before(*done) && *done <= stop + ZLIB_OVER)
	gives(returned != GOES_ON || (OWNED(z) && CLOSER(z, done)))
	gives(returned != ZLIB_MORE || (z->place != ZLIB_START_KEPT && z->end - z->at < ZLIB_HEAD))
	gives(returned != ZLIB_FULL || *done >= stop)
	gives(returned >= GOES_ON && returned <= ZLIB_ERROR)
)
{
	if (*done >= stop && (z->state == CODES || z->state == STORED))
		return ZLIB_FULL;
	/* Everything except compressed blocks starts at a byte. */
	if (z->used && z->state != CODES && z->state != BLOCK) {
		z->at++;
		z->used = 0;
		return GOES_ON;
	}
	const uint8_t *const in = INPUT(z, part) + z->at;
	const size_t have = z->end - z->at;
	switch (z->state) {
	case HEAD:
		if (have < 2)
			return ZLIB_MORE;
		/* Only damaged streams have others than these: deflate, a window of
		 * up to 32 KB, and no dictionary. */
		z->at += 2;
		z->state = BLOCK;
		return GOES_ON;
	case CODES:
		if (z->place == ZLIB_START_KEPT || have >= ZLIB_STEP)
			return read_codes(z, part, z->place == ZLIB_START_KEPT ? z->seam : z->end - ZLIB_STEP + 1, buffer, done, stop) ? GOES_ON : ZLIB_ERROR;
		/* One symbol after the other */
		return read_carefully(z, part, buffer, done);
	case BLOCK:
		return read_carefully(z, part, buffer, done);
	case STORED: {
		size_t n = z->stored < have ? z->stored : have;
		if (n > stop - *done)
			n = stop - *done;
		memcpy(buffer + *done, in, n);
		z->at += n;
		*done += n;
		z->stored -= n;
		if (!z->stored)
			z->state = z->last ? DONE : BLOCK;
		else if (!n)
			return ZLIB_MORE;
		return GOES_ON;
	}
	default:
		return ZLIB_END;
	}
}

int
zlib_read(ZlibReader *z, const uint8_t *part, size_t size, uint8_t *buffer, size_t *done, size_t stop)
{
	if (z->waits)
		next_part(z, part, size);
	else if (size != z->size)
		return ZLIB_ERROR;
	/* Another reader has used the tables since the last call. */
	if (z->state == CODES && owner != z && !own_tables(z))
		return ZLIB_ERROR;
	for (;;)
	LOOP(
		writes(ZLIB_TABLES, ZLIB_CHANGES(z), *done, bytes_from(buffer + *done))
		keeps(ZLIB_TABLES_RIGHT)
		keeps(ZLIB_STATE(z) && !z->waits && z->size == size && OWNED(z) && *done >= entered(*done) && *done <= stop + ZLIB_OVER)
		lessens(stop + ZLIB_OVER - *done, BITS_LEFT(z), RANK(z->state))
	)
	{
		if (z->place == ZLIB_START_KEPT && z->at >= z->seam) {
			z->at -= z->seam;
			z->end = size;
			z->place = ZLIB_IN_PART;
		}
		const int result = go_on(z, part, buffer, done, stop);
		if (result == GOES_ON)
			continue;
		if (result == ZLIB_MORE) {
			keep_rest(z, part);
			z->waits = 1;
		}
		return result;
	}
}

size_t
zlib_left(const ZlibReader *z)
{
	return (z->place == ZLIB_START_KEPT ? z->size + z->seam : z->end) - z->at;
}
