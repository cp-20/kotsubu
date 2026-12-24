#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "contracts.h"
#include "simd.h"

enum {
	MAIN_BITS = 11, DISTANCE_BITS = 8, SIZE_BITS = 7, MAX_BITS = 15,
	LITERALS = 256, SYMBOLS = 288, DISTANCES = 32,
	/* Longer codes continue in a second table. These are the largest
	 * sizes for any code, from the program enough of zlib. */
	LITLEN_ROOM = 2342, DISTANCE_ROOM = 402, SIZE_ROOM = 1 << SIZE_BITS,
	TOKEN_BITS = 11,
	/* A match in a token has one vector at most, and doesn't overlap itself. */
	TOKEN_BYTES = 16,
	/* A block gets the table of tokens after so much output. Those which
	 * end earlier would not make up for it. */
	TOKENS_FROM = 512,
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

/* The tables for the current block of one reader. A fixed address makes each
 * look-up faster. */
static const void *owner;
static uint32_t litlen_table[LITLEN_ROOM], distance_table[DISTANCE_ROOM];
static unsigned litlen_size, distance_size;    /* with the second tables */
static size_t reach;                   /* how far back its matches can start */
static int has_tokens;
static uint64_t tokens[(1 << TOKEN_BITS) + 2] __attribute__((aligned(16)));

/* What they are made of: the symbols of each code, sorted by the length of
 * their codewords, and those codewords. Symbols with n bits end at the index
 * end[n]. The room for symbols is a power of two to limit an index. The third
 * code is for the bits of the codewords in a block. */
enum { SORTED = 512, SIZES = 19 };
static uint16_t litlen_end[MAX_BITS + 1], litlen_symbol[SORTED], litlen_word[SYMBOLS];
static uint16_t distance_end[MAX_BITS + 1], distance_symbol[SORTED], distance_word[DISTANCES];
static uint16_t size_end[MAX_BITS + 1], size_symbol[SORTED], size_word[SIZES];
static uint32_t size_table[SIZE_ROOM];
/* For the tokens: where the literals with n bits end in the sorted symbols,
 * and all lengths which fit into a token, with their extra bits as a part of
 * the codewords */
static uint16_t literal_end[TOKEN_BITS + 1];
static struct { unsigned word, bits, length; } usual[TOKEN_BYTES];
static int usual_count;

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
#define SECOND_RIGHT(e, bits, most, size) (((e) & 63) == (bits) && ((e) >> 8 & 31) <= (most) && \
	(e) >> 16 >= 1 << (bits) && ((e) >> 16) + (1 << ((e) >> 8 & 31)) <= (size))
#define LITLEN_FIRST(e) ((e) & SECOND ? SECOND_RIGHT(e, MAIN_BITS, 4, litlen_size) : LITLEN_RIGHT(e, 16))
#define DISTANCE_FIRST(e) ((e) & SECOND ? SECOND_RIGHT(e, DISTANCE_BITS, 7, distance_size) : DISTANCE_RIGHT(e, 21))
#define TOKEN_RIGHT(e) ((e) & RARE ? ((e) & 63) <= 16 && ((e) >> 48) + ((e) >> 16 & 0xffff) <= 258 : \
	((e) & 63) <= 24 && ((e) >> 8 & 31) >= 1 && ((e) >> 8 & 31) <= TOKEN_BYTES && \
	((e) & WORDS || ((e) >> 48) + ((e) >> 16 & 0xffff) <= reach))
/* That these tables are right as far as they are complete. The first ones grow
 * from no bits to all of them. The proofs look at any index of so many bits,
 * and at any index in the second tables. */
anything(any);
anything(litlen_k);
anything(distance_k);
#define LOWEST(bits) (any & ((1 << (bits)) - 1))
#define LITLEN_UP_TO(bits) LITLEN_FIRST(litlen_table[LOWEST(bits)])
#define DISTANCE_UP_TO(bits) (reach <= ZLIB_HISTORY && DISTANCE_FIRST(distance_table[LOWEST(bits)]))
#define TOKENS_UP_TO(bits) (reach <= ZLIB_HISTORY && TOKEN_RIGHT(tokens[LOWEST(bits)]))
#define LITLEN_REST(end) (litlen_size >= 1 << MAIN_BITS && litlen_size <= LITLEN_ROOM && \
	whichever(litlen_k, (int) (end) - (1 << MAIN_BITS), LITLEN_RIGHT(litlen_table[(1 << MAIN_BITS) + litlen_k], 9)))
#define DISTANCE_REST(end) (distance_size >= 1 << DISTANCE_BITS && distance_size <= DISTANCE_ROOM && \
	whichever(distance_k, (int) (end) - (1 << DISTANCE_BITS), DISTANCE_RIGHT(distance_table[(1 << DISTANCE_BITS) + distance_k], 20)))
#define LITLEN_TABLE_RIGHT (LITLEN_UP_TO(MAIN_BITS) && LITLEN_REST(litlen_size))
#define DISTANCE_TABLE_RIGHT (DISTANCE_UP_TO(DISTANCE_BITS) && DISTANCE_REST(distance_size))
#define TOKENS_RIGHT TOKENS_UP_TO(TOKEN_BITS)
#define ORDERED(end, n) every(end##_n, MAX_BITS, end[end##_n] <= end[end##_n + 1] && end[end##_n + 1] <= (n))
#define CODES_RIGHT (ORDERED(litlen_end, SYMBOLS) && ORDERED(distance_end, DISTANCES))
#define TOKEN_TABLES has_tokens, whole(tokens), whole(literal_end), whole(usual), usual_count
/* What changes with the tables, and what is always true about them */
#define ZLIB_TABLES pointer(owner), reach, litlen_size, whole(litlen_table), whole(litlen_end), whole(litlen_symbol), whole(litlen_word), \
	distance_size, whole(distance_table), whole(distance_end), whole(distance_symbol), whole(distance_word), \
	whole(size_table), whole(size_end), whole(size_symbol), whole(size_word), TOKEN_TABLES
#define ZLIB_TABLES_RIGHT (!owner || (CODES_RIGHT && LITLEN_TABLE_RIGHT && DISTANCE_TABLE_RIGHT && (!has_tokens || TOKENS_RIGHT)))
#include "zlib-reader.h"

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
		owner = NULL;
	free(z->kept);
	free(z);
}

void
zlib_restart(ZlibReader *z)
{
	if (owner == z)
		owner = NULL;
	memset(&z->at, 0, sizeof(ZlibReader) - offsetof(ZlibReader, at));
	z->waits = 1;
}

/* ---- Tables ---- */

#define L(base, extra) ((uint32_t) (extra) | ((1u << (extra)) - 1) << 13 | (uint32_t) (base) << 18)
static const uint32_t lengths[SYMBOLS - LITERALS] = {
	STOP, L(3, 0), L(4, 0), L(5, 0), L(6, 0), L(7, 0), L(8, 0), L(9, 0), L(10, 0),
	L(11, 1), L(13, 1), L(15, 1), L(17, 1), L(19, 2), L(23, 2), L(27, 2), L(31, 2),
	L(35, 3), L(43, 3), L(51, 3), L(59, 3), L(67, 4), L(83, 4), L(99, 4), L(115, 4),
	L(131, 5), L(163, 5), L(195, 5), L(227, 5), L(258, 0),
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

/* read_symbols keeps the next bits above two others. */
enum { SCALE = 2 };

/* The entry of a symbol, if its codeword has so many bits in this table */
INLINE uint32_t
size_entry(unsigned symbol, unsigned bits)
{
	return symbol << 8 | bits;
}

INLINE uint32_t
litlen_entry(unsigned symbol, unsigned bits)
PROMISE(
	needs(bits >= 1 && bits <= MAIN_BITS)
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
 * single symbol may be incomplete, with a codeword of one bit.
 * Proof: unwind sort_symbols.0:16 */
STEP int
sort_symbols(uint16_t *end, uint16_t *symbol, const uint8_t *sizes, int n)
PROMISE(
	needs(object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && object(symbol, sizeof(uint16_t) * SORTED))
	needs(n >= 0 && n <= SYMBOLS && object(sizes, n))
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
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(next), whole(symbol))
	{
		const int size = sizes[i] & MAX_BITS;
		if (size)
			symbol[next[size]++ & (SORTED - 1)] = i;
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
#define COPY_ENTRIES(table, size, ...) memcpy(table + size, table, size * sizeof(*table))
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
/* There are no second tables yet. */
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

/* Append an empty table for so many bits. */
#define APPEND(name, BITS, ROOM, UP_TO, REST) \
INLINE void \
name##_append(int bits) \
PROMISE( \
	needs(bits >= 1 && bits <= MAX_BITS - BITS && name##_size + (1u << bits) <= ROOM) \
	needs(UP_TO(BITS) && REST(name##_size)) \
	writes(whole(name##_table), name##_size) \
	gives(UP_TO(BITS) && REST(name##_size) && name##_size == before(name##_size) + (1u << bits)) \
) \
{ \
	const unsigned end = name##_size + (1u << bits); \
	for (unsigned i = name##_size; i < end; i++) \
	LOOP( \
		writes(i, whole(name##_table)) \
		keeps(i >= name##_size && i <= end && UP_TO(BITS) && REST(i)) \
		lessens(end - i) \
	) \
		name##_table[i] = STOP | 1; \
	name##_size = end; \
}
/* The longer codewords with the same first bits share a second table. */
#define SECOND_TABLES(name, MOST, BITS, ROOM, UP_TO, REST, ...) \
STEP int \
name##_second(unsigned code) \
PROMISE( \
	needs(ORDERED(name##_end, MOST) && UP_TO(BITS) && REST(name##_size)) \
	writes(whole(name##_table), name##_size, whole(name##_word), ##__VA_ARGS__) \
	gives(UP_TO(BITS) && REST(name##_size)) \
) \
{ \
	const unsigned mask = (1 << BITS) - 1; \
	unsigned start = 1 << BITS, bits = 0, prefix = ~0u; \
	int length = BITS + 1; \
	for (int i = name##_end[BITS]; i < name##_end[MAX_BITS]; i++) \
	LOOP( \
		writes(i, code, start, bits, prefix, length, whole(name##_table), name##_size, whole(name##_word), ##__VA_ARGS__) \
		keeps(i >= 0 && i <= MOST && length > BITS && length <= MAX_BITS && bits <= MAX_BITS - BITS) \
		keeps(start >= 1 << BITS && start <= name##_size && (prefix == ~0u || start + (1u << bits) <= name##_size)) \
		keeps(UP_TO(BITS) && REST(name##_size)) \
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
			name##_table[prefix] = SECOND | BITS | bits << 8 | start << 16; \
		} \
		const uint32_t entry = name##_entry(name##_symbol[i], length - BITS); \
		name##_word[i] = code; \
		for (unsigned k = code >> BITS; k < 1u << bits; k += 1u << (length - BITS)) \
		LOOP( \
			writes(k, whole(name##_table)) \
			keeps(UP_TO(BITS) && REST(name##_size)) \
			lessens(k < 1u << bits ? (1u << bits) - k : 0) \
		) \
			name##_table[start + k] = entry; \
		code = next_code(code, 1u << length); \
	} \
	return 1; \
}

#define NOTHING(...) 1
TWICE(size, size_table, SIZE_BITS, NOTHING)
LEVEL(size, SIZES, SIZE_BITS, NOTHING)
FIRST_TABLE(size, SIZES, SIZE_BITS, NOTHING, 1)

TWICE(litlen, litlen_table, MAIN_BITS, LITLEN_UP_TO)
LEVEL(litlen, SYMBOLS, MAIN_BITS, LITLEN_UP_TO)
FIRST_TABLE(litlen, SYMBOLS, MAIN_BITS, LITLEN_UP_TO, 1)
APPEND(litlen, MAIN_BITS, LITLEN_ROOM, LITLEN_UP_TO, LITLEN_REST)
SECOND_TABLES(litlen, SYMBOLS, MAIN_BITS, LITLEN_ROOM, LITLEN_UP_TO, LITLEN_REST)

/* Entries stay right when `reach` grows. */
TWICE(distance, distance_table, DISTANCE_BITS, DISTANCE_UP_TO)
LEVEL(distance, DISTANCES, DISTANCE_BITS, DISTANCE_UP_TO, reach)
FIRST_TABLE(distance, DISTANCES, DISTANCE_BITS, DISTANCE_UP_TO, reach <= ZLIB_HISTORY, reach)
APPEND(distance, DISTANCE_BITS, DISTANCE_ROOM, DISTANCE_UP_TO, DISTANCE_REST)
SECOND_TABLES(distance, DISTANCES, DISTANCE_BITS, DISTANCE_ROOM, DISTANCE_UP_TO, DISTANCE_REST, reach)

/* Build the tables for the block of this reader. Returns 0 if its codes are
 * not right. */
static int
own_tables(const ZlibReader *z)
PROMISE(
	needs(object(z, sizeof(ZlibReader)) && ZLIB_SIZES(z))
	writes(ZLIB_TABLES)
	gives(ZLIB_TABLES_RIGHT)
	gives(returned ? owner == z : owner == NULL)
)
{
	owner = NULL;
	reach = 0;
	litlen_size = 1 << MAIN_BITS;
	distance_size = 1 << DISTANCE_BITS;
	if (!sort_symbols(litlen_end, litlen_symbol, z->sizes, z->litlen) ||
		!sort_symbols(distance_end, distance_symbol, z->sizes + z->litlen, z->distances))
		return 0;
	const unsigned litlen = litlen_first(), distance = distance_first();
	if ((litlen_end[MAIN_BITS] < litlen_end[MAX_BITS] && !litlen_second(litlen)) ||
		(distance_end[DISTANCE_BITS] < distance_end[MAX_BITS] && !distance_second(distance)))
		return 0;
	has_tokens = 0;
	owner = z;
	return 1;
}

/* ---- Tokens ---- */

/* read_tokens keeps the next bits above three others. */
enum { TOKEN_SCALE = 3 };

INLINE uint64_t
token(unsigned flags, unsigned bits, unsigned extra, unsigned value, unsigned length)
PROMISE(
	needs(bits >= 1 && bits <= TOKEN_BITS && extra <= 13 && value < 1 << 16 && length <= TOKEN_BYTES)
	needs(flags == RARE ? extra <= 5 && value + (1 << extra) - 1 <= 258 :
		length >= 1 && (flags == WORDS || (!flags && value + (1 << extra) - 1 <= reach)))
	writes()
	gives(TOKEN_RIGHT(returned) && (flags != WORDS || (returned & WORDS && !(returned & RARE))))
)
{
	return flags | (bits + extra) | length << 8 | ((1u << extra) - 1) << 16 |
		(uint64_t) (bits + TOKEN_SCALE) << 32 | (uint64_t) value << 48;
}

#define USUAL_RIGHT (usual_count >= 0 && usual_count <= TOKEN_BYTES && every(usual_n, TOKEN_BYTES, usual_n >= usual_count || \
	(usual[usual_n].bits >= 1 && usual[usual_n].bits < 32 && usual[usual_n].length >= 1 && usual[usual_n].length <= TOKEN_BYTES)))
#define LITERALS_RIGHT every(literal_n, TOKEN_BITS + 1, literal_end[literal_n] <= SYMBOLS)

/* The next functions write the tokens which have exactly so many bits. This
 * one is for single symbols, first the literals. */
static void
put_symbols(int bits)
PROMISE(
	needs(bits >= 1 && bits <= TOKEN_BITS && CODES_RIGHT && USUAL_RIGHT && LITERALS_RIGHT)
	needs(TOKENS_UP_TO(bits))
	writes(TOKEN_TABLES)
	gives(TOKENS_UP_TO(bits))
	gives(USUAL_RIGHT && LITERALS_RIGHT)
)
{
	const int end = litlen_end[bits], mask = (1 << bits) - 1;
	int i = litlen_end[bits - 1];
	for (; i < end && litlen_symbol[i] < LITERALS; i++)
	LOOP(
		writes(i, whole(tokens))
		keeps(i >= 0 && i <= SYMBOLS)
		keeps(TOKENS_UP_TO(bits))
		lessens(SYMBOLS - i)
	)
		tokens[litlen_word[i] & mask] = token(WORDS, bits, 0, litlen_symbol[i], 1);
	literal_end[bits] = i;
	for (; i < end; i++)
	LOOP(
		writes(i, whole(tokens), whole(usual), usual_count)
		keeps(i >= 0 && i <= SYMBOLS && USUAL_RIGHT)
		keeps(TOKENS_UP_TO(bits))
		lessens(SYMBOLS - i)
	)
	{
		const int s = litlen_symbol[i];
		if (s <= LITERALS || s >= 286)
			continue;
		const unsigned word = litlen_word[i], extra = lengths[s - LITERALS] & 31, length = lengths[s - LITERALS] >> 18;
		tokens[word & mask] = token(RARE, bits, extra, length, 0);
		for (unsigned k = 0; k < 1u << extra && length + k <= TOKEN_BYTES && usual_count < TOKEN_BYTES; k++)
		LOOP(
			writes(k, whole(usual), usual_count)
			keeps(k <= 32 && USUAL_RIGHT)
			lessens(32 - k)
		)
		{
			usual[usual_count].word = word | k << bits;
			usual[usual_count].bits = bits + extra;
			usual[usual_count++].length = length + k;
		}
	}
}

/* Two literals */
static void
put_pairs(int bits)
PROMISE(
	needs(bits >= 1 && bits <= TOKEN_BITS && CODES_RIGHT && LITERALS_RIGHT)
	needs(TOKENS_UP_TO(bits))
	writes(whole(tokens))
	gives(TOKENS_UP_TO(bits))
)
{
	const int mask = (1 << bits) - 1;
	for (int first = 1; first < bits; first++)
	LOOP(
		writes(first, whole(tokens))
		keeps(first >= 1 && first <= bits)
		keeps(TOKENS_UP_TO(bits))
		lessens(bits - first)
	)
		for (int a = litlen_end[first - 1]; a < literal_end[first]; a++)
		LOOP(
			writes(a, whole(tokens))
			keeps(a >= 0 && a <= SYMBOLS)
			keeps(TOKENS_UP_TO(bits))
			lessens(SYMBOLS - a)
		)
		{
			const uint64_t entry = token(WORDS, bits, 0, litlen_symbol[a], 2);
			for (int b = litlen_end[bits - first - 1]; b < literal_end[bits - first]; b++)
			LOOP(
				writes(b, whole(tokens))
				keeps(b >= 0 && b <= SYMBOLS)
				keeps(TOKENS_UP_TO(bits))
				lessens(SYMBOLS - b)
			)
				tokens[(litlen_word[a] | litlen_word[b] << first) & mask] = entry | (uint64_t) litlen_symbol[b] << 56;
		}
}

/* A length and a distance */
static void
put_matches(int bits)
PROMISE(
	needs(bits >= 1 && bits <= TOKEN_BITS && CODES_RIGHT && USUAL_RIGHT)
	needs(TOKENS_UP_TO(bits))
	writes(whole(tokens))
	gives(TOKENS_UP_TO(bits))
)
{
	for (int a = 0; a < usual_count; a++)
	LOOP(
		writes(a, whole(tokens))
		keeps(a >= 0 && a <= usual_count)
		keeps(TOKENS_UP_TO(bits))
		lessens(usual_count - a)
	)
	{
		const unsigned word = usual[a].word, first = usual[a].bits, length = usual[a].length;
		const int rest = bits - first;
		if (rest <= 0)
			continue;
		for (int b = distance_end[rest - 1]; b < distance_end[rest]; b++)
		LOOP(
			writes(b, whole(tokens))
			keeps(b >= 0 && b <= DISTANCES)
			keeps(TOKENS_UP_TO(bits))
			lessens(DISTANCES - b)
		)
		{
			const uint32_t entry = distances[distance_symbol[b] & 31];
			const unsigned distance = entry >> 13 & 0x7fff, extra = entry >> 28;
			if (length <= distance && distance + (1u << extra) - 1 <= reach)
				tokens[(word | (unsigned) distance_word[b] << first) & ((1 << bits) - 1)] = token(0, bits, extra, distance, length);
		}
	}
}

/* Like the other tables, this one is doubled for each further bit. */
TWICE(tokens, tokens, TOKEN_BITS, TOKENS_UP_TO)

STEP void
build_tokens(void)
PROMISE(
	needs(CODES_RIGHT && reach <= ZLIB_HISTORY)
	writes(TOKEN_TABLES)
	gives(TOKENS_RIGHT && has_tokens)
)
{
	memset(literal_end, 0, sizeof(literal_end));
	usual_count = 0;
	tokens[0] = RARE;
	for (int bits = 1; bits <= TOKEN_BITS; bits++)
	LOOP(
		writes(bits, TOKEN_TABLES)
		keeps(bits >= 1 && bits <= TOKEN_BITS + 1 && TOKENS_UP_TO(bits - 1) && USUAL_RIGHT && LITERALS_RIGHT)
		lessens(TOKEN_BITS + 1 - bits)
	)
	{
		tokens_twice(bits - 1);
		put_symbols(bits);
		put_pairs(bits);
		put_matches(bits);
	}
	has_tokens = 1;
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

INLINE uint64_t
rotate_right(uint64_t x, unsigned n)
{
	return x >> (n & 63) | x << (-n & 63);
}

/* Drop the lowest bits. Only the last six bits of `used` count. Those above
 * hold garbage. */
#define DROP(n) (bits >>= (n) & 63, used += (n))

/* The next bits of a head, at least 57 of them, and n of those */
#define REFILL() (at += used >> 3, used &= 7, bits = load64(in + at) >> used)
#define TAKE(n) ({ const unsigned t_ = bits & ((1u << (n)) - 1); DROP(n); t_; })

/* Read what a block starts with. It may reach past the end of the input,
 * where it finds zeros, or return 0 for an error there. */
STEP int
read_head(ZlibReader *z, const uint8_t *part)
PROMISE(
	needs(READS(z, part) && z->at <= z->end && z->end <= ZLIB_MOST && z->at + ZLIB_HEAD <= READABLE(z) && ZLIB_SIZES(z))
	needs(ZLIB_TABLES_RIGHT)
	writes(ZLIB_TABLES)
	writes(z->at, z->used, z->state, z->last, z->stored, z->litlen, z->distances, bytes(z->sizes, sizeof(z->sizes)), z->early)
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
	uint8_t sizes[ZLIB_LITLEN + ZLIB_DISTANCES + 138];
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
		memset(sizes, 0, SIZES);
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
		for (int i = 0; i < n;)
		LOOP(
			writes(i, at, used, bits, bytes(sizes, sizeof(sizes)))
			keeps(i >= 0 && i <= n && used < 64 && at < ZLIB_HEAD && 8 * at + used <= z->used + 74 + 7 * i && 8 * at + used > z->used)
			lessens(n - i)
		)
		{
			if (at > left)
				goto done;
			REFILL();
			/* Each symbol has at most 14 bits. */
			for (int k = 0; k < 4 && i < n; k++)
			LOOP(
				writes(k, i, used, bits, bytes(sizes, sizeof(sizes)))
				keeps(k >= 0 && k <= 4 && i >= entered(i) + k && i <= n && used <= 7 + 14 * k &&
					8 * at + used <= z->used + 74 + 7 * i && 8 * at + used > z->used)
				lessens(4 - k)
			)
			{
				const unsigned entry = size_table[bits & (SIZE_ROOM - 1)], symbol = entry >> 8;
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
	/* Another reader may use the tables before this block ends. */
	memcpy(z->sizes, sizes, sizeof(z->sizes));
	z->litlen = litlen;
	z->distances = distant;
	z->early = TOKENS_FROM;
	ok = own_tables(z);
done:
	z->at += at + (used >> 3);
	z->used = used & 7;
	return ok;
}
#undef REFILL
#undef TAKE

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
copy(uint8_t *from, unsigned distance, unsigned length)
PROMISE(
	needs(distance >= 1 && distance <= ZLIB_HISTORY && length >= 1 && length <= 258 && object(from, distance + length + 31))
	writes(bytes(from + distance, length + 31))
)
{
	uint8_t *const start = from + distance, *out = start;
	const uint8_t *const end = start + length;
	if (distance >= 16) {
		const uint8_t *in = from;
		_Pragma("clang loop unroll(disable)")
		do
		LOOP(
			writes(in, out, bytes(start, length + 31))
			keeps(together(in, from) && together(out, from) && moved(in, from) + distance == moved(out, from))
			keeps(moved(out, from) >= distance && moved(out, from) < distance + length)
			lessens(distance + length + 32 - moved(out, from))
		)
		{
			remember(in, from);
			remember(out, from);
			wasm_v128_store(out, wasm_v128_load(in));
			wasm_v128_store(out + 16, wasm_v128_load(in + 16));
			out += 32;
			in += 32;
		} while (out < end);
		return;
	}
	const vec pattern = wasm_i8x16_swizzle(wasm_v128_load(from), wasm_v128_load(repeated[distance]));
	const unsigned step = steps[distance];
	_Pragma("clang loop unroll(disable)")
	do
	LOOP(
		writes(out, bytes(start, length + 31))
		keeps(together(out, from) && moved(out, from) >= distance && moved(out, from) < distance + length)
		lessens(distance + length + 16 - moved(out, from))
	)
	{
		remember(out, from);
		wasm_v128_store(out, pattern);
	} while ((out += step) < end);
}

/* Look-ups for the next bits, which are above two others. Proof: choose */
INLINE uint32_t
litlen_at(uint32_t bits)
PROMISE(
	needs(LITLEN_TABLE_RIGHT && choose(any, bits >> SCALE & ((1 << MAIN_BITS) - 1)))
	writes()
	gives(LITLEN_FIRST(returned))
)
{
	return litlen_table[bits >> SCALE & ((1 << MAIN_BITS) - 1)];
}

/* Proof: choose */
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
#define SECOND_INDEX(first, bits) (((first) >> 16) + ((bits) >> SCALE & ((1u << ((first) >> 8 & 31)) - 1)))

/* Proof: choose */
INLINE uint32_t
more_litlen(uint32_t first, uint32_t bits)
PROMISE(
	needs(LITLEN_TABLE_RIGHT && choose(litlen_k, SECOND_INDEX(first, bits) - (1 << MAIN_BITS)))
	needs(first & SECOND && LITLEN_FIRST(first))
	writes()
	gives(LITLEN_RIGHT(returned, 9))
)
{
	return litlen_table[SECOND_INDEX(first, bits)];
}

/* Proof: choose */
INLINE uint32_t
more_distance(uint32_t first, uint32_t bits)
PROMISE(
	needs(DISTANCE_TABLE_RIGHT && choose(distance_k, SECOND_INDEX(first, bits) - (1 << DISTANCE_BITS)))
	needs(first & SECOND && DISTANCE_FIRST(first))
	writes()
	gives(DISTANCE_RIGHT(returned, 20))
)
{
	return distance_table[SECOND_INDEX(first, bits)];
}

/* Decode until the output reaches stop, the input reaches the limit, or the
 * block ends. A step reads ZLIB_STEP bytes at most. Returns 0 for an error. */
STEP int
read_symbols(ZlibReader *z, const uint8_t *part, size_t limit, uint8_t *buffer, size_t *done, size_t stop)
PROMISE(
	needs(READS(z, part) && WRITES_TO(buffer, done, stop) && BEFORE(z, limit))
	needs(z->state == CODES && LITLEN_TABLE_RIGHT)
	needs(DISTANCE_TABLE_RIGHT)
	writes(z->at, z->used, z->state, *done, whole(buffer))
	gives(z->used < 8 && BITS_BEFORE(z) >= 8 * before(z->at) + before(z->used) && z->at <= limit + ZLIB_STEP - 4)
	gives(*done >= before(*done) && *done <= stop + ZLIB_OVER)
	gives(z->state == CODES ? !returned || *done > before(*done) : z->state == DONE || z->state == BLOCK)
)
{
	const uint8_t *const input = INPUT(z, part), *const last = input + limit, *in = input + z->at;
	uint8_t *out = buffer + *done;
	const uint8_t *const end = buffer + stop;
	unsigned used = z->used;
	int ok = 1;
	/* The two lowest bits are garbage. At least 57 others are left at first. */
	uint64_t bits;
#define REFILL() (in += (used & 63) >> 3, used &= 7, bits = rotate_right(load64(in), used - SCALE))
	/* Every look-up waits for the one before. In V8, 32-bit shifts take
	 * one instruction less than others, so this doesn't wait for DROP. */
#define DROP_AND(LOOK_UP) ({ \
	const uint32_t next_ = LOOK_UP((uint32_t) bits >> (entry & 31)); \
	DROP(entry); \
	next_; \
})
#define PUT_LITERAL() do { \
	*out++ = entry >> 8; \
	entry = DROP_AND(litlen_at); \
} while (0)

	REFILL();
	uint32_t entry = litlen_at(bits);
	for (;;)
	LOOP(
		writes(in, out, used, bits, entry, whole(buffer))
		keeps(together(in, input) && moved(in, input) >= z->at && moved(in, input) <= limit + 6)
		keeps(together(out, buffer) && moved(out, buffer) >= *done && moved(out, buffer) < stop)
		keeps(used < 8 && 8 * moved(in, input) + used >= BITS_BEFORE(z) && LITLEN_FIRST(entry))
		lessens(stop - moved(out, buffer))
	)
	{
		remember(in, input);
		remember(out, buffer);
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
#define MORE(bits) more_litlen(entry, bits)
				entry = DROP_AND(MORE);
#undef MORE
				if ((int32_t) entry < 0) {
					PUT_LITERAL();
					goto next;
				}
			}
			if (entry & STOP) {
				DROP(entry);
				ok = entry >> 8 != 0;
				z->state = z->last ? DONE : BLOCK;
				break;
			}
		}
		const unsigned length = (entry >> 18) + ((uint32_t) bits >> (entry >> 8 & 31) & (entry >> 13 & 31));
		entry = DROP_AND(distance_at);
		REFILL();
		if (__builtin_expect(entry & (SECOND | STOP), 0)) {
			if (entry & SECOND) {
#define MORE(bits) more_distance(entry, bits)
				entry = DROP_AND(MORE);
#undef MORE
			}
			if (entry & STOP) {
				ok = 0;
				break;
			}
		}
		const unsigned distance = (entry >> 13 & 0x7fff) + ((uint32_t) bits >> (entry >> 8 & 31) & ((1u << (entry >> 28)) - 1));
		DROP(entry);
		entry = litlen_at(bits);
		if (__builtin_expect(distance > (size_t) (out - buffer), 0)) {
			ok = 0;
			break;
		}
		copy(out - distance, distance, length);
		out += length;
	next:
		if (out >= end || in >= last)
			break;
		REFILL();
	}
	remember(in, input);
	remember(out, buffer);
	z->at = in + ((used & 63) >> 3) - input;
	z->used = used & 7;
	*done = out - buffer;
	return ok;
}
#undef REFILL
#undef DROP_AND
#undef PUT_LITERAL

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

/* Add bytes above the bits which are left. All 61 bits are right then, but
 * those of incomplete bytes are not counted. */
#define FILL() (bits |= load64(in) << (have & 63), in += ((have & 63) ^ 63) >> 3, have |= 56)
#define LOOK_AT_TOKEN() (at = (uint32_t) bits & ((1 << TOKEN_BITS) - 1) << TOKEN_SCALE, entry = token_at(at))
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
read_tokens(ZlibReader *z, const uint8_t *part, size_t limit, uint8_t *buffer, size_t *done, size_t stop)
PROMISE(
	needs(READS(z, part) && WRITES_TO(buffer, done, stop) && BEFORE(z, limit) && *done >= reach)
	needs(TOKENS_RIGHT)
	needs(LITLEN_TABLE_RIGHT)
	needs(DISTANCE_TABLE_RIGHT)
	writes(z->at, z->used, *done, whole(buffer))
	gives(z->used < 8 && BITS_BEFORE(z) >= 8 * before(z->at) + before(z->used) && z->at <= limit + ZLIB_STEP - 4)
	gives(*done >= before(*done) && *done <= stop + ZLIB_OVER)
)
{
	const uint8_t *const input = INPUT(z, part), *const last = input + limit, *in = input + z->at;
	uint8_t *out = buffer + *done;
	const uint8_t *const end = buffer + stop;
	int ok = 1;
	/* Three bits of garbage, and then the next ones. The last six bits of
	 * `have` count both. Those above hold garbage. */
	uint64_t bits = (uint64_t) (*in++ >> z->used) << TOKEN_SCALE, have = TOKEN_SCALE + 8 - z->used, entry;
	uint32_t at;
#undef DROP
#define DROP(n) (bits >>= (n) & 63, have -= (n))
	FILL();
	while (out < end && in < last)
	LOOP(
		writes(in, out, bits, have, entry, at, whole(buffer))
		keeps(together(in, input) && moved(in, input) > z->at && moved(in, input) <= limit + 20)
		keeps(together(out, buffer) && moved(out, buffer) >= *done && moved(out, buffer) <= stop + ZLIB_OVER)
		keeps((have & 63) >= 8 && 8 * moved(in, input) + TOKEN_SCALE >= BITS_BEFORE(z) + (have & 63))
		lessens(stop + ZLIB_OVER + 1 - moved(out, buffer))
	)
	{
		remember(in, input);
		remember(out, buffer);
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
			symbol = litlen_at(bits >> (TOKEN_SCALE - SCALE));
			if (symbol & SECOND) {
				symbol = more_litlen(symbol, bits >> (TOKEN_SCALE - SCALE + MAIN_BITS));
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
		symbol = distance_at(bits >> (TOKEN_SCALE - SCALE));
		if (__builtin_expect(symbol & (SECOND | STOP), 0)) {
			if (symbol & SECOND) {
				DROP(DISTANCE_BITS);
				symbol = more_distance(symbol, bits >> (TOKEN_SCALE - SCALE));
			}
			if (symbol & STOP) {
				ok = 0;
				break;
			}
		}
		const unsigned distance = (symbol >> 13 & 0x7fff) +
			((uint32_t) (bits >> (TOKEN_SCALE - SCALE)) >> (symbol >> 8 & 31) & ((1u << (symbol >> 28)) - 1));
		DROP(symbol & 63);
		copy(out - distance, distance, length);
		out += length;
	}
	remember(in, input);
	remember(out, buffer);
	/* These are left in front of `in`. */
	const unsigned left = (have & 63) - TOKEN_SCALE;
	z->at = in - (left + 7) / 8 - input;
	z->used = -left & 7;
	*done = out - buffer;
	return ok;
}
#undef DROP

/* Like read_symbols, but this may also stop somewhere else. */
static int
read_codes(ZlibReader *z, const uint8_t *part, size_t limit, uint8_t *buffer, size_t *done, size_t stop)
PROMISE(
	needs(READS(z, part) && WRITES_TO(buffer, done, stop) && BEFORE(z, limit))
	needs(z->state == CODES && owner == z && ZLIB_TABLES_RIGHT)
	writes(z->at, z->used, z->state, z->early, *done, whole(buffer), TOKEN_TABLES)
	gives(z->used < 8 && BITS_BEFORE(z) >= 8 * before(z->at) + before(z->used) && z->at <= limit + ZLIB_STEP - 4)
	gives(*done >= before(*done) && *done <= stop + ZLIB_OVER)
	gives(z->state == CODES ? !returned || *done > before(*done) || z->at > before(z->at) : z->state == DONE || z->state == BLOCK)
	gives(ZLIB_TABLES_RIGHT)
)
{
	/* How much has to come first */
	const size_t start = *done, early = reach > start && reach - start > z->early ? reach - start : z->early;
	if (early) {
		const int ok = read_symbols(z, part, limit, buffer, done, early < stop - start ? start + early : stop);
		z->early -= *done - start < z->early ? *done - start : z->early;
		return ok;
	}
	if (!has_tokens)
		build_tokens();
	return read_tokens(z, part, limit, buffer, done, stop) &&
		(*done >= stop || z->at >= limit || read_symbols(z, part, limit, buffer, done, *done + 1));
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
#define STREAM(z, part, buffer, done, stop) (ZLIB_READER(z) && (z)->size <= ZLIB_MOST && object(part, (z)->size) && !(z)->waits && \
	object(done, sizeof(size_t)) && (stop) <= ZLIB_MOST && *(done) <= (stop) + ZLIB_OVER && object(buffer, (stop) + ZLIB_SLACK) && \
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
read_carefully(ZlibReader *z, const uint8_t *part, uint8_t *buffer, size_t *done, size_t stop)
PROMISE(
	needs(STREAM(z, part, buffer, done, stop) && ZLIB_TABLES_RIGHT)
	needs(z->state == BLOCK || (z->state == CODES && z->place != ZLIB_START_KEPT && z->end - z->at < ZLIB_STEP && *done < stop))
	writes(ZLIB_TABLES)
	writes(ZLIB_CHANGES(z), *done, whole(buffer))
	gives(ZLIB_TABLES_RIGHT)
	gives(ZLIB_STATE(z) && !z->waits && z->size == before(z->size) && *done >= before(*done) && *done <= stop + ZLIB_OVER)
	gives(returned == GOES_ON ? OWNED(z) && CLOSER(z, done) : returned == ZLIB_ERROR || (returned == ZLIB_MORE && z->place != ZLIB_START_KEPT && z->end - z->at < ZLIB_HEAD))
)
{
	if (z->place != ZLIB_START_KEPT && z->end - z->at < ZLIB_HEAD)
		keep_rest(z, part);
	const size_t at = z->at, have = z->end - at, start = *done;
	const unsigned used = z->used;
	const int state = z->state;
	const int ok = state == BLOCK ? read_head(z, part) : read_symbols(z, part, at + 1, buffer, done, stop);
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
	needs(STREAM(z, part, buffer, done, stop) && ZLIB_TABLES_RIGHT)
	writes(ZLIB_TABLES)
	writes(ZLIB_CHANGES(z), *done, whole(buffer))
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
		if ((in[0] & 15) != 8 || in[0] >> 4 > 7 || in[1] & 32 || (in[0] << 8 | in[1]) % 31)
			return ZLIB_ERROR;
		z->at += 2;
		z->state = BLOCK;
		return GOES_ON;
	case CODES:
		if (z->place == ZLIB_START_KEPT || have >= ZLIB_STEP)
			return read_codes(z, part, z->place == ZLIB_START_KEPT ? z->seam : z->end - ZLIB_STEP + 1, buffer, done, stop) ? GOES_ON : ZLIB_ERROR;
		/* One symbol after the other */
		return read_carefully(z, part, buffer, done, *done + 1);
	case BLOCK:
		return read_carefully(z, part, buffer, done, stop);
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
		writes(ZLIB_TABLES, ZLIB_CHANGES(z), *done, whole(buffer))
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
