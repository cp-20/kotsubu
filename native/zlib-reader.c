#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "contracts.h"
#include "simd.h"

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
 * look-up faster. If it points to itself, the last reader left the tables
 * of the fixed code ready for the next one. */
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
#ifdef CBMC
/* For the proofs: the first codeword with n bits, see zlib-codes.h */
static unsigned no_room;               /* so many entries a second table needs, if that's more than it has. That never happens, see test/enough.mjs. */
static uint32_t litlen_firsts[MAX_BITS + 1], distance_firsts[MAX_BITS + 1], size_firsts[MAX_BITS + 1];
#endif
/* For the tokens: where the literals with n bits end in the sorted symbols. And
 * all lengths which fit into a token, by their bits. The extra bits are a part
 * of the codeword here, and the length is one more than `less`. */
static uint16_t literal_end[TOKEN_BITS + 1];
typedef struct { uint16_t word; uint8_t less; } Fit;
static Fit fits[TOKEN_BITS][TOKEN_BYTES];
static uint8_t fit_count[TOKEN_BITS];

/* The entries for all lengths and distances, without the bits of their codewords */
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

/* Look-ups in the tables that these entries are for find the next bits above
 * two others, and for a token above three. */
enum { SCALE = 2, TOKEN_SCALE = 3 };

/* The entry of a symbol, if its codeword has so many bits in a table. For the
 * third code, that is a number of bits from bit 8. Other symbols are a RUN: a
 * mask for the extra bits from bit 8, how many there are from bit 16, and the
 * least length from bit 20. AGAIN is a run of the last number, others are zeros. */
enum { RUN = 1 << 6, AGAIN = 1 << 24 };
#define ENTRY(name, symbol, bits) name##_ENTRY(symbol, bits)
#define litlen_ENTRY(symbol, bits) ((symbol) < LITERALS ? LITERAL | (symbol) << 8 | (bits) : \
	(symbol) < 286 ? lengths[(symbol) - LITERALS] + (bits) + (((bits) + SCALE) << 8) : STOP | 1)
#define distance_ENTRY(symbol, bits) (distances[(symbol) & 31] + (bits) + (((bits) + SCALE) << 8))
#define size_ENTRY(symbol, bits) ((bits) | ((symbol) < 16 ? (symbol) << 8 : RUN | ((symbol) == 16 ? AGAIN | 3 << 20 | 2 << 16 | 3 << 8 : \
	(symbol) == 17 ? 3 << 20 | 3 << 16 | 7 << 8 : 11 << 20 | 7 << 16 | 127 << 8)))

/* A token, see above */
#define TOKEN_OF(flags, bits, extra, value, length) ((flags) | ((bits) + (extra)) | (length) << 8 | ((1u << (extra)) - 1) << 16 | \
	(uint64_t) ((bits) + TOKEN_SCALE) << 32 | (uint64_t) (value) << 48)

/* Steps of proofs, which the compiler doesn't see. The prover would take do … while (0) for a loop. */
#ifdef CBMC
#include "zlib-codes.h"
#define BECAUSE(...) ({ __VA_ARGS__; })
#define FOR_PROOFS(x) , x
static int built_fixed;
#else
#define FOR_PROOFS(x)
#define BECAUSE(...) ((void) 0)
#endif
/* The same with what the tests need, which compare each step with the program */
#if defined(CBMC) || defined(ZLIB_SAYS)
#define FOR_SAYS(x) , x
#else
#define FOR_SAYS(x)
#endif

/* What the innermost loops rely on, as they don't check it for each symbol:
 * - The second tables are inside of the table.
 * - The bits of all symbols of a step are there after one load.
 * - No match is longer than 258 bytes, and none starts further back than
 *   `reach`. */
#define LENGTH_RIGHT(base, mask) ((base) >= 3 && (base) + (mask) <= 258)
#define LITLEN_RIGHT(e, most) (!((e) & SECOND) && ((e) & (LITERAL | STOP)) != (LITERAL | STOP) && ((e) & 63) <= ((e) & LITERAL ? 11 : most) && \
	((e) & (LITERAL | STOP) || (((e) >> 8 & 31) >= SCALE && LENGTH_RIGHT((e) >> 18, (e) >> 13 & 31))))
#define DISTANCE_RIGHT(e, most) (!((e) & SECOND) && ((e) & 63) <= (most) && \
	((e) & STOP || (((e) >> 8 & 31) >= SCALE && ((e) >> 13 & 0x7fff) >= 1 && ((e) >> 13 & 0x7fff) + (1u << ((e) >> 28)) - 1 <= reach)))
#define SECOND_RIGHT(start, bits, most, size) ((bits) <= (most) && (start) + (1u << (bits)) <= (size))
#define DISTANCE_FIRST(e) ((e) & SECOND ? ((e) & 63) == DISTANCE_BITS && SECOND_RIGHT((e) >> 16, (e) >> 8 & 31, 7, distance_size) : DISTANCE_RIGHT(e, 21))
#define RARE_RIGHT(e) ((e) >> 48 ? ((e) & 63) <= 16 && ((e) >> 32 & 31) > TOKEN_SCALE && ((e) >> 48) + ((e) >> 16 & 0xffff) <= 258 : \
	((e) & KINDS) == LONG ? SECOND_RIGHT((uint32_t) (e) >> 16, (e) >> 32 & 31, 4, litlen_size) : ((e) & 63) <= TOKEN_BITS && ((e) & KINDS) != KINDS)
#define TOKEN_RIGHT(e) ((e) & RARE ? RARE_RIGHT(e) : \
	((e) & 63) <= 24 && ((e) >> 8 & 31) >= 1 && ((e) >> 8 & 31) <= TOKEN_BYTES && ((e) >> 32 & 31) > TOKEN_SCALE && \
	((e) & WORDS || ((e) >> 48 && ((e) >> 48) + ((e) >> 16 & 0xffff) <= reach)))
/* That these tables are right as far as they are complete. The first ones grow
 * from no bits to all of them. The proofs look at any index of so many bits,
 * and at any index in the second tables. */
anything(any);
anything(litlen_k);
anything(distance_k);
#define LOWEST(bits) (any & ((1 << (bits)) - 1))
#define DISTANCE_UP_TO(bits) (reach <= ZLIB_HISTORY && DISTANCE_FIRST(distance_table[LOWEST(bits)]))
#define TOKENS_UP_TO(bits) (reach <= ZLIB_HISTORY && TOKEN_RIGHT(tokens[LOWEST(bits)]) && TOKEN_MEANS(, tokens[LOWEST(bits)]))
#define LITLEN_MORE(end) (litlen_size <= LITLEN_ROOM && whichever(litlen_k, (int) (end), LITLEN_RIGHT(litlen_more[litlen_k], 9)))
#define DISTANCE_MORE(end) (distance_size <= DISTANCE_ROOM && whichever(distance_k, (int) (end), DISTANCE_RIGHT(distance_more[distance_k], 20)))
#define SIZE_RIGHT(e) (!((e) & RUN) ? (e) >> 8 <= MAX_BITS : (((e) >> 20 & 15) >= 3 && ((e) >> 20 & 15) <= 11))
#define SIZES_UP_TO(bits) SIZE_RIGHT(size_table[LOWEST(bits)])
#define TOKEN_TABLES tokens, literal_end, fits, fit_count, litlen_word
#define TOKENS_RIGHT CLOSED(tokens_say, TOKENS_UP_TO(TOKEN_BITS) && LITLEN_MORE(litlen_size) && ALL_ENTERED(litlen, tokens, TOKEN_BITS))
#define DISTANCE_TABLE_RIGHT CLOSED(distance_say, DISTANCE_UP_TO(DISTANCE_BITS) && DISTANCE_MORE(distance_size) && ALL_ENTERED(distance, distance_table, DISTANCE_BITS))
#define ORDERED(end, n) every(end##_n, MAX_BITS, end[end##_n] <= end[end##_n + 1] && end[end##_n + 1] <= (n))
#define CODES_RIGHT CLOSED(codes_say, ORDERED(litlen_end, SYMBOLS) && ORDERED(distance_end, DISTANCES) && BOTH_CODES)
/* What changes with the tables, and what is always true about them */
/* In lists of changes, pointers and what they point to come first. For the solver, each of them could
 * change all variables in front of it. */
#define ZLIB_POINTERS pointer(owner), pointer(followed)
#define ZLIB_TABLES reach, no_room, built_fixed, size_table HIDDEN(fixed_litlen_ranks, fixed_distance_ranks) ALSO(fixed_say) \
	HIDDEN(litlen_size, litlen_more, litlen_end, litlen_symbol, litlen_firsts, TOKEN_TABLES) \
	HIDDEN(distance_size, distance_table, distance_more, distance_end, distance_symbol, distance_word, distance_firsts) \
	HIDDEN(SIZE_TABLES, ranks) ALSO(tokens_say) ALSO(distance_say) ALSO(codes_say) ALSO(same_say) ALSO(sizes_say)
#define SIZE_TABLES size_table HIDDEN(size_end, size_symbol, size_word, size_firsts) ALSO(sizes_say)
#define ZLIB_TABLES_RIGHT ((!owner || (CODES_RIGHT && DISTANCE_TABLE_RIGHT && TOKENS_RIGHT)) && (!built_fixed || FIXED_TABLES) && (owner != &owner || built_fixed))
/* The tables are those of the fixed code if this reader has built them for that. */
#define ZLIB_OWNS(z) (owner != (z) || (z)->litlen != ZLIB_LITLEN || built_fixed)
/* The proofs follow one stream, and these are what they know about it. */
#define ZLIB_FOLLOWED starts, said_start, said_base, SAID_ALL
#define ZLIB_FOLLOWS(z, part, buffer, done, result) (((result) == ZLIB_ERROR || (FOLLOWED(z, part) && FOLLOWED_TO(buffer, done) && (said.status == SAYS_WRONG || (followed == (z) && TOLD(z))))) && ENDS_LIKE(result, (z)->follows) && !((result) == ZLIB_END && ENDS_AMISS(z)))
/* Not at a byte, or not behind the last block */
#define ENDS_AMISS(z) ((z)->used || (said.status != SAYS_WRONG && (z)->state != DONE))
/* Then the stream has ended in front of the first whole byte that nobody has read. */
#define ZLIB_LEFT(z, left) (followed != (z) || said.status == SAYS_WRONG || ENDS_AMISS(z) || !SAID_HERE(z) || said.size != said.gone + TOTAL(z) || \
	(left) == said.size - (said.bit + 7) / 8)
#define ZLIB_BEGINS(z) (starts != any_start || any_start < 0 || (followed == (z) && said.status == SAYS_RUNNING && said.to == 0 && said.size == 0 && FOLLOWED(z, (z)->kept)))
enum { HEAD, BLOCK, STORED, CODES, DONE };     /* ZlibReader.state */
/* How many bits come before this place */
#define BITS_BEFORE(z) (8 * (z)->at + (z)->used)
#include "zlib-reader.h"

/* What the stream says, for tests. The header has it for the proofs. */
#ifdef ZLIB_SAYS
#include "zlib-says.h"
#endif
#if !defined(ZLIB_SAYS) && !defined(CBMC)
#define zlib_says(in) ((void) 0)
#define zlib_says_steps(in, n) ((void) 0)
#define zlib_says_restart() ((void) 0)
#define zlib_says_part(part, n) ((void) 0)
#define zlib_says_gone(n) ((void) 0)
#define zlib_says_from(n) ((void) 0)
#define zlib_says_try() ((void) 0)
#define zlib_says_back() ((void) 0)
#endif
#ifndef CBMC
#define zlib_says_block_here(in) zlib_says(in)
#define zlib_says_symbol_near_end(in) zlib_says(in)
#define zlib_says_header_here(in) zlib_says(in)
#define zlib_says_stored_here(in, n) zlib_says_steps(in, n)
#define zlib_says_nothing_here(in) zlib_says(in)
#define zlib_says_length_here(in) zlib_says(in)
#define zlib_says_restart_here(z) zlib_says_restart()
#define zlib_says_enter(z, part, size, buffer, done) ((void) 0)
#ifdef ZLIB_SAYS
#define zlib_says_token_here(in, entry, bits) zlib_says_steps(in, (uint32_t) (entry) & WORDS ? (entry) >> 8 & 31 : 1)
#define zlib_says_match_here(in, bits) zlib_says(in)
#define zlib_says_symbol_here(in, bits) zlib_says(in)
#define zlib_says_end_here(input, in, have, bits) zlib_says(input)
#else
#define zlib_says_token_here(in, entry, bits) ((void) 0)
#define zlib_says_match_here(in, bits) ((void) 0)
#define zlib_says_symbol_here(in, bits) ((void) 0)
#define zlib_says_end_here(input, in, have, bits) ((void) 0)
#endif
#endif

ZlibReader *
zlib_new(void)
{
	ZlibReader *z = malloc(planned_constant(sizeof(*z), PLAN_ZLIB));
	uint8_t *const kept = malloc(planned_constant(ZLIB_KEPT + ZLIB_STEP, PLAN_ZLIB));
	if (!z || !kept) {
		free(z);
		free(kept);
		return NULL;
	}
	*z = (ZlibReader) { .kept = kept, .waits = 1 };
	zlib_says_restart_here(z);
	return z;
}

void
zlib_free(ZlibReader *z)
{
	if (owner == z)
		owner = z->litlen == ZLIB_LITLEN ? &owner : NULL;
	free(z->kept);
	free(z);
}

void
zlib_restart(ZlibReader *z)
{
	if (owner == z)
		owner = z->litlen == ZLIB_LITLEN ? &owner : NULL;
	memset(&z->at, 0, sizeof(ZlibReader) - offsetof(ZlibReader, at));
#ifdef CBMC
	z->told = (ZlibTold) { 0 };
#endif
	z->waits = 1;
	zlib_says_restart_here(z);
}

/* ---- Tables ---- */

INLINE uint32_t
size_entry(unsigned symbol, unsigned bits)
PROMISE(
	needs(bits >= 1 && bits <= SIZE_BITS)
	writes()
	gives(SIZE_RIGHT(returned) && returned == ENTRY(size, symbol, bits))
)
{
	return ENTRY(size, symbol, bits);
}

INLINE uint32_t
litlen_entry(unsigned symbol, unsigned bits)
PROMISE(
	needs(bits >= 1 && bits <= MAX_BITS - TOKEN_BITS)
	writes()
	gives(LITLEN_RIGHT(returned, bits + 5) && returned == ENTRY(litlen, symbol, bits))
)
{
	return ENTRY(litlen, symbol, bits);
}

INLINE uint32_t
distance_entry(unsigned symbol, unsigned bits)
PROMISE(
	needs(bits >= 1 && bits <= DISTANCE_BITS && reach <= ZLIB_HISTORY)
	writes(reach)
	gives(reach >= before(reach) && reach <= ZLIB_HISTORY && DISTANCE_RIGHT(returned, bits + 13))
	gives(returned == ENTRY(distance, symbol, bits))
)
{
	const uint32_t entry = distances[symbol & 31];
	const unsigned farthest = (entry >> 13 & 0x7fff) + (1u << (entry >> 28)) - 1;
	if (reach < farthest)
		reach = farthest;
	return ENTRY(distance, symbol, bits);
}

/* So many sizes can be read. The proofs take small codes apart, for arrays with
 * a constant size. */
#ifdef FEW_SYMBOLS
#define SIZES_THERE(sizes, n) (((n) <= 32) == FEW_SYMBOLS && object(sizes, FEW_SYMBOLS ? 32 : SYMBOLS))
#else
#define SIZES_THERE(sizes, n) object(sizes, (n) <= 32 ? 32 : SYMBOLS)
#endif

/* How many codewords have so many bits? Proof: no-tables; cases FEW_SYMBOLS */
INLINE void
count_sizes(uint16_t *count, const uint8_t *sizes, int n)
PROMISE(
	needs(object(count, sizeof(uint16_t) * (MAX_BITS + 1)) && n >= 0 && n <= SYMBOLS && SIZES_THERE(sizes, n))
	writes(whole(count))
	gives(SUM(count) <= n)
	gives(!RANKED(sizes, n) || !IS_ROW(row_n) || count[row_n] == ranks[n])
)
{
	memset(count, 0, sizeof(uint16_t) * (MAX_BITS + 1));
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, whole(count))
		keeps(i >= 0 && i <= n && SUM(count) <= i)
		keeps(!RANKED(sizes, n) || !IS_ROW(row_n) || count[row_n] == ranks[i])
		lessens(n - i)
	)
	{
		BECAUSE(if (RANKED(sizes, n)) rank_step(ranks, sizes, n, i));
		count[sizes[i] & MAX_BITS]++;
	}
}

/* Give symbol k the next place of its length. Proof: separate */
INLINE void
place_symbol(uint16_t *next, uint16_t *symbol, const uint8_t *sizes, int k FOR_PROOFS(int n) FOR_PROOFS(const uint16_t *end))
PROMISE(
	needs(object(next, sizeof(uint16_t) * (MAX_BITS + 1)) && object(symbol, sizeof(uint16_t) * SORTED) && object(end, sizeof(uint16_t) * (MAX_BITS + 1)))
	needs(n >= 0 && n <= SYMBOLS && SIZES_THERE(sizes, n) && k >= 0 && k < (n + 31) / 32 * 32)
	needs(!RANKED(sizes, n) || (k < n && sizes[k] != 0 && ROWS_RIGHT(next, end, symbol, sizes, n, k)))
	writes(whole(next), whole(symbol))
	gives(!RANKED(sizes, n) || ROWS_RIGHT(next, end, symbol, sizes, n, k + 1))
)
{
	BECAUSE(if (RANKED(sizes, n)) {
		rank_step(ranks, sizes, n, k);
		row_has_room(next, end, sizes, n, k);
		rows_apart(end, sizes[k], row_n);
	});
	symbol[next[sizes[k] & MAX_BITS]++ & (SORTED - 1)] = k;
}

/* Give the used symbols from number i to i + 31 the next places of their
 * lengths. This reads the sizes at once.
 * Proof: values; no-tables; cases FEW_SYMBOLS */
INLINE void
sort_32(uint16_t *next, uint16_t *symbol, const uint8_t *sizes, int n, int i FOR_PROOFS(const uint16_t *end))
PROMISE(
	needs(object(next, sizeof(uint16_t) * (MAX_BITS + 1)) && object(symbol, sizeof(uint16_t) * SORTED) && object(end, sizeof(uint16_t) * (MAX_BITS + 1)))
	needs(n >= 0 && n <= SYMBOLS && SIZES_THERE(sizes, n) && i >= 0 && i < n && i % 32 == 0)
	needs(!RANKED(sizes, n) || ROWS_RIGHT(next, end, symbol, sizes, n, i))
	writes(whole(next), whole(symbol))
	gives(!RANKED(sizes, n) || ROWS_RIGHT(next, end, symbol, sizes, n, i + 32))
)
{
#define USED(at) wasm_i8x16_bitmask(wasm_i8x16_gt(wasm_v128_load(sizes + (at)), wasm_i8x16_const_splat(0)))
	uint32_t used = USED(i) | (uint32_t) USED(i + 16) << 16;
#undef USED
	if (n - i < 32)
		used &= (1u << (n - i)) - 1;
	BECAUSE(if (RANKED(sizes, n)) {
		if (used_j >= 0 && used_j < 32 && i + used_j < n)
			rank_step(ranks, sizes, n, i + used_j);
		same_rank(used, sizes, n, i, 0);
	});
	for (; used; used &= used - 1)
	LOOP(
		writes(used, whole(next), whole(symbol))
		keeps(!RANKED(sizes, n) || USED_RIGHT(used, sizes, n, i, NEXT_USED(used)))
		keeps(!RANKED(sizes, n) || ROWS_RIGHT(next, end, symbol, sizes, n, i + NEXT_USED(used)))
		lessens(used)
	)
	{
		const int k = i + __builtin_ctz(used);
		BECAUSE(if (RANKED(sizes, n)) {
			used_step(used, sizes, n, i, k - i, k - i);
			same_rank(used & (used - 1), sizes, n, i, k - i + 1);
		});
		place_symbol(next, symbol, sizes, k FOR_PROOFS(n) FOR_PROOFS(end));
	}
}

/* Sort the symbols of a code. Returns whether it is complete. Only one for a
 * single symbol may be incomplete, with a codeword of one bit.
 * Proof: no-tables; cases FEW_SYMBOLS; unwind sort_symbols.0:16 */
STEP int
sort_symbols(uint16_t *end, uint16_t *symbol, const uint8_t *sizes, int n)
PROMISE(
	needs(object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && object(symbol, sizeof(uint16_t) * SORTED))
	needs(n >= 0 && n <= SYMBOLS && SIZES_THERE(sizes, n))
	writes(whole(end), whole(symbol))
	gives(ORDERED(end, n) && end[0] == 0)
	gives(returned ? SPACE_RIGHT(end) : !SPACE_RIGHT(end))
	gives(!RANKED(sizes, n) || (ROW_SORTED(end, symbol, sizes, n) && ROW_RISES(end, symbol)))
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
	LOOP(
		writes(i, whole(next), whole(symbol))
		keeps(i >= 0 && i <= (n + 31) / 32 * 32 && i % 32 == 0)
		keeps(!RANKED(sizes, n) || ROWS_RIGHT(next, end, symbol, sizes, n, i))
		lessens(n + 32 - i)
	)
		sort_32(next, symbol, sizes, n, i FOR_PROOFS(end));
	return space == 1 << MAX_BITS || !end[MAX_BITS] || (end[MAX_BITS] == 1 && end[1]);
}

/* A codeword starts with its first bit, which is the lowest one of an index.
 * Returns the next one with as many bits, or one more bit after the last. */
INLINE unsigned
next_code(unsigned code, unsigned size)
PROMISE(
	needs(size >= 2 && size <= 1 << MAX_BITS && (size & (size - 1)) == 0)
	writes()
	gives(code == size - 1 ? returned == size : code >= size ||
		(returned < size && REVERSED(returned) == REVERSED(code) + REVERSED(size >> 1)))
)
{
	const unsigned zeros = code ^ (size - 1);
	if (!zeros)
		return size;
	const unsigned bit = 1u << (31 - __builtin_clz(zeros));
	return (code & (bit - 1)) | bit;
}

/* Append a copy of the first entries of a table. The table builders use the
 * scalar loop in proofs and in tests with sanitizers. Each builder checks
 * the size, and copy_behind() proves the same copy for every byte. */
#ifdef CBMC
#define HALF_BYTES(n) ((n) >= 4 && (n) <= (1u << (TOKEN_BITS - 1)) * sizeof(uint64_t) && !((n) & ((n) - 1)))
#endif
#if __has_feature(address_sanitizer)
#define COPY_ENTRIES(table, size) \
	only_proof(__CPROVER_assert(HALF_BYTES(size * sizeof(*table)) && 2 * size <= sizeof(table) / sizeof(*table), "the table has room for both halves");) \
	for (int i = 0; i < size; i++) \
	LOOP( \
		writes(i, whole(table)) \
		keeps(i >= 0 && i <= size && table[any & (size - 1)] == entered(table[any & (size - 1)])) \
		keeps((any & (2 * size - 1)) >= size + i || table[any & (2 * size - 1)] == entered(table[any & (size - 1)])) \
		lessens(size - i) \
	) \
		table[size + i] = table[i]
#else
#define COPY_ENTRIES(table, size) copy_behind(table, size * sizeof(*table))
#endif

#if !__has_feature(address_sanitizer) || defined(CBMC)
/* Tables start with 4 or 8 bytes. Few bytes are not worth a call of memcpy().
 * Each pass copies 16 bytes. Proof: bytewise; z3 */
#ifdef CBMC
void
#else
STEP void
#endif
copy_behind(void *table, size_t bytes)
PROMISE(
	needs(HALF_BYTES(bytes))
	needs(object(table, bytes * 2))
	writes(bytes((uint8_t *) table + bytes, bytes))
	gives(((uint8_t *) table)[any & (2 * bytes - 1)] == before(((uint8_t *) table)[any & (bytes - 1)]))
)
{
	uint8_t *const from = table;
	if (bytes >= 1024)
		memcpy(from + bytes, from, bytes);
	else if (bytes >= 16) {
		size_t i = 0;
		_Pragma("clang loop unroll(disable)")
		do
#ifdef CBMC
		LOOP(
			writes(i, bytes(from + bytes, bytes))
			keeps(i < bytes && i % 16 == 0)
			keeps((any & (bytes - 1)) >= i || from[bytes + (any & (bytes - 1))] == from[any & (bytes - 1)])
			lessens(bytes - i)
		)
#endif
			wasm_v128_store(from + bytes + i, wasm_v128_load(from + i));
		while ((i += 16) < bytes);
	}
	else if (bytes == 8)
		memcpy(from + 8, from, 8);
	else
		memcpy(from + 4, from, 4);
}
#endif

/* One more bit for a table: the entries for both of its values are the same
 * at first. */
#define TWICE(name, table, BITS) \
INLINE void \
name##_twice(int bits) \
PROMISE( \
	needs(bits >= 0 && bits < BITS) \
	writes(whole(table)) \
	gives(table[LOWEST(bits + 1)] == before(table[LOWEST(bits)])) \
) \
{ \
	const int size = 1 << bits; \
	COPY_ENTRIES(table, size); \
}

/* Build the first table of a sorted code. An entry is written once for the
 * bits of its codeword, and doubling the table fills in all the others. The
 * names of its functions and arrays start with the name of the code.
 * This one writes the entries for codewords with so many bits, and returns the
 * next codeword. */
#define LEVEL(name, MOST, BITS, UP_TO, ...) \
INLINE void \
name##_put(unsigned code, int i, int bits) \
PROMISE( \
	needs(bits >= 1 && bits <= BITS && CODE_RIGHT(name##_firsts, name##_end, MOST) && UP_TO(bits)) \
	needs(IN_ROW(name##_end, i, bits) && IS_WORD(name##_firsts, name##_end, code, i, bits)) \
	needs(ENTERED(name, bits, i) && WORDS_ENTERED(name, i)) \
	writes(name##_table, name##_word, ##__VA_ARGS__) \
	gives(UP_TO(bits) && ENTERED(name, bits, i + 1) && WORDS_ENTERED(name, i + 1)) \
) \
{ \
	BECAUSE(ITS_WORD(name, code, i, bits)); \
	name##_word[i] = code; \
	name##_table[code & ((1 << bits) - 1)] = name##_entry(name##_symbol[i], bits); \
} \
INLINE unsigned \
name##_level(unsigned code, int bits) \
PROMISE( \
	needs(bits >= 1 && bits <= BITS && CODE_RIGHT(name##_firsts, name##_end, MOST) && UP_TO(bits)) \
	needs(IS_NEXT(name##_firsts, name##_end, code, name##_end[bits - 1], bits)) \
	needs(ENTERED(name, bits, name##_end[bits - 1]) && WORDS_ENTERED(name, name##_end[bits - 1])) \
	writes(name##_table, name##_word, ##__VA_ARGS__) \
	gives(UP_TO(bits)) \
	gives(IS_NEXT(name##_firsts, name##_end, returned, name##_end[bits], bits)) \
	gives(ENTERED(name, bits, name##_end[bits]) && WORDS_ENTERED(name, name##_end[bits])) \
) \
{ \
	for (int i = name##_end[bits - 1]; i < name##_end[bits]; i++) \
	LOOP( \
		writes(i, code, name##_table, name##_word, ##__VA_ARGS__) \
		keeps(i >= name##_end[bits - 1] && i <= name##_end[bits] && UP_TO(bits)) \
		keeps(IS_NEXT(name##_firsts, name##_end, code, i, bits)) \
		keeps(ENTERED(name, bits, i) && WORDS_ENTERED(name, i)) \
		lessens(MOST - i) \
	) \
	{ \
		name##_put(code, i, bits); \
		code = next_code(code, 1u << bits); \
	} \
	return code; \
}
#define FIRST_TABLE(name, MOST, BITS, UP_TO, KNOWN, ...) \
INLINE unsigned \
name##_first(void) \
PROMISE( \
	needs(CODE_RIGHT(name##_firsts, name##_end, MOST) && KNOWN) \
	writes(name##_table, name##_word, ##__VA_ARGS__) \
	gives(UP_TO(BITS)) \
	gives(IS_NEXT(name##_firsts, name##_end, returned, name##_end[BITS], BITS + 1)) \
	gives(ENTERED(name, BITS, name##_end[BITS]) && WORDS_ENTERED(name, name##_end[BITS])) \
) \
{ \
	unsigned code = 0; \
	name##_table[0] = STOP | 1; \
	for (int bits = 0; bits < BITS; bits++) \
	LOOP( \
		writes(bits, code, name##_table, name##_word, ##__VA_ARGS__) \
		keeps(bits >= 0 && bits <= BITS && UP_TO(bits)) \
		keeps(IS_NEXT(name##_firsts, name##_end, code, name##_end[bits], bits + 1)) \
		keeps(ENTERED(name, bits, name##_end[bits]) && WORDS_ENTERED(name, name##_end[bits])) \
		lessens(BITS - bits) \
	) \
	{ \
		name##_twice(bits); \
		code = name##_level(code, bits + 1); \
	} \
	return code; \
}

/* The longer codewords with the same first bits share a part of the second
 * table: from `start` on, for so many further bits. The first codeword has the
 * lowest number, so the others with these first bits follow. */
typedef struct { unsigned start, bits, prefix; } Part;
enum { NO_PREFIX = -1 };

/* How many bits do the codewords from number i on have behind their first ones? */
#define PART_BITS(name, MOST, BITS) \
INLINE int \
name##_part_bits(int i, int length) \
PROMISE( \
	needs(CODE_RIGHT(name##_firsts, name##_end, MOST) && length > BITS && length <= MAX_BITS && IN_ROW(name##_end, i, length)) \
	writes() \
	gives(returned >= 1 && returned <= MAX_BITS - BITS) \
	gives(PART_ENOUGH(name, BITS, i, length, returned)) \
	gives((unsigned) length - BITS <= (unsigned) returned && PART_LEAST(name, BITS, i, length, returned)) \
) \
{ \
	int bits = length - BITS, room = 1 << bits, more = name##_end[length] - i; \
	while ((room -= more) > 0 && BITS + bits < MAX_BITS) \
	LOOP( \
		writes(bits, room, more) \
		keeps(bits >= 1 && bits <= MAX_BITS - BITS && room >= 1 && room <= 1 << bits && more >= 0 && more <= SYMBOLS) \
		keeps(PART_ROOM(name, BITS, i, length, bits, room - more)) \
		keeps(bits >= length - BITS && PART_LEAST(name, BITS, i, length, bits)) \
		lessens(MAX_BITS - bits) \
	) \
	{ \
		bits++; \
		more = name##_end[BITS + bits] - name##_end[BITS + bits - 1]; \
		room *= 2; \
	} \
	return bits; \
}
/* Append an empty part. */
#define APPEND(name, BITS, ROOM, UP_TO, MORE) \
INLINE void \
name##_append(int bits) \
PROMISE( \
	needs(bits >= 1 && bits <= MAX_BITS - BITS && name##_size + (1u << bits) <= ROOM) \
	needs(UP_TO(BITS) && MORE(name##_size)) \
	writes(bytes(name##_more + name##_size, 4u << bits), name##_size) \
	gives(UP_TO(BITS) && MORE(name##_size) && name##_size == before(name##_size) + (1u << bits)) \
) \
{ \
	const unsigned end = name##_size + (1u << bits); \
	for (unsigned i = name##_size; i < end; i++) \
	LOOP( \
		writes(i, bytes(name##_more + name##_size, 4u << bits)) \
		keeps(i >= name##_size && i <= end && UP_TO(BITS) && MORE(i)) \
		lessens(end - i) \
	) \
		name##_more[i] = STOP | 1; \
	name##_size = end; \
}
/* Write the entry of a codeword to a part, for each value of the bits behind
 * it. It has `more` bits there. */
#define FILL_PART(name, BITS, ROOM, UP_TO, MORE) \
INLINE void \
name##_fill(unsigned start, int bits, unsigned code, int more, uint32_t entry) \
PROMISE( \
	needs(bits >= 1 && bits <= MAX_BITS - BITS && more >= 1 && more <= MAX_BITS - BITS && code < 1u << more) \
	needs(name##_size <= ROOM && start <= name##_size && start + (1u << bits) <= name##_size) \
	needs(UP_TO(BITS) && MORE(name##_size) && name##_MORE_RIGHT(entry)) \
	writes(bytes(name##_more + start, 4u << bits)) \
	gives(UP_TO(BITS) && MORE(name##_size)) \
	gives(name##_more[start + BEHIND(BITS, bits)] == (LOW(BEHIND(BITS, bits), more) == code ? entry : before(name##_more[start + BEHIND(BITS, bits)]))) \
) \
{ \
	for (unsigned k = code; k < 1u << bits; k += 1u << more) \
	LOOP( \
		writes(k, bytes(name##_more + start, 4u << bits)) \
		keeps(k < 1u << (MAX_BITS - BITS + 1) && LOW(k, more) == code) \
		keeps(UP_TO(BITS) && MORE(name##_size)) \
		keeps(name##_more[start + BEHIND(BITS, bits)] == \
			(LOW(BEHIND(BITS, bits), more) == code && BEHIND(BITS, bits) < k ? entry : entered(name##_more[start + BEHIND(BITS, bits)]))) \
		lessens((1u << (MAX_BITS - BITS + 1)) - k) \
	) \
		name##_more[start + k] = entry; \
}
/* Enter codeword number i. LINK(start, bits) is the entry for a part in the
 * first table. Returns 0 if there is no room. */
#define ENTER(name, MOST, BITS, ROOM, UP_TO, MORE, first, LINK, ...) \
INLINE int \
name##_enter(Part *p, int i, unsigned code, int length) \
PROMISE( \
	needs(object(p, sizeof(Part)) && CODE_RIGHT(name##_firsts, name##_end, MOST) && CODE_COMPLETE(name)) \
	needs(length > BITS && length <= MAX_BITS && IN_ROW(name##_end, i, length) && IS_WORD(name##_firsts, name##_end, code, i, length)) \
	needs(UP_TO(BITS) && MORE(name##_size) && PART_INSIDE(name, BITS, p) && PART_NEAR(name, BITS, p, i, length)) \
	needs(PARTS_ENTERED(name, first, BITS, p, i) && name##_WORDS(i)) \
	writes(whole(p), whole(first), name##_more, name##_size, name##_word, no_room, ##__VA_ARGS__) \
	gives(returned || no_room > ROOM) \
	gives(!returned || (UP_TO(BITS) && MORE(name##_size) && PART_INSIDE(name, BITS, p))) \
	gives(!returned || PART_NEAR(name, BITS, p, i + 1, length)) \
	gives(!returned || PARTS_ENTERED(name, first, BITS, p, i + 1)) \
	gives(!returned || name##_WORDS(i + 1)) \
) \
{ \
	const unsigned prefix = code & ((1 << BITS) - 1); \
	BECAUSE(ITS_WORD(name, code, i, length); LONG_WORD(name, BITS, code, i, length); LATER_ROW(name, length, its_n)); \
	if (prefix != p->prefix) { \
		const int bits = name##_part_bits(i, length); \
		BECAUSE(LATER_ROW(name, BITS + bits, its_n)); \
		if (name##_size + (1u << bits) > ROOM) { \
			BECAUSE(no_room = name##_size + (1u << bits)); \
			return 0; \
		} \
		*p = (Part) { name##_size, bits, prefix }; \
		name##_append(bits); \
		first[prefix] = LINK(p->start, bits); \
	} \
	name##_word[i] = code; \
	name##_fill(p->start, p->bits, code >> BITS, length - BITS, name##_entry(name##_symbol[i], length - BITS)); \
	return 1; \
}
/* Enter all longer codewords. This is the first one. */
#define SECOND_TABLE(name, MOST, BITS, ROOM, UP_TO, MORE, first, ...) \
STEP int \
name##_second(unsigned code) \
PROMISE( \
	needs(CODE_RIGHT(name##_firsts, name##_end, MOST) && CODE_COMPLETE(name) && UP_TO(BITS) && MORE(name##_size) && !name##_size) \
	needs(IS_NEXT(name##_firsts, name##_end, code, name##_end[BITS], BITS + 1)) \
	needs(SHORT_ENTERED(name, BITS) && name##_WORDS(name##_end[BITS])) \
	writes(whole(first), name##_more, name##_size, name##_word, no_room, ##__VA_ARGS__) \
	gives(returned || no_room > ROOM) \
	gives(!returned || (UP_TO(BITS) && MORE(name##_size))) \
	gives(!returned || ALL_ENTERED(name, first, BITS)) \
	gives(!returned || name##_WORDS(name##_end[MAX_BITS])) \
) \
{ \
	Part p = { 0, 0, NO_PREFIX }; \
	int length = BITS + 1; \
	BECAUSE(LATER_ROW(name, BITS, its_n)); \
	for (int i = name##_end[BITS]; i < name##_end[MAX_BITS]; i++) \
	LOOP( \
		writes(i, code, p, length, whole(first), name##_more, name##_size, name##_word, no_room, ##__VA_ARGS__) \
		keeps(length > BITS && length <= MAX_BITS && i >= name##_end[length - 1] && i <= name##_end[length]) \
		keeps(IS_NEXT(name##_firsts, name##_end, code, i, length)) \
		keeps(UP_TO(BITS) && MORE(name##_size) && PART_INSIDE(name, BITS, &p) && PART_NEAR(name, BITS, &p, i, length)) \
		keeps(PARTS_ENTERED(name, first, BITS, &p, i) && name##_WORDS(i)) \
		lessens(MOST - i) \
	) \
	{ \
		while (i >= name##_end[length]) \
		LOOP( \
			writes(length) \
			keeps(length > BITS && length <= MAX_BITS && i >= name##_end[length - 1] && i <= name##_end[length]) \
			keeps(IS_NEXT(name##_firsts, name##_end, code, i, length) && PART_NEAR(name, BITS, &p, i, length)) \
			lessens(MAX_BITS - length) \
		) \
			length++; \
		if (!name##_enter(&p, i, code, length)) \
			return 0; \
		code = next_code(code, 1u << length); \
	} \
	return 1; \
}

TWICE(size, size_table, SIZE_BITS)
LEVEL(size, SIZES, SIZE_BITS, SIZES_UP_TO)
FIRST_TABLE(size, SIZES, SIZE_BITS, SIZES_UP_TO, 1)

/* Entries stay right when `reach` grows. */
TWICE(distance, distance_table, DISTANCE_BITS)
LEVEL(distance, DISTANCES, DISTANCE_BITS, DISTANCE_UP_TO, reach)
FIRST_TABLE(distance, DISTANCES, DISTANCE_BITS, DISTANCE_UP_TO, reach <= ZLIB_HISTORY, reach)
#define DISTANCE_LINK(start, bits) (SECOND | DISTANCE_BITS | (bits) << 8 | (start) << 16)
PART_BITS(distance, DISTANCES, DISTANCE_BITS)
APPEND(distance, DISTANCE_BITS, DISTANCE_ROOM, DISTANCE_UP_TO, DISTANCE_MORE)
FILL_PART(distance, DISTANCE_BITS, DISTANCE_ROOM, DISTANCE_UP_TO, DISTANCE_MORE)
ENTER(distance, DISTANCES, DISTANCE_BITS, DISTANCE_ROOM, DISTANCE_UP_TO, DISTANCE_MORE, distance_table, DISTANCE_LINK, reach)
SECOND_TABLE(distance, DISTANCES, DISTANCE_BITS, DISTANCE_ROOM, DISTANCE_UP_TO, DISTANCE_MORE, distance_table, reach)

/* ---- Tokens ---- */

INLINE uint64_t
token(unsigned flags, unsigned bits, unsigned extra, unsigned value, unsigned length)
PROMISE(
	needs(bits >= 1 && bits <= TOKEN_BITS && extra <= 13 && value < 1 << 16 && length <= TOKEN_BYTES)
	needs(flags == RARE ? extra <= 5 && value >= 1 && value + (1 << extra) - 1 <= 258 :
		length >= 1 && (flags == WORDS || (!flags && value >= 1 && value + (1 << extra) - 1 <= reach)))
	writes()
	gives(TOKEN_RIGHT(returned) && returned == TOKEN_OF(flags, bits, extra, value, length))
)
{
	return TOKEN_OF(flags, bits, extra, value, length);
}

#define LITERALS_RIGHT every(literal_n, TOKEN_BITS + 1, literal_end[literal_n] <= SYMBOLS)
#define NO_LITERALS_FROM(bits) every(later_n, TOKEN_BITS + 1, later_n < (bits) || literal_end[later_n] == 0)
/* What the tokens are made of */
#define PARTS_RIGHT (LITERALS_RIGHT && WORDS_RIGHT && FITS_RIGHT)

/* The next functions write the tokens which have exactly so many bits, those of
 * a distance not counted. This one is for literal i, whose codeword has as many. */
INLINE void
put_literal(unsigned code, int bits, int i)
PROMISE(
	needs(bits >= 1 && bits <= TOKEN_BITS && CODES_RIGHT && IN_ROW(litlen_end, i, bits) && litlen_symbol[i] < LITERALS && IS_WORD(LITLEN_CODE, code, i, bits))
	needs(TOKENS_UP_TO(bits))
	writes(tokens[code & ((1 << bits) - 1)])
	gives(TOKENS_UP_TO(bits))
)
{
	BECAUSE(ONE_BEGINS(code, i, bits));
	tokens[code & ((1 << bits) - 1)] = token(WORDS, bits, 0, litlen_symbol[i], 1);
}

/* This one is for the length i, or for the end of the block. */
INLINE void
put_length(unsigned code, int bits, int i)
PROMISE(
	needs(bits >= 1 && bits <= TOKEN_BITS && CODES_RIGHT && IN_ROW(litlen_end, i, bits) && litlen_symbol[i] >= LITERALS && litlen_symbol[i] < SYMBOLS && IS_WORD(LITLEN_CODE, code, i, bits))
	needs(TOKENS_UP_TO(bits))
	writes(tokens[code & ((1 << bits) - 1)])
	gives(TOKENS_UP_TO(bits))
)
{
	BECAUSE(ONE_BEGINS(code, i, bits));
	const uint32_t entry = lengths[litlen_symbol[i] & (SYMBOLS - LITERALS - 1)];
	tokens[code & ((1 << bits) - 1)] = !(entry & STOP) ? token(RARE, bits, entry & 31, entry >> 18, 0) :
		RARE | bits | (litlen_symbol[i] == LITERALS ? END : 0);
}

/* The length i with each value of its extra bits, if it fits into a token.
 * Proof: no-tables */
INLINE void
put_fits(unsigned code, int bits, int i)
PROMISE(
	needs(bits >= 1 && bits <= TOKEN_BITS && CODES_RIGHT && IN_ROW(litlen_end, i, bits) && litlen_symbol[i] >= LITERALS && litlen_symbol[i] < SYMBOLS && IS_WORD(LITLEN_CODE, code, i, bits))
	needs(FITS_RIGHT)
	writes(fits, fit_count)
	gives(FITS_RIGHT)
)
{
	const uint32_t entry = lengths[litlen_symbol[i] & (SYMBOLS - LITERALS - 1)];
	const unsigned extra = entry & 31, first = bits + extra, least = entry >> 18;
	if (entry & STOP)
		return;
	BECAUSE(ONE_BEGINS(code, i, bits));
	for (unsigned k = 0; first < TOKEN_BITS && k < 1u << extra && least + k <= TOKEN_BYTES; k++)
	LOOP(
		writes(k, fits, fit_count)
		keeps(k <= 32 && FITS_RIGHT)
		lessens(32 - k)
	)
	{
		const int n = fit_count[first]++ & (TOKEN_BYTES - 1);
		fits[first][n].word = code | k << bits;
		fits[first][n].less = least + k - 1;
	}
}

/* All single symbols, first the literals. Returns the next codeword. */
static unsigned
put_symbols(unsigned code, int bits)
PROMISE(
	needs(bits >= 1 && bits <= TOKEN_BITS && CODES_RIGHT && PARTS_RIGHT && ROW_RISES(litlen_end, litlen_symbol) && NO_LITERALS_FROM(bits))
	needs(IS_NEXT(LITLEN_CODE, code, litlen_end[bits - 1], bits))
	needs(TOKENS_UP_TO(bits))
	writes(TOKEN_TABLES)
	gives(TOKENS_UP_TO(bits) && LITERALS_RIGHT)
	gives(WORDS_RIGHT)
	gives(NO_LITERALS_FROM(bits + 1))
	gives(FITS_RIGHT)
	gives(IS_NEXT(LITLEN_CODE, returned, litlen_end[bits], bits))
)
{
	const int end = litlen_end[bits];
	int i = litlen_end[bits - 1];
	BECAUSE(ROWS_APART(litlen, word_n, bits));
	for (; i < end && litlen_symbol[i] < LITERALS; i++)
	LOOP(
		writes(i, code, tokens, litlen_word)
		keeps(i >= litlen_end[bits - 1] && i <= end && IS_NEXT(LITLEN_CODE, code, i, bits))
		keeps(TOKENS_UP_TO(bits))
		keeps(WORDS_RIGHT && (word_n != bits || word_k < litlen_end[bits - 1] || word_k >= i || LITERAL_RIGHT(word_k, bits)))
		lessens(SYMBOLS - i)
	)
	{
		litlen_word[i] = code;
		put_literal(code, bits, i);
		code = next_code(code, 1u << bits);
	}
	literal_end[bits] = i;
	for (; i < end; i++)
	LOOP(
		writes(i, code, tokens, fits, fit_count)
		keeps(i >= litlen_end[bits - 1] && i <= end && IS_NEXT(LITLEN_CODE, code, i, bits))
		keeps(i == end || litlen_symbol[i] >= LITERALS)
		keeps(TOKENS_UP_TO(bits))
		keeps(FITS_RIGHT)
		lessens(SYMBOLS - i)
	)
	{
		BECAUSE(next_rises(i, bits));
		put_length(code, bits, i);
		put_fits(code, bits, i);
		code = next_code(code, 1u << bits);
	}
	return code;
}

/* The codewords for two symbols in one token, and how many bits they have: number k of the
 * literals, of the lengths which fit, and of the distances. Proof: choose */
INLINE unsigned
literal_word(int k, int bits)
PROMISE(
	needs(CODES_RIGHT && PARTS_RIGHT && LITERAL_AT(k, bits) && choose(word_k, k) && choose(word_n, bits))
	writes()
	gives(litlen_symbol[k] < LITERALS && IS_WORD(LITLEN_CODE, returned, k, bits))
)
{
	(void) bits;
	return litlen_word[k];
}

/* Proof: choose; z3 */
INLINE Fit
fit_at(int k, int bits)
PROMISE(
	needs(PARTS_RIGHT && FIT_AT(k, bits) && choose(fit_k, k) && choose(fit_n, bits))
	writes()
	gives(FIT_RIGHT(returned, bits))
)
{
	return fits[bits][k];
}

/* Proof: choose */
INLINE unsigned
distance_word_at(int k, int bits)
PROMISE(
	needs(CODES_RIGHT && DISTANCE_WORDS_RIGHT && IN_ROW(distance_end, k, bits) && choose(away_k, k) && choose(away_n, bits))
	writes()
	gives(IS_WORD(DISTANCE_CODE, returned, k, bits))
)
{
	(void) bits;
	return distance_word[k];
}

/* The token for literals a and b, whose codewords have so many bits */
INLINE void
put_pair(int a, int first, int b, int rest)
PROMISE(
	needs(first >= 1 && rest >= 1 && rest < TOKEN_BITS && first <= TOKEN_BITS - rest && CODES_RIGHT && PARTS_RIGHT && LITERAL_AT(a, first) && LITERAL_AT(b, rest))
	needs(TOKENS_UP_TO(first + rest))
	writes(tokens)
	gives(TOKENS_UP_TO(first + rest))
)
{
	const int bits = first + rest;
	const unsigned word = literal_word(a, first), next = literal_word(b, rest);
	BECAUSE(if (LOW(any, bits) == (word | next << first)) { ONE_BEGINS(word, a, first); TWO_FOLLOWS(next, b, rest, first); });
	tokens[(word | next << first) & ((1 << bits) - 1)] =
		token(WORDS, bits, 0, (litlen_symbol[a] & 255) | (litlen_symbol[b] & 255) << 8, 2);
}

/* Two literals. The codeword of the first one has `first` bits. */
static void
put_pairs(int bits, int first)
PROMISE(
	needs(first >= 1 && first < bits && bits <= TOKEN_BITS && CODES_RIGHT && PARTS_RIGHT)
	needs(TOKENS_UP_TO(bits))
	writes(tokens)
	gives(TOKENS_UP_TO(bits))
)
{
	const int rest = bits - first, from = litlen_end[rest - 1], to = literal_end[rest], end = literal_end[first];
	if (from >= to)
		return;
	for (int a = litlen_end[first - 1]; a < end; a++)
	LOOP(
		writes(a, tokens)
		keeps(a >= litlen_end[first - 1] && a <= SYMBOLS && TOKENS_UP_TO(bits))
		lessens(SYMBOLS - a)
	)
		for (int b = from; b < to; b++)
		LOOP(
			writes(b, tokens)
			keeps(b >= from && b <= SYMBOLS && TOKENS_UP_TO(bits))
			lessens(SYMBOLS - b)
		)
			put_pair(a, first, b, rest);
}

/* A length and a distance. The length with its extra bits has `first` bits. */
static void
put_matches(int bits, int first)
PROMISE(
	needs(first >= 1 && first < bits && bits <= TOKEN_BITS && CODES_RIGHT && PARTS_RIGHT && DISTANCE_WORDS_RIGHT)
	needs(TOKENS_UP_TO(bits))
	writes(tokens)
	gives(TOKENS_UP_TO(bits))
)
{
	const int rest = bits - first, end = distance_end[rest], count = fit_count[first];
	if (!count)
		return;
	for (int b = distance_end[rest - 1]; b < end; b++)
	LOOP(
		writes(b, tokens)
		keeps(b >= distance_end[rest - 1] && b <= DISTANCES && TOKENS_UP_TO(bits))
		lessens(DISTANCES - b)
	)
	{
		const uint32_t entry = distances[distance_symbol[b] & (DISTANCES - 1)];
		const unsigned distance = entry >> 13 & 0x7fff, extra = entry >> 28;
		if (entry & STOP || distance + (1u << extra) - 1 > reach)
			continue;
		for (int a = 0; a < count; a++)
		LOOP(
			writes(a, tokens)
			keeps(a >= 0 && a <= count && TOKENS_UP_TO(bits))
			lessens(count - a)
		)
		{
			const Fit fit = fit_at(a & (TOKEN_BYTES - 1), first);
			const unsigned word = distance_word_at(b, rest), length = (fit.less & (TOKEN_BYTES - 1)) + 1;
			BECAUSE(if (LOW(any, bits) == (fit.word | word << first)) FAR_FOLLOWS(word, b, rest, first));
			if (length <= distance)
				tokens[(fit.word | word << first) & ((1 << bits) - 1)] = token(0, bits, extra, distance, length);
		}
	}
}

/* Like the other tables, this one is doubled for each further bit. */
TWICE(tokens, tokens, TOKEN_BITS)

/* The tables for distances have to be there. This returns the first codeword
 * which is longer than that of a token. */
STEP unsigned
build_tokens(void)
PROMISE(
	needs(CODES_RIGHT && DISTANCE_WORDS_RIGHT && reach <= ZLIB_HISTORY && ROW_RISES(litlen_end, litlen_symbol))
	writes(TOKEN_TABLES)
	gives(TOKENS_UP_TO(TOKEN_BITS))
	gives(IS_NEXT(LITLEN_CODE, returned, litlen_end[TOKEN_BITS], TOKEN_BITS + 1))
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
		keeps(TOKENS_UP_TO(bits - 1))
		keeps(LITERALS_RIGHT)
		keeps(WORDS_RIGHT)
		keeps(FITS_RIGHT)
		keeps(NO_LITERALS_FROM(bits))
		keeps(IS_NEXT(LITLEN_CODE, code, litlen_end[bits - 1], bits))
		lessens(TOKEN_BITS + 1 - bits)
	)
	{
		tokens_twice(bits - 1);
		code = put_symbols(code, bits);
		if (!litlen_end[bits])
			least = bits + 1;
		BECAUSE(next_row(LITLEN_CODE, code, bits));
		for (int first = least; first < bits; first++)
		LOOP(
			writes(first, tokens)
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

#define LITLEN_LINK(start, bits) (RARE | LONG | (uint64_t) (start) << 16 | (uint64_t) (bits) << 32)
PART_BITS(litlen, SYMBOLS, TOKEN_BITS)
APPEND(litlen, TOKEN_BITS, LITLEN_ROOM, TOKENS_UP_TO, LITLEN_MORE)
FILL_PART(litlen, TOKEN_BITS, LITLEN_ROOM, TOKENS_UP_TO, LITLEN_MORE)
ENTER(litlen, SYMBOLS, TOKEN_BITS, LITLEN_ROOM, TOKENS_UP_TO, LITLEN_MORE, tokens, LITLEN_LINK)
SECOND_TABLE(litlen, SYMBOLS, TOKEN_BITS, LITLEN_ROOM, TOKENS_UP_TO, LITLEN_MORE, tokens)

/* Sort the symbols of this block. These return 0 if there is no such code. */
#define SORT_CODE(name, MOST, start, count, said_ranks, said_code) \
static int \
sort_##name(const ZlibReader *z) \
PROMISE( \
	needs(object(z, sizeof(ZlibReader)) && ZLIB_SIZES(z) && (!said_follows || (SAID_LISTS && SAID_SIZES(z)))) \
	writes(name##_end, name##_symbol, name##_firsts, ranks, fixed_##name##_ranks) \
	gives(!returned || (CODE_RIGHT(name##_firsts, name##_end, MOST) && ORDERED(name##_end, MOST) && ROW_RISES(name##_end, name##_symbol))) \
	gives(!returned || CODE_COMPLETE(name) || name##_end[MAX_BITS] == name##_end[1]) \
	gives(!said_follows || (returned && SAME_ROWS(name, said_code) && SAME_SYMBOL(name, said_code, same_k))) \
	gives(!returned || z->litlen != ZLIB_LITLEN || FIXED_LIST(name, MOST)) \
) \
{ \
	BECAUSE(rank_symbols(z->sizes, start, count)); \
	const int fits = sort_symbols(name##_end, name##_symbol, z->sizes + (start), count); \
	BECAUSE(if (z->litlen == ZLIB_LITLEN) { \
		same_list(name##_end, name##_symbol, z->sizes, fixed_lengths, start, count); \
		memcpy(fixed_##name##_ranks, ranks, sizeof(ranks)); \
	}); \
	BECAUSE(if (said_follows) same_ends(name##_end, name##_symbol, z->sizes, said_ranks, &said_code, said_lengths, start, count)); \
	if (!fits) \
		return 0; \
	BECAUSE(first_codes(name##_firsts, name##_end)); \
	BECAUSE(if (said_follows) same_code(name##_firsts, name##_end, name##_symbol, z->sizes, said_ranks, &said_code, said_lengths, start, count)); \
	return 1; \
}
/* Proof: no-tables */
SORT_CODE(litlen, SYMBOLS, 0, z->litlen, said_literal_ranks, said_literals)
/* Proof: no-tables */
SORT_CODE(distance, DISTANCES, z->litlen, z->distances, said_distance_ranks, said_distances)

#ifdef CBMC
/* The tables of the fixed code are right for each block with that code. */
static void
fixed_again(const ZlibReader *z)
PROMISE(
	needs(object(z, sizeof(ZlibReader)) && ZLIB_SIZES(z) && z->litlen == ZLIB_LITLEN && CODES_RIGHT && FIXED_TABLES && SAID_LISTS && SAID_SIZES(z))
	writes(ranks)
	gives(SAME_CODES)
)
{
	memcpy(ranks, fixed_litlen_ranks, sizeof(ranks));
	same_code(litlen_firsts, litlen_end, litlen_symbol, fixed_lengths, said_literal_ranks, &said_literals, said_lengths, 0, ZLIB_LITLEN);
	memcpy(ranks, fixed_distance_ranks, sizeof(ranks));
	same_code(distance_firsts, distance_end, distance_symbol, fixed_lengths, said_distance_ranks, &said_distances, said_lengths, ZLIB_LITLEN, ZLIB_DISTANCES);
}
#endif

/* Build the tables for the block of this reader. Returns 0 if its codes are
 * not right. */
static int
own_tables(const ZlibReader *z)
PROMISE(
	needs(object(z, sizeof(ZlibReader)) && ZLIB_SIZES(z) && ZLIB_TABLES_RIGHT)
	writes(pointer(owner), ZLIB_TABLES)
	gives(ZLIB_TABLES_RIGHT && ZLIB_OWNS(z))
	gives(returned ? owner == z : owner == NULL)
	needs(!said_follows || (SAID_LISTS && SAID_SIZES(z)))
	gives(!said_follows || (returned ? SAME_CODES : no_room > DISTANCE_ROOM))
)
{
	/* A dynamic code has at most 286 symbols. Only the fixed one has 288. */
	if (owner == &owner && z->litlen == ZLIB_LITLEN) {
		BECAUSE(if (said_follows) fixed_again(z));
		owner = z;
		return 1;
	}
	owner = NULL;
	BECAUSE(built_fixed = 0);
	reach = 0;
	litlen_size = distance_size = 0;
	if (!sort_litlen(z) || !sort_distance(z))
		return 0;
	BECAUSE(LATER_ROW(litlen, TOKEN_BITS, its_n); LATER_ROW(distance, DISTANCE_BITS, its_n));
	const unsigned distance = distance_first();
	if (distance_end[DISTANCE_BITS] < distance_end[MAX_BITS] && !distance_second(distance))
		return 0;
	const unsigned litlen = build_tokens();
	if (litlen_end[TOKEN_BITS] < litlen_end[MAX_BITS] && !litlen_second(litlen))
		return 0;
	owner = z;
	BECAUSE(built_fixed = z->litlen == ZLIB_LITLEN);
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

INLINE uint64_t
load64(const uint8_t *p)
PROMISE(needs(object(p, 8)) writes() gives(returned == ((const Loose64 *) p)->v))
{
	uint64_t x;
	memcpy(&x, p, 8);
	return x;
}

/* Drop the lowest bits. Only the last six bits of `used` count. Those above
 * hold garbage. */
#define DROP(n) (bits >>= (n) & 63, used += (n))

INLINE uint64_t
word_at(const uint8_t *in, size_t at, unsigned used)
PROMISE(
	needs(used < 8 && at < READABLE_MOST && object(in, at + 9))
	writes()
	gives(((returned ^ INPUT_WORD(in, 8 * (uint64_t) at + used)) << used) == 0)
)
{
	return load64(in + at) >> used;
}

/* The next bits of a head, at least 57 of them, and n of those */
#define REFILL() (at += used >> 3, used &= 7, bits = word_at(in, at, used))
#define TAKE(n) ({ const unsigned t_ = bits & ((1u << (n)) - 1); DROP(n); t_; })

/* Proof: choose */
INLINE uint32_t
size_at(uint32_t bits)
PROMISE(
	needs(SIZES_UP_TO(SIZE_BITS) && choose(any, bits & (SIZE_ROOM - 1)))
	writes()
	gives(SIZE_RIGHT(returned) && returned == size_table[bits & (SIZE_ROOM - 1)])
)
{
	return size_table[bits & (SIZE_ROOM - 1)];
}

/* 16 equal numbers. Proof: values; bytewise; no-tables */
INLINE void
put_same(uint8_t *sizes, unsigned at, uint8_t size)
PROMISE(
	needs(at <= 512 && object(sizes, at + 16))
	writes(bytes(sizes + at, 16))
	gives(size_k < (int) at || size_k >= (int) at + 16 || sizes[size_k] == size)
)
{
	wasm_v128_store(sizes + at, wasm_i8x16_splat(size));
}

/* A run of equal numbers from number i on, and up to 15 more. Proof: no-tables */
INLINE void
put_run(uint8_t *sizes, int i, int run, uint8_t size)
PROMISE(
	needs(object(sizes, ZLIB_LITLEN + ZLIB_DISTANCES + 144) && i >= 0 && i < ZLIB_LITLEN + ZLIB_DISTANCES && run >= 1 && run <= 138)
	writes(whole(sizes))
	gives(size_k < 0 || size_k >= i + run || sizes[size_k] == (size_k < i ? before(sizes[size_k < 0 || size_k >= 320 ? 0 : size_k]) : size))
)
{
	int k = 0;
	_Pragma("clang loop unroll(disable)")
	do
	LOOP(
		writes(k, whole(sizes))
		keeps(k >= 0 && k < run && k % 16 == 0)
		keeps(size_k < 0 || size_k >= i + k || sizes[size_k] == (size_k < i ? entered(sizes[size_k < 0 || size_k >= 320 ? 0 : size_k]) : size))
		lessens(run - k)
	)
	{
		put_same(sizes, i + k, size);
		k += 16;
	} while (k < run);
}

#ifdef SIZE_RUN
#define FOR_SIZE(entry) (((entry) & RUN) != 0) == SIZE_RUN
#else
#define FOR_SIZE(entry) 1
#endif
/* Read the number of bits of codeword i, or a run of them, which can write up to
 * 144 bytes more. Returns how many it was, or 0 for an error.
 * Proof: closed-tables; closed-input; no-tables; cases SIZE_RUN */
INLINE int
read_size(uint64_t *next, unsigned *place, uint8_t *sizes, int i FOR_SAYS(const uint8_t *in) FOR_PROOFS(size_t at) FOR_PROOFS(int n))
PROMISE(
	needs(object(next, sizeof(*next)) && object(place, sizeof(*place)) && object(sizes, ZLIB_LITLEN + ZLIB_DISTANCES + 144))
	needs(i >= 0 && i < n && n <= ZLIB_LITLEN + ZLIB_DISTANCES && at <= ZLIB_HEAD - 23 && *place <= 43 && object(in, ZLIB_HEAD))
	needs(FOR_SIZE(size_table[LOW(*next, SIZE_BITS)]) && SIZES_UP_TO(SIZE_BITS) && SIZES_SMALL(sizes, i) && SIZES_FOLLOW(in, at, *place, *next, sizes, i, n))
	writes(*next, *place, whole(sizes), LENGTH_CHANGES, said_previous, said_k, said_n, found_k, found_n)
	gives(returned >= 0 && returned <= 144 && SIZES_SMALL(sizes, i + returned))
	gives(*place >= before(*place) && *place <= before(*place) + 14 && (*place <= before(*place) + 7 * (unsigned) returned || returned == 0))
	gives(returned ? SIZES_FOLLOW(in, at, *place, *next, sizes, i + returned, n) : SAID_STOPS)
	gives(STAYS_STOPPED)
)
{
	uint64_t bits = *next;
	unsigned used = *place;
	const uint32_t entry = size_at(bits);
	BECAUSE(if (SAID_GOES_ON) {
		said_previous = PREVIOUS_LENGTH;
		if (i)
			same_size(sizes, said_lengths, i, i - 1);
		follow_size(in, entry, bits, used);
	});
	zlib_says_length_here(in);
	int run = 1;
	if (!(entry & (RUN | STOP))) {
		sizes[i] = entry >> 8;
		DROP(entry & 7);
	} else {
		if (entry & STOP || (entry & AGAIN && !i))
			return 0;
		run = (entry >> 20 & 15) + ((uint32_t) (bits >> (entry & 7)) & (entry >> 8 & 127));
		DROP((entry & 7) + (entry >> 16 & 7));
		BECAUSE(if (i) small_size(sizes, i, i - 1));
		const uint8_t same = entry & AGAIN ? sizes[i - 1] : 0;
		put_run(sizes, i, run, same);
	}
	*next = bits;
	*place = used;
	return run;
}

/* Read the numbers of bits of n codewords. `place` is how many bits of the input
 * come before them. Returns how many come before the rest, or 0 for an error.
 * No block has more than `left` bytes.
 * Proof: closed-tables; closed-input; no-tables */
STEP size_t
read_sizes(const uint8_t *in, size_t left, size_t place, uint8_t *sizes, int n)
PROMISE(
	needs(object(in, ZLIB_HEAD) && n >= 1 && n <= ZLIB_LITLEN + ZLIB_DISTANCES && object(sizes, ZLIB_LITLEN + ZLIB_DISTANCES + 144))
	needs(place >= 1 && place <= 81 && SIZES_UP_TO(SIZE_BITS) && LENGTHS_FOLLOW(0, place, sizes, 0, n) && (!SAID_GOES_ON || said.from + left >= said.size || left >= ZLIB_HEAD))
	writes(whole(sizes), LENGTH_CHANGES, said_previous, said_k, said_n, found_k, found_n)
	gives(returned == 0 || (returned >= place && returned <= place + 7 * n && SIZES_SMALL(sizes, n)))
	gives(returned ? LENGTHS_FOLLOW(0, returned, sizes, n, n) : SAID_STOPS)
	gives(STAYS_STOPPED)
)
{
	size_t at = place / 8;
	unsigned used = place % 8;
	int i = 0;
	while (i < n)
	LOOP(
		writes(i, at, used, whole(sizes), LENGTH_CHANGES, said_previous, said_k, said_n, found_k, found_n)
		keeps(STAYED_STOPPED && LENGTHS_FOLLOW(at, used, sizes, i, n))
		keeps(i >= 0 && i < n + 144 && at < ZLIB_HEAD && used < 64 && 8 * at + used >= place && 8 * at + used <= place + 7 * i)
		keeps(i <= n || 8 * at + used <= place + 7 * n + 14)
		keeps(SIZES_SMALL(sizes, i))
		lessens(i < n ? n - i : 0)
	)
	{
		if (at > left)
			return 0;
		at += used >> 3;
		used &= 7;
		uint64_t bits = word_at(in, at, used);
		/* At least 57 bits are there, and each step takes up to 14. */
		do
		LOOP(
			writes(i, used, bits, whole(sizes), LENGTH_CHANGES, said_previous, said_k, said_n, found_k, found_n)
			keeps(STAYED_STOPPED && SIZES_FOLLOW(in, at, used, bits, sizes, i, n))
			keeps(SIZES_SMALL(sizes, i) && i >= entered(i) && i < n && used <= 43 && 8 * at + used >= place && 8 * at + used <= place + 7 * i)
			lessens(n - i)
		)
		{
			const int run = read_size(&bits, &used, sizes, i FOR_SAYS(in) FOR_PROOFS(at) FOR_PROOFS(n));
			if (!run)
				return 0;
			i += run;
		} while (i < n && used <= 64 - 7 - 14);
	}
	return i == n ? 8 * at + used : 0;
}

/* The lengths of the fixed codes */
INLINE void
fixed_sizes(uint8_t *sizes)
PROMISE(
	needs(object(sizes, ZLIB_LITLEN + ZLIB_DISTANCES + 144))
	writes(whole(sizes))
	gives(FIXED_SIZES(sizes))
)
{
	memset(sizes, 8, 144);
	memset(sizes + 144, 9, 112);
	memset(sizes + 256, 7, 24);
	memset(sizes + 280, 8, 8);
	memset(sizes + ZLIB_LITLEN, 5, ZLIB_DISTANCES);
}

/* Which symbols they are for */
static const uint8_t order[SIZES] = { 16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15 };

/* Read the lengths of the third code, which come in a fixed order, and build
 * its table. Returns 0 if there is no such code. Proof: no-tables */
INLINE int
read_order(const uint8_t *in, size_t *byte, unsigned *bit, uint8_t *sizes, int listed)
PROMISE(
	needs(object(in, ZLIB_HEAD) && object(byte, sizeof(*byte)) && object(bit, sizeof(*bit)) && object(sizes, ZLIB_LITLEN + ZLIB_DISTANCES + 144))
	needs(*byte == 0 && *bit >= 17 && *bit <= 24 && listed >= 4 && listed <= SIZES && ORDER_FOLLOWS(in, *bit, listed))
	writes(*byte, *bit, whole(sizes), SIZE_TABLES HIDDEN(ranks))
	gives(8 * *byte + *bit == before(*bit) + 3 * listed && *bit <= 24)
	gives(!returned || SIZES_UP_TO(SIZE_BITS))
	gives(!SAID_GOES_ON || (returned && SIZE_TABLE_FOLLOWS))
)
{
	size_t at = 0;
	unsigned used = *bit;
	uint64_t bits;
	memset(sizes, 0, 32);
	for (int i = 0; i < listed; i++)
	LOOP(
		writes(i, at, used, bits, whole(sizes))
		keeps(i >= 0 && i <= listed && used <= 24 && at < 16 && 8 * at + used == entered(used) + 3 * i)
		keeps(size_k < 0 || size_k >= 32 || sizes[size_k] == (size_k < SIZES ? LISTED_SIZE(in, entered(used), i, size_k) : 0))
		lessens(listed - i)
	)
	{
		REFILL();
		sizes[order[i]] = TAKE(3);
	}
	*byte = at;
	*bit = used;
	BECAUSE(rank_symbols(sizes, 0, SIZES));
	const int fits = sort_symbols(size_end, size_symbol, sizes, SIZES);
	BECAUSE(if (SAID_GOES_ON) same_ends(size_end, size_symbol, sizes, said_order_ranks, &said_order, said_first, 0, SIZES));
	if (!fits)
		return 0;
	BECAUSE(first_codes(size_firsts, size_end));
	BECAUSE(if (SAID_GOES_ON) same_code(size_firsts, size_end, size_symbol, sizes, said_order_ranks, &said_order, said_first, 0, SIZES));
	size_first();
	return 1;
}

/* Read how many lengths there are, and then those of all codes. Returns the
 * number of the bit behind them, or 0. Proof: closed-tables */
INLINE size_t
read_lengths(const uint8_t *in, size_t left, unsigned used, uint8_t *sizes, int *litlen, int *distant)
PROMISE(
	needs(object(in, ZLIB_HEAD) && object(sizes, ZLIB_LITLEN + ZLIB_DISTANCES + 144) && object(litlen, sizeof(*litlen)) && object(distant, sizeof(*distant)))
	needs(used >= 3 && used <= 10 && LISTS_FOLLOW(in, used))
	needs(!SAID_GOES_ON || said.from + left >= said.size || left >= ZLIB_HEAD)
	writes(whole(sizes), *litlen, *distant, LENGTH_CHANGES, said_previous, said_k, said_n, found_k, found_n)
	writes(SIZE_TABLES)
	gives(returned == 0 || (returned > used && returned < 8 * ZLIB_HEAD && *litlen >= 257 && *litlen <= 286 && *distant >= 1 && *distant <= 32 && SIZES_SMALL(sizes, *litlen + *distant)))
	gives(STAYS_STOPPED)
	gives(returned ? LENGTHS_FOLLOW(0, returned, sizes, *litlen + *distant, *litlen + *distant) : SAID_STOPS)
	gives(!said_follows || !returned || *litlen == (int) said.literals)
)
{
	size_t at = 0;
	uint64_t bits = load64(in) >> used;
	*litlen = 257 + TAKE(5);
	*distant = 1 + TAKE(5);
	const int listed = 4 + TAKE(4);
	if (*litlen > 286 || !read_order(in, &at, &used, sizes, listed))
		return 0;
	return read_sizes(in, left, 8 * at + used, sizes, *litlen + *distant);
}

/* Another reader may use the tables before this block ends. So this one keeps the lengths. */
INLINE int
take_sizes(ZlibReader *z, const uint8_t *sizes, int litlen, int distant)
PROMISE(
	needs(object(z, sizeof(ZlibReader)) && object(sizes, ZLIB_LITLEN + ZLIB_DISTANCES + 144))
	needs(litlen >= 0 && litlen <= ZLIB_LITLEN && distant >= 0 && distant <= ZLIB_DISTANCES && SIZES_SMALL(sizes, litlen + distant))
	needs(ZLIB_TABLES_RIGHT && (litlen != ZLIB_LITLEN || (distant == ZLIB_DISTANCES && FIXED_SIZES(sizes))))
	needs(!said_follows || (SAID_LISTS && litlen == said_literal_count && distant == said_distance_count && SAME_SIZES(sizes, said_lengths, litlen + distant)))
	writes(pointer(owner), z->litlen, z->distances HIDDEN(z->sizes), ZLIB_TABLES ALSO(small_say))
	gives(ZLIB_TABLES_RIGHT && ZLIB_SIZES(z) && ZLIB_OWNS(z) && (!returned || owner == z))
	gives(!said_follows || (returned ? SAME_CODES : no_room > DISTANCE_ROOM))
)
{
	memcpy(z->sizes, sizes, sizeof(z->sizes));
	z->litlen = litlen;
	z->distances = distant;
	return own_tables(z);
}

/* Read what a block starts with. It may reach past the end of the input,
 * where it finds zeros, or return 0 for an error there. Proof: closed-tables; closed-input */
STEP int
read_head(ZlibReader *z, const uint8_t *part)
PROMISE(
	needs(READS(z, part) && z->at <= z->end && z->end <= ZLIB_MOST && z->at + ZLIB_HEAD <= READABLE(z) && ZLIB_SIZES(z) && ZLIB_OWNS(z))
	needs(ZLIB_TABLES_RIGHT)
	needs(said.status == SAYS_WRONG || (SAID_GOES_ON && said.next == SAYS_BLOCK && SAID_PLACE(z) && SAID_SMALL && SAID_HAS(said.bit, 0) && \
		(said.gone + z->end >= said.size || z->end - z->at >= ZLIB_HEAD)))
	writes(pointer(owner), z->at, z->used, z->state, z->last, z->stored, z->litlen, z->distances HIDDEN(z->sizes) ALSO(small_say))
	writes(ZLIB_TABLES, BLOCK_CHANGES, said.from, said_previous, said_k, said_n, found_k, found_n)
	gives(ZLIB_TABLES_RIGHT)
	gives(z->used < 8 && z->at >= before(z->at) && z->at - before(z->at) < ZLIB_HEAD)
	gives(BITS_BEFORE(z) > 8 * before(z->at) + before(z->used))
	gives(ZLIB_SIZES(z) && ZLIB_OWNS(z))
	gives(!returned || (z->state == STORED && z->used == 0) || (z->state == CODES && owner == z))
	gives(said.status == SAYS_WRONG || (said.status == SAYS_SHORT ? said.size < said.gone + before(z->at) + ZLIB_HEAD && (!returned || 8 * said.gone + BITS_BEFORE(z) > 8 * said.size) :
		returned ? HEAD_FOLLOWS(z) : no_room > DISTANCE_ROOM))
	gives(STAYS_WRONG)
)
{
	const uint8_t *const in = INPUT(z, part) + z->at;
	const size_t left = z->end - z->at;
	uint64_t bits;
	size_t at = 0;
	unsigned used = z->used;
	uint8_t sizes[ZLIB_LITLEN + ZLIB_DISTANCES + 144];
	int ok = 0, litlen = ZLIB_LITLEN, distant = ZLIB_DISTANCES;
	zlib_says_from(z->at);
	BECAUSE(if (SAID_GOES_ON) {
		word_behind(in, said.bit, 3);
		word_behind(in, said.bit, (int) (HEAD_STORED(said.bit) - said.bit));
	});
	zlib_says_block_here(in);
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
	if (type == 1)
		fixed_sizes(sizes);
	else {
		const size_t place = read_lengths(in, left, used, sizes, &litlen, &distant);
		if (!place)
			goto done;
		at = place / 8;
		used = place % 8;
	}
	ok = take_sizes(z, sizes, litlen, distant);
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
static const uint8_t repeated[17 * 32] __attribute__((aligned(16))) = {
#define V(d, i) (i) % d, (i + 1) % d, (i + 2) % d, (i + 3) % d, (i + 4) % d, (i + 5) % d, (i + 6) % d, (i + 7) % d
#define R(d) V(d, 0), V(d, 8), V(d, 16), V(d, 24)
	[32] = R(1), R(2), R(3), R(4), R(5), R(6), R(7), R(8), R(9), R(10), R(11), R(12), R(13), R(14), R(15), R(16),
#undef R
#undef V
};
static const uint8_t steps[16] = { 0, 16, 16, 15, 16, 15, 12, 14, 16, 9, 10, 11, 12, 13, 14, 15 };

/* Byte copied_j of a match, one of the first n, is the same as the one `distance` before
 * it. That is so for each byte in the end, also where a match repeats itself. */
#define COPIED(from, distance, n) (copied_j < 0 || copied_j >= (int) (n) || (from)[(distance) + copied_j] == (from)[copied_j])
/* Proofs only know of two bytes what a load or a store does. */
#define BYTE_THERE(v, p, at, j) ((j) < (int) (at) || (j) >= (int) (at) + 16 || (v).b[(j) - (int) (at)] == (p)[j])

/* Proof: bytewise */
INLINE vec
load_16(const uint8_t *p, unsigned at)
PROMISE(
	needs(at <= 1 << 16 && object(p, at + 16))
	writes()
	gives(BYTE_THERE(returned, p, at, near_a) && BYTE_THERE(returned, p, at, near_b))
)
{
	return wasm_v128_load(p + at);
}

/* Proof: bytewise */
INLINE void
store_16(uint8_t *p, unsigned at, vec v)
PROMISE(
	needs(at <= 1 << 16 && object(p, at + 16))
	writes(bytes(p + at, 16))
	gives(BYTE_THERE(v, p, at, near_a) && BYTE_THERE(v, p, at, near_b))
)
{
	wasm_v128_store(p + at, v);
}

/* Copy a match of up to 32 bytes. There is no branch, because nothing foretells
 * the distance. Proof: values; bytewise; no-tables */
INLINE void
copy_short(uint8_t *from, unsigned distance)
PROMISE(
	needs(distance >= 1 && distance <= ZLIB_HISTORY && object(from, distance + 32))
	writes(bytes(from + distance, 32), near_a, near_b)
	gives(COPIED(from, distance, 32))
)
{
	const uint8_t *const places = repeated + 32 * (distance < 16 ? distance : 16);
	const int near = distance < 16;
#ifdef CBMC
	/* The first vector has byte j of the match, or the one that the second vector takes for it, */
	const int j = copied_j, known = j >= 0 && j < 32, one = !known ? -1 : j < 16 ? j : near ? j % (int) distance : -1;
	/* and maybe the one that is a distance before that. */
	const int other = known ? j - (int) distance : -1;
	NEAR(one < 0 ? -1 : places[one], other < 0 || other >= 16 ? -1 : places[other]);
#endif
	const vec first = pick(load_16(from, 0), wasm_v128_load(places));
	BECAUSE(NEAR(one, other));
	store_16(from + distance, 0, first);
	BECAUSE(NEAR(!known || j < 16 ? -1 : near ? (int) distance + places[j] : j, other < 16 || !near ? -1 : (int) distance + places[other]));
	const vec second = pick(load_16(from, near ? distance : 16), wasm_v128_load(places + 16));
	BECAUSE(NEAR(known ? j : -1, other));
	store_16(from + distance, 16, second);
}

/* A match behind the first `to` bytes of the buffer. A copy can write up to 63 bytes more than it
 * needs. Only the proofs see the buffer: they need to know what stays in front of the match. */
#define COPIES_TO(out, distance, length, buffer, to) (distance >= 1 && distance <= ZLIB_HISTORY && distance <= to && to <= ZLIB_MOST + ZLIB_OVER && \
	length >= 1 && length <= 258 && object(buffer, to + COPY_ROOM) && points(out, buffer + to))
#define MATCH(buffer, to, distance) (buffer + (to - distance))
/* 64 bytes of a match from number `at` on. Each is a distance behind another
 * one, so no vector overlaps the one that it is a copy of. */
#define COPIED_FROM(from, distance, at, n) (copied_j < (int) (at) || copied_j >= (int) (at) + (n) || (from)[(distance) + copied_j] == (from)[copied_j])
INLINE void
copy_16(uint8_t *out, const uint8_t *in, unsigned more FOR_PROOFS(uint8_t *from) FOR_PROOFS(unsigned distance) FOR_PROOFS(unsigned at))
PROMISE(
	needs(distance >= 16 && distance <= ZLIB_HISTORY && at <= 512 && more <= 16 && object(from, distance + at + more + 16) && points(out, from + distance + at) && points(in, from + at))
	writes(bytes(from + distance + at + more, 16), near_a, near_b)
	gives(COPIED_FROM(from, distance, at + more, 16))
)
{
	BECAUSE(NEAR(copied_j < 0 || copied_j >= 1024 ? -1 : copied_j - (int) at, -1));
	store_16(out, more, load_16(in, more));
}

#define COPIES_PART(n) \
PROMISE( \
	needs(distance >= 16 && distance <= ZLIB_HISTORY && distance <= to && to <= ZLIB_MOST + ZLIB_OVER && at <= 512 - n && object(buffer, to + at + n)) \
	needs(points(out, buffer + (to + at)) && points(in, buffer + (to + at - distance)) && SAME_PLACES(to, distance)) \
	writes(bytes_from(buffer + (to + at)), near_a, near_b) \
	gives(COPIED_FROM(MATCH(buffer, to, distance), distance, at, n) && STAYS_BEFORE(buffer, to + at)) \
)
INLINE void
copy_32(uint8_t *out, const uint8_t *in FOR_PROOFS(uint8_t *buffer) FOR_PROOFS(size_t to) FOR_PROOFS(unsigned distance) FOR_PROOFS(unsigned at))
COPIES_PART(32)
{
	copy_16(out, in, 0 FOR_PROOFS(MATCH(buffer, to, distance)) FOR_PROOFS(distance) FOR_PROOFS(at));
	copy_16(out, in, 16 FOR_PROOFS(MATCH(buffer, to, distance)) FOR_PROOFS(distance) FOR_PROOFS(at));
}

INLINE void
copy_64(uint8_t *out, const uint8_t *in FOR_PROOFS(uint8_t *buffer) FOR_PROOFS(size_t to) FOR_PROOFS(unsigned distance) FOR_PROOFS(unsigned at))
COPIES_PART(64)
{
	copy_32(out, in FOR_PROOFS(buffer) FOR_PROOFS(to) FOR_PROOFS(distance) FOR_PROOFS(at));
	copy_32(out + 32, in + 32 FOR_PROOFS(buffer) FOR_PROOFS(to) FOR_PROOFS(distance) FOR_PROOFS(at + 32));
}

/* Longer matches are copied 64 bytes at a time. */
INLINE void
copy_far(uint8_t *start, const uint8_t *end, unsigned distance FOR_PROOFS(unsigned length) FOR_PROOFS(uint8_t *buffer) FOR_PROOFS(size_t to))
PROMISE(
	needs(COPIES_TO(start, distance, length, buffer, to) && points(end, buffer + to + length) && distance >= 16 && SAME_PLACES(to, distance))
	writes(bytes_from(buffer + to), near_a, near_b)
	gives(COPIED(MATCH(buffer, to, distance), distance, length) && FRONT_STAYS(buffer, to))
)
{
	const uint8_t *in = start - distance;
	uint8_t *out = start;
	_Pragma("clang loop unroll(disable)")
	do
	LOOP(
		writes(bytes_from(buffer + to), in, out, near_a, near_b)
		keeps(together(in, buffer) && together(out, buffer) && moved(in, buffer) + distance == moved(out, buffer))
		keeps(moved(out, buffer) >= to && moved(out, buffer) < to + length && (moved(out, buffer) - to) % 64 == 0)
		keeps(COPIED(MATCH(buffer, to, distance), distance, moved(out, buffer) - to) && FRONT_STAYED(buffer, to))
		lessens(to + length - moved(out, buffer))
	)
	{
		remember(in, buffer);
		remember(out, buffer);
		copy_64(out, in FOR_PROOFS(buffer) FOR_PROOFS(to) FOR_PROOFS(distance) FOR_PROOFS(moved(out, buffer) - to));
		out += 64;
		in += 64;
	} while (out < end);
}

/* The same vector at two places */
#define FROM_PATTERN(buffer, at, step, pattern, place) (place < (at) || place >= (at) + 2 * (step) || \
	(buffer)[place] == (pattern).b[place - (at) - (place < (at) + (step) ? 0 : (step))])
INLINE void
store_twice(uint8_t *out, unsigned step, vec pattern FOR_PROOFS(uint8_t *buffer) FOR_PROOFS(size_t at))
PROMISE(
	needs(at <= ZLIB_MOST + ZLIB_OVER + COPY_ROOM && step >= 9 && step <= 16 && object(buffer, at + 32) && points(out, buffer + at))
	writes(bytes_from(buffer + at), near_a, near_b)
	gives(FROM_PATTERN(buffer, at, step, pattern, same_a) && FROM_PATTERN(buffer, at, step, pattern, same_b) && STAYS_BEFORE(buffer, at))
)
{
	BECAUSE(NEAR(same_a >= at && same_a - at < 32 ? (int) (same_a - at) : -1, same_b >= at && same_b - at < 32 ? (int) (same_b - at) : -1));
	store_16(out, 0, pattern);
	store_16(out, step, pattern);
}

/* In front of each step are the bytes of the pattern in their order, because it goes on by a multiple of the distance. */
#define LAST_ONES(buffer, at, distance, pattern, place) (place >= (at) || (at) - place > (distance) || (buffer)[place] == (pattern).b[(distance) - ((at) - place)])
/* So a byte that is there repeats the one a distance before it. */
#define REPEATS(buffer, at, distance, pattern) (copied_j < 0 || copied_j >= 1024 || \
	(LAST_ONES(buffer, at, distance, pattern, same_b) && (same_a >= (at) || (buffer)[same_a] == (buffer)[same_b])))
/* The bytes in front of a match, again and again. Proof: values */
INLINE vec
near_pattern(const uint8_t *from, unsigned distance)
PROMISE(
	needs(distance >= 1 && distance < 16 && object(from, 16))
	writes()
	gives(every(near_i, 16, returned.b[near_i] == returned.b[near_i % distance] && ((unsigned) near_i >= distance || returned.b[near_i] == from[near_i])))
)
{
	return pick(wasm_v128_load(from), wasm_v128_load(repeated + 32 * distance));
}

/* Matches which overlap themselves within a vector repeat a pattern.
 * Proof: values; bytewise */
INLINE void
copy_near(uint8_t *start, const uint8_t *end, unsigned distance FOR_PROOFS(unsigned length) FOR_PROOFS(uint8_t *buffer) FOR_PROOFS(size_t to))
PROMISE(
	needs(COPIES_TO(start, distance, length, buffer, to) && points(end, buffer + to + length) && distance < 16 && SAME_PLACES(to, distance))
	writes(bytes_from(buffer + to), near_a, near_b)
	gives(COPIED(MATCH(buffer, to, distance), distance, length) && FRONT_STAYS(buffer, to))
)
{
	const vec pattern = near_pattern(start - distance, distance);
	const unsigned step = steps[distance];
	uint8_t *out = start;
	_Pragma("clang loop unroll(disable)")
	do
	LOOP(
		writes(bytes_from(buffer + to), out, near_a, near_b)
		keeps(together(out, buffer) && moved(out, buffer) >= to && moved(out, buffer) < to + length)
		keeps(REPEATS(buffer, moved(out, buffer), distance, pattern))
		keeps(FRONT_STAYED(buffer, to))
		lessens(to + length - moved(out, buffer))
	)
	{
		remember(out, buffer);
		store_twice(out, step, pattern FOR_PROOFS(buffer) FOR_PROOFS(moved(out, buffer)));
	} while ((out += 2 * step) < end);
}

/* Copy a match. This writes up to 63 bytes more. Most have up to 32 bytes. */
INLINE void
copy(uint8_t *out, unsigned distance, unsigned length FOR_PROOFS(uint8_t *buffer) FOR_PROOFS(size_t to))
PROMISE(
	needs(COPIES_TO(out, distance, length, buffer, to))
	writes(bytes_from(buffer + to), near_a, near_b, same_a, same_b)
	gives(COPIED(MATCH(buffer, to, distance), distance, length) && FRONT_STAYS(buffer, to))
)
{
	BECAUSE(same_a = to + (copied_j < 0 || copied_j >= 1024 ? 0 : copied_j); same_b = same_a - distance);
	/* If each of the others found it itself, the compiler would arrange the loop below in a slower way. */
	const uint8_t *const end = out + length;
	if (__builtin_expect(length <= 32, 1))
		copy_short(out - distance, distance);
	else if (distance >= 16)
		copy_far(out, end, distance FOR_PROOFS(length) FOR_PROOFS(buffer) FOR_PROOFS(to));
	else
		copy_near(out, end, distance FOR_PROOFS(length) FOR_PROOFS(buffer) FOR_PROOFS(to));
}

/* Look-ups for the next bits, which are above two others. Proof: choose */
INLINE uint32_t
distance_at(uint32_t bits)
PROMISE(
	needs(DISTANCE_TABLE_RIGHT && choose(any, bits >> SCALE & ((1 << DISTANCE_BITS) - 1)))
	writes()
	gives(DISTANCE_FIRST(returned) && returned == distance_table[bits >> SCALE & ((1 << DISTANCE_BITS) - 1)])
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
	gives(DISTANCE_RIGHT(returned, 20) && returned == distance_more[DISTANCE_INDEX(first, bits)])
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
	gives(LITLEN_RIGHT(returned, 9) && returned == litlen_more[LITLEN_INDEX(first, bits)])
)
{
	return litlen_more[LITLEN_INDEX(first, bits)];
}

/* Find the next symbol without a table, bit by bit. Returns the number of its
 * bits from bit 16, and the symbol. No codeword is like the last symbol.
 * Proof: no-tables */
STEP uint32_t
find_symbol(uint32_t bits, const uint16_t *end, const uint16_t *symbol FOR_PROOFS(const uint32_t *firsts))
PROMISE(
	needs(object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && object(symbol, sizeof(uint16_t) * SORTED) && object(firsts, sizeof(uint32_t) * (MAX_BITS + 1)))
	needs(CODE_RIGHT(firsts, end, SYMBOLS))
	writes(found_k, found_n)
	gives(found_n >= 0 && found_n <= MAX_BITS && FOUND(firsts, end, before(bits), found_k, found_n))
	gives(returned == (found_n ? (uint32_t) found_n << 16 | symbol[found_k & (SORTED - 1)] : SYMBOLS - 1))
)
{
	/* The first codeword with so many bits, as a number */
	unsigned code = 0, first = 0;
	for (int size = 1; size <= MAX_BITS; size++)
	LOOP(
		writes(size, bits, code, first)
		keeps(size >= 1 && size <= MAX_BITS + 1 && bits == entered(bits) >> (size - 1))
		keeps(code < 1u << (size - 1) && code << (MAX_BITS + 1 - size) == REVERSED(LOW(entered(bits), size - 1)))
		keeps(first == (size == 1 ? 0 : BEHIND_ROW(firsts, end, size - 1)) && code >= first)
		lessens(MAX_BITS + 1 - size)
	)
	{
		code = code * 2 + (bits & 1);
		bits >>= 1;
		first *= 2;
		const unsigned count = end[size] - end[size - 1];
		if (code - first < count) {
			BECAUSE(found_n = size; found_k = end[size - 1] + (int) (code - first));
			return (uint32_t) size << 16 | symbol[(end[size - 1] + code - first) & (SORTED - 1)];
		}
		first += count;
	}
	BECAUSE(found_n = 0);
	return SYMBOLS - 1;
}

/* Read a single symbol, near the end of the input. */
STEP int
read_symbol(ZlibReader *z, const uint8_t *part, uint8_t *buffer, size_t *done)
PROMISE(
	needs(READS(z, part) && z->at < ZLIB_MOST && z->at + ZLIB_STEP <= READABLE(z))
	needs(object(done, sizeof(size_t)) && *done <= ZLIB_MOST + ZLIB_OVER && object(buffer, *done + 258 + 63))
	needs(z->state == CODES && CODES_RIGHT)
	needs(said.status == SAYS_WRONG || (SAME_CODES && FOLLOWS_HERE(z) && FOLLOWS_TO(buffer, *done)))
	writes(z->at, z->used, z->state, bytes_from(buffer + *done), *done)
	needs(FRONT_RIGHT)
	writes(SAID_CHANGES, said.from, found_k, found_n, COPY_CHANGES)
	gives(said.status == SAYS_WRONG || (said.status == SAYS_SHORT ? said.size < said.gone + before(z->at) + ZLIB_STEP && (!returned || 8 * said.gone + BITS_BEFORE(z) > 8 * said.size) :
		returned && FOLLOWS_ON(z) && FOLLOWS_TO(buffer, *done)))
	gives(z->used < 8 && BITS_BEFORE(z) >= 8 * before(z->at) + before(z->used) && z->at <= before(z->at) + 7)
	gives(*done >= before(*done) && *done <= before(*done) + 258 && FRONT_STAYS(buffer, *done))
	gives(z->state == CODES ? !returned || *done > before(*done) : z->state == DONE || z->state == BLOCK)
	gives(STAYS_WRONG)
)
{
	uint64_t bits = load64(INPUT(z, part) + z->at) >> z->used;
	unsigned used = z->used;
	zlib_says_from(0);
	zlib_says_symbol_near_end(INPUT(z, part));
	BECAUSE(FIND_COPIED());
	uint8_t *const out = buffer + *done;
#ifdef CBMC
	const uint64_t all = bits;
	int k, n;
#endif
	uint32_t found = find_symbol(bits, litlen_end, litlen_symbol FOR_PROOFS(litlen_firsts));
	BECAUSE(k = found_k; n = found_n);
	const unsigned symbol = found & 0xffff;
	int ok = 1;
	DROP(found >> 16);
	BECAUSE(if (said.status != SAYS_WRONG && (symbol <= LITERALS || symbol >= 286)) zlib_says_careful(INPUT(z, part), all, k, n, 0, 0));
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
		found = find_symbol(bits, distance_end, distance_symbol FOR_PROOFS(distance_firsts));
		BECAUSE(if (said.status != SAYS_WRONG) zlib_says_careful(INPUT(z, part), all, k, n, found_k, found_n));
		DROP(found >> 16);
		const uint32_t far = (found & 0xffff) < DISTANCES ? distances[found & 0xffff] : STOP;
		const unsigned distance = (far >> 13 & 0x7fff) + (bits & ((1u << (far >> 28)) - 1));
		if (far & STOP || distance > *done)
			ok = 0;
		else {
			DROP(far >> 28);
			copy(out, distance, length FOR_PROOFS(buffer) FOR_PROOFS(*done));
			*done += length;
		}
	}
	z->at += used >> 3;
	z->used = used & 7;
	return ok;
}

/* The bits that come next, without the garbage below them */
#define NEXT_BITS(bits) ((bits) >> TOKEN_SCALE)
#undef DROP
#define DROP(n) (STAY_RIGHT(n), SKIP(n))
#define SKIP(n) (bits >>= (n) & 63, have -= (n))
/* What is left after some SKIP() is right, compared with the bits before the first one. */
#define SKIPPED(before_have, before_bits) BECAUSE(drop_bits(input, in, before_have, before_bits, right, (before_have) - have); right -= (before_have) - have)
#define STAY_RIGHT(n) ({ BECAUSE(drop_bits(input, in, have, bits, right, (n) & 63); right -= (n) & 63); })

/* How the loop below ends */
enum { FINE, AT_END, TOO_FAR, RARE_NEXT };

/* The steps for the usual tokens have as few instructions as possible in
 * assembly. The tests with sanitizers and the proofs see what the C code does
 * instead. It reads and writes the same bytes. */
#define EXTRA_OF(entry) ((uint32_t) bits >> ((entry) >> 32 & 31) & (uint32_t) (entry) >> 16)
#define STARTS_TOO_EARLY(entry) (checked && !(entry & WORDS) & ((entry >> 48) + EXTRA_OF(entry) > (size_t) (out - buffer)))
#if __has_feature(address_sanitizer)
/* The token at an offset in the table. Proof: choose */
INLINE uint64_t
token_at(uint32_t at)
PROMISE(
	needs(TOKENS_RIGHT && at >> TOKEN_SCALE < 1 << TOKEN_BITS && choose(any, at >> TOKEN_SCALE))
	writes()
	gives(TOKEN_RIGHT(returned) && returned == tokens[at >> TOKEN_SCALE])
)
{
	return tokens[at >> TOKEN_SCALE];
}
/* The offset for the next bits */
#define TOKEN_PLACE(bits) ((uint32_t) (bits) & ((1 << TOKEN_BITS) - 1) << TOKEN_SCALE)

/* Write the bytes of a token behind `from`: those at this offset in the table,
 * or those `back` before them. */
INLINE void
put_token(uint8_t *from, unsigned back, uint32_t at)
PROMISE(
	needs(back <= ZLIB_HISTORY && object(from, back + TOKEN_BYTES) && at >> TOKEN_SCALE < 1 << TOKEN_BITS && at % (1 << TOKEN_SCALE) == 0)
	writes(bytes(from + back, TOKEN_BYTES), near_a, near_b)
	gives(back ? COPIED(from, back, back < TOKEN_BYTES ? back : TOKEN_BYTES) : copied_j < 0 || copied_j >= 2 || from[copied_j] == (tokens[at >> TOKEN_SCALE] >> (48 + 8 * copied_j) & 255))
)
{
	BECAUSE(NEAR(copied_j < 0 || copied_j >= TOKEN_BYTES ? -1 : back ? copied_j : (int) at + 6 + copied_j, -1));
	const vec v = back ? load_16(from, 0) : load_16((const uint8_t *) tokens, at + 6);
	BECAUSE(NEAR(copied_j, -1));
	store_16(from + back, 0, v);
}

/* The same for the token of these bits, which isn't a rare one. Returns 0 if
 * its match starts in front of the buffer. */
INLINE int
use_token(uint64_t entry, uint64_t bits, uint32_t at, uint8_t *buffer, uint8_t *out, int checked
	FOR_SAYS(const uint8_t *input) FOR_PROOFS(size_t in) FOR_PROOFS(uint64_t have) FOR_PROOFS(size_t to))
PROMISE(
	needs(to <= ZLIB_MOST + ZLIB_OVER && object(buffer, to + TOKEN_BYTES) && points(out, buffer + to))
	needs(in >= 1 && in < READABLE_MOST && object(input, NEXT_BIT(in, have) / 8 + 11) && (have & 63) >= TOKEN_SCALE + 26 && right >= 26 && BITS_RIGHT(input, in, have, bits, right))
	needs(TOKENS_RIGHT && at == LOW(bits >> TOKEN_SCALE, TOKEN_BITS) << TOKEN_SCALE && entry == tokens[at >> TOKEN_SCALE] && TOKEN_RIGHT(entry) && !(entry & RARE))
	needs(checked || to >= reach)
	needs(FOLLOWS_CODES)
	needs(FOLLOWS(in, have, buffer, to) && (said.status == SAYS_WRONG || (SAID_NEAR(said.bit) && SAID_NEAR(said.bit + 15) && SAID_HAS(said.bit, 64))))
	writes(bytes_from(buffer + to), SAID_CHANGES, FOUND_TOKEN, copied_j, near_a, near_b)
	gives(returned ? FOLLOWS(in, have - (entry & 63), buffer, to + TOKEN_LENGTH(entry)) : said.status == SAYS_WRONG)
	gives(STAYS_WRONG)
)
{
	zlib_says_token_here(input, entry, bits >> TOKEN_SCALE);
	if (STARTS_TOO_EARLY(entry))
		return 0;
	const unsigned back = entry & WORDS ? 0 : (unsigned) (entry >> 48) + EXTRA_OF(entry);
	put_token(out - back, back, at);
	return 1;
}

/* Add bytes above the bits which are left. All 61 bits are right then, but
 * those of incomplete bytes are not counted. */
INLINE void
load_more(const uint8_t *input, size_t *next, uint64_t *bits, uint64_t *have)
PROMISE(
	needs(object(next, sizeof(*next)) && object(bits, sizeof(*bits)) && object(have, sizeof(*have)))
	needs(*next >= 1 && *next < READABLE_MOST && (*have & 63) >= TOKEN_SCALE + 1 && object(input, *next + 8))
	writes(*next, *bits, *have)
	gives(*next >= before(*next) && *next <= before(*next) + 7 && (*have & 63) == ((before(*have) & 63) | 56) && NEXT_BIT(*next, *have) == NEXT_BIT(before(*next), before(*have)))
	gives(!BITS_RIGHT(input, before(*next), before(*have), before(*bits), right) || BITS_RIGHT(input, *next, *have, *bits, ALL_RIGHT))
)
{
	*bits |= load64(input + *next) << (*have & 63);
	*next += ((*have & 63) ^ 63) >> 3;
	*have |= 56;
}

/* Where the input starts as a number for `in` */
#define START(input) 0
#define FILL() ({ load_more(input, &in, &bits, &have); BECAUSE(right = ALL_RIGHT); })
/* Use the next token, which is at this offset in the table and isn't a rare one. Returns how many bytes it gives, or 0 if its
 * match starts in front of the buffer. Proof: closed-tables; closed-input */
INLINE int
one_token(uint64_t entry, uint32_t at, uint64_t *next, uint64_t *left, uint8_t *buffer, uint8_t *out, int checked
	FOR_SAYS(const uint8_t *input) FOR_PROOFS(size_t in) FOR_PROOFS(size_t to))
PROMISE(
	needs(object(next, sizeof(*next)) && object(left, sizeof(*left)))
	needs(to <= ZLIB_MOST + ZLIB_OVER && object(buffer, to + TOKEN_BYTES) && points(out, buffer + to))
	needs(in >= 1 && in < READABLE_MOST && object(input, NEXT_BIT(in, *left) / 8 + 12) && (*left & 63) >= TOKEN_SCALE + 26 && right >= 26 && BITS_RIGHT(input, in, *left, *next, right))
	needs(TOKENS_RIGHT && (checked || to >= reach) && FOLLOWS_CODES)
	needs(at == TOKEN_PLACE(*next) && entry == LITLEN_LINK_AT(NEXT_BITS(*next)) && TOKEN_RIGHT(entry) && !(entry & RARE))
	needs(FOLLOWS(in, *left, buffer, to) && (said.status == SAYS_WRONG || (SAID_NEAR(said.bit) && SAID_NEAR(said.bit + 15) && SAID_HAS(said.bit, 64))))
	writes(*next, *left, bytes_from(buffer + to), right, SAID_CHANGES, FOUND_TOKEN, copied_j, near_a, near_b)
	gives(returned >= 0 && returned <= TOKEN_BYTES && right <= before(right) && *left <= before(*left) && before(right) - right == before(*left) - *left && before(right) - right <= 24)
	gives(returned ? FOLLOWS(in, *left, buffer, to + returned) && BITS_RIGHT(input, in, *left, *next, right) : said.status == SAYS_WRONG)
	gives(STAYS_WRONG)
)
{
	uint64_t bits = *next, have = *left;
	if (!use_token(entry, bits, at, buffer, out, checked FOR_SAYS(input) FOR_PROOFS(in) FOR_PROOFS(have) FOR_PROOFS(to)))
		return 0;
	DROP(entry & 63);
	*next = bits;
	*left = have;
	return entry >> 8 & 31;
}
/* Use the next two tokens, and load more bits between the first look-up and that. Returns how
 * many bytes they give. `how` isn't FINE if it had to stop in front of a rare token, or one whose
 * match starts too early. Proof: closed-tables; closed-input */
INLINE int
two_tokens(const uint8_t *input, uint64_t *token, size_t *at, uint64_t *next, uint64_t *left, uint8_t *buffer, uint8_t *out, int checked, int *how
	FOR_PROOFS(size_t to))
PROMISE(
	needs(object(token, sizeof(*token)) && object(at, sizeof(*at)) && object(next, sizeof(*next)) && object(left, sizeof(*left)) && object(how, sizeof(*how)))
	needs(to <= ZLIB_MOST + ZLIB_OVER - TOKEN_BYTES && object(buffer, to + 2 * TOKEN_BYTES) && points(out, buffer + to))
	needs(*at >= 1 && *at < READABLE_MOST - 7 && object(input, NEXT_BIT(*at, *left) / 8 + 16) && (*left & 63) >= TOKEN_SCALE + 5 && right >= ENOUGH_RIGHT && BITS_RIGHT(input, *at, *left, *next, right))
	needs(TOKENS_RIGHT && (checked || to >= reach) && FOLLOWS_CODES)
	needs(FOLLOWS(*at, *left, buffer, to) && (said.status == SAYS_WRONG || (SAID_NEAR(said.bit) && SAID_NEAR(said.bit + 39) && SAID_HAS(said.bit, 88))))
	writes(*token, *at, *next, *left, *how, bytes_from(buffer + to), right, SAID_CHANGES, FOUND_TOKEN, copied_j, near_a, near_b)
	gives(returned >= 0 && (*how == FINE ? returned >= 2 && returned <= 2 * TOKEN_BYTES : returned <= TOKEN_BYTES && (*how == TOO_FAR || *how == RARE_NEXT)))
	gives(*at >= before(*at) && *at <= before(*at) + 7 && (*left & 63) >= TOKEN_SCALE + 5)
	gives(NEXT_BIT(*at, *left) >= NEXT_BIT(before(*at), before(*left)) && NEXT_BIT(*at, *left) <= NEXT_BIT(before(*at), before(*left)) + (*how == RARE_NEXT ? 24 : 48))
	gives(*how == TOO_FAR ? said.status == SAYS_WRONG : right >= ENOUGH_RIGHT && FOLLOWS(*at, *left, buffer, to + returned) && BITS_RIGHT(input, *at, *left, *next, right))
	gives(*how != RARE_NEXT || (*token & RARE && TOKEN_RIGHT(*token) && *token == LITLEN_LINK_AT(NEXT_BITS(*next))))
	gives(STAYS_WRONG)
)
{
	uint32_t place = TOKEN_PLACE(*next);
	*how = RARE_NEXT;
	*token = token_at(place);
	if (*token & RARE)
		return 0;
	load_more(input, at, next, left);
	BECAUSE(right = ALL_RIGHT);
	const int first = one_token(*token, place, next, left, buffer, out, checked FOR_SAYS(input) FOR_PROOFS(*at) FOR_PROOFS(to));
	if (first) {
		place = TOKEN_PLACE(*next);
		*token = token_at(place);
		if (*token & RARE)
			return first;
		const int second = one_token(*token, place, next, left, buffer, out + first, checked FOR_SAYS(input) FOR_PROOFS(*at) FOR_PROOFS(to + first));
		if (second) {
			*how = FINE;
			return first + second;
		}
	}
	*how = TOO_FAR;
	return first;
}
#define TWO_TOKENS() { \
	out += two_tokens(input, &entry, &in, &bits, &have, buffer, out, checked, &how FOR_PROOFS(out - buffer)); \
	if (how == TOO_FAR) \
		break; \
	if (how == RARE_NEXT) { \
		how = FINE; \
		goto rare; \
	} \
}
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
#define USE_TOKEN() \
	zlib_says_token_here(input, entry, bits >> TOKEN_SCALE); \
	if (STARTS_TOO_EARLY(entry)) { \
		how = TOO_FAR; \
		break; \
	} \
	PUT_TOKEN()
#define TOKEN(BETWEEN) { \
	uint32_t at; \
	LOOK_AT_TOKEN(); \
	if (__builtin_expect((uint32_t) entry & RARE, 0)) \
		goto rare; \
	BETWEEN; \
	USE_TOKEN(); \
}
#define TWO_TOKENS() { \
	TOKEN(FILL()); \
	TOKEN(); \
}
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

/* The length that starts with a long codeword. `symbol` is its entry in the second table, and the
 * bits of the first one are gone. */
INLINE unsigned
long_length(uint32_t symbol, uint64_t bits FOR_PROOFS(uint64_t all))
PROMISE(
	needs(bits == all >> TOKEN_BITS && IS_LONG(NEXT_BITS(all)) && symbol == LITLEN_MORE_AT(LOW(NEXT_BITS(all), MAX_BITS)) && LITLEN_RIGHT(symbol, 9) && !(symbol & (LITERAL | STOP)))
	writes()
	gives(returned == NEXT_LENGTH(NEXT_BITS(all)) && returned >= 3 && returned <= 258)
)
{
	return (symbol >> 18) + ((uint32_t) (bits >> (TOKEN_SCALE - SCALE)) >> (symbol >> 8 & 31) & (symbol >> 13 & 31));
}

/* The distance that comes next, and how many bits it still has: those of the first table are gone
 * if it has an entry in the second one. Returns 0 if there is none. */
INLINE int
next_distance(uint64_t *next, uint64_t *left, unsigned *distance, unsigned *n)
PROMISE(
	needs(object(next, sizeof(*next)) && object(left, sizeof(*left)) && object(distance, sizeof(*distance)) && object(n, sizeof(*n)) && DISTANCE_TABLE_RIGHT)
	writes(*next, *left, *distance, *n)
	gives(FAR_LAST(NEXT_BITS(before(*next))) & STOP ? returned == 0 : returned == 1 && *distance == NEXT_FAR(NEXT_BITS(before(*next))) && *distance >= 1 && *distance <= reach)
	gives(!returned || (*n <= 21 && *n + FAR_FIRST(NEXT_BITS(before(*next))) == FAR_BITS(NEXT_BITS(before(*next))) && FAR_BITS(NEXT_BITS(before(*next))) <= 28))
	gives(!returned || (*next == before(*next) >> FAR_FIRST(NEXT_BITS(before(*next))) && *left == before(*left) - FAR_FIRST(NEXT_BITS(before(*next)))))
)
{
	uint64_t bits = *next, have = *left;
	uint32_t symbol = distance_at(bits >> (TOKEN_SCALE - SCALE));
	if (__builtin_expect(symbol & (SECOND | STOP), 0)) {
		if (symbol & SECOND) {
			bits >>= DISTANCE_BITS;
			have -= DISTANCE_BITS;
			symbol = more_distance(symbol, bits >> (TOKEN_SCALE - SCALE));
		}
		if (symbol & STOP)
			return 0;
	}
	*distance = (symbol >> 13 & 0x7fff) + ((uint32_t) (bits >> (TOKEN_SCALE - SCALE)) >> (symbol >> 8 & 31) & ((1u << (symbol >> 28)) - 1));
	*n = symbol & 63;
	*next = bits;
	*left = have;
	return 1;
}

#ifdef CBMC
/* Bits that go away in two steps, instead of all at once */
static void
two_steps(uint64_t bits, unsigned first, unsigned n)
PROMISE(
	needs(first < 32 && n < 32)
	writes()
	gives(bits >> first >> n == bits >> (first + n) && NEXT_BITS(bits >> first >> n) == NEXT_BITS(bits) >> (first + n))
)
{
}
#endif

#ifdef RARE_KIND
/* Another symbol, or a length with an entry in the first or second table, and a distance with one in either of them */
#define FOR_RARE(w) (RARE_KIND == (IS_LONG(w) ? (LITLEN_MORE_AT(LOW(w, MAX_BITS)) & (LITERAL | STOP) ? 0 : FAR_KIND(w, 3)) : LITLEN_LINK_AT(w) >> 48 ? FAR_KIND(w, 1) : 0))
#define FAR_KIND(w, first) (first + (FAR_IS_LONG((w) >> (LENGTH_BITS(w) & 63)) != 0))
#else
#define FOR_RARE(w) 1
#endif
/* Decode a symbol that has no token of its own, and the distance behind a
 * length. Returns 0 if there is nothing more, and the loop ends like `how`:
 * at the end of a block, `token` has the bits of its codeword. If there is no
 * codeword, read_symbol() finds that again. Proof: cases RARE_KIND:5 */
INLINE int
read_rare(uint64_t *token, uint64_t *next, uint64_t *left, uint8_t *buffer, uint8_t **place, int checked, int *how
	FOR_SAYS(const uint8_t *input) FOR_PROOFS(size_t in) FOR_PROOFS(size_t to))
PROMISE(
	needs(object(token, sizeof(*token)) && object(next, sizeof(*next)) && object(left, sizeof(*left)) && object(how, sizeof(*how)))
	needs(to <= ZLIB_MOST + ZLIB_OVER && object(buffer, to + 258 + 63) && object(place, sizeof(*place)) && points(*place, buffer + to))
	needs(in >= 1 && in < READABLE_MOST && (*left & 63) >= 56 && object(input, NEXT_BIT(in, *left) / 8 + 16) && right == ALL_RIGHT && BITS_RIGHT(input, in, *left, *next, right))
	needs(TOKENS_RIGHT && DISTANCE_TABLE_RIGHT && *token == LITLEN_LINK_AT(*next >> TOKEN_SCALE) && TOKEN_RIGHT(*token) && *token & RARE)
	needs(FOR_RARE(*next >> TOKEN_SCALE))
	needs(checked || to >= reach)
	needs(FOLLOWS_CODES)
	needs(FOLLOWS(in, *left, buffer, to) && (said.status == SAYS_WRONG || (SAID_NEAR(said.bit) && SAID_HAS(said.bit, 48))))
	writes(pointer(*place), *token, *next, *left, *how, bytes_from(buffer + to), right, SAID_CHANGES, COPY_CHANGES, front_a, front_b)
	gives(*how == FINE || (!returned && (*how == AT_END || *how == TOO_FAR)))
	gives(returned ? together(*place, buffer) && moved(*place, buffer) > to && moved(*place, buffer) <= to + 258 : *place == before(*place))
	gives(returned ? right >= ENOUGH_RIGHT && (*left & 63) >= TOKEN_SCALE + 5 && (*left & 63) <= (before(*left) & 63) : *left == before(*left) && *next == before(*next))
	gives(*how == TOO_FAR || BITS_RIGHT(input, in, *left, *next, right))
	gives(*how == TOO_FAR ? said.status == SAYS_WRONG : FOLLOWS(in, *left, buffer, returned ? moved(*place, buffer) : to))
	gives(*how != AT_END || (right == ALL_RIGHT && IS_END(*next >> TOKEN_SCALE) && (*token & 63) == LENGTH_BITS(*next >> TOKEN_SCALE) && (*token & 63) <= 20))
	gives(STAYS_WRONG)
)
{
	const uint64_t entry = *token;
	uint64_t bits = *next, have = *left;
	uint8_t *out = *place;
	unsigned length = (entry >> 48) + EXTRA_OF(entry), distance, used;
	remember(out, buffer);
	BECAUSE(FIND_FRONT());
	*how = FINE;
	if (__builtin_expect(!(entry >> 48), 0)) {
		if ((entry & KINDS) != LONG) {
			*how = entry & END ? AT_END : FINE;
			return 0;
		}
		const uint32_t symbol = more_litlen(entry, bits >> (TOKEN_SCALE - SCALE + TOKEN_BITS));
		if (symbol & STOP) {
			*how = symbol >> 8 ? AT_END : FINE;
			*token = TOKEN_BITS + (symbol & 63);
			return 0;
		}
		SKIP(TOKEN_BITS);
		if ((int32_t) symbol < 0) {
			zlib_says_symbol_here(input, *next >> TOKEN_SCALE);
			*out++ = symbol >> 8;
			*place = out;
			SKIP(symbol & 63);
			BECAUSE(two_steps(*next, TOKEN_BITS, symbol & 63));
			SKIPPED(*left, *next);
			*next = bits;
			*left = have;
			return 1;
		}
		length = long_length(symbol, bits FOR_PROOFS(*next));
		BECAUSE(two_steps(*next, TOKEN_BITS, symbol & 63));
		SKIP(symbol & 63);
	} else {
		BECAUSE(two_steps(*next, 0, entry & 63));
		SKIP(entry & 63);
	}
	zlib_says_match_here(input, *next >> TOKEN_SCALE);
	only_proof(const uint64_t earlier = bits; const unsigned first = *left - have;)
	if (!next_distance(&bits, &have, &distance, &used) || (checked && distance > (size_t) (out - buffer))) {
		*how = TOO_FAR;
		return 0;
	}
	BECAUSE(two_steps(earlier, *left - have - first, used); two_steps(*next, first, *left - have - first + used));
	SKIP(used);
	SKIPPED(*left, *next);
	copy(out, distance, length FOR_PROOFS(buffer) FOR_PROOFS(to));
	*next = bits;
	*left = have;
	*place = out + length;
	return 1;
}

/* The rest of a byte, above three bits of garbage */
INLINE uint64_t
first_bits(const uint8_t *input, size_t at, unsigned used)
PROMISE(
	needs(at < READABLE_MOST - 1 && used < 8 && object(input, at + 10))
	writes()
	gives(BITS_RIGHT(input, at + 1, TOKEN_SCALE + 8 - used, returned, 8 - used))
)
{
	return (uint64_t) (input[at] >> used) << TOKEN_SCALE;
}

/* The next bit is the first one that is left in front of byte `in`. */
INLINE void
set_place(ZlibReader *z, size_t in, uint64_t have)
PROMISE(
	needs(object(z, sizeof(*z)) && (have & 63) >= TOKEN_SCALE && in < READABLE_MOST && 8 * in + TOKEN_SCALE >= (have & 63))
	writes(z->at, z->used)
	gives(z->used < 8 && z->at <= in && BITS_BEFORE(z) == NEXT_BIT(in, have))
)
{
	const unsigned left = (have & 63) - TOKEN_SCALE;
	z->at = in - (left + 7) / 8;
	z->used = -left & 7;
}

#define READS_TOKENS(...) \
PROMISE( \
	needs(READS(z, part) && WRITES_TO(buffer, done, stop) && BEFORE(z, limit)) \
	needs(z->state == CODES && TOKENS_RIGHT) \
	needs(DISTANCE_TABLE_RIGHT __VA_ARGS__) \
	needs(said.status == SAYS_WRONG || (CODES_RIGHT && SAME_CODES && FOLLOWS_HERE(z) && SAID_ENOUGH(limit) && FOLLOWS_TO(buffer, *done))) \
	writes(z->at, z->used, z->state, *done, bytes_from(buffer + *done), SAID_CHANGES, FOUND_TOKEN, said.from, COPY_CHANGES, front_a, front_b, right) \
	gives(STAYS_WRONG && (said.status == SAYS_WRONG || (returned && FOLLOWS_ON(z) && FOLLOWS_TO(buffer, *done)))) \
	gives(z->used < 8 && BITS_BEFORE(z) >= 8 * before(z->at) + before(z->used) && z->at <= limit + ZLIB_STEP - 4) \
	gives(*done >= before(*done) && *done <= stop + ZLIB_OVER) \
	gives(z->state == CODES || z->state == DONE || z->state == BLOCK) \
)

/* Decode until the output reaches stop, the input is close to the limit, or the
 * block ends. A step reads ZLIB_STEP bytes at most. Returns 0 if a match starts too early. If
 * none can start before the output does, they don't need to be checked. A
 * call for the rare tokens would slow down the others: their variables had to
 * be in memory. And so does each further variable in the loop.
 * Proof: closed-tables; closed-input; parts 3 */
INLINE int
read_with(ZlibReader *z, const uint8_t *part, size_t limit, uint8_t *buffer, size_t *done, size_t stop, const int checked)
READS_TOKENS(&& (checked || *done >= reach))
{
	const uint8_t *const input = INPUT(z, part);
	const size_t begin = START(input), last = begin + limit;
	uint8_t *out = buffer + *done;
	const uint8_t *const end = buffer + stop;
	int how = FINE;
	size_t in = begin + z->at + 1;
	/* Three bits of garbage, and then the next ones. The last six bits of
	 * `have` count both. Those above hold garbage. */
	uint64_t bits = first_bits(input, z->at, z->used), have = TOKEN_SCALE + 8 - z->used, entry = 0;
	BECAUSE(right = 8 - z->used);
	zlib_says_from(0);
	FILL();
	while (out < end && in < last)
	LOOP(
		writes(in, out, bits, have, entry, how, bytes_from(buffer + *done), right, COPY_CHANGES, front_a, front_b, SAID_CHANGES, FOUND_TOKEN)
		keeps(in > begin + z->at && in <= begin + limit + 20 && how == FINE)
		keeps(together(out, buffer) && moved(out, buffer) >= *done && moved(out, buffer) <= stop + ZLIB_OVER)
		keeps((have & 63) >= 8 && 8 * (in - begin) + TOKEN_SCALE >= BITS_BEFORE(z) + (have & 63))
		keeps(NEXT_BIT(in, have) <= 8 * limit + 107 && BITS_RIGHT(input, in, have, bits, right) && right >= ENOUGH_RIGHT)
		keeps(STAYED_WRONG && FOLLOWS(in, have, buffer, moved(out, buffer)))
		lessens(stop + ZLIB_OVER + 1 - moved(out, buffer))
	)
	{
		remember(out, buffer);
		/* A token has at most 24 bits, and a rare one 48. So there are
		 * always enough of them for the next look-up. Before the last
		 * one, up to 107 come behind the limit. The processor
		 * adds others while it waits for that. */
		TWO_TOKENS();
		TWO_TOKENS();
		continue;
	rare:
		FILL();
		if (!read_rare(&entry, &bits, &have, buffer, &out, checked, &how
			FOR_SAYS(input) FOR_PROOFS(in) FOR_PROOFS(moved(out, buffer))))
			break;
	}
	remember(out, buffer);
	/* What comes behind the stop has to wait, like the end of the block. */
	const int over = how == AT_END && out < end;
	if (over) {
		zlib_says_end_here(input, in, have, bits);
		DROP(entry & 63);
	}
	set_place(z, in - begin, have);
	if (over)
		z->state = z->last ? DONE : BLOCK;
	*done = out - buffer;
	return how != TOO_FAR;
}
#undef DROP
#undef STAY_RIGHT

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
	needs(said.status == SAYS_WRONG || (SAME_CODES && FOLLOWS_HERE(z) && SAID_ENOUGH(limit) && FOLLOWS_TO(buffer, *done)))
	writes(z->at, z->used, z->state, *done, bytes_from(buffer + *done))
	writes(SAID_CHANGES, FOUND_TOKEN, said.from, found_k, found_n, COPY_CHANGES, front_a, front_b, right)
	gives(said.status == SAYS_WRONG || (returned && FOLLOWS_ON(z) && FOLLOWS_TO(buffer, *done)))
	gives(z->used < 8 && BITS_BEFORE(z) >= 8 * before(z->at) + before(z->used) && z->at <= limit + ZLIB_STEP - 4)
	gives(*done >= before(*done) && *done <= stop + ZLIB_OVER)
	gives(z->state == CODES ? !returned || *done > before(*done) || z->at > before(z->at) : z->state == DONE || z->state == BLOCK)
	gives(STAYS_WRONG)
)
{
	const size_t start = *done;
	const int ok = start >= reach ? read_tokens(z, part, limit, buffer, done, stop) :
		read_first_tokens(z, part, limit, buffer, done, stop < reach ? stop : reach);
	BECAUSE(FIND_FRONT());
	return ok && (z->state != CODES || *done > start || z->at >= limit || read_symbol(z, part, buffer, done));
}

/* ---- The stream ---- */

/* Go on with a part of the input, or with its start behind what is left of the
 * last one. */
static void
next_part(ZlibReader *z, const uint8_t *part, size_t size)
PROMISE(
	needs(ZLIB_READER(z) && z->waits && size <= ZLIB_MOST && object(part, size))
	needs((said.status == SAYS_WRONG || said.size < ZLIB_LONGEST) && FOLLOWED(z, part))
	writes(z->at, z->end, z->place, whole(z->kept), z->seam, z->size, z->waits, said)
	gives(ZLIB_STATE(z) && !z->waits && z->size == size)
	gives(said.to == before(said.to) && said.copied == before(said.copied) && said.source == before(said.source))
	gives(FOLLOWED(z, part))
	gives(said.size == before(said.size) + size)
	gives(STAYS_WRONG)
)
{
	const size_t left = z->end, n = size < ZLIB_KEPT - left ? size : ZLIB_KEPT - left;
	zlib_says_part(part, size);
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

/* Keep n bytes of a part, or of those that are there already. */
static void
keep_from_part(uint8_t *kept, const uint8_t *from, size_t n)
PROMISE(
	needs(n < ZLIB_HEAD && object(kept, ZLIB_KEPT + ZLIB_STEP) && object(from, n))
	writes(whole(kept))
	gives(kept_j >= n || kept[kept_j] == from[kept_j])
)
{
	memcpy(kept, from, n);
}

static void
keep_from(uint8_t *kept, size_t at, size_t n)
PROMISE(
	needs(n < ZLIB_HEAD && at <= ZLIB_KEPT && n <= ZLIB_KEPT - at && object(kept, ZLIB_KEPT + ZLIB_STEP))
	writes(whole(kept))
	gives(kept_j >= n || kept[kept_j] == before(kept[kept_j < n ? at + kept_j : 0]))
)
{
	WIDE_LOOP
	for (size_t k = 0; k < n; k++)
	LOOP(
		writes(k, whole(kept))
		keeps(k <= n && (kept_j >= n || (kept_j < k ? kept[kept_j] : kept[at + kept_j]) == entered(kept[kept_j < n ? at + kept_j : 0])))
		lessens(n - k)
	)
		kept[k] = kept[at + k];
}

/* Continue in the kept bytes, with zeros behind them. Proof: closed-tables; cases FROM_PART */
#ifdef FROM_PART
#define FOR_REST(z) (((z)->place == ZLIB_IN_PART) == FROM_PART)
#else
#define FOR_REST(z) 1
#endif
static void
keep_rest(ZlibReader *z, const uint8_t *part)
PROMISE(
	needs(ZLIB_READER(z) && object(part, z->size) && FOR_REST(z) && z->place != ZLIB_START_KEPT && z->end - z->at < ZLIB_HEAD)
	needs(FOLLOWED(z, part))
	writes(z->at, z->end, z->place, whole(z->kept), said.gone, kept_j)
	gives(z->at == 0 && z->end == before(z->end) - before(z->at) && z->place == ZLIB_ALL_KEPT)
	gives(FOLLOWED(z, part))
)
{
	const size_t n = z->end - z->at;
	zlib_says_gone(z->at);
	BECAUSE(kept_j = any_byte < 0 || (uint64_t) any_byte < said.gone || (uint64_t) any_byte - said.gone >= n ? n : (size_t) ((uint64_t) any_byte - said.gone));
	if (z->place == ZLIB_IN_PART)
		keep_from_part(z->kept, part + z->at, n);
	else
		keep_from(z->kept, z->at, n);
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

#ifdef IN_CODES
#define FOR_CAREFUL(z) (((z)->state == CODES) == IN_CODES)
#else
#define FOR_CAREFUL(z) 1
#endif
/* Read the head of a block or one symbol, where the input can end within them.
 * Then this has to start again with more input. Proof: closed-tables; cases IN_CODES */
static int
read_carefully(ZlibReader *z, const uint8_t *part, uint8_t *buffer, size_t *done)
PROMISE(
	needs(STREAM(z, part) && ZLIB_TABLES_RIGHT)
	needs(FOR_CAREFUL(z) && (z->state == BLOCK || (z->state == CODES && z->place != ZLIB_START_KEPT && z->end - z->at < ZLIB_STEP)))
	needs(object(done, sizeof(size_t)) && *done <= ZLIB_MOST + ZLIB_OVER && object(buffer, *done + (z->state == CODES ? 258 + 63 : 63)))
	needs(FOLLOWED(z, part) && FOLLOWED_TO(buffer, *done))
	writes(pointer(owner), bytes_from(buffer + *done), *done, ZLIB_CHANGES(z))
	writes(ZLIB_TABLES, SAID_ALL)
	gives((returned == ZLIB_ERROR || (FOLLOWED(z, part) && FOLLOWED_TO(buffer, *done))) && (returned == GOES_ON || ENDS_LIKE(returned, 0)))
	gives(ZLIB_TABLES_RIGHT)
	gives(ZLIB_STATE(z) && !z->waits && z->size == before(z->size) && *done >= before(*done) && *done <= before(*done) + 258)
	gives(before(z->state) == CODES || *done == before(*done))
	gives(returned == GOES_ON ? OWNED(z) && CLOSER(z, done) : returned == ZLIB_ERROR || (returned == ZLIB_MORE && z->place != ZLIB_START_KEPT && z->end - z->at < ZLIB_HEAD))
	gives(STAYS_WRONG && SAME_DATA)
)
{
	if (z->place != ZLIB_START_KEPT && z->end - z->at < ZLIB_HEAD)
		keep_rest(z, part);
	const size_t at = z->at, have = z->end - at, start = *done;
	const unsigned used = z->used;
	const int state = z->state;
	zlib_says_try();
	BECAUSE(FIND_FRONT());
	const int ok = state == BLOCK ? read_head(z, part) : read_symbol(z, part, buffer, done);
	if (z->at + (z->used > 0) <= z->end && (ok || have >= (state == BLOCK ? ZLIB_HEAD : ZLIB_STEP)))
		return ok ? GOES_ON : ZLIB_ERROR;
	zlib_says_back();
	z->at = at;
	z->used = used;
	z->state = state;
	*done = start;
	return ZLIB_MORE;
}

/* Copy bytes of a block that isn't compressed. */
static int
read_stored(ZlibReader *z, const uint8_t *part, uint8_t *buffer, size_t *done, size_t stop)
PROMISE(
	needs(STREAM(z, part) && z->state == STORED && z->used == 0)
	needs(object(done, sizeof(size_t)) && stop <= ZLIB_MOST && *done < stop && object(buffer, stop + ZLIB_SLACK))
	needs(FOLLOWED(z, part) && FOLLOWED_TO(buffer, *done))
	writes(z->at, z->stored, z->state, *done, bytes_from(buffer + *done), said, said_before)
	gives(ZLIB_STATE(z) && *done >= before(*done) && *done <= stop && (z->state == STORED || z->state == DONE || z->state == BLOCK))
	gives(returned == GOES_ON ? CLOSER(z, done) : returned == ZLIB_MORE && z->place != ZLIB_START_KEPT && z->at == z->end && *done == before(*done))
	gives((returned == ZLIB_ERROR || (FOLLOWED(z, part) && FOLLOWED_TO(buffer, *done))) && (returned == GOES_ON || ENDS_LIKE(returned, 0)))
	gives(STAYS_WRONG && SAME_DATA)
)
{
	const uint8_t *const in = INPUT(z, part) + z->at;
	const size_t have = z->end - z->at;
	size_t n = z->stored < have ? z->stored : have;
	if (n > stop - *done)
		n = stop - *done;
	zlib_says_from(z->at);
	zlib_says_try();
	zlib_says_stored_here(in, n);
	memcpy(buffer + *done, in, n);
	z->at += n;
	*done += n;
	z->stored -= n;
	if (!z->stored)
		z->state = z->last ? DONE : BLOCK;
	else if (!n) {
		zlib_says_nothing_here(in);
		zlib_says_back();
		return ZLIB_MORE;
	}
	return GOES_ON;
}

#ifdef STATE_KIND
#define FOR_STATE(z) (STATE_KIND == ((z)->state == CODES ? 2 : (z)->state == BLOCK))
#else
#define FOR_STATE(z) 1
#endif
/* The next step. Proof: closed-tables; cases STATE_KIND:3 */
static int
go_on(ZlibReader *z, const uint8_t *part, uint8_t *buffer, size_t *done, size_t stop)
PROMISE(
	needs(STREAM(z, part) && ZLIB_TABLES_RIGHT)
	needs(FOR_STATE(z))
	needs(object(done, sizeof(size_t)) && stop <= ZLIB_MOST && *done <= stop + ZLIB_OVER && object(buffer, stop + ZLIB_SLACK))
	needs(FOLLOWED(z, part) && FOLLOWED_TO(buffer, *done))
	writes(pointer(owner), bytes_from(buffer + *done), *done, ZLIB_CHANGES(z))
	writes(ZLIB_TABLES, SAID_ALL)
	gives((returned == ZLIB_ERROR || (FOLLOWED(z, part) && FOLLOWED_TO(buffer, *done))) && (returned == GOES_ON || ENDS_LIKE(returned, z->follows)))
	gives(ZLIB_TABLES_RIGHT)
	gives(ZLIB_STATE(z) && !z->waits && z->size == before(z->size) && *done >= before(*done) && *done <= stop + ZLIB_OVER)
	gives(returned != GOES_ON || (OWNED(z) && CLOSER(z, done)))
	gives(returned != ZLIB_MORE || (z->place != ZLIB_START_KEPT && z->end - z->at < ZLIB_HEAD))
	gives(*done >= stop || returned != ZLIB_FULL)
	gives(returned >= GOES_ON && returned <= ZLIB_ERROR)
	gives(!(returned == ZLIB_END && ENDS_AMISS(z)))
	gives(STAYS_WRONG && SAME_DATA)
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
	const size_t have = z->end - z->at;
	/* The fast loop needs some bytes behind each symbol. The next part has them. */
	if (z->follows && z->place != ZLIB_START_KEPT && have < (z->state == CODES ? ZLIB_STEP : z->state == BLOCK ? ZLIB_HEAD : 0))
		return ZLIB_MORE;
	zlib_says_from(z->at);
	switch (z->state) {
	case HEAD:
		zlib_says_try();
		zlib_says_header_here(INPUT(z, part) + z->at);
		if (have < 2) {
			zlib_says_back();
			return ZLIB_MORE;
		}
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
	case STORED:
		return read_stored(z, part, buffer, done, stop);
	default:
		return ZLIB_END;
	}
}

/* Take steps until one of them says how this ends. Proof: closed-tables */
static int
read_stream(ZlibReader *z, const uint8_t *part, size_t size, uint8_t *buffer, size_t *done, size_t stop)
PROMISE(
	needs(ZLIB_READER(z) && size <= ZLIB_MOST && object(part, size))
	needs(stop <= ZLIB_MOST && object(buffer, stop + ZLIB_SLACK) && object(done, sizeof(*done)) && *done <= stop + ZLIB_OVER)
	needs(ZLIB_TABLES_RIGHT)
	needs((said.status == SAYS_WRONG || (said.size < ZLIB_LONGEST && (z->waits || size == z->size))) && FOLLOWED(z, part) && FOLLOWED_TO(buffer, *done))
	writes(pointer(owner), bytes_from(buffer + *done), *done, ZLIB_CHANGES(z))
	writes(ZLIB_TABLES, SAID_ALL)
	gives(ZLIB_TABLES_RIGHT && ZLIB_STATE(z))
	gives(returned >= ZLIB_MORE && returned <= ZLIB_ERROR && (returned != ZLIB_MORE || z->waits))
	gives(*done >= before(*done) && *done <= stop + ZLIB_OVER)
	gives(returned != ZLIB_FULL || *done >= stop)
	gives((returned == ZLIB_ERROR || (FOLLOWED(z, part) && FOLLOWED_TO(buffer, *done))) && ENDS_LIKE(returned, z->follows))
	gives(!(returned == ZLIB_END && ENDS_AMISS(z)))
	gives(STAYS_WRONG && (returned == ZLIB_ERROR || (said.size == before(said.size) + (before(z->waits) ? size : 0) && (returned == ZLIB_MORE ? z->waits : !z->waits && z->size == size))))
)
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
		writes(pointer(owner), bytes_from(buffer + *done), *done, ZLIB_CHANGES(z), ZLIB_TABLES, SAID_ALL)
		keeps(ZLIB_TABLES_RIGHT)
		keeps(STAYED_WRONG && said.size == entered(said.size) && FOLLOWED(z, part) && FOLLOWED_TO(buffer, *done))
		keeps(ZLIB_STATE(z) && !z->waits && z->size == size && OWNED(z) && *done >= entered(*done) && *done <= stop + ZLIB_OVER)
		lessens(stop + ZLIB_OVER - *done, BITS_LEFT(z), RANK(z->state))
	)
	{
		if (z->place == ZLIB_START_KEPT && z->at >= z->seam) {
			zlib_says_gone(z->seam);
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

/* Proof: closed-tables */
int
zlib_read(ZlibReader *z, const uint8_t *part, size_t size, uint8_t *buffer, size_t *done, size_t stop)
{
	zlib_says_enter(z, part, size, buffer, *done);
#ifdef CBMC
	const size_t start = *done;
	const uint64_t arrived = z->waits ? size : 0;
	const int result = read_stream(z, part, size, buffer, done, stop);
	z->told = (ZlibTold) { z->told.arrived + arrived, z->told.written + (*done - start) };
	return result;
#else
	return read_stream(z, part, size, buffer, done, stop);
#endif
}

size_t
zlib_left(const ZlibReader *z)
{
	return (z->place == ZLIB_START_KEPT ? z->size + z->seam : z->end) - z->at;
}
