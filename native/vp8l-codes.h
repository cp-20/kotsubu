/* The bits of lossless WebP data, and its prefix codes:
 * https://www.rfc-editor.org/rfc/rfc9649#section-5.2 */
#pragma once
#include <stdint.h>
#include "contracts.h"
#include "simd.h"

/* ---- Vp8lBits ---- */

/* So many of the last bytes have a copy. */
enum { LAST_BYTES = 64 };

/* The next bit is the lowest one of a byte. Behind the data are only zeros. */
typedef struct {
	const uint8_t *data;
	uint32_t size;
	uint32_t at;                 /* the next bit */
	uint32_t kept;               /* how many bytes the copy has */
	uint8_t last[2 * LAST_BYTES]; /* the copy, with zeros behind it */
} Vp8lBits;
/* In promises: the data is there, and the copy has its last bytes. */
#define BITS_NUMBERS(b) ((b)->size <= 1 << 28 && (b)->kept == ((b)->size < LAST_BYTES ? (b)->size : LAST_BYTES))
#define BITS_RIGHT(b) (object((b)->data, (b)->size) && BITS_NUMBERS(b))

/* The copy has the first n of the bytes that belong there. */
#if defined CBMC && defined KNOWS_CODES
/* Any byte. With anything(), CBMC would leave out facts about the data, and report a failure that doesn't exist. */
extern int any_last;
#define COPY_RIGHT(last, from, n) (any_last < 0 || any_last >= LAST_BYTES || (last)[any_last] == (any_last < (int) (n) ? (from)[any_last] : 0))
#else
#define COPY_RIGHT(last, from, n) 1
#endif

INLINE void
start_bits(Vp8lBits *b, const uint8_t *data, uint32_t size)
{
	const uint32_t kept = size < LAST_BYTES ? size : LAST_BYTES;
	*b = (Vp8lBits) { .data = data, .size = size, .kept = kept };
	for (uint32_t i = 0; i < kept; i++)
	LOOP(
		writes(i, bytes(b->last, LAST_BYTES))
		keeps(i <= kept)
		keeps(COPY_RIGHT(b->last, data + (size - kept), i))
		lessens(kept - i)
	)
		b->last[i] = data[size - kept + i];
}

/* 64 bits at any address */
typedef struct {
	uint64_t v;
} __attribute__((packed, may_alias)) AnyLong;

INLINE uint64_t
bits_at(const uint8_t *data, uint32_t at)
{
	return any_at((const AnyLong *) (data + (at >> 3))).v >> (at & 7);
}

#if defined CBMC && defined KNOWS_CODES
/* 64 bits of the copy. For a load from somewhere in a structure, CBMC makes a new array of all its bytes, and
 * then z3 can take half an hour to see that two loads give the same. So proofs about the bits read each byte
 * alone. same_last_bits() proves that it makes no difference. */
#define LAST_BYTE(i) ((uint64_t) b->last[from + (i)] << 8 * (i))
static inline uint64_t
last_bits(const Vp8lBits *b, uint32_t from)
{
	return LAST_BYTE(0) | LAST_BYTE(1) | LAST_BYTE(2) | LAST_BYTE(3) | LAST_BYTE(4) | LAST_BYTE(5) | LAST_BYTE(6) | LAST_BYTE(7);
}
#undef LAST_BYTE
#define COPIED_BITS(b, left, shift) (last_bits(b, b->kept - left) >> (shift))
#else
#define COPIED_BITS(b, left, shift) bits_at(b->last + b->kept - left, shift)
#endif

/* At least the 57 bits from there on */
INLINE uint64_t
bits_from(const Vp8lBits *b, uint32_t at)
{
	const uint32_t byte = at >> 3, left = b->size > byte ? b->size - byte : 0;
	return left >= 8 ? bits_at(b->data, at) : COPIED_BITS(b, left, at & 7);
}

INLINE uint64_t
next_bits(const Vp8lBits *b)
{
	return bits_from(b, b->at);
}

INLINE uint32_t
take_bits(Vp8lBits *b, int count)
{
	const uint32_t value = next_bits(b) & ((1u << count) - 1);
	b->at += count;
	return value;
}

/* The last bit that somebody can read. Like in libwebp, data with less than eight
 * bytes can be a little shorter than it should be. */
INLINE uint32_t
last_bit(const Vp8lBits *b)
{
	return 8 * (b->size < 8 ? 8 : b->size);
}

INLINE int
too_far(const Vp8lBits *b)
{
	return b->at > last_bit(b);
}

/* ---- Codes ---- */

enum { LITERALS = 256, LENGTHS = 24, DISTANCES = 40, MOST_CACHE_BITS = 11,
	MOST_SYMBOLS = LITERALS + LENGTHS + (1 << MOST_CACHE_BITS),
	MOST_CODE_BITS = 15 };

/* The symbols that have a codeword. Each entry has the length of the codeword in the
 * lowest four bits, and the symbol above them. They are in the order of the lengths
 * and symbols. A single symbol needs no bits. */
typedef struct {
	int count;
	int ends[MOST_CODE_BITS + 1]; /* where the entries end which have this length at most, if there are more than one */
	uint16_t entries[MOST_SYMBOLS];
#ifdef CBMC
	uint32_t number;             /* in codewords[]. The reader of a group gives it to each code. */
#endif
} PrefixCode;
#if defined CBMC && (defined KNOWS_CODES || defined LOOKS)
/* Only proofs have this number: which code the last table from build_first_table() belongs to */
extern __CPROVER_size_t built_from;
#define BUILT , built_from
#define BUILT_FROM(c) (built_from == __CPROVER_POINTER_OFFSET(c))
#else
#define BUILT
#define BUILT_FROM(c) 1
#endif
/* In promises: this is true for each length. (There is no solver for which every() works in all proofs.) */
#define ALL_LENGTHS(F, x) (F(x, 0) && F(x, 1) && F(x, 2) && F(x, 3) && F(x, 4) && F(x, 5) && F(x, 6) && F(x, 7) && \
	F(x, 8) && F(x, 9) && F(x, 10) && F(x, 11) && F(x, 12) && F(x, 13) && F(x, 14) && F(x, 15))
#define END_INSIDE(c, n) ((c)->ends[n] >= 0 && (c)->ends[n] <= MOST_SYMBOLS)
#define CODE_RIGHT(c) ((c)->count >= 1 && (c)->count <= MOST_SYMBOLS && ((c)->count == 1 || \
	((c)->ends[0] == 0 && (c)->ends[MOST_CODE_BITS] == (c)->count && ALL_LENGTHS(END_INSIDE, c))))

/* ---- What the tables have to say ---- */

/* A table has an entry for each value of the next bits. If the lowest four bits of
 * it are more than FIRST_BITS, the codeword is longer. Then the next bits, so many
 * less FIRST_BITS, are the place in a second table, which starts at the number
 * above. The room is enough for all codes. */
enum { FIRST_BITS = 8, COLOR_ROOM = 630, DISTANCE_ROOM = 410, GREEN_ROOM = 656 };
/* The table from build_first_table() has this instead of a longer codeword. */
enum { TOO_LONG = 15 };

#ifdef CBMC
/* The codewords of all codes, for the proofs of other files: which symbol and length the codeword has that any 15 bits begin
 * with, like an entry. Each code gets a number when it's read, and all of its tables have to say the same. The first one that is built defines what that is. */
static uint32_t codewords[__CPROVER_constant_infinity_uint];
#define CODEWORD(code, bits) codewords[(uint64_t) (uint32_t) (code) << 15 | ((uint32_t) (bits) & 0x7fff)]
/* This isn't one of them, but the code for the lengths of another one. */
#define NO_CODE 0xffffffffu
/* Nobody takes one code for another one. */
#define HAS_NUMBER(c, code) ((code) == NO_CODE || (c)->number == (code))
/* Any 15 bits, and others */
anything(any_next);
anything(any_other);
#define FIFTEEN(x) ((x) >= 0 && (x) < 1 << 15)
/* The lowest n bits of both are the same. */
#define SAME_BITS(a, b, n) ((((uint32_t) (a) ^ (uint32_t) (b)) & ((1u << ((n) & 15)) - 1)) == 0)
/* The codewords only have symbols of the alphabet. Only the bits of a codeword decide about it. */
#define CODEWORDS_RIGHT(code, alphabet) (!FIFTEEN(any_next) || ((CODEWORD(code, any_next) & 15) <= MOST_CODE_BITS && CODEWORD(code, any_next) >> 4 < (uint32_t) (alphabet) && \
	(!FIFTEEN(any_other) || !SAME_BITS(any_next, any_other, CODEWORD(code, any_next) & 15) || CODEWORD(code, any_other) == CODEWORD(code, any_next))))
/* A table from build_first_table() has the codewords with so many bits at most. */
#define KNOWN_ENTRY(entry, bits) (((entry) & 15) <= (uint32_t) (bits) ? (entry) : TOO_LONG)
#define FIRST_SAYS(table, bits, code, next) ((table)[(uint32_t) (next) & ((1u << (bits)) - 1)] == KNOWN_ENTRY(CODEWORD(code, next), bits))
/* What is true for any bits is true for these. */
/* Proof: choose */
static inline void
first_known(const uint16_t *table, int bits, uint32_t code, uint32_t next)
PROMISE(
	needs(bits >= 4 && bits <= 10 && object(table, 2 << bits) && next < 1 << 15)
	needs((!FIFTEEN(any_next) || FIRST_SAYS(table, bits, code, any_next)) && choose(any_next, next))
	writes()
	gives(FIRST_SAYS(table, bits, code, next))
)
{
	(void) table, (void) bits, (void) code, (void) next;
}
/* Only the bits of a codeword decide about it. */
/* Proof: z3; choose */
static inline void
same_codeword(uint32_t code, int alphabet, uint32_t next, uint32_t other)
PROMISE(
	needs(alphabet >= 1 && alphabet <= MOST_SYMBOLS && CODEWORDS_RIGHT(code, alphabet))
	needs(choose(any_next, next & 0x7fff) && choose(any_other, other & 0x7fff))
	writes()
	gives(CODEWORD(code, next) >> 4 < (uint32_t) alphabet && (!SAME_BITS(next, other, CODEWORD(code, next) & 15) || CODEWORD(code, other) == CODEWORD(code, next)))
)
{
	(void) code, (void) alphabet, (void) next, (void) other;
}
/* What find_entry() finds in a table from build_table() */
#define FOUND_FIRST(table, next) ((uint32_t) (table)[(uint32_t) (next) & ((1 << FIRST_BITS) - 1)])
#define FOUND_PLACE(table, next) ((FOUND_FIRST(table, next) >> 4) + ((uint32_t) (next) >> FIRST_BITS & ((1u << (((FOUND_FIRST(table, next) & 15) - FIRST_BITS) & 7)) - 1)))
#define FOUND_SAYS(table, room, entry, next) ((FOUND_FIRST(table, next) & 15) <= FIRST_BITS ? FOUND_FIRST(table, next) == (entry) : \
	FOUND_PLACE(table, next) < (uint32_t) (room) && (table)[FOUND_PLACE(table, next)] + (uint32_t) FIRST_BITS == (entry))
#define TABLE_SAYS(table, room, code, next) FOUND_SAYS(table, room, CODEWORD(code, next), next)
/* It is the codeword that these bits begin with. */
/* Proof: choose */
static inline void
entry_known(const uint16_t *table, int room, uint32_t code, uint32_t next)
PROMISE(
	needs(room >= 1 << FIRST_BITS && room <= 1 << 12 && object(table, 2 * room))
	needs((!FIFTEEN(any_next) || TABLE_SAYS(table, room, code, any_next)) && choose(any_next, next & 0x7fff))
	writes()
	gives(FOUND_SAYS(table, room, CODEWORD(code, next), next))
)
{
	(void) table, (void) room, (void) code, (void) next;
}
#endif

#ifdef KNOWS_CODES
extern int any_first[MOST_CODE_BITS + 1], any_ends[MOST_CODE_BITS + 1];
#ifdef CBMC
anything(any_k);
anything(any_n);
anything(any_bits);
anything(any_at);
/* Any place in the list of all symbols with a codeword, which has them in their usual order */
anything(any_i);
/* Another codeword, and its length */
anything(any_l);
anything(any_m);
/* Any symbol */
anything(any_s);
/* These bits of the file, see bit_of_file() */
#define BITS_THERE(b, from, n) ((int) (bits_from(b, from) & ((1u << (n)) - 1)))
/* Functions can write these, because promises only say that there are such values: where symbol any_s is in the code and
 * in a list, why a long code was refused (the lengths of the first code, the limit, the numbers that follow, or their
 * lengths), how many symbols have each length then, and how many have any. */
extern int its_place, its_index, its_step, its_numbers[MOST_CODE_BITS + 1], its_count;
enum { FIRST_LENGTHS, LIMIT, NUMBERS_BEYOND, MAIN_LENGTHS };
#define NOTES , its_place, its_index, its_step, whole(its_numbers), its_count, whole(&said) BUILT
#else
extern int any_k, any_n, any_bits, any_at; /* test/codes.c looks at all of them. */
#endif
#define LOWEST(v, n) ((v) & ((1 << (n)) - 1))
/* 15 bits in the other order */
#define SWAPPED(v, mask, n) (((v) & (mask)) << (n) | ((v) >> (n) & (mask)))
#define REVERSED(v) ((int) (SWAPPED(SWAPPED(SWAPPED(SWAPPED((unsigned) (v), 0x5555u, 1), 0x3333u, 2), 0x0f0fu, 4), 0x00ffu, 8) >> 1))
#ifdef CBMC
#include "vp8l-lengths.h"
#endif
#define SIZE_BEFORE(n) ((n) > 1 ? any_ends[(n) > 1 ? (n) - 1 : 0] - any_ends[(n) > 1 ? (n) - 2 : 0] : 0)
#define NEXT_FIRST(x, n) ((n) == 0 ? any_first[0] == 0 : any_first[n] == any_first[(n) - ((n) > 0)] + SIZE_BEFORE(n) * (1 << (16 - (n))))
#define ENDS_RISE(x, n) ((n) == 0 ? any_ends[0] == 0 : any_ends[(n) - ((n) > 0)] <= any_ends[n])
#define PLACE(k, n) (any_first[n] + (int) ((unsigned) ((k) - any_ends[(n) - 1]) << (MOST_CODE_BITS - (n))))
/* Codeword k with n bits. The one behind the last is 0. */
#define IS_CODE(code, k, n) (REVERSED(code) == (PLACE(k, n) & (1 << MOST_CODE_BITS) - 1))
#define CODES_COMPLETE (ALL_LENGTHS(ENDS_RISE, 0) && any_ends[MOST_CODE_BITS] <= MOST_SYMBOLS && ALL_LENGTHS(NEXT_FIRST, 0) && \
	any_first[MOST_CODE_BITS] + any_ends[MOST_CODE_BITS] - any_ends[MOST_CODE_BITS - 1] == 1 << MOST_CODE_BITS)
/* These bits begin with codeword k, which has n bits. */
#define BEGINS_WITH(v, k, n) ((n) >= 1 && (n) <= MOST_CODE_BITS && (k) >= any_ends[(n) - 1] && (k) < any_ends[n] && \
	REVERSED(LOWEST(v, n)) == PLACE(k, n))
#define ANY_CODEWORD (CODES_COMPLETE && BEGINS_WITH(any_bits, any_k, any_n))
#define SAME_END(c, n) ((c)->ends[n] == any_ends[n])
#define ITS_CODE(c) ALL_LENGTHS(SAME_END, c)
/* Where the first table leads for these bits, and what find_entry() has to give. any_at is any
 * place in a table, so also the one where it leads. That is easier to prove than two loads in a row. */
#define ANY_FIRST(table) ((int) (table)[LOWEST(any_bits, FIRST_BITS)])
#define ANY_MORE(table) ((ANY_FIRST(table) & 15) - FIRST_BITS)
#define ANY_SECOND(table) ((ANY_FIRST(table) >> 4) + LOWEST(any_bits >> FIRST_BITS, ANY_MORE(table) > 0 ? ANY_MORE(table) : 0))
#define ANY_ENTRY(c) (ITS_CODE(c) && ANY_CODEWORD && ((c)->entries[any_k] & 15) == any_n)
#define TABLE_RIGHT(table, room, c) ((c)->count == 1 ? ANY_FIRST(table) == (c)->entries[0] : \
	!ANY_ENTRY(c) || (any_n <= FIRST_BITS ? ANY_FIRST(table) == (c)->entries[any_k] : \
	ANY_MORE(table) > 0 && ANY_SECOND(table) < (room) && (any_at != ANY_SECOND(table) || (table)[any_at] + FIRST_BITS == (c)->entries[any_k])))
/* A code with no long words needs no second table. */
#define ONLY_FIRST_TABLE(c) ((c)->count <= 2 || (ITS_CODE(c) && CODES_COMPLETE && any_ends[FIRST_BITS] == any_ends[MOST_CODE_BITS]))
/* For the first table and all second tables, in entries. */
#define COMPLETE_LENGTHS(c) (ITS_CODE(c) && CODES_COMPLETE)
#define ALPHABET_FITS(room) ((room) >= 256 + any_ends[15] + 120 || ((room) >= COLOR_ROOM && any_ends[15] <= LITERALS) || \
	((room) >= DISTANCE_ROOM && any_ends[15] <= DISTANCES))
#define LONG_TABLES_FIT(c, room) (COMPLETE_LENGTHS(c) && ALPHABET_FITS(room))
/* any_k is one of the codewords with any_n bits, and `more` others follow. */
#define ANY_PLACE(c, more) (any_n >= 1 && any_n <= MOST_CODE_BITS && any_k >= (c)->ends[any_n - (any_n > 0)] && any_k < (c)->ends[any_n] - (more))
/* The code is complete, shorter codewords come first, and those of the same length are in the order of
 * their symbols. A single symbol has no bits. */
#define CODE_SORTED(c) (SIZES_RIGHT(c) && ((c)->count == 1 || !ANY_PLACE(c, 1) || (c)->entries[any_k] >> 4 < (c)->entries[any_k + 1] >> 4))
/* Without the order, because the symbols of some codes are replaced later */
#define SIZES_RIGHT(c) ((c)->count == 1 ? ((c)->entries[0] & 15) == 0 : \
	(!(ITS_CODE(c) && ALL_LENGTHS(NEXT_FIRST, 0)) || CODES_COMPLETE) && (!ANY_PLACE(c, 0) || ((c)->entries[any_k] & 15) == any_n))
/* No symbol is there twice, and all of them are in the alphabet. */
#define OTHER_PLACE(c) (any_m >= 1 && any_m <= MOST_CODE_BITS && any_l >= (c)->ends[any_m - (any_m > 0)] && any_l < (c)->ends[any_m])
#define NEVER_TWICE(c) ((c)->count == 1 || !ANY_PLACE(c, 0) || !OTHER_PLACE(c) || any_k == any_l || \
	(c)->entries[any_k] >> 4 != (c)->entries[any_l] >> 4)
#define IN_ALPHABET(c, alphabet) ((c)->count == 1 ? (c)->entries[0] >> 4 < (alphabet) : \
	!ANY_PLACE(c, 0) || (c)->entries[any_k] >> 4 < (alphabet))
/* The same for a table with so many bits, where longer codewords are missing */
#define FIRST_TABLE_RIGHT(table, bits, c) ((c)->count == 1 ? (table)[LOWEST(any_bits, bits)] == (c)->entries[0] : \
	!(ITS_CODE(c) && ANY_CODEWORD) || (table)[LOWEST(any_bits, bits)] == (any_n <= (bits) ? (c)->entries[any_k] : TOO_LONG))
#ifdef CBMC
/* ---- What a file says about a code (RFC 9649, 3.7.2.1) ---- */

/* The first bit says which form it has. In all others, `at` is the bit behind it. */
#define SHORT_THERE(b, at) (BITS_THERE(b, at, 1) == 1)
#ifdef FOR_SHORT
/* read_prefix_code() is proven for each form alone, see "cases" in prove.mjs. */
#define IS_SHORT(b, at) FOR_SHORT
#define FORM_KNOWN(b) (SHORT_THERE(b, (b)->at) == FOR_SHORT)
#else
#define IS_SHORT(b, at) SHORT_THERE(b, at)
#define FORM_KNOWN(b) 1
#endif
/* 3.7.2.1.1, behind a 1: whether there are two symbols, whether the first one has 8 bits or a single one, and the
 * symbols. Those beyond the alphabet don't count. */
#define HAS_TWO_SYMBOLS(b, at) (BITS_THERE(b, at, 1) == 1)
#define FIRST_WIDTH(b, at) (BITS_THERE(b, (at) + 1, 1) ? 8 : 1)
#define SHORT_FIRST(b, at) BITS_THERE(b, (at) + 2, FIRST_WIDTH(b, at))
#define SHORT_SECOND(b, at) (HAS_TWO_SYMBOLS(b, at) ? BITS_THERE(b, (at) + 2 + FIRST_WIDTH(b, at), 8) : SHORT_FIRST(b, at))
#define SHORT_END(b, at) ((at) + 2 + FIRST_WIDTH(b, at) + (HAS_TWO_SYMBOLS(b, at) ? 8 : 0))
#define IS_ONLY(c, x) ((c)->count == 1 && (c)->entries[0] == (x) << 4)
#define ARE_BOTH(c, x, y) ((c)->count == 2 && (c)->entries[0] == ((x) << 4 | 1) && (c)->entries[1] == ((y) << 4 | 1))
#define SHORT_FORM(c, x, y, alphabet) ((x) >= (alphabet) ? IS_ONLY(c, y) : (y) >= (alphabet) || (x) == (y) ? IS_ONLY(c, x) : \
	(x) < (y) ? ARE_BOTH(c, x, y) : ARE_BOTH(c, y, x))
#define NO_SYMBOL(b, at, alphabet) (SHORT_FIRST(b, at) >= (alphabet) && SHORT_SECOND(b, at) >= (alphabet))
/* 3.7.2.1.2, behind a 0: the number of lengths for the first code less 4, and so many of these lengths. Then a 1 if there is a
 * limit for the numbers that follow: how many bits it has, and the limit less 2. */
#define FIRST_CODE_END(b, at) ((at) + 4 + 3 * (4 + BITS_THERE(b, at, 4)))
#define LIMIT_BITS(b, end) (2 + 2 * BITS_THERE(b, (end) + 1, 3))
#define LIMIT_RIGHT(b, end, alphabet) (BITS_THERE(b, end, 1) == 0 ? said.from == (end) + 1 && said.limit == (alphabet) : \
	said.from == (end) + 4 + LIMIT_BITS(b, end) && said.limit == 2 + BITS_THERE(b, (end) + 4, LIMIT_BITS(b, end)))
/* These numbers begin at said.from and end where we are now, because all symbols have a length or the limit is reached. */
#define SAID_ENDS (!said.wrong && said.at == b->at && (said.left == 0 || said.most == 0))
/* The symbol any_s has its length from there, wherever it is in the code. */
#define FROM_FILE(symbol, size) FROM_FILE_IF(any_s, symbol, size)
#define FROM_FILE_IF(s, symbol, size) ((symbol) != (s) || (said.length != 0 && (size) == said.length))
#define EACH_FROM_FILE(c) ((c)->count == 1 ? FROM_FILE((c)->entries[0] >> 4, said.length) : \
	!ANY_PLACE(c, 0) || FROM_FILE((c)->entries[any_k] >> 4, (c)->entries[any_k] & 15))
/* And it is there if it has one. */
#define ALL_FROM_FILE(c, alphabet) (any_s < 0 || any_s >= (alphabet) || said.length == 0 || ((c)->count == 1 ? (c)->entries[0] == any_s << 4 : \
	its_place >= 0 && its_place < (c)->count && (c)->entries[its_place] == (any_s << 4 | said.length)))
#define LONG_FORM(b, c, alphabet) (EACH_FROM_FILE(c) && ALL_FROM_FILE(c, alphabet) && SAID_ENDS)
#define LONG_HEADER(b, at, alphabet) LIMIT_RIGHT(b, FIRST_CODE_END(b, at), alphabet)
#define LIMIT_BEYOND(b, end, alphabet) (BITS_THERE(b, end, 1) == 1 && 2 + BITS_THERE(b, (end) + 4, LIMIT_BITS(b, end)) > (alphabet))
/* any_ends[] has the ends for these numbers. */
#define ANY_NUMBER(numbers, n) ((n) == 0 || (numbers)[n] == any_ends[n] - any_ends[(n) - ((n) > 0)])
/* These numbers are those of a complete code. */
#define ACCEPTABLE(numbers, count) (CODES_COMPLETE && (count) == any_ends[MOST_CODE_BITS] && ALL_LENGTHS(ANY_NUMBER, numbers))
#define ANY_LENGTH (any_n >= 1 && any_n <= MOST_CODE_BITS)
/* The refused lengths are those of the file, and no complete code. */
#define NOT_COMPLETE (its_count == said.symbols && (!ANY_LENGTH || its_numbers[any_n] == said.number) && \
	its_count != 1 && !ACCEPTABLE(its_numbers, its_count))
#define NUMBERS_REFUSED (its_step == NUMBERS_BEYOND ? said.wrong : its_step == MAIN_LENGTHS && SAID_ENDS && NOT_COMPLETE)
#define FIRST_REFUSED(at) (its_step == FIRST_LENGTHS && said.from == (at) && said.next == 19 && NOT_COMPLETE)
#define LONG_REFUSED(b, at, alphabet) (its_step == FIRST_LENGTHS ? FIRST_REFUSED(at) : \
	its_step == LIMIT ? LIMIT_BEYOND(b, FIRST_CODE_END(b, at), alphabet) : LONG_HEADER(b, at, alphabet) && NUMBERS_REFUSED)
#endif
#else
#define NEVER_TWICE(c) 1
#define IN_ALPHABET(c, alphabet) 1
#define IS_SHORT(b, at) 1
#define FORM_KNOWN(b) 1
#define SHORT_END(b, from) ((b)->at)
#define SHORT_FORM(c, x, y, alphabet) 1
#define NO_SYMBOL(b, at, alphabet) 1
#define LONG_FORM(b, c, alphabet) 1
#define LONG_HEADER(b, at, alphabet) 1
#define LONG_REFUSED(b, at, alphabet) 1
#define TABLE_RIGHT(table, room, c) 1
#define FIRST_TABLE_RIGHT(table, bits, c) 1
#define ONLY_FIRST_TABLE(c) ((c)->count <= 2)
#define LONG_TABLES_FIT(c, room) 0
#define CODE_SORTED(c) 1
#define SIZES_RIGHT(c) 1
#endif
#ifndef NOTES
#define NOTES
#endif

/* Read a code for an alphabet. Returns 0 if it isn't complete, or damaged.
 * Proof: z3; cases FOR_SHORT; parts 4 */
int read_prefix_code(Vp8lBits *b, PrefixCode *c, int alphabet)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && FORM_KNOWN(b))
	needs(object(c, sizeof(PrefixCode)) && alphabet >= DISTANCES && alphabet <= MOST_SYMBOLS)
	writes(b->at, bytes(c, sizeof(PrefixCode)) NOTES)
	gives(!returned || (CODE_RIGHT(c) && CODE_SORTED(c)))
	gives(!returned || (NEVER_TWICE(c) && IN_ALPHABET(c, alphabet)))
	/* It is the code that these bits say, and ends where they end. */
	gives(!IS_SHORT(b, before(b->at)) || b->at == SHORT_END(b, before(b->at) + 1))
	gives(!returned || !IS_SHORT(b, before(b->at)) || SHORT_FORM(c, SHORT_FIRST(b, before(b->at) + 1), SHORT_SECOND(b, before(b->at) + 1), alphabet))
	gives(returned || !IS_SHORT(b, before(b->at)) || NO_SYMBOL(b, before(b->at) + 1, alphabet) || too_far(b))
	gives(!returned || IS_SHORT(b, before(b->at)) || LONG_FORM(b, c, alphabet))
	gives(!returned || IS_SHORT(b, before(b->at)) || LONG_HEADER(b, before(b->at) + 1, alphabet))
	/* If nothing is wrong with it but that it ends behind the data, that is where it really ends. */
	gives(returned || IS_SHORT(b, before(b->at)) || LONG_REFUSED(b, before(b->at) + 1, alphabet) || \
		(too_far(b) && LONG_HEADER(b, before(b->at) + 1, alphabet) && LONG_FORM(b, c, alphabet)))
);

#ifdef CBMC
/* The codewords with this number are those of this code. If it has one symbol, that is there for all bits.
 * Proof: z3; cases HIDES_CODEWORDS:1 */
void code_defined(const PrefixCode *c, uint32_t code, int alphabet)
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && CODE_RIGHT(c) && SIZES_RIGHT(c) && alphabet >= 1 && alphabet <= MOST_SYMBOLS && IN_ALPHABET(c, alphabet))
	needs(HAS_NUMBER(c, code))
	writes()
	gives(CODEWORDS_RIGHT(code, alphabet) && (c->count != 1 || !FIFTEEN(any_next) || (CODEWORD(code, any_next) == (c->entries[0] & ~15u))))
);
#endif

/* Returns 0 if the room isn't enough, which doesn't happen. */
int build_table(uint16_t *table, int room, const PrefixCode *c only_proof(, uint32_t code, int alphabet))
PROMISE(
	needs(room >= 1 << FIRST_BITS && room <= 1 << 12 && object(table, 2 * room))
	needs(object(c, sizeof(PrefixCode)) && CODE_RIGHT(c) && SIZES_RIGHT(c) && alphabet >= 1 && alphabet <= MOST_SYMBOLS && IN_ALPHABET(c, alphabet))
	needs(HAS_NUMBER(c, code))
	writes(bytes(table, 2 * room))
	gives(!returned || code == NO_CODE || (CODEWORDS_RIGHT(code, alphabet) && (!FIFTEEN(any_next) || TABLE_SAYS(table, room, code, any_next))))
	gives(!returned || TABLE_RIGHT(table, room, c))
	gives(returned || !ONLY_FIRST_TABLE(c))
	gives(returned || !LONG_TABLES_FIT(c, room))
);

/* A table with only the codewords that have up to `bits` bits. The others have
 * TOO_LONG instead. There are at least 16 entries. */
void build_first_table(uint16_t *table, int bits, const PrefixCode *c only_proof(, uint32_t code, int alphabet))
PROMISE(
	needs(bits >= 4 && bits <= 10 && object(table, 2 << bits))
	needs(object(c, sizeof(PrefixCode)) && CODE_RIGHT(c) && SIZES_RIGHT(c) && alphabet >= 1 && alphabet <= MOST_SYMBOLS && IN_ALPHABET(c, alphabet))
	needs(HAS_NUMBER(c, code))
	writes(whole(table) BUILT)
	gives(code == NO_CODE || (CODEWORDS_RIGHT(code, alphabet) && (!FIFTEEN(any_next) || FIRST_SAYS(table, bits, code, any_next))))
	gives(FIRST_TABLE_RIGHT(table, bits, c))
	gives(BUILT_FROM(c))
);

/* The entry for the next bits. `place` is limited, so that tables never lead away. */
INLINE uint32_t
find_entry(const uint16_t *table, int room, uint32_t next)
{
	const uint32_t entry = any_at(&table[next & ((1 << FIRST_BITS) - 1)]), more = entry & 15;
	if (more <= FIRST_BITS)
		return entry;
	const uint32_t place = (entry >> 4) + (next >> FIRST_BITS & ((1 << (more - FIRST_BITS)) - 1));
	return any_at(&table[place < (uint32_t) room ? place : 0]) + FIRST_BITS;
}

INLINE unsigned
read_symbol(Vp8lBits *b, const uint16_t *table, int room)
{
	const uint32_t entry = find_entry(table, room, next_bits(b));
	b->at += entry & 15;
	return entry >> 4;
}
