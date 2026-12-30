#define KNOWS_CODES
#include "vp8l-codes.h"

/* In promises: how many codewords have each length */
#define NUMBER_INSIDE(x, n) (numbers[n] >= 0 && numbers[n] <= (x))
#define NUMBERS(most) ALL_LENGTHS(NUMBER_INSIDE, most)

#ifdef CBMC
/* Codeword k is the first one that has these FIRST_BITS bits. */
#define TABLE_PLACES (1 << (MOST_CODE_BITS - FIRST_BITS))
#define FIRST_OF_TABLE(k, length) ((k) >= any_ends[(length) - 1] && (k) < any_ends[length] && PLACE(k, length) % TABLE_PLACES == 0)
#include "proofs/memory/vp8l-room.h"

/* The compiled code has a load instead of last_bits(), which gives the same. Proof: z3 */
int
same_last_bits(const Vp8lBits *b, uint32_t from)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && from <= LAST_BYTES)
	writes()
	gives(returned == 1)
)
{
	return last_bits(b, from) == bits_at(b->last + from, 0);
}
#endif

/* The next codeword with as many bits. They start with the lowest one, and nothing
 * comes after the one which has only ones. */
INLINE unsigned
next_code(unsigned code, unsigned size)
{
	const unsigned zeros = code ^ (size - 1);
	if (!zeros)
		return 0;
	const unsigned bit = 1u << (31 - __builtin_clz(zeros));
	return (code & (bit - 1)) | bit;
}

/* ---- Tables ---- */

#ifdef CBMC
/* The first codeword with n bits comes behind those with m bits. */
/* Proof: z3 */
static void
in_order(int m, int n)
PROMISE(
	needs(m >= 1 && m < n && n <= MOST_CODE_BITS)
	writes()
	gives(!CODES_COMPLETE || PLACE(any_ends[m], m) <= any_first[n])
)
{
	for (int i = m + 1; i < n; i++)
	LOOP(writes(i) keeps(i > m && i <= n && (!CODES_COMPLETE || PLACE(any_ends[m], m) <= any_first[i])) lessens(n - i))
		;
}

/* No codeword is the beginning of another one. So another codeword k with `length` bits doesn't begin like any_bits. */
/* Proof: z3 */
static void
no_beginning(int code, int k, int length)
PROMISE(
	needs(length >= 1 && length <= MOST_CODE_BITS && code >= 0 && code < 1 << length)
	writes()
	gives(!ANY_CODEWORD || k == any_k || k < any_ends[length - 1] || k >= any_ends[length] || !IS_CODE(code, k, length) ||
		LOWEST(code, length < any_n ? length : any_n) != LOWEST(any_bits, length < any_n ? length : any_n))
)
{
	if (any_n >= 1 && any_n < length)
		in_order(any_n, length);
	if (any_n > length && any_n <= MOST_CODE_BITS)
		in_order(length, any_n);
	if (length < MOST_CODE_BITS)
		in_order(length, MOST_CODE_BITS);
}

/* All bits begin with a codeword. The number of its symbol is above its length. */
/* Proof: z3 */
int
some_codeword(int bits)
PROMISE(
	needs(bits >= 0 && bits < 1 << MOST_CODE_BITS && CODES_COMPLETE)
	writes()
	gives(BEGINS_WITH(bits, returned >> 4, returned & 15))
)
{
	const int place = REVERSED(bits);
	int n = 1;
	for (; n < MOST_CODE_BITS && place >= PLACE(any_ends[n], n); n++)
	LOOP(
		writes(n)
		keeps(n >= 1 && n <= MOST_CODE_BITS && any_first[n] <= place)
		lessens(MOST_CODE_BITS - n)
	)
		;
	return (any_ends[n - 1] + ((place - any_first[n]) >> (MOST_CODE_BITS - n))) << 4 | n;
}
#endif

/* Repeat all entries. They don't look at the new bit, which is the highest one. */
/* Proof: z3 */
INLINE void
double_entries(uint16_t *table, int half, int bits)
PROMISE(
	needs(bits >= 4 && bits <= 10 && object(table, 2 << bits) && half >= 1 && half <= 1 << (bits - 1) && (half & (half - 1)) == 0)
	writes(bytes(table, 2 << bits))
	gives(table[any_bits & (half - 1)] == before(table[any_bits & (half - 1)]))
	gives(table[any_bits & (2 * half - 1)] == before(table[any_bits & (half - 1)]))
)
{
	(void) bits;
	for (int i = 0; i < half; i += 8)
	LOOP(
		writes(i, bytes(table, 2 << bits))
		keeps(i >= 0 && i < half + 8 && i % 8 == 0)
		keeps(table[any_bits & (half - 1)] == entered(table[any_bits & (half - 1)]))
		keeps(!(any_bits & half) || (any_bits & (half - 1)) >= i || table[any_bits & (2 * half - 1)] == entered(table[any_bits & (half - 1)]))
		lessens(half + 8 - i)
	)
		wasm_v128_store(table + half + i, wasm_v128_load(table + i));
}

/* Enter the codewords which have at most `bits` bits. Returns the next one. */
/* Proof: z3 */
static unsigned
enter_short_codes(uint16_t *table, int bits, const PrefixCode *c)
PROMISE(
	needs(bits >= 4 && bits <= 10 && object(table, 2 << bits))
	needs(object(c, sizeof(PrefixCode)) && c->count > 1 && CODE_RIGHT(c))
	writes(bytes(table, 2 << bits))
	gives(returned < 1u << bits)
	gives(!(ITS_CODE(c) && ANY_CODEWORD) || (table[LOWEST(any_bits, bits)] == (any_n <= bits ? c->entries[any_k] : TOO_LONG) &&
		IS_CODE(returned, any_ends[bits], bits)))
	gives(!COMPLETE_LENGTHS(c) || IS_CODE(returned, any_ends[bits], bits))
)
{
#ifdef CBMC
	const int known = ITS_CODE(c) && ANY_CODEWORD, ordered = COMPLETE_LENGTHS(c);
#endif
	unsigned code = 0;
	int k = 0;
	table[0] = TOO_LONG;
	for (int length = 1; length <= bits; length++)
	LOOP(
		writes(length, k, code, bytes(table, 2 << bits))
		keeps(length >= 1 && length <= bits + 1 && k >= 0 && k <= MOST_SYMBOLS && code < 1u << (length - 1))
		keeps(!ordered || (k == any_ends[length - 1] && IS_CODE(code, k, length)))
		keeps(!known || table[LOWEST(any_bits, length - 1)] == (any_n < length ? c->entries[any_k] : TOO_LONG))
		lessens(bits + 1 - length)
	)
	{
		/* The entries so far don't look at the new bit. */
		const int half = 1 << (length - 1);
		double_entries(table, half, bits);
		for (; k < c->ends[length]; k++, code = next_code(code, 2 * half))
		LOOP(
			writes(k, code, bytes(table, 2 << bits))
			keeps(k >= 0 && k <= MOST_SYMBOLS && code < 2u * half)
			keeps(!ordered || (k >= any_ends[length - 1] && k <= any_ends[length] && IS_CODE(code, k, length)))
			keeps(!known || table[LOWEST(any_bits, length)] == (any_n <= length && any_k < k ? c->entries[any_k] : TOO_LONG))
			lessens(MOST_SYMBOLS - k)
		)
		{
#ifdef CBMC
			no_beginning(code, k, length);
#endif
			table[code] = c->entries[k];
		}
	}
	return code;
}

/* Two symbols in a complete code have one bit each, so the entries
 * alternate. A constant code uses the same symbol in both places. */
/* Proof: z3 */
static void
fill_entries(uint16_t *table, int size, const PrefixCode *c)
PROMISE(
	needs(size >= 16 && size <= 1 << 10 && (size & (size - 1)) == 0 && object(table, 2 * size))
	needs(object(c, sizeof(*c)) && c->count >= 1 && c->count <= 2)
	writes(bytes(table, 2 * size))
	gives(table[any_bits & (size - 1)] == c->entries[any_bits & (c->count - 1)])
)
{
	const uint32_t pair = c->entries[0] | (uint32_t) c->entries[c->count - 1] << 16;
	for (int i = 0; i < size; i += 8)
	LOOP(
		writes(i, bytes(table, 2 * size))
		keeps(i >= 0 && i <= size && i % 8 == 0)
		keeps((any_bits & (size - 1)) >= i || table[any_bits & (size - 1)] == c->entries[any_bits & (c->count - 1)])
		lessens(size - i)
	)
		wasm_v128_store(table + i, wasm_i32x4_splat(pair));
}

#ifdef CBMC
/* These functions tell what the entries of a complete code mean for other files. The ends that they look at are those of the code. */
#ifdef CHOOSE
#define THIS_CODE(c) ((c)->count == 1 || (ITS_CODE(c) && ALL_LENGTHS(NEXT_FIRST, 0)))
#else
#define THIS_CODE(c) 1
#endif
#define CODE_CHOSEN(c, next) (THIS_CODE(c) && choose(any_bits, LOWEST(next, MOST_CODE_BITS)) && choose(any_k, says_codeword(c, next) & 0xffff) && \
	choose(any_n, says_codeword(c, next) >> 16))
/* The first codeword with n bits: only its highest n bits can be 1, and there is a place for all codewords with so many bits. */
/* Proof: z3 */
static void
code_begins(int n)
PROMISE(
	needs(n >= 1 && n <= MOST_CODE_BITS)
	writes()
	gives(!CODES_COMPLETE || (any_first[n] >= 0 && LOWEST(any_first[n], MOST_CODE_BITS - n) == 0 && PLACE(any_ends[n], n) <= 1 << MOST_CODE_BITS))
	gives(!CODES_COMPLETE || (any_ends[n - 1] >= 0 && any_ends[n - 1] <= any_ends[n] && any_ends[n] <= MOST_SYMBOLS))
)
{
	if (n < MOST_CODE_BITS)
		in_order(n, MOST_CODE_BITS);
	for (int i = 1; i < n; i++)
	LOOP(
		writes(i)
		keeps(i >= 1 && i <= n && (!CODES_COMPLETE || (any_first[i] >= 0 && LOWEST(any_first[i], MOST_CODE_BITS - i) == 0)))
		lessens(n - i)
	)
		;
}

/* A codeword with n bits that begins at `first`, and so many places further on: it has the highest n bits of the place. */
static void
code_there(uint32_t bits, uint32_t first, int n)
PROMISE(
	needs(n >= 1 && n <= MOST_CODE_BITS && first <= (uint32_t) REVERSED(bits & 0x7fff) && LOWEST(first, MOST_CODE_BITS - n) == 0)
	writes()
	gives((uint32_t) REVERSED(LOWEST(bits & 0x7fff, n)) == first + ((((uint32_t) REVERSED(bits & 0x7fff) - first) >> (MOST_CODE_BITS - n)) << (MOST_CODE_BITS - n)))
)
{
	(void) bits, (void) first, (void) n;
}

/* The program finds the codeword that these bits begin with, in each complete code. A proof looks at one length of it, or for 0, at whether it
 * has one. */
#ifdef THIS_SIZE
#define FOUND_SIZE(n, ...) (THIS_SIZE ? (n) != THIS_SIZE || (__VA_ARGS__) : (n) >= 1 && (n) <= MOST_CODE_BITS)
#else
#define FOUND_SIZE(n, ...) (__VA_ARGS__)
#endif
/* Proof: cases THIS_SIZE:16 */
static void
codeword_found(const PrefixCode *c, uint32_t next)
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && CODE_RIGHT(c) && c->count > 1)
	needs(ITS_CODE(c) && CODES_COMPLETE)
	writes()
	gives(FOUND_SIZE((int) (says_codeword(c, next) >> 16), \
		BEGINS_WITH(LOWEST(next, MOST_CODE_BITS), (int) (says_codeword(c, next) & 0xffff), (int) (says_codeword(c, next) >> 16))))
)
{
	const uint32_t found = says_codeword(c, next);
#define CODE_BEGINS(x, n) (code_begins((n) + !(n)), 1)
	(void) ALL_LENGTHS(CODE_BEGINS, 0);
#undef CODE_BEGINS
	if (found >> 16 >= 1 && found >> 16 <= MOST_CODE_BITS && any_first[found >> 16] <= REVERSED(next & 0x7fff))
		code_there(next, any_first[found >> 16], found >> 16);
}

/* The same for any code */
/* Proof: z3; cases HIDES_CODEWORDS:1 */
static void
codeword_says(const PrefixCode *c, uint32_t next)
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && CODE_RIGHT(c))
	writes()
	gives(c->count == 1 || !(ITS_CODE(c) && CODES_COMPLETE) || BEGINS_WITH(LOWEST(next, MOST_CODE_BITS), (int) (says_codeword(c, next) & 0xffff), (int) (says_codeword(c, next) >> 16)))
)
{
	if (c->count > 1 && ITS_CODE(c) && CODES_COMPLETE)
		codeword_found(c, next);
}

/* The first table has the entry for these bits, or knows that it is too long. */
/* Proof: z3; choose; cases HIDES_CODEWORDS:1 */
static void
first_says(const uint16_t *table, int bits, const PrefixCode *c, uint32_t next)
PROMISE(
	needs(bits >= 4 && bits <= 10 && object(table, 2 << bits) && object(c, sizeof(PrefixCode)) && CODE_RIGHT(c))
	needs(CODE_CHOSEN(c, next) && SIZES_RIGHT(c) && FIRST_TABLE_RIGHT(table, bits, c))
	writes()
	gives(table[LOWEST(next, bits)] == KNOWN_ENTRY(says_entry(c, next), bits))
)
{
	(void) table, (void) bits, (void) says_entry(c, next);
	codeword_says(c, next);
}

/* The codeword is one of the code, and it has its length. */
/* Proof: z3; choose; cases HIDES_CODEWORDS:1 */
static void
entry_says(const PrefixCode *c, uint32_t next, int alphabet)
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && CODE_RIGHT(c) && alphabet >= 1 && alphabet <= MOST_SYMBOLS)
	needs(CODE_CHOSEN(c, next) && SIZES_RIGHT(c) && IN_ALPHABET(c, alphabet))
	writes()
	gives(says_entry(c, next) >> 4 < (uint32_t) alphabet && (says_entry(c, next) & 15) == (c->count == 1 ? 0 : says_codeword(c, next) >> 16))
)
{
	(void) says_entry(c, next), (void) alphabet;
	codeword_says(c, next);
}

/* Other bits that begin with the same codeword have the same entry. */
/* Proof: z3; choose; cases HIDES_CODEWORDS:1 */
static void
same_entry(const PrefixCode *c, uint32_t next, uint32_t other)
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && CODE_RIGHT(c) && THIS_CODE(c) && SIZES_RIGHT(c))
	needs(choose(any_bits, LOWEST(other, MOST_CODE_BITS)) && choose(any_k, says_codeword(c, next) & 0xffff) && choose(any_n, says_codeword(c, next) >> 16))
	writes()
	gives(!SAME_BITS(next, other, says_entry(c, next) & 15) || says_entry(c, next) == says_entry(c, other))
)
{
	const uint32_t found = says_codeword(c, other), k = found & 0xffff, n = found >> 16;
	(void) says_entry(c, next);
	codeword_says(c, next);
	codeword_says(c, other);
	if (c->count > 1 && n >= 1 && n <= MOST_CODE_BITS)
		no_beginning(LOWEST(other, n), k, n);
}

/* This defines what a code with this number says about these bits. Nobody writes codewords[], and a number belongs to a single code. So it
 * can't be false: there is such a table for each list of codes. */
#define DEFINE_CODEWORD(c, code, bits) __CPROVER_assume(CODEWORD(code, bits) == says_entry(c, bits))
/* Proof: z3; cases HIDES_CODEWORDS:1 */
static void
define_codewords(const PrefixCode *c, uint32_t code, int alphabet)
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && CODE_RIGHT(c) && SIZES_RIGHT(c) && alphabet >= 1 && alphabet <= MOST_SYMBOLS && IN_ALPHABET(c, alphabet))
	needs(HAS_NUMBER(c, code))
	writes()
	gives(!FIFTEEN(any_next) || CODEWORD(code, any_next) == says_entry(c, any_next))
	gives(CODEWORDS_RIGHT(code, alphabet))
)
{
	if (!FIFTEEN(any_next))
		return;
	DEFINE_CODEWORD(c, code, any_next);
	entry_says(c, any_next, alphabet);
	if (!FIFTEEN(any_other))
		return;
	DEFINE_CODEWORD(c, code, any_other);
	same_entry(c, any_next, any_other);
}

void
code_defined(const PrefixCode *c, uint32_t code, int alphabet)
{
	(void) says_entry(c, 0);
	define_codewords(c, code, alphabet);
}

/* So a table from build_first_table() says what the code with this number does. */
/* Proof: z3; cases HIDES_CODEWORDS:1 */
static void
first_defined(const uint16_t *table, int bits, const PrefixCode *c, uint32_t code, int alphabet)
PROMISE(
	needs(bits >= 4 && bits <= 10 && object(table, 2 << bits) && object(c, sizeof(PrefixCode)) && CODE_RIGHT(c))
	needs(SIZES_RIGHT(c) && alphabet >= 1 && alphabet <= MOST_SYMBOLS && IN_ALPHABET(c, alphabet) && FIRST_TABLE_RIGHT(table, bits, c) && HAS_NUMBER(c, code))
	writes()
	gives(CODEWORDS_RIGHT(code, alphabet) && (!FIFTEEN(any_next) || FIRST_SAYS(table, bits, code, any_next)))
)
{
	if (!FIFTEEN(any_next))
		return;
	(void) says_entry(c, any_next);
	define_codewords(c, code, alphabet);
	first_says(table, bits, c, any_next);
}
#endif

/* Proof: z3 */
void
build_first_table(uint16_t *table, int bits, const PrefixCode *c only_proof(, uint32_t code, int alphabet))
{
	if (c->count <= 2)
		fill_entries(table, 1 << bits, c);
	else
		enter_short_codes(table, bits, c);
#ifdef CBMC
	built_from = __CPROVER_POINTER_OFFSET(c);
	if (code != NO_CODE)
		first_defined(table, bits, c, code, alphabet);
#endif
}

#ifdef CBMC
/* If any_k has more than m bits, it comes behind all codewords with m bits. */
/* Proof: z3 */
static void
comes_behind(int m)
PROMISE(
	needs(m >= 1 && m <= MOST_CODE_BITS)
	writes()
	gives(!ANY_CODEWORD || any_n <= m || PLACE(any_ends[m], m) <= PLACE(any_k, any_n))
)
{
	if (any_n > m && any_n <= MOST_CODE_BITS)
		in_order(m, any_n);
}
#endif

/* A codeword with all MOST_CODE_BITS takes one place, and shorter ones take more. So many take these with n bits: */
INLINE int
places(int count, int n)
{
	return (int) ((unsigned) count << (MOST_CODE_BITS - n));
}

/* How many more bits need all codewords from the entry k on which begin with the same FIRST_BITS?
 * The first of them has this length, and only zeros behind these bits. */
/* Proof: z3; parts 5 */
static int
more_bits(const PrefixCode *c, int k, int length)
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && c->count > 1 && CODE_RIGHT(c))
	needs(length > FIRST_BITS && length <= MOST_CODE_BITS && k >= 0 && k <= MOST_SYMBOLS)
	writes()
	gives(returned >= 1 && returned <= MOST_CODE_BITS - FIRST_BITS)
	gives(!(COMPLETE_LENGTHS(c) && FIRST_OF_TABLE(k, length)) || END_OF_LENGTH(7 + returned) < PLACE(k, length) + TABLE_PLACES)
	gives(!(ITS_CODE(c) && ANY_CODEWORD && FIRST_OF_TABLE(k, length) && PLACE(any_k, any_n) >> (MOST_CODE_BITS - FIRST_BITS) == PLACE(k, length) >> (MOST_CODE_BITS - FIRST_BITS)) ||
		any_n <= FIRST_BITS + returned)
)
{
#ifdef CBMC
	const int known = COMPLETE_LENGTHS(c) && FIRST_OF_TABLE(k, length);
#endif
	int bits = length - FIRST_BITS, free = places(1, FIRST_BITS) - places(c->ends[length] - k, length);
	for (; free > 0 && FIRST_BITS + bits < MOST_CODE_BITS; bits++)
	LOOP(
		writes(bits, free)
		keeps(bits >= 1 && bits <= MOST_CODE_BITS - FIRST_BITS && free >= -MOST_SYMBOLS * 64 && free <= 128 + MOST_SYMBOLS * (256 - (128 >> bits)))
		keeps(!known || free == PLACE(k, length) + (1 << (MOST_CODE_BITS - FIRST_BITS)) - PLACE(any_ends[FIRST_BITS + bits], FIRST_BITS + bits))
		keeps(!known || END_OF_LENGTH(7 + bits) < PLACE(k, length) + TABLE_PLACES)
		lessens(MOST_CODE_BITS - bits)
	)
		free -= places(c->ends[FIRST_BITS + bits + 1] - c->ends[FIRST_BITS + bits], FIRST_BITS + bits + 1);
#ifdef CBMC
	comes_behind(FIRST_BITS + bits);
#endif
	return bits;
}

#ifdef CBMC
/* In the second table from `second` on, the entry at any_at belongs to a codeword that goes on with `code`. */
#define ITS_ENTRY(second, code, more, end) (any_at >= (second) && any_at < (end) && LOWEST(any_at - (second), more) == (int) (code))
#endif

/* Enter a codeword in the second table that starts there, for each value of the bits behind it.
 * The table is for `bits` bits, and the codeword has `more` of them. */
/* Proof: z3 */
INLINE void
enter_long_code(uint16_t *table, int room, int second, int bits, unsigned code, int more, uint16_t entry)
PROMISE(
	needs(room >= 1 << FIRST_BITS && room <= 1 << 12 && object(table, 2 * room))
	needs(more >= 1 && more <= MOST_CODE_BITS - FIRST_BITS && code < 1u << more)
	needs(bits >= 1 && bits <= MOST_CODE_BITS - FIRST_BITS && second >= 1 << FIRST_BITS && second <= room - (1 << bits))
	writes(bytes(table, 2 * room))
	gives(ANY_FIRST(table) == before(ANY_FIRST(table)))
	gives(any_at < 0 || any_at >= room || table[any_at] == (ITS_ENTRY(second, code, more, second + (1 << bits)) ? entry : before(table[any_at])))
)
{
	(void) room;
	for (int i = code; i < 1 << bits; i += 1 << more)
	LOOP(
		writes(i, bytes(table, 2 * room))
		keeps(i >= 0 && i < 1 << 8 && LOWEST(i, more) == (int) code)
		keeps(ANY_FIRST(table) == entered(ANY_FIRST(table)))
		keeps(any_at < 0 || any_at >= room || table[any_at] ==
			(ITS_ENTRY(second, code, more, second + (i < 1 << bits ? i : 1 << bits)) ? entry : entered(table[any_at])))
		lessens((1 << 8) - i)
	)
		table[second + i] = entry;
}

/* The last second table */
typedef struct {
	int start, bits;           /* where it is, and how many bits it is for */
	int first;                 /* the first FIRST_BITS of its codewords, or -1 if there is no table */
	int end;                   /* the next table begins here */
} SecondTable;
#define SECOND_INSIDE(s, room) ((s)->end >= 1 << FIRST_BITS && (s)->end <= (room) && (s)->first >= -1 && (s)->first < 1 << FIRST_BITS && \
	((s)->first < 0 || ((s)->start >= 1 << FIRST_BITS && (s)->bits >= 1 && (s)->bits <= MOST_CODE_BITS - FIRST_BITS && (s)->start <= (s)->end - (1 << (s)->bits))))

#ifdef CBMC
/* Codeword k belongs to the last second table, or that one is complete. */
#define NEAR_TABLE(s, k, length) ((s)->first < 0 ? PLACE(k, length) % TABLE_PLACES == 0 : \
	REVERSED((s)->first) <= PLACE(k, length) && PLACE(k, length) <= REVERSED((s)->first) + TABLE_PLACES)
/* The second table for any_bits is there. */
#define ITS_FIRST LOWEST(any_bits, FIRST_BITS)
#define STARTED(s) ((s)->first >= 0 && REVERSED((s)->first) >= REVERSED(ITS_FIRST))
/* It is the last one or before that, and has room for the codeword, */
#define ROOM_RIGHT(table, s, k) (any_n <= FIRST_BITS || (!STARTED(s) ? any_k >= (k) : \
	ANY_MORE(table) >= 1 && ANY_MORE(table) <= MOST_CODE_BITS - FIRST_BITS && any_n <= FIRST_BITS + ANY_MORE(table) && \
	((s)->first == ITS_FIRST ? ANY_FIRST(table) >> 4 == (s)->start && ANY_MORE(table) == (s)->bits : \
		ANY_FIRST(table) >> 4 >= 1 << FIRST_BITS && (ANY_FIRST(table) >> 4) + (1 << ANY_MORE(table)) <= (s)->start)))
/* which is there after its turn. Short ones are always there. */
#define LONG_RIGHT(table, c, k) (any_n <= FIRST_BITS || any_k >= (k) || any_at != ANY_SECOND(table) || (table)[any_at] + FIRST_BITS == (c)->entries[any_k])
#define SHORT_RIGHT(table, c) (any_n > FIRST_BITS || ANY_FIRST(table) == (c)->entries[any_k])
/* The first k codewords are in the tables. */
#define TABLES_RIGHT(table, s, c, k) (ROOM_RIGHT(table, s, k) && LONG_RIGHT(table, c, k) && SHORT_RIGHT(table, c))

static void
empty_seconds(const SecondTable *s, PaidSeconds *paid)
PROMISE(
	needs(object(paid, sizeof(*paid)))
	needs(object(s, sizeof(*s)) && s->first == -1 && s->end == 256)
	writes(RECORD_PLACEMENT(paid))
	gives(SECOND_PAID(paid, s))
)
{
	*paid = (PaidSeconds) { s->first, s->end };
}
#endif

/* Enter codeword k, which has more than FIRST_BITS bits. Returns 0 if there is no room for a new table. */
/* Proof: closed-tables; z3; parts 5 */
INLINE int
enter_codeword(uint16_t *table, int room, const PrefixCode *c, int k, unsigned code, int length, SecondTable *s only_proof(, int ordered, int known, int fits, PaidSeconds *paid))
PROMISE(
	needs(object(paid, sizeof(*paid)))
	needs(room >= 1 << FIRST_BITS && room <= 1 << 12 && object(table, 2 * room))
	needs(object(c, sizeof(PrefixCode)) && c->count > 1 && CODE_RIGHT(c) && object(s, sizeof(*s)) && SECOND_INSIDE(s, room))
	needs(length > FIRST_BITS && length <= MOST_CODE_BITS && k >= 0 && k < MOST_SYMBOLS && code < 1u << length)
	needs(ordered == COMPLETE_LENGTHS(c) && known == ANY_ENTRY(c) && fits == LONG_TABLES_FIT(c, room))
	needs(!ordered || (k >= any_ends[length - 1] && k < any_ends[length] && IS_CODE(code, k, length) && NEAR_TABLE(s, k, length)))
	needs(!known || TABLES_RIGHT(table, s, c, k))
	needs(!fits || SECOND_PAID(paid, s))
	writes(whole(s), bytes(table, 2 * room), RECORD_PLACEMENT(paid))
	gives(!returned || SECOND_INSIDE(s, room))
	gives(!returned || !ordered || NEAR_TABLE(s, k + 1, length))
	gives(!fits || returned)
	gives(!fits || SECOND_PAID(paid, s))
	gives(!returned || !known || ROOM_RIGHT(table, s, k + 1))
	gives(!returned || !known || LONG_RIGHT(table, c, k + 1))
	gives(!returned || !known || SHORT_RIGHT(table, c))
)
{
#ifdef CBMC
	no_beginning(code, k, length);
	if (length < any_n && any_n <= MOST_CODE_BITS)
		in_order(length, any_n);
#endif
	const int first = code & ((1 << FIRST_BITS) - 1);
	if (first != s->first) {
		const int bits = more_bits(c, k, length);
		only_proof(if (fits) prefix_fits(room, PREFIX_OF(first), bits, s->first, s->end, paid, first);)
		*s = (SecondTable) { s->end, bits, first, s->end + (1 << bits) };
		if (s->end > room)
			return 0;
		table[first] = s->start << 4 | (FIRST_BITS + bits);
	}
	enter_long_code(table, room, s->start, s->bits, code >> FIRST_BITS, length - FIRST_BITS, c->entries[k] - FIRST_BITS);
	return 1;
}

/* The same with a promise that only looks at the entries of the code */
/* Proof: closed-tables; z3; parts 3 */
INLINE int
enter_codewords(uint16_t *table, int room, const PrefixCode *c)
PROMISE(
	needs(room >= 1 << FIRST_BITS && room <= 1 << 12 && object(table, 2 * room))
	needs(object(c, sizeof(PrefixCode)) && CODE_RIGHT(c))
	writes(bytes(table, 2 * room) ALSO(second_placed))
	gives(!returned || TABLE_RIGHT(table, room, c))
	gives(returned || !ONLY_FIRST_TABLE(c))
	gives(returned || !LONG_TABLES_FIT(c, room))
)
{
	if (c->count <= 2) {
		fill_entries(table, 1 << FIRST_BITS, c);
		return 1;
	}
#ifdef CBMC
	const int known = ANY_ENTRY(c), only_first = ONLY_FIRST_TABLE(c);
	const int ordered = COMPLETE_LENGTHS(c), fits = LONG_TABLES_FIT(c, room);
#endif
	unsigned code = enter_short_codes(table, FIRST_BITS, c);
	SecondTable s = { .first = -1, .end = 1 << FIRST_BITS };
	only_proof(PaidSeconds paid; empty_seconds(&s, &paid);)
	int k = c->ends[FIRST_BITS];
	for (int length = FIRST_BITS + 1; length <= MOST_CODE_BITS; length++)
	LOOP(
		writes(length, k, code, s, paid, bytes(table, 2 * room) ALSO(second_placed))
		keeps(length > FIRST_BITS && length <= MOST_CODE_BITS + 1 && k >= 0 && k <= MOST_SYMBOLS && code < 1u << (length - 1))
		keeps(SECOND_INSIDE(&s, room))
		keeps(!ordered || (k == any_ends[length - 1] && (length > MOST_CODE_BITS || (IS_CODE(code, k, length) && NEAR_TABLE(&s, k, length)))))
		keeps(!fits || SECOND_PAID(&paid, &s))
		keeps(!known || TABLES_RIGHT(table, &s, c, k))
		keeps(!only_first || k == any_ends[MOST_CODE_BITS])
		lessens(MOST_CODE_BITS + 1 - length)
	)
		for (; k < c->ends[length]; k++, code = next_code(code, 1u << length))
		LOOP(
			writes(k, code, s, paid, bytes(table, 2 * room) ALSO(second_placed))
			keeps(k >= 0 && k <= MOST_SYMBOLS && code < 1u << length)
			keeps(SECOND_INSIDE(&s, room))
			keeps(!ordered || (k >= any_ends[length - 1] && k <= any_ends[length] && IS_CODE(code, k, length)))
			keeps(!ordered || NEAR_TABLE(&s, k, length))
			keeps(!fits || SECOND_PAID(&paid, &s))
			keeps(!known || TABLES_RIGHT(table, &s, c, k))
			keeps(!only_first || k == any_ends[MOST_CODE_BITS])
			lessens(MOST_SYMBOLS - k)
		)
			if (!enter_codeword(table, room, c, k, code, length, &s only_proof(, ordered, known, fits, &paid)))
				return 0;
	return 1;
}

#ifdef CBMC
/* The same for a table from build_table() */
/* Proof: z3; choose; cases HIDES_CODEWORDS:1 */
static void
table_found(const uint16_t *table, int room, const PrefixCode *c, uint32_t next)
PROMISE(
	needs(room >= 1 << FIRST_BITS && room <= 1 << 12 && object(table, 2 * room) && object(c, sizeof(PrefixCode)) && CODE_RIGHT(c))
	needs(CODE_CHOSEN(c, next) && choose(any_at, FOUND_PLACE(table, next)) && SIZES_RIGHT(c) && TABLE_RIGHT(table, room, c))
	writes()
	gives(FOUND_SAYS(table, room, says_entry(c, next), next))
)
{
	(void) table, (void) room, (void) says_entry(c, next);
	codeword_says(c, next);
}

/* Proof: z3; cases HIDES_CODEWORDS:1 */
static void
table_defined(const uint16_t *table, int room, const PrefixCode *c, uint32_t code, int alphabet)
PROMISE(
	needs(room >= 1 << FIRST_BITS && room <= 1 << 12 && object(table, 2 * room) && object(c, sizeof(PrefixCode)) && CODE_RIGHT(c))
	needs(SIZES_RIGHT(c) && alphabet >= 1 && alphabet <= MOST_SYMBOLS && IN_ALPHABET(c, alphabet) && TABLE_RIGHT(table, room, c) && HAS_NUMBER(c, code))
	writes()
	gives(CODEWORDS_RIGHT(code, alphabet) && (!FIFTEEN(any_next) || TABLE_SAYS(table, room, code, any_next)))
)
{
	if (!FIFTEEN(any_next))
		return;
	(void) says_entry(c, any_next);
	define_codewords(c, code, alphabet);
	table_found(table, room, c, any_next);
}
#endif

/* Proof: z3 */
int
build_table(uint16_t *table, int room, const PrefixCode *c only_proof(, uint32_t code, int alphabet))
{
	const int built = enter_codewords(table, room, c);
#ifdef CBMC
	if (built && code != NO_CODE)
		table_defined(table, room, c, code, alphabet);
#endif
	return built;
}

#ifdef CBMC
/* So find_entry() gives the symbol and the length of the codeword that any bits begin with, whatever follows it. */
/* Proof: z3 */
uint32_t
found_entry(const uint16_t *table, int room, const PrefixCode *c, uint32_t next)
PROMISE(
	needs(room >= 1 << FIRST_BITS && room <= 1 << 12 && object(table, 2 * room))
	needs(object(c, sizeof(PrefixCode)) && CODE_RIGHT(c) && TABLE_RIGHT(table, room, c))
	needs(LOWEST(next, MOST_CODE_BITS) == any_bits && (ANY_MORE(table) <= 0 || any_at == ANY_SECOND(table)) && (c->count > 1 || (c->entries[0] & 15) == 0))
	writes()
	gives(c->count == 1 ? returned == c->entries[0] : !ANY_ENTRY(c) || returned == c->entries[any_k])
)
{
	return find_entry(table, room, next);
}
#endif

/* ---- Bits ---- */

#ifdef CBMC
/* next_bits() has the bits of the data from `at` on in their order, and zeros behind the data. */
int
bit_of_file(const uint8_t *data, uint32_t size, uint32_t at, int i)
PROMISE(
	needs(size <= 1 << 28 && object(data, size) && at <= UINT32_MAX - 56 && i >= 0 && i <= 56)
	/* If it comes from the copy, it is in this byte. */
	needs(any_last == (int) ((size < LAST_BYTES ? size : LAST_BYTES) - (size > at / 8 ? size - at / 8 : 0) + (at % 8 + i) / 8))
	writes()
	gives(returned == ((at + i) / 8 < size ? data[(at + i) / 8] >> (at + i) % 8 & 1 : 0))
)
{
	Vp8lBits b;
	start_bits(&b, data, size);
	b.at = at;
	return next_bits(&b) >> i & 1;
}
#endif

/* ---- Lengths ---- */

enum { LENGTH_BITS = 7 };         /* The codewords for lengths have so many bits at most. */

#ifdef CBMC
/* So many codewords have each length. */
#define ITS_NUMBER(numbers, n) ((n) == 0 ? c->ends[0] == 0 : c->ends[n] == c->ends[(n) - ((n) > 0)] + (numbers)[n])
/* The next codeword of each length is among those with this length, and at first it is the first one. */
#define NEXT_BEGINS(c, n) (next[n] == (c)->ends[(n) - ((n) > 0)])
#define NEXT_THERE(c, n) (next[n] >= 0 && next[n] <= (c)->ends[n])
#define NEXT_INSIDE(c, n) (next[n] >= (c)->ends[(n) - ((n) > 0)] && next[n] <= (c)->ends[n])
/* So many are missing. */
#define MISSING(n) (c->ends[n] - next[n])
#define ALL_MISSING (MISSING(0) + MISSING(1) + MISSING(2) + MISSING(3) + MISSING(4) + MISSING(5) + MISSING(6) + MISSING(7) + \
	MISSING(8) + MISSING(9) + MISSING(10) + MISSING(11) + MISSING(12) + MISSING(13) + MISSING(14) + MISSING(15))
#define CODE_RISES(c, n) ((n) == 0 ? (c)->ends[0] == 0 : (c)->ends[(n) - ((n) > 0)] <= (c)->ends[n])
/* The same for the lengths below i, whose last codeword ends at `end` */
#define BEGINS_BELOW(i, n) ((n) >= (i) || NEXT_BEGINS(c, n))
#define NUMBER_BELOW(i, n) ((n) >= (i) || ITS_NUMBER(numbers, n))
#define RISES_BELOW(i, n) ((n) >= (i) || (CODE_RISES(c, n) && c->ends[n] >= 0 && c->ends[n] <= end))
/* Codewords with n bits come behind those with m bits. */
/* Proof: z3 */
static void
come_apart(const PrefixCode *c, int m, int n)
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && ALL_LENGTHS(CODE_RISES, c))
	writes()
	gives(m < 0 || m >= n || n > MOST_CODE_BITS || c->ends[m] <= c->ends[n - 1])
)
{
	(void) c;
	(void) m;
	(void) n;
}

/* If none is missing, all are there. */
#define ALL_THERE(c, n) (next[n] == (c)->ends[n])
static void
nothing_missing(const PrefixCode *c, const int next[MOST_CODE_BITS + 1])
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && object(next, sizeof(int) * (MOST_CODE_BITS + 1)))
	needs(ALL_LENGTHS(END_INSIDE, c) && ALL_LENGTHS(NEXT_THERE, c) && ALL_MISSING == 0)
	writes()
	gives(ALL_LENGTHS(ALL_THERE, c))
)
{
	(void) c;
	(void) next;
}

/* So many of the first j entries have the length any_n. Nobody writes these numbers: this is a definition for a list
 * whose entries never change once they are there. The number for j + 1 follows from the one for j, and the proofs assume
 * that for each entry that they come across. It can't be false, because such numbers exist for each list: see
 * counted_exists in Spec/Codewords.lean. No promise says anything about COUNTED() of two different lists. */
extern int its_counted[MOST_SYMBOLS + 1];
#define COUNTED(j) its_counted[j]
#define DEFINE_COUNTED(list, j) __CPROVER_assume(COUNTED(0) == 0 && COUNTED((j) + 1) == COUNTED(j) + (((list)[j] & 15) == any_n))
/* There are never more than entries. */
#define COUNTED_INSIDE(j) (COUNTED(j) >= 0 && COUNTED(j) <= (j))
/* its_numbers[] gets these numbers. */
#define TAKE_NUMBER(numbers, n) ((its_numbers[n] = (numbers)[n]), 1)
/* There are never more of them before an entry than in the whole list. */
/* Proof: z3 */
static void
counted_rises(const uint16_t *entries, int from, int count)
PROMISE(
	needs(count >= 0 && count <= MOST_SYMBOLS && object(entries, 2 * count) && from >= 0 && from <= count && COUNTED_INSIDE(from))
	writes()
	gives(COUNTED(from) <= COUNTED(count))
)
{
	for (int j = from; j < count; j++)
	LOOP(
		writes(j)
		keeps(j >= from && j <= count && COUNTED(j) >= COUNTED(from) && COUNTED_INSIDE(j))
		lessens(count - j)
	)
		DEFINE_COUNTED(entries, j);
}

/* A list has the symbols below said.next in their usual order, each one once, with the lengths in the file. This is
 * about its entry k. */
#define ENTRY_RIGHT(entries, k) ENTRY_RIGHT_IF(any_s, entries, k)
#define ENTRY_RIGHT_IF(s, entries, k) (((entries)[k] & 15) >= 1 && (entries)[k] >> 4 < said.next && FROM_FILE_IF(s, (entries)[k] >> 4, (entries)[k] & 15) && \
	((k) < 1 || (entries)[(k) - 1] >> 4 < (entries)[k] >> 4))
#define LIST_RIGHT(entries, count) (any_i < 0 || any_i >= (count) || ENTRY_RIGHT(entries, any_i))
/* Symbol any_s is in the list if it has a length. */
#define LIST_COMPLETE(entries, count) (said.length >= 0 && said.length <= MOST_CODE_BITS && LIST_HAS_IT(entries, count))
#define LIST_HAS_IT(entries, count) (any_s < 0 || any_s >= said.next || said.length == 0 || \
	(its_index >= 0 && its_index < (count) && (entries)[its_index] == (any_s << 4 | said.length)))
/* What is true for any entry of a list is true for this one. The symbol s is any_s, which isn't chosen here. */
/* Proof: choose */
static void
entry_right(const uint16_t *entries, int count, int i, int s)
PROMISE(
	needs(count >= 0 && count <= MOST_SYMBOLS && object(entries, 2 * count) && i >= 0 && i < count && choose(any_i, i))
	needs(LIST_RIGHT(entries, count) && s == any_s)
	writes()
	gives(ENTRY_RIGHT_IF(s, entries, i))
)
{
	(void) entries, (void) count, (void) i, (void) s;
}

/* If each length has room for another codeword, this one has. */
/* Proof: choose */
static void
room_left(int n, int room)
PROMISE(
	needs(choose(any_n, n) && (n != any_n || room > 0))
	writes()
	gives(room > 0)
)
{
	(void) n, (void) room;
}
#endif

/* There are so many codewords of each length. Where do they begin and end? Returns whether
 * they are a complete code with so many symbols. */
/* Proof: z3 */
INLINE int
add_lengths(PrefixCode *c, int next[MOST_CODE_BITS + 1], const int numbers[MOST_CODE_BITS + 1], int count)
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && object(next, sizeof(int) * (MOST_CODE_BITS + 1)))
	needs(object(numbers, sizeof(int) * (MOST_CODE_BITS + 1)) && NUMBERS(MOST_SYMBOLS) && count <= MOST_SYMBOLS)
	writes(bytes(c->ends, sizeof(c->ends)), whole(next))
	gives(ALL_LENGTHS(NEXT_BEGINS, c))
	gives(ALL_LENGTHS(ITS_NUMBER, numbers))
	gives(!returned || (count >= 1 && c->ends[MOST_CODE_BITS] == count && ALL_LENGTHS(CODE_RISES, c) && ALL_LENGTHS(END_INSIDE, c)))
	gives(!returned || !(ITS_CODE(c) && ALL_LENGTHS(NEXT_FIRST, 0)) || CODES_COMPLETE)
	gives(returned || !ACCEPTABLE(numbers, count))
)
{
#ifdef CBMC
	const int known = ALL_LENGTHS(ENDS_RISE, 0) && any_ends[MOST_CODE_BITS] <= MOST_SYMBOLS && ALL_LENGTHS(ANY_NUMBER, numbers) && ALL_LENGTHS(NEXT_FIRST, 0);
#endif
	int end = 0, space = 0;
	next[0] = c->ends[0] = 0;
	for (int i = 1; i <= MOST_CODE_BITS; i++)
	LOOP(
		writes(i, end, space, bytes(c->ends, sizeof(c->ends)), whole(next))
		keeps(i >= 1 && i <= MOST_CODE_BITS + 1 && end >= 0 && end <= (i - 1) * MOST_SYMBOLS && end == c->ends[i - 1])
		keeps(space >= 0 && space <= MOST_SYMBOLS * ((1 << (i - 1)) - 1) && (end > 0 || space == 0))
		keeps(ALL_LENGTHS(BEGINS_BELOW, i))
		keeps(ALL_LENGTHS(NUMBER_BELOW, i))
		keeps(ALL_LENGTHS(RISES_BELOW, i))
		/* The first codeword of the next length, and in the end the place behind the last one of all */
		keeps(!known || (end == any_ends[i - 1] && space << (16 - i) == (i <= MOST_CODE_BITS ? any_first[i < 16 ? i : 0] :
			any_first[MOST_CODE_BITS] + any_ends[MOST_CODE_BITS] - any_ends[MOST_CODE_BITS - 1])))
		lessens(MOST_CODE_BITS + 1 - i)
	)
	{
		next[i] = end;
		c->ends[i] = end += numbers[i];
		space = 2 * space + numbers[i];
	}
	return space == 1 << MOST_CODE_BITS && end == count;
}

/* The place for the next codeword with n bits. So many are `missing` before that, and one less then. */
#define ONE_TAKEN(x, m) (next[m] == before(next[m]) + ((m) == n))
#ifndef THIS_LENGTH
#define THIS_LENGTH n
#endif
/* Proof: z3; cases THIS_LENGTH:16 */
INLINE int
take_place(const PrefixCode *c, int next[MOST_CODE_BITS + 1], int n, int missing)
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && object(next, sizeof(int) * (MOST_CODE_BITS + 1)) && n >= 0 && n <= MOST_CODE_BITS)
	needs(ALL_LENGTHS(END_INSIDE, c) && ALL_LENGTHS(NEXT_THERE, c))
	needs(n == THIS_LENGTH && ALL_MISSING == missing)
	writes(whole(next))
	gives(returned == before(next[n]) && ALL_LENGTHS(ONE_TAKEN, 0))
	gives(ALL_MISSING == missing - 1)
)
{
	(void) c;
	(void) missing;
	return next[n]++;
}

#ifdef CBMC
/* The first codewords of each length are there: does codeword k, with n bits, belong to them? */
#define FILLED(k, n) ((n) >= 1 && (n) <= MOST_CODE_BITS && (k) >= c->ends[(n) - ((n) > 0)] && (k) < next[n])
#define NEXT_FILLED (any_k < MOST_SYMBOLS && FILLED(any_k + 1, any_n))
#define LAST_SYMBOL(i) ((i) > 0 ? entries[(i) - 1] >> 4 : -1)
#endif
/* Sort the entries by their lengths, and check whether they are a complete code. There
 * are so many of each length. */
/* Proof: separate */
static int
complete(PrefixCode *c, const uint16_t *entries, int count, const int numbers[MOST_CODE_BITS + 1])
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && count >= 0 && count <= MOST_SYMBOLS && object(entries, 2 * count))
	needs(object(numbers, sizeof(int) * (MOST_CODE_BITS + 1)) && NUMBERS(MOST_SYMBOLS))
	needs(said.next >= 0 && said.next <= MOST_SYMBOLS && LIST_RIGHT(entries, count))
	needs(LIST_COMPLETE(entries, count))
	needs(!ANY_LENGTH || numbers[any_n] == COUNTED(count))
	writes(bytes(c, sizeof(PrefixCode)), its_place)
	gives(!returned || CODE_RIGHT(c))
	gives(!returned || CODE_SORTED(c))
	gives(!returned || NEVER_TWICE(c))
	gives(!returned || IN_ALPHABET(c, said.next))
	/* All lengths come from the file, and all of those are there. */
	gives(!returned || EACH_FROM_FILE(c))
	gives(!returned || ALL_FROM_FILE(c, said.next))
	gives(!returned || c->count == 1 || ALL_LENGTHS(ITS_NUMBER, numbers))
	/* It accepts each complete code. */
	gives(returned || (count != 1 && !ACCEPTABLE(numbers, count)))
)
{
	int next[MOST_CODE_BITS + 1];
	const int good = add_lengths(c, next, numbers, count);
	c->count = count;
	if (count == 1) {
#ifdef CBMC
		entry_right(entries, count, 0, any_s);
#endif
		c->entries[0] = entries[0] & ~15;
		return 1;
	}
	if (!good)
		return 0;
#ifdef CBMC
	__CPROVER_assume(COUNTED(0) == 0);
#endif
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, its_place, whole(next), bytes(c->entries, sizeof(c->entries)))
		keeps(i >= 0 && i <= count && ALL_LENGTHS(NEXT_INSIDE, c))
		keeps(ALL_MISSING == count - i)
		keeps(COUNTED_INSIDE(i) && (!ANY_LENGTH || next[any_n] - c->ends[any_n - 1] == COUNTED(i)))
		/* The symbols that are there are in front of the next one in the list. */
		keeps(!FILLED(any_k, any_n) || ((c->entries[any_k] & 15) == any_n && c->entries[any_k] >> 4 <= LAST_SYMBOL(i) && c->entries[any_k] >> 4 < said.next && FROM_FILE(c->entries[any_k] >> 4, any_n)))
		keeps(!NEXT_FILLED || !FILLED(any_k, any_n) || c->entries[any_k] >> 4 < c->entries[any_k + 1] >> 4)
		keeps(!NEXT_FILLED || !FILLED(any_k, any_n) || c->entries[any_k + 1] >> 4 <= LAST_SYMBOL(i))
		keeps(!FILLED(any_l, any_m) || c->entries[any_l] >> 4 <= LAST_SYMBOL(i))
		keeps(!FILLED(any_k, any_n) || !FILLED(any_l, any_m) || any_k == any_l || c->entries[any_k] >> 4 != c->entries[any_l] >> 4)
		keeps(any_s < 0 || any_s >= said.next || said.length == 0 || its_index >= i ||
			(FILLED(its_place, said.length) && c->entries[its_place] == (any_s << 4 | said.length)))
		lessens(count - i)
	)
	{
#ifdef CBMC
		entry_right(entries, count, i, any_s);
#endif
		const int n = entries[i] & 15, at = take_place(c, next, n, count - i);
#ifdef CBMC
		DEFINE_COUNTED(entries, i);
		counted_rises(entries, i + 1, count);
		room_left(n, c->ends[n] - at);
#endif
		/* This doesn't happen, because there are as many as were counted. */
		if (at >= c->ends[n])
			return 0;
#ifdef CBMC
		const int its_n = its_index < i ? said.length : 0;
		come_apart(c, n, any_n);
		come_apart(c, any_n, n);
		come_apart(c, n, any_m);
		come_apart(c, any_m, n);
		come_apart(c, n, its_n);
		come_apart(c, its_n, n);
		if (i == its_index)
			its_place = at;
#endif
		c->entries[at] = entries[i];
	}
#ifdef CBMC
	nothing_missing(c, next);
#endif
	return 1;
}

/* What the next symbol says: so many symbols have this length. */
typedef struct {
	int run, length;
} Lengths;

/* RFC 9649, 3.7.2.1.2: a length, the last one that isn't zero (or 8 at the beginning) 3 to 6 times (16), or no codeword 3 to 10 times (17) or 11 to
 * 138 times (18). `next` has the next bits, and `table` the code for these symbols. */
INLINE Lengths
next_lengths(uint32_t next, const uint16_t *table, int last, int *taken)
{
	const uint32_t entry = table[next & ((1 << LENGTH_BITS) - 1)], symbol = entry >> 4, size = entry & 15;
	if (symbol < 16) {
		*taken = size;
		return (Lengths) { 1, symbol };
	}
	const int more = symbol == 16 ? 2 : symbol == 17 ? 3 : 7;
	*taken = size + more;
	return (Lengths) { (symbol == 18 ? 11 : 3) + (next >> size & ((1 << more) - 1)), symbol == 16 ? last : 0 };
}

#ifdef CBMC
/* No codeword is longer than the bits that the table for the lengths has. */
/* Proof: z3; choose; cases HIDES_CODEWORDS:1 */
static void
entry_short(const PrefixCode *c, uint32_t next)
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && CODE_RIGHT(c) && CODE_CHOSEN(c, next) && SIZES_RIGHT(c))
	needs(c->count == 1 || c->ends[LENGTH_BITS] == c->ends[MOST_CODE_BITS])
	writes()
	gives((says_entry(c, next) & 15) <= LENGTH_BITS)
)
{
	(void) says_entry(c, next);
	codeword_says(c, next);
}

/* The table has what the document says about these bits, whatever follows them. */
/* Proof: z3; cases HIDES_CODEWORDS:1 */
static void
table_says(const uint16_t *table, const PrefixCode *c, uint32_t next)
PROMISE(
	needs(object(table, 2 << LENGTH_BITS) && object(c, sizeof(PrefixCode)) && CODE_RIGHT(c))
	needs(c->count == 1 || c->ends[LENGTH_BITS] == c->ends[MOST_CODE_BITS])
	needs(CODE_SORTED(c) && IN_ALPHABET(c, 19) && FIRST_TABLE_RIGHT(table, LENGTH_BITS, c))
	writes()
	gives(table[LOWEST(next, LENGTH_BITS)] == says_entry(c, next) && says_entry(c, next) >> 4 < 19)
)
{
	(void) table, (void) says_entry(c, next);
	first_says(table, LENGTH_BITS, c, next);
	entry_says(c, next, 19);
	entry_short(c, next);
}

/* The old entries are still there, and the new symbols from i on are behind them. */
#define APPENDED(old, k, n, i, run, length) ((k) < 0 || (k) >= (n) + (run) || entries[k] == ((k) < (n) ? old(entries[k]) : ((i) + (k) - (n)) << 4 | (length)))
#endif

/* Append `run` symbols from i on with the same length to a list of n entries. */
/* Proof: z3 */
INLINE void
append_run(uint16_t *entries, int n, int i, int run, int length)
PROMISE(
	needs(object(entries, 2 * MOST_SYMBOLS) && n >= 0 && n <= i && run >= 1 && run <= MOST_SYMBOLS && i <= MOST_SYMBOLS - run && length >= 1 && length <= 15)
	needs(COUNTED_INSIDE(n))
	writes(bytes(entries, 2 * MOST_SYMBOLS))
	gives(APPENDED(before, any_i, n, i, run, length))
	gives(APPENDED(before, any_i - (any_i > 0), n, i, run, length))
	gives(APPENDED(before, its_index, n, i, run, length))
	gives(APPENDED(before, n + run - 1, n, i, run, length))
	gives(COUNTED(n + run) == COUNTED(n) + (length == any_n ? run : 0))
)
{
	for (int k = 0; k < run; k++)
	LOOP(
		writes(k, bytes(entries, 2 * MOST_SYMBOLS))
		keeps(k >= 0 && k <= run)
		keeps(APPENDED(entered, any_i, n, i, k, length))
		keeps(APPENDED(entered, any_i - (any_i > 0), n, i, k, length))
		keeps(APPENDED(entered, its_index, n, i, k, length))
		keeps(APPENDED(entered, n + run - 1, n, i, k, length))
		keeps(COUNTED(n + k) == COUNTED(n) + (length == any_n ? k : 0))
		lessens(run - k)
	)
	{
		entries[n + k] = (i + k) << 4 | length;
#ifdef CBMC
		DEFINE_COUNTED(entries, n + k);
#endif
	}
}

#define SAME_LENGTH(list, k, end) ((k) < 0 || (k) >= (end) || (list)[k] == ((k) << 4 | length))
#define SAME_LANE(j) ((uint16_t) entries.h[j] == (uint16_t) ((i + (j)) << 4 | length))
/* List the first symbols, all with this length. The rest of the last eight changes, too. */
/* Proof: z3; values */
INLINE void
list_first(uint16_t *list, int count, int length)
PROMISE(
	needs(object(list, 2 * MOST_SYMBOLS) && count >= 0 && count <= MOST_SYMBOLS && length >= 1 && length <= MOST_CODE_BITS)
	writes(bytes(list, 2 * MOST_SYMBOLS))
	gives(SAME_LENGTH(list, any_s, count))
	gives(SAME_LENGTH(list, any_k, count))
	gives(any_k < 0 || any_k >= count || SAME_LENGTH(list, any_k + 1, count))
	gives(SAME_LENGTH(list, any_l, count))
)
{
	vec entries = wasm_i16x8_add(wasm_i16x8_const(0, 16, 32, 48, 64, 80, 96, 112), wasm_i16x8_splat(length));
	for (int i = 0; i < count; i += 8)
	LOOP(
		writes(i, entries, bytes(list, 2 * MOST_SYMBOLS))
		keeps(i >= 0 && i < count + 8 && i % 8 == 0)
		keeps(SAME_LANE(0) && SAME_LANE(1) && SAME_LANE(2) && SAME_LANE(3) && SAME_LANE(4) && SAME_LANE(5) && SAME_LANE(6) && SAME_LANE(7))
		keeps(SAME_LENGTH(list, any_s, i))
		keeps(SAME_LENGTH(list, any_k, i))
		keeps(any_k < 0 || any_k >= count || SAME_LENGTH(list, any_k + 1, i))
		keeps(SAME_LENGTH(list, any_l, i))
		lessens(count + 8 - i)
	)
	{
		wasm_v128_store(list + i, entries);
		entries = wasm_i16x8_add(entries, wasm_i16x8_splat(8 << 4));
	}
}

/* The first symbols, at least two of them, have codewords with this length. */
/* Proof: z3; unwind same_lengths.0:17 */
static int
same_lengths(PrefixCode *c, int count, int length)
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && count >= 2 && count <= MOST_SYMBOLS && length >= 1 && length <= MOST_CODE_BITS)
	writes(bytes(c, sizeof(PrefixCode)))
	gives(returned == (count == 1 << length))
	gives(!returned || (c->count == count && CODE_RIGHT(c)))
	gives(!returned || CODE_SORTED(c))
	gives(!returned || (NEVER_TWICE(c) && IN_ALPHABET(c, count)))
	gives(!returned || SAME_LENGTH(c->entries, any_s, count))
	gives(!returned || !ANY_PLACE(c, 0) || c->entries[any_k] == (any_k << 4 | length))
)
{
	if (count != 1 << length)
		return 0;
	c->count = count;
	for (int i = 0; i <= MOST_CODE_BITS; i++)
		c->ends[i] = i < length ? 0 : count;
	list_first(c->entries, count, length);
	return 1;
}

#ifdef CBMC
/* These are the lengths that complete() may refuse. */
#define NOTE_NUMBERS(step) ((void) ALL_LENGTHS(TAKE_NUMBER, numbers), its_count = n, its_step = (step))
/* The reader has the same as the document after i symbols, n of which have a codeword. */
#define SAME_LIST(i, n) (said.next == (i) && LIST_RIGHT(entries, n) && LIST_COMPLETE(entries, n) && ((n) == 0 || entries[(n) - 1] >> 4 < (i)) && \
	said.symbols == (n) && said.number >= 0 && said.number <= (i) && (!ANY_LENGTH || said.number == numbers[any_n]))
#define SAME_COUNT(n) (COUNTED_INSIDE(n) && (!ANY_LENGTH || numbers[any_n] == COUNTED(n)))
#endif

/* The code for the lengths of the main one. Its own lengths come in this order. */
static const uint8_t order[19] = { 17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
#ifdef CBMC
#define SMALL(sizes, n) ((sizes)[n] <= LENGTH_BITS)
#define IS_ZERO(sizes, n) ((sizes)[n] == 0)
#define SIZES_ZERO (ALL_LENGTHS(IS_ZERO, sizes) && IS_ZERO(sizes, 16) && IS_ZERO(sizes, 17) && IS_ZERO(sizes, 18))
#define SIZES_SMALL (ALL_LENGTHS(SMALL, sizes) && SMALL(sizes, 16) && SMALL(sizes, 17) && SMALL(sizes, 18))
#define NONE_BEHIND(most, n) ((n) <= (most) || numbers[n] == 0)
#endif
#ifdef CBMC
/* What is true for the length of any symbol is true for this one. */
#define SIZE_RIGHT(b, at, s) ((s) < 0 || (s) >= 19 || sizes[s] == FIRST_LENGTH(b, at, s))
/* Proof: separate; choose */
static void
size_right(const Vp8lBits *b, uint32_t at, const uint8_t *sizes, int i)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(sizes, 19) && i >= 0 && i < 19 && choose(any_s, i))
	needs(SIZE_RIGHT(b, at, any_s))
	writes()
	gives(SIZE_RIGHT(b, at, i))
)
{
	(void) bits_from(b, at), (void) sizes, (void) i;
}

/* The document gives symbol i its length, and the reader has the same one. */
/* Proof: separate */
static void
says_size(const Vp8lBits *b, uint32_t at, const uint8_t *sizes, int i)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(sizes, 19) && i >= 0 && i < 19 && SIZE_RIGHT(b, at, any_s))
	needs(said.from == at && said.next == i && said.left == 19 - i && said.number >= 0 && said.number <= i && said.symbols >= 0 && said.symbols <= i)
	writes(said.next, said.left, said.length, said.number, said.symbols)
	gives(said.next == i + 1 && said.left == 18 - i && said.length == (any_s == i ? sizes[i] : before(said.length)))
	gives(said.number == before(said.number) + (sizes[i] == any_n) && said.symbols == before(said.symbols) + (sizes[i] != 0))
)
{
	size_right(b, at, sizes, i);
	says_first(b);
}

/* The prover leaves out functions that only promises call. So this calls them once, where the pointers are simple. */
#define KEEP_BITS(b) ((void) bits_from(b, 0))

/* These bits, for proofs that only have to know that they are the same ones */
/* Proof: separate */
static int
bits_there(const Vp8lBits *b, uint32_t at, int count)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && count >= 1 && count <= 16)
	writes()
	gives(returned == BITS_THERE(b, at, count))
)
{
	return BITS_THERE(b, at, count);
}
#endif

/* The same as take_bits(). A proof that takes some bits several times doesn't have to look at the pointers each time then.
 * Proof: separate */
INLINE int
take_number(Vp8lBits *b, int count)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && count >= 1 && count <= 16)
	writes(b->at)
	gives(b->at == before(b->at) + count && returned == BITS_THERE(b, before(b->at), count) && returned >= 0 && returned < 1 << count)
)
{
	return take_bits(b, count);
}

/* The lengths of the first code that the file has. In proofs, `its` is the one of symbol any_s, and `its_order` others are
 * in front of it. Proof: separate */
INLINE void
read_sizes_there(Vp8lBits *b, uint8_t *sizes, int count, int its_order, int its)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(sizes, 19) && SIZES_ZERO && count >= 4 && count <= 19)
	needs(any_s < 0 || any_s >= 19 || (its_order == length_places[any_s] && its == BITS_THERE(b, b->at + 3 * its_order, 3)))
	writes(b->at, bytes(sizes, 19))
	gives(b->at == before(b->at) + 3 * count && SIZES_SMALL)
	gives(any_s < 0 || any_s >= 19 || sizes[any_s] == (its_order < count ? its : 0))
)
{
	(void) its_order, (void) its;
#ifdef CBMC
	KEEP_BITS(b);
#endif
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, b->at, bytes(sizes, 19))
		keeps(i >= 0 && i <= count && SIZES_SMALL && b->at == entered(b->at) + 3 * i)
		keeps(any_s < 0 || any_s >= 19 || sizes[any_s] == (its_order < i ? its : 0))
		lessens(count - i)
	)
		sizes[order[i]] = take_number(b, 3);
}

/* How long the codewords of the first code are. The first bits say how many of these lengths the file has.
 * Proof: separate */
INLINE void
read_first_sizes(Vp8lBits *b, uint8_t *sizes)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(sizes, 19) && SIZES_ZERO)
	writes(b->at, bytes(sizes, 19))
	gives(b->at == before(b->at) + 4 + 3 * (4 + BITS_THERE(b, before(b->at), 4)))
	gives(SIZES_SMALL && SIZE_RIGHT(b, before(b->at), any_s))
)
{
	const int count = 4 + take_number(b, 4);
	int its_order = 0, its = 0;
#ifdef CBMC
	KEEP_BITS(b);
	if (any_s >= 0 && any_s < 19) {
		its_order = length_places[any_s];
		its = bits_there(b, b->at + 3 * its_order, 3);
	}
#endif
	read_sizes_there(b, sizes, count, its_order, its);
}

/* Make the first code of these lengths, which begin at bit `from`. The caller has the room for it. Proof: z3 */
INLINE int
first_code(const Vp8lBits *b, uint32_t from, const uint8_t *sizes, uint16_t *entries, int *numbers, PrefixCode *c)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(sizes, 19) && object(c, sizeof(PrefixCode)))
	needs(object(entries, 2 * 19) && object(numbers, sizeof(int) * (MOST_CODE_BITS + 1)) && ALL_LENGTHS(IS_ZERO, numbers))
	needs(SIZES_SMALL && SIZE_RIGHT(b, from, any_s))
	writes(bytes(entries, 2 * 19), bytes(numbers, sizeof(int) * (MOST_CODE_BITS + 1)), bytes(c, sizeof(PrefixCode)) NOTES)
	/* The symbols 0 to 18 have the lengths which the file has there. */
	gives(said.from == from && said.next == 19)
	gives(!returned || (CODE_RIGHT(c) && CODE_SORTED(c)))
	gives(!returned || (NEVER_TWICE(c) && IN_ALPHABET(c, 19)))
	gives(!returned || EACH_FROM_FILE(c))
	gives(!returned || ALL_FROM_FILE(c, 19))
	gives(returned || FIRST_REFUSED(from))
	/* No codeword has more than 7 bits. */
	gives(!returned || c->count == 1 || c->ends[LENGTH_BITS] == c->ends[MOST_CODE_BITS])
)
{
	int n = 0;
	(void) b, (void) from;
#ifdef CBMC
	KEEP_BITS(b);
	its_index = 0;
	says_start(from, 19);
	__CPROVER_assume(COUNTED(0) == 0);
#endif
	for (int i = 0; i < 19; i++)
	LOOP(
		writes(i, n, its_index, whole(&said), whole(entries), whole(numbers))
		keeps(i >= 0 && i <= 19 && n >= 0 && n <= i && NUMBERS(n) && ALL_LENGTHS(NONE_BEHIND, LENGTH_BITS))
		keeps(SAME_COUNT(n))
		keeps(said.from == from && said.left == 19 - i && SAME_LIST(i, n))
		lessens(19 - i)
	)
	{
#ifdef CBMC
		says_size(b, from, sizes, i);
#endif
		if (sizes[i]) {
#ifdef CBMC
			if (i == any_s)
				its_index = n;
#endif
			entries[n++] = i << 4 | sizes[i];
			numbers[sizes[i]]++;
#ifdef CBMC
			DEFINE_COUNTED(entries, n - 1);
#endif
		}
	}
#ifdef CBMC
	NOTE_NUMBERS(FIRST_LENGTHS);
#endif
	return complete(c, entries, n, numbers);
}

/* Proof: separate */
static int
read_first_lengths(Vp8lBits *b, PrefixCode *c)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b))
	needs(object(c, sizeof(PrefixCode)))
	writes(b->at, bytes(c, sizeof(PrefixCode)) NOTES)
	gives(b->at == before(b->at) + 4 + 3 * (4 + BITS_THERE(b, before(b->at), 4)))
	/* The symbols 0 to 18 have the lengths which the file has there. */
	gives(said.from == before(b->at) && said.next == 19)
	gives(!returned || (CODE_RIGHT(c) && CODE_SORTED(c)))
	gives(!returned || (NEVER_TWICE(c) && IN_ALPHABET(c, 19)))
	gives(!returned || EACH_FROM_FILE(c))
	gives(!returned || ALL_FROM_FILE(c, 19))
	gives(returned || FIRST_REFUSED(before(b->at)))
	/* No codeword has more than 7 bits. */
	gives(!returned || c->count == 1 || c->ends[LENGTH_BITS] == c->ends[MOST_CODE_BITS])
)
{
	uint8_t sizes[19] = { 0 };
	uint16_t entries[19];
	int numbers[MOST_CODE_BITS + 1] = { 0 };
	const uint32_t from = b->at;
#ifdef CBMC
	KEEP_BITS(b);
#endif
	read_first_sizes(b, sizes);
	return first_code(b, from, sizes, entries, numbers, c);
}

#ifdef CBMC
/* If most symbols have the length `only`, and the others none */
#define TAKE_ONLY(only, n) ((its_numbers[n] = (n) == (only) ? most : 0), 1)
#endif

/* Read one number and what belongs to it. In proofs, the program of the document does the same: it has the same number
 * of symbols and the same length, and is at the same bit. It's wrong if there are fewer symbols left. */
#define FITS (returned.run <= before(said.left))
/* Proof: z3; cases OPAQUE:1 */
INLINE Lengths
read_number(Vp8lBits *b, const uint16_t *table, int last, const PrefixCode *c)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(table, 2 << LENGTH_BITS) && object(c, sizeof(PrefixCode)) && CODE_RIGHT(c))
	needs(c->count == 1 || c->ends[LENGTH_BITS] == c->ends[MOST_CODE_BITS])
	needs(CODE_SORTED(c) && IN_ALPHABET(c, 19) && FIRST_TABLE_RIGHT(table, LENGTH_BITS, c))
	needs(!said.wrong && said.at == b->at && said.last == last && last >= 1 && last <= MOST_CODE_BITS && said.most > 0)
	needs(said.next >= 0 && said.left > 0 && said.left <= MOST_SYMBOLS && said.next <= MOST_SYMBOLS - said.left)
	needs(said.number >= 0 && said.number <= said.next && said.symbols >= 0 && said.symbols <= said.next)
	writes(b->at, whole(&said))
	gives(returned.run >= 1 && returned.run <= 138 && returned.length >= 0 && returned.length <= MOST_CODE_BITS)
	gives(said.at == b->at && said.from == before(said.from) && said.limit == before(said.limit) && said.most == before(said.most) - 1)
	gives(said.wrong == !FITS)
	gives(said.next == before(said.next) + (FITS ? returned.run : 0) && said.left == before(said.left) - (FITS ? returned.run : 0))
	gives(said.last == (FITS && returned.length ? returned.length : last))
	gives(said.symbols == before(said.symbols) + (FITS && returned.length ? returned.run : 0))
	gives(said.number == before(said.number) + (FITS && returned.length == any_n ? returned.run : 0))
	gives(said.length == (FITS && any_s >= before(said.next) && any_s < before(said.next) + returned.run ? returned.length : before(said.length)))
)
{
	(void) c;
#ifdef CBMC
	table_says(table, c, next_bits(b));
	says_next(b, c);
#endif
	int taken;
	const Lengths l = next_lengths(next_bits(b), table, last, &taken);
	b->at += taken;
	return l;
}
#undef FITS

/* Put the symbols from i on, which have this length, behind a list of n entries. Returns how many entries there are then.
 * In proofs, the program of the document is behind these symbols already. */
INLINE int
add_symbols(uint16_t *entries, int numbers[MOST_CODE_BITS + 1], int n, int i, Lengths l)
PROMISE(
	needs(object(entries, 2 * MOST_SYMBOLS) && object(numbers, sizeof(int) * (MOST_CODE_BITS + 1)))
	needs(l.run >= 1 && l.run <= MOST_SYMBOLS && l.length >= 0 && l.length <= MOST_CODE_BITS && n >= 0 && n <= i && i <= MOST_SYMBOLS - l.run)
	needs(NUMBERS(n) && SAME_COUNT(n))
	needs(said.next == i + l.run && said.symbols == n + (l.length ? l.run : 0))
	needs(!ANY_LENGTH || said.number == numbers[any_n] + (l.length == any_n ? l.run : 0))
	needs(said.number >= 0 && said.number <= said.next && said.length >= 0 && said.length <= MOST_CODE_BITS)
	needs(n == 0 || entries[n - 1] >> 4 < i)
	needs(LIST_RIGHT(entries, n) && (any_i < 0 || any_i >= n || entries[any_i] >> 4 < i))
	needs(any_s < 0 || any_s >= said.next || (any_s < i ? said.length == 0 || (its_index >= 0 && its_index < n && entries[its_index] == (any_s << 4 | said.length)) :
		said.length == l.length))
	writes(bytes(entries, 2 * MOST_SYMBOLS), whole(numbers), its_index)
	gives(returned == n + (l.length ? l.run : 0) && NUMBERS(returned) && SAME_COUNT(returned))
	gives(SAME_LIST(i + l.run, returned))
)
{
	if (!l.length)
		return n;
#ifdef CBMC
	if (any_s >= i && any_s < i + l.run)
		its_index = n + any_s - i;
#endif
	append_run(entries, n, i, l.run, l.length);
	numbers[l.length] += l.run;
	return n + l.run;
}

/* Read at most so many lengths and repetitions. The code for them is in c, and makes room for the main one. */
/* Proof: z3 */
static int
read_each_length(Vp8lBits *b, PrefixCode *c, int alphabet, int most)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(c, sizeof(PrefixCode)) && CODE_RIGHT(c))
	needs(CODE_SORTED(c) && IN_ALPHABET(c, 19) && (c->count == 1 || c->ends[LENGTH_BITS] == c->ends[MOST_CODE_BITS]))
	needs(alphabet >= DISTANCES && alphabet <= MOST_SYMBOLS && most >= 0)
	writes(b->at, bytes(c, sizeof(PrefixCode)) NOTES)
	gives(!returned || (CODE_RIGHT(c) && CODE_SORTED(c)))
	gives(!returned || (NEVER_TWICE(c) && IN_ALPHABET(c, alphabet)))
	gives(!returned || EACH_FROM_FILE(c))
	gives(!returned || ALL_FROM_FILE(c, alphabet))
	gives(!returned || SAID_ENDS)
	gives(said.from == before(b->at) && said.limit == most)
	gives(returned || NUMBERS_REFUSED)
)
{
	uint16_t table[1 << LENGTH_BITS], entries[MOST_SYMBOLS];
	int numbers[MOST_CODE_BITS + 1] = { 0 }, n = 0;
	build_first_table(table, LENGTH_BITS, c only_proof(, NO_CODE, 19));
#ifdef CBMC
	its_index = 0;
	says_begin(b->at, alphabet, most);
	__CPROVER_assume(COUNTED(0) == 0);
#endif
	for (int i = 0, last = 8; i < alphabet && most--;)
	LOOP(
		writes(i, last, most, n, b->at, whole(entries), whole(numbers), its_index, whole(&said))
		keeps(i >= 0 && i <= alphabet && most >= 0 && n >= 0 && n <= i && last >= 1 && last <= 15 && NUMBERS(n))
		keeps(SAME_COUNT(n))
		keeps(!said.wrong && said.from == entered(said.from) && said.limit == entered(said.limit))
		keeps(said.at == b->at && said.left == alphabet - i && said.last == last && said.most == most)
		keeps(SAME_LIST(i, n))
		/* The symbols that no number has reached have no length. */
		keeps((any_s >= 0 && any_s < i) || said.length == 0)
		lessens(most)
	)
	{
		const Lengths l = read_number(b, table, last, c);
		if (l.run > alphabet - i) {
#ifdef CBMC
			its_step = NUMBERS_BEYOND;
#endif
			return 0;
		}
		if (l.length)
			last = l.length;
		n = add_symbols(entries, numbers, n, i, l);
		i += l.run;
	}
#ifdef CBMC
	NOTE_NUMBERS(MAIN_LENGTHS);
#endif
	return complete(c, entries, n, numbers);
}

#ifdef CBMC
/* The next number, if there is only one length. It takes no bits. */
/* Proof: separate */
static void
says_only(const Vp8lBits *b, const PrefixCode *c, int only)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(c, sizeof(PrefixCode)))
	needs(only >= 1 && only <= MOST_CODE_BITS && c->count == 1 && c->entries[0] == only << 4 && !said.wrong && said.most >= 1 && said.left >= 1)
	needs(said.next >= 0 && said.next <= MOST_SYMBOLS && said.number >= 0 && said.number <= said.next && said.symbols >= 0 && said.symbols <= said.next)
	writes(said.at, said.most, said.wrong, said.length, said.number, said.symbols, said.next, said.left, said.last)
	gives(said.at == before(said.at) && !said.wrong && said.most == before(said.most) - 1 && said.left == before(said.left) - 1)
	gives(said.next == before(said.next) + 1 && said.symbols == before(said.symbols) + 1 && said.number == before(said.number) + (only == any_n))
	gives(said.length == (any_s == before(said.next) ? only : before(said.length)))
)
{
	(void) only;
	says_next(b, c);
}
#endif

/* Proof: z3; parts 12 */
static int
read_lengths(Vp8lBits *b, PrefixCode *c, int alphabet)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b))
	needs(object(c, sizeof(PrefixCode)) && alphabet >= DISTANCES && alphabet <= MOST_SYMBOLS)
	writes(b->at, bytes(c, sizeof(PrefixCode)) NOTES)
	gives(!returned || (CODE_RIGHT(c) && CODE_SORTED(c)))
	gives(!returned || (NEVER_TWICE(c) && IN_ALPHABET(c, alphabet)))
	gives(!returned || EACH_FROM_FILE(c))
	gives(!returned || ALL_FROM_FILE(c, alphabet))
	gives(!returned || SAID_ENDS)
	/* The 0 in front of this code is read already. */
	gives(!returned || LONG_HEADER(b, before(b->at), alphabet))
	gives(returned || LONG_REFUSED(b, before(b->at), alphabet))
)
{
#ifdef CBMC
	KEEP_BITS(b);
#endif
	if (!read_first_lengths(b, c))
		return 0;
	int most = alphabet;         /* lengths and repetitions that follow */
	if (take_number(b, 1)) {
		const int bits = 2 + 2 * take_number(b, 3);
		most = 2 + take_number(b, bits);
		if (most > alphabet) {
#ifdef CBMC
			its_step = LIMIT;
#endif
			return 0;
		}
	}
	/* If there is only one length, no bits follow. So few bytes can have many of such codes. */
	const int only = c->count == 1 ? c->entries[0] >> 4 : 0;
	if (only < 1 || only > MOST_CODE_BITS || most <= 1)
		return read_each_length(b, c, alphabet, most);
#ifdef CBMC
	its_place = any_s;
	says_begin(b->at, alphabet, most);
	for (int i = 0; i < most; i++)
	LOOP(
		writes(i, whole(&said))
		keeps(i >= 0 && i <= most && !said.wrong && said.from == b->at && said.at == b->at && said.limit == most && said.left == alphabet - i && said.most == most - i)
		keeps(said.next == i && said.length == (any_s >= 0 && any_s < i ? only : 0) && said.symbols == i && said.number == (only == any_n ? i : 0))
		lessens(most - i)
	)
		says_only(b, c, only);
	/* In case that this is no complete code */
	(void) ALL_LENGTHS(TAKE_ONLY, only);
	its_count = most;
	its_step = MAIN_LENGTHS;
#endif
	return same_lengths(c, most, only);
}

/* One or two symbols. Those beyond the alphabet don't count. The 1 in front of them is read already. */
/* Proof: z3; unwind read_symbols.0:17 */
static int
read_symbols(Vp8lBits *b, PrefixCode *c, int alphabet)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b))
	needs(object(c, sizeof(PrefixCode)) && alphabet >= DISTANCES && alphabet <= MOST_SYMBOLS)
	writes(b->at, bytes(c, sizeof(PrefixCode)))
	gives(!returned || (CODE_RIGHT(c) && CODE_SORTED(c)))
	gives(!returned || (NEVER_TWICE(c) && IN_ALPHABET(c, alphabet)))
	gives(b->at == SHORT_END(b, before(b->at)))
	gives(!returned || SHORT_FORM(c, SHORT_FIRST(b, before(b->at)), SHORT_SECOND(b, before(b->at)), alphabet))
	gives(returned || NO_SYMBOL(b, before(b->at), alphabet))
)
{
	const int two = take_bits(b, 1), wide = take_bits(b, 1), first = take_bits(b, wide ? 8 : 1), second = two ? (int) take_bits(b, 8) : first;
	const int low = first < second ? first : second, high = first < second ? second : first;
	c->count = 0;
	if (low < alphabet)
		c->entries[c->count++] = low << 4 | 1;
	if (high < alphabet && high != low)
		c->entries[c->count++] = high << 4 | 1;
	for (int i = 0; i <= MOST_CODE_BITS; i++)
		c->ends[i] = i ? c->count : 0;
	if (c->count == 1)
		c->entries[0] &= ~15;
	return c->count != 0;
}

int
read_prefix_code(Vp8lBits *b, PrefixCode *c, int alphabet)
{
	return (take_bits(b, 1) ? read_symbols(b, c, alphabet) : read_lengths(b, c, alphabet)) && !too_far(b);
}
