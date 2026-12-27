/* What the lengths of a code in a lossless WebP file are (RFC 9649, 3.7.2.1.2), for the proofs of ../../vp8l-codes.c.
 *
 * says_next() is readLengths in ../Spec/Vp8l.lean, line by line, and says_first() is the line of readNormalCode with
 * the 19 lengths of the first code. The reader calls them for each number that it reads. The compiler doesn't see that,
 * and nothing else changes these variables. They read all bits and symbols themselves, also if the reader has them. */
#pragma once

static struct {
	uint32_t from, at;                   /* the first bit, and the next one */
	int limit, most;                     /* so many numbers can follow in all, and now */
	int next, left;                      /* the next symbol, and how many there still are */
	int last;                            /* the last length that isn't zero */
	int wrong;                           /* The file is damaged. */
	int length;                          /* of symbol any_s */
	int number, symbols;                 /* so many have the length any_n, and any length */
} said;

static void
says_length(int count, int length)
{
	if (any_s >= said.next && any_s < said.next + count)
		said.length = length;
	said.number += length == any_n ? count : 0;
	said.symbols += length ? count : 0;
	said.next += count;
	said.left -= count;
}

static void
says_start(uint32_t at, int symbols)
{
	said.from = said.at = at;
	said.next = 0;
	said.left = symbols;
	said.wrong = said.length = said.number = said.symbols = 0;
}

/* ---- The first code ---- */

/* So many others are in front of the length of each symbol. distances.mjs compares this with kCodeLengthCodeOrder. */
static const uint8_t length_places[19] = { 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 8, 0, 1 };
/* If the number of lengths is at this bit. Those that aren't there are 0. */
#define FIRST_LENGTH(b, at, s) (length_places[s] < 4 + BITS_THERE(b, at, 4) ? BITS_THERE(b, (at) + 4 + 3 * length_places[s], 3) : 0)

static void
says_first(const Vp8lBits *b)
{
	says_length(1, FIRST_LENGTH(b, said.from, said.next));
}

/* ---- Symbols ---- */

/* The codeword which these bits begin with: its place in the code, and above that its length. The first codeword takes
 * the first of all places for 15 bits, whose highest bit comes first, and each one comes behind the others. */
static uint32_t
says_codeword(const PrefixCode *c, uint32_t bits)
{
	const uint32_t place = REVERSED(bits & 0x7fff);
	uint32_t first = 0, found = 0;
#define CODEWORDS_WITH(n) { \
		const uint32_t before_ = c->ends[(n) - 1], all = ((uint32_t) c->ends[n] - before_) << (MOST_CODE_BITS - (n)); \
		if (!found && place - first < all) \
			found = (uint32_t) (n) << 16 | (before_ + ((place - first) >> (MOST_CODE_BITS - (n)))); \
		first += all; \
	}
	CODEWORDS_WITH(1) CODEWORDS_WITH(2) CODEWORDS_WITH(3) CODEWORDS_WITH(4) CODEWORDS_WITH(5)
	CODEWORDS_WITH(6) CODEWORDS_WITH(7) CODEWORDS_WITH(8) CODEWORDS_WITH(9) CODEWORDS_WITH(10)
	CODEWORDS_WITH(11) CODEWORDS_WITH(12) CODEWORDS_WITH(13) CODEWORDS_WITH(14) CODEWORDS_WITH(15)
#undef CODEWORDS_WITH
	return found;
}

#ifdef HIDES_CODEWORDS
/* With "cases HIDES_CODEWORDS:1", for functions that only use what codeword_says() has proven about it. What is true for any table is
 * also true for the one with these codewords. */
static uint32_t any_codewords[__CPROVER_constant_infinity_uint];
#define says_codeword(c, bits) any_codewords[(uint32_t) (bits) & 0x7fff]
#endif

/* The symbol and the bits that it takes, like an entry. A single one takes none. */
static uint32_t
says_entry(const PrefixCode *c, uint32_t bits)
{
	const uint32_t k = c->count == 1 ? 0 : says_codeword(c, bits) & 0xffff;
	return k < MOST_SYMBOLS ? c->entries[k] : 0;
}
#ifdef OPAQUE
/* With "cases OPAQUE:1", for functions that only pass on that table_says() has the same entry. What is true for any table is also true for
 * the one with these entries, because the code doesn't change meanwhile. */
static uint32_t any_entries[__CPROVER_constant_infinity_uint];
#define says_entry(c, bits) any_entries[(uint32_t) (bits)]
#endif

/* ---- The lengths ---- */

static void
says_begin(uint32_t at, int alphabet, int most)
{
	says_start(at, alphabet);
	said.limit = said.most = most;
	said.last = 8;
}

/* One more number: a symbol of the first code that takes so many bits, and the bits behind it */
static void
says_number(uint32_t symbol, uint32_t size, uint32_t behind)
{
	const uint32_t more = symbol == 16 ? 2 : symbol == 17 ? 3 : symbol == 18 ? 7 : 0;
	const int count = symbol == 16 ? 3 + (behind & 3) : symbol == 17 ? 3 + (behind & 7) : symbol == 18 ? 11 + (behind & 127) : 1;
	const int length = symbol == 16 ? said.last : symbol == 17 || symbol == 18 ? 0 : symbol;
	if (said.left == 0 || said.most == 0)
		said.wrong = 1;                  /* No number follows. */
	else {
		said.at += size + more;
		said.most--;
		if (count > said.left)
			said.wrong = 1;
		else {
			says_length(count, length);
			if (length != 0)
				said.last = length;
		}
	}
}

/* The same for the bits at said.at. `c` is the first code. */
static void
says_next(const Vp8lBits *b, const PrefixCode *c)
{
	const uint32_t next = bits_from(b, said.at), entry = says_entry(c, next);
	says_number(entry >> 4, entry & 15, next >> (entry & 15));
}
