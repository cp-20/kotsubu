/* What the tables of zlib-reader.c have to say, for its proofs. The compiler doesn't see this.
 *
 * A code is given by `end`: the symbols with n bits are those from end[n - 1] up to end[n]. Their
 * codewords are the numbers from first[n] on, with the highest bit first, see RFC 1951, 3.2.2. The
 * first codeword with one more bit is twice the number behind the last one. */
#pragma once

/* Many steps don't look into the tables or the lists of the ghost program, they only pass on that
 * these are right. With the option "closed-tables", their proofs just see whether that is true.
 * Everything that changes the tables or lists can also change that. So all lists of changes with
 * an array that such a fact is about have ALSO() for it. Such a proof is right for any facts. The
 * arrays in HIDDEN() are not in the lists then, which are the most work for the solver. So these
 * proofs can't read them. prove.mjs makes sure of both. HIDDEN_LISTS() is for what only the head
 * of a block needs, with the option "closed-lists". */
#ifdef CLOSED_LISTS
#define HIDDEN_LISTS(...)
#else
#define HIDDEN_LISTS(...) , __VA_ARGS__
#endif
#ifdef CLOSED_TABLES
static _Bool tokens_say, distance_say, codes_say, same_say, sizes_say, lists_say, said_codes_say, order_say, small_say;
#ifdef NAME_FACTS
#define CLOSED(says, ...) fact_about(says, __VA_ARGS__)
#else
#define CLOSED(says, ...) says
#endif
#define ALSO(says) , says
#define HIDDEN(...)
#else
#define CLOSED(says, ...) (__VA_ARGS__)
#define ALSO(says)
#define HIDDEN(...) , __VA_ARGS__
#endif

#define ALL_SIZES(F, first, end) (F(first, end, 1) && F(first, end, 2) && F(first, end, 3) && F(first, end, 4) && F(first, end, 5) && \
	F(first, end, 6) && F(first, end, 7) && F(first, end, 8) && F(first, end, 9) && F(first, end, 10) && F(first, end, 11) && \
	F(first, end, 12) && F(first, end, 13) && F(first, end, 14) && F(first, end, 15))
#define BEHIND_ROW(first, end, n) ((first)[n] + ((end)[n] - (end)[(n) - 1]))
#define ROW_RIGHT(first, end, n) ((end)[(n) - 1] <= (end)[n] && BEHIND_ROW(first, end, n) <= 1u << (n) && \
	((n) == 1 ? (first)[1] == 0 : (first)[n] == 2 * BEHIND_ROW(first, end, (n) - ((n) > 1))))
#define CODE_RIGHT(first, end, most) ((end)[0] == 0 && ALL_SIZES(ROW_RIGHT, first, end) && (end)[MAX_BITS] <= (most))

#define LOW(v, n) ((v) & ((1u << (n)) - 1))
/* 15 bits in the other order */
#define REVERSED(v) (__builtin_bitreverse32((uint32_t) (v)) >> 17)
/* The codeword number k, which has n bits, with zeros behind it. Codewords in this order get larger. */
#define PLACE(first, end, k, n) (((first)[n] + (uint32_t) ((int) (k) - (end)[(n) - 1])) << (MAX_BITS - (n)))
#define IN_ROW(end, k, n) ((n) >= 1 && (n) <= MAX_BITS && (k) >= (end)[(n) - 1] && (k) < (end)[n])
/* `code` is that codeword, the first bit is the lowest one. */
#define IS_WORD(...) IS_WORD_(__VA_ARGS__)      /* The arguments can come from LITLEN_CODE. */
#define IS_WORD_(first, end, code, k, n) ((code) < 1u << (n) && REVERSED(code) == PLACE(first, end, k, n))
/* So is the next one, if there is one. */
#define IS_NEXT(...) IS_NEXT_(__VA_ARGS__)
#define IS_NEXT_(first, end, code, k, n) (PLACE(first, end, k, n) == 1u << MAX_BITS || IS_WORD(first, end, code, k, n))
/* These bits begin with that codeword, or with none if n is 0. */
#define BEGINS(first, end, v, k, n) (IN_ROW(end, k, n) && REVERSED(LOW(v, n)) == PLACE(first, end, k, n))
#define FOUND(first, end, v, k, n) ((n) == 0 ? REVERSED(LOW(v, MAX_BITS)) >= BEHIND_ROW(first, end, MAX_BITS) : BEGINS(first, end, v, k, n))

/* ---- Sorted symbols ---- */

/* All codewords */
#define SUM(count) (count[1] + count[2] + count[3] + count[4] + count[5] + count[6] + count[7] + count[8] + \
	count[9] + count[10] + count[11] + count[12] + count[13] + count[14] + count[15])

/* How many of the first symbols have row_n bits? This is an arbitrary length, and row_k is any
 * place among the sorted symbols with so many bits. */
static uint16_t ranks[SYMBOLS + 1];
anything(row_n);
anything(row_k);
#define IS_ROW(n) ((n) >= 1 && (n) <= MAX_BITS)
#define LEAST(a, b) ((a) < (b) ? (a) : (b))
#define RANKED(sizes, count) RANKED_BY(ranks, sizes, count)
#define RANKED_BY(ranks, sizes, count) ((ranks)[0] == 0 && whichever(rank_s, (int) (count), RANK_RIGHT(ranks, sizes, rank_s)))
#define RANK_RIGHT(ranks, sizes, s) ((sizes)[s] <= MAX_BITS && (ranks)[(s) + 1] == (ranks)[s] + ((sizes)[s] == row_n))
anything(rank_s);
/* Symbols with fewer bits come first, and those with as many in their own order: this one has as
 * many with row_n bits in front of it as the sorted list. */
#define ITS_SYMBOL(ranks, end, s, sizes, count) ((s) < (count) && (sizes)[s] == row_n && (ranks)[s] == row_k)
#define ROW_SORTED(end, symbol, sizes, count) ROW_SORTED_BY(ranks, end, symbol, sizes, count)
#define ROW_SORTED_BY(ranks, end, symbol, sizes, count) (!IS_ROW(row_n) || ((end)[row_n] - (end)[row_n - 1] == (ranks)[count] && \
	(row_k < 0 || row_k >= (end)[row_n] - (end)[row_n - 1] || ITS_SYMBOL(ranks, end, ROW_SYMBOL(end, symbol, 0), sizes, count))))
#define ROW_SYMBOL(end, symbol, more) (symbol)[(end)[row_n - 1] + row_k + (more)]
/* While they are sorted: the next one of each length has this place. The first s symbols are there. */
#define ROW_FILLED(next, end, s) (!IS_ROW(row_n) || ((next)[row_n] == (end)[row_n - 1] + ranks[s] && (next)[row_n] <= (end)[row_n]))
#define ROW_KNOWN(next, end, symbol, sizes, count) (!IS_ROW(row_n) || row_k < 0 || row_k >= (next)[row_n] - (end)[row_n - 1] || ITS_SYMBOL(ranks, end, ROW_SYMBOL(end, symbol, 0), sizes, count))
/* Those of a row get larger, and the symbols from s on are larger than all that are there. */
#define ROW_RISES(end, symbol) (!IS_ROW(row_n) || row_k < 0 || row_k >= (end)[row_n] - (end)[row_n - 1] || (ROW_SYMBOL(end, symbol, 0) < SYMBOLS && \
	(row_k + 1 >= (end)[row_n] - (end)[row_n - 1] || ROW_SYMBOL(end, symbol, 0) < ROW_SYMBOL(end, symbol, 1))))
#define ROW_RISING(next, end, symbol, s) (!IS_ROW(row_n) || row_k < 0 || row_k >= (next)[row_n] - (end)[row_n - 1] || (ROW_SYMBOL(end, symbol, 0) < (s) && \
	(row_k + 1 >= (next)[row_n] - (end)[row_n - 1] || ROW_SYMBOL(end, symbol, 0) < ROW_SYMBOL(end, symbol, 1))))
#define ROW_BEHIND(first, end, n) ((end)[(n) - 1] <= (end)[n])
#define ROWS_RIGHT(next, end, symbol, sizes, count, s) (ALL_SIZES(ROW_BEHIND, , end) && (end)[MAX_BITS] <= SYMBOLS && \
	(!IS_ROW(row_n) || (end)[row_n] - (end)[row_n - 1] == ranks[count]) && \
	ROW_FILLED(next, end, LEAST(s, count)) && ROW_KNOWN(next, end, symbol, sizes, count) && ROW_RISING(next, end, symbol, s))
/* The lowest bit is for the next symbol, and those above it tell which others are used. */
#define NEXT_USED(used) ((used) ? __builtin_ctz(used) : 32)
#define USED_RIGHT(used, sizes, n, i, from) (used_j < (from) || used_j < 0 || used_j >= 32 || IS_USED(used, sizes, n, i, used_j))
#define IS_USED(used, sizes, n, i, j) (((used) >> (j) & 1) == ((i) + (j) < (n) && (sizes)[(i) + (j)] != 0))
anything(used_j);

/* As in zlib-reader.h: no codeword has more than 15 bits. The proofs look at any one. */
anything(size_k);
#define SIZES_SMALL(sizes, count) whichever(size_k, (int) (count), (sizes)[size_k] <= 15)

/* This is for a single one. Proof: choose */
static void
small_size(const uint8_t *sizes, int count, int k)
PROMISE(
	needs(count >= 0 && count <= 512 && object(sizes, count) && k >= 0 && k < count && SIZES_SMALL(sizes, count) && choose(size_k, k))
	writes()
	gives(sizes[k] <= MAX_BITS)
)
{
}

/* Count those with row_n bits, for the symbols whose sizes start there. */
static void
rank_symbols(const uint8_t *sizes, int start, int count)
PROMISE(
	needs(start >= 0 && start <= 320 && count >= 0 && count <= SYMBOLS && start + count <= 512 && object(sizes, start + count) && SIZES_SMALL(sizes, start + count))
	writes(whole(ranks))
	gives(RANKED(sizes + start, count))
)
{
	ranks[0] = 0;
	for (int s = 0; s < count; s++)
	LOOP(writes(s, whole(ranks)) keeps(s >= 0 && s <= count && ranks[s] <= s) keeps(RANKED(sizes + start, s)) lessens(count - s))
	{
		small_size(sizes, start + count, start + s);
		ranks[s + 1] = ranks[s] + (sizes[start + s] == row_n);
	}
}

/* The next rank. Proof: choose */
static void
rank_step(const uint16_t *ranks, const uint8_t *sizes, int count, int s)
PROMISE(
	needs(count >= 0 && count <= SYMBOLS && object(ranks, sizeof(uint16_t) * (SYMBOLS + 1)) && object(sizes, count))
	needs(RANKED(sizes, count) && s >= 0 && s < count && choose(rank_s, s))
	writes()
	gives(RANK_RIGHT(ranks, sizes, s))
)
{
}

/* There are never fewer among more symbols. */
static void
ranks_rise(const uint16_t *ranks, const uint8_t *sizes, int count, int a, int b)
PROMISE(
	needs(count >= 0 && count <= SYMBOLS && object(ranks, sizeof(uint16_t) * (SYMBOLS + 1)) && object(sizes, count))
	needs(RANKED(sizes, count) && a >= 0 && a <= b && b <= count)
	writes()
	gives(ranks[a] <= ranks[b])
)
{
	for (int i = a; i < b; i++)
	LOOP(writes(i) keeps(i >= a && i <= b && ranks[a] <= ranks[i]) lessens(b - i))
		rank_step(ranks, sizes, count, i);
}

/* A symbol is used if its bit is set. Proof: choose */
static void
used_step(uint32_t used, const uint8_t *sizes, int count, int i, int from, int j)
PROMISE(
	needs(count >= 0 && count <= SYMBOLS && object(sizes, count) && i >= 0 && i <= count && from >= 0 && from <= j && j < 32)
	needs(USED_RIGHT(used, sizes, count, i, from) && choose(used_j, j))
	writes()
	gives(IS_USED(used, sizes, count, i, j))
)
{
}

/* Those with codewords of 0 bits don't count: nothing changes from there to the next symbol that is used. */
static void
same_rank(uint32_t used, const uint8_t *sizes, int count, int i, int from)
PROMISE(
	needs(count >= 0 && count <= SYMBOLS && object(sizes, count) && RANKED(sizes, count))
	needs(i >= 0 && i <= count && from >= 0 && from <= NEXT_USED(used) && USED_RIGHT(used, sizes, count, i, from))
	writes()
	gives(!IS_ROW(row_n) || ranks[LEAST(i + from, count)] == ranks[LEAST(i + NEXT_USED(used), count)])
)
{
	for (int j = from; j < NEXT_USED(used); j++)
	LOOP(
		writes(j)
		keeps(j >= from && j <= NEXT_USED(used) && (!IS_ROW(row_n) || ranks[LEAST(i + from, count)] == ranks[LEAST(i + j, count)]))
		lessens(NEXT_USED(used) - j)
	)
	{
		used_step(used, sizes, count, i, from, j);
		if (i + j < count)
			rank_step(ranks, sizes, count, i + j);
	}
}

/* Symbol k has a place in its row, whatever its length is. Proof: choose */
static void
row_has_room(const uint16_t *next, const uint16_t *end, const uint8_t *sizes, int count, int k)
PROMISE(
	needs(object(next, sizeof(uint16_t) * (MAX_BITS + 1)) && object(end, sizeof(uint16_t) * (MAX_BITS + 1)))
	needs(count >= 0 && count <= SYMBOLS && object(sizes, count) && RANKED(sizes, count) && k >= 0 && k < count && sizes[k] != 0)
	needs(ROW_FILLED(next, end, k) && (!IS_ROW(row_n) || end[row_n] - end[row_n - 1] == ranks[count]) && choose(row_n, sizes[k]))
	writes()
	gives(next[sizes[k]] >= end[sizes[k] - 1] && next[sizes[k]] < end[sizes[k]])
)
{
	rank_step(ranks, sizes, count, k);
	ranks_rise(ranks, sizes, count, k + 1, count);
}

/* Each row ends before the next ones begin. */
static void
rows_apart(const uint16_t *end, int a, int b)
PROMISE(
	needs(object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && ALL_SIZES(ROW_BEHIND, , end))
	writes()
	gives(!IS_ROW(a) || !IS_ROW(b) || (a < b ? end[a] <= end[b - 1] : a == b || end[b] <= end[a - 1]))
	gives(!IS_ROW(a) || end[a] <= end[MAX_BITS])
)
{
}

/* ---- Two sorted lists for the same sizes ---- */

#define SAME_SIZES(sizes, others, count) whichever(size_k, (int) (count), (sizes)[size_k] == (others)[size_k])
#define SAME_AT(a, a_symbol, b, b_symbol, n, k) ((a)[n] - (a)[(n) - 1] == (b)[n] - (b)[(n) - 1] && \
	((k) < 0 || (k) >= (a)[n] - (a)[(n) - 1] || (a_symbol)[(a)[(n) - 1] + (k)] == (b_symbol)[(b)[(n) - 1] + (k)]))

/* Proof: choose */
static void
same_size(const uint8_t *sizes, const uint8_t *others, int count, int k)
PROMISE(
	needs(count >= 0 && count <= 512 && object(sizes, count) && object(others, count) && k >= 0 && k < count && SAME_SIZES(sizes, others, count) && choose(size_k, k))
	writes()
	gives(sizes[k] == others[k])
)
{
}

/* Both count the same. */
static void
same_ranks(const uint16_t *a, const uint16_t *b, const uint8_t *sizes, const uint8_t *others, int start, int count, int k)
PROMISE(
	needs(start >= 0 && count >= 0 && count <= SYMBOLS && start + count <= 512 && k >= 0 && k <= count)
	needs(object(a, sizeof(uint16_t) * (SYMBOLS + 1)) && object(b, sizeof(uint16_t) * (SYMBOLS + 1)) && object(sizes, start + count) && object(others, start + count))
	needs(SAME_SIZES(sizes, others, start + count) && RANKED_BY(a, sizes + start, count) && RANKED_BY(b, others + start, count))
	writes()
	gives(a[k] == b[k])
)
{
	for (int s = 0; s < k; s++)
	LOOP(writes(s) keeps(s >= 0 && s <= k && a[s] == b[s]) lessens(k - s))
	{
		same_size(sizes, others, start + count, start + s);
		rank_step(a, sizes + start, count, s);
		rank_step(b, others + start, count, s);
	}
}

/* How much of all bits the codewords take, in units of the longest ones: twice as many for each
 * bit less. Only a code with one symbol may leave something. */
#define ROW(end, n) ((unsigned) ((end)[n] - (end)[(n) - 1]))
#define SPACE(end) (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (ROW(end, 1)) + ROW(end, 2)) + ROW(end, 3)) + ROW(end, 4)) + ROW(end, 5)) + ROW(end, 6)) + ROW(end, 7)) + ROW(end, 8)) + ROW(end, 9)) + ROW(end, 10)) + ROW(end, 11)) + ROW(end, 12)) + ROW(end, 13)) + ROW(end, 14)) + ROW(end, 15))
#define SPACE_RIGHT(end) (SPACE(end) == 1u << MAX_BITS || (end)[MAX_BITS] == 0 || ((end)[MAX_BITS] == 1 && (end)[1] == 1))

/* The first codewords, also if they don't fit */
#define FIRST_FOLLOWS(first, end, n) ((n) == 1 ? (first)[1] == 0 : (first)[n] == 2 * BEHIND_ROW(first, end, (n) - ((n) > 1)))
#define FIRSTS_FOLLOW(first, end) ALL_SIZES(FIRST_FOLLOWS, first, end)

/* Find the first codewords. */
static void
first_codes(uint32_t *first, const uint16_t *end)
PROMISE(
	needs(object(first, sizeof(uint32_t) * (MAX_BITS + 1)) && object(end, sizeof(uint16_t) * (MAX_BITS + 1)))
	needs(every(end_n, MAX_BITS, end[end_n] <= end[end_n + 1] && end[end_n + 1] <= SYMBOLS) && end[0] == 0 && SPACE_RIGHT(end))
	writes(whole(first))
	gives(CODE_RIGHT(first, end, SYMBOLS))
	gives(BEHIND_ROW(first, end, MAX_BITS) == 1u << MAX_BITS || end[MAX_BITS] == end[1])
)
{
	first[1] = 0;
	for (int n = 2; n <= MAX_BITS; n++)
		first[n] = 2 * BEHIND_ROW(first, end, n - 1);
}

/* The first codewords of such lengths leave room for all others. */
static void
firsts_fit(const uint32_t *first, const uint16_t *end)
PROMISE(
	needs(object(first, sizeof(uint32_t) * (MAX_BITS + 1)) && object(end, sizeof(uint16_t) * (MAX_BITS + 1)))
	needs(FIRSTS_FOLLOW(first, end) && every(end_n, MAX_BITS, end[end_n] <= end[end_n + 1] && end[end_n + 1] <= SYMBOLS) && end[0] == 0 && SPACE_RIGHT(end))
	writes()
	gives(CODE_RIGHT(first, end, SYMBOLS))
)
{
}

/* Symbol k of the row for n bits. Proof: choose */
static void
listed_symbol(const uint16_t *its_ranks, const uint16_t *end, const uint16_t *symbol, const uint8_t *sizes, int count, int k, int n)
PROMISE(
	needs(count >= 0 && count <= SYMBOLS && object(its_ranks, sizeof(uint16_t) * (SYMBOLS + 1)) && object(sizes, count))
	needs(object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && object(symbol, sizeof(uint16_t) * 320))
	needs(end[MAX_BITS] <= SYMBOLS && every(end_n, MAX_BITS, end[end_n] <= end[end_n + 1]) && IN_ROW(end, k, n))
	needs(ROW_SORTED_BY(its_ranks, end, symbol, sizes, count) && choose(row_n, n) && choose(row_k, k - end[n - 1]))
	writes()
	gives(symbol[k] < count && sizes[symbol[k]] == n)
)
{
}

/* Shorter codewords come first. */
static void
in_order(const uint32_t *first, const uint16_t *end, int m, int n)
PROMISE(
	needs(object(first, sizeof(uint32_t) * (MAX_BITS + 1)) && object(end, sizeof(uint16_t) * (MAX_BITS + 1)))
	needs(CODE_RIGHT(first, end, SYMBOLS) && m >= 1 && m < n && n <= MAX_BITS)
	writes()
	gives(PLACE(first, end, end[m], m) <= first[n] << (MAX_BITS - n) && end[m] <= end[n - 1])
)
{
	for (int i = m + 1; i < n; i++)
	LOOP(
		writes(i)
		keeps(i > m && i <= n && PLACE(first, end, end[m], m) <= first[i] << (MAX_BITS - i) && end[m] <= end[i - 1])
		lessens(n - i)
	)
		;
}

/* The first codeword with one more bit follows the last one, with a zero behind it. */
static void
next_row(const uint32_t *first, const uint16_t *end, unsigned code, int n)
PROMISE(
	needs(object(first, sizeof(uint32_t) * (MAX_BITS + 1)) && object(end, sizeof(uint16_t) * (MAX_BITS + 1)))
	needs(CODE_RIGHT(first, end, SYMBOLS) && n >= 1 && n < MAX_BITS && IS_NEXT(first, end, code, end[n], n))
	writes()
	gives(IS_NEXT(first, end, code, end[n], n + 1))
)
{
}

/* No codeword is the beginning of another one: bits can only begin with one. */
static void
only_one(const uint32_t *first, const uint16_t *end, unsigned v, int k, int n, int other, int m)
PROMISE(
	needs(object(first, sizeof(uint32_t) * (MAX_BITS + 1)) && object(end, sizeof(uint16_t) * (MAX_BITS + 1)))
	needs(CODE_RIGHT(first, end, SYMBOLS) && m >= 0 && m <= MAX_BITS)
	needs(BEGINS(first, end, v, k, n) && FOUND(first, end, v, other, m))
	writes()
	gives(m == n && k == other)
)
{
	if (m && m < n)
		in_order(first, end, m, n);
	if (n < m)
		in_order(first, end, n, m);
	if (!m && n < MAX_BITS)
		in_order(first, end, n, MAX_BITS);
}

/* ---- The tables of the current block ---- */

/* The first codewords of its codes */
#define LITLEN_CODE litlen_firsts, litlen_end
#define DISTANCE_CODE distance_firsts, distance_end
#define BOTH_CODES (CODE_RIGHT(litlen_firsts, litlen_end, SYMBOLS) && CODE_RIGHT(distance_firsts, distance_end, DISTANCES))

/* For the other tables, the proofs look at any codeword: the bits begin with its_k of the code that
 * the names of its arrays start with. */
anything(its_k);
anything(its_n);
#define KNOWN(name) BEGINS(name##_firsts, name##_end, LOW(any, MAX_BITS), its_k, its_n)
#define ITS_ENTRY(name, bits) ENTRY(name, (unsigned) name##_symbol[its_k & (SORTED - 1)], (unsigned) (bits))
/* The first table has an entry for each of the first k codewords. They have up to `bits` bits. */
#define ENTERED(name, bits, k) (!KNOWN(name) || its_k >= (int) (k) || (its_n <= (int) (bits) && name##_table[LOWEST(bits)] == ITS_ENTRY(name, its_n)))
/* The list of codewords has the first k. This looks at any of them. */
anything(away_k);
anything(away_n);
#define WORDS_ENTERED(name, k) (!IN_ROW(name##_end, away_k, away_n) || away_k >= (int) (k) || \
	IS_WORD(name##_firsts, name##_end, name##_word[away_k], away_k, away_n))
/* This is codeword k, which has n bits. If the bits begin with it, it is its_k. And others have other places. */
#define ITS_WORD(name, code, k, n) \
	if (KNOWN(name) && LOW(any, n) == (code)) only_one(name##_firsts, name##_end, LOW(any, MAX_BITS), k, n, its_k, its_n); \
	ROWS_APART(name, its_n, n); ROWS_APART(name, away_n, n)
#define ROWS_APART(name, m, n) if ((m) >= 1 && (m) < (n)) in_order(name##_firsts, name##_end, m, n); \
	if ((m) > (n) && (m) <= MAX_BITS) in_order(name##_firsts, name##_end, n, m)

/* ---- Longer codewords ---- */

/* All bits begin with a codeword. This is so for each code with more than one. */
#define CODE_COMPLETE(name) (BEHIND_ROW(name##_firsts, name##_end, MAX_BITS) == 1u << MAX_BITS)
#define ITS_PLACE(name, k, n) PLACE(name##_firsts, name##_end, k, n)
/* The bits behind the first ones */
#define BEHIND(BITS, n) LOW(any >> (BITS), n)
/* What a part of the second table has to cover, and that so many bits are enough for that */
#define PART_PLACES(BITS) (1u << (MAX_BITS - (BITS)))
#define PART_END(name, BITS, i, length) (ITS_PLACE(name, i, length) + PART_PLACES(BITS))
#define PART_ROOM(name, BITS, i, length, bits, room) (((uint32_t) (room) << (MAX_BITS - (BITS) - (bits))) + \
	ITS_PLACE(name, name##_end[(BITS) + (bits)], (BITS) + (bits)) == PART_END(name, BITS, i, length))
#define PART_ENOUGH(name, BITS, i, length, bits) ((BITS) + (bits) == MAX_BITS || \
	ITS_PLACE(name, name##_end[(BITS) + (bits)], (BITS) + (bits)) >= PART_END(name, BITS, i, length))
/* The last part is inside of the table. */
#define PART_INSIDE(name, BITS, p) ((p)->prefix == (unsigned) NO_PREFIX || ((p)->prefix < 1u << (BITS) && (p)->bits >= 1 && (p)->bits <= MAX_BITS - (BITS) && \
	(p)->start <= name##_size && (p)->start + (1u << (p)->bits) <= name##_size))
/* Codeword k belongs to it, or is the first one behind it. */
#define PART_NEAR(name, BITS, p, k, n) ((p)->prefix == (unsigned) NO_PREFIX ? LOW(ITS_PLACE(name, k, n), MAX_BITS - (BITS)) == 0 : \
	REVERSED((p)->prefix) <= ITS_PLACE(name, k, n) && ITS_PLACE(name, k, n) <= REVERSED((p)->prefix) + PART_PLACES(BITS))
/* What the first table says about the part for the bits of the proof */
#define distance_IS_LINK(e) ((e) & SECOND)
#define distance_START(e) ((e) >> 16)
#define distance_WIDTH(e) ((e) >> 8 & 31)
#define distance_MORE_RIGHT(e) DISTANCE_RIGHT(e, 20)
#define litlen_IS_LINK(e) SAYS_MORE(e)
#define litlen_START(e) ((uint32_t) (e) >> 16)
#define litlen_WIDTH(e) ((unsigned) ((e) >> 32 & 31))
#define litlen_MORE_RIGHT(e) LITLEN_RIGHT(e, 9)
#define ITS_LINK(first, BITS) (first)[LOWEST(BITS)]
#define ITS_WIDTH(name, first, BITS) name##_WIDTH(ITS_LINK(first, BITS))
/* It is there, large enough, and has the entry of its_k if that is one of the first k. */
#define LINK_RIGHT(name, first, BITS, k) (name##_IS_LINK(ITS_LINK(first, BITS)) && ITS_WIDTH(name, first, BITS) >= 1 && ITS_WIDTH(name, first, BITS) <= MAX_BITS - (BITS) && \
	its_n <= (int) ((BITS) + ITS_WIDTH(name, first, BITS)) && (its_k >= (int) (k) || \
		name##_more[name##_START(ITS_LINK(first, BITS)) + BEHIND(BITS, ITS_WIDTH(name, first, BITS))] == ITS_ENTRY(name, its_n - (BITS))))
/* Its part is the last one, or before that. */
#define PART_STARTED(BITS, p) ((p)->prefix != (unsigned) NO_PREFIX && REVERSED((p)->prefix) >= REVERSED(LOWEST(BITS)))
#define PART_PLACED(name, first, BITS, p) ((p)->prefix == (unsigned) LOWEST(BITS) ? \
	name##_START(ITS_LINK(first, BITS)) == (p)->start && ITS_WIDTH(name, first, BITS) == (p)->bits : \
	name##_START(ITS_LINK(first, BITS)) + (1u << ITS_WIDTH(name, first, BITS)) <= (p)->start)
/* Shorter codewords stay in the first table. For literals and lengths, TOKEN_MEANS says that. */
#define distance_SHORT distance_table[LOWEST(DISTANCE_BITS)] == ITS_ENTRY(distance, its_n)
#define litlen_SHORT 1
#define SHORT_ENTERED(name, BITS) (!KNOWN(name) || its_n > (BITS) || name##_SHORT)
#define PARTS_ENTERED(name, first, BITS, p, k) (!KNOWN(name) || (its_n <= (BITS) ? name##_SHORT : !PART_STARTED(BITS, p) ? its_k >= (int) (k) : \
	LINK_RIGHT(name, first, BITS, k) && PART_PLACED(name, first, BITS, p)))
#define ALL_ENTERED(name, first, BITS) (!KNOWN(name) || (its_n <= (BITS) ? name##_SHORT : LINK_RIGHT(name, first, BITS, name##_end[MAX_BITS])))
/* Tokens only need a distance as a word. */
#define distance_WORDS(k) WORDS_ENTERED(distance, k)
#define litlen_WORDS(k) 1
/* Longer codewords have higher numbers. */
#define LATER_ROW(name, m, n) if ((m) < (n) && (n) <= MAX_BITS) in_order(name##_firsts, name##_end, m, n)
/* Codeword k has n bits, which are more than the first table has. It doesn't begin with another one. */
#define LONG_WORD(name, BITS, code, k, n) \
	if (KNOWN(name) && its_n <= (n) && LOW(any, its_n) == LOW(code, its_n)) only_one(name##_firsts, name##_end, code, k, n, its_k, its_n); \
	name##_LONG_WORD(code, k, n)
#define distance_LONG_WORD(code, k, n)
#define litlen_LONG_WORD(code, k, n) \
	if (TOKEN_KNOWN() && one_n >= 1 && one_n <= TOKEN_BITS && ANY_TOKEN() == LOW(code, TOKEN_BITS)) only_one(LITLEN_CODE, code, k, n, one_k, one_n)

/* ---- Tokens ---- */

/* The proofs look at any bits. For tokens, these are followed by zeros: the bits begin with the
 * codeword one_k of a literal or length. Then the codeword two_k follows, or far_k of a distance
 * behind the extra bits of the length. If there is no codeword, it has 0 bits. */
anything(one_k);
anything(one_n);
anything(two_k);
anything(two_n);
anything(far_k);
anything(far_n);
#define ANY_TOKEN(P) LOW(P##any, TOKEN_BITS)
#define ONE(P) litlen_symbol[P##one_k & (SORTED - 1)]
#define TWO(P) litlen_symbol[P##two_k & (SORTED - 1)]
#define FAR(P) distances[distance_symbol[P##far_k & (SORTED - 1)] & (DISTANCES - 1)]
#define ONE_LENGTH(P) lengths[ONE(P) & (SYMBOLS - LITERALS - 1)]
#define IS_LENGTH(P) (ONE(P) > LITERALS && ONE(P) < SYMBOLS && !(ONE_LENGTH(P) & STOP))
#define ONE_EXTRA(P) (ONE_LENGTH(P) & 31)
#define ONE_BYTES(P) ((ONE_LENGTH(P) >> 18) + LOW(ANY_TOKEN(P) >> P##one_n, ONE_EXTRA(P)))
#define ONE_BITS(P) (P##one_n + (int) (IS_LENGTH(P) ? ONE_EXTRA(P) : 0))
#define TOKEN_KNOWN(P) (P##one_n >= 0 && P##two_n >= 0 && P##far_n >= 0 && FOUND(litlen_firsts, litlen_end, ANY_TOKEN(P), P##one_k, P##one_n) && \
	(P##one_n > TOKEN_BITS || (FOUND(litlen_firsts, litlen_end, ANY_TOKEN(P) >> P##one_n, P##two_k, P##two_n) && \
		FOUND(distance_firsts, distance_end, ANY_TOKEN(P) >> ONE_BITS(P), P##far_k, P##far_n))))

/* What a token can say about these bits: nothing, that the codeword is longer, the end of the
 * block, a length, one or two literals, or a length and a distance, which don't overlap */
#define SAYS_NOTHING(e) ((e) & RARE && !((e) >> 48) && !((e) & KINDS))
#define SAYS_MORE(e) ((e) & RARE && !((e) >> 48) && ((e) & KINDS) == LONG)
#define SAYS_ONE(P, e) (P##one_n >= 1 && P##one_n <= TOKEN_BITS && (ONE(P) < LITERALS ? (e) == TOKEN_OF(WORDS, P##one_n, 0, ONE(P), 1) : \
	ONE(P) == LITERALS ? (e) == (RARE | END | P##one_n) : IS_LENGTH(P) && (e) == TOKEN_OF(RARE, P##one_n, ONE_EXTRA(P), ONE_LENGTH(P) >> 18, 0)))
#define SAYS_PAIR(P, e) (P##one_n >= 1 && P##one_n < TOKEN_BITS && P##two_n >= 1 && P##two_n < TOKEN_BITS && P##one_n + P##two_n <= TOKEN_BITS && ONE(P) < LITERALS && TWO(P) < LITERALS && \
	(e) == TOKEN_OF(WORDS, P##one_n + P##two_n, 0, ONE(P) | TWO(P) << 8, 2))
#define SAYS_MATCH(P, e) (P##one_n >= 1 && P##one_n < TOKEN_BITS && P##far_n >= 1 && P##far_n < TOKEN_BITS && IS_LENGTH(P) && ONE_BYTES(P) <= TOKEN_BYTES && ONE_BYTES(P) <= (FAR(P) >> 13 & 0x7fff) && ONE_BITS(P) + P##far_n <= TOKEN_BITS && !(FAR(P) & STOP) && \
	(e) == TOKEN_OF(0, ONE_BITS(P) + P##far_n, FAR(P) >> 28, FAR(P) >> 13 & 0x7fff, ONE_BYTES(P)))
#define TOKEN_MEANS(P, e) (!TOKEN_KNOWN(P) || SAYS_NOTHING(e) || (SAYS_MORE(e) && (P##one_n > TOKEN_BITS || P##one_n == 0)) || SAYS_ONE(P, e) || SAYS_PAIR(P, e) || SAYS_MATCH(P, e))

/* The codewords for the tokens: any one of the literals, which has word_n bits */
anything(word_k);
anything(word_n);
#define LITERAL_AT(k, n) ((n) >= 1 && (n) <= TOKEN_BITS && (k) >= litlen_end[(n) - 1] && (k) < literal_end[n])
#define LITERAL_RIGHT(k, n) (litlen_symbol[k] < LITERALS && IS_WORD(litlen_firsts, litlen_end, litlen_word[k], k, n))
#define WORDS_RIGHT (every(words_n, TOKEN_BITS + 1, literal_end[words_n] <= litlen_end[words_n]) && (!LITERAL_AT(word_k, word_n) || LITERAL_RIGHT(word_k, word_n)))
/* and any one of the lengths, which has fit_n bits with its extra bits. If the token begins with it, it is that of one_k. */
anything(fit_k);
anything(fit_n);
#define FIT_AT(k, n) ((n) >= 1 && (n) < TOKEN_BITS && (k) >= 0 && (k) < TOKEN_BYTES && (k) < fit_count[n])
#define FIT_RIGHT(fit, n) ((fit).word < 1u << (n) && (fit).less < TOKEN_BYTES && \
	(!TOKEN_KNOWN() || (fit).word != LOW(any, n) || (one_n >= 1 && one_n <= TOKEN_BITS && IS_LENGTH() && ONE_BITS() == (n) && (fit).less + 1u == ONE_BYTES())))
#define FITS_RIGHT (!FIT_AT(fit_k, fit_n) || FIT_RIGHT(fits[fit_n][fit_k], fit_n))
#define DISTANCE_WORDS_RIGHT WORDS_ENTERED(distance, distance_end[MAX_BITS])

/* If the bits begin with this codeword, it is one_k. */
#define ONE_BEGINS(code, k, n) if (TOKEN_KNOWN() && LOW(any, n) == (code)) only_one(LITLEN_CODE, ANY_TOKEN(), k, n, one_k, one_n)
/* The same for the second literal and the distance, which begin behind so many bits */
#define TWO_FOLLOWS(code, k, n, first) if (TOKEN_KNOWN() && LOW(ANY_TOKEN() >> (first), n) == (code)) only_one(LITLEN_CODE, ANY_TOKEN() >> (first), k, n, two_k, two_n)
#define FAR_FOLLOWS(code, k, n, first) if (TOKEN_KNOWN() && LOW(ANY_TOKEN() >> (first), n) == (code)) only_one(DISTANCE_CODE, ANY_TOKEN() >> (first), k, n, far_k, far_n)

/* The next symbol of a row is larger. Proof: choose */
static void
next_rises(int k, int n)
PROMISE(
	needs(BOTH_CODES && ROW_RISES(litlen_end, litlen_symbol) && IN_ROW(litlen_end, k, n) && choose(row_k, k - litlen_end[n - 1]) && choose(row_n, n))
	writes()
	gives(litlen_symbol[k] < SYMBOLS && (k + 1 >= litlen_end[n] || litlen_symbol[k] < litlen_symbol[k + 1]))
)
{
}
