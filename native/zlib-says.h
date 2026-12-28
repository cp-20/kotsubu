/* What a zlib stream says, for the proofs of zlib-reader.c.
 *
 * zlib_says() is step() in proofs/Spec/DeflatePlaces.lean, part by part. The reader calls it once for
 * each symbol, and at the start of each block. The compiler doesn't see that, and nothing else
 * changes these variables. test/readers/deflate.c compares both programs. */
#pragma once

enum { SAYS_RUNNING, SAYS_COMPLETE, SAYS_SHORT, SAYS_WRONG };
enum { SAYS_HEADER, SAYS_BLOCK, SAYS_STORED, SAYS_LENGTHS, SAYS_SYMBOLS };

static struct {
	int status, next, last;
	uint64_t bit, to;                /* the next ones */
	uint32_t left;                   /* bytes of a block without compression */
	uint32_t literals, count, done;  /* lengths of codes: the first ones, all of them, and those which are there */
	/* Is any_place a copy of the one at `source`, or a byte with this value? */
	int copied;
	uint64_t source;
	/* The data: so many bytes arrived. The place in the input that the reader counts from has the
	 * number `gone`, and the one that zlib_says() gets has the number `from`. */
	uint64_t size, gone, from;
	uint8_t byte;                    /* number any_byte */
	int waits;                       /* The next step can't be done without more data, or at all. */
} said, said_before;
static uint8_t said_lengths[320 + 138], said_first[320];

/* The symbols with n bits come in front of end[n]. Their codes are the numbers from first[n] on. */
typedef struct {
	uint32_t first[16];
	uint16_t end[16];
	uint16_t symbol[320];
} SaidCodes;
static SaidCodes said_order, said_literals, said_distances;
#ifdef CBMC
static uint16_t said_order_ranks[SYMBOLS + 1];
#endif

/* Any place of the output, and any one in the data */
anything(any_place);
anything(any_byte);

/* ---- Codes ---- */

/* How many codewords have each length? Proof: no-tables */
static void
zlib_says_count(uint16_t *many, const uint8_t *lengths, int count)
PROMISE(
	needs(object(many, 16 * sizeof(uint16_t)) && count >= 0 && count <= SYMBOLS && object(lengths, count) && RANKED(lengths, count))
	writes(whole(many))
	gives(SUM(many) <= count && (!IS_ROW(row_n) || many[row_n] == ranks[count]))
)
{
	memset(many, 0, 16 * sizeof(uint16_t));
	for (int s = 0; s < count; s++)
	LOOP(
		writes(s, whole(many))
		keeps(s >= 0 && s <= count && SUM(many) + many[0] <= s)
		keeps(!IS_ROW(row_n) || many[row_n] == ranks[s])
		lessens(count - s)
	)
	{
		BECAUSE(rank_step(ranks, lengths, count, s));
		many[lengths[s]]++;
	}
}

/* Symbol s comes next. Proof: no-tables */
static void
zlib_says_place(SaidCodes *c, uint16_t *next, const uint8_t *lengths, int s FOR_PROOFS(int count))
PROMISE(
	needs(object(next, 16 * sizeof(uint16_t)) && object(c, sizeof(*c)))
	needs(count >= 0 && count <= SYMBOLS && object(lengths, count) && RANKED(lengths, count) && s >= 0 && s < count)
	needs(ALL_SIZES(ROW_BEHIND, , c->end) && c->end[MAX_BITS] <= SYMBOLS && (!IS_ROW(row_n) || c->end[row_n] - c->end[row_n - 1] == ranks[count]))
	needs(ROW_FILLED(next, c->end, s) && ROW_KNOWN(next, c->end, c->symbol, lengths, count))
	writes(whole(next), bytes(c->symbol, sizeof(c->symbol)))
	gives(ROW_FILLED(next, c->end, s + 1) && ROW_KNOWN(next, c->end, c->symbol, lengths, count))
)
{
	BECAUSE(rank_step(ranks, lengths, count, s));
	if (lengths[s]) {
		BECAUSE(row_has_room(next, c->end, lengths, count, s); rows_apart(c->end, lengths[s], row_n));
		c->symbol[next[lengths[s]]++] = s;
	}
}

/* The symbols in their order. The next one with n bits goes to next[n]. Proof: no-tables */
static void
zlib_says_sort(SaidCodes *c, uint16_t *next, const uint8_t *lengths, int count)
PROMISE(
	needs(object(next, 16 * sizeof(uint16_t)) && object(c, sizeof(*c)))
	needs(count >= 0 && count <= SYMBOLS && object(lengths, count) && RANKED(lengths, count))
	needs(ALL_SIZES(ROW_BEHIND, , c->end) && c->end[MAX_BITS] <= SYMBOLS && ROW_FILLED(next, c->end, 0) && (!IS_ROW(row_n) || c->end[row_n] - c->end[row_n - 1] == ranks[count]))
	writes(whole(next), bytes(c->symbol, sizeof(c->symbol)))
	gives(ROW_SORTED(c->end, c->symbol, lengths, count))
)
{
	for (int s = 0; s < count; s++)
	LOOP(
		writes(s, whole(next), bytes(c->symbol, sizeof(c->symbol)))
		keeps(s >= 0 && s <= count)
		keeps(ROW_FILLED(next, c->end, s))
		keeps(ROW_KNOWN(next, c->end, c->symbol, lengths, count))
		lessens(count - s)
	)
		zlib_says_place(c, next, lengths, s FOR_PROOFS(count));
}

/* The first codeword with each number of bits, and all symbols in their order.
 * Proof: no-tables; unwind zlib_says_codes.0:16 */
static void
zlib_says_codes(SaidCodes *c, const uint8_t *lengths, int count)
PROMISE(
	needs(object(c, sizeof(*c)) && count >= 0 && count <= SYMBOLS && object(lengths, count) && RANKED(lengths, count))
	writes(whole(c))
	gives(c->end[0] == 0 && FIRSTS_FOLLOW(c->first, c->end) && every(end_n, MAX_BITS, c->end[end_n] <= c->end[end_n + 1] && c->end[end_n + 1] <= count))
	gives(ROW_SORTED(c->end, c->symbol, lengths, count))
)
{
	uint16_t many[16], next[16];
	zlib_says_count(many, lengths, count);
	c->first[0] = c->end[0] = c->first[1] = 0;
	for (int n = 1; n <= 15; n++) {
		if (n > 1)
			c->first[n] = 2 * (c->first[n - 1] + many[n - 1]);
		next[n] = c->end[n - 1];
		c->end[n] = c->end[n - 1] + many[n];
	}
	zlib_says_sort(c, next, lengths, count);
}

#ifdef CBMC
/* How many symbols have each length, for the next two checks */
static uint32_t tally[MAX_BITS + 1];
#define TALLY_SPACE (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (tally[1]) + tally[2]) + tally[3]) + tally[4]) + tally[5]) + tally[6]) + tally[7]) + tally[8]) + tally[9]) + tally[10]) + tally[11]) + tally[12]) + tally[13]) + tally[14]) + tally[15])
#define TALLIED(count) (!IS_ROW(row_n) || tally[row_n] == ranks[count])
/* Only one codeword, with one bit, or none */
#define TALLY_SINGLE (tally[1] <= 1 && every(tally_n, MAX_BITS + 1, tally_n < 2 || tally[tally_n] == 0))

/* One more codeword with n bits takes its share of the space. Proof: z3 */
static void
tally_one(int n, uint32_t space)
PROMISE(
	needs(n >= 0 && n <= MAX_BITS && space == TALLY_SPACE)
	writes(tally)
	gives(TALLY_SPACE == space + (n ? 1u << (MAX_BITS - n) : 0))
	gives(!IS_ROW(row_n) || tally[row_n] == before(tally[IS_ROW(row_n) ? row_n : 0]) + (n == row_n))
)
{
	for (int k = 0; k <= MAX_BITS; k++)
		tally[k] += k == n;
}
#endif

static int
zlib_says_complete(const uint8_t *lengths, int count)
PROMISE(
	needs(count >= 0 && count <= SYMBOLS && object(lengths, count) && RANKED(lengths, count))
	writes(tally)
	gives(TALLIED(count) && returned == (TALLY_SPACE == 1u << MAX_BITS))
)
{
	uint32_t sum = 0;
	BECAUSE(memset(tally, 0, sizeof(tally)));
	for (int s = 0; s < count; s++)
	LOOP(
		writes(s, sum, tally)
		keeps(s >= 0 && s <= count && sum == TALLY_SPACE && TALLIED(s))
		lessens(count - s)
	)
	{
		BECAUSE(rank_step(ranks, lengths, count, s); tally_one(lengths[s], sum));
		if (lengths[s])
			sum += 1u << (15 - lengths[s]);
	}
	return sum == 1u << 15;
}

static int
zlib_says_at_most_one(const uint8_t *lengths, int count)
PROMISE(
	needs(count >= 0 && count <= SYMBOLS && object(lengths, count) && RANKED(lengths, count))
	writes(tally)
	gives(TALLIED(count) && (!returned || TALLY_SINGLE))
)
{
	uint32_t sum = 0;
	BECAUSE(memset(tally, 0, sizeof(tally)));
	for (int s = 0; s < count; s++)
	LOOP(
		writes(s, sum, tally)
		keeps(s >= 0 && s <= count && TALLIED(s) && sum <= 15 * (unsigned) s)
		keeps(every(tally_n, MAX_BITS + 1, tally[tally_n] <= (unsigned) s && (tally_n == 0 || tally[tally_n] <= sum) && (tally_n < 2 || tally[tally_n] == 0 || sum >= 2)))
		lessens(count - s)
	)
	{
		BECAUSE(rank_step(ranks, lengths, count, s); tally[lengths[s]]++);
		sum += lengths[s];
	}
	return sum <= 1;
}

#ifdef CBMC
/* The rows of a sorted list have as many. Proof: choose */
static void
tally_row(const uint16_t *end, int count, int n)
PROMISE(
	needs(count >= 0 && count <= SYMBOLS && object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && IS_ROW(n) && choose(row_n, n))
	needs(TALLIED(count) && (!IS_ROW(row_n) || end[row_n] - end[row_n - 1] == ranks[count]))
	writes()
	gives((uint32_t) (end[n] - end[n - 1]) == tally[n])
)
{
}

/* So these lengths are a code, if one of the checks says so. */
static void
tally_space(const uint16_t *end, int count)
PROMISE(
	needs(count >= 0 && count <= SYMBOLS && object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && end[0] == 0)
	needs(TALLIED(count) && (!IS_ROW(row_n) || end[row_n] - end[row_n - 1] == ranks[count]))
	writes()
	gives(!(TALLY_SPACE == 1u << MAX_BITS || TALLY_SINGLE) || SPACE_RIGHT(end))
	gives(TALLY_SPACE != 1u << MAX_BITS || SPACE(end) == 1u << MAX_BITS)
)
{
	for (int n = 1; n <= MAX_BITS; n++)
		tally_row(end, count, n);
}
#endif

#ifdef CBMC
/* The reader has sorted the symbols with these sizes, and the program those with the same ones. */
#define SORTED_BOTH(end, symbol, sizes, its_ranks, c, others, start, count) \
	(object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && object(symbol, sizeof(uint16_t) * SORTED) && object(its_ranks, sizeof(uint16_t) * (SYMBOLS + 1)) && \
	(start) >= 0 && (count) >= 0 && (count) <= SYMBOLS && (start) <= 320 - (count) && object(sizes, (start) + (count)) && object(others, (start) + (count)) && object(c, sizeof(*(c))) && \
	SAME_SIZES(sizes, others, (start) + (count)) && LIST_RIGHT(ranks, end, symbol, (sizes) + (start), count) && \
	LIST_RIGHT(its_ranks, (c)->end, (c)->symbol, (others) + (start), count) && FIRSTS_FOLLOW((c)->first, (c)->end))
#define LIST_RIGHT(ranks, end, symbol, sizes, count) (RANKED_BY(ranks, sizes, count) && ROW_SORTED_BY(ranks, end, symbol, sizes, count) && \
	(end)[0] == 0 && ALL_SIZES(END_RISES, count, end))
#define END_RISES(most, end, n) ((end)[(n) - 1] <= (end)[n] && (end)[n] <= (most))
#define SAME_END(a, b, n) ((a)[n] == (b)[n])
#define BOTH_RISE(end, symbol, c) (object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && object(symbol, sizeof(uint16_t) * SORTED) && object(c, sizeof(*(c))) && \
	(end)[0] == 0 && ALL_SIZES(END_RISES, SYMBOLS, end) && (c)->end[0] == 0 && ALL_SIZES(END_RISES, SYMBOLS, (c)->end))
#define ROW_IN_BOTH(end, symbol, c) (!IS_ROW(row_n) || row_k < 0 || row_k >= SYMBOLS || SAME_AT(end, symbol, (c)->end, (c)->symbol, row_n, row_k))
#define SAME_ENDS(a, b) (ALL_SIZES(SAME_END, a, b))
#define SAME_FIRSTS(a, b) (ALL_SIZES(SAME_END, a, b))
#define ENDS_UP_TO(a, b, n) every(ends_n, MAX_BITS + 1, ends_n >= (n) || (a)[ends_n] == (b)[ends_n])

/* A list is also right for the same sizes elsewhere. */
static void
same_list(const uint16_t *end, const uint16_t *symbol, const uint8_t *sizes, const uint8_t *others, int start, int count)
PROMISE(
	needs(object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && object(symbol, sizeof(uint16_t) * SORTED))
	needs(start >= 0 && count >= 0 && count <= SYMBOLS && start <= 320 - count && object(sizes, start + count) && object(others, start + count))
	needs(SAME_SIZES(sizes, others, start + count) && LIST_RIGHT(ranks, end, symbol, sizes + start, count))
	writes()
	gives(LIST_RIGHT(ranks, end, symbol, others + start, count))
)
{
	if (rank_s >= 0 && rank_s < count)
		same_size(sizes, others, start + count, start + rank_s);
	if (IS_ROW(row_n) && row_k >= 0 && row_k < end[row_n] - end[row_n - 1])
		same_size(sizes, others, start + count, start + ROW_SYMBOL(end, symbol, 0));
}

/* The fixed code, and the ranks of its lists if the reader has the tables for that */
#define TIMES_8(x) x, x, x, x, x, x, x, x
#define TIMES_16(x) TIMES_8(x), TIMES_8(x)
static const uint8_t fixed_lengths[ZLIB_LITLEN + ZLIB_DISTANCES] = {
	TIMES_16(8), TIMES_16(8), TIMES_16(8), TIMES_16(8), TIMES_16(8), TIMES_16(8), TIMES_16(8), TIMES_16(8), TIMES_16(8),
	TIMES_16(9), TIMES_16(9), TIMES_16(9), TIMES_16(9), TIMES_16(9), TIMES_16(9), TIMES_16(9),
	TIMES_16(7), TIMES_8(7), TIMES_8(8), TIMES_16(5), TIMES_16(5),
};
static uint16_t fixed_litlen_ranks[SYMBOLS + 1], fixed_distance_ranks[SYMBOLS + 1];
#define fixed_litlen_start 0
#define fixed_distance_start ZLIB_LITLEN
#define FIXED_LIST(name, count) LIST_RIGHT(fixed_##name##_ranks, name##_end, name##_symbol, fixed_lengths + fixed_##name##_start, count)
#define FIXED_TABLES CLOSED(fixed_say, FIXED_LIST(litlen, ZLIB_LITLEN) && FIXED_LIST(distance, ZLIB_DISTANCES))

/* The reader has the same lengths as the program, and these are the lists that the program has made from them. */
#define said_follows (said.status == SAYS_RUNNING && said.next == SAYS_SYMBOLS)
static int said_literal_count, said_distance_count;
static uint16_t said_literal_ranks[SYMBOLS + 1], said_distance_ranks[SYMBOLS + 1];
#define SAID_LIST(ranks, c, start, count) (LIST_RIGHT(ranks, (c).end, (c).symbol, said_lengths + (start), count) && FIRSTS_FOLLOW((c).first, (c).end))
#define SAID_CODES_RIGHT CLOSED(said_codes_say, CODE_RIGHT(said_literals.first, said_literals.end, SYMBOLS) && CODE_RIGHT(said_distances.first, said_distances.end, SYMBOLS))
#define SAID_LISTS CLOSED(lists_say, said_literal_count >= 0 && said_literal_count <= ZLIB_LITLEN && said_distance_count >= 0 && said_distance_count <= ZLIB_DISTANCES && \
	SAID_LIST(said_literal_ranks, said_literals, 0, said_literal_count) && SAID_LIST(said_distance_ranks, said_distances, said_literal_count, said_distance_count) && \
	SPACE_RIGHT(said_literals.end) && SPACE_RIGHT(said_distances.end))
#define SAID_SIZES(z) ((z)->litlen == said_literal_count && (z)->distances == said_distance_count && SAME_SIZES((z)->sizes, said_lengths, (z)->litlen + (z)->distances))

#define CODE_CHANGES said_literal_count, said_distance_count HIDDEN(said_literals, said_distances, ranks, said_literal_ranks, said_distance_ranks, tally) \
	ALSO(lists_say) ALSO(said_codes_say) ALSO(same_say)
#endif

/* Make one of the codes from these lengths, unless they are none: other proofs get the ranks of its symbols, too.
 * Proof: no-tables */
static int
zlib_says_code(SaidCodes *c, const uint8_t *sizes, int start, int count FOR_PROOFS(uint16_t *its_ranks))
PROMISE(
	needs(object(c, sizeof(*c)) && object(sizes, 320) && object(its_ranks, sizeof(ranks)) && start >= 0 && start <= 320 && count >= 0 && count <= SYMBOLS && start + count <= 320)
	needs(SIZES_SMALL(sizes, start + count))
	writes(whole(c), whole(its_ranks), ranks, tally)
	gives(LIST_RIGHT(its_ranks, c->end, c->symbol, sizes + start, count) && FIRSTS_FOLLOW(c->first, c->end))
	gives(!returned || (SPACE_RIGHT(c->end) && CODE_RIGHT(c->first, c->end, SYMBOLS)))
	gives(!returned || SPACE(c->end) == 1u << MAX_BITS || c->end[MAX_BITS] == c->end[1])
	gives(RANKED(sizes + start, count) && ranks[count] == its_ranks[count])
)
{
	BECAUSE(rank_symbols(sizes, start, count));
	const int fits = zlib_says_complete(sizes + start, count) || zlib_says_at_most_one(sizes + start, count);
	zlib_says_codes(c, sizes + start, count);
	BECAUSE(tally_space(c->end, count); if (fits) firsts_fit(c->first, c->end));
	BECAUSE(memcpy(its_ranks, ranks, sizeof(ranks)));
	return fits;
}

/* ---- What a step reads ---- */

/* These return 0 if the step ends here. */
static int
zlib_says_need(int holds)
{
	if (!holds)
		said.status = SAYS_WRONG;
	return holds;
}

/* The 64 bits from bit number i of the data on. Nine bytes hold them. */
#define WORD_AT(p, bit) (((const Loose64 *) (p))->v >> (bit) | (uint64_t) (p)[8] << 1 << (63 - (bit)))
#define SAID_BYTE(i) ((size_t) ((i) / 8 - said.from))
/* Many steps only pass on that some bits are those of the input. With the option "closed-input",
 * their proofs don't read it: they leave open which word is at each place. So such a proof is right
 * for any input that doesn't change. prove.mjs makes sure that nothing there changes it. */
#ifdef CLOSED_INPUT
extern const uint64_t any_words[__CPROVER_constant_infinity_uint];
#define INPUT_WORD(input, i) any_words[((uint64_t) __CPROVER_POINTER_OBJECT(input) << 40) + 8 * (uint64_t) __CPROVER_POINTER_OFFSET(input) + (i)]
#define SAID_WORD(in, i) INPUT_WORD(in, (i) - 8 * said.from)
#else
#define INPUT_WORD(input, i) WORD_AT((input) + (i) / 8, (i) % 8)
#define SAID_WORD(in, i) WORD_AT((in) + SAID_BYTE(i), (i) % 8)
#endif
#define SAID_HAS(i, n) ((i) + (n) <= 8 * said.size)
/* They can be read, and so many more bytes. */
#define SAID_READABLE(in, i, more) (SAID_NEAR(i) && object(in, SAID_BYTE(i) + 9 + (more)))
#define SAID_NEAR(i) ((i) < 1ull << 45 && said.size < 1ull << 42 && (i) / 8 >= said.from && (i) / 8 - said.from <= ZLIB_MOST)

#ifdef CBMC
/* The bits of the data are the same, wherever a word starts. */
static void
word_behind(const uint8_t *in, uint64_t i, int n)
PROMISE(
	needs(n >= 0 && n <= 48 && SAID_NEAR(i) && object(in, SAID_BYTE(i + n) + 9))
	writes()
	gives(n == 0 || (((SAID_WORD(in, i) >> n) ^ SAID_WORD(in, i + n)) << n) == 0)
)
{
}
#endif

/* The proofs of single steps look at one word of the data: that from bit `said_at` on. */
static uint64_t said_word, said_at;
#define SAID_AT(in, i) (said_at <= (i) && (i) - said_at < 64 && SAID_READABLE(in, said_at, 0) && said_word == SAID_WORD(in, said_at))
#define SAID_REST(i) (said_word >> ((i) - said_at))
#define LOOK_FROM(in, i) (said_at = (i), said_word = SAID_WORD(in, said_at))

#ifdef CBMC
/* Each bit of the word is that of the data. */
static void
said_bit(const uint8_t *in, uint64_t i)
PROMISE(
	needs(SAID_AT(in, i))
	writes()
	gives((in[SAID_BYTE(i)] >> i % 8 & 1) == (SAID_REST(i) & 1))
)
{
}
#endif

/* The next n bits, the lowest one first. i goes behind them. */
static int
zlib_says_read(const uint8_t *in, uint64_t *i, int n, uint32_t *value)
PROMISE(
	needs(object(i, sizeof(*i)) && object(value, sizeof(*value)) && n >= 0 && n <= 16 && SAID_AT(in, *i) && *i - said_at + n <= 64)
	writes(*i, *value, said.status)
	gives(returned == (SAID_HAS(before(*i), n) ? 1 : 0))
	gives(returned ? said.status == before(said.status) && *i == before(*i) + n && *value == LOW(SAID_REST(before(*i)), n) : said.status == SAYS_SHORT)
)
{
	*value = 0;
	if (8 * said.size < *i + n) {
		said.status = SAYS_SHORT;
		return 0;
	}
	for (int k = 0; k < n; k++, ++*i)
	LOOP(
		writes(k, *i, *value)
		keeps(k >= 0 && k <= n && *i == entered(*i) + k && *value == LOW(SAID_REST(entered(*i)), k))
		lessens(n - k)
	)
	{
		BECAUSE(said_bit(in, *i));
		*value |= (uint32_t) (in[*i / 8 - said.from] >> *i % 8 & 1) << k;
	}
	return 1;
}

/* The codeword that it found */
static int said_k, said_n;
#define SAID_BEGINS(c, v, k, n) BEGINS((c)->first, (c)->end, v, k, n)
/* The first n bits, as a number with the first one as its highest */
#define SAID_NUMBER(v, n) (REVERSED(LOW(v, n)) >> (15 - (n)))
/* k and m are for a codeword that the reader has found. If all of its bits are there, this finds one, too. */
static int
zlib_says_symbol(const uint8_t *in, const SaidCodes *c, uint64_t *i, uint32_t *symbol FOR_PROOFS(int k) FOR_PROOFS(int m))
PROMISE(
	needs(object(i, sizeof(*i)) && object(symbol, sizeof(*symbol)) && object(c, sizeof(*c)) && CODE_RIGHT(c->first, c->end, SYMBOLS) && SAID_AT(in, *i) && *i - said_at <= 48)
	writes(*i, *symbol, said.status, said_k, said_n)
	gives(!returned || (said.status == before(said.status) && SAID_BEGINS(c, SAID_REST(before(*i)), said_k, said_n)))
	gives(!returned || (*symbol == c->symbol[said_k] && *i == before(*i) + said_n && SAID_HAS(before(*i), said_n)))
	gives(returned || said.status == SAYS_WRONG || (said.status == SAYS_SHORT && !SAID_HAS(before(*i), 15)))
	gives(returned || !SAID_BEGINS(c, SAID_REST(before(*i)), k, m) || !SAID_HAS(before(*i), m))
)
{
	uint32_t value = 0, bit;
	for (int n = 1; n <= 15; n++)
	LOOP(
		writes(n, value, bit, *i, *symbol, said.status, said_k, said_n)
		keeps(n >= 1 && n <= 16 && *i == entered(*i) + n - 1 && said.status == entered(said.status) && SAID_HAS(entered(*i), n - 1))
		keeps(value == SAID_NUMBER(SAID_REST(entered(*i)), n - 1))
		keeps(!SAID_BEGINS(c, SAID_REST(entered(*i)), k, m) || m >= n)
		lessens(16 - n)
	)
	{
		if (!zlib_says_read(in, i, 1, &bit))
			return 0;
		value = 2 * value + bit;
		if (c->first[n] <= value && value - c->first[n] < c->end[n] - c->end[n - 1]) {
			BECAUSE(said_n = n; said_k = c->end[n - 1] + (value - c->first[n]));
			*symbol = c->symbol[c->end[n - 1] + (value - c->first[n])];
			return 1;
		}
	}
	return zlib_says_need(0);
}

/* ---- Steps ---- */

/* The next n bytes: each has this value, or is a copy of the one which is so far before it. */
static void
zlib_says_bytes(uint32_t n, int copied, uint32_t value)
{
	if (any_place >= 0 && said.to <= (uint64_t) any_place && (uint64_t) any_place < said.to + n) {
		said.copied = copied;
		said.source = copied ? any_place - value : value;
	}
	said.to += n;
}

static void
zlib_says_behind(void)
{
	said.status = said.last ? SAYS_COMPLETE : SAYS_RUNNING;
	said.next = SAYS_BLOCK;
}

/* The next eight bits, which are a byte of the data */
static int
zlib_says_byte(const uint8_t *in, uint64_t *i, uint32_t *value)
{
	if (8 * said.size < *i + 8) {
		said.status = SAYS_SHORT;
		return 0;
	}
	*value = in[*i / 8 - said.from];
	*i += 8;
	return 1;
}

static void
zlib_says_header(const uint8_t *in)
{
	uint64_t i = 0;
	uint32_t cmf, flg;
	if (!zlib_says_byte(in, &i, &cmf) || !zlib_says_byte(in, &i, &flg))
		return;
	if (!zlib_says_need(cmf % 16 == 8 && cmf / 16 <= 7 && (cmf * 256 + flg) % 31 == 0 && flg / 32 % 2 == 0))
		return;
	said.bit = i;
	said.next = SAYS_BLOCK;
}

/* Make the codes for literals and lengths, and for distances. */
static int
zlib_says_both(int literals, int distances)
PROMISE(
	needs(literals >= 0 && literals <= ZLIB_LITLEN && distances >= 0 && distances <= ZLIB_DISTANCES && SIZES_SMALL(said_lengths, literals + distances))
	writes(said.status, CODE_CHANGES)
	gives(returned ? said.status == before(said.status) && SAID_LISTS && SAID_CODES_RIGHT && said_literal_count == literals && said_distance_count == distances :
		said.status == SAYS_WRONG)
)
{
	BECAUSE(said_literal_count = literals; said_distance_count = distances);
	return zlib_says_need(zlib_says_code(&said_literals, said_lengths, 0, literals FOR_PROOFS(said_literal_ranks))) &&
		zlib_says_need(zlib_says_code(&said_distances, said_lengths, literals, distances FOR_PROOFS(said_distance_ranks)));
}

/* The lengths that a block with fixed codes has */
/* Where the lengths of the third code come: that for symbol s is number ORDER_OF(s). */
#define ORDER_OF(s) ((s) < 16 ? ((s) == 0 ? 3u : (s) < 8 ? 19u - 2 * (s) : 2u * (s) - 12) : (s) - 16u)
#define THREE_BITS(in, i) (SAID_WORD(in, i) & 7)

/* What the first bits of a block say */
#define HEAD_KIND(w) ((w) >> 1 & 3)
#define HEAD_LISTED(w) (((w) >> 13 & 15) + 4)
#define HEAD_STORED(i) (((i) + 3 + 7) / 8 * 8)
#define HEAD_LENGTH(in, i) (SAID_WORD(in, HEAD_STORED(i)) & 0xffff)
#define HEAD_BITS(w, i) (HEAD_KIND(w) == 0 ? HEAD_STORED(i) - (i) + 32 : HEAD_KIND(w) == 2 ? 17 + 3 * HEAD_LISTED(w) : 3)
#define ORDER_CODE_CHANGES said_order HIDDEN(said_order_ranks, ranks, tally) ALSO(order_say) ALSO(sizes_say)
#define ORDER_CHANGES said_first, ORDER_CODE_CHANGES
#define ORDER_RIGHT CLOSED(order_say, SPACE(said_order.end) == 1u << MAX_BITS && CODE_RIGHT(said_order.first, said_order.end, SYMBOLS) && \
	LIST_RIGHT(said_order_ranks, said_order.end, said_order.symbol, said_first, 19) && FIRSTS_FOLLOW(said_order.first, said_order.end) && SIZES_SMALL(said_first, 19) && \
	whichever(size_k, 19, said_first[size_k] <= 7))
#define BLOCK_CHANGES LENGTH_CHANGES, said.last, said.left, said.literals, said.count, ORDER_CHANGES
#define LENGTH_CHANGES said.status, said.next, said.bit, said.done, said_word, said_at, said_lengths, CODE_CHANGES
#define SAID_BLOCK(in, w, i) (said.last == (int) ((w) & 1) && said.bit == (i) + HEAD_BITS(w, i) && SAID_HAS(said.bit, 0) && ( \
	HEAD_KIND(w) == 0 ? (HEAD_LENGTH(in, i) ^ (SAID_WORD(in, HEAD_STORED(i)) >> 16 & 0xffff)) == 0xffff && (HEAD_LENGTH(in, i) ? \
		said.status == SAYS_RUNNING && said.next == SAYS_STORED && said.left == HEAD_LENGTH(in, i) : \
		said.status == (said.last ? SAYS_COMPLETE : SAYS_RUNNING) && said.next == SAYS_BLOCK) : \
	HEAD_KIND(w) == 1 ? said.status == SAYS_RUNNING && said.next == SAYS_SYMBOLS && SAID_LISTS && SAID_CODES_RIGHT && \
		said_literal_count == 288 && said_distance_count == 32 && FIXED_SIZES(said_lengths) : \
	HEAD_KIND(w) == 2 && said.status == SAYS_RUNNING && said.next == SAYS_LENGTHS && said.done == 0 && ORDER_RIGHT && \
		said.literals == 257 + ((w) >> 3 & 31) && said.literals <= 286 && said.count == said.literals + 1 + ((w) >> 8 & 31) && \
		whichever(size_k, 19, said_first[size_k] == (ORDER_OF(size_k) < HEAD_LISTED(w) ? THREE_BITS(in, (i) + 17 + 3 * ORDER_OF(size_k)) : 0))))

/* Which symbols the lengths of the third code are for */
static const uint8_t said_symbols[19] = { 16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15 };

/* The lengths of the third code: so many are listed, and the others are 0. */
#define FIRST_LENGTH(in, i, listed, s) (ORDER_OF(s) < (listed) ? THREE_BITS(in, (i) + 3 * ORDER_OF(s)) : 0)
static int
zlib_says_first(const uint8_t *in, uint64_t *i, uint32_t listed)
PROMISE(
	needs(object(i, sizeof(*i)) && said.status == SAYS_RUNNING && listed >= 4 && listed <= 19 && SAID_READABLE(in, *i, 8) && SAID_NEAR(*i + 57) && SAID_HAS(*i, 0))
	writes(*i, said.status, said_word, said_at, said_first ALSO(order_say))
	gives(returned ? said.status == SAYS_RUNNING && *i == before(*i) + 3 * listed && SAID_HAS(*i, 0) : said.status == SAYS_SHORT && !SAID_HAS(before(*i), 3 * listed))
	gives(!returned || whichever(size_k, 19, said_first[size_k] == FIRST_LENGTH(in, before(*i), listed, size_k)))
)
{
	memset(said_first, 0, sizeof(said_first));
	for (uint32_t k = 0; k < listed; k++)
	LOOP(
		writes(k, *i, said_first, said.status, said_word, said_at)
		keeps(k <= listed && *i == entered(*i) + 3 * k && said.status == SAYS_RUNNING && SAID_HAS(*i, 0))
		keeps(whichever(size_k, 19, said_first[size_k] == FIRST_LENGTH(in, entered(*i), k, size_k)))
		lessens(listed - k)
	)
	{
		uint32_t length;
		BECAUSE(LOOK_FROM(in, *i));
		if (!zlib_says_read(in, i, 3, &length))
			return 0;
		said_first[said_symbols[k]] = length;
	}
	return 1;
}

/* The third code */
static int
zlib_says_order(void)
PROMISE(
	needs(whichever(size_k, 19, said_first[size_k] <= 7))
	writes(said.status, ORDER_CODE_CHANGES)
	gives(returned ? said.status == before(said.status) && ORDER_RIGHT : said.status == SAYS_WRONG)
)
{
	if (!zlib_says_need(zlib_says_code(&said_order, said_first, 0, 19 FOR_PROOFS(said_order_ranks))))
		return 0;
	const int complete = zlib_says_complete(said_first, 19);
	BECAUSE(tally_space(said_order.end, 19));
	return zlib_says_need(complete);
}

/* What the three kinds of blocks start with. They begin at said.bit, and the word there is known. */
#define HEAD_NEEDS(in, kind, more) (said.status == SAYS_RUNNING && said.next == SAYS_BLOCK && SAID_READABLE(in, said.bit, more) && SAID_NEAR(said.bit + 100) && \
	said_at == said.bit && said_word == SAID_WORD(in, said_at) && SAID_HAS(said.bit, 3) && HEAD_KIND(said_word) == (kind) && last == (said_word & 1))
#define HEAD_GIVES(in) (said.status == SAYS_WRONG || (said.status == SAYS_SHORT ? !SAID_HAS(before(said.bit), HEAD_BITS(SAID_WORD(in, before(said.bit)), before(said.bit))) : \
	SAID_BLOCK(in, SAID_WORD(in, before(said.bit)), before(said.bit))))

/* Proof: closed-input */
static void
zlib_says_uncompressed(const uint8_t *in, uint32_t last)
PROMISE(
	needs(HEAD_NEEDS(in, 0, 8))
	writes(said.status, said.next, said.bit, said.last, said.left, said_word, said_at)
	gives(HEAD_GIVES(in))
)
{
	uint64_t i = (said.bit + 3 + 7) / 8 * 8;
	uint32_t length, inverted;
	BECAUSE(LOOK_FROM(in, i));
	if (!zlib_says_read(in, &i, 16, &length) || !zlib_says_read(in, &i, 16, &inverted) || !zlib_says_need(length + inverted == 65535))
		return;
	said.last = last;
	said.bit = i;
	said.next = SAYS_STORED;
	said.left = length;
	if (length == 0)
		zlib_says_behind();
}

static void
zlib_says_fixed(uint32_t last)
PROMISE(
	needs(said.status == SAYS_RUNNING && last <= 1 && said.bit < 1ull << 45 && SAID_HAS(said.bit, 3))
	writes(said.status, said.next, said.bit, said.last, said_lengths, CODE_CHANGES)
	gives(said.status == SAYS_WRONG || (said.status == SAYS_RUNNING && said.next == SAYS_SYMBOLS && said.bit == before(said.bit) + 3 && said.last == (int) last && SAID_LISTS && SAID_CODES_RIGHT &&
		said_literal_count == 288 && said_distance_count == 32 && FIXED_SIZES(said_lengths)))
)
{
	for (int s = 0; s < 320; s++)
	LOOP(
		writes(s, said_lengths)
		keeps(s >= 0 && s <= 320 && (size_k < 0 || size_k >= s || said_lengths[size_k] == FIXED_LENGTH(size_k)))
		lessens(320 - s)
	)
		said_lengths[s] = FIXED_LENGTH(s);
	if (!zlib_says_both(288, 32))
		return;
	said.last = last;
	said.bit += 3;
	said.next = SAYS_SYMBOLS;
}

/* How many lengths there are, and those of the third code. Proof: closed-tables; closed-input */
static void
zlib_says_lists(const uint8_t *in, uint32_t last)
PROMISE(
	needs(HEAD_NEEDS(in, 2, 24))
	writes(said.status, said.next, said.bit, said.last, said.literals, said.count, said.done, said_word, said_at, ORDER_CHANGES)
	gives(HEAD_GIVES(in))
)
{
	uint64_t i = said.bit + 3;
	uint32_t literals, distances, listed;
	if (!zlib_says_read(in, &i, 5, &literals) || !zlib_says_read(in, &i, 5, &distances) || !zlib_says_read(in, &i, 4, &listed))
		return;
	literals += 257;
	distances += 1;
	listed += 4;
	if (!zlib_says_need(literals <= 286) || !zlib_says_first(in, &i, listed) || !zlib_says_order())
		return;
	said.last = last;
	said.bit = i;
	said.next = SAYS_LENGTHS;
	said.literals = literals;
	said.count = literals + distances;
	said.done = 0;
}

/* The head of a block, with the lengths of the third code. Proof: closed-tables; closed-input */
static void
zlib_says_start(const uint8_t *in)
PROMISE(
	needs(said.status == SAYS_RUNNING && said.next == SAYS_BLOCK && SAID_READABLE(in, said.bit, 24) && SAID_NEAR(said.bit + 100))
	writes(BLOCK_CHANGES)
	gives(HEAD_GIVES(in))
)
{
	uint64_t i = said.bit;
	uint32_t last, type;
	BECAUSE(LOOK_FROM(in, i));
	if (!zlib_says_read(in, &i, 1, &last) || !zlib_says_read(in, &i, 2, &type))
		return;
	if (type == 0)
		zlib_says_uncompressed(in, last);
	else if (type == 1)
		zlib_says_fixed(last);
	else if (type == 2)
		zlib_says_lists(in, last);
	else
		zlib_says_need(0);
}

/* How many lengths a symbol stands for, and which one. The word has the bits behind the codeword. */
#define RUN_BITS(symbol) ((symbol) < 16 ? 0 : (symbol) == 16 ? 2 : (symbol) == 17 ? 3 : 7)
#define RUN_TIMES(symbol, w) ((symbol) < 16 ? 1 : (uint32_t) LOW(w, RUN_BITS(symbol)) + ((symbol) == 18 ? 11 : 3))
#define SAID_RUN said_order.symbol[said_k & 511]
#define SAID_TIMES RUN_TIMES(SAID_RUN, said_word >> said_n)
/* All bits of the length that the reader has found are there. */
static int found_k, found_n;
#define SAID_HAS_RUN(i) (SAID_BEGINS(&said_order, said_word, found_k, found_n) && SAID_HAS(i, found_n + RUN_BITS(said_order.symbol[found_k & 511])))
/* The length in front of the next one. The promises can't speak of its place later. */
static uint8_t said_previous;
#define PREVIOUS_LENGTH (said.done ? said_lengths[said.done - (said.done > 0)] : 0)
#define RUN_VALUE(symbol, last) ((symbol) < 16 ? (symbol) : (symbol) == 16 ? (last) : 0)
#define SAID_LENGTHS_STAY(n) (size_k < 0 || size_k >= (int) (n) || said_lengths[size_k] == before(said_lengths[size_k < 0 || size_k >= 458 ? 0 : size_k]))

static void
zlib_says_length(const uint8_t *in)
PROMISE(
	needs(said.status == SAYS_RUNNING && said.next == SAYS_LENGTHS && SAID_READABLE(in, said.bit, 8) && ORDER_RIGHT)
	needs(said.literals >= 257 && said.literals <= 286 && said.count > said.literals && said.count <= said.literals + 32 && said.done < said.count && SIZES_SMALL(said_lengths, said.done))
	needs(said_previous == PREVIOUS_LENGTH)
	writes(LENGTH_CHANGES, said_k, said_n)
	gives(said_word == SAID_WORD(in, before(said.bit)) && SAID_LENGTHS_STAY(before(said.done)))
	gives(said.status == SAYS_WRONG || (said.status == SAYS_SHORT ? !SAID_HAS(before(said.bit), 22) && !SAID_HAS_RUN(before(said.bit)) : said.status == SAYS_RUNNING && SAID_BEGINS(&said_order, said_word, said_k, said_n) &&
		SAID_RUN < 19 && said.bit == before(said.bit) + said_n + RUN_BITS(SAID_RUN) && SAID_HAS(said.bit, 0) && (SAID_RUN != 16 || before(said.done) != 0) && before(said.done) + SAID_TIMES <= said.count))
	gives(said.status != SAYS_RUNNING || size_k < (int) before(said.done) || size_k >= (int) (before(said.done) + SAID_TIMES) ||
		said_lengths[size_k] == RUN_VALUE(SAID_RUN, said_previous))
	gives(said.status != SAYS_RUNNING || SIZES_SMALL(said_lengths, before(said.done) + SAID_TIMES))
	gives(said.status != SAYS_RUNNING || (before(said.done) + SAID_TIMES < said.count ? said.next == SAYS_LENGTHS && said.done == before(said.done) + SAID_TIMES && ORDER_RIGHT :
		said.next == SAYS_SYMBOLS && SAID_LISTS && SAID_CODES_RIGHT && said_literal_count == (int) said.literals && said_distance_count == (int) (said.count - said.literals)))
)
{
	uint64_t i = said.bit;
	uint32_t symbol, times = 1, value = 0;
	BECAUSE(LOOK_FROM(in, i));
	if (!zlib_says_symbol(in, &said_order, &i, &symbol FOR_PROOFS(found_k) FOR_PROOFS(found_n)))
		return;
	BECAUSE(listed_symbol(said_order_ranks, said_order.end, said_order.symbol, said_first, 19, said_k, said_n));
	BECAUSE(if (SAID_BEGINS(&said_order, said_word, found_k, found_n)) only_one(said_order.first, said_order.end, said_word, said_k, said_n, found_k, found_n));
	BECAUSE(if (said.done) small_size(said_lengths, said.done, said.done - 1));
	if (symbol == 16) {
		if (!zlib_says_need(said.done != 0) || !zlib_says_read(in, &i, 2, &times))
			return;
		value = said_lengths[said.done - 1];
		times += 3;
	} else if (symbol == 17) {
		if (!zlib_says_read(in, &i, 3, &times))
			return;
		times += 3;
	} else if (symbol == 18) {
		if (!zlib_says_read(in, &i, 7, &times))
			return;
		times += 11;
	} else
		value = symbol;
	if (!zlib_says_need(said.done + times <= said.count))
		return;
	for (uint32_t k = 0; k < times; k++)
	LOOP(
		writes(k, said_lengths)
		keeps(k <= times)
		keeps(size_k < 0 || size_k >= (int) (said.done + k) || said_lengths[size_k] == (size_k < (int) said.done ? entered(said_lengths[size_k < 0 || size_k >= 458 ? 0 : size_k]) : value))
		keeps(said.done == 0 || said_lengths[said.done - 1] == entered(said_lengths[said.done - (said.done > 0)]))
		lessens(times - k)
	)
		said_lengths[said.done + k] = value;
	if (said.done + times < said.count) {
		said.bit = i;
		said.done += times;
		return;
	}
	if (!zlib_says_need(said_lengths[256] != 0) || !zlib_says_both(said.literals, said.count - said.literals))
		return;
	said.bit = i;
	said.next = SAYS_SYMBOLS;
}

/* For the symbols from 257 on, and for those of distances: the number of extra bits, and the
 * smallest value */
static const uint16_t said_length_table[29][2] = {
	{ 0, 3 }, { 0, 4 }, { 0, 5 }, { 0, 6 }, { 0, 7 }, { 0, 8 }, { 0, 9 }, { 0, 10 }, { 1, 11 }, { 1, 13 },
	{ 1, 15 }, { 1, 17 }, { 2, 19 }, { 2, 23 }, { 2, 27 }, { 2, 31 }, { 3, 35 }, { 3, 43 }, { 3, 51 }, { 3, 59 },
	{ 4, 67 }, { 4, 83 }, { 4, 99 }, { 4, 115 }, { 5, 131 }, { 5, 163 }, { 5, 195 }, { 5, 227 }, { 0, 258 },
};
static const uint16_t said_distance_table[30][2] = {
	{ 0, 1 }, { 0, 2 }, { 0, 3 }, { 0, 4 }, { 1, 5 }, { 1, 7 }, { 2, 9 }, { 2, 13 }, { 3, 17 }, { 3, 25 },
	{ 4, 33 }, { 4, 49 }, { 5, 65 }, { 5, 97 }, { 6, 129 }, { 6, 193 }, { 7, 257 }, { 7, 385 }, { 8, 513 }, { 8, 769 },
	{ 9, 1025 }, { 9, 1537 }, { 10, 2049 }, { 10, 3073 }, { 11, 4097 }, { 11, 6145 }, { 12, 8193 }, { 12, 12289 },
	{ 13, 16385 }, { 13, 24577 },
};

/* No step makes a damaged stream right again. The same for a loop */
#define STAYS_WRONG (before(said.status) != SAYS_WRONG || said.status == SAYS_WRONG)
#define STAYED_WRONG (entered(said.status) != SAYS_WRONG || said.status == SAYS_WRONG)
/* And while the reader reads a head, one that has stopped doesn't go on. */
#define STAYS_STOPPED (before(said.status) == SAYS_RUNNING || said.status == before(said.status))
#define STAYED_STOPPED (entered(said.status) == SAYS_RUNNING || said.status == entered(said.status))
#define SAID_CHANGES said.status, said.next, said.bit, said.to, said.copied, said.source, said_k, said_n, said_one, said_one_n, said_two, said_two_n, said_word, said_at
/* The codewords of a token: that of a literal or length, and that of a distance */
static int said_one, said_one_n, said_two, said_two_n;
#define SAID_FIRST said_literals.symbol[said_one & 511]
#define SAID_EXTRA said_length_table[SAID_FIRST - 257][0]
#define SAID_LENGTH(w) (said_length_table[SAID_FIRST - 257][1] + LOW((w) >> said_one_n, SAID_EXTRA))
#define SAID_AT_TWO (said_one_n + SAID_EXTRA)
#define SAID_SECOND said_distances.symbol[said_two & 511]
#define SAID_FURTHER said_distance_table[SAID_SECOND][0]
#define SAID_DISTANCE(w) (said_distance_table[SAID_SECOND][1] + LOW((w) >> (SAID_AT_TWO + said_two_n), SAID_FURTHER))
/* Any place of the output is as before, or among the next n bytes. */
#define SAID_PLACED(n, is_copy, value) (any_place >= 0 && before(said.to) <= (uint64_t) any_place && (uint64_t) any_place < before(said.to) + (n) ? \
	said.copied == (is_copy) && said.source == ((is_copy) ? any_place - (uint64_t) (value) : (uint64_t) (value)) : \
	said.copied == before(said.copied) && said.source == before(said.source))
#define SAID_LITERAL(w) (SAID_FIRST < 256 && said.status == SAYS_RUNNING && said.next == SAYS_SYMBOLS && \
	said.bit == before(said.bit) + said_one_n && said.to == before(said.to) + 1 && SAID_PLACED(1, 0, SAID_FIRST))
#define SAID_END(w) (SAID_FIRST == 256 && said.status == (said.last ? SAYS_COMPLETE : SAYS_RUNNING) && said.next == SAYS_BLOCK && \
	said.bit == before(said.bit) + said_one_n && said.to == before(said.to) && SAID_PLACED(0, 0, 0))
#define SAID_MATCH(w) (SAID_FIRST > 256 && SAID_FIRST < 286 && SAID_BEGINS(&said_distances, (w) >> SAID_AT_TWO, said_two, said_two_n) && SAID_SECOND < 30 && \
	said.status == SAYS_RUNNING && said.next == SAYS_SYMBOLS && said.bit == before(said.bit) + SAID_AT_TWO + said_two_n + SAID_FURTHER && \
	SAID_DISTANCE(w) <= before(said.to) && said.to == before(said.to) + SAID_LENGTH(w) && SAID_PLACED(SAID_LENGTH(w), 1, SAID_DISTANCE(w)))

/* The bits of this step aren't all there, if the reader has found these two codewords. */
#define SAID_LACKS(i, w, k, n, far_k, far_n) (!SAID_BEGINS(&said_literals, w, k, n) || !SAID_HAS(i, n) || (said_literals.symbol[(k) & 511] > 256 && said_literals.symbol[(k) & 511] < 286 && \
	SAID_LACKS_FAR(i, w, (n) + said_length_table[(said_literals.symbol[(k) & 511] - 257) & 31][0], far_k, far_n)))
#define SAID_LACKS_FAR(i, w, behind, far_k, far_n) (!SAID_HAS(i, behind) || !SAID_BEGINS(&said_distances, (w) >> (behind), far_k, far_n) || !SAID_HAS(i, (behind) + (far_n)) || \
	(said_distances.symbol[(far_k) & 511] < 30 && !SAID_HAS(i, (behind) + (far_n) + said_distance_table[said_distances.symbol[(far_k) & 511] & 31][0])))

static void
zlib_says_token(const uint8_t *in FOR_PROOFS(int k) FOR_PROOFS(int n) FOR_PROOFS(int far_k) FOR_PROOFS(int far_n))
PROMISE(
	needs(said.status == SAYS_RUNNING && said.next == SAYS_SYMBOLS && said.to < 1ull << 42 && SAID_CODES_RIGHT && SAID_READABLE(in, said.bit, 0))
	writes(SAID_CHANGES)
	gives(said_word == SAID_WORD(in, before(said.bit)))
	gives(said.status == SAYS_WRONG || (said.status == SAYS_SHORT ? !SAID_HAS(before(said.bit), 48) && SAID_LACKS(before(said.bit), said_word, k, n, far_k, far_n) :
		SAID_HAS(said.bit, 0) && SAID_BEGINS(&said_literals, said_word, said_one, said_one_n)))
	gives(said.status == SAYS_WRONG || said.status == SAYS_SHORT || SAID_LITERAL(said_word) || SAID_END(said_word) || SAID_MATCH(said_word))
)
{
	uint64_t i = said.bit;
	uint32_t symbol, extra, length, distance;
	BECAUSE(LOOK_FROM(in, i));
	if (!zlib_says_symbol(in, &said_literals, &i, &symbol FOR_PROOFS(k) FOR_PROOFS(n)))
		return;
	BECAUSE(said_one = said_k; said_one_n = said_n);
	BECAUSE(if (SAID_BEGINS(&said_literals, said_word, k, n)) only_one(said_literals.first, said_literals.end, said_word, said_k, said_n, k, n));
	if (symbol < 256) {
		said.bit = i;
		zlib_says_bytes(1, 0, symbol);
		return;
	}
	if (symbol == 256) {
		said.bit = i;
		zlib_says_behind();
		return;
	}
	if (!zlib_says_need(symbol - 257 < 29) || !zlib_says_read(in, &i, said_length_table[symbol - 257][0], &extra))
		return;
	length = said_length_table[symbol - 257][1] + extra;
#ifdef CBMC
	const uint64_t behind = SAID_REST(i);
#endif
	if (!zlib_says_symbol(in, &said_distances, &i, &symbol FOR_PROOFS(far_k) FOR_PROOFS(far_n)))
		return;
	BECAUSE(said_two = said_k; said_two_n = said_n);
	BECAUSE(if (SAID_BEGINS(&said_distances, behind, far_k, far_n)) only_one(said_distances.first, said_distances.end, behind, said_k, said_n, far_k, far_n));
	if (!zlib_says_need(symbol < 30) || !zlib_says_read(in, &i, said_distance_table[symbol][0], &extra))
		return;
	distance = said_distance_table[symbol][1] + extra;
	if (!zlib_says_need(distance <= said.to))
		return;
	said.bit = i;
	zlib_says_bytes(length, 1, distance);
}

/* The next byte of a block that isn't compressed */
static void
zlib_says_stored(const uint8_t *in)
{
	uint64_t i = said.bit;
	uint32_t value;
	if (!zlib_says_byte(in, &i, &value))
		return;
	said.bit = i;
	zlib_says_bytes(1, 0, value);
	if (--said.left == 0)
		zlib_says_behind();
}

/* One step. The data at `in` starts with the byte number said.from. */
static void
zlib_says(const uint8_t *in)
{
	if (said.status != SAYS_RUNNING)
		return;
	switch (said.next) {
	case SAYS_HEADER:
		zlib_says_header(in);
		return;
	case SAYS_BLOCK:
		zlib_says_start(in);
		return;
	case SAYS_STORED:
		zlib_says_stored(in);
		return;
	case SAYS_LENGTHS:
		zlib_says_length(in);
		return;
	default:
		zlib_says_token(in FOR_PROOFS(0) FOR_PROOFS(0) FOR_PROOFS(0) FOR_PROOFS(0));
	}
}

/* So many steps */
static void
zlib_says_steps(const uint8_t *in, uint32_t n)
{
	while (n--)
		zlib_says(in);
}

#ifdef CBMC
/* So many bytes of such a block. They are the data at `in`. */
#define STORED_STEP said.status, said.next, said.bit, said.to, said.left, said.copied, said.source
static void
zlib_says_bytes_here(const uint8_t *in, uint32_t n)
PROMISE(
	needs(n <= ZLIB_MOST && object(in, n) && said.status == SAYS_RUNNING && said.next == SAYS_STORED && n <= said.left && said.to < 1ull << 41)
	needs(said.bit < 1ull << 45 && said.bit % 8 == 0 && said.bit / 8 == said.from && SAID_HAS(said.bit, 8 * (uint64_t) n))
	writes(STORED_STEP)
	gives(said.bit == before(said.bit) + 8 * (uint64_t) n && said.to == before(said.to) + n && said.left == before(said.left) - n)
	gives(n == 0 || said.left != 0 ? said.status == SAYS_RUNNING && said.next == SAYS_STORED :
		said.status == (said.last ? SAYS_COMPLETE : SAYS_RUNNING) && said.next == SAYS_BLOCK)
	gives(any_place >= 0 && before(said.to) <= (uint64_t) any_place && (uint64_t) any_place < said.to ? !said.copied && said.source == in[any_place - before(said.to)] :
		said.copied == before(said.copied) && said.source == before(said.source))
)
{
	for (uint32_t k = 0; k < n; k++)
	LOOP(
		writes(k, STORED_STEP)
		keeps(k <= n && said.bit == entered(said.bit) + 8 * (uint64_t) k && said.to == entered(said.to) + k && said.left == entered(said.left) - k)
		keeps(k == 0 || said.left != 0 ? said.status == SAYS_RUNNING && said.next == SAYS_STORED :
			said.status == (said.last ? SAYS_COMPLETE : SAYS_RUNNING) && said.next == SAYS_BLOCK)
		keeps(any_place >= 0 && entered(said.to) <= (uint64_t) any_place && (uint64_t) any_place < said.to ? !said.copied && said.source == in[any_place - entered(said.to)] :
			said.copied == entered(said.copied) && said.source == entered(said.source))
		lessens(n - k)
	)
		zlib_says_stored(in);
}
#endif

/* ---- What the reader does with its data ---- */

/* Another stream begins. */
static void
zlib_says_restart(void)
{
	memset(&said, 0, sizeof(said));
}

/* These bytes come next in the stream. */
static void
zlib_says_part(const uint8_t *part, size_t n)
{
	if (any_byte >= 0 && said.size <= (uint64_t) any_byte && (uint64_t) any_byte - said.size < n)
		said.byte = part[any_byte - said.size];
	said.size += n;
	said.waits = 0;
}

/* The reader now counts its input from so many bytes later on. */
static void
zlib_says_gone(size_t n)
{
	said.gone += n;
}

/* The next steps get the byte number n of the reader's input. */
static void
zlib_says_from(size_t n)
{
	said.from = said.gone + n;
}

#ifdef CBMC
#define NO_ROOM (no_room > DISTANCE_ROOM)
#else
#define NO_ROOM 0
#endif
/* The reader can try the next steps and go back. That is only right if the program can't do them. */
static void
zlib_says_try(void)
{
	said_before = said;
}

static void
zlib_says_back(void)
{
	__CPROVER_assert(said.status == SAYS_SHORT || said.status == SAYS_WRONG || NO_ROOM, "the next step isn't possible");
	said = said_before;
	said.waits = 1;
}

/* ---- One entry of the tables ---- */

#ifdef CBMC
/* The codes of the tables are those of the stream. This looks at any symbol of both. */
anything(same_k);
#define SAME_ROW(name, code, n) (name##_end[n] == (code).end[n] && name##_firsts[n] == (code).first[n])
#define SAME_ROWS(name, code) (name##_end[0] == (code).end[0] && SAME_ROW(name, code, 1) && SAME_ROW(name, code, 2) && SAME_ROW(name, code, 3) && \
	SAME_ROW(name, code, 4) && SAME_ROW(name, code, 5) && SAME_ROW(name, code, 6) && SAME_ROW(name, code, 7) && SAME_ROW(name, code, 8) && \
	SAME_ROW(name, code, 9) && SAME_ROW(name, code, 10) && SAME_ROW(name, code, 11) && SAME_ROW(name, code, 12) && SAME_ROW(name, code, 13) && \
	SAME_ROW(name, code, 14) && SAME_ROW(name, code, 15))
#define SAME_SYMBOL(name, code, k) ((k) < 0 || (k) >= name##_end[MAX_BITS] || name##_symbol[k] == (code).symbol[k])
#define SAME_CODES CLOSED(same_say, SAME_ROWS(litlen, said_literals) && SAME_ROWS(distance, said_distances) && \
	SAME_SYMBOL(litlen, said_literals, same_k) && SAME_SYMBOL(distance, said_distances, same_k))

/* Whichever row this is, it has as many symbols in both, and they are the same. Proof: z3 */
static void
same_row(const uint16_t *end, const uint16_t *symbol, const uint8_t *sizes, const uint16_t *its_ranks, const SaidCodes *c, const uint8_t *others, int start, int count)
PROMISE(
	needs(SORTED_BOTH(end, symbol, sizes, its_ranks, c, others, start, count))
	writes()
	gives(ROW_IN_BOTH(end, symbol, c))
)
{
	if (!IS_ROW(row_n) || row_k < 0 || row_k >= SYMBOLS)
		return;
	const int n = row_n, k = row_k;
	same_ranks(ranks, its_ranks, sizes, others, start, count, count);
	if (k >= end[n] - end[n - 1])
		return;
	const int s = symbol[end[n - 1] + k], other = c->symbol[c->end[n - 1] + k];
	same_ranks(ranks, its_ranks, sizes, others, start, count, s);
	same_size(sizes, others, start + count, start + s);
	rank_step(its_ranks, others + start, count, s);
	rank_step(its_ranks, others + start, count, other);
	if (s < other)
		ranks_rise(its_ranks, others + start, count, s + 1, other);
	if (other < s)
		ranks_rise(its_ranks, others + start, count, other + 1, s);
}

/* So this is true for symbol k of those with n bits. Proof: choose */
static void
same_place(const uint16_t *end, const uint16_t *symbol, const SaidCodes *c, int n, int k)
PROMISE(
	needs(object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && object(symbol, sizeof(uint16_t) * SORTED) && object(c, sizeof(*c)))
	needs(IS_ROW(n) && k >= 0 && k < SYMBOLS && END_RISES(SYMBOLS, end, n) && END_RISES(SYMBOLS, c->end, n))
	needs(ROW_IN_BOTH(end, symbol, c) && choose(row_n, n) && choose(row_k, k))
	writes()
	gives(SAME_AT(end, symbol, c->end, c->symbol, n, k))
)
{
}

/* So all rows are. */
static void
same_rows(const uint16_t *end, const uint16_t *symbol, const SaidCodes *c)
PROMISE(
	needs(BOTH_RISE(end, symbol, c) && ROW_IN_BOTH(end, symbol, c))
	writes()
	gives(SAME_ENDS(end, c->end))
)
{
	for (int n = 1; n <= MAX_BITS; n++)
	LOOP(writes(n) keeps(n >= 1 && n <= MAX_BITS + 1 && ENDS_UP_TO(end, c->end, n)) lessens(MAX_BITS + 1 - n))
		same_place(end, symbol, c, n, 0);
}

/* So both fit or don't. */
static void
same_space(const uint16_t *a, const uint16_t *b)
PROMISE(
	needs(object(a, sizeof(uint16_t) * (MAX_BITS + 1)) && object(b, sizeof(uint16_t) * (MAX_BITS + 1)) && a[0] == 0 && b[0] == 0 && SAME_ENDS(a, b))
	writes()
	gives(!SPACE_RIGHT(a) == !SPACE_RIGHT(b))
)
{
}

/* Both together. Proof: z3 */
static void
same_ends(const uint16_t *end, const uint16_t *symbol, const uint8_t *sizes, const uint16_t *its_ranks, const SaidCodes *c, const uint8_t *others, int start, int count)
PROMISE(
	needs(SORTED_BOTH(end, symbol, sizes, its_ranks, c, others, start, count))
	writes()
	gives(SAME_ENDS(end, c->end) && !SPACE_RIGHT(end) == !SPACE_RIGHT(c->end))
)
{
	same_row(end, symbol, sizes, its_ranks, c, others, start, count);
	same_rows(end, symbol, c);
	same_space(end, c->end);
}

/* The first codewords only depend on the rows. */
static void
same_firsts(const uint32_t *first, const uint16_t *end, const SaidCodes *c)
PROMISE(
	needs(object(first, sizeof(uint32_t) * (MAX_BITS + 1)) && object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && object(c, sizeof(*c)))
	needs(CODE_RIGHT(first, end, SYMBOLS) && c->end[0] == 0 && FIRSTS_FOLLOW(c->first, c->end) && SAME_ENDS(end, c->end))
	writes()
	gives(SAME_FIRSTS(first, c->first))
)
{
}

/* Each symbol is in one of the rows. */
static void
same_symbols(const uint16_t *end, const uint16_t *symbol, const SaidCodes *c)
PROMISE(
	needs(BOTH_RISE(end, symbol, c) && ROW_IN_BOTH(end, symbol, c) && SAME_ENDS(end, c->end))
	writes()
	gives(same_k < 0 || same_k >= end[MAX_BITS] || symbol[same_k] == c->symbol[same_k])
)
{
	if (same_k < 0 || same_k >= end[MAX_BITS])
		return;
	int row = 1;
	while (row < MAX_BITS && same_k >= end[row])
	LOOP(writes(row) keeps(row >= 1 && row <= MAX_BITS && same_k >= end[row - 1]) lessens(MAX_BITS - row))
		row++;
	same_place(end, symbol, c, row, same_k - end[row - 1]);
}

/* So both are the same code. Proof: z3 */
static void
same_code(const uint32_t *first, const uint16_t *end, const uint16_t *symbol, const uint8_t *sizes, const uint16_t *its_ranks, const SaidCodes *c, const uint8_t *others, int start, int count)
PROMISE(
	needs(object(first, sizeof(uint32_t) * (MAX_BITS + 1)))
	needs(SORTED_BOTH(end, symbol, sizes, its_ranks, c, others, start, count) && CODE_RIGHT(first, end, SYMBOLS))
	writes()
	gives(SAME_ENDS(end, c->end) && SAME_FIRSTS(first, c->first))
	gives(same_k < 0 || same_k >= end[MAX_BITS] || symbol[same_k] == c->symbol[same_k])
)
{
	same_row(end, symbol, sizes, its_ranks, c, others, start, count);
	same_rows(end, symbol, c);
	same_firsts(first, end, c);
	same_symbols(end, symbol, c);
}

/* Proof: choose */
static void
same_symbol(int k)
PROMISE(
	needs(CODES_RIGHT && SAME_CODES && choose(same_k, k))
	writes()
	gives(SAME_SYMBOL(litlen, said_literals, k) && SAME_SYMBOL(distance, said_distances, k))
)
{
}

/* The codeword that these bits begin with, if there is one. Its number is above the number of its bits. */
static int
find_word(const uint32_t *first, const uint16_t *end, uint32_t v)
PROMISE(
	needs(object(first, sizeof(uint32_t) * (MAX_BITS + 1)) && object(end, sizeof(uint16_t) * (MAX_BITS + 1)) && CODE_RIGHT(first, end, SYMBOLS))
	writes()
	gives(returned >= 0 && FOUND(first, end, v, returned >> 4, returned & 15))
)
{
	const uint32_t place = REVERSED(LOW(v, MAX_BITS));
	for (int n = 1; n <= MAX_BITS; n++)
	LOOP(
		writes(n)
		keeps(n >= 1 && n <= MAX_BITS + 1 && place >= (n > MAX_BITS ? BEHIND_ROW(first, end, MAX_BITS) : first[n] << (MAX_BITS - (n & 15))))
		lessens(MAX_BITS + 1 - n)
	)
		if (place < BEHIND_ROW(first, end, n) << (MAX_BITS - n))
			return (end[n - 1] + ((place >> (MAX_BITS - n)) - first[n])) << 4 | n;
	return 0;
}

/* What the token for these bits says, if they begin with these codewords. Proof: choose */
static void
token_says(uint64_t entry, int at_any, int at_one_k, int at_one_n, int at_two_k, int at_two_n, int at_far_k, int at_far_n)
PROMISE(
	needs(TOKENS_RIGHT && at_any >= 0 && at_any < 1 << MAX_BITS && entry == tokens[LOW(at_any, TOKEN_BITS)] && choose(any, at_any))
	needs(choose(one_k, at_one_k) && choose(one_n, at_one_n) && choose(two_k, at_two_k) && choose(two_n, at_two_n) && choose(far_k, at_far_k) && choose(far_n, at_far_n))
	writes()
	gives(TOKEN_RIGHT(entry) && TOKEN_MEANS(at_, entry))
)
{
}

#define SAID_TOKENS (said.status == SAYS_RUNNING && said.next == SAYS_SYMBOLS && said.to < 1ull << 41)
/* The next step is for these bits, and enough others are there. */
#define SAID_NEXT(in, w) (SAID_HAS(said.bit, 64) && LOW((w) ^ SAID_WORD(in, said.bit), 26) == 0)
#define TOKEN_LENGTH(e) ((unsigned) (e) >> 8 & 31)
#define TOKEN_DISTANCE(e, w) ((uint32_t) ((e) >> 48) + ((uint32_t) ((w) << TOKEN_SCALE) >> ((e) >> 32 & 31) & (uint32_t) (e) >> 16))
/* The program has written the same bytes as a token that isn't rare, and has read as many bits. */
#define SAID_SAME(e, w) (SAID_TOKENS_AGAIN && said.bit == before(said.bit) + ((e) & 63) && said.to == before(said.to) + TOKEN_LENGTH(e) && \
	((e) & WORDS ? TOKEN_LENGTH(e) <= 2 && SAID_WORDS(e) : TOKEN_LENGTH(e) <= TOKEN_DISTANCE(e, w) && TOKEN_DISTANCE(e, w) <= before(said.to) && SAID_PLACED(TOKEN_LENGTH(e), 1, TOKEN_DISTANCE(e, w))))
#define SAID_TOKENS_AGAIN (said.status == SAYS_RUNNING && said.next == SAYS_SYMBOLS)
#define SAID_WORDS(e) (any_place >= 0 && before(said.to) <= (uint64_t) any_place && (uint64_t) any_place < said.to ? \
	!said.copied && said.source == ((e) >> (48 + 8 * ((uint64_t) any_place - before(said.to))) & 255) : \
	said.copied == before(said.copied) && said.source == before(said.source))

/* Find the codewords of a token. */
static int at_any, at_one_k, at_one_n, at_two_k, at_two_n, at_far_k, at_far_n;
#define FOUND_TOKEN at_any, at_one_k, at_one_n, at_two_k, at_two_n, at_far_k, at_far_n
static void
find_token(uint64_t entry, int v)
PROMISE(
	needs(TOKENS_RIGHT && CODES_RIGHT && v >= 0 && v < 1 << TOKEN_BITS && entry == tokens[v])
	writes(FOUND_TOKEN)
	gives(at_any == v && TOKEN_KNOWN(at_) && TOKEN_RIGHT(entry) && TOKEN_MEANS(at_, entry))
)
{
	const int one = find_word(LITLEN_CODE, v), two = find_word(LITLEN_CODE, v >> (one & 15));
	at_any = v;
	at_one_k = one >> 4;
	at_one_n = one & 15;
	at_two_k = two >> 4;
	at_two_n = two & 15;
	const int far = find_word(DISTANCE_CODE, v >> ONE_BITS(at_));
	at_far_k = far >> 4;
	at_far_n = far & 15;
	token_says(entry, v, at_one_k, at_one_n, at_two_k, at_two_n, at_far_k, at_far_n);
}

#ifdef FAST_WORDS
#define FOR_TOKEN(entry) ((entry) & WORDS ? TOKEN_LENGTH(entry) == 1 ? 1 : 2 : 0) == FAST_WORDS
#else
#define FOR_TOKEN(entry) 1
#endif

/* The steps for a token that isn't rare. Proof: cases FAST_WORDS:3 */
static void
zlib_says_fast(const uint8_t *in, uint64_t entry, uint64_t w)
PROMISE(
	needs(FOR_TOKEN(entry) && !(entry & RARE) && entry == tokens[LOW(w, TOKEN_BITS)] && TOKENS_RIGHT && CODES_RIGHT && SAME_CODES)
	needs(SAID_TOKENS && SAID_READABLE(in, said.bit, 2) && SAID_NEAR(said.bit + 15) && SAID_NEXT(in, w))
	writes(SAID_CHANGES, FOUND_TOKEN)
	gives(said.status == SAYS_WRONG || SAID_SAME(entry, w))
)
{
	const uint64_t bit = said.bit;
	find_token(entry, LOW(w, TOKEN_BITS));
	zlib_says_token(in, 0, 0, 0, 0);
	if (said.status == SAYS_WRONG)
		return;
	only_one(LITLEN_CODE, w, at_one_k, at_one_n, said_one, said_one_n);
	same_symbol(said_one);
	if (!(entry & WORDS)) {
		only_one(DISTANCE_CODE, w >> ONE_BITS(at_), at_far_k, at_far_n, said_two, said_two_n);
		same_symbol(said_two);
	} else if (TOKEN_LENGTH(entry) == 2) {
		word_behind(in, bit, at_one_n);
		zlib_says_token(in, 0, 0, 0, 0);
		if (said.status == SAYS_WRONG)
			return;
		only_one(LITLEN_CODE, w >> at_one_n, at_two_k, at_two_n, said_one, said_one_n);
		same_symbol(said_one);
	}
}

/* Where the tables lead for bits that begin with this codeword, if it has too many bits for a token */
#define LITLEN_LINK_AT(v) tokens[LOW(v, TOKEN_BITS)]
#define LITLEN_MORE_AT(v) litlen_more[litlen_START(LITLEN_LINK_AT(v)) + LOW((v) >> TOKEN_BITS, litlen_WIDTH(LITLEN_LINK_AT(v)))]
#define LITLEN_SAYS(v, k, n) (SAYS_MORE(LITLEN_LINK_AT(v)) && litlen_WIDTH(LITLEN_LINK_AT(v)) >= 1 && litlen_WIDTH(LITLEN_LINK_AT(v)) <= MAX_BITS - TOKEN_BITS && \
	LITLEN_MORE_AT(v) == ENTRY(litlen, (unsigned) litlen_symbol[k], (unsigned) (n) - TOKEN_BITS))
/* Proof: choose */
static void
long_says(int v, int k, int n)
PROMISE(
	needs(TOKENS_RIGHT && CODES_RIGHT && v >= 0 && v < 1 << MAX_BITS && choose(any, v) && choose(its_k, k) && choose(its_n, n))
	writes()
	gives(!BEGINS(litlen_firsts, litlen_end, v, k, n) || n <= TOKEN_BITS || LITLEN_SAYS(v, k & (SORTED - 1), n))
)
{
}

/* The same for distances, also with few bits */
#define FAR_LINK_AT(v) distance_table[LOW(v, DISTANCE_BITS)]
#define FAR_MORE_AT(v) distance_more[distance_START(FAR_LINK_AT(v)) + LOW((v) >> DISTANCE_BITS, distance_WIDTH(FAR_LINK_AT(v)))]
#define FAR_ENTRY(k, n) ENTRY(distance, (unsigned) distance_symbol[k], (unsigned) (n))
#define FAR_SAYS(v, k, n) ((n) <= DISTANCE_BITS ? FAR_LINK_AT(v) == FAR_ENTRY(k, n) : (distance_IS_LINK(FAR_LINK_AT(v)) && \
	distance_WIDTH(FAR_LINK_AT(v)) >= 1 && distance_WIDTH(FAR_LINK_AT(v)) <= MAX_BITS - DISTANCE_BITS && FAR_MORE_AT(v) == FAR_ENTRY(k, (n) - DISTANCE_BITS)))
/* Proof: choose */
static void
far_says(int v, int k, int n)
PROMISE(
	needs(DISTANCE_TABLE_RIGHT && CODES_RIGHT && v >= 0 && v < 1 << MAX_BITS && choose(any, v) && choose(its_k, k) && choose(its_n, n))
	writes()
	gives(!BEGINS(distance_firsts, distance_end, v, k, n) || FAR_SAYS(v, k & (SORTED - 1), n))
)
{
}

/* The entries for the next length and distance, how many bits come before the distance, and how
 * many there are with the extra bits of the distance */
#define IS_LONG(w) SAYS_MORE(LITLEN_LINK_AT(w))
#define LENGTH_BITS(w) (IS_LONG(w) ? TOKEN_BITS + (LITLEN_MORE_AT(LOW(w, MAX_BITS)) & 63) : (uint32_t) LITLEN_LINK_AT(w) & 63)
#define NEXT_LENGTH(w) (IS_LONG(w) ? (LITLEN_MORE_AT(LOW(w, MAX_BITS)) >> 18) + \
		((uint32_t) ((w) >> TOKEN_BITS << SCALE) >> (LITLEN_MORE_AT(LOW(w, MAX_BITS)) >> 8 & 31) & (LITLEN_MORE_AT(LOW(w, MAX_BITS)) >> 13 & 31)) : \
	(uint32_t) (LITLEN_LINK_AT(w) >> 48) + ((uint32_t) ((w) << TOKEN_SCALE) >> (LITLEN_LINK_AT(w) >> 32 & 31) & (uint32_t) LITLEN_LINK_AT(w) >> 16))
#define FAR_IS_LONG(u) distance_IS_LINK(FAR_LINK_AT(u))
#define FAR_LAST(u) (FAR_IS_LONG(u) ? FAR_MORE_AT(LOW(u, MAX_BITS)) : FAR_LINK_AT(u))
#define FAR_FIRST(u) (FAR_IS_LONG(u) ? DISTANCE_BITS : 0)
#define FAR_BITS(u) (FAR_FIRST(u) + (FAR_LAST(u) & 63))
#define NEXT_FAR(u) ((FAR_LAST(u) >> 13 & 0x7fff) + ((uint32_t) ((u) >> FAR_FIRST(u) << SCALE) >> (FAR_LAST(u) >> 8 & 31) & ((1u << (FAR_LAST(u) >> 28)) - 1)))
#define SAID_NEXT_48(in, w) (SAID_HAS(said.bit, 48) && LOW48((w) ^ SAID_WORD(in, said.bit)) == 0)
#define LOW48(w) ((w) << 16)

/* The step for a length and a distance that have entries of their own. If the distance has none, the data is damaged. */
static void
zlib_says_rare(const uint8_t *in, uint64_t w)
PROMISE(
	needs(TOKENS_RIGHT && DISTANCE_TABLE_RIGHT && CODES_RIGHT && SAME_CODES && SAID_TOKENS && SAID_READABLE(in, said.bit, 0) && SAID_NEXT_48(in, w))
	needs(LITLEN_LINK_AT(w) & RARE && (IS_LONG(w) ? !(LITLEN_MORE_AT(LOW(w, MAX_BITS)) & (LITERAL | STOP)) : LITLEN_LINK_AT(w) >> 48 != 0))
	writes(SAID_CHANGES)
	gives(said.status == SAYS_WRONG || (!(FAR_LAST(w >> LENGTH_BITS(w)) & STOP) && SAID_TOKENS_AGAIN &&
		said.bit == before(said.bit) + LENGTH_BITS(w) + FAR_BITS(w >> LENGTH_BITS(w)) && said.to == before(said.to) + NEXT_LENGTH(w) &&
		NEXT_FAR(w >> LENGTH_BITS(w)) <= before(said.to) && SAID_PLACED(NEXT_LENGTH(w), 1, NEXT_FAR(w >> LENGTH_BITS(w)))))
)
{
	const int v = LOW(w, MAX_BITS), one = find_word(LITLEN_CODE, v), one_n = one & 15, few = LOW(v, TOKEN_BITS);
	const uint32_t symbol = litlen_symbol[one >> 4 & (SORTED - 1)], length = lengths[symbol & 31];
	const int behind = one_n + (symbol > LITERALS && symbol < SYMBOLS && !(length & STOP) ? length & 31 : 0);
	const int start = find_word(LITLEN_CODE, few), start_n = start & 15, two = find_word(LITLEN_CODE, few >> start_n);
	const uint32_t other = litlen_symbol[start >> 4 & (SORTED - 1)], extra = lengths[other & 31];
	const int far = find_word(DISTANCE_CODE, few >> (start_n + (other > LITERALS && other < SYMBOLS && !(extra & STOP) ? extra & 31 : 0)));
	token_says(LITLEN_LINK_AT(w), few, start >> 4, start_n, two >> 4, two & 15, far >> 4, far & 15);
	long_says(v, one >> 4, one_n);
	zlib_says_token(in, 0, 0, 0, 0);
	if (said.status == SAYS_WRONG)
		return;
	only_one(LITLEN_CODE, w, said_one, said_one_n, one >> 4, one_n);
	if (start_n && start_n <= TOKEN_BITS)
		only_one(LITLEN_CODE, w, start >> 4, start_n, one >> 4, one_n);
	same_symbol(said_one);
	far_says(LOW(w >> behind, MAX_BITS), said_two, said_two_n);
	same_symbol(said_two);
}

/* The next symbol is a literal with a long codeword, or the end of the block. */
#define LONG_LITERAL(w) (IS_LONG(w) && LITLEN_MORE_AT(LOW(w, MAX_BITS)) & LITERAL)
#define IS_END(w) (IS_LONG(w) ? !(LITLEN_MORE_AT(LOW(w, MAX_BITS)) & LITERAL) && LITLEN_MORE_AT(LOW(w, MAX_BITS)) & STOP && LITLEN_MORE_AT(LOW(w, MAX_BITS)) >> 8 : \
	!(LITLEN_LINK_AT(w) >> 48) && LITLEN_LINK_AT(w) & RARE && (LITLEN_LINK_AT(w) & KINDS) == END)
static void
zlib_says_other(const uint8_t *in, uint64_t w)
PROMISE(
	needs(TOKENS_RIGHT && CODES_RIGHT && SAME_CODES && SAID_TOKENS && SAID_READABLE(in, said.bit, 0) && SAID_NEXT_48(in, w) && (LONG_LITERAL(w) || IS_END(w)))
	writes(SAID_CHANGES)
	gives(said.status == SAYS_WRONG || (said.bit == before(said.bit) + LENGTH_BITS(w) && (IS_END(w) ?
		said.status == (said.last ? SAYS_COMPLETE : SAYS_RUNNING) && said.next == SAYS_BLOCK && said.to == before(said.to) && SAID_PLACED(0, 0, 0) :
		SAID_TOKENS_AGAIN && said.to == before(said.to) + 1 && SAID_PLACED(1, 0, LITLEN_MORE_AT(LOW(w, MAX_BITS)) >> 8 & 255))))
)
{
	const int v = LOW(w, MAX_BITS), one = find_word(LITLEN_CODE, v), one_n = one & 15, few = LOW(v, TOKEN_BITS);
	const int start = find_word(LITLEN_CODE, few), start_n = start & 15, two = find_word(LITLEN_CODE, few >> start_n);
	const uint32_t other = litlen_symbol[start >> 4 & (SORTED - 1)], extra = lengths[other & 31];
	const int far = find_word(DISTANCE_CODE, few >> (start_n + (other > LITERALS && other < SYMBOLS && !(extra & STOP) ? extra & 31 : 0)));
	token_says(LITLEN_LINK_AT(w), few, start >> 4, start_n, two >> 4, two & 15, far >> 4, far & 15);
	long_says(v, one >> 4, one_n);
	zlib_says_token(in, 0, 0, 0, 0);
	if (said.status == SAYS_WRONG)
		return;
	only_one(LITLEN_CODE, w, said_one, said_one_n, one >> 4, one_n);
	if (start_n && start_n <= TOKEN_BITS)
		only_one(LITLEN_CODE, w, start >> 4, start_n, one >> 4, one_n);
	same_symbol(said_one);
}
#endif

#ifdef CBMC
/* The step for one symbol near the end of the data, where the reader looks at one codeword after the
 * other. It has found them there, with zeros behind the end: this one of k has n bits, or 0 if there
 * is none. The other one is for a distance. */
#define ITS_FIRST(k) litlen_symbol[(k) & (SORTED - 1)]
#define ITS_LENGTH(k) lengths[(ITS_FIRST(k) - LITERALS) & (SYMBOLS - LITERALS - 1)]
#define ITS_FAR(k) distances[distance_symbol[(k) & (SORTED - 1)] & (DISTANCES - 1)]
#define IS_COPY(k) (ITS_FIRST(k) > LITERALS && ITS_FIRST(k) < 286)
#define LENGTH_AT(w, k, n) ((ITS_LENGTH(k) >> 18) + ((uint32_t) ((w) >> (n)) & (ITS_LENGTH(k) >> 13 & 31)))
#define FAR_STARTS(k, n) ((n) + (int) (ITS_LENGTH(k) & 31))
#define FAR_AT(w, k, n) ((ITS_FAR(k) >> 13 & 0x7fff) + ((uint32_t) ((w) >> (n)) & ((1u << (ITS_FAR(k) >> 28)) - 1)))
#define FAR_ENDS(k, n) ((n) + (int) (ITS_FAR(k) >> 28))
#define ALL_BITS(k, n, far_k, far_n) (IS_COPY(k) ? FAR_ENDS(far_k, FAR_STARTS(k, n) + (far_n)) : (n))
#define ALL_FOUND(k, n, far_k, far_n) ((n) >= 1 && ITS_FIRST(k) < 286 && (!IS_COPY(k) || ((far_n) >= 1 && distance_symbol[(far_k) & (SORTED - 1)] < 30)))
static void
zlib_says_careful(const uint8_t *in, uint64_t w, int k, int n, int far_k, int far_n)
PROMISE(
	needs(CODES_RIGHT && SAME_CODES && SAID_TOKENS_AGAIN && said.to < 1ull << 41 && SAID_READABLE(in, said.bit, 0) && LOW48(w ^ SAID_WORD(in, said.bit)) == 0 && SAID_HAS(said.bit, 0))
	needs(n >= 0 && far_n >= 0 && FOUND(litlen_firsts, litlen_end, w, k, n) && (n == 0 || !IS_COPY(k) || FOUND(distance_firsts, distance_end, w >> FAR_STARTS(k, n), far_k, far_n)))
	writes(SAID_CHANGES)
	gives(said.status == SAYS_WRONG || (said.status == SAYS_SHORT ? !SAID_HAS(before(said.bit), 48) && (!ALL_FOUND(k, n, far_k, far_n) || !SAID_HAS(before(said.bit), ALL_BITS(k, n, far_k, far_n))) :
		ALL_FOUND(k, n, far_k, far_n) && SAID_HAS(said.bit, 0) && said.bit == before(said.bit) + ALL_BITS(k, n, far_k, far_n)))
	gives(said.status == SAYS_WRONG || said.status == SAYS_SHORT || (ITS_FIRST(k) == LITERALS ?
		said.status == (said.last ? SAYS_COMPLETE : SAYS_RUNNING) && said.next == SAYS_BLOCK && said.to == before(said.to) && SAID_PLACED(0, 0, 0) : SAID_TOKENS_AGAIN && (IS_COPY(k) ?
		FAR_AT(w, far_k, FAR_STARTS(k, n) + far_n) <= before(said.to) && said.to == before(said.to) + LENGTH_AT(w, k, n) && SAID_PLACED(LENGTH_AT(w, k, n), 1, FAR_AT(w, far_k, FAR_STARTS(k, n) + far_n)) :
		said.to == before(said.to) + 1 && SAID_PLACED(1, 0, ITS_FIRST(k)))))
)
{
	same_symbol(k);
	same_symbol(far_k);
	zlib_says_token(in, k, n, far_k, far_n);
	if (said.status == SAYS_WRONG || said.status == SAYS_SHORT)
		return;
	only_one(LITLEN_CODE, w, said_one, said_one_n, k, n);
	if (IS_COPY(k))
		only_one(DISTANCE_CODE, w >> FAR_STARTS(k, n), said_two, said_two_n, far_k, far_n);
}

/* ---- The bits that the reader has loaded ---- */

/* Any byte of the next copy. This looks for any_place. */
static int copied_j;
/* Loads and stores of vectors have promises about two bytes: those with these places behind p. */
static int near_a, near_b;
/* The byte copied_j of a match and the one that it is a copy of, as places in the output */
static size_t same_a, same_b;
#define SAME_PLACES(to, distance) (copied_j < 0 || copied_j >= 1024 || (same_a == (to) + copied_j && same_b == (to) - (distance) + copied_j))
/* A match has up to 258 bytes, and copies write up to 63 more. */
enum { COPY_ROOM = 258 + 63 };
#define COPY_CHANGES copied_j, near_a, near_b, same_a, same_b
/* Any of the bytes that the reader keeps for later */
static size_t kept_j;
/* Places in the output which stay the same if they are in front of what a function writes */
static size_t front_a, front_b;
#define FRONT_STAYS(buffer, done) ((front_a >= before(done) || (buffer)[front_a] == before((buffer)[front_a])) && (front_b >= before(done) || (buffer)[front_b] == before((buffer)[front_b])))
#define FRONT_STAYED(buffer, to) ((front_a >= (to) || (buffer)[front_a] == entered((buffer)[front_a])) && (front_b >= (to) || (buffer)[front_b] == entered((buffer)[front_b])))
/* The same for the places of a match */
#define PLACE_STAYS(buffer, to, place) (place >= (to) || (buffer)[place] == before((buffer)[place]))
#define STAYS_BEFORE(buffer, to) (PLACE_STAYS(buffer, to, front_a) && PLACE_STAYS(buffer, to, front_b) && PLACE_STAYS(buffer, to, same_a) && PLACE_STAYS(buffer, to, same_b))
#define FIND_FRONT() (front_a = any_place >= 0 && (uint64_t) any_place >= said_base ? (size_t) ((uint64_t) any_place - said_base) : 0, \
	front_b = said.copied && said.source >= said_base ? (size_t) (said.source - said_base) : 0)
#define FRONT_RIGHT (said.status == SAYS_WRONG || (front_a == (any_place >= 0 && (uint64_t) any_place >= said_base ? (size_t) ((uint64_t) any_place - said_base) : 0) && \
	front_b == (said.copied && said.source >= said_base ? (size_t) (said.source - said_base) : 0)))
#define NEAR(a, b) (near_a = (a), near_b = (b))
#define FIND_COPIED() (copied_j = any_place >= 0 && said.to <= (uint64_t) any_place && (uint64_t) any_place - said.to < 512 ? (int) ((uint64_t) any_place - said.to) : -1)

/* The number of the next bit from the start of the input, if the reader has loaded everything in
 * front of byte `in`. So many of its bits are those of the input, and zeros follow. */
static unsigned right;
enum { ALL_RIGHT = 61, ENOUGH_RIGHT = ALL_RIGHT - 2 * 24, READABLE_MOST = ZLIB_MOST + 64 };
#define NEXT_BIT(in, have) (8 * (size_t) (in) + TOKEN_SCALE - (uint32_t) ((have) & 63))
#define BITS_RIGHT(input, in, have, bits, right) (8 * (size_t) (in) + TOKEN_SCALE >= (uint32_t) ((have) & 63) && (right) >= 1 && (right) <= ALL_RIGHT && (right) + TOKEN_SCALE >= ((have) & 63) && \
	((((bits) >> TOKEN_SCALE) ^ INPUT_WORD(input, NEXT_BIT(in, have))) << (64 - (right))) == 0 && \
	((right) == ALL_RIGHT || (bits) >> ((right) + TOKEN_SCALE) == 0))

/* They stay right without the lowest n. */
static void
drop_bits(const uint8_t *input, size_t in, uint64_t have, uint64_t bits, unsigned right, unsigned n)
PROMISE(
	needs(in >= 1 && in < READABLE_MOST && (have & 63) >= TOKEN_SCALE + 1 && n < right && n + TOKEN_SCALE + 1 <= (have & 63) && object(input, NEXT_BIT(in, have - n) / 8 + 9))
	needs(BITS_RIGHT(input, in, have, bits, right))
	writes()
	gives(BITS_RIGHT(input, in, have - n, bits >> n, right - n))
)
{
}

/* The end of a block, for bits that the reader has loaded */
static void
zlib_says_end(const uint8_t *input, size_t in, uint64_t have, uint64_t bits)
PROMISE(
	needs(in >= 1 && in < READABLE_MOST && object(input, NEXT_BIT(in, have) / 8 + 9) && BITS_RIGHT(input, in, have, bits, ALL_RIGHT))
	needs(TOKENS_RIGHT && CODES_RIGHT && SAME_CODES && SAID_TOKENS && said.bit == 8 * said.from + NEXT_BIT(in, have) && SAID_NEAR(said.bit) && SAID_HAS(said.bit, 48) && IS_END(bits >> TOKEN_SCALE))
	writes(SAID_CHANGES)
	gives(said.status == SAYS_WRONG || (said.bit == before(said.bit) + LENGTH_BITS(bits >> TOKEN_SCALE) &&
		said.status == (said.last ? SAYS_COMPLETE : SAYS_RUNNING) && said.next == SAYS_BLOCK && said.to == before(said.to) && SAID_PLACED(0, 0, 0)))
)
{
	zlib_says_other(input, bits >> TOKEN_SCALE);
}

/* ---- The reader and the program ---- */

/* They are at the same place, in the same state. */
#define SAID_PLACE(z) (said.bit == 8 * said.gone + BITS_BEFORE(z))
#define SAID_LAST(z) (((z)->last != 0) == (said.last != 0))
#define SAID_STATE(z) ((z)->state == CODES ? SAID_TOKENS_AGAIN : (z)->state == DONE ? said.status == SAYS_COMPLETE : \
	said.status == SAYS_RUNNING && said.next == ((z)->state == BLOCK ? SAYS_BLOCK : (z)->state == STORED ? SAYS_STORED : SAYS_HEADER))
/* The input has everything that a step can read which starts in front of the limit. */
#define SAID_ENOUGH(limit) (said.gone + (limit) + ZLIB_STEP - 1 <= said.size)
/* Any place that was written since `start` has the byte that the program gives. The first byte of the buffer is number `base`. */
#define SAID_OUTPUT(buffer, start, base) (any_place < 0 || (uint64_t) any_place < (start) || (uint64_t) any_place >= said.to || \
	(said.copied ? said.source >= (base) && said.source < (uint64_t) any_place && (buffer)[any_place - (base)] == (buffer)[said.source - (base)] : \
		(buffer)[any_place - (base)] == said.source))

/* The program has got as far as the reader, which has read the input up to its next bits and has
 * written `to` bytes to the buffer. */
#define FOLLOWS(in, have, buffer, wrote) (said.status == SAYS_WRONG || (SAID_TOKENS_AGAIN && \
	said.bit == 8 * said.from + NEXT_BIT(in, have) && FOLLOWS_TO(buffer, wrote)))
#define FOLLOWS_CODES (said.status == SAYS_WRONG || (CODES_RIGHT && SAME_CODES))
/* The first byte of the buffer is number said_base, and those in front of number said_start come from earlier calls. */
static uint64_t said_start, said_base;
#define FOLLOWS_TO(buffer, wrote) (said.to == said_base + (wrote) && said_base < 1ull << 40 && said_base <= said_start && (said_base == 0 || (wrote) >= ZLIB_HISTORY) && SAID_OUTPUT(buffer, said_start, said_base))
/* The next bits are those of a symbol, or whatever follows one. */
#define FOLLOWS_HERE(z) (SAID_TOKENS_AGAIN && SAID_LAST(z) && SAID_PLACE(z) && SAID_SMALL && SAID_HAS(said.bit, 0))
#define FOLLOWS_ON(z) (SAID_STATE(z) && SAID_LAST(z) && SAID_PLACE(z) && SAID_HAS(said.bit, 0))
/* The proofs are for streams of up to 512 GB. */
#define ZLIB_LONGEST (1ull << 39)
#define SAID_SMALL (said.gone <= said.size && said.size < 1ull << 40)

#define zlib_says_symbol_near_end(in) ((void) 0)
#define zlib_says_header_here(in) ({ said.from = said.gone + z->at; if (said.status != SAYS_WRONG) zlib_says_header(in); })
#define zlib_says_stored_here(in, n) ({ said.from = said.gone + z->at; if (said.status != SAYS_WRONG && z->stored) zlib_says_bytes_here(in, n); })
#define zlib_says_nothing_here(in) ({ if (said.status != SAYS_WRONG) zlib_says_stored(in); })
#define zlib_says_block_here(in) ({ said.from = said.gone + z->at; if (SAID_GOES_ON) zlib_says_start(in); })
#define zlib_says_token_here(in, entry, bits) ({ FIND_COPIED(); if (said.status != SAYS_WRONG) zlib_says_fast(in, entry, bits); })
#define zlib_says_match_here(in, bits) ({ FIND_COPIED(); if (said.status != SAYS_WRONG) zlib_says_rare(in, bits); })
#define zlib_says_end_here(input, in, have, bits) ({ if (said.status != SAYS_WRONG) zlib_says_end(input, in, have, bits); })
#define zlib_says_symbol_here(in, bits) ({ if (said.status != SAYS_WRONG) zlib_says_other(in, bits); })
#endif

#ifdef CBMC
/* ---- The head of a block ---- */

#define SIZE_CODE size_firsts, size_end
#define SAID_GOES_ON (said.status == SAYS_RUNNING)
/* It has found that the data is damaged, or that it ends within this head. */
#define SAID_STOPS (said.status == SAYS_WRONG || (said.status == SAYS_SHORT && said.size < said.from + ZLIB_HEAD))
/* The table for the lengths is that of the program's third code. */
#define SIZE_TABLE_FOLLOWS CLOSED(sizes_say, CODE_RIGHT(size_firsts, size_end, SIZES) && SAME_ROWS(size, said_order) && SAME_SYMBOL(size, said_order, same_k) && ENTERED(size, SIZE_BITS, size_end[SIZE_BITS]))
/* The reader has the first i lengths of the program, and the same next bits. If the data has ended, the reader is behind its end. */
#define SIZES_FOLLOW(in, at, used, bits, sizes, i, n) (LENGTHS_FOLLOW(at, used, sizes, i, n) && ((i) >= (n) || !SAID_GOES_ON || SAME_BITS(in, used, bits)))
#define SAME_BITS(in, used, bits) ((used) < 64 && (((bits) ^ SAID_WORD(in, said.bit)) << (used)) == 0)
#define LENGTHS_FOLLOW(at, used, sizes, i, n) (said.status == SAYS_WRONG || (said.from >= 1ull << 41 ? 0 : said.status == SAYS_SHORT ? \
	8 * (said.from + (at)) + (used) > 8 * said.size && said.size < said.from + ZLIB_HEAD : said.status == SAYS_RUNNING && said.bit == 8 * (said.from + (at)) + (used) && SAID_HAS(said.bit, 0) && SAME_SIZES(sizes, said_lengths, i) && ((i) < (n) ? \
		said.next == SAYS_LENGTHS && (int) said.done == (i) && (int) said.count == (n) && said.literals >= 257 && said.literals <= 286 && said.count > said.literals && said.count <= said.literals + 32 && \
			ORDER_RIGHT && SIZE_TABLE_FOLLOWS && SAID_NEAR(said.bit) : \
		said.next == SAYS_SYMBOLS && (i) == (n) && SAID_LISTS && SAID_CODES_RIGHT && (uint32_t) said_literal_count == said.literals && said.literals + (uint32_t) said_distance_count == (uint32_t) (n))))

/* The entry for a codeword of the third code. Proof: choose */
static void
size_says(int v, int k, int n)
PROMISE(
	needs(SIZE_TABLE_FOLLOWS && v >= 0 && v < 1 << MAX_BITS && choose(any, v) && choose(its_k, k) && choose(its_n, n))
	writes()
	gives(!BEGINS(size_firsts, size_end, v, k, n) || n > SIZE_BITS || size_table[LOW(v, SIZE_BITS)] == ENTRY(size, (unsigned) size_symbol[k & (SORTED - 1)], (unsigned) n))
)
{
}

/* Its codewords have up to 7 bits. Proof: choose */
static void
order_small(int s)
PROMISE(
	needs(whichever(size_k, 19, said_first[size_k] <= 7) && s >= 0 && s < 19 && choose(size_k, s))
	writes()
	gives(said_first[s] <= 7)
)
{
}

/* Proof: choose */
static void
same_order(int k)
PROMISE(
	needs(SIZE_TABLE_FOLLOWS && choose(same_k, k))
	writes()
	gives(SAME_SYMBOL(size, said_order, k))
)
{
}

/* The codeword that the reader finds next, and what its table says about it */
static void
find_size(uint64_t bits)
PROMISE(
	needs(ORDER_RIGHT && SIZE_TABLE_FOLLOWS)
	writes(found_k, found_n)
	gives(CODE_RIGHT(size_firsts, size_end, SIZES) && SAME_ROWS(size, said_order) && BEGINS(size_firsts, size_end, LOW(bits, MAX_BITS), found_k, found_n) && found_n <= SIZE_BITS && size_symbol[found_k & (SORTED - 1)] == said_order.symbol[found_k & 511] && said_order.symbol[found_k & 511] < 19)
	gives(size_table[LOW(bits, SIZE_BITS)] == ENTRY(size, (unsigned) said_order.symbol[found_k & 511], (unsigned) found_n))
)
{
	const int v = LOW(bits, MAX_BITS), found = find_word(SIZE_CODE, v);
	found_k = found >> 4;
	found_n = found & 15;
	listed_symbol(said_order_ranks, said_order.end, said_order.symbol, said_first, 19, found_k, found_n);
	order_small(said_order.symbol[found_k]);
	same_order(found_k);
	size_says(v, found_k, found_n);
}

/* How many bits an entry takes with its extra bits, for how many lengths it stands, and for which one */
#define SIZE_TOOK(e) (((e) & 7) + ((e) & RUN ? (e) >> 16 & 7 : 0))
#define SIZE_RUNS(e, bits) ((e) & RUN ? ((e) >> 20 & 15) + ((uint32_t) ((bits) >> ((e) & 7)) & ((e) >> 8 & 127)) : 1)
#define SIZE_VALUE(e, last) ((e) & RUN ? ((e) & AGAIN ? (last) : 0) : (e) >> 8)
/* The program reads the length that the reader has found. Proof: closed-tables; no-tables */
static void
follow_size(const uint8_t *in, uint32_t entry, uint64_t bits, unsigned used)
PROMISE(
	needs(SAID_GOES_ON && said.next == SAYS_LENGTHS && SAID_READABLE(in, said.bit, 8) && SAID_NEAR(said.bit + 22) && ORDER_RIGHT && SIZE_TABLE_FOLLOWS)
	needs(said.literals >= 257 && said.literals <= 286 && said.count > said.literals && said.count <= said.literals + 32 && said.done < said.count && SIZES_SMALL(said_lengths, said.done))
	needs(said_previous == PREVIOUS_LENGTH && entry == size_table[LOW(bits, SIZE_BITS)] && used <= 43 && SAME_BITS(in, used, bits))
	writes(LENGTH_CHANGES, said_k, said_n, found_k, found_n)
	gives(SAID_LENGTHS_STAY(before(said.done)) && !(entry & STOP))
	gives(said.status == SAYS_WRONG || (said.status == SAYS_SHORT ? !SAID_HAS(before(said.bit), 22) && !SAID_HAS(before(said.bit), SIZE_TOOK(entry)) :
		SAID_GOES_ON && said.bit == before(said.bit) + SIZE_TOOK(entry) && SAID_HAS(said.bit, 0) && SAME_BITS(in, used + SIZE_TOOK(entry), bits >> SIZE_TOOK(entry)) &&
			(!(entry & AGAIN) || before(said.done) != 0) && before(said.done) + SIZE_RUNS(entry, bits) <= said.count))
	gives(!SAID_GOES_ON || (SIZES_SMALL(said_lengths, before(said.done) + SIZE_RUNS(entry, bits)) &&
		(size_k < (int) before(said.done) || size_k >= (int) (before(said.done) + SIZE_RUNS(entry, bits)) || said_lengths[size_k] == SIZE_VALUE(entry, said_previous))))
	gives(!SAID_GOES_ON || (before(said.done) + SIZE_RUNS(entry, bits) < said.count ? said.next == SAYS_LENGTHS && said.done == before(said.done) + SIZE_RUNS(entry, bits) && ORDER_RIGHT :
		said.next == SAYS_SYMBOLS && SAID_LISTS && SAID_CODES_RIGHT && said_literal_count == (int) said.literals && said_distance_count == (int) (said.count - said.literals)))
)
{
	const uint64_t bit = said.bit;
	find_size(bits);
	zlib_says_length(in);
	if (SAID_GOES_ON) {
		only_one(SIZE_CODE, bits, found_k, found_n, said_k, said_n);
		word_behind(in, bit, said_n + RUN_BITS(SAID_RUN));
	}
}

/* The third code has these lengths, if the bits for the first of them have this place in the input. */
/* The program knows how many lengths the block has, and those of the third code. */
#define LISTS_FOLLOW(in, place) (said.status == SAYS_WRONG || (said.from >= 1ull << 41 ? 0 : said.status == SAYS_SHORT ? \
	8 * said.from + (place) + 14 + 3 * LISTED(in, place) > 8 * said.size && said.size < said.from + ZLIB_HEAD : SAID_GOES_ON && said.next == SAYS_LENGTHS && said.done == 0 && SAID_NEAR(said.bit) && SAID_HAS(said.bit, 0) && ORDER_RIGHT && \
	said.literals == 257 + (INPUT_WORD(in, place) & 31) && said.literals <= 286 && said.count == said.literals + 1 + (INPUT_WORD(in, place) >> 5 & 31) && \
	said.bit == 8 * said.from + (place) + 14 + 3 * LISTED(in, place) && whichever(size_k, 19, said_first[size_k] == LISTED_SIZE(in, (place) + 14, LISTED(in, place), size_k))))
#define LISTED(in, place) ((INPUT_WORD(in, place) >> 10 & 15) + 4)
#define ORDER_FOLLOWS(in, place, listed) (!SAID_GOES_ON || (said.next == SAYS_LENGTHS && ORDER_RIGHT && \
	whichever(size_k, 19, said_first[size_k] == LISTED_SIZE(in, place, listed, size_k))))
#define LISTED_SIZE(in, place, listed, s) (ORDER_OF(s) < (unsigned) (listed) ? INPUT_WORD(in, (place) + 3 * ORDER_OF(s)) & 7 : 0)
/* What the reader knows about its next bytes, if they are stored. The program goes on at once if there are none. */
#define STORED_FOLLOWS(z) ((z)->stored ? said.status == SAYS_RUNNING && said.next == SAYS_STORED && said.left == (z)->stored : \
	said.status == (said.last ? SAYS_COMPLETE : SAYS_RUNNING) && said.next == SAYS_BLOCK)
#define HEAD_FOLLOWS(z) (SAID_PLACE(z) && SAID_HAS(said.bit, 0) && SAID_LAST(z) && ((z)->state == STORED ? STORED_FOLLOWS(z) : SAID_TOKENS_AGAIN && SAME_CODES))

/* ---- The whole stream ---- */

/* How many bytes the reader knows from its place `gone` on */
#define TOTAL(z) ((z)->place == ZLIB_START_KEPT ? (z)->size + (z)->seam : (z)->end)
/* Any byte of the data is the same where the reader finds it. */
#define SAID_BYTES(z, part) (any_byte < 0 || (uint64_t) any_byte < said.gone || (uint64_t) any_byte - said.gone >= TOTAL(z) || ((z)->place == ZLIB_IN_PART ? \
	(part)[any_byte - said.gone] == said.byte : ((uint64_t) any_byte - said.gone >= (z)->end || (z)->kept[any_byte - said.gone] == said.byte) && \
	((z)->place != ZLIB_START_KEPT || (uint64_t) any_byte - said.gone < (z)->seam || (part)[any_byte - said.gone - (z)->seam] == said.byte)))
/* They are at the same place. Everything except compressed blocks starts at a byte. */
#define SAID_HERE(z) ((z)->state == HEAD ? SAID_GOES_ON && said.next == SAYS_HEADER && said.bit == 0 && (z)->used == 0 && SAID_PLACE(z) : \
	(z)->state == DONE ? said.status == SAYS_COMPLETE && (said.bit + 7) / 8 == said.gone + (z)->at + ((z)->used != 0) : SAID_PLACE(z) && \
	((z)->state == BLOCK ? SAID_GOES_ON && said.next == SAYS_BLOCK : SAID_LAST(z) && ((z)->state == STORED ? STORED_FOLLOWS(z) && (z)->used == 0 : \
		(z)->state == CODES && SAID_TOKENS_AGAIN && owner == (z) && SAME_CODES)))
#define FOLLOWED(z, part) (said.status == SAYS_WRONG || (SAID_HERE(z) && SAID_HAS(said.bit, 0) && SAID_SMALL && said.size == said.gone + TOTAL(z) && SAID_BYTES(z, part)))
#define FOLLOWED_TO(buffer, done) (said.status == SAYS_WRONG || FOLLOWS_TO(buffer, done))
#define SAID_ALL COPY_CHANGES, kept_j, said_previous, front_a, front_b, said, said_before, SAID_CHANGES, BLOCK_CHANGES, FOUND_TOKEN, found_k, found_n, right
/* How the reader ends. It only refuses a right stream if a table needs more than its room, and enough.mjs shows that none does.
 * It asks for the next part if a step isn't possible without it, or if the caller has said that there is one: `follows`. */
#define ENDS_LIKE(result, follows_) (said.status == SAYS_WRONG || no_room > DISTANCE_ROOM || ((result) != ZLIB_ERROR && ((result) != ZLIB_END || said.status == SAYS_COMPLETE) && ((result) != ZLIB_MORE || said.waits || (follows_))))

/* The numbers for callers are those of the program. */
#define TOLD(z) (said.size == (z)->told.arrived && said.to == (z)->told.written)
/* No byte of the data arrives in this function. */
#define SAME_DATA (said.size == before(said.size))

/* The proofs follow one stream: that after start number any_start. The others count as damaged,
 * and so does this one if another reader has been used in between, or if the caller doesn't do
 * what ZLIB_DUTY says. The same part also has to have the same bytes. */
anything(any_start);
static int starts;
static const ZlibReader *followed;
#define zlib_says_restart_here(z) do { \
	starts = starts < INT_MAX ? starts + 1 : 0; \
	if (starts == any_start) \
		zlib_says_restart(); \
	else if (followed == (z)) \
		said.status = SAYS_WRONG; \
	followed = starts == any_start ? (z) : followed == (z) ? NULL : followed; \
} while (0)
/* Proof: closed-tables */
static void
zlib_says_enter(const ZlibReader *z, const uint8_t *part, size_t size, const uint8_t *buffer, size_t done)
PROMISE(
	needs(object(z, sizeof(ZlibReader)) && object(z->kept, ZLIB_KEPT + ZLIB_STEP) && ZLIB_STATE(z) && size <= ZLIB_MOST && object(part, size))
	needs(done <= ZLIB_MOST + ZLIB_OVER && object(buffer, done) && ZLIB_TABLES_RIGHT)
	writes(said.status, said_start, said_base)
	gives((said.status == SAYS_WRONG || (said.status == before(said.status) && said.size < ZLIB_LONGEST && (z->waits || size == z->size))) && FOLLOWED(z, part) && FOLLOWED_TO(buffer, done))
	gives(said.status == SAYS_WRONG || (followed == z && TOLD(z)))
	gives(said_start == said.to && said_base == said.to - done)
)
{
	said_start = said.to;
	said_base = said.to - done;
	if (followed != z || !TOLD(z) || said.size >= ZLIB_LONGEST || said.to >= 1ull << 40 || !ZLIB_DUTY(z, size, done) || !FOLLOWED(z, part))
		said.status = SAYS_WRONG;
}
#define zlib_says_length_here(in) ((void) 0)
#endif
