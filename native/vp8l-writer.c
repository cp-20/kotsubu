#include "vp8l-writer.h"
#include "proofs/memory/writer.h"

#ifdef CBMC
#include "proofs/memory/append.h"

/* Several calls of put can precede one of spill. */
void
webp_puts(Bits *b, uint64_t x, unsigned n)
PROMISE(
	needs(object(b, sizeof(Bits)) && b->used < 64 && n < 64 - b->used && IN_BITS(x, n) && IN_BITS(b->bits, b->used))
	writes(b->bits, b->used)
	gives(b->bits == JOIN_LOW(before(b->bits), before(b->used), x) && b->used == before(b->used) + n)
	gives(IN_BITS(b->bits, b->used))
)
{
	put(b, x, n);
}

void
webp_spills(Bits *b)
PROMISE(
	needs(object(b, sizeof(Bits)) && object(b->out, 8) && b->used < 64)
	writes(b->bits, b->used, pointer(b->out), bytes(b->out, 8))
	gives(b->out == before(b->out) + before(b->used) / 8 && b->used == before(b->used) % 8)
	gives(COMPLETE(before(b->out), before(b->used), before(b->bits)))
	gives(*b->out == (uint8_t) b->bits)
	gives(b->bits == REMAIN(before(b->bits), before(b->used)))
	gives(!IN_BITS(before(b->bits), before(b->used)) || IN_BITS(b->bits, b->used))
)
{
	spill(b);
}
#endif

enum {
	CODE_LENGTHS = 19,
	/* A code has at most this many bits. In the code for the lengths of
	 * another one, there are at most 7. */
	WIDEST = 15,
	/* Numbers of uses differ by their number of bits, and the next four. */
	SIZES = 32 << 4,
};

/* ---- The lengths of codes ---- */

/* The symbols of a code have numbers, in their order in the file. Everything
 * about them is in tables for these numbers. */

INLINE unsigned
size_of(uint32_t uses)
{
	const int zeros = __builtin_clz(uses | 1);
	return (31 - zeros) << 4 | (uses << zeros >> 27 & 15);
}

/* In promises: such a table has one of these sizes. */
#define IS_TABLE(room) ((room) == 32 || (room) == WIDE_SYMBOLS)

/* So few of them are in order exactly, and the proofs know that this list has
 * all of them. Codes for lengths have at most 19. */
enum { FEWER = 24 };
/* In promises: this symbol, and all symbols */
anything(any_place);
/* It is among the first n of a list, but not at the place `hole`. */
#define LISTED(order, n, hole) __CPROVER_exists { int p_; (0 <= p_ && p_ < FEWER) && p_ < (n) && p_ != (hole) && (order)[p_] == any_place }
/* The same for a length */
#define LENGTHS_KNOWN(lengths, n, most) whichever(any_place, n, (lengths)[any_place] <= (most))

/* In a proof, the two sizes of the tables are two cases. The small one is for the
 * code of lengths: only this one needs that no symbol gets lost. */
#ifndef SMALL
#define SMALL (room == 32)
#endif
#define ROOM_NOW (SMALL ? 32 : WIDE_SYMBOLS)

/* Put the symbols in order by their uses. If there are many, those which
 * differ by less than a sixteenth stay as they are: this is enough for a code,
 * and much faster.
 * Proof: cases SMALL; z3 */
STEP void
sort_uses(const uint32_t *uses, int n, uint16_t *order, int room)
PROMISE(
	needs(room == ROOM_NOW && object(uses, sizeof(*uses) * ROOM_NOW) && object(order, sizeof(*order) * ROOM_NOW))
	needs(n >= 2 && n <= room && n <= ALPHABET)
	writes(whole(order))
	gives(!SMALL || n > FEWER || whichever(any_place, n, LISTED(order, n, n)))
)
{
	if (n <= FEWER) {
		for (int i = 0; i < n; i++)
		LOOP(
			writes(i, whole(order))
			keeps(i >= 0 && i <= n && (!SMALL || whichever(any_place, i, LISTED(order, i, i))))
			lessens(n - i)
		)
		{
			const uint32_t now = uses[i];
			int k = i;
			for (; k > 0 && uses[order[k - 1] & (room - 1)] > now; k--)
			LOOP(
				writes(k, whole(order))
				keeps(k >= 0 && k <= i && (!SMALL || whichever(any_place, i, LISTED(order, i + 1, k))))
				lessens(k)
			)
				order[k] = order[k - 1];
			order[k] = i;
		}
		return;
	}
	uint16_t place[SIZES] = { 0 };
	unsigned most = 0;
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, most, whole(place))
		keeps(i >= 0 && i <= n && most < SIZES)
		lessens(n - i)
	)
	{
		const unsigned size = size_of(uses[i]);
		place[size]++;
		most = size > most ? size : most;
	}
	for (unsigned size = 0, next = 0; size <= most; size++)
	LOOP(
		writes(size, next, whole(place))
		keeps(size <= most + 1)
		lessens(most + 1 - size)
	)
	{
		const unsigned here = place[size];
		place[size] = next;
		next += here;
	}
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(place), whole(order))
		order[place[size_of(uses[i])]++ & (room - 1)] = i;
}

/* In promises: how many codes there are with at most `some` bits. The two limits are two cases of the
 * proofs, because sums of seven numbers are much easier for the solver than those of fifteen. */
#ifndef FOR_LENGTHS
#define FOR_LENGTHS (limit == 7)
#endif
#define THIS_LIMIT (FOR_LENGTHS ? 7 : WIDEST)
#define SHORT_CODES(counts, some) (COUNT_THREE(counts, 1, some) + COUNT_THREE(counts, 4, some) + COUNT_IF(counts, 7, some))
#define CODES_UP_TO(counts, some) (FOR_LENGTHS ? SHORT_CODES(counts, some) : COUNTS_UP_TO(counts, some))

/* A sum up to `limit` is an argument only in the proofs. For a single length, it's easy to prove how it
 * changes, see add_codes() in deflate-blocks.c. */
#ifdef CBMC
#define SUM , int limit, uint32_t sum
#define SUM_UP_TO(some) , limit, COUNTS_UP_TO(counts, some)
#else
#define SUM
#define SUM_UP_TO(some)
#endif
#ifndef THIS_LENGTH
#define THIS_LENGTH length
#endif

/* So many codes have this length, and those up to a shorter one were counted before.
 * Proof: z3; cases THIS_LENGTH:16 */
INLINE void
set_codes(uint32_t *counts, int length, uint32_t n SUM)
PROMISE(
	needs(object(counts, sizeof(*counts) * (WIDEST + 1)) && limit <= WIDEST && length == THIS_LENGTH && length >= 0 && length <= limit)
	needs(COUNTS_UP_TO(counts, length - 1) == sum)
	writes(whole(counts))
	gives(!length || COUNTS_UP_TO(counts, length) == sum + n)
)
{
	only_proof((void) limit, (void) sum;)
	counts[length] = n;
}

/* Count n more codes with this length.
 * Proof: z3; cases THIS_LENGTH:16 */
INLINE void
add_codes(uint32_t *counts, int length, int n SUM)
PROMISE(
	needs(object(counts, sizeof(*counts) * (WIDEST + 1)) && limit <= WIDEST && length == THIS_LENGTH && length >= 0 && length <= limit)
	needs(COUNTS_UP_TO(counts, limit) == sum)
	writes(whole(counts))
	gives(!length || COUNTS_UP_TO(counts, limit) == sum + n)
)
{
	only_proof((void) limit, (void) sum;)
	counts[length] += n;
}

/* How many codes of n have each length, from the numbers of nodes that have so many others above them.
 * Codes which would be longer than the limit get shorter.
 * Proof: cases FOR_LENGTHS; unwind count_leaves.0:15 */
INLINE void
count_leaves(const uint32_t *inner, int n, int limit, uint32_t *counts)
PROMISE(
	needs(object(inner, sizeof(*inner) * (WIDEST + 1)) && object(counts, sizeof(*counts) * (WIDEST + 1)) && n >= 2 && n <= ALPHABET && limit == THIS_LIMIT)
	writes(whole(counts))
	gives(CODES_UP_TO(counts, limit) == n)
)
{
	only_proof(__CPROVER_assert(limit == THIS_LIMIT, "it stays the same"); limit = THIS_LIMIT;)
	/* Each node has two children. */
	uint32_t left = n;
	counts[0] = 0;
	for (int i = 1; i < limit; i++) {
		const uint32_t here = 2 * inner[i - 1] - inner[i];
		set_codes(counts, i, here SUM_UP_TO(i - 1));
		left -= here;
	}
	set_codes(counts, limit, left SUM_UP_TO(limit - 1));
	/* Codes which were too long took too much space. Shorter ones give
	 * some of theirs. There always is one with more than one bit then. */
	uint32_t space = 0;
	for (int i = 1; i <= limit; i++)
	COUNTS(i, limit + 1, space)
		space += counts[i] << (limit - i);
	for (; space > 1u << limit; space--)
	LOOP(
		writes(space, whole(counts))
		keeps(CODES_UP_TO(counts, limit) == n)
		lessens(space)
	)
	{
		int i = limit - 1;
		while (i > 1 && !counts[i])
		LOOP(
			writes(i)
			keeps(i >= 1 && i < limit)
			lessens(i)
		)
			i--;
		add_codes(counts, limit, -1 SUM_UP_TO(limit));
		add_codes(counts, i, -1 SUM_UP_TO(limit));
		add_codes(counts, i + 1, 2 SUM_UP_TO(limit));
	}
}

/* Build the tree of the best code for two or more symbols, and count how many
 * codes there are with each length up to the limit. */
STEP void
count_lengths(const uint16_t *order, int n, const uint32_t *uses, int room, int limit, uint32_t *counts)
PROMISE(
	needs(IS_TABLE(room) && object(uses, sizeof(*uses) * room) && object(order, sizeof(*order) * room))
	needs(n >= 2 && n <= room && n <= ALPHABET)
	needs(object(counts, sizeof(*counts) * (WIDEST + 1)) && limit == THIS_LIMIT)
	writes(whole(counts))
	gives(CODES_UP_TO(counts, limit) == n)
)
{
	/* In a proof, all leaves can be used up before the nodes are. */
	uint32_t leaves[2 * ALPHABET], nodes[ALPHABET + 1];
	uint16_t parent[ALPHABET + 1];
	uint8_t depth[WIDE_SYMBOLS];
	uint32_t inner[WIDEST + 1] = { 0 };
	const int root = n - 2;

	WIDE_LOOP
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(leaves))
		leaves[i] = uses[order[i] & (room - 1)];
	leaves[n] = nodes[0] = UINT32_MAX;
	/* Join the two lightest leaves or nodes. The new nodes are in order as
	 * well. An end which is heavier than everything saves a check. */
	for (int next = 0, leaf = 0, node = 0; next <= root; next++)
	LOOP(
		writes(next, leaf, node, whole(nodes), whole(parent))
		keeps(next >= 0 && next <= root + 1 && leaf >= 0 && leaf <= 2 * n && node >= 0 && node <= next && leaf + node == 2 * next && nodes[next] == UINT32_MAX)
		lessens(root + 1 - next)
	)
	{
		uint32_t sum = 0;
		for (int i = 0; i < 2; i++)
		LOOP(
			writes(i, sum, leaf, node, whole(parent))
			keeps(i >= 0 && i <= 2 && leaf >= 0 && leaf <= 2 * n && node >= 0 && node <= next && leaf + node == 2 * next + i)
			lessens(2 - i)
		)
		{
			const uint32_t a = leaves[leaf], b = nodes[node];
			const int is_node = b < a;
			sum += is_node ? b : a;
			parent[node] = next;
			node += is_node;
			leaf += !is_node;
		}
		nodes[next] = sum;
		nodes[next + 1] = UINT32_MAX;
	}
	depth[root] = 0;
	inner[0] = 1;
	for (int i = root - 1; i >= 0; i--)
	LOOP(
		writes(i, whole(depth), whole(inner))
		keeps(i >= -1 && i < root)
		lessens(i + 1)
	)
	{
		const int d = depth[parent[i] % WIDE_SYMBOLS] + 1;
		depth[i] = d < limit ? d : limit;
		inner[depth[i]]++;
	}
	count_leaves(inner, n, limit, counts);
}

/* In the loops below: if this symbol was among the first i, it has its length. */
#define GIVEN(i) whichever(any_place, n, lengths[any_place] <= limit || every(p_, FEWER, p_ >= (i) || order[p_] != any_place))

/* In proofs, make_lengths() also says how often it has given a length, which can be any. */
#ifdef CBMC
anything(any_row);
#define GIVEN_OUTPUT , uint32_t *given
#define GIVEN_NOTE , &(uint32_t){ 0 }
#else
#define GIVEN_OUTPUT
#define GIVEN_NOTE
#endif
/* None of these numbers is larger than n. CBMC can't know this. Lean proves it for each tree (proofs/Spec/WriterMade.lean). */
#define THREE_AT_MOST(counts, i, n) (COUNT_IF(counts, i, limit) <= (uint32_t) (n) && COUNT_IF(counts, i + 1, limit) <= (uint32_t) (n) && \
	COUNT_IF(counts, i + 2, limit) <= (uint32_t) (n))
#define AT_MOST(counts, n) (THREE_AT_MOST(counts, 1, n) && THREE_AT_MOST(counts, 4, n) && THREE_AT_MOST(counts, 7, n) && \
	THREE_AT_MOST(counts, 10, n) && THREE_AT_MOST(counts, 13, n))
/* Rows are done from the longest length on: this one if it's longer than `length`. */
#define ROW_DONE(length) whichever(any_row, limit + 1, any_row == 0 || !exact || *given == (any_row > (length) ? counts[any_row] : 0))

/* Find the lengths of the codes for two or more symbols, and the number of
 * codes with each length. The result is the number of bits for all uses.
 * Proof: cases FOR_LENGTHS */
STEP size_t
make_lengths(const uint32_t *uses, int n, int room, int limit, uint8_t *lengths, uint32_t *counts GIVEN_OUTPUT)
PROMISE(
	needs(IS_TABLE(room) && object(uses, sizeof(*uses) * room) && object(lengths, room))
	needs(n >= 2 && n <= room && n <= ALPHABET)
	needs(object(counts, sizeof(*counts) * (WIDEST + 1)) && limit == THIS_LIMIT && (limit == WIDEST || room == 32) && object(given, 4))
	writes(whole(lengths), whole(counts), *given)
	gives(limit > 7 || n > FEWER || LENGTHS_KNOWN(lengths, n, limit))
	/* The numbers are those of the lengths that were given: one for each symbol, and each length as
	 * often as its number says. */
	gives(CODES_UP_TO(counts, limit) == n)
	gives(whichever(any_row, limit + 1, any_row == 0 || !AT_MOST(counts, n) || *given == counts[any_row]))
)
{
	only_proof(__CPROVER_assert(limit == THIS_LIMIT, "it stays the same"); limit = THIS_LIMIT; *given = 0;)
	uint16_t order[WIDE_SYMBOLS];
	size_t bits = 0;
	sort_uses(uses, n, order, room);
	count_lengths(order, n, uses, room, limit, counts);
	only_proof(const int exact = AT_MOST(counts, n);)
	/* The lightest symbols get the longest codes. */
	unsigned i = 0;
	for (int length = limit; length > 0; length--)
	LOOP(
		writes(length, i, bits, whole(lengths), *given)
		keeps(length >= 0 && length <= limit && i <= n && (exact || i == n || limit > 7 || i + SHORT_CODES(counts, length) == n))
		keeps(!exact || i + CODES_UP_TO(counts, length) == n)
		keeps(ROW_DONE(length))
		keeps(limit > 7 || n > FEWER || GIVEN(i))
		lessens(length)
	)
		for (const unsigned end = counts[length] < n - i ? i + counts[length] : n; i < end; i++)
		LOOP(
			writes(i, bits, whole(lengths), *given)
			keeps(i >= entered(i) && i <= end && (limit > 7 || n > FEWER || GIVEN(i)))
			keeps(*given == entered(*given) + (length == any_row ? i - entered(i) : 0))
			lessens(end - i)
		)
		{
			const unsigned k = order[i] & (room - 1);
			lengths[k] = length;
			only_proof(*given += lengths[k] == any_row;)
			bits += (size_t) uses[k] * length;
		}
	return bits;
}

#if defined(CBMC) || defined(WRITER_SAYS)
/* Recount from the symbols and lengths returned to the caller, before
 * either numbering loop uses counts. A certificate includes the running
 * total for an arbitrary width and the space occupied in the tree. */
typedef struct {
	uint32_t histogram[WIDEST + 1], space[ALPHABET + 1], through[ALPHABET + 1];
	int bad;
} LengthRecord;

#define NUMBER_ENTRY(i) (symbols[i] < size && (!(i) || symbols[(i) - 1] < symbols[i]) && lengths[i] > 0 && lengths[i] <= limit)
#define NUMBER_SPACE(i) (lengths[i] && lengths[i] <= limit ? 1u << (limit - lengths[i]) : 0u)
#define LENGTH_PREFIX(m) (r->space[0] == 0 && r->through[0] == 0 && r->through[m] == r->histogram[row] && \
	r->space[m] <= (m) * (1u << 14) && r->through[m] <= (m) && r->bad >= 0 && r->bad <= n && \
	(r->bad == n || (r->bad < (m) && !NUMBER_ENTRY(r->bad))) && \
	whichever(writer_input, m, (r->bad != n || NUMBER_ENTRY(writer_input)) && \
		r->space[writer_input] <= writer_input * (1u << 14) && r->through[writer_input] <= writer_input && \
		r->space[writer_input + 1] == r->space[writer_input] + NUMBER_SPACE(writer_input) && \
		r->through[writer_input + 1] == r->through[writer_input] + (lengths[writer_input] == row)))
#define NUMBER_COUNTS(end) every(k_, 16, k_ >= (end) || counts[k_] == r->histogram[k_])

int
webp_lengths(const uint16_t *symbols, int n, const uint8_t *lengths, const uint32_t *counts, int limit, int size,
	LengthRecord *r, int row)
PROMISE(
	needs(n >= 1 && n <= ALPHABET && size >= 1 && size <= ALPHABET && (limit == 7 || limit == WIDEST))
	needs(object(symbols, sizeof(*symbols) * n) && object(lengths, n) && object(counts, sizeof(*counts) * (WIDEST + 1)))
	needs(object(r, sizeof(*r)) && row >= 0 && row <= limit)
	writes(*r)
	gives(LENGTH_PREFIX(n))
	gives(returned == (r->bad == n && r->space[n] == (1u << limit) && NUMBER_COUNTS(limit + 1)))
)
{
	memset(r->histogram, 0, sizeof(r->histogram));
	r->space[0] = r->through[0] = 0;
	r->bad = n;
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, *r)
		keeps(i >= 0 && i <= n && LENGTH_PREFIX(i))
		lessens(n - i)
	) {
		if (!NUMBER_ENTRY(i))
			r->bad = i;
		if (lengths[i] <= limit)
			r->histogram[lengths[i]]++;
		r->through[i + 1] = r->through[i] + (lengths[i] == row);
		r->space[i + 1] = r->space[i] + NUMBER_SPACE(i);
	}
	for (int j = 0; j <= limit; j++)
	LOOP(
		writes(j)
		keeps(j >= 0 && j <= limit + 1 && NUMBER_COUNTS(j))
		lessens(limit + 1 - j)
	)
		if (r->histogram[j] != counts[j])
			return 0;
	return r->bad == n && r->space[n] == (1u << limit);
}
#endif

INLINE void
number_codes(const uint16_t *symbols, int n, const uint8_t *lengths, int limit, const uint32_t *counts, uint32_t *codes, int size NUMBER_INPUT)
{
	NUMBER_PROOF(
		NUMBER_CHECK(source.symbols == symbols && source.n == n && source.lengths == lengths && source.counts == counts &&
			source.codes == codes && source.limit == limit && source.size == size, "number the table of the caller");
		uint32_t reference[16] = { 0 };
		LengthRecord recounted;
		const int alphabet = size == 32 ? CODE_LENGTHS : size == SYMBOLS ? GREENS : size == WIDE_SYMBOLS ? ALPHABET : size;
		const int valid = webp_lengths(source.symbols, source.n, source.lengths, source.counts, source.limit, alphabet, &recounted, 1);
		*watch = (NumberWatch) { .width = 2 };
	)
#ifdef WRITER_SAYS
	NUMBER_CHECK(valid, "ordered symbols, a complete tree and its exact histogram");
#endif
	uint32_t next[WIDEST + 1] = { 0 };
	for (int i = 2; i <= limit; i++)
	LOOP(
		writes(i, whole(next), whole(reference), watch->width)
		keeps(i >= 2 && i <= limit + 1 && watch->width == i)
		keeps(every(r, 16, r >= i || next[r] == reference[r]))
		lessens(limit + 1 - i)
	)
	{
		next[i] = (next[i - 1] + counts[i - 1]) << 1;
		NUMBER_PROOF(
			const int width = watch->width++;
			/* The memory proof also covers malformed arguments. Only an
			 * accepted record uses a count in the functional proof. */
			reference[width] = 2 * (reference[width - 1] + (valid ? recounted.histogram[width - 1] : source.counts[width - 1]));
		)
	}
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, whole(next), bytes(codes, sizeof(*codes) * size), whole(reference), watch->index, watch->seen, watch->word)
		keeps(i >= 0 && i <= n && CODES_RIGHT(codes, size, limit))
		keeps(watch->index == i && NUMBER_NAMED(symbols, i, size) && NUMBER_MATCH(codes, size))
		keeps(every(r, 16, r > limit || next[r] == reference[r]))
		lessens(n - i)
	)
	{
		const unsigned length = lengths[i] & limit;
		codes[symbols[i] & (size - 1)] = ordered(next[length]++, length);
		NUMBER_PROOF(
			NUMBER_CHECK(watch->index < source.n, "use the original number of symbols");
			const unsigned width = source.lengths[watch->index] % (source.limit + 1);
			const unsigned symbol = source.symbols[watch->index] % source.size;
			const unsigned value = reference[width]++;
			number_says(watch, symbol, (width << 16) + NUMBER_REVERSE(value, width));
			watch->index++;
		)
	}
}

/* Find the codes of these symbols from their lengths. There is a function for
 * each size of a table, because a proof about all of them takes too much
 * memory. */
STEP void
make_byte_codes(const uint16_t *symbols, int n, const uint8_t *lengths, const uint32_t *counts, uint32_t *codes NUMBER_OUTPUT)
PROMISE(
	needs(object(symbols, sizeof(*symbols) * n) && object(lengths, n) && object(counts, sizeof(*counts) * (WIDEST + 1)))
	needs(object(codes, sizeof(*codes) * LITERALS) && CODES_RIGHT(codes, LITERALS, WIDEST) && n >= 1 && n <= LITERALS)
	needs(object(watch, sizeof(*watch)))
	writes(bytes(codes, sizeof(*codes) * LITERALS), *watch)
	gives(NUMBER_WEBP(WIDEST, LITERALS))
	gives(CODES_RIGHT(codes, LITERALS, WIDEST))
)
{
	number_codes(symbols, n, lengths, WIDEST, counts, codes, LITERALS NUMBER_FROM(WIDEST, LITERALS));
}

STEP void
make_token_codes(const uint16_t *symbols, int n, const uint8_t *lengths, const uint32_t *counts, uint32_t *codes NUMBER_OUTPUT)
PROMISE(
	needs(object(symbols, sizeof(*symbols) * n) && object(lengths, n) && object(counts, sizeof(*counts) * (WIDEST + 1)))
	needs(object(codes, sizeof(*codes) * SYMBOLS) && CODES_RIGHT(codes, SYMBOLS, WIDEST) && n >= 1 && n <= GREENS)
	needs(object(watch, sizeof(*watch)))
	writes(bytes(codes, sizeof(*codes) * SYMBOLS), *watch)
	gives(NUMBER_WEBP(WIDEST, SYMBOLS))
	gives(CODES_RIGHT(codes, SYMBOLS, WIDEST))
)
{
	number_codes(symbols, n, lengths, WIDEST, counts, codes, SYMBOLS NUMBER_FROM(WIDEST, SYMBOLS));
}

/* The same for the code of the lengths */
STEP void
make_length_codes(const uint16_t *symbols, int n, const uint8_t *lengths, const uint32_t *counts, uint32_t *codes NUMBER_OUTPUT)
PROMISE(
	needs(object(symbols, sizeof(*symbols) * n) && object(lengths, n) && object(counts, sizeof(*counts) * (WIDEST + 1)))
	needs(object(codes, sizeof(*codes) * 32) && CODES_RIGHT(codes, 32, 7) && n >= 1 && n <= CODE_LENGTHS)
	needs(object(watch, sizeof(*watch)))
	writes(bytes(codes, sizeof(*codes) * 32), *watch)
	gives(NUMBER_WEBP(7, 32))
	gives(CODES_RIGHT(codes, 32, 7))
)
{
	number_codes(symbols, n, lengths, 7, counts, codes, 32 NUMBER_FROM(7, 32));
}

/* The same with a color cache */
STEP void
make_wide_codes(const uint16_t *symbols, int n, const uint8_t *lengths, const uint32_t *counts, uint32_t *codes NUMBER_OUTPUT)
PROMISE(
	needs(object(symbols, sizeof(*symbols) * n) && object(lengths, n) && object(counts, sizeof(*counts) * (WIDEST + 1)))
	needs(object(codes, sizeof(*codes) * WIDE_SYMBOLS) && CODES_RIGHT(codes, WIDE_SYMBOLS, WIDEST) && n >= 1 && n <= ALPHABET)
	needs(object(watch, sizeof(*watch)))
	writes(bytes(codes, sizeof(*codes) * WIDE_SYMBOLS), *watch)
	gives(NUMBER_WEBP(WIDEST, WIDE_SYMBOLS))
	gives(CODES_RIGHT(codes, WIDE_SYMBOLS, WIDEST))
)
{
	number_codes(symbols, n, lengths, WIDEST, counts, codes, WIDE_SYMBOLS NUMBER_FROM(WIDEST, WIDE_SYMBOLS));
}

/* ---- Codes in the file ---- */

/* The lengths in a row, as the symbols of the format: a length, 16 to repeat
 * the last one, 17 and 18 for zeros. */
typedef struct {
	uint8_t symbol[ALPHABET], extra[ALPHABET];
	int n;
} Runs;
/* In promises: each run has as many extra bits as its symbol says. */
anything(any_run);
#define EXTRA_OF(symbol) ((symbol) == 16 ? 2 : (symbol) == 17 ? 3 : (symbol) == 18 ? 7 : 0)
#define RUNS_RIGHT(r, end) whichever(any_run, end, IN_BITS((r)->extra[any_run], EXTRA_OF((r)->symbol[any_run] & 31)))

static void
add_run(Runs *r, int symbol, int extra)
{
	r->symbol[r->n] = symbol;
	r->extra[r->n++] = extra;
}

/* Add a length up to two times. */
static void
add_length(Runs *r, int length, int times)
{
	if (times > 0)
		add_run(r, length, 0);
	if (times > 1)
		add_run(r, length, 0);
}

static void
add_zeros(Runs *r, int n)
PROMISE(
	needs(object(r, sizeof(Runs)) && n >= 0 && n <= ALPHABET && r->n >= 0 && r->n <= ALPHABET - n && RUNS_RIGHT(r, r->n))
	writes(*r)
	gives(r->n >= before(r->n) && r->n <= before(r->n) + n && RUNS_RIGHT(r, r->n))
)
{
	while (n > 10)
	LOOP(
		writes(n, *r)
		keeps(n >= 0 && n <= entered(n) && r->n >= entered(r->n) && r->n <= entered(r->n) + entered(n) - n)
		keeps(RUNS_RIGHT(r, r->n))
		lessens(n)
	)
	{
		const int part = n > 138 ? 138 : n;
		add_run(r, 18, part - 11);
		n -= part;
	}
	if (n > 2)
		add_run(r, 17, n - 3);
	else
		add_length(r, 0, n);
}

static void
add_lengths(Runs *r, const uint16_t *symbols, int n, const uint8_t *lengths, int size)
PROMISE(
	needs(object(r, sizeof(Runs)) && object(symbols, sizeof(*symbols) * n) && object(lengths, n))
	needs(r->n == 0 && n >= 1 && n <= size && size <= ALPHABET)
	writes(*r)
	gives(r->n >= 0 && r->n <= size && RUNS_RIGHT(r, r->n))
)
{
	int end = 0, last = 8;
	for (int i = 0; i < n;)
	LOOP(
		writes(i, end, last, *r)
		keeps(i >= 0 && i <= n && end >= 0 && end <= size && r->n >= 0 && r->n <= end && RUNS_RIGHT(r, r->n))
		lessens(n - i)
	)
	{
		const int first = symbols[i];
		/* The symbols are in order, so they never end here. */
		if (first < end || first >= size)
			break;
		const int length = lengths[i];
		int run = 1;
		while (i + run < n && symbols[i + run] == first + run && first + run < size && lengths[i + run] == length)
		LOOP(
			writes(run)
			keeps(run >= 1 && run <= n - i && run <= size - first)
			lessens(n - run)
		)
			run++;
		add_zeros(r, first - end);
		end = first + run;
		i += run;
		if (length != last) {
			add_run(r, length, 0);
			run--;
		}
		last = length;
		while (run > 2)
		LOOP(
			writes(run, *r)
			keeps(run >= 0 && r->n >= 0 && r->n <= end - run && RUNS_RIGHT(r, r->n))
			lessens(run)
		)
		{
			const int part = run > 6 ? 6 : run;
			add_run(r, 16, part - 3);
			run -= part;
		}
		add_length(r, length, run);
	}
}

/* The order of the symbols in the file, and how many extra bits they have */
static const uint8_t length_order[CODE_LENGTHS] = { 17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
static const uint8_t length_extra[32] = { [16] = 2, [17] = 3, [18] = 7 };

/* These two read an entry of a table, like code_at(). */

/* Proof: choose */
INLINE unsigned
extra_at(const Runs *r, int i)
PROMISE(
	needs(object(r, sizeof(Runs)) && i >= 0 && i < r->n && r->n <= ALPHABET && RUNS_RIGHT(r, r->n) && choose(any_run, i))
	writes()
	gives(IN_BITS(returned, EXTRA_OF(r->symbol[i] & 31)))
)
{
	return r->extra[i];
}

/* Proof: choose */
INLINE unsigned
length_at(const uint8_t *lengths, int i, int n)
PROMISE(
	needs(object(lengths, 32) && i >= 0 && i < n && n <= 32 && LENGTHS_KNOWN(lengths, n, 7) && choose(any_place, i))
	writes()
	gives(returned <= 7)
)
{
	(void) n;
	return lengths[i];
}

/* In promises: codes with a color cache need more room. */
#define ROOM_OF(size) ((size) <= GREENS ? CODE_ROOM : WIDE_CODE_ROOM)

STEP void
write_lengths(Bits *b, const uint16_t *symbols, int n, const uint8_t *lengths, int size)
PROMISE(
	needs(BITS(b, ROOM_OF(size)) && size <= ALPHABET)
	needs(object(symbols, sizeof(*symbols) * n) && object(lengths, n) && n >= 1 && n <= size)
	writes(*b, whole(b->out))
	gives(WROTE(b, ROOM_OF(size) - 8))
)
{
	Runs r;
	r.n = 0;
	add_lengths(&r, symbols, n, lengths, size);

	/* The lengths have a prefix code themselves. */
	uint32_t uses[32] = { 0 }, codes[32] = { 0 }, some[32], counts[WIDEST + 1];
	uint16_t used[32];
	uint8_t bits[32] = { 0 }, few[32];
	int m = 0, listed = CODE_LENGTHS;
	for (int i = 0; i < r.n; i++)
	COUNTS(i, r.n, whole(uses))
		uses[r.symbol[i] & 31]++;
	for (int i = 0; i < CODE_LENGTHS; i++)
	LOOP(
		writes(i, m, whole(used), whole(some))
		keeps(i >= 0 && i <= CODE_LENGTHS && m >= 0 && m <= i)
		lessens(CODE_LENGTHS - i)
	)
		if (uses[i]) {
			used[m] = i;
			some[m++] = uses[i];
		}
	if (m > 1) {
		make_lengths(some, m, 32, 7, few, counts GIVEN_NOTE);
		make_length_codes(used, m, few, counts, codes NUMBER_NOTE);
		for (int i = 0; i < m; i++)
		LOOP(writes(i, whole(bits)) keeps(i >= 0 && i <= m && LENGTHS_KNOWN(bits, 32, 7)) lessens(m - i))
			bits[used[i] % 32] = length_at(few, i, m);
	}
	else                               /* takes no bits */
		bits[used[0] % 32] = 1;
	while (listed > 4 && !bits[length_order[listed - 1]])
	LOOP(
		writes(listed)
		keeps(listed >= 4 && listed <= CODE_LENGTHS)
		lessens(listed)
	)
		listed--;
	Bits t = *b;
	put(&t, (listed - 4) << 1, 5);
	for (int i = 0; i < listed; i++)
	LOOP(
		writes(i, t, whole(b->out))
		keeps(i >= 0 && i <= listed && t.used <= 29 && GOT(t, b->out, 29 + 3 * (unsigned) i))
		lessens(listed - i)
	)
	{
		remember(t.out, b->out);
		put(&t, length_at(bits, length_order[i], 32), 3);
		spill(&t);
	}
	/* The number of runs, which are at least two. All other symbols are
	 * not used. */
	const unsigned more = r.n > 2 ? r.n - 2 : 0, wide = (31 - __builtin_clz(more | 1)) / 2;
	put(&t, 1 | wide << 1, 4);
	put(&t, more, 2 + 2 * wide);
	for (int i = 0; i < r.n; i++)
	LOOP(
		writes(i, t, whole(b->out))
		keeps(i >= 0 && i <= r.n && t.used <= 45 && GOT(t, b->out, 102 + 14 * (unsigned) i))
		lessens(r.n - i)
	)
	{
		const int symbol = r.symbol[i] & 31;
		remember(t.out, b->out);
		spill(&t);
		const uint32_t code = code_at(codes, symbol, 32, 7);
		put(&t, code & 0xffff, code >> 16);
		put(&t, extra_at(&r, i), length_extra[symbol]);
	}
	remember(t.out, b->out);
	spill(&t);
	*b = t;
}

/* In loops: how many of the first four bits are set */
#define BITS_OF(x) (((x) & 1) + ((x) >> 1 & 1) + ((x) >> 2 & 1) + ((x) >> 3))

/* The first two symbols: below `end`, and in order */
#define SYMBOLS_IN_ORDER(end) ((n < 1 || symbols[0] < (end)) && (n < 2 || symbols[0] < symbols[1]))

/* The symbols that are used, in order, and their uses. Returns how many there
 * are. */
INLINE int
find_symbols(const uint32_t *uses, int size, uint16_t *symbols, uint32_t *some)
{
	int n = 0;
	for (int i = 0; i < size; i += 4)
	LOOP(
		writes(i, n, whole(symbols), whole(some))
		keeps(i >= 0 && i <= size && i % 4 == 0 && n >= 0 && n <= i && SYMBOLS_IN_ORDER(i))
		lessens(size - i)
	)
	{
		const vec zero = wasm_i32x4_const_splat(0);
		unsigned hits = wasm_i32x4_bitmask(wasm_i32x4_ne(wasm_v128_load(uses + i), zero));
		for (; hits; hits &= hits - 1)
		LOOP(
			writes(hits, n, whole(symbols), whole(some))
			keeps(hits < 16 && n >= 0 && n <= i + 4 - (int) BITS_OF(hits) && SYMBOLS_IN_ORDER(hits ? i + __builtin_ctz(hits) : i + 4))
			lessens(hits)
		)
		{
			const int symbol = i + __builtin_ctz(hits);
			symbols[n] = symbol;
			some[n++] = uses[symbol];
		}
	}
	return n;
}

INLINE size_t
write_any_code(Bits *b, const uint32_t *uses, int size, uint32_t *codes, int entries)
{
	uint16_t symbols[WIDE_SYMBOLS];
	uint32_t some[WIDE_SYMBOLS], counts[WIDEST + 1];
	uint8_t lengths[WIDE_SYMBOLS];
	int n = find_symbols(uses, size, symbols, some);
	if (!n) {
		PUT_ZERO(b);
		spill(b);
		return 0;
	}
	if ((n == 1 || n == 2) && symbols[n - 1] < LITERALS) {
		/* One symbol takes no bits. */
		const unsigned first = symbols[0], wide = first > 1;
		put(b, 1 | (n - 1) << 1 | wide << 2, 3);
		put(b, first, wide ? 8 : 1);
		codes[first & (entries - 1)] = (n - 1) << 16;
		if (n == 2) {
			put(b, symbols[1], 8);
			codes[symbols[1] & (entries - 1)] = 1 | 1 << 16;
		}
		spill(b);
		return n == 2 ? (size_t) some[0] + some[1] : 0;
	}
	if (n == 1) {
		/* This way is only for bytes. Another symbol without any use makes
		 * a code of the other kind. */
		symbols[1] = symbols[0];
		some[1] = some[0];
		symbols[0] = 0;
		some[0] = 0;
		n = 2;
	}
	const size_t bits = make_lengths(some, n, WIDE_SYMBOLS, WIDEST, lengths, counts GIVEN_NOTE);
	if (entries == LITERALS)
		make_byte_codes(symbols, n, lengths, counts, codes NUMBER_NOTE);
	else if (entries == SYMBOLS)
		make_token_codes(symbols, n, lengths, counts, codes NUMBER_NOTE);
	else
		make_wide_codes(symbols, n, lengths, counts, codes NUMBER_NOTE);
	write_lengths(b, symbols, n, lengths, size);
	return bits;
}

size_t
write_byte_code(Bits *b, const uint32_t *uses, uint32_t *codes)
{
	return write_any_code(b, uses, LITERALS, codes, LITERALS);
}

size_t
write_token_code(Bits *b, const uint32_t *uses, int size, uint32_t *codes)
{
	return write_any_code(b, uses, size, codes, SYMBOLS);
}

size_t
write_wide_code(Bits *b, const uint32_t *uses, int size, uint32_t *codes)
{
	return write_any_code(b, uses, size, codes, WIDE_SYMBOLS);
}

/* ---- Copies ---- */

/* The format has short codes for the distances to near pixels: 1 for the one
 * above, 2 for the left one, then the others by how far away they are. Rows
 * are for the lines above, columns for pixels from 8 to -7 to the left. */
static const uint8_t near_codes[128] = {
	96, 73, 55, 39, 23, 13, 5, 1, 255, 255, 255, 255, 255, 255, 255, 255,
	101, 78, 58, 42, 26, 16, 8, 2, 0, 3, 9, 17, 27, 43, 59, 79,
	102, 86, 62, 46, 32, 20, 10, 6, 4, 7, 11, 21, 33, 47, 63, 87,
	105, 90, 70, 52, 37, 28, 18, 14, 12, 15, 19, 29, 38, 53, 71, 91,
	110, 99, 82, 66, 48, 35, 30, 24, 22, 25, 31, 36, 49, 67, 83, 100,
	115, 108, 94, 76, 64, 50, 44, 40, 34, 41, 45, 51, 65, 77, 95, 109,
	118, 113, 103, 92, 80, 68, 60, 56, 54, 57, 61, 69, 81, 93, 104, 114,
	119, 116, 111, 106, 97, 88, 84, 74, 72, 75, 85, 89, 98, 107, 112, 117,
};

unsigned
distance_code(size_t distance, size_t w)
{
	const size_t y = distance / w, x = distance % w;
	if (x <= 8 && y < 8)
		return near_codes[16 * y + 8 - x] + 1;
	if (x + 8 > w && y < 7)
		return near_codes[16 * (y + 1) + 8 + w - x] + 1;
	return distance + NEAR_CODES;
}

/* ---- Masks of equal pixels ---- */

#define LARGER(a, b) ((a) > (b) ? (a) : (b))
#define COMPARISON(name, type, EQUAL16) \
void \
name(const type *p, size_t n, size_t d, uint8_t *mask) \
{ \
	const size_t begin = (d + 15) & ~(size_t) 15, end = n & ~(size_t) 15; \
	memset(mask, 0, begin / 8); \
	for (size_t i = begin; i < end; i += 16) \
	LOOP( \
		writes(i, whole(mask)) \
		keeps(i % 16 == 0 && i >= begin && i <= VP8L_AREA + 16) \
		COLORS_MEANS(keeps(i <= LARGER(begin, end))) \
		COLORS_MEANS(keeps(!IS_PIXEL(n) || (size_t) any_pixel >= i || MASK_BIT(mask, (size_t) any_pixel) == ((size_t) any_pixel >= begin && SAME_AS(p, d, (size_t) any_pixel)))) \
		lessens(VP8L_AREA + 16 - i) \
	) \
	{ \
		const uint16_t bits = wasm_i8x16_bitmask(EQUAL16(p + i, p + i - d)); \
		memcpy(mask + i / 8, &bits, 2); \
	} \
	memset(mask + (begin > end ? begin : end) / 8, 0, 10); \
	for (size_t i = d; i < begin && i < n; i++) \
	LOOP( \
		writes(i, whole(mask)) \
		keeps(i >= d && i <= n) \
		COLORS_MEANS(keeps(i <= begin && !MASK_BIT(mask, n))) \
		COLORS_MEANS(keeps(!IS_PIXEL(n) || MASK_BIT(mask, (size_t) any_pixel) == (((size_t) any_pixel < i || ((size_t) any_pixel >= begin && (size_t) any_pixel < end)) && SAME_AS(p, d, (size_t) any_pixel)))) \
		lessens(n - i) \
	) \
		mask[i / 8] |= (p[i] == p[i - d]) << i % 8; \
	for (size_t i = begin > end ? begin : end; i < n; i++) \
	LOOP( \
		writes(i, whole(mask)) \
		keeps(i >= begin && i <= n + 16) \
		COLORS_MEANS(keeps(i >= LARGER(begin, end) && (i <= n || i == begin)) keeps(!MASK_BIT(mask, n))) \
		COLORS_MEANS(keeps(!IS_PIXEL(n) || MASK_BIT(mask, (size_t) any_pixel) == ((size_t) any_pixel < i && SAME_AS(p, d, (size_t) any_pixel)))) \
		lessens(n + 16 - i) \
	) \
		mask[i / 8] |= (p[i] == p[i - d]) << i % 8; \
}

#define EQUAL_BYTES(a, b) wasm_i8x16_eq(wasm_v128_load(a), wasm_v128_load(b))
#define EQUAL4(a, b, i) wasm_i32x4_eq(wasm_v128_load((a) + (i)), wasm_v128_load((b) + (i)))
#define EQUAL_PIXELS(a, b) wasm_i8x16_narrow_i16x8( \
	wasm_i16x8_narrow_i32x4(EQUAL4(a, b, 0), EQUAL4(a, b, 4)), \
	wasm_i16x8_narrow_i32x4(EQUAL4(a, b, 8), EQUAL4(a, b, 12)))

COMPARISON(compare_bytes, uint8_t, EQUAL_BYTES)
COMPARISON(compare_pixels, uint32_t, EQUAL_PIXELS)

unsigned
long_run(const uint8_t *mask, size_t i COLORS_MEANS(, size_t end))
{
	unsigned n = 0;
	for (unsigned more = 64; more > 56 && n < LENGTH_MAX; n += more)
	LOOP(
		writes(n, more)
		keeps(n <= LENGTH_MAX + 64 && more <= 64)
		COLORS_MEANS(keeps(RUN_SAYS(mask, i, n, (size_t) any_pixel, any_pixel >= 0) && RUN_SAYS(mask, i, n, end, 1)))
		lessens(more > 56 ? LENGTH_MAX + 65 - n : 0)
	)
		more = run_at(mask, i + n);
	return n < LENGTH_MAX ? n : LENGTH_MAX;
}
