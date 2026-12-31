#define FOLLOWS_LISTS
#include "deflate.h"
#include <stdlib.h>
#include <string.h>
#include "checksums.h"
#include "deflate-parts.h"
#include "deflate-paths.h"
#include "planned.h"
#include "proofs/memory/finish.h"

enum {
	REMEMBERED = 3,                /* pixels at the end of a match */
	/* What is expected in a new block counts as much as so many symbols. */
	EXPECTED = 2048,
	/* A block with less than this is not worth an end of its own. */
	LEAST_BLOCK = 1000,
	USES = sizeof(Uses) / 4,
};

INLINE uint64_t
load64(const uint8_t *p)
{
	uint64_t x;
	memcpy(&x, p, 8);
	return x;
}

/* The number of the highest bit, or 0 */
INLINE int
highest_bit(uint32_t x)
{
	return 31 - __builtin_clz(x | 1);
}

/* ---- Costs ---- */

/* 4 * log2(x), rounded. 0 counts as 1. */
INLINE int
log_of(uint32_t x)
{
	static const uint8_t more[17] = { 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4 };
	const int zeros = __builtin_clz(x | 1);
	return 4 * (31 - zeros) + more[(x << zeros >> 27 & 15) + (x << zeros >> 26 & 1)];
}

INLINE int
between(int least, int x, int most)
{
	return x < least ? least : x > most ? most : x;
}

/* The costs of literals with this distance to a common value, up or down */
static vec
costs_around(const uint32_t *literals, int value, int all, int usual)
PROMISE(
	needs(object(literals, 4 * LITERALS) && value >= 0 && value < LITERALS && all >= 0 && all <= 256)
	writes()
)
{
	uint8_t cost[16];
	for (int i = 0; i < 15; i++) COUNTS(i, 15, whole(cost)) {
		const uint32_t n = literals[(value + i) & 255] + literals[(value - i) & 255];
		cost[i] = between(4, all + 4 - log_of(n + 1), 44);
	}
	cost[15] = usual;
	return wasm_v128_load(cost);
}

/* Use the numbers of the last block until there are more of this one. */
static void
expect(Deflater *d)
PROMISE(needs(object(d, sizeof(Deflater))) writes(d->before))
{
	const uint32_t *const from = (const uint32_t *) &d->block.uses;
	uint32_t *const to = (uint32_t *) &d->before, all = 1;
	for (int i = 0; i < 2 * LITERALS; i++) COUNTS(i, 2 * LITERALS, all)
		all += from[i];
	for (size_t i = 0; i < USES; i++) COUNTS(i, USES, d->before)
		to[i] = (uint64_t) from[i] * (16 * EXPECTED) / (all + !all) + 1 + (i >= 2 * LITERALS);
}

/* The most common literal, except for one. Also tells how many literals there are, and
 * how many different ones. */
INLINE int
most_common(const uint32_t *literals, int except, uint32_t *all, uint32_t *kinds)
PROMISE(
	needs(object(literals, 4 * LITERALS) && object(all, 4) && object(kinds, 4))
	writes(*all, *kinds)
	gives(returned >= 0 && returned < LITERALS)
)
{
	const vec zero = wasm_i32x4_const_splat(0), hidden = wasm_i32x4_splat(except);
	vec numbers = wasm_i32x4_const(0, 1, 2, 3), best = zero, name = zero, sum = zero, used = zero;
	for (int i = 0; i < LITERALS; i += 4)
	LOOP(writes(i, numbers, best, name, sum, used) keeps(i >= 0 && i <= LITERALS && i % 4 == 0) lessens(LITERALS - i)) {
		const vec n = wasm_v128_load(literals + i), seen = wasm_v128_andnot(n, wasm_i32x4_eq(numbers, hidden)), more = wasm_u32x4_gt(seen, best);
		best = wasm_v128_bitselect(seen, best, more);
		name = wasm_v128_bitselect(numbers, name, more);
		sum = wasm_i32x4_add(sum, n);
		used = wasm_i32x4_sub(used, wasm_i32x4_ne(n, zero));
		numbers = wasm_i32x4_add(numbers, wasm_i32x4_const_splat(4));
	}
	uint32_t counts[4], names[4], sums[4], uses[4];
	wasm_v128_store(counts, best);
	wasm_v128_store(names, name);
	wasm_v128_store(sums, sum);
	wasm_v128_store(uses, used);
	int top = 0;
	for (int i = 1; i < 4; i++) LOOP(writes(i, top) keeps(i >= 1 && i <= 4 && top >= 0 && top < 4) lessens(4 - i))
		if (counts[i] > counts[top])
			top = i;
	*all = sums[0] + sums[1] + sums[2] + sums[3];
	*kinds = uses[0] + uses[1] + uses[2] + uses[3];
	return names[top] % LITERALS;
}

/* Scale many counts by the same fraction. Rounding the multiplier up adds
 * less than DEFLATE_ROOM / 2^31 to each result, less than a step of 1 / sum.
 * It therefore keeps the integer part, also when the division is exact. */
_Static_assert((uint64_t) DEFLATE_ROOM * (DEFLATE_ROOM + 1) < 1u << 31, "keep enough bits for each count");
static uint64_t
multiplier(uint32_t total, uint32_t sum)
{
	return (((uint64_t) total << 31) + sum - 1) / (sum + !sum);
}

/* What to expect of literals and matches in rows that are not like those before, from the
 * numbers of their bytes */
static void
expect_rows(Uses *u, const uint32_t *new, uint32_t sum)
PROMISE(needs(object(u, sizeof(Uses)) && object(new, 4 * LITERALS)) writes(*u))
{
	const uint64_t scale = multiplier(16 * EXPECTED, sum);
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, *u) {
		u->literals[i] = (new[i] * scale >> 31) + 1;
		u->lengths[i] = i < 14 ? 9 : 1;
	}
	for (int i = 0; i < DISTANCES; i++) COUNTS(i, DISTANCES, *u)
		u->distances[i] = 3;
}

/* As many literals as there are, but half of them like the new rows */
static void
expect_new(uint32_t *literals, const uint32_t *new, uint32_t sum)
PROMISE(needs(object(literals, 4 * LITERALS) && object(new, 4 * LITERALS)) writes(bytes(literals, 4 * LITERALS)))
{
	/* At most 16 times LITERAL_ROOM plus 16 times EXPECTED and one
	 * for each literal. The scaled count still fits in 64 bits. */
	uint32_t usual = 0;
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, usual)
		usual += literals[i];
	const uint64_t scale = multiplier(usual, sum);
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, bytes(literals, 4 * LITERALS))
		literals[i] = (literals[i] + (new[i] * scale >> 31)) / 2;
}

/* Estimate how many bits everything takes if there is so much of it. */
static void
costs_for(Costs *c, const Uses *u)
PROMISE(needs(object(c, sizeof(Costs)) && object(u, sizeof(Uses))) writes(*c))
{
	uint32_t matches = 0, literals, classes[16] = { 0 }, kinds;
	const int first = most_common(u->literals, -1, &literals, &kinds), second = most_common(u->literals, first, &literals, &kinds);
	for (int i = 0; i < DISTANCES; i++) COUNTS(i, DISTANCES, matches, whole(classes)) {
		matches += u->distances[i];
		classes[i / 2] += u->distances[i];
	}
	const int all = log_of(literals + matches + 1);
	/* What the others take on average */
	uint32_t rare = literals;
	for (int i = -14; i < 15; i++) COUNTS(i, 15, rare, kinds) {
		const uint32_t a = u->literals[(first + i) & 255], b = u->literals[(second + i) & 255];
		const int twice = abs((int8_t) (second + i - first)) < 15;
		rare -= a + (twice ? 0 : b);
		kinds -= !!a + (!twice && b);
	}
	const int usual = between(4, all - log_of(rare / (kinds + !kinds) + 1), 44);
	c->first = wasm_i8x16_splat(first);
	c->second = wasm_i8x16_splat(second);
	c->by_first = costs_around(u->literals, first, all, usual);
	c->by_second = costs_around(u->literals, second, all, usual);
	uint8_t lengths[16];
	for (int i = 0; i < 16; i++) COUNTS(i, 16, whole(lengths), *c) {
		/* Neighbours tell about the ones which are rare by chance. */
		const uint32_t n = i < 2 ? 0 : 2 * u->lengths[i - 2] + u->lengths[i - 1] + (i > 2 ? u->lengths[i - 3] : 0);
		lengths[i] = i < 2 ? 255 : between(4, all - log_of(n / 4 + 1), 44) / 2;
		c->distances[i] = (between(4, log_of(matches + 8) - log_of(classes[i] + 1) + 4, 32) + (i > 1 ? 4 * (i - 1) : 0)) / 2;
	}
	c->lengths = wasm_v128_load(lengths);
}

/* What each length costs, in quarters of a bit */
static void
price_lengths(uint8_t *to, const uint32_t *now, const uint32_t *before)
PROMISE(needs(object(to, VECTOR + LITERALS + VECTOR) && object(now, 4 * LITERALS) && object(before, 4 * LITERALS)) writes(bytes(to, VECTOR + LITERALS + VECTOR)))
{
	uint32_t uses[32] = { 0 }, all = 1;
	int more;
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, whole(uses), all, more) {
		const uint32_t n = 16 * now[i] + before[i];
		uses[(length_symbol(i, &more) - LITERALS - 1) % 32] += n;
		all += n;
	}
	const int most = log_of(all);
	uint8_t costs[32];
	for (int i = 0; i < 32; i++) COUNTS(i, 32, whole(costs))
		costs[i] = between(4, most - log_of(uses[i] + 1), 44);
	memset(to, 255, VECTOR + LITERALS + VECTOR);
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, bytes(to, VECTOR + LITERALS + VECTOR), more)
		to[VECTOR + i] = costs[(length_symbol(i, &more) - LITERALS - 1) % 32] + 4 * more;
}

/* Does the writer move the ends of matches between these rows? With indices, that saves most. With
 * other pixels, it takes too long for what it saves, except in small pictures. */
#define USES_ENDS(d) ((d)->patient && !(d)->quick && (d)->found_some && (d)->unit == 1)

/* The same for these new rows. */
STEP void
set_costs(Deflater *d, const uint8_t *rows, size_t n, int other)
PROMISE(
	needs(object(d, sizeof(Deflater)) && n <= DEFLATE_ROOM && object(rows, n))
	writes(d->costs, d->before, d->priced)
)
{
	Uses assumed;
	/* A sample stands for the whole group and the tail counts byte by byte. */
	uint32_t new[LITERALS] = { 0 };
	const uint32_t sum = n + 1;
	const int filtered = d->kind == FILTERED;
	if (filtered || other)
		count_bytes(new, rows, n, 8);
	/* What was in the last block says little about other rows. After a filter,
	 * it can even mislead: matches look cheap as long as there are many. */
	if (other || (filtered && !d->block.literal_count))
		expect_rows(&d->before, new, sum);
	/* What to expect as long as little is known */
	const uint32_t *const now = (const uint32_t *) &d->block.uses, *const before = (const uint32_t *) &d->before;
	for (size_t i = 0; i < USES; i++) COUNTS(i, USES, whole(&assumed))
		((uint32_t *) &assumed)[i] = 16 * now[i] + before[i];
	if (filtered)
		expect_new(assumed.literals, new, sum);
	costs_for(&d->costs, &assumed);
	const size_t count = d->block.count;
	if (USES_ENDS(d) && (count < d->priced || count > d->priced + d->priced / 2 + 16)) {
		price_lengths(d->costs.by_length, now + LITERALS, before + LITERALS);
		d->priced = count;
	}
}

/* ---- Matches ---- */

/* How many of the next 16 bytes are the same as somewhere before */
INLINE unsigned
same_bytes(vec here, const uint8_t *p)
{
	return __builtin_ctz(~wasm_i8x16_bitmask(wasm_i8x16_eq(here, wasm_v128_load(p))));
}

/* The 16 bytes at this place */
INLINE vec
load_here(const uint8_t *window, size_t at)
PROMISE(needs(object(window, WINDOW + BEHIND) && at <= WINDOW) writes() gives(HAS_BYTES(returned, window, at)))
{
	return wasm_v128_load(window + at);
}

/* The same for a place in the window, which `here` has the bytes of, and the one before it by the distance */
INLINE unsigned
same_here(vec here, const uint8_t *window, size_t at, size_t distance)
PROMISE(
	needs(object(window, WINDOW + BEHIND) && at <= WINDOW && distance <= at && HAS_BYTES(here, window, at))
	writes()
	gives(returned <= VECTOR && COPIES(window, at, at + returned, distance))
)
{
	return same_bytes(here, window + at - distance);
}

/* How many bytes at this place are the same as those before by the distance, if the first
 * n are. */
INLINE size_t
extend_match(const uint8_t *window, size_t at, size_t distance, size_t n, size_t most)
PROMISE(
	needs(object(window, WINDOW + BEHIND) && at <= WINDOW && distance <= at && most <= WINDOW - at)
	writes()
	gives(returned <= most && (before(n) > most || COPIES(window, at + before(n), at + returned, distance)))
)
{
	const uint8_t *const p = window + at;
	only_proof(
		const _Bool seen = n <= most && any_copied >= 0 && (size_t) any_copied >= at + n && (size_t) any_copied < at + most;
		const uint8_t byte = seen ? window[any_copied] : 0, before_it = seen ? window[any_copied - distance] : 0;
	)
	for (; n < most; n += VECTOR)
	LOOP(
		writes(n)
		keeps(n >= entered(n) && (n == entered(n) || n < most + VECTOR) && (!seen || (size_t) any_copied >= at + n || byte == before_it))
		lessens(n < most ? most - n : 0)
	) {
		const unsigned same = same_bytes(wasm_v128_load(p + n), p + n - distance);
		if (same < VECTOR) {
			n += same;
			break;
		}
	}
	return n < most ? n : most;
}

/* How much shorter the data gets without the next 1 to 16 bytes as literals, but
 * with the length of a match instead, in halves of a bit */
INLINE vec
gains_of(const Costs *c, vec here)
{
	const vec last = SPLAT8(15), zero = wasm_i32x4_const_splat(0);
	const vec a = pick(c->by_first, wasm_u8x16_min(wasm_i8x16_abs(wasm_i8x16_sub(here, c->first)), last));
	const vec b = pick(c->by_second, wasm_u8x16_min(wasm_i8x16_abs(wasm_i8x16_sub(here, c->second)), last));
	vec sum = wasm_u8x16_min(a, b);
	sum = wasm_i8x16_add(sum, wasm_i8x16_shuffle(zero, sum, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30));
	sum = wasm_i8x16_add(sum, wasm_i8x16_shuffle(zero, sum, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29));
	sum = wasm_u8x16_avgr(sum, wasm_i8x16_shuffle(zero, sum, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27));
	sum = wasm_u8x16_add_sat(sum, wasm_i8x16_shuffle(zero, sum, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23));
	return wasm_u8x16_sub_sat(sum, c->lengths);
}

/* What a distance costs, in halves of a bit. In a function of its own, the proofs of its
 * callers don't need what is in this table: they are much faster then. */
INLINE int
cost_of(const uint8_t *distances, size_t distance)
PROMISE(
	needs(object(distances, 16) && distance >= 1 && distance <= 1 << 16)
	writes()
	gives(returned >= 0 && returned <= 255)
)
{
	return distances[highest_bit(distance - 1)];
}

typedef struct {
	size_t length, distance;
	int gain;
} Match;

/* The match with this distance, if it saves more than the best one so far. The
 * others follow each other from the nearest to the farthest. */
INLINE Match
better_match(Match best, const uint8_t *window, size_t at, vec here, size_t distance, size_t most, const uint8_t *gains, const uint8_t *distances)
PROMISE(
	needs(object(window, WINDOW + BEHIND) && at <= WINDOW && distance >= 1 && distance <= at && distance <= 1 << 16 && most <= WINDOW - at)
	needs(object(gains, VECTOR) && object(distances, 16) && HAS_BYTES(here, window, at))
	writes()
	gives((returned.length == best.length && returned.distance == best.distance && returned.gain == best.gain) ||
		(returned.distance == distance && returned.length <= WINDOW && COPIES(window, at, at + returned.length, distance)))
)
{
	size_t length = same_here(here, window, at, distance);
	if (length < SHORTEST)
		return best;
	int gain = gains[length - 1] - cost_of(distances, distance);
	if (length == VECTOR) {
		/* What follows is worth at least half a bit for each byte. */
		length = extend_match(window, at, distance, VECTOR, most);
		gain += (length - VECTOR) / 2 - 2 * highest_bit(length / VECTOR);
	}
	return gain > best.gain ? (Match) { length, distance, gain } : best;
}

/* How many bytes before both places are the same as well, up to eight */
INLINE size_t
same_before(const uint8_t *window, size_t at, size_t distance)
PROMISE(
	needs(object(window, WINDOW + BEHIND) && at <= WINDOW && distance <= at && at - distance >= 8)
	writes()
	gives(returned <= 8 && COPIES(window, at - returned, at, distance))
)
{
	const uint8_t *const p = window + at;
	const vec different = wasm_v128_xor(wasm_v128_load64_zero(p - 8), wasm_v128_load64_zero(p - 8 - distance));
	return __builtin_clzll(wasm_i64x2_extract_lane(different, 0) | 1) >> 3;
}

/* A long match needs several sequences, and each of them has all bits of the
 * distance. If it goes on with repeated pixels, these have a short one. */
INLINE size_t
limited(const uint8_t *p, size_t length, size_t distance, int unit)
{
	const int long_one = length > LONGEST && distance != (size_t) unit;
	return long_one && same_bytes(wasm_v128_load(p + LONGEST), p + LONGEST - unit) == VECTOR ? LONGEST : length;
}

/* ---- Results ---- */

#ifdef CBMC
/* Facts for the proofs. This byte of the window is the one of the data at its place.
 * Proof: choose */
INLINE void
seen_at(const uint8_t *window, size_t base, size_t oldest, size_t filled, size_t x)
PROMISE(
	needs(object(window, WINDOW + BEHIND) && filled <= WINDOW && x >= oldest && x < filled && WINDOW_IS(window, base, oldest, filled) && choose(any_place, x))
	writes()
	gives(window[x] == DATA(base + x))
)
{
	(void) window, (void) base, (void) oldest, (void) filled, (void) x;
}

/* Bytes that are the same in the window are so in the data.
 * Proof: choose */
INLINE void
repeats_there(const uint8_t *window, size_t base, size_t oldest, size_t filled, size_t from, size_t to, size_t distance)
PROMISE(
	needs(object(window, WINDOW + BEHIND) && filled <= WINDOW && oldest <= filled && from <= to && to <= filled && distance >= 1 && distance <= HISTORY)
	needs((from == to || from >= oldest + distance) && WINDOW_IS(window, base, oldest, filled) && COPIES(window, from, to, distance) && choose(any_copied, (size_t) any_byte - base))
	writes()
	gives(REPEATS(base + from, base + to, distance))
)
{
	const size_t x = (size_t) any_byte - base;
	if (any_byte >= 0 && x >= from && x < to) {
		seen_at(window, base, oldest, filled, x);
		seen_at(window, base, oldest, filled, x - distance);
	}
}

/* The end of this sequence is where the next one begins.
 * Proof: choose */
INLINE void
this_joins(const Sequence *list, size_t n, size_t i, size_t end, size_t end_literal)
PROMISE(
	needs(object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && i < n && n <= SEQUENCES + MORE_SEQUENCES)
	needs(TILED(list, n, end, end_literal) && choose(any_sequence, i))
	writes()
	gives(HAS_PLACE(list[i]) && JOINS(list[i], NEXT_PLACE(list, i, n, end), NEXT_LITERAL(list, i, n, end_literal)))
)
{
	(void) list, (void) n, (void) i, (void) end, (void) end_literal;
}
#endif

/* Copy bytes in steps of a vector. Proof: bytewise */
INLINE void
copy_literals(uint8_t *to, const uint8_t *from, size_t n LISTED(size_t place))
PROMISE(
	needs(n <= DEFLATE_ROOM && object(to, n + VECTOR - 1) && object(from, n + VECTOR - 1))
	needs(place <= LAST_PLACE)
	writes(bytes(to, n + VECTOR - 1))
	gives(SAME_FROM(to, from, n, place))
)
{
	for (size_t i = 0; i < n; i += VECTOR)
	LOOP(
		writes(i, bytes(to, n + VECTOR - 1))
		keeps(i % VECTOR == 0 && i < n + VECTOR && SAME_FROM(to, from, i, place))
		lessens(n + VECTOR - i)
	)
		wasm_v128_store(to + i, wasm_v128_load(from + i));
}

/* Add the next n bytes of the window as literals behind the run, which has `run` of them. */
INLINE void
take_literals(uint8_t *literals, size_t literal_count, const uint8_t *window, size_t from, size_t n LISTED(size_t run, size_t base, size_t oldest, size_t filled))
PROMISE(
	needs(object(literals, LITERAL_ROOM + VECTOR) && object(window, WINDOW + BEHIND) && n <= DEFLATE_ROOM && literal_count <= LITERAL_ROOM && n <= LITERAL_ROOM - literal_count)
	needs(filled <= WINDOW && from >= oldest && from <= filled && n <= filled - from && WINDOW_IS(window, base, oldest, filled))
	needs(run <= literal_count && run <= base + from && LITERALS_ARE(literals, literal_count - run, run, base + from - run))
	writes(bytes_from(literals + literal_count))
	gives(LITERALS_ARE(literals, literal_count - run, run + n, base + from - run))
)
{
	only_proof(
		if (any_byte >= 0 && (size_t) any_byte >= base + from && (size_t) any_byte < base + from + n)
			seen_at(window, base, oldest, filled, (size_t) any_byte - base);
	)
	copy_literals(literals + literal_count, window + from, n LISTED(base + from));
}

/* In promises: the distances of the first n sequences are as before, because their symbols can
 * be counted already. The others are new. */
#define DISTANCES_STAY(list, n, old) whichever(any_sequence, n, (list)[any_sequence].distance == old((list)[any_sequence].distance) && \
	(list)[any_sequence].more == old((list)[any_sequence].more))
#define NEW_RIGHT(list, from, n) whichever(any_sequence, n, any_sequence < (from) || SEQUENCE_RIGHT((list)[any_sequence]))

/* Add a match to the list, and return how many this has then. The symbols and the other
 * bits are the same as in the output already. */
INLINE size_t
add_match(Sequence *list, size_t count, size_t literals, size_t length, unsigned distance LISTED(size_t place, size_t literal))
PROMISE(
	needs(object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && count <= SEQUENCES + 4)
	needs(length >= SHORTEST && length <= DEFLATE_ROOM && distance >= 1 && distance <= HISTORY)
	needs(place <= LAST_PLACE - 2 * WINDOW && literals <= LITERAL_ROOM && literal <= LITERAL_ROOM - literals && REPEATS(place + literals, place + literals + length, distance))
	writes(whole(list))
	gives(returned > count && returned <= count + 130)
	gives(list[count].place == place && list[count].literal == literal)
	gives(COPIES_LISTED(list, count, returned, place + literals + length, literal + literals) && NEW_LITERALS(list, count, returned, literal, literals) && NEW_UNMARKED(list, count, returned))
	gives(PLACES_STAY(list, count, before) && FIRST_STAYS(list, count, before))
	gives(NEW_RIGHT(list, count, returned) && DISTANCES_STAY(list, count, before))
	gives(length > 2 * LONGEST || returned <= count + 3)
	gives(DISTANCE_OF(list[returned - 1]) == distance)
)
{
	const uint32_t x = distance - 1, zeros = __builtin_clz(x | 1), top = x << zeros;
	const Sequence whole_one = { 0, LONGEST - SHORTEST, x < 2 ? x : 2 * (31 - zeros) + (top >> 30 & 1), x < 2 ? 0 : top << 2 };
	Sequence next = whole_one;
	next.literals = literals;
	only_proof(
		__CPROVER_assert(DISTANCE_OF(whole_one) == distance, "the symbol and the other bits say this distance");
		const size_t end = place + literals + length;
		next.place = place;
		next.literal = literal;
	)
	while (length > LONGEST)
	LOOP(
		writes(length, count, next, whole(list))
		keeps(COPY_FROM(next) + length == end && next.literal + next.literals == literal + literals && DISTANCE_OF(next) == distance)
		keeps(count == entered(count) ? next.place == place && next.literal == literal : list[entered(count)].place == place && list[entered(count)].literal == literal)
		keeps(NEW_UNMARKED(list, entered(count), count) && NEW_LITERALS(list, entered(count), count, literal, literals) && next.literals == (count == entered(count) ? literals : 0))
		keeps(COPIES_LISTED(list, entered(count), count, next.place, next.literal) && PLACES_STAY(list, entered(count), entered) && FIRST_STAYS(list, entered(count), entered))
		keeps(length >= SHORTEST && count >= entered(count) && count <= SEQUENCES + 4 + 129)
		keeps(length <= entered(length) && 255 * (count - entered(count)) <= entered(length) - length)
		keeps(next.distance == whole_one.distance && next.more == whole_one.more)
		keeps(NEW_RIGHT(list, entered(count), count) && DISTANCES_STAY(list, entered(count), entered))
		lessens(length)
	) {
		/* The last one can't have only one or two bytes. */
		const size_t now = length < LONGEST + SHORTEST ? length - SHORTEST : LONGEST;
		next.length = now - SHORTEST;
		length -= now;
		list[count++] = next;
		only_proof(const Sequence last = next;)
		next = whole_one;
		only_proof(next.place = COPY_END(last); next.literal = last.literal + last.literals;)
	}
	next.length = length - SHORTEST;
	list[count++] = next;
	return count;
}

/* ---- Joined matches ---- */

enum {
	JOINED = 8, MOST_BETWEEN = 64,      /* matches, and literals in front of each */
	/* About what the length of a match and a literal cost, in halves of a bit */
	LENGTH_COST = 12, LITERAL_COST = 8,
	LEAST_SAVED = 8,                    /* These costs are only estimates. */
};

/* What a new match can replace in front of it */
typedef struct {
	size_t count;                  /* the last matches */
	size_t more;                   /* their bytes, with the literals behind them */
	size_t between;                /* these literals */
	size_t literals;               /* in front of all this, since the match before */
} Joined;

/* add_match() makes so many sequences. */
INLINE size_t
pieces(size_t length)
{
	return (length + LONGEST - 1) / LONGEST;
}

/* The same with one more match in front, if this distance is right for its bytes and the
 * literals behind it, or no change. Proof: any-loads */
INLINE Joined
one_more(Joined j, Sequence s, const uint8_t *window, size_t from, size_t oldest, size_t at, size_t distance)
PROMISE(
	needs(object(window, WINDOW + BEHIND) && oldest >= VECTOR && from >= oldest && from <= at && at <= WINDOW)
	needs(distance >= 1 && distance <= HISTORY && j.count < JOINED && j.more <= at - from)
	writes()
	gives(returned.count == j.count || (returned.count == j.count + 1 && returned.more <= at - from && returned.more <= j.more + LONGEST + MOST_BETWEEN &&
		j.literals <= MOST_BETWEEN && returned.between == j.between + j.literals &&
		returned.more == j.more + SHORTEST + s.length + j.literals && returned.literals == s.literals &&
		returned.more + distance + oldest <= at && COPIES(window, at - returned.more, at - j.more, distance)))
)
{
	const size_t part = SHORTEST + s.length + j.literals, end = at - j.more;
	if (j.literals > MOST_BETWEEN || end < from + part || end < oldest + part + distance)
		return j;
	const size_t start = end - part;
	if (window[start] != window[start - distance] || extend_match(window, start, distance, 0, part) != part)
		return j;
	return (Joined) { j.count + 1, j.more + part, j.between + j.literals, s.literals };
}

/* How many bytes in front of this place, up to `most`, are the same as those by the distance before them */
INLINE size_t
same_in_front(const uint8_t *window, size_t at, size_t distance, size_t most)
PROMISE(
	needs(object(window, WINDOW + BEHIND) && at <= WINDOW && distance <= at && most <= at - distance)
	writes()
	gives(returned <= most && COPIES(window, at - returned, at, distance))
)
{
	const uint8_t *const p = window + at;
	size_t n = 0;
	for (; n + VECTOR <= most; n += VECTOR)
	LOOP(writes(n) keeps(n <= most && COPIES(window, at - n, at, distance)) lessens(most - n)) {
		const uint8_t *const from = p - n - VECTOR;
		const uint32_t other = 0xffff & ~wasm_i8x16_bitmask(wasm_i8x16_eq(wasm_v128_load(from), wasm_v128_load(from - distance)));
		if (other)
			return n + __builtin_clz(other) - 16;
	}
	for (; n < most && *(p - n - 1) == *(p - n - 1 - distance); n++)
	LOOP(writes(n) keeps(n <= most && COPIES(window, at - n, at, distance)) lessens(most - n));
	return n;
}

/* Two matches that follow each other can share their bytes in another way, and keep their distances.
 * The second one, which begins at this place, takes some bytes from the end of the other. Common
 * lengths cost least, and so does the longest one. Both lengths are without SHORTEST. */
static size_t
bytes_to_take(const uint8_t *by_length, size_t first, size_t second, const uint8_t *window, size_t oldest, size_t at, size_t distance)
PROMISE(
	needs(object(by_length, VECTOR + LITERALS + VECTOR) && object(window, WINDOW + BEHIND) && first <= LONGEST - SHORTEST && second <= LONGEST - SHORTEST)
	needs(oldest <= WINDOW && at <= WINDOW && distance >= 1 && distance <= HISTORY)
	writes()
	gives(returned <= first && returned <= LONGEST - SHORTEST - second && COPIES(window, at - returned, at, distance))
	gives(!returned || oldest + distance + returned <= at)
)
{
	const uint8_t *const costs = by_length + VECTOR;
	size_t most = first < LONGEST - SHORTEST - second ? first : LONGEST - SHORTEST - second;
	if (at <= oldest + distance)
		return 0;
	most = most < at - oldest - distance ? most : at - oldest - distance;
	most = same_in_front(window, at, distance, most);
	int least = costs[first] + costs[second];
	size_t taken = 0;
	for (size_t k = 1; k <= most; k += VECTOR)
	LOOP(writes(k, least, taken) keeps(k >= 1 && k <= most + VECTOR && taken <= most) lessens(most + VECTOR - k)) {
		/* 16 ways at once. Those behind the last one don't count. */
		const vec shorter = wasm_v128_load(costs + first - k - (VECTOR - 1)), longer = wasm_v128_load(costs + second + k);
		const vec sums = wasm_u8x16_add_sat(longer, wasm_i8x16_shuffle(shorter, shorter, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0));
		uint32_t cheaper = wasm_i8x16_bitmask(wasm_u8x16_lt(sums, wasm_i8x16_splat(least)));
		if (most - k < VECTOR - 1)
			cheaper &= (2u << (most - k)) - 1;
		for (; cheaper; cheaper &= cheaper - 1)
		LOOP(
			writes(cheaper, least, taken)
			keeps(taken <= most && !(cheaper >> (most - k < VECTOR ? most - k + 1 : VECTOR)))
			lessens(cheaper)
		) {
			const size_t way = k + __builtin_ctz(cheaper);
			if (costs[first - way] + costs[second + way] < least) {
				least = costs[first - way] + costs[second + way];
				taken = way;
			}
		}
	}
	return taken;
}

/* The matches before the place `at` were chosen when nobody knew the next one. If its distance
 * is right for them and the literals between them as well, a longer match can start there.
 * Then fewer distances and literals have to be written. Only the last `count` matches, `room`
 * literals and the bytes from `from` on can be replaced. */
#define REPLACES(list, all, j, to, to_literal) (!(j).count || (HAS_PLACE((list)[(all) - (j).count]) && COPY_FROM((list)[(all) - (j).count]) + (j).more == (to) && \
	(list)[(all) - (j).count].literals == (j).literals && (list)[(all) - (j).count].literal + (j).literals + (j).between == (to_literal)))
static Joined
joined(const Sequence *list, size_t all, size_t count, size_t run, size_t room, const uint8_t *window, size_t from, size_t oldest,
	size_t at, size_t distance, size_t length, const uint8_t *distances LISTED(size_t place, size_t literal))
PROMISE(
	needs(object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && all <= SEQUENCES + MORE_SEQUENCES && count <= all)
	needs(object(window, WINDOW + BEHIND) && object(distances, 16) && oldest >= VECTOR && oldest <= BEGIN && from >= oldest && from <= at && at <= WINDOW)
	needs(distance >= 1 && distance <= HISTORY && length <= WINDOW && run <= LITERAL_ROOM + DEFLATE_ROOM && room <= LITERAL_ROOM + DEFLATE_ROOM)
	writes()
	gives(returned.count <= count && returned.count <= JOINED && returned.more <= at - from && returned.more <= JOINED * (LONGEST + MOST_BETWEEN))
	gives(returned.count ? returned.between >= run && returned.between <= room : returned.more == 0 && returned.between == 0 && returned.literals == run)
	/* `at` is this `place` in the data, and so many literals are before it. The first match that isn't needed any more begins as far before it as this says. */
	needs(run <= place && run <= literal && TILED(list, all, place - run, literal - run))
	gives(COPIES(window, at - returned.more, at, distance) && (!returned.count || returned.more + distance + oldest <= at))
	gives(REPLACES(list, all, returned, place, literal))
)
{
	Joined now = { .literals = run }, best = now;
	const int again = cost_of(distances, distance) + LENGTH_COST;
	const size_t alone = pieces(length);
	int freed = 0, most = LEAST_SAVED;
	while (now.count < JOINED && now.count < count)
	LOOP(
		writes(now, best, freed, most)
		keeps(now.count <= JOINED && now.count <= count && now.more <= at - from && now.more <= now.count * (LONGEST + MOST_BETWEEN))
		keeps(now.count ? now.between >= run && now.between <= room : now.between == 0 && now.literals == run)
		keeps(best.count <= now.count && best.more <= at - from && best.more <= JOINED * (LONGEST + MOST_BETWEEN))
		keeps(best.count ? best.between >= run && best.between <= room : best.more == 0 && best.between == 0 && best.literals == run)
		keeps((!now.count || now.more + distance + oldest <= at) && COPIES(window, at - now.more, at, distance) && REPLACES(list, all, now, place, literal))
		keeps((!best.count || best.more + distance + oldest <= at) && COPIES(window, at - best.more, at, distance) && REPLACES(list, all, best, place, literal))
		keeps(freed >= 0 && freed <= (int) now.count * (255 + LENGTH_COST) && now.between <= now.count * MOST_BETWEEN)
		lessens(JOINED - now.count)
	) {
		const Sequence s = list[all - now.count - 1];
		only_proof(this_joins(list, all, all - now.count - 1, place - run, literal - run);)
		const Joined next = one_more(now, s, window, from, oldest, at, distance);
		if (next.count == now.count || next.between > room)
			break;
		now = next;
		freed += distances[s.distance / 2 % 16] + LENGTH_COST;
		const int saved = freed + LITERAL_COST * (int) now.between - ((int) pieces(length + now.more) - (int) alone) * again;
		if (saved > most) {
			most = saved;
			best = now;
		}
	}
	return best;
}

/* The distance of a match in the list */
INLINE size_t
distance_of(Sequence s)
PROMISE(
	needs(SEQUENCE_MARKED(s))
	writes()
	gives(returned >= 1 && returned <= HISTORY && returned == DISTANCE_OF(s))
)
{
	const unsigned more = s.distance < 4 ? 0 : s.distance / 2 - 1;
	return more ? ((2 + (s.distance & 1)) << more) + (s.more >> (32 - more)) + 1 : (size_t) s.distance + 1;
}

/* The lowest bits of a distance's other bits are free. They keep how many bytes a match took, until the block ends. */
enum { TAKEN = 255 };

#ifdef CBMC
/* A fact for a proof: this one is right as well.
 * Proof: choose */
INLINE void
this_right(const Sequence *list, size_t n, size_t i)
PROMISE(
	needs(object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && i < n && n <= SEQUENCES + MORE_SEQUENCES && SEQUENCES_MARKED(list, n))
	needs(choose(any_sequence, i))
	writes()
	gives(SEQUENCE_MARKED(list[i]))
)
{
	(void) list, (void) n, (void) i;
}
#endif

/* How many bytes this match, which begins at `start`, should take from the one before it. That ends there if there are no
 * literals between them, and has this `length`. Proof: any-loads */
INLINE size_t
bytes_to_move(size_t length, Sequence s, const uint8_t *by_length, const uint8_t *window, size_t oldest, size_t start)
PROMISE(
	needs(SEQUENCE_MARKED(s) && length <= LONGEST - SHORTEST)
	needs(object(by_length, VECTOR + LITERALS + VECTOR) && object(window, WINDOW + BEHIND) && oldest <= WINDOW && start <= WINDOW)
	writes()
	gives(returned <= length && returned <= LONGEST - SHORTEST - (size_t) s.length && (!returned || oldest + returned <= start))
	gives(!returned || (s.literals == 0 && oldest + DISTANCE_OF(s) + returned <= start && COPIES(window, start - returned, start, DISTANCE_OF(s))))
)
{
	if (s.literals || !length || s.length == LONGEST - SHORTEST)
		return 0;
	const size_t distance = distance_of(s);
	if (start <= oldest + distance || any_at(&window[start - 1]) != any_at(&window[start - 1 - distance]))
		return 0;
	return bytes_to_take(by_length, length, s.length, window, oldest, start, distance);
}

/* Match number i takes so many bytes from the end of the one before it, and gets a mark. Proof: z3 */
INLINE void
move_bytes(Sequence *list, size_t count, size_t i, size_t taken LISTED(const uint8_t *literals, size_t end, size_t end_literal))
PROMISE(
	needs(object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && object(literals, LITERAL_ROOM + VECTOR) && count <= SEQUENCES + MORE_SEQUENCES && i >= 1 && i < count)
	needs(SEQUENCES_MARKED(list, count) && taken >= 1 && taken <= list[i - 1].length && taken <= LONGEST - SHORTEST - (size_t) list[i].length)
	needs(end <= LAST_PLACE && end_literal <= LITERAL_ROOM && LISTED_RIGHT(list, literals, count, end, end_literal))
	needs(MARK(list[i]) == 0 && MARK(list[i - 1]) == 0 && list[i].literals == 0 && list[i].place >= taken && REPEATS(list[i].place - taken, list[i].place, DISTANCE_OF(list[i])))
	writes(whole(list))
	gives(SEQUENCES_MARKED(list, count) && whichever(any_sequence, count, list[any_sequence].distance == before(list[any_sequence].distance)))
	gives(LISTED_RIGHT(list, literals, count, end, end_literal))
	gives(whichever(any_sequence, count, (size_t) any_sequence == i || MARK(list[any_sequence]) == (before(list[any_sequence].more) & 255)))
	gives(list[0].place == before(list[0].place) && list[0].literal == before(list[0].literal))
	gives(list[i - 1].place == before(list[i - 1].place) && list[i].place == before(list[i].place) - taken)
)
{
	(void) count;
	list[i - 1].length -= taken;
	list[i].length += taken;
	list[i].more |= taken;
	only_proof(list[i].place -= taken;)
}

#ifdef CBMC
/* The same for where it is, and it has no mark.
 * Proof: choose */
INLINE void
this_one(const Sequence *list, size_t n, size_t i, size_t first, size_t end, size_t end_literal)
PROMISE(
	needs(object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && i < n && i >= first && n <= SEQUENCES + MORE_SEQUENCES)
	needs(TILED(list, n, end, end_literal) && NO_MARKS(list, first, i + 1) && choose(any_sequence, i))
	writes()
	gives(HAS_PLACE(list[i]) && MARK(list[i]) == 0 && COPY_END(list[i]) == NEXT_PLACE(list, i, n, end))
)
{
	(void) list, (void) n, (void) i, (void) first, (void) end, (void) end_literal;
}

/* The literals of all sequences before this one are before its own.
 * Proof: choose */
INLINE void
come_before(const Sequence *list, size_t n, size_t i)
PROMISE(
	needs(object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && i < n && n <= SEQUENCES + MORE_SEQUENCES)
	needs(whichever(any_later, n, IN_ORDER_UP_TO(list, any_later, list[any_later].literal)) && choose(any_later, i))
	writes()
	gives(IN_ORDER_UP_TO(list, i, list[i].literal))
)
{
	(void) list, (void) n, (void) i;
}
#endif

/* Look at the matches from number `first` on again, from the last one to the first. `end` is the place behind the `literals`
 * that follow the last one. */
static void
move_from(Sequence *list, size_t first, size_t count, const uint8_t *by_length, const uint8_t *window, size_t oldest, size_t end, size_t literals
	LISTED(const uint8_t *texts, size_t base, size_t filled, size_t end_literal))
PROMISE(
	needs(object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && count <= SEQUENCES + MORE_SEQUENCES && SEQUENCES_MARKED(list, count))
	needs(object(by_length, VECTOR + LITERALS + VECTOR) && object(window, WINDOW + BEHIND) && first <= count && end <= WINDOW && oldest <= end)
	needs(literals <= LITERAL_ROOM && literals <= base + end && object(texts, LITERAL_ROOM + VECTOR))
	needs(filled <= WINDOW && end <= filled && end_literal <= LITERAL_ROOM && WINDOW_IS(window, base, oldest, filled))
	needs(LISTED_RIGHT(list, texts, count, base + end - literals, end_literal) && NO_MARKS(list, first, count))
	writes(whole(list))
	gives(SEQUENCES_MARKED(list, count) && whichever(any_sequence, count, list[any_sequence].distance == before(list[any_sequence].distance)))
	gives(LISTED_RIGHT(list, texts, count, base + end - literals, end_literal))
	gives(count == 0 || (list[0].place == before(list[0].place) && list[0].literal == before(list[0].literal)))
)
{
	only_proof(const size_t entered_end = base + end - literals;)
	for (size_t i = count; i > first + 1; i--)
	LOOP(
		writes(i, end, literals, whole(list))
		keeps(i <= count && end <= WINDOW && end <= entered(end) && literals <= LITERAL_ROOM && literals <= base + end && SEQUENCES_MARKED(list, count))
		keeps(whichever(any_sequence, count, list[any_sequence].distance == entered(list[any_sequence].distance)))
		keeps(LISTED_RIGHT(list, texts, count, entered_end, end_literal) && NO_MARKS(list, first, i))
		keeps(i == 0 || base + end - literals == (i < count ? list[i].place : entered_end))
		keeps(count == 0 || (list[0].place == entered(list[0].place) && list[0].literal == entered(list[0].literal)))
		lessens(i)
	) {
		const Sequence s = list[i - 1];
		const size_t length = SHORTEST + s.length, last = list[i - 2].length;
		if (end < oldest + length + literals)
			return;
		end -= literals + length;
		only_proof(
			this_right(list, count, i - 1);
			this_one(list, count, i - 1, first, entered_end, end_literal);
			this_one(list, count, i - 2, first, entered_end, end_literal);
		)
		const size_t taken = bytes_to_move(last, s, by_length, window, oldest, end);
		if (taken) {
			only_proof(repeats_there(window, base, oldest, filled, end - taken, end, DISTANCE_OF(s));)
			move_bytes(list, count, i - 1, taken LISTED(texts, entered_end, end_literal));
			end -= taken;
		}
		literals = s.literals;
	}
}

/* Do that with all new matches. */
static void
move_ends(Deflater *d)
PROMISE(
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND) && OPEN_BLOCK(&d->block) && d->at <= WINDOW && d->oldest <= WINDOW)
	needs(d->at <= d->filled && d->filled <= WINDOW && d->at >= d->oldest && BLOCK_STANDS(d))
	needs(NO_MARKS(d->block.list, d->block.listed, d->block.count))
	writes(whole(d->block.list))
	gives(BLOCK_STANDS(d))
	gives(SEQUENCES_MARKED(d->block.list, d->block.count) && whichever(any_sequence, d->block.count,
		d->block.list[any_sequence].distance == before(d->block.list[any_sequence].distance)))
)
{
	const Block *const b = &d->block;
	move_from(b->list, b->listed, b->count, d->costs.by_length, d->window, d->oldest, d->at, b->run LISTED(b->literals, d->base, d->filled, b->literal_count - b->run));
}

/* The marks in a list, all together */
INLINE unsigned
marks_of(const Sequence *list, size_t count)
PROMISE(
	needs(object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && count <= SEQUENCES + MORE_SEQUENCES)
	writes()
	gives(returned || NO_MARKS(list, 0, count))
)
{
	unsigned any = 0;
	for (size_t i = 0; i < count; i++)
	LOOP(writes(i, any) keeps(i <= count && whichever(any_sequence, i, !(list[any_sequence].more & TAKEN & ~any))) lessens(count - i))
		any |= list[i].more & TAKEN;
	return any;
}

#ifdef CBMC
/* A fact for a proof: the bytes that this match took are its first ones.
 * Proof: choose */
INLINE void
mark_fits(const Sequence *list, size_t n, size_t i, int back, size_t end, size_t end_literal)
PROMISE(
	needs(object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && i < n && n <= SEQUENCES + MORE_SEQUENCES)
	needs(TILED(list, n, end, end_literal) && ENDS_RIGHT(list, n, back) && choose(any_sequence, i))
	writes()
	gives(HAS_PLACE(list[i]) && MARK(list[i]) <= list[i].length && (MARK(list[i]) == 0 || list[i].literals == 0))
)
{
	(void) list, (void) n, (void) i, (void) back, (void) end, (void) end_literal;
}
#endif

/* Match number i has no mark any more. With `back`, it also returns the bytes to the one before it. Proof: z3 */
INLINE void
drop_mark(Sequence *list, size_t count, size_t i, int back LISTED(const uint8_t *literals, size_t end, size_t end_literal))
PROMISE(
	needs(object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && object(literals, LITERAL_ROOM + VECTOR) && count <= SEQUENCES + MORE_SEQUENCES && i >= 1 && i < count)
	needs(SEQUENCES_MARKED(list, count) && end <= LAST_PLACE && end_literal <= LITERAL_ROOM && ALL_LISTED(list, literals, count, end, end_literal) && ENDS_RIGHT(list, count, back))
	needs(NO_MARKS(list, 0, i) && NEXT_UNMARKED(list, 0, i))
	writes(whole(list))
	gives(SEQUENCES_MARKED(list, count) && whichever(any_sequence, count, list[any_sequence].distance == before(list[any_sequence].distance)))
	gives(ALL_LISTED(list, literals, count, end, end_literal) && ENDS_RIGHT(list, count, back) && NO_MARKS(list, 0, i + 1) && NEXT_UNMARKED(list, 0, i + 1))
	gives(list[0].place == before(list[0].place) && list[0].literal == before(list[0].literal))
)
{
	(void) count;
	only_proof(mark_fits(list, count, i, back, end, end_literal);)
	const unsigned taken = list[i].more & TAKEN;
	if (back) {
		list[i - 1].length += taken;
		list[i].length -= taken;
		only_proof(list[i].place += taken;)
	}
	list[i].more &= ~TAKEN;
}

/* The same for all of them, from the first one to the last. The first one never takes bytes. Proof: z3 */
INLINE void
drop_marks(Sequence *list, size_t count, int back LISTED(const uint8_t *literals, size_t end, size_t end_literal))
PROMISE(
	needs(object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && object(literals, LITERAL_ROOM + VECTOR) && count <= SEQUENCES + MORE_SEQUENCES)
	needs(SEQUENCES_MARKED(list, count) && end <= LAST_PLACE && end_literal <= LITERAL_ROOM && LISTED_RIGHT(list, literals, count, end, end_literal))
	writes(whole(list))
	gives(SEQUENCES_RIGHT(list, count) && whichever(any_sequence, count, list[any_sequence].distance == before(list[any_sequence].distance)))
	gives(LISTED_RIGHT(list, literals, count, end, end_literal) && NO_MARKS(list, 0, count))
	gives(count == 0 || (list[0].place == before(list[0].place) && list[0].literal == before(list[0].literal)))
)
{
	for (size_t i = 1; i < count; i++)
	LOOP(
		writes(i, whole(list))
		keeps(i >= 1 && (i <= count || count == 0) && SEQUENCES_MARKED(list, count) && NO_MARKS(list, 0, i < count ? i : count) && NEXT_UNMARKED(list, 0, i < count ? i : count))
		keeps(whichever(any_sequence, count, list[any_sequence].distance == entered(list[any_sequence].distance)))
		keeps(ALL_LISTED(list, literals, count, end, end_literal) && ENDS_RIGHT(list, count, back))
		keeps(count == 0 || (list[0].place == entered(list[0].place) && list[0].literal == entered(list[0].literal)))
		lessens(i < count ? count - i : 0)
	)
		drop_mark(list, count, i, back LISTED(literals, end, end_literal));
}

/* The prices were those of the matches before. If the moves didn't help in the end, take them back. Proof: z3 */
static void
check_ends(Block *b LISTED(size_t start, size_t end))
PROMISE(
	needs(object(b, sizeof(Block)) && COUNTED_OPEN(b))
	needs(end <= LAST_PLACE && STANDS_FOR(b->list, b->literals, b->count, b->run, b->literal_count, start, end))
	writes(b->uses, b->sampled, b->counted, b->listed, whole(b->list))
	gives(SEQUENCES_RIGHT(b->list, b->count) && USES_KNOWN(b, b->listed) && b->counted <= b->literal_count && b->listed <= b->count)
	gives(STANDS_FOR(b->list, b->literals, b->count, b->run, b->literal_count, start, end) && NO_MARKS(b->list, 0, b->count))
)
{
	uint32_t now[LITERALS] = { 0 }, before[LITERALS] = { 0 };
	if (!marks_of(b->list, b->count))
		return;
	count_uses(b);
	for (size_t i = 0; i < b->count; i++) LOOP(writes(i, whole(now), whole(before)) keeps(i <= b->count) lessens(b->count - i)) {
		const unsigned next = i + 1 < b->count ? b->list[i + 1].more & TAKEN : 0;
		now[b->list[i].length]++;
		before[(uint8_t) (b->list[i].length - (b->list[i].more & TAKEN) + next)]++;
	}
	const int back = symbols_size(b->uses.literals, before) <= symbols_size(b->uses.literals, now);
	drop_marks(b->list, b->count, back LISTED(b->literals, end - b->run, b->literal_count - b->run));
	if (back)
		memcpy(b->uses.lengths, before, sizeof(before));
}

/* Add a match behind the literals, which can replace the last matches. Proof: z3 */
INLINE size_t
put_match(Sequence *list, size_t count, Joined j, size_t length, size_t distance
	LISTED(const uint8_t *literals, size_t run, size_t place, size_t literal, size_t start))
PROMISE(
	needs(object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && object(literals, LITERAL_ROOM + VECTOR) && count <= SEQUENCES + 4)
	needs(j.count <= count && j.more <= WINDOW && length >= SHORTEST && length <= DEFLATE_ROOM && distance >= 1 && distance <= HISTORY)
	needs(place <= LAST_PLACE - 2 * WINDOW && literal <= LITERAL_ROOM && run <= literal && run <= place)
	needs(j.count ? j.between <= literal && j.literals <= literal - j.between && j.more <= place && j.literals <= place - j.more : j.literals == run && j.between == 0 && j.more == 0)
	needs(length + j.more <= DEFLATE_ROOM && REPLACES(list, count, j, place, literal) && REPEATS(place - j.more, place + length, distance))
	needs(LISTED_RIGHT(list, literals, count, place - run, literal - run) && (j.count || LITERALS_ARE(literals, literal - run, run, place - run)))
	needs((count ? list[0].place : place - run) == start && (count ? list[0].literal : literal - run) == 0)
	needs(NO_MARKS(list, count - j.count, count))
	writes(whole(list))
	gives(returned > count - j.count && returned <= count - j.count + 130)
	gives(LISTED_RIGHT(list, literals, returned, place + length, literal - j.between) && list[0].place == start && list[0].literal == 0)
	gives(DISTANCE_OF(list[returned - 1]) == distance)
	gives(NEW_RIGHT(list, count - j.count, returned) && DISTANCES_STAY(list, count - j.count, before))
	gives(length + j.more > 2 * LONGEST || returned <= count - j.count + 3)
)
{
	only_proof(
		if (j.count) {
			come_before(list, count, count - j.count);
			this_one(list, count, count - j.count, count - j.count, place - run, literal - run);
		}
	)
	return add_match(list, count - j.count, j.literals, length + j.more, distance LISTED(place - j.more - j.literals, literal - j.between - j.literals));
}

/* What stays the same during a search */
typedef struct {
	const uint8_t *window;
	uint8_t *literals;
	Sequence *list;
	size_t filled, row;
	/* Everything from here on is new: not counted yet, so it can still be joined. */
	size_t from, count, literal_count;
	size_t oldest;
	const uint8_t *distances;      /* their costs */
	only_proof(size_t base, start;)
} Search;

INLINE Search
search_in(const Deflater *d)
{
	return (Search) { d->window, d->block.literals, d->block.list, d->filled, d->row, d->at, d->block.count, d->block.literal_count, d->oldest, d->costs.distances LISTED(d->base, d->start) };
}

/* How far the results of a search are */
typedef struct {
	size_t count, literals;        /* in the block */
	size_t run;                    /* literals since the last match */
	size_t done;                   /* The window up to here is in the results. */
	size_t line;                   /* where the row starts in which that is */
	unsigned spare;                /* The last match could have so many more bytes. */
} Results;

/* In promises: up to `end`, everything could still become literals. */
#define RESULTS(r, end) ((r).count <= SEQUENCES + MORE_SEQUENCES && (r).run <= (r).literals && (r).line <= (r).done && (r).done <= (end) && \
	(r).literals <= LITERAL_ROOM - ((end) - (r).done) && (r).spare <= 3 && ((r).spare == 0 || (r).count > 0))

/* and they stand for everything up to there. The last match can have the spare bytes. */
#define RESULTS_STAND(r, d, list) RESULTS_FOR(r, list, (d).literals, (d).start, (d).base, (d).filled)
#define RESULTS_FOR(r, list, texts, start, base, filled) (STANDS_FOR(list, texts, (r).count, (r).run, (r).literals, start, (base) + (r).done) && \
	((r).spare == 0 || ((r).run == 0 && (r).done + (r).spare <= (filled) && \
	REPEATS((base) + (r).done, (base) + (r).done + (r).spare, DISTANCE_OF((list)[(r).count - 1])))))

INLINE Results
results_of(const Deflater *d)
{
	return (Results) { d->block.count, d->block.literal_count, d->block.run, d->at, d->row_at, 0 };
}

#define LIST_MEMORY(d) (object((d)->literals, LITERAL_ROOM + VECTOR) && object((d)->list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)))
/* The sequences from number `from` on are right, and those before are the same ones. */
#define MORE_FOUND(r, d) (NEW_RIGHT((d)->list, (d)->count, (r)->count) && DISTANCES_STAY((d)->list, (d)->count, before))

/* Give the last match what it could have as well, if all of that is there. Proof: z3 */
INLINE void
use_spare(Results *r, Sequence *list, size_t until LISTED(const Search *d))
PROMISE(
	needs(object(r, sizeof(Results)) && object(d, sizeof(Search)) && object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && object(d->literals, LITERAL_ROOM + VECTOR))
	needs(d->filled <= WINDOW && RESULTS(*r, d->filled) && d->filled - r->done <= DEFLATE_ROOM && d->base + r->done <= LAST_PLACE - 2 * WINDOW)
	needs(d->count <= r->count && RESULTS_STAND(*r, *d, list) && NEW_RIGHT(list, d->count, r->count) && (r->spare == 0 || r->count > d->count))
	writes(r->done, r->spare, whole(list))
	gives(RESULTS(*r, d->filled) && r->spare == 0 && r->done >= before(r->done) && (r->done == before(r->done) || r->done <= until))
	gives(RESULTS_STAND(*r, *d, list) && NEW_RIGHT(list, d->count, r->count) && DISTANCES_STAY(list, d->count, before))
)
{
	if (r->spare && r->done + r->spare <= until && list[r->count - 1].length + r->spare <= LONGEST - SHORTEST) {
		list[r->count - 1].length += r->spare;
		r->done += r->spare;
	}
	r->spare = 0;
}

/* Add this match, without the start of a pixel at its end if there should only be `whole`
 * pixels. Returns 0 if it is too short then. With `joins`, it can replace matches before it. */
INLINE int
add_pixels(Results *r, const Search *d, size_t at, size_t length, size_t distance, const int unit, const int whole, const int joins)
PROMISE(
	needs(object(r, sizeof(Results)) && object(d, sizeof(Search)) && object(d->window, WINDOW + BEHIND))
	needs(object(d->literals, LITERAL_ROOM + VECTOR) && object(d->list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)))
	needs(d->filled <= WINDOW && d->row >= 1 && d->row <= DEFLATE_ROOM && unit >= 1 && unit <= 4)
	needs(RESULTS(*r, d->filled) && r->count <= SEQUENCES && at >= r->done && at <= d->filled && length <= d->filled - at)
	needs(d->filled - r->done <= DEFLATE_ROOM && distance >= 1 && distance <= HISTORY && NEW_RIGHT(d->list, d->count, r->count))
	needs(object(d->distances, 16) && d->oldest >= VECTOR && d->oldest <= BEGIN && d->from >= d->oldest && d->from <= r->done && d->filled - d->from <= DEFLATE_ROOM)
	needs(d->count <= r->count && d->literal_count <= r->literals)
	needs(WINDOW_IS(d->window, d->base, d->oldest, d->filled) && r->done >= d->oldest)
	needs(at >= d->oldest + distance)
	needs(COPIES(d->window, at, at + length, distance))
	needs(RESULTS_STAND(*r, *d, d->list) && (r->spare == 0 || r->count > d->count))
	writes(*r, whole(d->literals), whole(d->list))
	gives(RESULTS_STAND(*r, *d, d->list) && (r->spare == 0 || r->count > d->count))
	gives(NEW_RIGHT(d->list, d->count, r->count) && DISTANCES_STAY(d->list, d->count, before))
	gives(RESULTS(*r, d->filled) && r->count >= d->count && r->literals >= d->literal_count)
	gives(returned ? r->done >= at + SHORTEST && r->done <= at + length : r->done == before(r->done) && r->count == before(r->count))
)
{
	const size_t stop = at + length;
	size_t line = r->line;
	while (stop >= line + d->row)
	LOOP(writes(line) keeps(line <= stop) lessens(stop - line))
		line += d->row;
	const unsigned rest = whole && stop > line ? (stop - line - 1) % unit : 0;
	if (length < rest + SHORTEST)
		return 0;
	use_spare(r, d->list, at LISTED(d));
	const size_t n = at - r->done, run = r->run + n;
	only_proof(const size_t place = d->base + at, literal = r->literals + n;)
	/* The last byte in front tells most often that there is nothing to join. */
	const int maybe = joins && distance < at && d->window[at - 1] == d->window[at - 1 - distance];
	const Joined j = maybe ? joined(d->list, r->count, r->count - d->count, run, r->literals + n - d->literal_count, d->window, d->from, d->oldest,
		at, distance, length - rest, d->distances LISTED(place, literal)) : (Joined) { .literals = run };
	if (!j.count)
		take_literals(d->literals, r->literals, d->window, r->done, n LISTED(r->run, d->base, d->oldest, d->filled));
	only_proof(repeats_there(d->window, d->base, d->oldest, d->filled, at - j.more, stop - rest, distance);)
	r->count = put_match(d->list, r->count, j, length - rest, distance LISTED(d->literals, run, place, literal, d->start));
	only_proof(repeats_there(d->window, d->base, d->oldest, d->filled, stop - rest, stop, distance);)
	r->literals += n - j.between;
	r->run = 0;
	r->done = stop - rest;
	r->line = line;
	r->spare = rest;
	return 1;
}

/* In promises */
#define IS_MATCH(m, other) ((m).length == (other).length && (m).distance == (other).distance)
#define MATCH_AT(m, at, oldest) ((m).length <= WINDOW && (m).distance >= 1 && (m).distance <= HISTORY && (m).distance <= (at) - (oldest))

/* Add the best match at this place, up to `end`. With `back`, it can begin earlier, where the bytes are the same as well. */
INLINE int
add_longest(Results *r, const Search *d, size_t at, Match best, size_t end, const int unit, const int back, const int whole, const int joins)
PROMISE(
	needs(object(r, sizeof(Results)) && object(d, sizeof(Search)) && object(d->window, WINDOW + BEHIND))
	needs(object(d->literals, LITERAL_ROOM + VECTOR) && object(d->list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)))
	needs(d->filled <= WINDOW && d->row >= 1 && d->row <= DEFLATE_ROOM && unit >= 1 && unit <= 4)
	needs(RESULTS(*r, d->filled) && r->count <= SEQUENCES && at >= r->done && at <= end && end <= d->filled)
	needs(d->filled - r->done <= DEFLATE_ROOM && NEW_RIGHT(d->list, d->count, r->count))
	needs(object(d->distances, 16) && d->oldest >= VECTOR && d->oldest <= BEGIN && d->from >= d->oldest && d->from <= r->done && d->filled - d->from <= DEFLATE_ROOM)
	needs(d->count <= r->count && d->literal_count <= r->literals)
	needs(WINDOW_IS(d->window, d->base, d->oldest, d->filled))
	needs(MATCH_AT(best, at, d->oldest) && COPIES(d->window, at, at + best.length, best.distance))
	needs(RESULTS_STAND(*r, *d, d->list) && (r->spare == 0 || r->count > d->count))
	writes(*r, whole(d->literals), whole(d->list))
	gives(RESULTS_STAND(*r, *d, d->list) && (r->spare == 0 || r->count > d->count))
	gives(NEW_RIGHT(d->list, d->count, r->count) && DISTANCES_STAY(d->list, d->count, before))
	gives(RESULTS(*r, d->filled) && r->count >= d->count && r->literals >= d->literal_count)
	gives(returned ? r->done >= before(r->done) + SHORTEST && r->done <= end : r->done == before(r->done) && r->count == before(r->count))
)
{
	size_t earlier = 0;
	if (back) {
		earlier = same_before(d->window, at, best.distance);
		earlier = earlier < at - r->done ? earlier : at - r->done;
		earlier = earlier < at - best.distance - d->oldest ? earlier : at - best.distance - d->oldest;
	}
	const size_t length = limited(d->window + at, best.length < end - at ? best.length : end - at, best.distance, unit);
	return add_pixels(r, d, at - earlier, length + earlier, best.distance, unit, whole, joins);
}

INLINE void
end_results(Results *r, Deflater *d, size_t at)
PROMISE(
	needs(object(r, sizeof(Results)) && object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND))
	needs(object(d->block.literals, LITERAL_ROOM + VECTOR) && object(d->block.list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)))
	needs(d->filled <= WINDOW && RESULTS(*r, d->filled) && d->filled - r->done <= DEFLATE_ROOM && at >= r->done && at <= d->filled && d->row >= 1 && d->row <= DEFLATE_ROOM)
	needs(d->block.count <= r->count && r->done >= d->oldest && NEW_RIGHT(d->block.list, d->block.count, r->count) && (r->spare == 0 || r->count > d->block.count))
	needs(WINDOW_IS(d->window, d->base, d->oldest, d->filled))
	needs(RESULTS_FOR(*r, d->block.list, d->block.literals, d->start, d->base, d->filled))
	writes(*r, d->at, d->row_at, NEW_RESULTS(d))
	gives(d->at == at && d->row_at <= at && at - d->row_at < d->row && d->block.count == before(r->count))
	gives(d->block.run <= d->block.literal_count && d->block.literal_count >= before(r->literals) && d->block.literal_count <= LITERAL_ROOM - (d->filled - at))
	gives(NEW_RIGHT(d->block.list, before(d->block.count), d->block.count) && DISTANCES_STAY(d->block.list, before(d->block.count), before))
	gives(BLOCK_STANDS(d))
)
{
	Block *const b = &d->block;
	only_proof(const Search all = search_in(d);)
	use_spare(r, b->list, at LISTED(&all));
	const size_t n = at - r->done;
	take_literals(b->literals, r->literals, d->window, r->done, n LISTED(r->run, d->base, d->oldest, d->filled));
	b->literal_count = r->literals + n;
	b->run = r->run + n;
	b->count = r->count;
	size_t line = r->line;
	while (at >= line + d->row)
	LOOP(writes(line) keeps(line <= at) lessens(at - line))
		line += d->row;
	d->at = at;
	d->row_at = line;
}

/* ---- Thorough search ---- */

/* Where the next pixels are in the tables. If a pixel has three bytes, two of
 * them are 6, and four of them are 12. */
typedef struct {
	uint32_t one, four, series, hash;
} Slots;

#define SLOTS_RIGHT(s) ((s).one < 1 << ONE_BITS && (s).four < 1 << LONG_BITS && (s).series < 1 << SERIES_BITS && (s).hash <= 0xffff)
INLINE Slots
slots_of(const uint8_t *p, vec here, int unit)
PROMISE(needs(object(p, VECTOR)) writes() gives(SLOTS_RIGHT(returned)))
{
	const uint64_t mix = 0x9e3779b97f4a7c15;
	const int rgb = unit == 3;
	const uint64_t start = load64(p), rest = load64(p + (rgb ? 4 : 8)), four = (start * mix ^ rest) * mix;
	/* Tiny differences repeat so often that only a longer series says much. */
	const vec large = wasm_v128_and(wasm_u8x16_sub_sat(wasm_i8x16_abs(here), SPLAT8(1)), rgb ? wasm_i64x2_const(0xffffffffffff, 0) : wasm_i64x2_const(-1, 0));
	const uint64_t series = wasm_v128_any_true(large) ? (start << (rgb ? 16 : 0)) * mix : four ^ 0x5555;
	return (Slots) { (start << (rgb ? 40 : 32)) * mix >> (64 - ONE_BITS), four >> (64 - LONG_BITS),
		series >> (64 - SERIES_BITS), series >> (48 - SERIES_BITS) & 0xffff };
}

/* Remember that these pixels are here. */
INLINE void
remember_place(Tables *t, const Slots *s, size_t at)
PROMISE(
	needs(object(t, sizeof(Tables)) && object(s, sizeof(Slots)) && SLOTS_RIGHT(*s))
	writes(whole(t))
)
{
	uint16_t *const hashes = t->hashes[s->series], *const places = t->places[s->series];
	t->one[s->one] = t->four[s->four] = at;
#define PUT_FIRST(x, all) wasm_i8x16_shuffle(wasm_i16x8_splat(x), all, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29)
	wasm_v128_store(hashes, PUT_FIRST(s->hash, wasm_v128_load(hashes)));
	wasm_v128_store(places, PUT_FIRST(at, wasm_v128_load(places)));
#undef PUT_FIRST
}

/* The best match in the tables, if one of them saves more than `best`. Proof: any-loads */
INLINE Match
best_known(Match best, const Tables *t, const uint8_t *window, size_t oldest, const Slots *s, size_t at, vec here, size_t most,
	const uint8_t *gains, const uint8_t *distances)
PROMISE(
	needs(object(window, WINDOW + BEHIND) && object(t, sizeof(Tables)) && object(distances, 16))
	needs(oldest >= VECTOR && at >= oldest && at <= WINDOW && most <= WINDOW - at && object(s, sizeof(Slots)) && SLOTS_RIGHT(*s) && object(gains, VECTOR))
	needs(best.length <= WINDOW && best.distance >= 1 && best.distance <= at - oldest && best.distance <= HISTORY && HAS_BYTES(here, window, at) && COPIES(window, at, at + best.length, best.distance))
	writes()
	gives(returned.length <= WINDOW && returned.distance >= 1 && returned.distance <= HISTORY && returned.distance <= at - oldest && COPIES(window, at, at + returned.length, returned.distance))
)
{
	const size_t reach = at - oldest < HISTORY ? at - oldest : HISTORY;
	size_t distance = (at - t->one[s->one]) & 0xffff;
	if (distance - 1 < reach)
		best = better_match(best, window, at, here, distance, most, gains, distances);
	uint32_t hits = wasm_i8x16_bitmask(wasm_i16x8_eq(wasm_v128_load(t->hashes[s->series]), wasm_i16x8_splat(s->hash))) & t->compared;
	for (; hits; hits &= hits - 1)
	LOOP(
		writes(hits, distance, best)
		keeps(hits <= 0xffff && best.length <= WINDOW && best.distance >= 1 && best.distance <= HISTORY && best.distance <= at - oldest && COPIES(window, at, at + best.length, best.distance))
		lessens(hits)
	) {
		distance = (at - t->places[s->series][__builtin_ctz(hits) / 2]) & 0xffff;
		if (distance - 1 < reach)
			best = better_match(best, window, at, here, distance, most, gains, distances);
	}
	distance = (at - t->four[s->four]) & 0xffff;
	if (best.length < VECTOR && distance - 1 < reach)
		best = better_match(best, window, at, here, distance, most, gains, distances);
	return best;
}

/* This gain means that a match goes on for a whole vector with the pixel before or above, and
 * nobody looked any further. */
enum {
	ALONG = 1 << 20,
	/* For match_beyond(): bytes, and halves of a bit */
	LONGER = 6, DEARER = 8,
};

/* The match with this distance, if it goes further than the best one so far. Proof: any-loads */
INLINE Match
further(Match best, const uint8_t *window, size_t at, size_t distance, size_t reach, size_t most)
PROMISE(
	needs(object(window, WINDOW + BEHIND) && at <= WINDOW && most <= WINDOW - at && reach <= HISTORY && reach <= at)
	needs(best.length < most && best.distance >= 1 && best.distance <= reach)
	writes()
	gives(returned.distance >= 1 && returned.distance <= reach && returned.length >= best.length && returned.length <= most)
	gives(IS_MATCH(returned, best) || COPIES(window, at, at + returned.length, returned.distance))
)
{
	const uint8_t *const p = window + at;
	if (distance - 1 >= reach || p[best.length] != *(p - distance + best.length))
		return best;
	const size_t length = extend_match(window, at, distance, 0, most);
	return length > best.length ? (Match) { length, distance, ALONG } : best;
}

/* With pixels like those before or above, a match often ends where something new comes. If that
 * was there before, with the same pixels in front of it, another match contains both. It has
 * to be longer by some bytes, and the distance may only cost a bit more. Proof: any-loads */
INLINE Match
match_beyond(Match usual, const Tables *t, const uint8_t *window, size_t oldest, size_t at, size_t most, int unit, const uint8_t *distances)
PROMISE(
	needs(object(window, WINDOW + BEHIND) && object(t, sizeof(Tables)) && object(distances, 16))
	needs(oldest >= VECTOR && at >= oldest && at <= WINDOW && most <= WINDOW - at && usual.length < most && most - usual.length >= VECTOR && MATCH_AT(usual, at, oldest))
	writes()
	gives(MATCH_AT(returned, at, oldest))
	gives(IS_MATCH(returned, usual) || (returned.length <= most && COPIES(window, at, at + returned.length, returned.distance)))
)
{
	const size_t end = at + usual.length, reach = at - oldest < HISTORY ? at - oldest : HISTORY;
	const Slots s = slots_of(window + end, wasm_v128_load(window + end), unit);
	Match best = further(usual, window, at, (end - t->four[s.four]) & 0xffff, reach, most);
	if (best.length < most)
		best = further(best, window, at, (end - t->one[s.one]) & 0xffff, reach, most);
	return best.length >= usual.length + LONGER && cost_of(distances, best.distance) <= cost_of(distances, usual.distance) + DEARER ? best : usual;
}

/* The best match at one place. Proof: any-loads */
INLINE Match
look_at(const Deflater *d, Tables *t, size_t at, size_t end, unsigned up, const int unit)
PROMISE(
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND) && object(t, sizeof(Tables)))
	needs(d->oldest >= VECTOR && d->oldest <= BEGIN && at >= BEGIN && at < end && end <= WINDOW)
	needs(up >= 1 && up <= HISTORY && unit >= 1 && unit <= 4 && up <= at - d->oldest && (size_t) unit <= at - d->oldest)
	writes(whole(t))
	gives(MATCH_AT(returned, at, d->oldest) && COPIES(d->window, at, at + returned.length, returned.distance))
)
{
	const uint8_t *const w = d->window, *const p = w + at, *const distances = d->costs.distances;
	const vec here = load_here(w, at);
	const unsigned along = same_here(here, w, at, unit), above = same_here(here, w, at, up);
	const size_t most = end - at;
	if (along == VECTOR || above == VECTOR) {
		const size_t a = along == VECTOR ? extend_match(w, at, unit, VECTOR, most) : along;
		const size_t b = above == VECTOR ? extend_match(w, at, up, VECTOR, most) : above;
		const Match usual = b <= a || a >= LONGEST ? (Match) { a, unit, ALONG } : (Match) { b, up, ALONG };
		return d->patient && usual.length < LONGEST && usual.length + VECTOR <= most ? match_beyond(usual, t, w, d->oldest, at, most, unit, distances) : usual;
	}
	const Slots s = slots_of(p, here, unit);
	Match best = { 0, unit, 0 };
	uint8_t gains[VECTOR];
	wasm_v128_store(gains, gains_of(&d->costs, here));
	if (along)
		best = (Match) { along, unit, gains[along - 1] - cost_of(distances, unit) };
	if (above && gains[above - 1] - cost_of(distances, up) > best.gain)
		best = (Match) { above, up, gains[above - 1] - cost_of(distances, up) };
	best = best_known(best, t, w, d->oldest, &s, at, here, most, gains, distances);
	remember_place(t, &s, at);
	return best;
}

/* A match can end somewhere in a pixel, and the next one start there. That helps most with
 * indices, and with colors whose alpha changes. In RGB it only takes time. */
#define ANYWHERE(unit) ((unit) != 3)
enum { FURTHER = 4, LONG_ENOUGH = 64 };

/* Find what is a copy of something before, up to `end`. */
INLINE void
search(Deflater *d, size_t end, unsigned up, const int unit)
{
	const uint8_t *const w = d->window;
	const size_t row = d->row;
	only_proof(const size_t oldest = d->oldest;)
	Tables *const t = d->tables;
	/* In noise, there is nothing to find anywhere. */
	const int anywhere = ANYWHERE(unit) && d->patient && d->found_some;
	const Search all = search_in(d);
	Results r = results_of(d);
	size_t at = d->at, start = d->row_at;
	while (at < end && r.count < SEQUENCES)
	LOOP(
		writes(at, start, r, whole(d->tables), whole(d->block.literals), whole(d->block.list))
		keeps(RESULTS(r, d->filled) && at >= r.done && at <= WINDOW + 4 && start <= at && r.done >= d->at && r.done <= end)
		keeps(r.count >= d->block.count && r.literals >= d->block.literal_count)
		keeps(at > d->at || (at == d->at && r.done == at && r.count == d->block.count))
		keeps(NEW_RIGHT(d->block.list, d->block.count, r.count) && DISTANCES_STAY(d->block.list, d->block.count, entered))
		keeps(RESULTS_STAND(r, all, d->block.list) && (r.spare == 0 || r.count > d->block.count))
		lessens(2 * WINDOW + 4 - at - r.done)
	) {
		Match best = look_at(d, t, at, end, up, unit);
		if (anywhere && best.gain > 0) {
			/* Is it better to start a bit later? */
			for (int i = FURTHER; i && best.gain < ALONG && best.length < LONG_ENOUGH && at + 1 < end; i--)
			LOOP(
				writes(i, at, best, whole(d->tables))
				keeps(i >= 0 && i <= FURTHER && at >= entered(at) && at < end && best.gain > 0 && MATCH_AT(best, at, oldest) && COPIES(w, at, at + best.length, best.distance))
				lessens(i)
			) {
				const Match next = look_at(d, t, at + 1, end, up, unit);
				if (next.gain <= best.gain || (next.gain == ALONG && next.length <= best.length))
					break;
				at++;
				best = next;
			}
			if (at >= start + row)
				start += row;
		}
		if (best.gain > 0) {
			if (add_longest(&r, &all, at, best, end, unit, best.gain < ALONG || anywhere, !anywhere, d->patient && d->found_some)) {
				const size_t from = at;
				if (r.done > at)
					at = r.done;
				start = r.line;
				for (int i = REMEMBERED; i && best.distance != (size_t) unit; i--)
				LOOP(writes(i, whole(d->tables)) keeps(i >= 0 && i <= REMEMBERED) lessens(i)) {
					const size_t place = at - unit * i;
					if (place > from && place <= at) {
						const Slots s = slots_of(w + place, wasm_v128_load(w + place), unit);
						remember_place(t, &s, place);
					}
				}
				continue;
			}
		}
		/* It is a new pixel, or the filter of a row. */
		at += at == start || anywhere ? 1 : unit;
		if (at >= start + row)
			start += row;
	}
	end_results(&r, d, at < end ? at : end);
}

/* What a search needs, and what it does. It always gets further. */
#define SEARCHED(d) d->at, d->row_at, NEW_RESULTS(d)
#define SEARCH_NEEDS(d, end) \
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && OPEN_BLOCK(&d->block) && PLACED(d)) \
	needs((end) > d->at && (end) <= d->filled && d->filled - d->at <= DEFLATE_ROOM) \
	needs(BLOCK_STANDS(d) && d->at - d->oldest >= (size_t) d->unit)
#define SEARCH_GIVES(d) \
	gives(PLACED(d) && d->at > before(d->at) && BLOCK_STANDS(d)) \
	gives(NEW_RIGHT(d->block.list, before(d->block.count), d->block.count) && DISTANCES_STAY(d->block.list, before(d->block.count), before)) \
	gives(d->block.count <= SEQUENCES + MORE_SEQUENCES && d->block.count >= before(d->block.count) && \
		d->block.literal_count >= before(d->block.literal_count) && d->block.run <= d->block.literal_count)
#define SEARCH(is_right) PROMISE( \
	SEARCH_NEEDS(d, end) \
	needs((is_right) && up >= 1 && up <= HISTORY && up <= d->at - d->oldest && d->block.count < SEQUENCES) \
	writes(SEARCHED(d), whole(d->tables)) \
	SEARCH_GIVES(d) \
)
/* Proof: any-loads */
STEP void search_1(Deflater *d, size_t end, unsigned up) SEARCH(d->unit == 1) { search(d, end, up, 1); }
/* Proof: any-loads */
STEP void search_2(Deflater *d, size_t end, unsigned up) SEARCH(d->unit == 2) { search(d, end, up, 2); }
/* Proof: any-loads */
STEP void search_3(Deflater *d, size_t end, unsigned up) SEARCH(d->unit == 3) { search(d, end, up, 3); }
/* Proof: any-loads */
STEP void search_4(Deflater *d, size_t end, unsigned up) SEARCH(d->unit == 4) { search(d, end, up, 4); }

/* ---- Fast search for photos ---- */

/* What scan() needs for four pixels */
typedef struct {
	vec order;                     /* a pixel in each lane, or four bytes from each place */
	vec small, tiny, a, b, c, slots;
} Pattern;

INLINE Pattern
pattern_for(int unit)
{
	Pattern p;
	p.order = unit == 1 ? KEPT8(0, 1, 2, 3, 1, 2, 3, 4, 2, 3, 4, 5, 3, 4, 5, 6) :
		unit == 2 ? KEPT8(0, 1, 2, 3, 2, 3, 4, 5, 4, 5, 6, 7, 6, 7, 8, 9) : KEPT8(0, 1, 2, -1, 3, 4, 5, -1, 6, 7, 8, -1, 9, 10, 11, -1);
	p.small = SPLAT8(8);
	p.tiny = SPLAT8(2);
	p.a = SPLAT32(0x9e3779b1);
	p.b = SPLAT32(0x85ebca77);
	p.c = SPLAT32(0xc2b2ae3d);
	p.slots = SPLAT32(((1 << MARK_BITS) - 1) << 2);
	return p;
}

/* The bytes of up to four results next to each other */
static const uint8_t together[16][16] __attribute__((aligned(16))) = {
#define FOUR(i) 4 * (i), 4 * (i) + 1, 4 * (i) + 2, 4 * (i) + 3
	{ 0 }, { FOUR(0) }, { FOUR(1) }, { FOUR(0), FOUR(1) },
	{ FOUR(2) }, { FOUR(0), FOUR(2) }, { FOUR(1), FOUR(2) }, { FOUR(0), FOUR(1), FOUR(2) },
	{ FOUR(3) }, { FOUR(0), FOUR(3) }, { FOUR(1), FOUR(3) }, { FOUR(0), FOUR(1), FOUR(3) },
	{ FOUR(2), FOUR(3) }, { FOUR(0), FOUR(2), FOUR(3) }, { FOUR(1), FOUR(2), FOUR(3) }, { FOUR(0), FOUR(1), FOUR(2), FOUR(3) },
#undef FOUR
};

/* In promises: no distance in this list is too large. */
anything(any_found);
#define FOUND_RIGHT(found, n) whichever(any_found, n, ((found)[any_found] & 0xffff) <= HISTORY)

#define FOUND_AT(to, i, n) ((n) <= (i) || ((to)[i] & 0xffff) <= HISTORY)

/* Add those of four pixels to the list whose hash is the same, and return how many these are.
 * `away` has the distance of each one, and 0 above it if so.
 * Proof: values */
INLINE unsigned
add_found(uint32_t *to, vec away, vec places)
PROMISE(
	needs(object(to, 16))
	writes(bytes(to, 16))
	gives(returned <= 4 && FOUND_AT(to, 0, returned) && FOUND_AT(to, 1, returned) && FOUND_AT(to, 2, returned) && FOUND_AT(to, 3, returned))
)
{
	/* For CBMC, the bytes and the numbers in a vector that is an argument could differ. */
	only_proof(away = wasm_v128_or(away, away);)
	const uint32_t hits = wasm_i32x4_bitmask(wasm_i32x4_eq(wasm_u16x8_sub_sat(away, wasm_i32x4_splat(HISTORY)), wasm_i32x4_const_splat(0)));
	wasm_v128_store(to, pick(wasm_i16x8_shuffle(away, wasm_i32x4_shl(places, 16), 0, 9, 2, 11, 4, 13, 6, 15), wasm_v128_load(together[hits])));
	return __builtin_popcount(hits);
}

/* Compare each pixel with the last one that has the same hash, and list what could be a match.
 * A pixel with large differences is worth a match alone. Smaller ones need another
 * one, and tiny ones two of them. */
INLINE size_t
scan(Deflater *d, size_t at, size_t stop, const int unit)
{
	const uint8_t *const first = d->window + at, *p = first, *const last = d->window + stop;
	uint8_t *const table = (uint8_t *) d->tables->marks;
	uint32_t *to = d->found;
	const Pattern with = pattern_for(unit);
	const vec zero = wasm_i32x4_const_splat(0);
	const int lane = unit == 3 ? 3 : 4;
	vec next_places = wasm_i32x4_splat(4 * unit);
	IN_ORDER(next_places);
	vec places = wasm_i32x4_add(wasm_i32x4_splat(at), wasm_i32x4_make(0, unit, 2 * unit, 3 * unit));
	for (; p < last; p += 4 * unit, places = wasm_i32x4_add(places, next_places))
	LOOP(
		writes(p, places, to, whole(d->tables), whole(d->found))
		keeps(together(p, first) && moved(p, first) < stop - at + 4 * unit && moved(p, first) % (4 * unit) == 0)
		keeps(together(to, d->found) && moved(to, d->found) % 4 == 0 && moved(to, d->found) * unit <= 4 * moved(p, first))
		keeps(FOUND_RIGHT(d->found, moved(to, d->found) / 4))
		lessens(stop - at + 4 * unit - moved(p, first))
	) {
		remember(p, first);
		remember(to, d->found);
		vec c = wasm_v128_load(p + 2 * lane);
		IN_ORDER(c);
		vec b = wasm_v128_load(p + lane), a = wasm_v128_load(p);
		if (unit != 4) {
			a = pick(a, with.order);
			b = pick(b, with.order);
			c = pick(c, with.order);
		}
		const vec size = wasm_i8x16_abs(a), sizes = wasm_u8x16_max(size, wasm_i8x16_abs(b));
		const vec two = wasm_i32x4_eq(wasm_u8x16_sub_sat(size, with.small), zero);
		const vec three = wasm_i32x4_eq(wasm_u8x16_sub_sat(sizes, with.tiny), zero);
		const vec hash = wasm_i32x4_add(wasm_i32x4_add(wasm_i32x4_mul(a, with.a), wasm_i32x4_mul(wasm_v128_and(b, two), with.b)), wasm_i32x4_mul(wasm_v128_and(c, three), with.c));
		const vec slots = wasm_v128_and(wasm_u32x4_shr(hash, 30 - MARK_BITS), with.slots);
		const vec marks = wasm_i16x8_shuffle(places, wasm_i32x4_shl(hash, MARK_BITS), 0, 9, 2, 11, 4, 13, 6, 15);
		vec old = zero;
#define SWAP(lane, load) do { \
	uint8_t *const q = table + wasm_u32x4_extract_lane(slots, lane); \
	old = load; \
	wasm_v128_store32_lane(q, marks, lane); \
} while (0)
		SWAP(0, wasm_v128_load32_zero(q));
		SWAP(1, wasm_v128_load32_lane(q, old, 1));
		SWAP(2, wasm_v128_load32_lane(q, old, 2));
		SWAP(3, wasm_v128_load32_lane(q, old, 3));
#undef SWAP
		/* The distance below, and 0 above it if the hash is the same */
		to += add_found(to, wasm_i16x8_sub(marks, old), places);
	}
	return to - d->found;
}

#define SCAN PROMISE( \
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && at <= stop && stop <= WINDOW && stop - at < DEFLATE_ROOM) \
	writes(whole(d->tables), whole(d->found)) \
	gives(returned < FOUND && FOUND_RIGHT(d->found, returned)) \
)
STEP size_t scan_1(Deflater *d, size_t at, size_t stop) SCAN { return scan(d, at, stop, 1); }
STEP size_t scan_2(Deflater *d, size_t at, size_t stop) SCAN { return scan(d, at, stop, 2); }
STEP size_t scan_3(Deflater *d, size_t at, size_t stop) SCAN { return scan(d, at, stop, 3); }
STEP size_t scan_4(Deflater *d, size_t at, size_t stop) SCAN { return scan(d, at, stop, 4); }

/* Proof: choose */
INLINE uint32_t
found_at(const uint32_t *found, size_t i, size_t n)
PROMISE(
	needs(object(found, 4 * FOUND) && i < n && n < FOUND && FOUND_RIGHT(found, n) && choose(any_found, i))
	writes()
	gives((returned & 0xffff) <= HISTORY)
)
{
	(void) n;
	return found[i];
}

/* Take the match at this place if it saves something. Proof: any-loads */
INLINE void
try_match(Results *r, const Search *d, const Costs *costs, size_t at, size_t distance, size_t end, const int unit)
PROMISE(
	needs(object(r, sizeof(Results)) && object(d, sizeof(Search)) && object(d->window, WINDOW + BEHIND))
	needs(object(d->literals, LITERAL_ROOM + VECTOR) && object(d->list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)))
	needs(d->filled <= WINDOW && d->row >= 1 && d->row <= DEFLATE_ROOM && unit >= 1 && unit <= 4)
	needs(RESULTS(*r, d->filled) && r->count <= SEQUENCES && at >= r->done && at <= end && end <= d->filled)
	needs(d->filled - r->done <= DEFLATE_ROOM && NEW_RIGHT(d->list, d->count, r->count))
	needs(object(d->distances, 16) && d->oldest >= VECTOR && d->oldest <= BEGIN && d->from >= d->oldest && d->from <= r->done && d->filled - d->from <= DEFLATE_ROOM)
	needs(d->count <= r->count && d->literal_count <= r->literals)
	needs(WINDOW_IS(d->window, d->base, d->oldest, d->filled))
	needs(object(costs, sizeof(Costs)) && distance >= 1 && distance <= HISTORY && distance <= at - d->oldest)
	needs(RESULTS_STAND(*r, *d, d->list) && (r->spare == 0 || r->count > d->count))
	writes(*r, whole(d->literals), whole(d->list))
	gives(RESULTS_STAND(*r, *d, d->list) && (r->spare == 0 || r->count > d->count))
	gives(NEW_RIGHT(d->list, d->count, r->count) && DISTANCES_STAY(d->list, d->count, before))
	gives(RESULTS(*r, d->filled) && r->count >= d->count && r->literals >= d->literal_count)
	gives(r->done >= before(r->done) && r->done <= end)
)
{
	const vec here = load_here(d->window, at);
	uint8_t gains[VECTOR];
	wasm_v128_store(gains, gains_of(costs, here));
	const Match best = better_match((Match) { 0, unit, 0 }, d->window, at, here, distance, end - at, gains, d->distances);
	if (best.length)
		add_longest(r, d, at, best, end, unit, 1, 1, 0);
}

/* Take those of the listed matches which save something. */
INLINE void
choose_matches(Deflater *d, size_t count, size_t stop, size_t end, const int unit)
{
	const size_t start = d->at < d->row_at ? d->row_at : d->at, oldest = d->oldest;
	const Costs costs = d->costs;
	const uint32_t *const found = d->found;
	const Search all = search_in(d);
	Results r = results_of(d);
	for (size_t i = 0; i < count && r.count < SEQUENCES; i++)
	LOOP(
		writes(i, r, whole(d->block.literals), whole(d->block.list))
		keeps(i <= count && RESULTS(r, d->filled) && r.done >= d->at && r.done <= end)
		keeps(r.count >= d->block.count && r.literals >= d->block.literal_count)
		keeps(NEW_RIGHT(d->block.list, d->block.count, r.count) && DISTANCES_STAY(d->block.list, d->block.count, entered))
		keeps(RESULTS_STAND(r, all, d->block.list) && (r.spare == 0 || r.count > d->block.count))
		lessens(count - i)
	) {
		const uint32_t next = found_at(found, i, count);
		const size_t place = start + ((next >> 16) - start & 0xffff), distance = next & 0xffff;
		/* The last pixels of a group can be in the next row. They find themselves there. */
		if (place < r.done || place >= stop || distance - 1 >= place - oldest)
			continue;
		try_match(&r, &all, &costs, place, distance, end, unit);
	}
	end_results(&r, d, r.done > stop ? r.done : stop);
}

#define CHOOSES PROMISE( \
	SEARCH_NEEDS(d, end) \
	needs(stop > d->at && stop <= end && count < FOUND && d->block.count < SEQUENCES && FOUND_RIGHT(d->found, count)) \
	writes(SEARCHED(d)) \
	SEARCH_GIVES(d) \
)
/* Proof: any-loads */
STEP void choose_1(Deflater *d, size_t count, size_t stop, size_t end) CHOOSES { choose_matches(d, count, stop, end, 1); }
/* Proof: any-loads */
STEP void choose_2(Deflater *d, size_t count, size_t stop, size_t end) CHOOSES { choose_matches(d, count, stop, end, 2); }
/* Proof: any-loads */
STEP void choose_3(Deflater *d, size_t count, size_t stop, size_t end) CHOOSES { choose_matches(d, count, stop, end, 3); }
/* Proof: any-loads */
STEP void choose_4(Deflater *d, size_t count, size_t stop, size_t end) CHOOSES { choose_matches(d, count, stop, end, 4); }

/* ---- Interface ---- */

Deflater *
deflate_new(void)
{
	Deflater *const d = calloc(1, planned_constant(sizeof(Deflater), PLAN_DEFLATER));
	if (!d)
		return NULL;
	d->window = malloc(planned_constant(WINDOW + BEHIND, PLAN_DEFLATE_WINDOW));
	d->tables = malloc(planned_constant(sizeof(Tables), PLAN_DEFLATE_TABLES));
	d->found = malloc(planned_constant(4 * FOUND, PLAN_DEFLATE_WINDOW));
	d->block.literals = malloc(planned_constant(LITERAL_ROOM + VECTOR, PLAN_DEFLATE_BLOCK));
	d->block.list = malloc(planned_constant((SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence), PLAN_DEFLATE_BLOCK));
	d->block.bits.packed = malloc(planned_constant(PACKED + SPARE, PLAN_DEFLATE_OUTPUT));
	if (d->window && d->tables && d->found && d->block.literals && d->block.list && d->block.bits.packed)
		return d;
	deflate_free(d);
	return NULL;
}

void
deflate_free(Deflater *d)
{
	if (!d)
		return;
	if (d->paths)
		free_paths(d->paths);
	free(d->paths);
	free(d->window);
	free(d->tables);
	free(d->found);
	free(d->block.literals);
	free(d->block.list);
	free(d->block.bits.packed);
	free(d);
}

void
deflate_start(Deflater *d, size_t row, int unit, uint32_t crc, Output *out)
{
	d->filled = d->at = d->row_at = d->oldest = d->block_at = BEGIN;
	d->row = d->up = row;
	d->unit = unit;
	d->first_end = BEGIN + row;
	d->begun = 0;
	d->copied = d->found_some = 1;
	d->repeated = 0;
	d->adler = 1;
	clear_block(&d->block);
	/* No place is as old as this one. */
	memset(d->tables, 0, sizeof(Tables));
	d->tables->compared = 0x5555;
	d->block.bits.bits = d->block.bits.count = 0;
	d->block.bits.crc = crc;
	d->block.bits.measures = 0;
	d->patient = HURRIED;
	d->quick = d->few = 0;
	d->turn = 1;
	d->thorough = d->started = 0;
	d->priced = SIZE_MAX;
	d->block.bits.measured = d->block.bits.left = 0;
	d->block.bits.to = out;
	/* The kind of compression, and a checksum for it */
	d->block.bits.packed[0] = 0x78;
	d->block.bits.packed[1] = 0x5e;
	d->block.bits.size = 2;
	FINISH_PROOF(
		d->base = 0 - (size_t) BEGIN;
		d->start = 0;
		__CPROVER_assert(d->block.bits.size == 2 && !d->block.bits.count && d->block.bits.packed[0] == 120 &&
			d->block.bits.packed[1] == 94 && d->block.bits.to == out, "the two bytes of the zlib header");
	)
}

/* The bits that the unfinished block takes at least for what was found so far. It can also become
 * one with the bytes as they are. */
static size_t
least_so_far(const Deflater *d)
PROMISE(needs(object(d, sizeof(Deflater)) && OPEN_BLOCK(&d->block) && d->at <= WINDOW && d->block_at <= d->at) writes())
{
	const Block *const b = &d->block;
	uint32_t literals[LITERALS] = { 0 };
	if (b->sampled)
		count_bytes(literals, b->literals, b->literal_count, 1);
	const size_t bits = least_bits(b, b->sampled ? literals : b->uses.literals);
	const size_t stored = d->block_at >= d->oldest ? 8 * (d->at - d->block_at) : b->count ? SIZE_MAX : 8 * b->literal_count;
	return bits < stored ? bits : stored;
}

/* It is certain that the data takes more bits than are left. */
static int
takes_too_much(const Deflater *d)
PROMISE(needs(object(d, sizeof(Deflater)) && OPEN_BLOCK(&d->block) && d->at <= WINDOW && d->block_at <= d->at) writes())
{
	const size_t left = d->block.bits.left;
	/* First look at the sample. */
	return left && least_bits(&d->block, d->block.uses.literals) >= left && least_so_far(d) >= left;
}

/* The size of a block with matches is only an estimate while they are chosen. So the
 * window helps if they turn out to be longer than the data. It always has the last
 * 32 KB. Proof: z3 */
static int
end_block(Deflater *d, int last)
PROMISE(
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND) && OPEN_WRITER(d) && PLACES(d) && (last == 0 || last == 1))
	writes(d->block.literal_count, d->block.count, d->block.run, d->block.first, d->block.first_literal, whole(d->block.list))
	writes(d->block.uses, d->block.sampled, d->block.counted, d->block.listed, d->before, d->repeated, d->block_at, NEW_FILE(&d->block.bits) ALSO_START(d))
	gives(!returned || (FLUSHED(&d->block.bits) && (last || (PLACES(d) && FITS(d) && !d->repeated && d->block.count == 0 && d->block.literal_count == 0))))
	gives(!returned || ALL_WRITTEN(d))
)
{
	const int there = d->block_at >= d->oldest;
	const uint8_t *const from = there ? d->window + d->block_at : NULL;
	const size_t n = there ? d->at - d->block_at : 0;
	if (d->patient)
		check_ends(&d->block LISTED(d->start, d->base + d->at));
	if (d->block.bits.left) {
		count_uses(&d->block);
		const size_t least = least_so_far(d);
		if (least >= d->block.bits.left)
			return 0;
		d->block.bits.left -= least;
	}
	only_proof(
		const Block *const b = &d->block;
		const size_t end = d->base + d->at;
		__CPROVER_assert(STANDS_FOR(b->list, b->literals, b->count, b->run, b->literal_count, d->start, end) && NO_MARKS(b->list, 0, b->count), "the block stands for everything since the one before");
		if (from && any_byte >= 0 && (size_t) any_byte >= d->start && (size_t) any_byte < end)
			seen_at(d->window, d->base, d->oldest, d->filled, (size_t) any_byte - d->base);
		__CPROVER_assert(!from || (n == end - d->start && LITERALS_ARE(from, 0, n, d->start)), "the window has the same bytes");
	)
	if (!(d->patient == PATIENT ? write_parts(&d->block, from, n, last) : write_block(&d->block, from, n, last)))
		return 0;
	only_proof(d->start = d->base + d->at;)
	if (last)
		return 1;
	d->repeated = 0;
	d->block_at = d->at;
	expect(d);
	clear_block(&d->block);
	return 1;
}

/* Move the bytes of the window. Proof: z3 */
static void
move_window(uint8_t *window, size_t filled LISTED(size_t base, size_t oldest, size_t zeros))
PROMISE(
	needs(object(window, WINDOW + BEHIND) && filled <= WINDOW && filled >= BEGIN + MOVE && oldest >= VECTOR && oldest <= BEGIN && zeros < DEFLATE_ROOM)
	needs(WINDOW_IS(window, base, oldest, filled) && DATA_PLACE(base + filled) && whichever(any_zero, (int) zeros, window[filled - 1 - any_zero] == 0))
	writes(whole(window))
	gives(WINDOW_IS(window, base + MOVE, VECTOR, filled - MOVE) && whichever(any_zero, (int) zeros, window[filled - MOVE - 1 - any_zero] == 0))
)
{
	only_proof(
		if (any_place >= VECTOR && any_place < WINDOW - MOVE && (size_t) any_place + MOVE < filled)
			seen_at(window, base, oldest, filled, (size_t) any_place + MOVE);
	)
	memmove(window + VECTOR, window + VECTOR + MOVE, filled - MOVE - VECTOR);
}

/* Everything up to d->filled is still there. */
#ifdef FOLLOWS_LISTS
#define SAME_WINDOW(d) WINDOW_IS((d)->window, (d)->base, (d)->oldest, (d)->filled)
#else
#define SAME_WINDOW(d) 1
#endif
/* In promises: what a path needs, and what is true afterwards if it is done. Rows with pixels of one byte are the only ones with a path. */
static int take_path(Deflater *d)
PROMISE(
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && WRITER(d) && PATHS_THERE(d) && WALKING(d) && d->thorough == 1)
	needs(d->filled - d->at <= PATH_PIECE + DEFLATE_ROOM && (d->started || (d->at == BEGIN && d->oldest == BEGIN)))
	needs(d->at == d->filled || d->filled - d->oldest >= d->row)
	writes(d->at, d->row_at, d->up, d->found_some, d->costs, NEW_BLOCK(d), whole(d->tables), whole(d->window), NEW_WALK(d))
	gives(!returned || (d->at == d->filled && (d->thorough == 0 || d->thorough == 1) && GOES_ON(d)))
	/* Also without memory */
	gives(SAME_WINDOW(d))
);
/* Tell the usual search about the rows that had a path, as far as a match can go back. */
static void
note_rows(Deflater *d)
PROMISE(
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND) && object(d->tables, sizeof(Tables)) && PLACES(d))
	writes(whole(d->tables))
)
{
	const ptrdiff_t at = d->at, oldest = d->oldest, row = d->row, unit = d->unit;
	const ptrdiff_t from = at - HISTORY < oldest ? oldest : at - HISTORY;
	/* The oldest one first, because the newest place is the best one. This row can start before the window does. */
	uint32_t left = (at - from + row - 1) / row;
	for (ptrdiff_t start = at - (ptrdiff_t) product(left, row); left; left--, start += row)
	LOOP(writes(start, left, whole(d->tables)) keeps(left <= entered(left) && start == at - (ptrdiff_t) PRODUCT(left, row)) lessens(left)) {
		only_proof(
			adds_up(left - 1, 1, left, row);
			(void) product(1, row);
			(void) product(left - 1, row);
		)
		for (ptrdiff_t i = start + 1; i < start + row; i += unit)
		LOOP(writes(i, whole(d->tables)) keeps(i > start && i < start + row + 4) lessens(start + row + 4 - i))
			if (i >= from) {
				const Slots s = slots_of(d->window + i, wasm_v128_load(d->window + i), unit);
				remember_place(d->tables, &s, i);
			}
	}
}

enum { FIRST_PATH_PIECE = 8192, MOST_SEARCHED = 75000 };

uint8_t *
deflate_room(Deflater *d, size_t n)
{
	if (d->at < d->filled && d->thorough && (d->filled + n > WINDOW || d->filled - d->at + n > PATH_PIECE + DEFLATE_ROOM))
		d->thorough = take_path(d) ? d->thorough : -1;
	if (d->filled + n > WINDOW) {
		move_window(d->window, d->filled LISTED(d->base, d->oldest, d->thorough || d->up == d->row ? 0 : d->row - 1));
		only_proof(d->base += MOVE;)
		d->filled -= MOVE;
		d->at -= MOVE;
		d->block_at = d->block_at < MOVE ? 0 : d->block_at - MOVE;
		d->row_at -= MOVE;
		d->oldest = VECTOR;
	}
	return d->window + d->filled;
}

/* Search in one row of a photo.
 * Proof: z3 */
static int
search_photo(Deflater *d, size_t end)
PROMISE(
	SEARCH_NEEDS(d, end)
	needs(UNMARKED(d) && FROM_START(d) && BITS(&d->block.bits, PACKED / 2) && object(d->block.bits.to, sizeof(Output)) && USES_KNOWN(&d->block, d->block.listed))
	needs(FOLLOWED(d) && UNMOVED(d) && !d->repeated)
	writes(d->at, d->row_at, NEW_BLOCK(d), whole(d->tables), whole(d->found))
	gives(!returned || (PLACED(d) && FITS(d) && d->at > before(d->at) && !d->repeated))
)
{
	const int unit = d->unit;
	const size_t stop = d->row_at + d->row < end ? d->row_at + d->row : end, at = d->at + (d->at == d->row_at);
	const size_t count = unit == 1 ? scan_1(d, at, stop) : unit == 2 ? scan_2(d, at, stop) : unit == 3 ? scan_3(d, at, stop) : scan_4(d, at, stop);
	if (d->block.count + count >= SEQUENCES && !end_block(d, 0))
		return 0;
	switch (unit) {
	case 1: choose_1(d, count, stop, end); break;
	case 2: choose_2(d, count, stop, end); break;
	case 3: choose_3(d, count, stop, end); break;
	default: choose_4(d, count, stop, end);
	}
	return 1;
}

/* Proof: z3 */
static void
search_part(Deflater *d, size_t end, unsigned up)
SEARCH(1)
{
	switch (d->unit) {
	case 1: search_1(d, end, up); break;
	case 2: search_2(d, end, up); break;
	case 3: search_3(d, end, up); break;
	default: search_4(d, end, up);
	}
}

/* The next n bytes of the window are literals. Proof: z3 */
static void
add_literals(Deflater *d, size_t n)
PROMISE(
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND) && LIST_MEMORY(&d->block) && d->oldest <= d->at && d->at <= d->filled && d->filled <= WINDOW)
	needs(d->block.count <= SEQUENCES + MORE_SEQUENCES && d->block.run <= d->block.literal_count && d->block.literal_count <= LITERAL_ROOM)
	needs(n <= d->filled - d->at && n <= DEFLATE_ROOM && n <= LITERAL_ROOM - d->block.literal_count && BLOCK_STANDS(d))
	writes(d->at, d->block.literal_count, d->block.run, whole(d->block.literals))
	gives(d->at == before(d->at) + n && d->block.literal_count == before(d->block.literal_count) + n && d->block.run == before(d->block.run) + n)
	gives(BLOCK_STANDS(d))
)
{
	Block *const b = &d->block;
	take_literals(b->literals, b->literal_count, d->window, d->at, n LISTED(b->run, d->base, d->oldest, d->filled));
	b->literal_count += n;
	b->run += n;
	d->at += n;
}

#ifdef CBMC
/* Facts for the proofs: the last match is right, and ends where the literals behind it begin.
 * Proof: choose */
INLINE void
last_repeats(const Sequence *list, size_t n, size_t end, size_t end_literal, size_t distance)
PROMISE(
	needs(object(list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && n >= 1 && n <= SEQUENCES + MORE_SEQUENCES && DISTANCE_OF(list[n - 1]) == distance)
	needs(COPIES_LISTED(list, 0, n, end, end_literal) && choose(any_sequence, n - 1))
	writes()
	gives(HAS_PLACE(list[n - 1]) && JOINS(list[n - 1], end, end_literal) && REPEATS(end - SHORTEST - list[n - 1].length, end, distance))
)
{
	(void) list, (void) n, (void) end, (void) end_literal, (void) distance;
}

/* This byte of the last row is 0.
 * Proof: choose */
INLINE void
zero_there(const uint8_t *window, size_t filled, size_t row, size_t x)
PROMISE(
	needs(object(window, WINDOW + BEHIND) && filled <= WINDOW && row >= 2 && row <= filled && row <= DEFLATE_ROOM && x < filled && x > filled - row)
	needs(whichever(any_zero, (int) row - 1, window[filled - 1 - any_zero] == 0) && choose(any_zero, filled - 1 - x))
	writes()
	gives(window[x] == 0)
)
{
	(void) window, (void) filled, (void) row, (void) x;
}

/* The next row of the data has this byte.
 * Proof: choose */
INLINE void
next_is(size_t place, size_t row, uint8_t first, size_t x)
PROMISE(
	needs(row <= DEFLATE_ROOM && x < row && whichever(any_place, (int) row, DATA(place + any_place) == (any_place ? 0 : first)) && choose(any_place, x))
	writes()
	gives(DATA(place + x) == (x ? 0 : first))
)
{
	(void) place, (void) row, (void) first, (void) x;
}
#endif

/* They are the same as those before them by this distance. With `longer`, so are those of the last match, and it
 * gets longer. Proof: z3 */
static void
add_copy(Deflater *d, size_t n, size_t distance, int longer)
PROMISE(
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND) && LIST_MEMORY(&d->block) && d->oldest <= d->at && d->at <= d->filled && d->filled <= WINDOW)
	needs(d->block.count <= SEQUENCES + 3 && d->block.run <= d->block.literal_count && d->block.literal_count <= LITERAL_ROOM)
	needs(n >= SHORTEST && n <= d->filled - d->at && n <= DEFLATE_ROOM && distance >= 1 && distance <= HISTORY && distance <= d->at - d->oldest)
	needs(COPIES(d->window, d->at, d->at + n, distance) && BLOCK_STANDS(d))
	needs(!longer || (n <= LONGEST && d->block.count > d->block.listed && d->block.run == 0 && DISTANCE_OF(d->block.list[d->block.count - 1]) == distance))
	needs(NO_MARKS(d->block.list, d->block.listed, d->block.count))
	writes(d->at, d->block.count, d->block.run, whole(d->block.list))
	gives(d->at == before(d->at) + n && d->block.run == 0 && BLOCK_STANDS(d) && DISTANCE_OF(d->block.list[d->block.count - 1]) == distance)
	gives(d->block.count >= before(d->block.count) + !longer && d->block.count <= before(d->block.count) + (n <= LONGEST ? 3 : 130))
	gives(NEW_RIGHT(d->block.list, before(d->block.count) - (size_t) !!longer, d->block.count) && DISTANCES_STAY(d->block.list, before(d->block.count) - (size_t) !!longer, before))
)
{
	Block *const b = &d->block;
	Joined j = { .literals = b->run };
	if (longer) {
		const Sequence last = b->list[b->count - 1];
		j = (Joined) { .count = 1, .more = SHORTEST + last.length, .literals = last.literals };
	}
	only_proof(
		const size_t place = d->base + d->at;
		if (longer)
			last_repeats(b->list, b->count, place - b->run, b->literal_count - b->run, distance);
		repeats_there(d->window, d->base, d->oldest, d->filled, d->at, d->at + n, distance);
	)
	b->count = put_match(b->list, b->count, j, n, distance LISTED(b->literals, b->run, place, b->literal_count, d->start));
	b->run = 0;
	d->at += n;
}

#ifdef CBMC
/* In promises: the search is somewhere in new rows, and the row above is there when it needs that. */
#define SEARCHING(d, kind) (PLACED(d) && (d)->thorough == 0 && FITS(d) && !(d)->repeated && (d)->filled - (d)->at <= DEFLATE_ROOM && (d)->at - (d)->oldest >= (size_t) (d)->unit && \
	(((kind) == FILTERED && !(d)->copied) || UP_RIGHT(d)))
#endif

/* The next n bytes of the window belong to the data. Proof: z3 */
INLINE void
take_new(Deflater *d, size_t n)
PROMISE(
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND) && LIST_MEMORY(&d->block) && READY(d) && FITS(d) && !d->repeated)
	needs(n >= (size_t) d->unit && n <= DEFLATE_ROOM && n <= WINDOW - d->filled && n <= LITERAL_ROOM - d->block.literal_count && ROWS_RIGHT(d) && NEXT_BYTES(d, n))
	writes(d->filled, d->at, d->row_at, d->begun, d->block.literal_count, d->block.run, whole(d->block.literals), whole(d->window))
	gives(SEARCHING(d, PLAIN) && d->begun && d->filled == before(d->filled) + n && d->block.literal_count >= before(d->block.literal_count))
)
{
	d->filled += n;
	memset(d->window + d->filled, 0, BEHIND);
	if (d->begun)
		return;
	/* The first pixel has nothing before it. */
	add_literals(d, n < 1 + (size_t) d->unit ? n : 1 + (size_t) d->unit);
	if (d->at - d->row_at >= d->row)
		d->row_at += d->row;
	d->begun = 1;
}

/* Literals since the start of the block or of the new rows, and those of the blocks before */
typedef struct {
	size_t from, before;
} Fresh;

enum { ONE_OF = 4, LEAST_COPIED = 5 };

/* search_photo() with less time: where a row repeats little, most of those after it do, too. They only get a search
 * in one of ONE_OF groups of rows, to notice if this changes. Little is less than one of LEAST_COPIED bytes. Proof: z3 */
static int
search_some(Deflater *d, size_t end)
PROMISE(
	SEARCH_NEEDS(d, end)
	needs(UNMARKED(d) && FROM_START(d) && BITS(&d->block.bits, PACKED / 2) && object(d->block.bits.to, sizeof(Output)) && USES_KNOWN(&d->block, d->block.listed))
	needs(FOLLOWED(d) && UNMOVED(d) && !d->repeated)
	writes(d->turn, d->few, d->at, d->row_at, NEW_BLOCK(d), whole(d->tables), whole(d->found))
	gives(!returned || (PLACED(d) && FITS(d) && d->at > before(d->at) && !d->repeated))
)
{
	if (d->few && d->turn++ % ONE_OF) {
		add_literals(d, end - d->at);
		while (d->at >= d->row_at + d->row)
		LOOP(writes(d->row_at) keeps(d->row_at <= d->at) lessens(d->at - d->row_at))
			d->row_at += d->row;
		return 1;
	}
	const size_t at = d->at, literals = d->block.literal_count;
	if (!search_photo(d, end))
		return 0;
	/* The end of a block sets the count back. */
	d->few = d->block.literal_count >= literals && LEAST_COPIED * (d->at - at - (d->block.literal_count - literals)) < d->at - at;
	return 1;
}

/* The search that this writer has for filtered rows. Proof: z3 */
INLINE int
search_filtered(Deflater *d, size_t end)
PROMISE(
	SEARCH_NEEDS(d, end)
	needs(UNMARKED(d) && FROM_START(d) && BITS(&d->block.bits, PACKED / 2) && object(d->block.bits.to, sizeof(Output)) && USES_KNOWN(&d->block, d->block.listed))
	needs(FOLLOWED(d) && UNMOVED(d) && !d->repeated)
	writes(d->turn, d->few, d->at, d->row_at, NEW_BLOCK(d), whole(d->tables), whole(d->found))
	gives(!returned || (PLACED(d) && FITS(d) && d->at > before(d->at) && !d->repeated))
)
{
	return d->quick ? search_some(d, end) : search_photo(d, end);
}

/* Search in a part of the new rows. Returns 0 if there is no memory. Proof: z3 */
INLINE int
search_on(Deflater *d, enum Rows kind, Fresh *f)
PROMISE(
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && WRITER(d) && object(f, sizeof(Fresh)) && SEARCHING(d, kind) && d->at < d->filled)
	writes(d->turn, d->few, d->at, d->row_at, d->first_end, NEW_BLOCK(d), whole(d->tables), whole(d->found), *f)
	gives(!returned || (SEARCHING(d, kind) && d->at > before(d->at)))
)
{
	const size_t end = d->filled;
	if (d->block.count >= SEQUENCES) {
		f->before += d->block.literal_count - f->from;
		f->from = 0;
		if (!end_block(d, 0))
			return 0;
	}
	if (kind == FILTERED && !d->copied) {
		const size_t before = d->block.literal_count;
		if (!search_filtered(d, end))
			return 0;
		if (d->block.literal_count < before) {
			f->before += before - f->from;
			f->from = 0;
		}
		d->first_end = 0;
	}
	else if (d->at < d->first_end)
		/* The first row has nothing above it. */
		search_part(d, d->first_end < end ? d->first_end : end, d->unit);
	else {
		d->first_end = 0;
		search_part(d, end, d->up <= HISTORY ? d->up : (unsigned) d->unit);
	}
	return 1;
}

/* Search in all new rows, and count the literals in them. Returns 0 if there is no memory. Proof: z3 */
INLINE int
search_rows(Deflater *d, enum Rows kind, size_t *new_ones)
PROMISE(
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && WRITER(d) && object(new_ones, sizeof(size_t)) && SEARCHING(d, kind))
	writes(d->turn, d->few, d->at, d->row_at, d->first_end, NEW_BLOCK(d), whole(d->tables), whole(d->found), *new_ones)
	gives(!returned || (SEARCHING(d, kind) && d->at == d->filled))
)
{
	Fresh f = { d->block.literal_count, 0 };
	while (d->at < d->filled)
	LOOP(
		writes(whole(&f), d->turn, d->few, d->at, d->row_at, d->first_end, NEW_BLOCK(d), whole(d->tables), whole(d->found))
		keeps(SEARCHING(d, kind))
		lessens(d->filled - d->at)
	)
		if (!search_on(d, kind, &f))
			return 0;
	*new_ones = f.before + d->block.literal_count - f.from;
	return 1;
}

/* What the last n bytes tell about the next ones. Then their matches can be counted. Proof: z3 */
INLINE void
end_rows(Deflater *d, size_t n, enum Rows kind, size_t new_ones)
PROMISE(
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND) && OPEN_BLOCK(&d->block) && SEARCHING(d, kind) && d->at == d->filled)
	needs(n <= DEFLATE_ROOM && n <= d->filled - d->oldest && (kind == PLAIN || n >= d->row))
	writes(d->copied, d->found_some, d->up, whole(d->block.list), d->block.uses, d->block.sampled, d->block.counted, d->block.listed)
	gives(READY(d) && FITS(d) && ROWS_RIGHT(d) && (n < d->row || d->at - d->oldest >= d->row))
)
{
	if (kind == FILTERED)
		/* The thorough search only pays where it finds a lot. */
		d->copied = 8 * (n - new_ones) > n * (d->copied ? 4 : 5);
	d->found_some = 4 * (n - new_ones) > n;
	d->up = d->row;
	if (USES_ENDS(d))
		move_ends(d);
	count_uses(&d->block);
}

/* The next n bytes of the window wait for the path. Proof: z3 */
static int
wait_for_path(Deflater *d, size_t n)
PROMISE(
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && WRITER(d) && PATHS_THERE(d) && WAITING(d) && n >= d->row && n <= DEFLATE_ROOM && d->filled + n <= WINDOW && NEXT_BYTES(d, n))
	writes(NEW_ROWS(d), NEW_WALK(d))
	gives(!returned || (GOES_ON(d) && d->thorough >= 0 && d->filled == before(d->filled) + n && d->oldest == before(d->oldest)))
)
{
	d->adler = adler_of(d->adler, d->window + d->filled, n);
	d->filled += n;
	d->kind = PLAIN;
	d->begun = 1;
	d->first_end = 0;
	return d->filled - d->at < (d->started ? PATH_PIECE : FIRST_PATH_PIECE) || take_path(d);
}

/* Proof: z3 */
/* Tests ask if the usual search begins behind all rows. If one still waited for a path, nobody would have checked
 * that there is room for its literals. */
#ifdef WRITER_SAYS
#define NO_ROW_WAITS(d) do { if ((d)->at != (d)->filled) __builtin_trap(); } while (0)
#else
#define NO_ROW_WAITS(d) ((void) 0)
#endif

int
deflate_push(Deflater *d, size_t n, enum Rows kind)
{
	if (d->thorough < 0)
		return 0;
	if (d->thorough)
		return wait_for_path(d, n);
	NO_ROW_WAITS(d);
	const size_t tokens = d->block.count + d->block.literal_count;
	const int other = !d->begun || kind != d->kind, split = other && tokens > LEAST_BLOCK;
	d->kind = kind;
	d->repeated = 0;
	if ((split || d->block.literal_count + n > LITERAL_ROOM) && !end_block(d, 0))
		return 0;
	d->adler = adler_of(d->adler, d->window + d->filled, n);
	set_costs(d, d->window + d->filled, n, other);
	take_new(d, n);
	size_t new_ones;
	if (!search_rows(d, kind, &new_ones))
		return 0;
	end_rows(d, n, kind, new_ones);
	return !takes_too_much(d);
}

#ifdef CBMC
#define ROW_IS_ZERO(d, end) whichever(any_zero, (int) (d)->row - 1, (d)->window[(end) - 1 - any_zero] == 0)
#endif

/* The next row of the window is this byte and then zeros. Proof: z3 */
static void
add_same(Deflater *d, uint8_t first)
PROMISE(
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND) && WRITER(d) && PLACED(d) && d->thorough == 0 && d->filled - d->at == d->row && d->at - d->oldest >= d->row)
	needs(d->block.count < SEQUENCES && d->window[d->at] == first && ROW_IS_ZERO(d, d->filled) && (d->up == d->row ? !d->repeated : d->up > d->row && ROW_IS_ZERO(d, d->at)))
	writes(d->at, d->row_at, d->repeated, d->block.count, d->block.run, d->block.literal_count, whole(d->block.literals), whole(d->block.list))
	gives(READY(d) && FITS(d))
)
{
	const size_t row = d->row, unit = d->unit, at = d->at;
	const Block *const b = &d->block;
	only_proof(
		const size_t x = any_copied;
		const _Bool seen = any_copied >= 0 && x > at && x < d->filled;
		if (seen)
			zero_there(d->window, d->filled, row, x);
		if (seen && x > at + unit)
			zero_there(d->window, d->filled, row, x - unit);
		if (seen && d->up > row)
			zero_there(d->window, at, row, x - row);
	)
	if (d->up > row && row >= SHORTEST && row <= HISTORY && d->window[at - row] == first) {
		/* The row before was the same. Short rows continue its match. */
		add_copy(d, row < LONGEST ? row : LONGEST, row, d->repeated && row < LONGEST && !b->run && b->count);
		d->repeated = 1;
	}
	else {
		add_literals(d, row < 1 + unit ? row : 1 + unit);
		d->repeated = 0;
	}
	const size_t rest = d->filled - d->at;
	if (rest >= SHORTEST)
		add_copy(d, rest, unit, 0);
	else
		add_literals(d, rest);
	d->row_at = d->at;
}

/* Proof: z3 */
/* A row like the one before waits for the path. Proof: z3 */
INLINE int
wait_for_same(Deflater *d, uint8_t first)
PROMISE(
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && WRITER(d) && PATHS_THERE(d) && WAITING(d) && d->filled + d->row <= WINDOW && NEXT_IS_SAME(d, first))
	writes(NEW_ROWS(d), NEW_WALK(d))
	gives(!returned || (GOES_ON(d) && d->thorough >= 0 && d->filled == before(d->filled) + d->row && d->oldest == before(d->oldest)))
)
{
	const size_t row = d->row;
	uint8_t *const line = d->window + d->filled;
	line[0] = first;
	memset(line + 1, 0, row - 1);
	only_proof(
		if (any_place >= 0 && (size_t) any_place >= d->filled && (size_t) any_place < d->filled + row)
			next_is(d->base + d->filled, row, first, (size_t) any_place - d->filled);
	)
	return wait_for_path(d, row);
}

/* The same without a path. Proof: z3 */
INLINE int
add_same_row(Deflater *d, uint8_t first)
PROMISE(
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && WRITER(d) && d->thorough == 0 && READY(d) && ROWS_RIGHT(d) && d->at - d->oldest >= d->row && NEXT_IS_SAME(d, first))
	writes(d->filled, d->at, d->row_at, d->oldest, d->up, d->adler, NEW_BLOCK(d), whole(d->window) ALSO_BASE(d))
	gives(!returned || (READY(d) && FITS(d) && ROWS_RIGHT(d) && d->at - d->oldest >= d->row))
)
{
	const size_t row = d->row;
	NO_ROW_WAITS(d);
	if (d->up == row)
		d->repeated = 0;
	if ((d->block.literal_count + row > LITERAL_ROOM || d->block.count >= SEQUENCES) && !end_block(d, 0))
		return 0;
	uint8_t *const to = deflate_room(d, row);
	to[0] = first;
	memset(to + 1, 0, row - 1);
	d->adler = adler_of(d->adler, to, row);
	d->filled += row;
	only_proof(
		if (any_place >= 0 && (size_t) any_place >= d->at && (size_t) any_place < d->filled)
			next_is(d->base + d->at, row, first, (size_t) any_place - d->at);
	)
	add_same(d, first);
	/* It can't be used anymore if it is too far away. */
	if (d->up <= HISTORY)
		d->up += row;
	return 1;
}

int
deflate_same_row(Deflater *d, uint8_t first)
{
	if (d->thorough) {
		deflate_room(d, d->row);
		/* To make room, it can take the last path. */
		if (d->thorough > 0)
			return wait_for_same(d, first);
	}
	return d->thorough >= 0 && add_same_row(d, first);
}

/* Proof: z3 */
int
deflate_end(Deflater *d)
{
	if (d->thorough < 0 || (d->at < d->filled && !take_path(d)))
		return 0;
	if (!end_block(d, 1))
		return 0;
	if (d->block.bits.measures)
		return 1;
	FINISH_PROOF(
		Bits *const closing = &d->block.bits;
		const uint32_t sum = d->adler;
		const size_t complete = closing->size;
		const unsigned partial = closing->count;
	)
	if (d->block.bits.count)
		FINISH_ALIGN(&d->block.bits, 0, 8 - d->block.bits.count);
	FINISH_ADLER(&d->block.bits, __builtin_bswap32(d->adler), 32);
	FINISH_PROOF(__CPROVER_assert(!closing->count && closing->size == complete + (partial != 0) + 4, "flush the complete file");)
	return flush_bits(&d->block.bits);
}

_Static_assert(SMALL_ROOM == PATH_ROOM && BEGIN + SMALL_ROOM <= WINDOW, "A small picture fits everywhere.");

uint8_t *
deflate_small_room(Deflater *d)
{
	return d->window + BEGIN;
}

/* Add a match that replaces the ones before it, or this literal if there is none.
 * Proof: z3 */
INLINE void
put_step(Block *b, Step s, Joined j, uint8_t literal LISTED(size_t place, size_t start))
PROMISE(
	needs(object(b, sizeof(Block)) && COUNTED_OPEN(b) && b->count < SEQUENCES && b->literal_count < LITERAL_ROOM)
	needs(s.distance <= HISTORY && j.count <= b->count - b->listed && j.between <= b->literal_count - b->counted && j.more <= JOINED * (LONGEST + MOST_BETWEEN))
	needs(place <= LAST_PLACE - 2 * WINDOW && STANDS_FOR(b->list, b->literals, b->count, b->run, b->literal_count, start, place) && NO_MARKS(b->list, b->listed, b->count))
	needs(s.distance ? REPLACES(b->list, b->count, j, place, b->literal_count) && REPEATS(place - j.more, place + SHORTEST + s.length, s.distance) : literal == DATA(place))
	needs(s.distance == 0 || j.count || (j.more == 0 && j.between == 0 && j.literals == b->run))
	writes(b->count, b->run, b->literal_count, whole(b->literals), whole(b->list))
	gives((b->count >= before(b->count) || b->count > b->listed) && b->count <= SEQUENCES + 130 && b->run <= b->literal_count)
	gives(b->literal_count >= b->counted && b->literal_count <= before(b->literal_count) + 1)
	gives(SEQUENCES_MARKED(b->list, b->count) && USES_KNOWN(b, b->listed) && NO_MARKS(b->list, b->listed, b->count))
	gives(STANDS_FOR(b->list, b->literals, b->count, b->run, b->literal_count, start, place + (s.distance ? SHORTEST + s.length : 1)))
)
{
	if (!s.distance) {
		b->literals[b->literal_count++] = literal;
		b->run++;
		return;
	}
	b->count = put_match(b->list, b->count, j, SHORTEST + s.length, s.distance LISTED(b->literals, b->run, place, b->literal_count, start));
	b->literal_count -= j.between;
	b->run = 0;
}

/* In promises: step s from byte `at` of the window ends at `end` or before, and is a copy of something from `oldest` on if it is a match. */
#define STEP_FITS(s, at, oldest, end, base) ((s).distance == 0 || ((s).distance <= HISTORY && (s).distance <= (at) - (oldest) && (at) + SHORTEST + (s).length <= (end) && \
	REPEATS((base) + (at), (base) + (at) + SHORTEST + (s).length, (s).distance)))
#define STEP_STANDS(s, i, n, base) STEP_FITS(s, BEGIN + (i), BEGIN, BEGIN + (n), base)
#define PICTURE_IS(d, n) ((n) <= SMALL_ROOM && WINDOW_IS((d)->window, (d)->base, BEGIN, BEGIN + (n)))

/* Take step s, which begins at byte `at` of the window. Proof: any-loads; z3 */
INLINE void
take_step(Deflater *d, Step s, size_t at, size_t oldest LISTED(size_t end))
PROMISE(
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND) && COUNTED_OPEN(&d->block) && oldest >= VECTOR && oldest <= BEGIN && at >= oldest && at < end && end <= WINDOW)
	needs(d->block.count < SEQUENCES && d->block.literal_count < LITERAL_ROOM && WINDOW_IS(d->window, d->base, oldest, end) && STEP_FITS(s, at, oldest, end, d->base) && UNMOVED(d))
	needs(STANDS_FOR(d->block.list, d->block.literals, d->block.count, d->block.run, d->block.literal_count, d->start, d->base + at))
	writes(NEW_RESULTS(d))
	gives(STANDS_FOR(d->block.list, d->block.literals, d->block.count, d->block.run, d->block.literal_count, d->start, d->base + at + (s.distance ? SHORTEST + s.length : 1)))
	gives(UNMOVED(d))
	gives((d->block.count >= before(d->block.count) || d->block.count > d->block.listed) && d->block.count <= SEQUENCES + 130)
	gives(d->block.run <= d->block.literal_count && d->block.literal_count >= d->block.counted && d->block.literal_count <= before(d->block.literal_count) + 1)
	gives(SEQUENCES_MARKED(d->block.list, d->block.count) && USES_KNOWN(&d->block, d->block.listed))
)
{
	Block *const b = &d->block;
	only_proof(const size_t place = d->base + at;)
	const Joined j = s.distance ? joined(b->list, b->count, b->count - b->listed, b->run, b->literal_count - b->counted, d->window, oldest, oldest,
		at, s.distance, SHORTEST + s.length, d->costs.distances LISTED(place, b->literal_count)) : (Joined) { 0 };
	only_proof(
		seen_at(d->window, d->base, oldest, end, at);
		if (s.distance)
			repeats_there(d->window, d->base, oldest, end, at - j.more, at, s.distance);
	)
	put_step(b, s, j, d->window[at] LISTED(place, d->start));
}

/* Move the ends of the matches, then write the block, which isn't the last one. Proof: z3 */
INLINE int
finish_block(Deflater *d)
PROMISE(
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND) && WRITER(d) && PLACES(d) && d->patient && !d->repeated)
	writes(d->block.literal_count, d->block.count, d->block.run, d->block.first, d->block.first_literal, whole(d->block.list))
	writes(d->block.uses, d->block.sampled, d->block.counted, d->block.listed, d->before, d->repeated, d->block_at, NEW_FILE(&d->block.bits) ALSO_START(d))
	gives(!returned || (PLACES(d) && FITS(d) && !d->repeated && d->block.count == 0 && d->block.literal_count == 0))
)
{
	move_ends(d);
	return end_block(d, 0);
}

/* ---- A path for large data ---- */

#ifdef CBMC
/* A fact for the proof: step number i of the n steps from byte `from` of the window on, for the bytes of the data.
 * Proof: choose */
INLINE void
step_fits(const Step *steps, const uint8_t *window, size_t base, size_t from, size_t oldest, size_t i, size_t n)
PROMISE(
	needs(object(steps, PATH_ROOM * sizeof(Step)) && object(window, WINDOW + BEHIND) && i < n && n <= PATH_ROOM && oldest <= from && from <= WINDOW && from + n <= WINDOW)
	needs(WINDOW_IS(window, base, oldest, from + n) && STEPS_RIGHT(steps, window, from, oldest, n) && choose(any_step, i) && choose(any_copied, (size_t) any_byte - base))
	writes()
	gives(STEP_FITS(steps[i], from + i, oldest, from + n, base))
)
{
	const Step s = steps[i];
	const size_t x = (size_t) any_byte - base;
	if (s.distance && any_byte >= 0 && x >= from + i && x < from + i + SHORTEST + s.length) {
		seen_at(window, base, oldest, from + n, x);
		seen_at(window, base, oldest, from + n, x - s.distance);
	}
}
#endif

/* Take step s to byte `next` of the window, and write the block if it is full. Proof: z3 */
INLINE int
walk_step(Deflater *d, Step s, size_t next)
PROMISE(
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && WRITER(d) && WALKING(d) && d->at < d->filled && next == d->at + (s.distance ? SHORTEST + s.length : 1) && next <= d->filled)
	needs(STEP_FITS(s, d->at, d->oldest, d->filled, d->base))
	writes(d->at, d->row_at, NEW_BLOCK(d))
	gives(!returned || (WALKING(d) && d->at == next))
)
{
	take_step(d, s, d->at, d->oldest LISTED(d->filled));
	d->at = d->row_at = next;
	return (d->block.count < SEQUENCES && d->block.literal_count < LITERAL_ROOM) || finish_block(d);
}

/* Take all n steps, and return how many bytes are literals, or SIZE_MAX if there is no memory. Proof: z3 */
INLINE size_t
walk(Deflater *d, const Step *steps, size_t n)
PROMISE(
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && WRITER(d) && WALKING(d) && object(steps, PATH_ROOM * sizeof(Step)))
	needs(n >= 1 && n <= PATH_ROOM && n == d->filled - d->at && STEPS_RIGHT(steps, d->window, d->at, d->oldest, n))
	writes(d->at, d->row_at, NEW_BLOCK(d))
	gives(returned == SIZE_MAX || (returned <= n && WALKING(d) && d->at == d->filled))
)
{
	const size_t from = d->at;
	size_t new_ones = 0;
	for (size_t i = 0; i < n;)
	LOOP(
		writes(i, new_ones, d->at, d->row_at, NEW_BLOCK(d))
		keeps(i <= n && new_ones <= i && d->at == from + i && WALKING(d))
		lessens(n - i)
	) {
		const Step s = steps[i];
		only_proof(step_fits(steps, d->window, d->base, from, d->oldest, i, n);)
		new_ones += !s.distance;
		i += step_length(&s);
		if (!walk_step(d, s, from + i))
			return SIZE_MAX;
	}
	return new_ones;
}

/* What to expect from here on */
INLINE void
walked_uses(const Deflater *d, Uses *to)
PROMISE(needs(object(d, sizeof(Deflater)) && object(to, sizeof(Uses))) writes(*to))
{
	const uint32_t *const now = (const uint32_t *) &d->block.uses, *const before = (const uint32_t *) &d->before;
	for (size_t i = 0; i < USES; i++) COUNTS(i, USES, *to)
		((uint32_t *) to)[i] = 16 * now[i] + before[i];
}

/* With so many new places, the path takes too long. */
#define TOO_NEW(d, done) ((uint64_t) (d)->searched * (d)->all > (uint64_t) MOST_SEARCHED * (done))

/* Find the cheapest path through all rows that wait, and take it. If the first ones already take too long, returns 0. Proof: z3 */
static int
take_path(Deflater *d)
{
	Paths *const p = d->paths;
	const size_t end = d->filled, from = d->at, n = end - from;
	if (!n)
		return 1;
	memset(d->window + end, 0, BEHIND);
	Uses uses;
	if (!d->started) {
		forget_places(p);
		memset(&d->before, 0, sizeof(d->before));
	}
	else
		walked_uses(d, &uses);
	d->searched += find_part(p, d->window, from, end, d->oldest, d->unit, d->row, &uses, d->started);
	if (!d->started && TOO_NEW(d, n))
		return 0;
	d->started = 1;
	costs_for(&d->costs, &uses);
	price_lengths(d->costs.by_length, uses.lengths, d->before.lengths);
	const size_t new_ones = walk(d, p->steps, n);
	if (new_ones == SIZE_MAX)
		return 0;
	move_ends(d);
	count_uses(&d->block);
	d->found_some = 4 * (n - new_ones) > n;
	d->done += n;
	d->repeated = 0;
	d->up = d->row;
	if (TOO_NEW(d, d->done)) {
		d->thorough = 0;
		note_rows(d);
	}
	return 1;
}

/* In promises: the writer is at byte i of a small picture, and has room for one more step. */
#define AT_STEP(d, i) (PLACED(d) && FITS(d) && (d)->at == BEGIN + (i) && (d)->filled == (d)->at && !(d)->repeated && \
	(d)->block.count < SEQUENCES && (d)->block.literal_count < LITERAL_ROOM)

/* Take step s from byte i to byte `next`, and write the block if it is full. Proof: z3 */
INLINE int
go_step(Deflater *d, Step s, size_t i, size_t next LISTED(size_t n))
PROMISE(
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && WRITER(d) && d->patient && AT_STEP(d, i))
	needs(i < n && next == i + (s.distance ? SHORTEST + s.length : 1) && PICTURE_IS(d, n) && STEP_STANDS(s, i, n, d->base))
	writes(d->filled, d->at, d->row_at, NEW_BLOCK(d))
	gives(!returned || AT_STEP(d, next))
)
{
	take_step(d, s, BEGIN + i, BEGIN LISTED(BEGIN + n));
	d->filled = d->at = d->row_at = BEGIN + next;
	return (d->block.count < SEQUENCES && d->block.literal_count < LITERAL_ROOM) || finish_block(d);
}

/* Write the last block. Proof: z3 */
INLINE int
finish_path(Deflater *d)
PROMISE(
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && WRITER(d) && READY(d) && d->patient && !d->repeated)
	writes(NEW_BLOCK(d))
	gives(!returned || (FLUSHED(&d->block.bits) && ALL_WRITTEN(d)))
)
{
	move_ends(d);
	return deflate_end(d);
}

#ifdef CBMC
/* A fact for the proof: step number i, for the bytes of the data.
 * Proof: choose */
INLINE void
step_stands(const Step *steps, const uint8_t *window, size_t base, size_t i, size_t n)
PROMISE(
	needs(object(steps, PATH_ROOM * sizeof(Step)) && object(window, WINDOW + BEHIND) && i < n && n <= SMALL_ROOM && WINDOW_IS(window, base, BEGIN, BEGIN + n))
	needs(STEPS_RIGHT(steps, window + BEGIN, 0, 0, n) && choose(any_step, i) && choose(any_copied, (size_t) any_byte - base - BEGIN))
	writes()
	gives(STEP_STANDS(steps[i], i, n, base))
)
{
	const Step s = steps[i];
	const size_t x = (size_t) any_byte - base;
	if (s.distance && any_byte >= 0 && x >= BEGIN + i && x < BEGIN + i + SHORTEST + s.length) {
		seen_at(window, base, BEGIN, BEGIN + n, x);
		seen_at(window, base, BEGIN, BEGIN + n, x - s.distance);
	}
}
#endif

/* Compress the n bytes in this way. Proof: any-loads; z3 */
static int
follow_path(Deflater *d, const Step *steps, size_t n)
PROMISE(
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && WRITER(d) && READY(d) && n >= 1 && n <= SMALL_ROOM && d->patient)
	needs(NOTHING_YET(d) && object(steps, PATH_ROOM * sizeof(Step)) && PICTURE_IS(d, n) && STEPS_RIGHT(steps, d->window + BEGIN, 0, 0, n))
	writes(d->filled, d->at, d->row_at, NEW_BLOCK(d))
	gives(!returned || (FLUSHED(&d->block.bits) && ALL_WRITTEN(d) && d->at == BEGIN + n))
)
{
	for (size_t i = 0; i < n;)
	LOOP(
		writes(i, d->at, d->filled, d->row_at, NEW_BLOCK(d))
		keeps(i <= n && AT_STEP(d, i))
		lessens(n - i)
	) {
		const Step s = steps[i];
		const size_t next = i + step_length(&s);
		only_proof(step_stands(steps, d->window, d->base, i, n);)
		if (!go_step(d, s, i, next LISTED(n)))
			return 0;
		i = next;
	}
	return finish_path(d);
}

/* Go back to the start after measuring, which has written nothing. */
static void
start_again(Deflater *d)
PROMISE(
	needs(object(d, sizeof(Deflater)) && BUFFERS(d) && FLUSHED(&d->block.bits) && object(d->block.bits.to, sizeof(Output)))
	needs(d->oldest >= VECTOR && d->oldest <= BEGIN && d->unit >= 1 && d->unit <= 4 && d->row > (size_t) d->unit && d->row <= DEFLATE_ROOM && d->up >= 1 && WINDOW_STARTS(d) && d->thorough == 0)
	writes(d->filled, d->at, d->row_at, d->block_at, d->repeated, d->block.bits.measures, d->block.bits.measured ALSO_START(d))
	writes(d->block.literal_count, d->block.count, d->block.run, d->block.first_literal, d->block.first, d->block.counted, d->block.listed)
	writes(d->block.sampled, d->block.uses)
	gives(READY(d) && FITS(d) && NOTHING_YET(d) && AT_START(d))
)
{
	only_proof(d->start = 0;)
	d->filled = d->at = d->row_at = d->block_at = BEGIN;
	d->repeated = 0;
	clear_block(&d->block);
	d->block.bits.measures = d->block.bits.measured = 0;
}

/* Find the best way for the n bytes, and what matches cost there. Proof: z3 */
INLINE void
plan_small(Deflater *d, Paths *p, size_t n)
PROMISE(
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND) && n >= 1 && n <= SMALL_ROOM && object(p, sizeof(Paths)) && PATHS(p))
	needs(d->unit >= 1 && d->unit <= 4 && d->row >= 1 && d->row <= DEFLATE_ROOM && PICTURE_IS(d, n))
	writes(d->patient, d->adler, d->costs, bytes_from(d->window + BEGIN + n), NEW_PATHS(p))
	gives(PICTURE_IS(d, n) && STEPS_RIGHT(p->steps, d->window + BEGIN, 0, 0, n) && d->patient == PATIENT)
)
{
	const uint8_t *const data = d->window + BEGIN;
	memset(d->window + BEGIN + n, 0, BEHIND);
	Uses uses;
	find_path(p, data, n, d->unit, d->row, &uses);
	costs_for(&d->costs, &uses);
	static const uint32_t nothing[LITERALS];
	price_lengths(d->costs.by_length, uses.lengths, nothing);
	d->adler = adler_of(d->adler, data, n);
	d->patient = PATIENT;
}

/* Compress them in this way. Returns 0 if there is no memory. Proof: z3 */
static int
write_small(Deflater *d, const Step *steps, size_t n)
PROMISE(
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && WRITER(d) && READY(d) && n >= 1 && n <= SMALL_ROOM && d->patient)
	needs(NOTHING_YET(d) && AT_START(d) && object(steps, PATH_ROOM * sizeof(Step)) && PICTURE_IS(d, n) && STEPS_RIGHT(steps, d->window + BEGIN, 0, 0, n))
	writes(d->filled, d->at, d->row_at, NEW_BLOCK(d))
	gives(!returned || (d->at == BEGIN + n && ALL_WRITTEN(d)))
)
{
	const size_t limit = d->block.bits.measures;
	if (!follow_path(d, steps, n))
		return 0;
	/* Only a single block is written at once. */
	if (deflate_written(d) || deflate_measured(d) > limit)
		return 1;
	start_again(d);
	return follow_path(d, steps, n);
}

/* Proof: z3 */
int
deflate_small(Deflater *d, size_t n)
{
	Paths paths;
	if (!make_paths(&paths))
		return 0;
	paths.quick = d->quick;
	plan_small(d, &paths, n);
	const int good = write_small(d, paths.steps, n);
	free_paths(&paths);
	return good;
}

int
deflate_thoroughly(Deflater *d, size_t all)
{
	if (!d->paths) {
		Paths *const p = malloc(sizeof(Paths));
		if (!p)
			return 0;
		if (!make_paths(p)) {
			free(p);
			return 0;
		}
		d->paths = p;
	}
	d->patient = PATIENT;
	d->thorough = 1;
	d->all = all;
	d->done = d->searched = 0;
	return 1;
}

void
deflate_patiently(Deflater *d, enum Patience patience)
{
	d->patient = patience;
}

void
deflate_quickly(Deflater *d)
{
	d->quick = 1;
	d->tables->compared = 0;
}

void
deflate_measure(Deflater *d, size_t limit)
{
	d->block.bits.measures = limit;
}

void
deflate_give_up(Deflater *d, size_t most)
{
	/* No data is that large. */
	d->block.bits.left = most < SIZE_MAX / 8 ? 8 * most + 1 : 0;
}

int
deflate_written(const Deflater *d)
{
	return !d->block.bits.measures;
}

size_t
deflate_measured(const Deflater *d)
{
	return d->block.bits.measured / 8;
}

uint32_t
deflate_crc(const Deflater *d)
{
	return d->block.bits.crc;
}
