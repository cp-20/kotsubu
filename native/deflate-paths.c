#include "deflate-paths.h"
#include <stdlib.h>
#include "planned.h"

/* First, find everything that could be a match. Then go from the end of the data to its start:
 * the cheapest way from one place is its own cheapest step and the cheapest way from there.
 * What a step costs follows from how often it is used, which is only known afterwards. So
 * the first round assumes something, and the others use the numbers of the one before. */

enum {
	DEPTH = 4,                     /* places with the same four bytes that are compared */
	ENOUGH = 12, QUICK_ENOUGH = 8, /* After such a match, there is no need for others. */
	ROUNDS = 3,
	SHORT_DATA = 24000,            /* With more, the last round takes longer than it's worth. */
	/* So many more options than places, up to there: then the last places get some, too. */
	EARLY_OPTIONS = 4000,
	/* A price is 16 for each bit, times CHOICES. The low bits tell which choice it was. */
	SHARE = 16, CHOICES = 64, LITERAL = 7 * 8,
	LONGEST_CODE = 14,             /* for one symbol */
	/* More than any way costs, but the sum of both and a match still fits into 31 bits. */
	NEVER = 1 << 30, MOST_PRICE = PATH_ROOM * LONGEST_CODE * SHARE * CHOICES,
	JUMP = 255,                    /* instead of a number of options: a long match ends here */
};
_Static_assert(LITERAL / 8 >= PATH_OPTIONS && CHOICES / 8 <= OPTION_ROOM - MOST_OPTIONS, "A literal is no option, and all choices can be loaded.");
_Static_assert(MOST_PRICE < NEVER, "NEVER is more than any way costs.");
_Static_assert(NEVER + (int64_t) MOST_PRICE + 64 * SHARE * CHOICES < INT32_MAX, "All sums fit into a lane.");
/* What deflate_thoroughly() and make_paths() ask for. Each of the six blocks counts with 40 bytes more, but the plan has them as one. */
_Static_assert(sizeof(void *) != 4 || sizeof(Paths) + (PATH_ROOM + OPTION_ROOM) * sizeof(Step) + PATH_ROOM + 4 * BEST_ROOM + sizeof(Seen) + 5 * 40
	<= PLAN_PATHS, "The plan has no room for the paths.");

typedef struct {
	uint32_t literals[LITERALS], distances[DISTANCES + 2];
	uint32_t lengths[LONGEST + 1 + 3];
	uint32_t down[LONGEST];        /* the prices of LONGEST, of one less, and so on */
} Prices;

int
make_paths(Paths *p)
{
	*p = (Paths) { 0 };
	p->steps = malloc(PATH_ROOM * sizeof(Step));
	p->options = malloc(OPTION_ROOM * sizeof(Step));
	p->counts = malloc(PATH_ROOM);
	p->best = malloc(4 * BEST_ROOM);
	p->seen = malloc(sizeof(Seen));
	only_proof(p->before = malloc(4 * (PATH_ROOM + 1));)
	if (p->steps && p->options && p->counts && p->best && p->seen only_proof(&& p->before))
		return 1;
	free_paths(p);
	return 0;
}

void
free_paths(Paths *p)
{
	free(p->steps);
	free(p->options);
	free(p->counts);
	free(p->best);
	free(p->seen);
	only_proof(free(p->before);)
}

/* ---- Prices ---- */

/* 16 * log2(x), rounded */
static uint32_t
log_of_16(uint32_t x)
{
	static const uint8_t more[32] = { 0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 13, 14, 14, 15, 15, 15, 16 };
	const int zeros = __builtin_clz(x | 1);
	return 16 * (31 - zeros) + more[(x << zeros >> 26) & 31];
}

/* The bits of a symbol that has n of all uses. `all` is a logarithm. */
static uint32_t
price_of(uint32_t all, uint32_t n)
PROMISE(needs(all <= 16 * 32) writes() gives(returned >= SHARE && returned <= LONGEST_CODE * SHARE))
{
	const int price = all - log_of_16(4 * n + 1);
	return price < SHARE ? SHARE : price > LONGEST_CODE * SHARE ? LONGEST_CODE * SHARE : price;
}

STEP void
find_prices(Prices *p, const Uses *u)
PROMISE(needs(object(p, sizeof(Prices)) && object(u, sizeof(Uses))) writes(whole(p)))
{
	uint32_t symbols[32] = { 0 }, all = 0, matches = 0;
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, whole(symbols), all) {
		int more;
		symbols[(length_symbol(i, &more) - LITERALS) % 32] += u->lengths[i];
		all += u->literals[i] + u->lengths[i];
	}
	for (int i = 0; i < DISTANCES; i++) COUNTS(i, DISTANCES, matches)
		matches += u->distances[i];
	/* Each symbol counts as a quarter more, so nothing is impossible. */
	all = log_of_16(4 * all + LITERALS + 29);
	matches = log_of_16(4 * matches + DISTANCES);
	WIDE_LOOP
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, whole(p))
		p->literals[i] = CHOICES * price_of(all, u->literals[i]);
	WIDE_LOOP
	for (int i = 0; i < DISTANCES + 2; i++) COUNTS(i, DISTANCES + 2, whole(p))
		p->distances[i] = CHOICES * (price_of(matches, u->distances[i]) + SHARE * (i < 4 ? 0 : i / 2 - 1));
	for (int i = 0; i < LONGEST + 4; i++) COUNTS(i, LONGEST + 4, whole(p)) {
		int more;
		p->lengths[i] = NEVER;
		if (i >= SHORTEST && i <= LONGEST) {
			const int symbol = length_symbol(i - SHORTEST, &more) - LITERALS;
			p->lengths[i] = CHOICES * (price_of(all, symbols[symbol % 32]) + SHARE * more);
		}
	}
	for (int i = 0; i < LONGEST; i++) COUNTS(i, LONGEST, whole(p))
		p->down[i] = p->lengths[LONGEST - i];
}

/* ---- Options ---- */

/* In promises: this one is a match from byte i, which ends at `end` or before. */
#define OPTION_RIGHT(s, i, data, oldest, end) ((s).distance >= 1 && STEP_RIGHT(s, i, data, oldest, end))
#define OPTIONS_HERE(to, count, i, data, oldest, end) whichever(any_here, (int) (count), OPTION_RIGHT((to)[any_here], i, data, oldest, end))
anything(any_here);
/* From the end of the data, choose_steps() goes back over the options with the numbers of them. So at each place `end` where it
 * comes by, there are the options for the byte in front of it, or a long match that ends there. All places are looked at. They count
 * from byte `from` of the data on. */
#define NOT_AN_END (~0u)
#define LENGTH_OF(s) ((size_t) (s).length + SHORTEST)
#define LONG_BACK(p, end) ((p)->before[end] >= 1 && LENGTH_OF((p)->options[(p)->before[end] - 1]) >= QUICK_REACH && LENGTH_OF((p)->options[(p)->before[end] - 1]) <= (end) && \
	(p)->before[(end) - LENGTH_OF((p)->options[(p)->before[end] - 1])] == (p)->before[end] - 1)
#define ONE_BACK(p, end) ((p)->counts[(end) - 1] <= PATH_OPTIONS && (p)->before[end] >= (p)->counts[(end) - 1] && (p)->before[(end) - 1] == (p)->before[end] - (p)->counts[(end) - 1])
#define GOES_BACK(p, end) ((p)->counts[(end) - 1] == JUMP ? LONG_BACK(p, end) : ONE_BACK(p, end))
#define HAS_OPTIONS(p, end, data, from, oldest, n, all) ((p)->counts[(end) - 1] == JUMP || whichever(any_option, (int) (all), (size_t) any_option < (p)->before[(end) - 1] || \
	(size_t) any_option >= (p)->before[end] || OPTION_RIGHT((p)->options[any_option], (from) + (end) - 1, data, oldest, (from) + (n))))
#define END_RIGHT(p, end, data, from, oldest, n, all) ((end) == 0 || (p)->before[end] == NOT_AN_END || ((p)->before[end] <= (all) && GOES_BACK(p, end) && HAS_OPTIONS(p, end, data, from, oldest, n, all)))
#define ENDS_KNOWN(p, to, data, from, oldest, n, all) whichever(any_end, (int) (to) + 1, END_RIGHT(p, (size_t) any_end, data, from, oldest, n, all))
anything(any_option);
anything(any_end);

/* Four bytes at any place */
typedef struct {
	uint32_t x;
} __attribute__((packed, may_alias)) Any32;

INLINE uint32_t
load32(const uint8_t *p)
{
	return any_at((const Any32 *) p).x;
}

/* The place for the first three or all four of these bytes in a table */
INLINE uint32_t slot_of_3(uint32_t x) { return (x << 8) * 0x9e3779b1 >> (32 - PLACE_BITS); }
INLINE uint32_t slot_of_4(uint32_t x) { return x * 0x9e3779b1 >> (32 - PLACE_BITS); }

INLINE unsigned
same_16(vec here, const uint8_t *p)
{
	return __builtin_ctz(~wasm_i8x16_bitmask(wasm_i8x16_eq(here, wasm_v128_load(p))));
}

/* How many bytes at the place i are the same as those before by the distance? `here` has the
 * first ones. */
INLINE unsigned
same_length(vec here, const uint8_t *data, size_t i, size_t distance, unsigned most)
PROMISE(
	needs(i <= MOST_PLACES && most <= LONGEST && object(data, i + most + 2 * VECTOR) && distance >= 1 && distance <= i && HAS_BYTES(here, data, i))
	writes()
	gives(returned <= most && COPIES(data, i, i + returned, distance))
)
{
	const uint8_t *const p = data + i;
	/* The loop is much easier to prove with these two bytes than with places in the data. */
	only_proof(
		const _Bool seen = any_copied >= 0 && (size_t) any_copied >= i && (size_t) any_copied < i + most;
		const uint8_t byte = seen ? data[any_copied] : 0, before_it = seen ? data[any_copied - distance] : 0;
	)
	unsigned n = same_16(here, p - distance);
	if (n == VECTOR)
		for (; n < most; n += VECTOR)
		LOOP(
			writes(n)
			keeps(n >= VECTOR && n < most + VECTOR && (!seen || (size_t) any_copied >= i + n || byte == before_it))
			lessens(n < most ? most - n : 0)
		) {
			const unsigned more = same_16(wasm_v128_load(p + n), p + n - distance);
			if (more < VECTOR) {
				n += more;
				break;
			}
		}
	return n < most ? n : most;
}

INLINE Step
match_step(unsigned distance, unsigned length)
{
	const uint32_t x = distance - 1, high = 31 - __builtin_clz(x | 1);
	return (Step) { distance, length - SHORTEST, x < 2 ? x : 2 * high + (x >> (high - 1) & 1) };
}

INLINE void
remember_here(const Paths *p, const uint8_t *data, size_t i)
PROMISE(
	needs(object(p, sizeof(Paths)) && object(p->seen, sizeof(Seen)) && i < MOST_PLACES && object(data, i + 4))
	writes(whole(p->seen))
)
{
	const uint32_t x = load32(data + i), slot = slot_of_4(x);
	p->seen->earlier[i & 0xffff] = p->seen->four[slot];
	p->seen->four[slot] = p->seen->three[slot_of_3(x)] = i + 1;
}

/* Write the options for the place i, and return how many there are. Of two
 * that are equally long, only the nearer one can be the best. The longest one is `longest`. */
INLINE unsigned
options_at(const Paths *p, const uint8_t *data, size_t i, size_t oldest, unsigned most, unsigned unit, size_t row, Step *to, Step *longest)
PROMISE(
	needs(i < MOST_PLACES && oldest <= i && most >= 4 && most <= LONGEST)
	needs(object(p, sizeof(Paths)) && object(p->seen, sizeof(Seen)) && object(data, i + most + 2 * VECTOR) && object(to, PATH_OPTIONS * sizeof(Step)) && object(longest, sizeof(Step)))
	needs(unit >= 1 && unit <= 4 && row >= 1)
	writes(bytes(to, PATH_OPTIONS * sizeof(Step)), *longest)
	gives(returned <= PATH_OPTIONS && (returned == 0 || OPTION_RIGHT(*longest, i, data, oldest, i + most)) && OPTIONS_HERE(to, returned, i, data, oldest, i + most))
)
{
	const uint8_t *const at = data + i;
	const vec here = wasm_v128_load(at);
	const uint32_t x = load32(at);
	const unsigned enough = p->quick ? QUICK_ENOUGH : ENOUGH;
	unsigned count = 0, length = SHORTEST - 1, above = 0, best = 0;
#define ADD_OPTION(distance, n) do { \
	to[count] = match_step(distance, n); \
	if ((n) > best) { \
		best = (n); \
		*longest = to[count]; \
	} \
	count++; \
} while (0)
	if (i >= oldest + unit) {
		const unsigned n = same_length(here, data, i, unit, most);
		if (n >= SHORTEST) {
			ADD_OPTION(unit, n);
			length = n;
		}
	}
	if (i >= oldest + row && row <= 1 << 15) {
		above = same_length(here, data, i, row, most);
		if (above >= SHORTEST)
			ADD_OPTION(row, above);
	}
	if (best >= enough)
		return count;
	const size_t reach = i - oldest < 1 << 15 ? i - oldest : 1 << 15;
	const unsigned near = (i + 1 - any_at(&p->seen->three[slot_of_3(x)])) & 0xffff;
	if (near - 1 < reach) {
		const unsigned n = same_length(here, data, i, near, most);
		if (n > length && (near < row || n > above)) {
			ADD_OPTION(near, n);
			length = n;
		}
	}
	unsigned place = any_at(&p->seen->four[slot_of_4(x)]);
	for (int left = DEPTH; left && count < PATH_OPTIONS; left--)
	LOOP(
		writes(left, count, length, best, place, *longest, bytes(to, PATH_OPTIONS * sizeof(Step)))
		keeps(left >= 0 && left <= DEPTH && count <= PATH_OPTIONS && length >= SHORTEST - 1 && length <= most && best <= most)
		keeps(count == 0 ? best == 0 : OPTION_RIGHT(*longest, i, data, oldest, i + most))
		keeps(OPTIONS_HERE(to, count, i, data, oldest, i + most))
		lessens(left)
	) {
		const unsigned distance = (i + 1 - place) & 0xffff, least = distance > row && above > length ? above : length;
		if (distance - 1 >= reach || least >= most)
			break;
		place = any_at(&p->seen->earlier[(place - 1) & 0xffff]);
		/* Only a longer match can be better. So look at the end of that first. */
		const uint8_t *const last = at + (least > 3 ? least - 3 : 0);
		if (load32(last) != load32(last - distance))
			continue;
		const unsigned n = same_length(here, data, i, distance, most);
		if (n > least) {
			ADD_OPTION(distance, n);
			length = n;
			if (n >= enough)
				break;
		}
	}
#undef ADD_OPTION
	return count;
}

/* Is there a longer match than this one of `length` bytes? What comes at its end is rare: many
 * places have the same bytes as here, but only few also have the last one with those behind
 * it. */
INLINE unsigned
longer_option(const Paths *p, const uint8_t *data, size_t i, size_t oldest, unsigned most, unsigned length, Step *to)
PROMISE(
	needs(i < MOST_PLACES && oldest <= i && most >= 4 && most <= LONGEST)
	needs(object(p, sizeof(Paths)) && object(p->seen, sizeof(Seen)) && object(data, i + most + 2 * VECTOR) && object(to, sizeof(Step)))
	needs(length >= SHORTEST && length <= most)
	writes(*to)
	gives(returned <= 1)
	gives(!returned || (to->distance >= 1 && to->distance <= i - oldest && to->distance <= 1 << 15 && to->length + SHORTEST <= (int) most &&
		COPIES(data, i, i + to->length + SHORTEST, to->distance)))
)
{
	if (length + 4 > most)
		return 0;
	const uint8_t *const at = data + i;
	const vec here = wasm_v128_load(at);
	const uint32_t x = load32(at);
	const size_t reach = i - oldest < 1 << 15 ? i - oldest : 1 << 15;
	const size_t ends = i + length;
	unsigned found = 0, place = any_at(&p->seen->four[slot_of_4(load32(data + ends - 1))]);
	for (int left = DEPTH; left && length < most; left--)
	LOOP(
		writes(left, found, length, place)
		keeps(left >= 0 && left <= DEPTH && length >= SHORTEST && length <= most && found <= reach && (!found || COPIES(data, i, i + length, found)))
		lessens(left)
	) {
		const unsigned distance = (ends - place) & 0xffff;
		if (distance - 1 >= reach)
			break;
		place = any_at(&p->seen->earlier[(place - 1) & 0xffff]);
		if (at[length] != *(at - distance + length) || x != load32(at - distance))
			continue;
		const unsigned n = same_length(here, data, i, distance, most);
		if (n > length) {
			length = n;
			found = distance;
		}
	}
	if (!found)
		return 0;
	*to = match_step(found, length);
	return 1;
}

/* Another match can end anywhere in this one, which begins at i. Proof: z3 */
INLINE void
end_anywhere(const Paths *p, size_t i, Step match LISTED(const uint8_t *data, size_t from, size_t oldest, size_t n, size_t all))
PROMISE(
	needs(object(p, sizeof(Paths)) && STEPS(p) && OPTIONS(p) && from <= MOST_PLACES && n <= PATH_ROOM && object(data, from + n) && oldest <= from && i < n && all <= MOST_OPTIONS)
	needs(OPTION_RIGHT(match, from + i, data, oldest, from + n) && STEPS_RIGHT(p->steps, data, from, oldest, n) && ENDS_KNOWN(p, i, data, from, oldest, n, all))
	writes(whole(p->steps), whole(p->before))
	gives(STEPS_RIGHT(p->steps, data, from, oldest, n) && ENDS_KNOWN(p, i + LENGTH_OF(match) - 1, data, from, oldest, n, all) && p->before[i] == before(p->before[i]))
)
{
	const size_t length = match.length + SHORTEST;
	for (size_t k = 0; k < length; k++)
	LOOP(
		writes(k, whole(p->steps), whole(p->before))
		keeps(k <= length && STEPS_RIGHT(p->steps, data, from, oldest, n) && ENDS_KNOWN(p, i + (k ? k - 1 : 0), data, from, oldest, n, all) && p->before[i] == entered(p->before[i]))
		lessens(length - k)
	) {
		const size_t left = length - k;
		p->steps[i + k] = left < SHORTEST ? (Step) { 0 } : (Step) { match.distance, left - SHORTEST, match.symbol };
		only_proof(if (k) p->before[i + k] = NOT_AN_END;)
	}
}

/* A literal is right everywhere. Proof: z3 */
INLINE void
begin_steps(Step *steps, size_t n LISTED(const uint8_t *data, size_t from, size_t oldest))
PROMISE(
	needs(object(steps, PATH_ROOM * sizeof(Step)) && from <= MOST_PLACES && n <= PATH_ROOM && object(data, from + n) && oldest <= from)
	writes(whole(steps))
	gives(STEPS_RIGHT(steps, data, from, oldest, n))
)
{
	for (size_t i = 0; i < n; i++)
	LOOP(writes(i, whole(steps)) keeps(i <= n && STEPS_RIGHT(steps, data, from, oldest, i)) lessens(n - i))
		steps[i] = (Step) { 0 };
}

#ifdef CBMC
/* A fact for the proof: number k of the options here is right.
 * Proof: choose */
INLINE void
option_here(const Step *found, unsigned count, size_t i, const uint8_t *data, size_t oldest, size_t end, unsigned k)
PROMISE(
	needs(object(found, PATH_OPTIONS * sizeof(Step)) && end <= MOST_PLACES && object(data, end) && oldest <= i && i < end && k < count && count <= PATH_OPTIONS)
	needs(OPTIONS_HERE(found, count, i, data, oldest, end) && choose(any_here, k))
	writes()
	gives(OPTION_RIGHT(found[k], i, data, oldest, end))
)
{
	(void) found, (void) count, (void) i, (void) data, (void) oldest, (void) end, (void) k;
}
#endif

/* Find all options, and return how many there are. A match of at least REACH bytes (or QUICK_REACH) that is
 * close or easy to find is always taken. It is the only option then, and nobody looks at the
 * places inside of it. Proof: separate; z3 */
STEP size_t
find_options(const Paths *paths, const uint8_t *data, size_t from, size_t n, size_t oldest, unsigned unit, size_t row, size_t *searched)
PROMISE(
	needs(object(paths, sizeof(Paths)) && STEPS(paths) && OPTIONS(paths) && object(paths->seen, sizeof(Seen)) && n <= MOST_PLACES && object(data, n + 2 * VECTOR))
	needs(oldest <= from && from < n && n - from <= PATH_ROOM && unit >= 1 && unit <= 4 && row >= 1 && object(searched, sizeof(size_t)))
	writes(whole(paths->steps), whole(paths->options), whole(paths->counts), whole(paths->before), whole(paths->seen), *searched)
	gives(returned <= MOST_OPTIONS && paths->before[n - from] == returned && ENDS_KNOWN(paths, n - from, data, from, oldest, n - from, returned) && STEPS_RIGHT(paths->steps, data, from, oldest, n - from))
)
{
	/* With a copy, the compiler knows that no store changes these pointers. */
	const Paths own = *paths, *const p = &own;
	uint8_t *const counts = p->counts;
	const unsigned always = p->quick ? QUICK_REACH : REACH;
	size_t i = from, all = 0, looks = 0;
	Step found[PATH_OPTIONS], longest;
	begin_steps(p->steps, n - from LISTED(data, from, oldest));
	only_proof(p->before[0] = 0;)
	while (i + 4 <= n)
	LOOP(
		writes(i, all, looks, whole(p->steps), whole(p->options), whole(p->counts), whole(p->before), whole(p->seen), whole(found), longest)
		keeps(i >= from && i <= n && all <= MOST_OPTIONS)
		keeps(p->before[i - from] == all && ENDS_KNOWN(p, i - from, data, from, oldest, n - from, all) && STEPS_RIGHT(p->steps, data, from, oldest, n - from))
		lessens(n - i)
	) {
		const unsigned most = n - i < LONGEST ? n - i : LONGEST;
		unsigned count = all <= ALL_OPTIONS ? options_at(p, data, i, oldest, most, unit, row, found, &longest) : 0;
		if (count == 1 && all <= i - from + EARLY_OPTIONS && longest.length + SHORTEST < always)
			count += longer_option(p, data, i, oldest, most, longest.length + SHORTEST, found + 1);
		remember_here(p, data, i);
		if (!count || longest.length + SHORTEST < always) {
			only_proof(
				if (any_option >= 0 && (size_t) any_option >= all && (size_t) any_option < all + count)
					option_here(found, count, i, data, oldest, i + most, any_option - all);
			)
			if (count)
				memcpy(p->options + all, found, sizeof(found));
			counts[i++ - from] = count;
			looks++;
			all += count;
			only_proof(p->before[i - from] = all;)
			continue;
		}
		const size_t end = i + longest.length + SHORTEST;
		p->options[all++] = longest;
		counts[end - 1 - from] = JUMP;
		end_anywhere(p, i - from, longest LISTED(data, from, oldest, n - from, all));
		only_proof(p->before[end - from] = all;)
		/* The places at both ends are enough for later matches. */
		for (int k = 1; k < 8; k++) COUNTS(k, 8, whole(p->seen))
			remember_here(p, data, i + k);
		for (size_t k = end - 8; k < end && k + 4 <= n; k++) COUNTS(k, end, whole(p->seen))
			remember_here(p, data, k);
		i = end;
	}
	for (; i < n; i++)
	LOOP(
		writes(i, whole(p->counts), whole(p->before))
		keeps(i >= from && i <= n && p->before[i - from] == all && ENDS_KNOWN(p, i - from, data, from, oldest, n - from, all))
		lessens(n - i)
	) {
		counts[i - from] = 0;
		only_proof(p->before[i - from + 1] = all;)
	}
	*searched = looks;
	return all;
}

/* ---- The way ---- */

#ifdef CBMC
/* Facts for the proofs. The options in front of this place are where its number of them says.
 * Proof: choose; z3 */
INLINE void
goes_back(const Paths *p, size_t end, const uint8_t *data, size_t from, size_t oldest, size_t n, size_t all)
PROMISE(
	needs(object(p, sizeof(Paths)) && OPTIONS(p) && from <= MOST_PLACES && n <= PATH_ROOM && object(data, from + n) && oldest <= from && end >= 1 && end <= n && all <= MOST_OPTIONS && p->before[end] <= all)
	needs(ENDS_KNOWN(p, n, data, from, oldest, n, all) && choose(any_end, end))
	writes()
	gives(GOES_BACK(p, end))
)
{
	(void) p, (void) end, (void) data, (void) from, (void) oldest, (void) n, (void) all;
}

/* This is one of the options for the byte in front of that place.
 * Proof: choose */
INLINE void
option_there(const Paths *p, size_t end, size_t i, const uint8_t *data, size_t from, size_t oldest, size_t n, size_t all)
PROMISE(
	needs(object(p, sizeof(Paths)) && OPTIONS(p) && from <= MOST_PLACES && n <= PATH_ROOM && object(data, from + n) && oldest <= from && end >= 1 && end <= n && all <= MOST_OPTIONS && p->before[end] <= all)
	needs(p->counts[end - 1] != JUMP && i >= p->before[end - 1] && i < p->before[end])
	needs(ENDS_KNOWN(p, n, data, from, oldest, n, all) && choose(any_end, end) && choose(any_option, i))
	writes()
	gives(OPTION_RIGHT(p->options[i], from + end - 1, data, oldest, from + n))
)
{
	(void) p, (void) end, (void) i, (void) data, (void) from, (void) oldest, (void) n, (void) all;
}
#endif

/* The price of the cheapest way from place i, with the choice for the first step in its low bits: a literal, or one of these
 * matches. Each can also be up to three bytes shorter, or have only 3 to 6 bytes, and `short_ones` has the prices of these. Proof: any-loads */
INLINE uint32_t
cheapest(const Paths *p, size_t i, size_t first, unsigned count, uint32_t literal, const Prices *prices, vec short_ones)
PROMISE(
	needs(object(p, sizeof(Paths)) && object(p->options, OPTION_ROOM * sizeof(Step)) && object(p->best, 4 * BEST_ROOM) && object(prices, sizeof(Prices)) && i < PATH_ROOM && count <= PATH_OPTIONS && first <= MOST_OPTIONS - count)
	writes()
)
{
	const vec ends = wasm_i32x4_const(0, 1, 2, 3);
	const uint32_t *const best = p->best + i;
	vec least = wasm_i32x4_splat(literal + LITERAL);
	for (unsigned k = 0; k < count; k++) COUNTS(k, count, least) {
		const Step s = any_at(&p->options[first + k]);
		const unsigned shorter = s.length;   /* by three bytes */
		const vec distance = wasm_i32x4_splat(any_at(&prices->distances[s.symbol % (DISTANCES + 2)]) + 8 * k);
		const vec long_ones = wasm_i32x4_add(wasm_v128_load(prices->lengths + shorter), ends);
		least = wasm_i32x4_min(least, wasm_i32x4_add(wasm_i32x4_add(distance, long_ones), wasm_v128_load(best + shorter)));
		if (shorter > SHORTEST)
			least = wasm_i32x4_min(least, wasm_i32x4_add(wasm_i32x4_add(distance, short_ones), wasm_v128_load(best + SHORTEST)));
	}
	least = wasm_i32x4_min(least, swap_halves(least));
	least = wasm_i32x4_min(least, wasm_i32x4_shuffle(least, least, 1, 0, 3, 2));
	return wasm_i32x4_extract_lane(least, 0);
}

/* The prices in a long match that ends at `end`: from each place, it goes on to that. Proof: any-loads */
INLINE void
price_inside(uint32_t *best, size_t start, size_t length, uint32_t price, const Prices *prices)
PROMISE(
	needs(object(best, 4 * BEST_ROOM) && object(prices, sizeof(Prices)) && start <= PATH_ROOM && length >= QUICK_REACH && length <= LONGEST)
	writes(bytes(best, 4 * BEST_ROOM))
)
{
	const vec behind = wasm_i32x4_splat(price);
	for (unsigned k = 0; k < length; k += 4)
	LOOP(writes(k, bytes(best, 4 * BEST_ROOM)) keeps(k < length + 4) lessens(length + 4 - k)) {
		const unsigned now = k < length - 4 ? k : length - 4;
		wasm_v128_store(best + start + now, wasm_i32x4_add(behind, wasm_v128_load(prices->down + LONGEST - length + now)));
	}
}

/* Choose the cheapest step for each place. Proof: z3 */
STEP void
choose_steps(const Paths *paths, const uint8_t *data, size_t n, size_t options, const Prices *prices LISTED(const uint8_t *window, size_t from, size_t oldest))
PROMISE(
	needs(object(paths, sizeof(Paths)) && STEPS(paths) && OPTIONS(paths) && object(paths->best, 4 * BEST_ROOM) && object(prices, sizeof(Prices)))
	needs(n >= 1 && n <= PATH_ROOM && from <= MOST_PLACES && object(window, from + n) && points(data, window + from) && oldest <= from && options <= MOST_OPTIONS)
	needs(paths->before[n] == options && ENDS_KNOWN(paths, n, window, from, oldest, n, options) && STEPS_RIGHT(paths->steps, window, from, oldest, n))
	writes(whole(paths->steps), whole(paths->best))
	gives(STEPS_RIGHT(paths->steps, window, from, oldest, n))
)
{
	/* With a copy, the compiler knows that no store changes these pointers. */
	const Paths own = *paths, *const p = &own;
	uint32_t *const best = p->best;
	best[n] = 0;
	best[n + 1] = best[n + 2] = best[n + 3] = NEVER;
	uint32_t next = 0;
	const vec short_ones = wasm_i32x4_add(wasm_v128_load(prices->lengths + SHORTEST), wasm_i32x4_const(4, 5, 6, 7));
	only_proof(const size_t all = options;)
	for (size_t i = n; i--;)
	LOOP(
		writes(i, options, next, whole(p->steps), whole(p->best))
		keeps(i <= n && options <= all && p->before[i] == options && STEPS_RIGHT(p->steps, window, from, oldest, n))
		lessens(i)
	) {
		const uint32_t literal = next + any_at(&prices->literals[any_at(&data[i])]);
		const unsigned count = p->counts[i];
		only_proof(goes_back(p, i + 1, window, from, oldest, n, all);)
		if (!count) {
			best[i] = next = literal;
			p->steps[i] = (Step) { 0 };
			continue;
		}
		if (count == JUMP) {
			/* The steps inside of it are right already. */
			const Step s = p->options[--options];
			const size_t length = s.length + SHORTEST, start = i + 1 - length;
			price_inside(best, start, length, next + any_at(&prices->distances[s.symbol % (DISTANCES + 2)]), prices);
			/* The last two bytes are too short for a match. */
			best[i] = literal;
			best[i - 1] = literal + any_at(&prices->literals[any_at(&data[i - 1])]);
			next = any_at(&best[start]);
			i = start;
			continue;
		}
		options -= count;
		const uint32_t price = cheapest(p, i, options, count, literal, prices, short_ones), choice = price % CHOICES, k = choice / 8, lane = choice % 8;
		only_proof(
			if (k < count)
				option_there(p, i + 1, options + k, window, from, oldest, n, all);
		)
		const Step s = p->options[options + k];
		/* A literal has the number of an option that isn't there. Only a length that isn't possible could be too large here, and
		 * its price is NEVER. */
		const unsigned length = lane < 4 ? s.length + lane - SHORTEST : lane - 4;
		p->steps[i] = k >= count || length > s.length ? (Step) { 0 } : (Step) { s.distance, length, s.symbol };
		best[i] = next = price - choice;
	}
}

/* Proof: any-loads */
static void
count_steps(const Paths *p, const uint8_t *data, size_t n, Uses *u)
PROMISE(needs(object(p, sizeof(Paths)) && STEPS(p) && n <= PATH_ROOM && object(data, n) && object(u, sizeof(Uses))) writes(*u))
{
	*u = (Uses) { 0 };
	for (size_t i = 0; i < n;)
	LOOP(writes(i, *u) lessens(i < n ? n - i : 0)) {
		const Step s = any_at(&p->steps[i]);
		if (s.distance) {
			u->lengths[s.length]++;
			u->distances[s.symbol % (DISTANCES + 2)]++;
		}
		else
			u->literals[any_at(&data[i])]++;
		i += step_length(&s);
	}
}

void
forget_places(Paths *p)
{
	memset(p->seen->three, 0, sizeof(p->seen->three));
	memset(p->seen->four, 0, sizeof(p->seen->four));
	/* Nobody looks at the others. */
	p->seen->earlier[0xffff] = 0;
}

/* Most bytes will be in matches of all kinds. */
static void
expect_any(Uses *uses, const uint8_t *data, size_t n)
PROMISE(needs(object(uses, sizeof(Uses)) && n <= PATH_ROOM && object(data, n)) writes(*uses))
{
	*uses = (Uses) { 0 };
	count_bytes(uses->literals, data, n, 1);
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, *uses) {
		int more;
		uses->literals[i] /= 8;
		(void) length_symbol(i, &more);
		/* The first length of each symbol stands for all of them. */
		uses->lengths[i] = i & ((1 << more) - 1) ? 0 : n / 464 + 1;
	}
	for (int i = 0; i < DISTANCES; i++) COUNTS(i, DISTANCES, *uses)
		uses->distances[i] = 1;
}

/* Proof: z3 */
size_t
find_part(Paths *p, const uint8_t *data, size_t from, size_t to, size_t oldest, unsigned unit, size_t row, Uses *uses, int known)
{
	size_t searched;
	const size_t n = to - from, options = find_options(p, data, from, to, oldest, unit, row, &searched);
	/* choose_steps() also loads prices that it hasn't written yet, for matches that are too
	 * short. Their own price is NEVER, but the sum must not be too large for a lane. */
	memset(p->best, 0, n * sizeof(*p->best));
	if (!known)
		expect_any(uses, data + from, n);
	const int rounds = p->quick ? 1 : n > SHORT_DATA ? ROUNDS - 1 : ROUNDS;
	for (int round = 0; round < rounds; round++)
	LOOP(
		writes(round, *uses, whole(p->steps), whole(p->best))
		keeps(round >= 0 && round <= rounds && STEPS_RIGHT(p->steps, data, from, oldest, n))
		lessens(rounds - round)
	) {
		Prices prices;
		find_prices(&prices, uses);
		choose_steps(p, data + from, n, options, &prices LISTED(data, from, oldest));
		if (round < rounds - 1)
			count_steps(p, data + from, n, uses);
	}
	return searched;
}

void
find_path(Paths *p, const uint8_t *data, size_t n, unsigned unit, size_t row, Uses *uses)
{
	forget_places(p);
	(void) find_part(p, data, 0, n, 0, unit, row, uses, 0);
}
