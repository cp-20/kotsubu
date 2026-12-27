#include "deflate-paths.h"

/* First, find everything that could be a match. Then go from the end of the data to its start:
 * the cheapest way from one place is its own cheapest step and the cheapest way from there.
 * What a step costs follows from how often it is used, which is only known afterwards. So
 * the first round assumes something, and the others use the numbers of the one before. */

enum {
	DEPTH = 4,                     /* places with the same four bytes that are compared */
	ENOUGH = 12,                   /* After such a match, there is no need for others. */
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
_Static_assert(MOST_PRICE < NEVER, "NEVER is more than any way costs.");
_Static_assert(NEVER + (int64_t) MOST_PRICE + 64 * SHARE * CHOICES < INT32_MAX, "All sums fit into a lane.");

typedef struct {
	uint32_t literals[LITERALS], distances[DISTANCES + 2];
	uint32_t lengths[LONGEST + 1 + 3];
	uint32_t down[LONGEST];        /* the prices of LONGEST, of one less, and so on */
} Prices;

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
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, whole(p))
		p->literals[i] = CHOICES * price_of(all, u->literals[i]);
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

/* The vector has the 16 bytes from this place on. The proofs look at one of them. */
#define HAS_BYTES(v, data, i) whichever(any_copied, 1 << 30, (size_t) any_copied < (i) || (size_t) any_copied >= (i) + VECTOR || \
	LANE(v, (size_t) any_copied - (i)) == (data)[any_copied])
#define LANE(v, n) ((n) < 4 ? LANE_4(v, 0, n) : (n) < 8 ? LANE_4(v, 4, (n) - 4) : (n) < 12 ? LANE_4(v, 8, (n) - 8) : LANE_4(v, 12, (n) - 12))
#define LANE_4(v, i, n) ((n) == 0 ? (v).b[i] : (n) == 1 ? (v).b[(i) + 1] : (n) == 2 ? (v).b[(i) + 2] : (v).b[(i) + 3])

/* How many bytes at the place i are the same as those before by the distance? `here` has the
 * first ones. */
INLINE unsigned
same_length(vec here, const uint8_t *data, size_t i, size_t distance, unsigned most)
PROMISE(
	needs(object(data, PATH_DATA) && i <= PATH_ROOM && distance >= 1 && distance <= i && most <= PATH_ROOM - i && HAS_BYTES(here, data, i))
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
remember_here(Paths *p, const uint8_t *data, size_t i)
PROMISE(
	needs(object(p, sizeof(Paths)) && object(data, PATH_DATA) && i < PATH_ROOM)
	writes(bytes(p->three, sizeof(p->three)), bytes(p->four, sizeof(p->four)), bytes(p->earlier, sizeof(p->earlier)))
)
{
	const uint32_t x = load32(data + i), slot = slot_of_4(x);
	p->earlier[i & 0xffff] = p->four[slot];
	p->four[slot] = p->three[slot_of_3(x)] = i + 1;
}

/* Write the options for the place i, and return how many there are. Of two
 * that are equally long, only the nearer one can be the best. The longest one is `longest`. */
INLINE unsigned
options_at(const Paths *p, const uint8_t *data, size_t i, unsigned most, unsigned unit, size_t row, Step *to, Step *longest)
PROMISE(
	needs(object(p, sizeof(Paths)) && object(data, PATH_DATA) && object(to, PATH_OPTIONS * sizeof(Step)) && object(longest, sizeof(Step)))
	needs(i < PATH_ROOM && most >= 4 && most <= LONGEST && most <= PATH_ROOM - i && unit >= 1 && unit <= 4 && row >= 1)
	writes(bytes(to, PATH_OPTIONS * sizeof(Step)), *longest)
	gives(returned <= PATH_OPTIONS && (returned == 0 || longest->length + SHORTEST <= (int) most))
)
{
	const uint8_t *const at = data + i;
	const vec here = wasm_v128_load(at);
	const uint32_t x = load32(at);
	unsigned count = 0, length = SHORTEST - 1, above = 0, best = 0;
#define ADD_OPTION(distance, n) do { \
	to[count] = match_step(distance, n); \
	if ((n) > best) { \
		best = (n); \
		*longest = to[count]; \
	} \
	count++; \
} while (0)
	if (i >= unit) {
		const unsigned n = same_length(here, data, i, unit, most);
		if (n >= SHORTEST) {
			ADD_OPTION(unit, n);
			length = n;
		}
	}
	if (i >= row && row <= 1 << 15) {
		above = same_length(here, data, i, row, most);
		if (above >= SHORTEST)
			ADD_OPTION(row, above);
	}
	if (best >= ENOUGH)
		return count;
	const size_t reach = i < 1 << 15 ? i : 1 << 15;
	const unsigned near = (i + 1 - any_at(&p->three[slot_of_3(x)])) & 0xffff;
	if (near - 1 < reach) {
		const unsigned n = same_length(here, data, i, near, most);
		if (n > length && (near < row || n > above)) {
			ADD_OPTION(near, n);
			length = n;
		}
	}
	unsigned place = any_at(&p->four[slot_of_4(x)]);
	for (int left = DEPTH; left && count < PATH_OPTIONS; left--)
	LOOP(
		writes(left, count, length, best, place, *longest, bytes(to, PATH_OPTIONS * sizeof(Step)))
		keeps(left >= 0 && left <= DEPTH && count <= PATH_OPTIONS && length >= SHORTEST - 1 && length <= most && best <= most)
		keeps(count == 0 ? best == 0 : longest->length + SHORTEST <= (int) most)
		lessens(left)
	) {
		const unsigned distance = (i + 1 - place) & 0xffff, least = distance > row && above > length ? above : length;
		if (distance - 1 >= reach || least >= most)
			break;
		place = any_at(&p->earlier[(place - 1) & 0xffff]);
		/* Only a longer match can be better. So look at the end of that first. */
		const uint8_t *const last = at + (least > 3 ? least - 3 : 0);
		if (load32(last) != load32(last - distance))
			continue;
		const unsigned n = same_length(here, data, i, distance, most);
		if (n > least) {
			ADD_OPTION(distance, n);
			length = n;
			if (n >= ENOUGH)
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
longer_option(const Paths *p, const uint8_t *data, size_t i, unsigned most, unsigned length, Step *to)
PROMISE(
	needs(object(p, sizeof(Paths)) && object(data, PATH_DATA) && object(to, sizeof(Step)))
	needs(i < PATH_ROOM && most >= 4 && most <= LONGEST && most <= PATH_ROOM - i && length >= SHORTEST && length <= most)
	writes(*to)
	gives(returned <= 1)
	gives(!returned || (to->distance >= 1 && to->distance <= i && to->distance <= 1 << 15 && to->length + SHORTEST <= (int) most &&
		COPIES(data, i, i + to->length + SHORTEST, to->distance)))
)
{
	if (length + 4 > most)
		return 0;
	const uint8_t *const at = data + i;
	const vec here = wasm_v128_load(at);
	const uint32_t x = load32(at);
	const size_t reach = i < 1 << 15 ? i : 1 << 15;
	const size_t ends = i + length;
	unsigned found = 0, place = any_at(&p->four[slot_of_4(load32(data + ends - 1))]);
	for (int left = DEPTH; left && length < most; left--)
	LOOP(
		writes(left, found, length, place)
		keeps(left >= 0 && left <= DEPTH && length >= SHORTEST && length <= most && found <= reach && (!found || COPIES(data, i, i + length, found)))
		lessens(left)
	) {
		const unsigned distance = (ends - place) & 0xffff;
		if (distance - 1 >= reach)
			break;
		place = any_at(&p->earlier[(place - 1) & 0xffff]);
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

/* Find all options, and return how many there are. A match of at least REACH bytes that is
 * close or easy to find is always taken. It is the only option then, and nobody looks at the
 * places inside of it. */
STEP size_t
find_options(Paths *p, const uint8_t *data, size_t n, unsigned unit, size_t row)
PROMISE(
	needs(object(p, sizeof(Paths)) && object(data, PATH_DATA) && n >= 1 && n <= PATH_ROOM && unit >= 1 && unit <= 4 && row >= 1)
	writes(whole(p))
	gives(returned <= ALL_OPTIONS + PATH_OPTIONS)
)
{
	size_t i = 0, all = 0;
	Step found[PATH_OPTIONS], longest;
	memset(p->three, 0, sizeof(p->three));
	memset(p->four, 0, sizeof(p->four));
	/* Nobody looks at the others. */
	p->earlier[0xffff] = 0;
	while (i + 4 <= n)
	LOOP(
		writes(i, all, whole(p), whole(found), longest)
		keeps(i <= n && all <= ALL_OPTIONS + PATH_OPTIONS)
		lessens(n - i)
	) {
		const unsigned most = n - i < LONGEST ? n - i : LONGEST;
		unsigned count = all <= ALL_OPTIONS ? options_at(p, data, i, most, unit, row, found, &longest) : 0;
		if (count == 1 && all <= i + EARLY_OPTIONS && longest.length + SHORTEST < REACH)
			count += longer_option(p, data, i, most, longest.length + SHORTEST, found + 1);
		remember_here(p, data, i);
		if (!count || longest.length + SHORTEST < REACH) {
			if (count)
				memcpy(p->options + all, found, sizeof(found));
			p->counts[i++] = count;
			all += count;
			continue;
		}
		const size_t end = i + longest.length + SHORTEST;
		p->options[all++] = longest;
		p->counts[end - 1] = JUMP;
		/* Another match can end anywhere in this one. */
		for (size_t k = 0; k < end - i; k++) COUNTS(k, end - i, whole(p)) {
			const size_t left = end - i - k;
			p->steps[i + k] = left < SHORTEST ? (Step) { 0 } : (Step) { longest.distance, left - SHORTEST, longest.symbol };
		}
		/* The places at both ends are enough for later matches. */
		for (int k = 1; k < 8; k++) COUNTS(k, 8, whole(p))
			remember_here(p, data, i + k);
		for (size_t k = end - 8; k < end && k + 4 <= n; k++) COUNTS(k, end, whole(p))
			remember_here(p, data, k);
		i = end;
	}
	for (; i < n; i++) COUNTS(i, n, whole(p))
		p->counts[i] = 0;
	return all;
}

/* ---- The way ---- */

/* Choose the cheapest step for each place. A match can also be up to three bytes shorter, or
 * have only 3 to 6 bytes. Proof: any-loads */
STEP void
choose_steps(Paths *p, const uint8_t *data, size_t n, size_t options, const Prices *prices)
PROMISE(
	needs(object(p, sizeof(Paths)) && object(data, PATH_DATA) && object(prices, sizeof(Prices)))
	needs(n >= 1 && n <= PATH_ROOM && options <= ALL_OPTIONS + PATH_OPTIONS)
	writes(bytes(p->steps, sizeof(p->steps)), bytes(p->best, sizeof(p->best)))
)
{
	const vec ends = wasm_i32x4_const(0, 1, 2, 3);
	const vec short_ones = wasm_i32x4_add(wasm_v128_load(prices->lengths + SHORTEST), wasm_i32x4_const(4, 5, 6, 7));
	uint32_t *const best = p->best;
	best[n] = 0;
	best[n + 1] = best[n + 2] = best[n + 3] = NEVER;
	uint32_t next = 0;
	/* All numbers from the tables are limited here, although find_options() wrote right ones. */
	for (size_t i = n; i--;)
	LOOP(
		writes(i, options, next, bytes(p->steps, sizeof(p->steps)), bytes(p->best, sizeof(p->best)))
		keeps(i <= n && options <= entered(options))
		lessens(i)
	) {
		const uint32_t literal = next + any_at(&prices->literals[any_at(&data[i])]);
		const unsigned count = any_at(&p->counts[i]);
		if (!count) {
			best[i] = next = literal;
			p->steps[i] = (Step) { 0 };
			continue;
		}
		if (count == JUMP) {
			options -= options > 0;
			const Step s = any_at(&p->options[options]);
			const unsigned length = s.length + SHORTEST > REACH ? s.length + SHORTEST : REACH;
			const size_t start = i + 1 > length ? i + 1 - length : 0;
			const vec behind = wasm_i32x4_splat(next + any_at(&prices->distances[s.symbol % (DISTANCES + 2)]));
			for (unsigned k = 0; k < length; k += 4)
			LOOP(writes(k, bytes(p->best, sizeof(p->best))) keeps(k < length + 4) lessens(length + 4 - k)) {
				const unsigned now = k < length - 4 ? k : length - 4;
				wasm_v128_store(best + start + now, wasm_i32x4_add(behind, wasm_v128_load(prices->down + LONGEST - length + now)));
			}
			/* The last two bytes are too short for a match. */
			if (i) {
				best[i] = literal;
				best[i - 1] = literal + any_at(&prices->literals[any_at(&data[i - 1])]);
			}
			next = any_at(&best[start]);
			i = start;
			continue;
		}
		options = options > count ? options - count : 0;
		const Step *const from = p->options + options;
		vec least = wasm_i32x4_splat(literal + LITERAL);
		for (unsigned k = 0; k < count; k++) COUNTS(k, count, least) {
			const Step s = any_at(&from[k]);
			const unsigned shorter = s.length;   /* by three bytes */
			const vec distance = wasm_i32x4_splat(any_at(&prices->distances[s.symbol % (DISTANCES + 2)]) + 8 * k);
			const vec long_ones = wasm_i32x4_add(wasm_v128_load(prices->lengths + shorter), ends);
			least = wasm_i32x4_min(least, wasm_i32x4_add(wasm_i32x4_add(distance, long_ones), wasm_v128_load(best + i + shorter)));
			if (shorter > SHORTEST)
				least = wasm_i32x4_min(least, wasm_i32x4_add(wasm_i32x4_add(distance, short_ones), wasm_v128_load(best + i + SHORTEST)));
		}
		least = wasm_i32x4_min(least, swap_halves(least));
		least = wasm_i32x4_min(least, wasm_i32x4_shuffle(least, least, 1, 0, 3, 2));
		const uint32_t price = wasm_i32x4_extract_lane(least, 0), choice = price % CHOICES, k = choice / 8, lane = choice % 8;
		Step s = any_at(&from[k < count ? k : 0]);
		s.length = lane < 4 ? s.length + lane - SHORTEST : lane - 4;
		p->steps[i] = choice == LITERAL ? (Step) { 0 } : s;
		best[i] = next = price - choice;
	}
}

/* Proof: any-loads */
static void
count_steps(const Paths *p, const uint8_t *data, size_t n, Uses *u)
PROMISE(needs(object(p, sizeof(Paths)) && object(data, PATH_DATA) && n <= PATH_ROOM && object(u, sizeof(Uses))) writes(*u))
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
find_path(Paths *p, const uint8_t *data, size_t n, unsigned unit, size_t row, Uses *uses)
{
	const size_t options = find_options(p, data, n, unit, row);
	/* choose_steps() also loads prices that it hasn't written yet, for matches that are too
	 * short. Their own price is NEVER, but the sum must not be too large for a lane. */
	memset(p->best, 0, n * sizeof(*p->best));
	/* Most bytes will be in matches of all kinds. */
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
	const int rounds = n > SHORT_DATA ? ROUNDS - 1 : ROUNDS;
	for (int round = 0; round < rounds; round++) COUNTS(round, rounds, *uses, bytes(p->steps, sizeof(p->steps)), bytes(p->best, sizeof(p->best))) {
		Prices prices;
		find_prices(&prices, uses);
		choose_steps(p, data, n, options, &prices);
		if (round < rounds - 1)
			count_steps(p, data, n, uses);
	}
}
