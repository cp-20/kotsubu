/* Follow one frequency through a batch, independently of the
 * choice of a token. Unsigned subtraction gives the increase even
 * across a wrap. It cannot exceed the size of this batch. */
#pragma once

anything(any_counted_token);
#define TALLY_KIND(t, i, shift) ((uint32_t) (t)[i] >> (shift))
#define TALLY_MATCH(t, i, shift) (TALLY_KIND(t, i, shift) == KIND_WATCH)
#define TALLY_USED(t, n, shift, at) (((unsigned) any_counted_token >= (unsigned) (n) || \
	!TALLY_MATCH(t, any_counted_token, shift) || (at) >= any_counted_token))
#define TALLY_SLOT(t, n, shift, at, amount) ((at) >= -1 && (at) < (n) && \
	((at) == -1 ? (amount) == 0 : (amount) != 0 && TALLY_MATCH(t, at, shift)) && TALLY_USED(t, n, shift, at))
#define TALLY_CHECK(t, n, shift, at, amount) ((amount) <= (uint32_t) (n) && TALLY_SLOT(t, n, shift, at, amount))

#ifdef VALUES
#define TALLY_GIVES(t, n, shift, at, counts) \
	gives(TALLY_CHECK(before(t), before(n), shift, at, (counts)[KIND_WATCH] - before((counts)[KIND_WATCH])))
#else
#define TALLY_GIVES(t, n, shift, at, counts)
#endif

#define TALLY_START() \
	const uint32_t was = counts[KIND_WATCH]; \
	uint32_t hits = 0; \
	int latest = -1
#define TALLY_NEXT(i) \
	if (TALLY_MATCH(t_began, all - n + (i), expected)) { hits++; latest = all - n + (i); }
#define TALLY_LOOP(size) \
	writes(n, t, bytes(counts, 4 * KINDS), latest, hits) \
	keeps(n >= 0 && n <= all && WALKED(t, (size) * (all - n))) \
	keeps(counts[KIND_WATCH] == was + hits && TALLY_CHECK(t_began, all - n, expected, latest, hits)) \
	lessens(n)
