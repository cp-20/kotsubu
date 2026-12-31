/* A new coefficient can require three codes for runs of sixteen
 * zeros and one code for the remaining zeros and the sign. After
 * each code come the last bits of the entries passed by that code. */
#pragma once

anything(any_new_part);
#define NEW_PART (any_new_part & 3)
#define NEW_SKIP(l, start, stop) (GAP_FROM(l, start, (stop) + 1, 0) & 63)
#define NEW_RUNS(l, start, stop) (NEW_SKIP(l, start, stop) / 16)
#define NEW_SIGN(l, stop) ((l)->level[stop] > 0 ? 1u : 0u)
#define NEW_SYMBOL(l, start, stop, k) ((k) < NEW_RUNS(l, start, stop) ? 240u << 23 : \
	(unsigned) (16 * (NEW_SKIP(l, start, stop) % 16) + 1) << 23 | NEW_SIGN(l, stop))

typedef struct {
	int first, stop, token;
} NewPart;

#define NEW_AFTER(p) ((p).token + 1 + LAST_BITS((p).first, (p).stop))
#define NEW_SECTION(t, l, start, last, count, p) (NEW_PART > NEW_RUNS(l, start, last) || ( \
	(p).first >= (start) && (p).first <= (p).stop && (p).stop <= (last) && \
	(p).token >= 0 && NEW_AFTER(p) <= (count) && \
	(NEW_PART || ((p).first == (start) && (p).token == 0)) && \
	(NEW_PART < NEW_RUNS(l, start, last) ? NEW_AFTER(p) < (count) : ((p).stop == (last) && NEW_AFTER(p) == (count))) && \
	(t)[(p).token] == NEW_SYMBOL(l, start, last, NEW_PART) && \
	LAST_SEQUENCE((t) + (p).token + 1, l, (p).first, (p).stop, (p).stop, LAST_BITS((p).first, (p).stop))))

/* Save the boundaries for an arbitrary part. Every call writes its
 * payload immediately after the right symbol, starting with the
 * first entry not covered by an earlier call. */
#define put_last_bits(out_, list_, begin_, end_) ({ \
	__CPROVER_assert((out_) == t + written + 1 && n == written + 1 && (list_) == l && \
		(begin_) == first_bit && (end_) == last_bit && first_bit <= last_bit && last_bit <= to && \
		t[written] == NEW_SYMBOL(l, start, to, part), "the next group of last bits follows its run or sign"); \
	const int raw_ = put_last_bits(out_, list_, begin_, end_); \
	if (part == NEW_PART) *record = (NewPart) { first_bit, last_bit, written }; \
	++part; first_bit = last_bit; written += 1 + raw_; \
	raw_; \
})
