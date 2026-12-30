/* What the marks in deflate-parts.c mean in the list of deflate.c. */
#pragma once
#include "list.h"

/* end_block has checked STANDS_FOR on the whole list. Keep the prefix
 * positions and the end of the last run while the list is partitioned. */
#define CUT_INPUT(b, base, stop) ((stop) <= LAST_PLACE && (b)->run <= (stop) && \
	TILED((b)->list, (b)->count, (stop) - (b)->run, (b)->literal_count - (b)->run) && \
	((b)->count ? (b)->list[0].place : (stop) - (b)->run) == (base) && \
	((b)->count ? (b)->list[0].literal : (b)->literal_count - (b)->run) == 0)

/* The join at every sequence implies the order of the two ends. cut_fits
 * instantiates that fact for the first one, even if the window is gone. */
#define CUT_LIST(b, base, stop) ((base) <= (stop) && CUT_INPUT(b, base, stop))
#define CUT_SOURCE(b) (CUT_LIST(b, base, finish) && (!from || n == finish - base))
#define RUN_LENGTH(b, m) ((m)->sequence < (b)->count ? (b)->list[(m)->sequence].literals : (b)->run)
#define RUN_PLACE(b, m) ((m)->sequence < (b)->count ? (b)->list[(m)->sequence].place : finish - (b)->run)
#define RUN_LITERAL(b, m) ((m)->sequence < (b)->count ? (b)->list[(m)->sequence].literal : (b)->literal_count - (b)->run)

/* The cut can be anywhere in the next run, even between two literals.
 * bytes counts bytes of the input, so it includes the lengths of matches. */
#define CUT_AT(b, m) (MARKED(b, m) && (m)->bytes <= finish - base && (m)->taken <= RUN_LENGTH(b, m) && \
	(m)->taken <= (m)->literal && (m)->literal - (m)->taken == RUN_LITERAL(b, m) && \
	(m)->taken <= (m)->bytes && base + (m)->bytes - (m)->taken == RUN_PLACE(b, m))
#define CUT_LAST(b, m) ((m)->sequence == (b)->count && (m)->literal == (b)->literal_count && \
	(m)->taken == (b)->run && (m)->bytes == finish - base)
#define CUT_SAME(a, b) ((a)->sequence == (b)->sequence && (a)->literal == (b)->literal && (a)->bytes == (b)->bytes && (a)->taken == (b)->taken)
#define CUT_AFTER(a, z) ((a)->sequence <= (z)->sequence && (a)->literal <= (z)->literal && (a)->bytes <= (z)->bytes && \
	((a)->sequence == (z)->sequence ? (a)->taken <= (z)->taken : (a)->literal <= (z)->literal - (z)->taken))
#define CUT_PART(b, p) (CUT_AT(b, &(p)->start) && CUT_AT(b, &(p)->end) && CUT_AFTER(&(p)->start, &(p)->end))

/* The next part begins at precisely the end supplied to the preceding call.
 * There is no input pointer when the original bytes have left the window. */
#define SENT_TO(c, m) ((c)->literal == (m)->literal && (c)->sequence == (m)->sequence && (!(from) || (c)->bytes == (m)->bytes))
#define NEXT_CUT(b, p) (CUT_PART(b, p) && SENT_TO(sent, &(p)->start) && !sent->last)
#define CUT_SENT(b, p) (SENT_TO(sent, &(p)->end) && sent->calls == before(sent->calls) + 1 && sent->last == last && \
	sent->list == (b)->list && sent->literals == (b)->literals && sent->first == (p)->start.sequence && sent->first_literal == (p)->start.literal && \
	sent->run == (p)->end.taken - ((p)->start.sequence == (p)->end.sequence ? (p)->start.taken : 0) && \
	sent->opening == ((p)->start.sequence == (p)->end.sequence ? sent->run : RUN_LENGTH(b, &(p)->start) - (p)->start.taken) && \
	((from) ? sent->input == (from) + (p)->start.bytes && sent->size == (p)->end.bytes - (p)->start.bytes : sent->input == NULL))
#define STARTED_AT(p, m) ((p)->start.sequence == before((m).sequence) && (p)->start.literal == before((m).literal) && \
	(p)->start.bytes == before((m).bytes) && (p)->start.taken == before((m).taken))
#define CUT_FOLLOWS(p) ((sent->calls == before(sent->calls) && STARTED_AT(p, (p)->start)) || \
	(sent->calls == before(sent->calls) + 1 && STARTED_AT(p, (p)->end) && \
	sent->first == before((p)->start.sequence) && sent->first_literal == before((p)->start.literal)))

#define CUT_MOVES(p, old) ((p)->sequence >= old((p)->sequence) && (p)->literal >= old((p)->literal) && (p)->bytes >= old((p)->bytes) && \
	((p)->sequence == old((p)->sequence) ? old((p)->taken) <= (p)->taken : old((p)->literal) <= (p)->literal - (p)->taken))
