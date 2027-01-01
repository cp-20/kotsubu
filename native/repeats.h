/* Which columns of a new row are the same as in one above it, because all source rows since then are equal there?
 * Screenshots have many such columns, also beside text. resize.c neither adds them up nor divides them again.
 *
 * Equal rows give equal sums only if their weights have the same total, and if no product is rounded. The caller looks
 * after that: it says what the total is, or 0 if the row can't be used again. The ends of new rows have rounded weights, so
 * the totals of a picture often are one of two numbers, in turns. So this keeps the last new row for each of two totals. */
#pragma once
#include <stdlib.h>
#include <string.h>
#include "lanczos.h"
#include "lines.h"
#include "planned.h"
#include "simd.h"

enum {
	REPEATS_CHUNK = 32,        /* so many source columns are compared at a time */
	REPEATS_PAGE = 4096,
	REPEATS_GAP = 2,           /* A few equal chunks between two others are not worth two calls. */
	REPEATS_ROWS = 4,          /* With more source rows for a new one, it takes more time to compare them than to add them up. */
	REPEATS_POOR = 4,          /* After so many new rows in which nearly everything is different, don't compare for a while. */
};

typedef struct {
	int w, chunks;
	int next;                  /* the first source row that wasn't compared yet */
	int current;               /* the one of both new rows that was calculated last, or is now */
	int totals[2];             /* of the weights of these new rows, negative if they have clear pixels, or 0 if they can't be used */
	uint8_t *lines[2];         /* their pixels. The current one belongs to the filter, too. */
	uint8_t *all[2];           /* the chunks with a difference since the start of each */
	uint8_t *own;              /* and since the start of the one that isn't complete yet */
	int used;                  /* chunks that had to be calculated for this new row, or -1 if nobody looked at them */
	int poor;                  /* new rows with nearly all chunks, one after the other */
	int pause, longer;         /* so many new rows without comparing, and how long the last pause was */
	int same;                  /* the last comparison was with the whole row above, and found no difference */
	int held;                  /* the source row behind the one that `last` is a copy of, or -1 if there is none */
	uint8_t *copies;           /* room for the copy of the last source row, and this many bytes more */
	int spare;
	uint8_t *last;             /* the copy */
} RowRepeats;

/* In promises: what stays the same, without both new rows, */
#define REPEATS_SPARE(w) (12 * (w) < REPEATS_PAGE ? 12 * (w) : REPEATS_PAGE)
#define REPEATS_SIZES(r) ((r)->w >= 2 * REPEATS_CHUNK && (r)->w <= MOST_SOURCE && (r)->chunks == ((r)->w + REPEATS_CHUNK - 1) / REPEATS_CHUNK && \
	(r)->spare == REPEATS_SPARE((r)->w))
#define REPEATS_BLOCKS(r) (object((r)->copies, 4 * (r)->w + (r)->spare) && object((r)->all[0], 3 * (r)->chunks) && \
	points((r)->all[1], (r)->all[0] + (r)->chunks) && points((r)->own, (r)->all[0] + 2 * (r)->chunks))
/* and what changes */
#define REPEATS_CURRENT(r) ((r)->current == 0 || (r)->current == 1)
#define REPEATS_NUMBERS(r) (REPEATS_CURRENT(r) && (r)->next >= 0 && (r)->next <= MOST_SOURCE && (r)->used >= -1 && (r)->used <= (r)->chunks && \
	((r)->held == -1 || ((r)->held >= 1 && (r)->held <= MOST_SOURCE)) && (r)->poor >= 0 && (r)->poor <= MOST_SOURCE && \
	(r)->pause >= 0 && (r)->pause <= 64 && (r)->longer >= 0 && (r)->longer <= 64)
#define REPEATS_STATE(r) (REPEATS_NUMBERS(r) && within((r)->copies, (r)->last, (r)->copies + (r)->spare))
#define REPEATS(r) (object(r, sizeof(RowRepeats)) && REPEATS_SIZES(r) && REPEATS_BLOCKS(r) && REPEATS_STATE(r))
/* A zero total prevents using a stored row, even if all of its chunks happen to match. */
#define REPEATS_EMPTY(r) (!(r)->totals[0] && !(r)->totals[1])
#define REPEATS_FIRST(r) (REPEATS_EMPTY(r) && !(r)->pause && (r)->used == -1)

/* The copy is for the group starting at next_: its bytes are those of source row next_ - 1.
 * Follow any one byte, also when the last chunk overlaps the one before it. */
anything(repeat_byte);
#define REPEATS_EQUAL(r, row_, n_) whichever(repeat_byte, n_, (r)->last[repeat_byte] == (row_)[repeat_byte])
#define REPEATS_COPY(r, next_, row_) ((r)->held == (next_) && REPEATS_EQUAL(r, row_, 4 * (r)->w))

static inline void
repeats_restart(RowRepeats *r)
PROMISE(
	needs(object(r, sizeof(RowRepeats)) && REPEATS_SIZES(r) && REPEATS_CURRENT(r) && object(r->all[0], 3 * r->chunks))
	writes(r->next, r->totals[0], r->totals[1], r->poor, r->pause, r->longer, r->same, r->held, r->used, whole(r->all[0]))
	gives(REPEATS_NUMBERS(r) && r->next == 0 && r->poor == 0 && r->held == -1)
	gives(REPEATS_FIRST(r))
)
{
	r->next = r->totals[0] = r->totals[1] = r->poor = r->pause = r->longer = r->same = 0;
	r->used = r->held = -1;
	memset(r->all[0], 0, 3 * r->chunks);
}

static inline void
repeats_free(RowRepeats *r)
PROMISE(
	needs(r == NULL || (object(r, sizeof(RowRepeats)) && REPEATS_CURRENT(r) && OWNED(r->copies) && OWNED(r->all[0]) && OWNED(r->lines[!r->current])))
	writes(heap)
	frees(r != NULL: r, r->copies, r->all[0], r->lines[!r->current])
)
{
	if (!r)
		return;
	free(r->copies);
	free(r->all[0]);
	free(r->lines[!r->current]);
	free(r);
}

/* Is it worth to compare rows for this reduction? */
static inline int
repeats_help(int w, int h, int out_h)
{
	return w >= 2 * REPEATS_CHUNK && h <= REPEATS_ROWS * out_h;
}

/* line: for new rows of the filter, with this size. Returns NULL if memory runs out. A filter for averages needs neither the
 * second structure nor these blocks of the plan. */
static inline RowRepeats *
repeats_new(int w, uint8_t *line, size_t size)
PROMISE(
	needs(w >= 2 * REPEATS_CHUNK && w <= MOST_SOURCE && size >= 1 && size <= PLAN_PACKED(w) && object(line, size))
	writes(heap)
	gives(returned == NULL || (object(returned, sizeof(RowRepeats)) && returned->w == w && REPEATS_SIZES(returned)))
	gives(returned == NULL || (REPEATS_BLOCKS(returned) && object(returned->lines[1], size) && points(returned->lines[0], line)))
	gives(returned == NULL || (REPEATS_STATE(returned) && returned->next == 0 && returned->poor == 0 && returned->current == 0 && returned->held == -1))
	gives(returned == NULL || REPEATS_FIRST(returned))
	gives(returned != NULL || heap_can_fail)
)
{
	RowRepeats *const r = calloc(1, planned_constant(sizeof(*r), PLAN_FILTER));
	if (!r)
		return NULL;
	r->w = w;
	r->chunks = (w + REPEATS_CHUNK - 1) / REPEATS_CHUNK;
	r->spare = 12 * w < REPEATS_PAGE ? 12 * w : REPEATS_PAGE;
	r->last = r->copies = malloc(planned(4 * w + r->spare, PLAN_HELD(w)));
	r->all[0] = malloc(planned(3 * r->chunks, PLAN_DIFFER(w)));
	r->lines[1] = malloc(planned(size, PLAN_PACKED(w)));
	if (!r->copies || !r->all[0] || !r->lines[1]) {
		repeats_free(r);
		return NULL;
	}
	r->lines[0] = line;
	r->all[1] = r->all[0] + r->chunks;
	r->own = r->all[1] + r->chunks;
	repeats_restart(r);
	return r;
}

/* Is a chunk of any of these n rows different from this one? In proofs, both can be in the same picture with so many bytes. Otherwise that
 * is NULL. The caller needs equality with the first row when one row stands for a whole group. Proof: bytewise */
static inline int
chunk_differs(const uint8_t *chunk, const uint8_t *rows, size_t stride, int n only_proof(, const uint8_t *picture, size_t size, int byte))
PROMISE(
	needs(n >= 1 && n <= MOST_SOURCE && stride <= MOST_ROW_STRIDE && BEFORE_LAST(stride, n) <= 1 << 29)
	needs(picture != NULL || (object(chunk, 4 * REPEATS_CHUNK) && object(rows, BEFORE_LAST(stride, n) + 4 * REPEATS_CHUNK)))
	needs(picture == NULL || (size >= 4 * REPEATS_CHUNK && size <= 1 << 30 && BEFORE_LAST(stride, n) <= size - 4 * REPEATS_CHUNK && object(picture, size) &&
		within(picture, chunk, picture + (size - 4 * REPEATS_CHUNK)) && within(picture, rows, picture + (size - 4 * REPEATS_CHUNK - BEFORE_LAST(stride, n)))))
	writes()
	gives(returned || whichever(byte, 4 * REPEATS_CHUNK, chunk[byte] == rows[byte]))
)
{
	vec v[REPEATS_CHUNK / 4];
	for (int i = 0; i < REPEATS_CHUNK / 4; i++)
	LOOP(
		writes(i, whole(v))
		keeps(i >= 0 && i <= REPEATS_CHUNK / 4 && whichever(byte, 16 * i, v[byte / 16].b[byte % 16] == chunk[byte]))
		lessens(REPEATS_CHUNK / 4 - i)
	)
		v[i] = wasm_v128_load(chunk + 16 * i);
	only_proof(WALKS(rows); const int all = n; (void) rows_product(0, stride); (void) rows_product(1, stride);)
	while (n > 0)
	LOOP(
		writes(n, rows)
		keeps(n >= 0 && n <= all && WALKED(rows, PRODUCT(n ? all - n : all - 1, stride)))
		keeps(n == all || whichever(byte, 4 * REPEATS_CHUNK, chunk[byte] == rows_began[byte]))
		lessens(n)
	)
	{
		only_proof((void) row_offset(all - n, all, stride); AGAIN(rows); adds_up(all - n, 1, all - n + 1, stride);)
		vec other = wasm_i32x4_const(0, 0, 0, 0);
		for (int i = 0; i < REPEATS_CHUNK / 4; i++)
		LOOP(
			writes(i, other)
			keeps(i >= 0 && i <= REPEATS_CHUNK / 4)
			keeps(whichever(byte, 16 * i, other.w[byte % 16 / 4] || chunk[byte] == rows[byte]))
			lessens(REPEATS_CHUNK / 4 - i)
		)
			other = wasm_v128_or(other, wasm_v128_xor(wasm_v128_load(rows + 16 * i), v[i]));
		if (wasm_v128_any_true(other))
			return 1;
		if (--n > 0)
			rows += stride;
	}
	return 0;
}

/* Compare each source row up to `end` with the one above it. rows begins with row `from`, and all are the same if stride is zero.
 * This new row begins with row `start`, which only the new row above has together with the one before it. */
static inline void
repeats_compare(RowRepeats *r, const uint8_t *rows, size_t stride, int from, int start, int end)
PROMISE(
	needs(REPEATS(r) && from >= 0 && from <= r->next && end > from && end <= MOST_SOURCE && SOURCE_ROWS(rows, stride, end - from, r->w))
	writes(r->next, r->same, whole(r->all[0]))
	gives(r->next == (before(r->next) > end ? before(r->next) : end))
	gives(before(r->next) != from || r->held == from || !r->same)
	gives(before(r->next) >= end ? r->same == before(r->same) : stride || !r->same || REPEATS_COPY(r, from, rows))
)
{
	const int y = r->next, n = stride ? end - y : 1, size = 4 * REPEATS_CHUNK, most = 4 * r->w - size;
	if (y >= end)
		return;
	r->next = end;
	r->same = 0;
	if (r->pause || (!stride && y > from))
		return;
	/* `last` only counts if it is a copy of the row above. Otherwise it can have anything, also rows of the picture before, and
	 * everything is different. Nothing is above the first row. */
	const int known = y > from || r->held == y;
	only_proof(is_offset(y - from, stride, (y - from) * stride); stays_there(y - from); stays_there(end - from - 1); (void) rows_product(1, stride); (void) rows_product(n > 1 ? n - 2 : 0, stride);)
	only_proof((void) rows_offset(y - from, n, end - from, stride); adds_up(1, n > 1 ? n - 2 : 0, n > 1 ? n - 1 : 1, stride);)
	const uint8_t *const row = rows + (y - from) * stride, *const above = !known ? row : y == from ? r->last : row - stride;
	only_proof(__CPROVER_assert(above != r->last || (y == from && r->held == from), "only compare a copy with the group it precedes");)
	only_proof(const uint8_t *const picture = known && y == from ? NULL : rows; const size_t bytes = BEFORE_LAST(stride, end - from) + 4 * r->w;)
	uint8_t *const one = r->all[0], *const other = r->all[1], *const own = r->own;
	int same = 1;
	for (int i = 0; i < r->chunks; i++)
	LOOP(
		writes(i, same, whole(r->all[0]))
		keeps(i >= 0 && i <= r->chunks)
		keeps(!same || !i || (known && (stride || REPEATS_EQUAL(r, rows, i < r->chunks ? size * i : 4 * r->w))))
		lessens(r->chunks - i)
	)
	{
		/* The last chunk can have columns of the one before it. */
		const int at = size * i < most ? size * i : most;
		only_proof(const int byte = repeat_byte < at ? -1 : repeat_byte - at;)
		if (y > start) {
			if (!own[i] && (!known || chunk_differs(above + at, row + at, stride, n only_proof(, picture, bytes, byte))))
				one[i] = other[i] = own[i] = 1;
			same &= !own[i];
		}
		else {
			own[i] = n > 1 && chunk_differs(row + at, row + at + stride, stride, n - 1 only_proof(, rows, bytes, byte));
			const int differs = own[i] || (one[i] && other[i]) || !known || chunk_differs(above + at, row + at, stride, 1 only_proof(, picture, bytes, byte));
			one[i] |= differs;
			other[i] |= differs;
			same &= !differs;
		}
	}
	r->same = same;
}

/* Keep the last source row of a group for the next one, which begins with row `next`. If all rows from `from` on are the `same` as
 * the one above them, its copy is also one of them. A pause that goes on then can only end in the middle of the next
 * group, and there the row above is part of the group. */
static inline void
repeats_keep(RowRepeats *r, const uint8_t *row, int from, int next, int same)
PROMISE(
	needs(REPEATS(r) && object(row, 4 * r->w) && from >= 0 && next > from && next <= MOST_SOURCE)
	needs(!same || r->held != from || REPEATS_EQUAL(r, row, 4 * r->w))
	writes(pointer(r->last), r->held, whole(r->copies))
	gives(within(r->copies, r->last, r->copies + r->spare))
	gives(r->pause ? r->held == before(r->held) : REPEATS_COPY(r, next, row))
)
{
	if (r->pause)
		return;
	const int there = same && r->held == from;
	r->held = next;
	if (there)
		return;
	/* Processors take longer to read and write at places that are nearly a multiple of a page apart. So stay half a page away. */
	const int away = ((uintptr_t) row + REPEATS_PAGE / 2 - (uintptr_t) r->copies) & (REPEATS_PAGE - 1);
	r->last = r->copies + (away <= r->spare ? away : 0);
	memcpy(r->last, row, 4 * r->w);
}

/* Which of both new rows had weights with this total? Returns -1 if none can be used. */
static inline int
repeats_with(const RowRepeats *r, int total)
{
	return !total ? -1 : r->totals[r->current] == total ? r->current : r->totals[!r->current] == total ? !r->current : -1;
}

/* The next new row has weights with this total. Returns if it can use one of both again. Otherwise, it replaces the older one,
 * or one that can't be used. */
static inline int
repeats_choose(RowRepeats *r, int total, uint8_t **line)
PROMISE(
	needs(object(r, sizeof(RowRepeats)) && REPEATS_CURRENT(r) && object(line, sizeof(*line)))
	writes(r->current, pointer(*line))
	gives(REPEATS_CURRENT(r) && *line == r->lines[r->current])
)
{
	const int found = repeats_with(r, total);
	r->current = found >= 0 ? found : r->totals[r->current] ? !r->current : r->current;
	*line = r->lines[r->current];
	return found >= 0;
}

static inline int
repeats_any(const RowRepeats *r, int which)
PROMISE(needs(REPEATS(r) && (which == 0 || which == 1)) writes())
{
	return memchr(r->all[which], 1, r->chunks) != NULL;
}

/* The next source columns in which something is different, from this chunk on. Returns 0 if there are none. */
static inline int
repeats_find(RowRepeats *r, int *chunk, Window *columns)
PROMISE(
	needs(REPEATS(r) && object(chunk, sizeof(int)) && object(columns, sizeof(Window)))
	needs(*chunk >= 0 && *chunk <= r->chunks && (*chunk == 0 || (r->used >= 0 && r->used <= *chunk)))
	writes(r->used, *chunk, *columns)
	gives(r->used >= 0 && r->used <= *chunk && *chunk <= r->chunks)
	gives(returned ? *chunk > before(*chunk) : *chunk == before(*chunk))
	gives(!returned || (columns->start >= 0 && columns->start < columns->end && columns->end <= r->w))
)
{
	const uint8_t *const all = r->all[r->current];
	int start = *chunk;
	if (!start)
		r->used = 0;
	while (start < r->chunks && !all[start])
	COUNTS(start, r->chunks)
		start++;
	if (start == r->chunks)
		return 0;
	int end = start + 1;
	for (int i = end; i < r->chunks && i <= end + REPEATS_GAP; i++)
	LOOP(writes(i, end) keeps(i >= end && i <= r->chunks && end > start) lessens(r->chunks - i))
		if (all[i])
			end = i + 1;
	*chunk = end;
	r->used += end - start;
	*columns = (Window) { REPEATS_CHUNK * start, end == r->chunks ? r->w : REPEATS_CHUNK * end };
	return 1;
}

static inline int
longer_pause(int last, int first)
{
	return !last ? first : last < 32 ? 2 * last : 64;
}

/* A new row is complete. It had weights with this total, see above. */
static inline void
repeats_next(RowRepeats *r, int total)
PROMISE(
	needs(REPEATS(r) && r->poor < MOST_SOURCE)
	writes(r->totals[0], r->totals[1], r->used, r->poor, r->pause, r->longer, whole(r->all[0]))
	gives(REPEATS_NUMBERS(r) && r->poor <= before(r->poor) + 1)
	gives(r->used == -1)
	gives((!before(r->pause) && !r->pause && total) || REPEATS_EMPTY(r))
	gives(before(r->pause) || r->pause || r->totals[r->current] == total)
)
{
	if (r->pause || !total)
		r->totals[!r->current] = 0;
	r->totals[r->current] = r->pause ? 0 : total;
	if (r->pause)
		r->pause--;
	else if (!total)
		r->pause = r->longer = longer_pause(r->longer, 4);
	else if (r->used >= 0 && 8 * r->used < 7 * r->chunks)
		r->poor = r->longer = 0;
	else if (r->used >= 0 && ++r->poor >= REPEATS_POOR) {
		r->totals[0] = r->totals[1] = 0;
		r->pause = r->longer = longer_pause(r->longer, 8);
	}
	r->used = -1;
	memcpy(r->all[r->current], r->own, r->chunks);
	memset(r->own, 0, r->chunks);
}
