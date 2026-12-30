#ifdef CBMC
#define OUTPUT_PRIVATE
#endif
#include "output.h"
#include <stdlib.h>
#include <string.h>

Piece *
new_piece(size_t room)
{
	Piece *const p = room <= LARGEST_PIECE ? malloc(sizeof(*p) + room) : NULL;
	if (p)
		*p = (Piece) { .data = (uint8_t *) (p + 1), .room = room };
	return p;
}

void
copy_bytes(uint8_t *to, const uint8_t *from, size_t n only_proof(, uint32_t i))
{
	memcpy(to, from, n);
}

/* Put a new piece behind the last one, and before those which are left from
 * output_rewind(). Proof: inline piece_at */
static void
append(Output *o, Piece *p)
PROMISE(
	needs(object(o, sizeof(Output)) && PIECE(p) && !p->next)
	USE_END(o)
	writes(pointer(o->first), pointer(o->last), o->left, pointer(p->next); o->last != NULL: pointer(o->last->next))
	gives(points(o->last, p) && o->left == p->room - p->size)
)
{
	Piece *const last = piece_at(o->last);
	only_proof(const Piece *const front = o->first, *const after = last ? last->next : NULL;)
	only_proof(o->changing = 1; o->left = p->room - p->size;)
	if (last) {
		p->next = last->next;
		last->next = p;
	}
	else
		o->first = p;
	o->last = p;
	only_proof(
		__CPROVER_assert(p->next == after && (last ? last->next == p && o->first == front : o->first == p),
			"the new piece follows the last used piece and precedes any unused ones");
		check_last(o, p);
	)
}

/* If the old piece has enough room we lend it to the caller. Only the
 * proof with the whole state already has the block at that address. */
#ifdef CLOSED_TABLES
#define LENT_END(o, p, least) PIECE(p)
#else
#define LENT_END(o, p, least) (before((o)->last) != NULL && before((o)->left) >= (least) ? points(p, before((o)->last)) : PIECE(p))
#endif

/* The last piece, after adding one if this has less room. */
static Piece *
last_piece(Output *o, size_t least, size_t usual)
PROMISE(
	needs(object(o, sizeof(Output)))
	USE_END(o)
	AT_END(writes(o->last != NULL: pointer(o->last->next)))
	writes(*o, heap)
	gives(returned == NULL || (LENT_END(o, returned, least) && returned->room - returned->size >= least && returned->room - returned->size == o->left))
	AT_END(gives(returned == NULL ? SAME_END(o) : points(o->last, returned)))
	gives(OUTPUT_STAYS(o) && (returned != NULL || heap_can_fail || (least > usual ? least : usual) > LARGEST_PIECE))
)
{
	Piece *const last = last_at(o);
	if (last && last->room - last->size >= least)
		return last;
	Piece *const left = last ? piece_at(last->next) : NULL;
	if (left && left->room >= least) {
		only_proof(o->changing = 1;)
		left->size = 0;
		only_proof(__CPROVER_assert(!left->size, "an old piece is empty when it becomes active again");)
		check_piece(left);
		o->last = left;
		only_proof(o->left = left->room;)
		check_last(o, left);
		return left;
	}
	Piece *const p = new_piece(least > usual ? least : usual);
	if (p)
		append(o, p);
	return p;
}

/* Proof: closed-tables */
uint8_t *
output_room(Output *o, size_t least, size_t usual, size_t *room)
{
	const Piece *const p = last_piece(o, least, usual);
	if (!p)
		return NULL;
	*room = p->room - p->size;
	return p->data + p->size;
}

/* Proof: closed-tables */
uint8_t *
output_space(Output *o, size_t least, size_t *room)
{
	return output_room(o, least, USUAL_ROOM, room);
}

void
output_used(Output *o, size_t n)
{
	Piece *const p = last_at(o);
	only_proof(o->changing = 1;)
	const size_t most = p ? p->room - p->size : 0, now = n < most ? n : most;
	only_proof(const size_t used = p ? p->size : 0;)
	if (p) {
		p->size += now;
		only_proof(__CPROVER_assert(p->size == used + now, "the last piece grows by exactly the accepted length");)
		check_piece(p);
	}
	fits_memory(o->size, now);
	o->size += now;
	only_proof(o->left -= now;)
	check_last(o, p);
}

/* Proof: closed-tables */
uint8_t *
output_add(Output *o, size_t n)
{
	size_t room;
	uint8_t *const p = output_space(o, n, &room);
	if (p)
		output_used(o, n);
	return p;
}

/* Write what fits into the last piece. Returns how much that is, or 0 if
 * memory runs out. Proof: closed-tables */
static size_t
write_part(Output *o, const uint8_t *data, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)) && n > 0 && object(data, n))
	USE_END(o)
	writes(*o, heap)
	gives(returned <= n && (returned || heap_can_fail) && OUTPUT_GETS(o, data, returned))
)
{
	size_t room;
	uint8_t *const p = output_space(o, 1, &room);
	if (!p)
		return 0;
	const size_t now = n < room ? n : room;
	copy_bytes(p, data, now only_proof(, (uint32_t) output_place - (uint32_t) o->size));
	output_used(o, now);
	only_proof(output_notes(o, p, now);)
	return now;
}

/* Proof: closed-tables */
int
output_write(Output *o, const void *data, size_t n)
{
	for (size_t at = 0; at < n;)
	LOOP(
		writes(at, *o, heap)
		keeps(!o->changing)
		keeps(at <= n && o->size == entered(o->size) + at && o->size >= entered(o->size))
		keeps(o->seen == ((uint32_t) output_place - (uint32_t) entered(o->size) < at ? ((const uint8_t *) data)[(uint32_t) output_place - (uint32_t) entered(o->size)] : entered(o->seen)))
		keeps((uint32_t) output_source - (uint32_t) entered(o->size) < at || o->source == entered(o->source))
		lessens(n - at)
	)
	{
		const size_t now = write_part(o, (const uint8_t *) data + at, n - at);
		if (!now)
			return 0;
		at += now;
	}
	return 1;
}

/* Copy what a piece has from there on, but at most *n bytes, and step to the
 * next piece. Returns 0 if memory runs out, or if there is no such piece. */
/* Proof: closed-tables */
static int
copy_part(Output *o, Place *from, size_t *n)
PROMISE(
	needs(object(o, sizeof(Output)) && object(from, sizeof(Place)) && object(n, sizeof(size_t)))
	USE_END(o)
	writes(*o, *from, *n, heap)
	/* The next piece is copied from its first byte on. */
	gives(!returned || from->at == 0)
	gives(returned || heap_can_fail || before(from->number) == 0 || before(from->number) >= before(o->size))
	gives(!returned || (*n <= before(*n) && OUTPUT_COPIES(o, before(from->number), before(*n) - *n) && from->number == (uint32_t) (before(from->number) + (before(*n) - *n))))
)
{
	const Piece *const p = source_at(o, from);
	if (!p || from->at > p->size)
		return 0;
	const size_t here = p->size - from->at, now = *n < here ? *n : here;
	if (!output_write(o, p->data + from->at, now))
		return 0;
	*from = (Place) { p->next, 0 only_proof(, from->number + now) };
	*n -= now;
	return 1;
}

/* Proof: closed-tables */
int
output_copy(Output *o, Place from, size_t n)
{
	for (size_t pieces = UINT32_MAX / sizeof(Piece); n && pieces_left(pieces); pieces--)
	LOOP(
		writes(pieces, n, from, *o, heap)
		keeps(!o->changing)
		keeps(n <= entered(n) && o->size == entered(o->size) + (entered(n) - n) && o->size >= entered(o->size) && from.number == (uint32_t) (entered(from.number) + (entered(n) - n)))
		keeps((uint32_t) output_source - (uint32_t) entered(o->size) < entered(n) - n || o->source == entered(o->source))
		keeps((uint32_t) output_place - (uint32_t) entered(o->size) >= entered(n) - n ? o->seen == entered(o->seen) : output_source >= entered(o->size) || (uint32_t) output_source - (uint32_t) entered(o->size) < entered(n) - n ||
			(uint32_t) output_source - entered(from.number) != (uint32_t) output_place - (uint32_t) entered(o->size) || o->seen == entered(o->source))
		lessens(pieces)
	)
		if (!copy_part(o, &from, &n))
			return 0;
	return !n;
}

int
output_take(Output *o, void *data, size_t n)
{
	Piece *const p = n ? new_piece(0) : NULL;
	if (!p) {
		free(data);
		return !n;
	}
	p->data = p->block = data;
	p->size = p->room = n;
	only_proof(__CPROVER_assert(p->data == data && p->size == n, "the owner publishes the whole transferred block");)
	check_piece(p);
	append(o, p);
	fits_memory(o->size, n);
	o->size += n;
	only_proof(output_notes(o, data, n);)
	return 1;
}

#ifdef CBMC
/* For a separate block the address has to stay where free() expects
 * it. Check the actual range passed to the overlapping copy. */
#define memmove(to_, from_, n_) ({ \
	__CPROVER_assert((to_) == original && (from_) == original + old && (n_) == kept, \
		"move the suffix of a separate piece back to its start"); \
	moved_suffix = 1; \
	memmove(to_, from_, n_); \
})
#endif

/* The first piece can also be the last. Proof: inline piece_at */
uint8_t *
output_replace(Output *o, size_t old, size_t n)
{
	Piece *const first = piece_at(o->first);
	if (!first || first->size < old)
		return NULL;
	Piece *const p = new_piece(n);
	if (!p)
		return NULL;
	p->size = n;
	p->next = o->first;
	check_piece(p);
	only_proof(
		o->changing = 1;
		const uint8_t *const original = first->data;
		const Piece *const successor = first->next;
		const size_t kept = first->size - old;
		int moved_suffix = 0;
	)
	first->size -= old;
	/* The data of a separate block stays at its start. */
	if (first->block)
		memmove(first->data, first->data + old, first->size);
	else {
		first->data += old;
		first->room -= old;
	}
	check_piece(first);
	only_proof(o->left = o->first == o->last ? first->room - first->size : o->left;)
	o->first = p;
	o->size += n - old;
	only_proof(__CPROVER_assert(o->first == p && p->size == n && p->next == first && first->next == successor &&
		first->size == kept && (first->block ? moved_suffix && first->data == original : !moved_suffix && first->data == original + old),
		"the new prefix leads to the whole remainder and its original successor");)
	/* What was behind the old bytes follows the new ones. */
	only_proof(if ((uint32_t) output_source >= old && (uint32_t) output_place - n == (uint32_t) output_source - old) o->seen = o->source;)
	only_proof(check_last(o, o->last);)
	return p->data;
}

#ifdef CBMC
#undef memmove
#endif

const uint8_t *
output_start(const Output *o, size_t n)
{
	const Place start = { .piece = o->first };
	const Piece *const p = source_at(o, &start);
	return p && p->size >= n ? p->data : NULL;
}

Place
output_end(const Output *o)
{
	const Piece *const p = piece_at(o->last);
	return (Place) { p, p ? p->size : 0 only_proof(, o->size) };
}

/* Free the piece behind this one. Returns whether there was one. */
static int
drop_next(Piece *last)
PROMISE(
	needs(PIECE(last))
	writes(pointer(last->next), heap)
	gives(!returned || heap_now < before(heap_now))
)
{
	Piece *const p = piece_at(last->next);
	if (!p)
		return 0;
	last->next = p->next;
	only_proof(__CPROVER_assert(last->next == p->next, "removing a piece retains its successor");)
	free(p->block);
	free(p);
	return 1;
}

void
output_cut(Output *o, Place end, size_t size)
{
	Piece *const last = (Piece *) source_at(o, &end);
	if (!last || end.at > last->size)
		return;
	only_proof(const Piece *const front = o->first;)
	only_proof(o->changing = 1;)
	while (drop_next(last))
	LOOP(writes(pointer(last->next), heap) lessens(heap_now))
		;
	last->size = end.at;
	check_piece(last);
	o->last = last;
	o->size = size;
	only_proof(
		__CPROVER_assert(o->first == front && o->last == last && last->size == end.at && o->size == end.number,
			"the retained prefix ends at the saved cursor");
		o->left = last->room - end.at;
	)
	check_last(o, o->last);
}

void
output_rewind(Output *o)
{
	Piece *const p = piece_at(o->first);
	if (p) {
		p->size = 0;
		check_piece(p);
	}
	*o = (Output) { .first = p, .last = p };
	only_proof(o->left = p ? p->room : 0;)
	check_last(o, p);
}

/* Free the first piece. Returns whether there was one. */
static int
drop_first(Output *o)
PROMISE(
	needs(object(o, sizeof(Output)))
	writes(pointer(o->first), heap)
	gives(!returned || heap_now < before(heap_now))
)
{
	Piece *const p = piece_at(o->first);
	if (!p)
		return 0;
	o->first = p->next;
	free(p->block);
	free(p);
	return 1;
}

void
output_clear(Output *o)
{
	while (drop_first(o))
	LOOP(writes(o->first, heap) lessens(heap_now))
		;
	*o = (Output) { 0 };
	only_proof(check_last(o, NULL);)
}
