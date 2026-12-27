#include "output.h"
#include <stdlib.h>
#include <string.h>

Piece *
new_piece(size_t room)
{
	Piece *const p = room <= UINT32_MAX - sizeof(*p) ? malloc(sizeof(*p) + room) : NULL;
	if (p)
		*p = (Piece) { .data = (uint8_t *) (p + 1), .room = room };
	return p;
}

void
copy_bytes(uint8_t *to, const uint8_t *from, size_t n)
{
	memcpy(to, from, n);
}

/* Put a new piece behind the last one, and before those which are left from
 * output_rewind(). */
static void
append(Output *o, Piece *p)
{
	Piece *const last = piece_at(o->last);
	if (last) {
		p->next = last->next;
		last->next = p;
	}
	else
		o->first = p;
	o->last = p;
}

/* The last piece, after adding one if this has less room. */
static Piece *
last_piece(Output *o, size_t least, size_t usual)
PROMISE(
	needs(object(o, sizeof(Output)))
	writes(*o, heap)
	gives(returned == NULL || (PIECE(returned) && returned->room - returned->size >= least))
)
{
	Piece *const last = piece_at(o->last);
	if (last && last->room - last->size >= least)
		return last;
	Piece *const left = last ? piece_at(last->next) : NULL;
	if (left && left->room >= least) {
		left->size = 0;
		check_piece(left);
		o->last = left;
		return left;
	}
	Piece *const p = new_piece(least > usual ? least : usual);
	if (p)
		append(o, p);
	return p;
}

uint8_t *
output_room(Output *o, size_t least, size_t usual, size_t *room)
{
	const Piece *const p = last_piece(o, least, usual);
	if (!p)
		return NULL;
	*room = p->room - p->size;
	return p->data + p->size;
}

uint8_t *
output_space(Output *o, size_t least, size_t *room)
{
	return output_room(o, least, USUAL_ROOM, room);
}

void
output_used(Output *o, size_t n)
{
	Piece *const p = piece_at(o->last);
	const size_t most = p ? p->room - p->size : 0, now = n < most ? n : most;
	if (p) {
		p->size += now;
		check_piece(p);
	}
	o->size += now;
}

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
 * memory runs out. */
static size_t
write_part(Output *o, const uint8_t *data, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)) && n > 0 && object(data, n))
	writes(*o, heap)
	gives(returned <= n)
)
{
	size_t room;
	uint8_t *const p = output_space(o, 1, &room);
	if (!p)
		return 0;
	const size_t now = n < room ? n : room;
	copy_bytes(p, data, now);
	output_used(o, now);
	return now;
}

int
output_write(Output *o, const void *data, size_t n)
{
	for (size_t at = 0; at < n;)
	LOOP(writes(at, *o, heap) keeps(at <= n) lessens(n - at))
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
static int
copy_part(Output *o, Place *from, size_t *n)
PROMISE(
	needs(object(o, sizeof(Output)) && object(from, sizeof(Place)) && object(n, sizeof(size_t)))
	writes(*o, *from, *n, heap)
)
{
	const Piece *const p = piece_at(from->piece);
	if (!p || from->at > p->size)
		return 0;
	const size_t here = p->size - from->at, now = *n < here ? *n : here;
	if (!output_write(o, p->data + from->at, now))
		return 0;
	*from = (Place) { p->next, 0 };
	*n -= now;
	return 1;
}

int
output_copy(Output *o, Place from, size_t n)
{
	/* Pieces can be empty, but the memory has no room for more than these. */
	for (size_t pieces = UINT32_MAX / sizeof(Piece); n && pieces; pieces--)
	LOOP(writes(pieces, n, from, *o, heap) lessens(pieces))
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
	check_piece(p);
	append(o, p);
	o->size += n;
	return 1;
}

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
	first->size -= old;
	/* The data of a separate block stays at its start. */
	if (first->block)
		memmove(first->data, first->data + old, first->size);
	else {
		first->data += old;
		first->room -= old;
	}
	check_piece(first);
	o->first = p;
	o->size += n - old;
	return p->data;
}

const uint8_t *
output_start(const Output *o, size_t n)
{
	const Piece *const p = piece_at(o->first);
	return p && p->size >= n ? p->data : NULL;
}

Place
output_end(const Output *o)
{
	const Piece *const p = piece_at(o->last);
	return (Place) { p, p ? p->size : 0 };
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
	free(p->block);
	free(p);
	return 1;
}

void
output_cut(Output *o, Place end, size_t size)
{
	Piece *const last = piece_at(end.piece);
	if (!last || end.at > last->size)
		return;
	while (drop_next(last))
	LOOP(writes(pointer(last->next), heap) lessens(heap_now))
		;
	last->size = end.at;
	check_piece(last);
	o->last = last;
	o->size = size;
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
}
