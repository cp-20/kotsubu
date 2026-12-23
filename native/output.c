#include "output.h"
#include <stdlib.h>
#include <string.h>

enum { USUAL = 1 << 16 };

static Piece *
new_piece(size_t room)
{
	Piece *const p = malloc(sizeof(*p) + room);
	if (p)
		*p = (Piece) { .data = (uint8_t *) (p + 1), .room = room };
	return p;
}

static void
append(Output *o, Piece *p)
{
	*(o->last ? &o->last->next : &o->first) = p;
	o->last = p;
}

uint8_t *
output_space(Output *o, size_t least, size_t *room)
{
	Piece *p = o->last;
	if (!p || p->room - p->size < least) {
		if (!(p = new_piece(least > USUAL ? least : USUAL)))
			return NULL;
		append(o, p);
	}
	*room = p->room - p->size;
	return p->data + p->size;
}

void
output_used(Output *o, size_t n)
{
	o->last->size += n;
	o->size += n;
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

int
output_write(Output *o, const void *data, size_t n)
{
	for (const uint8_t *from = data; n;) {
		size_t room;
		uint8_t *const p = output_space(o, 1, &room);
		if (!p)
			return 0;
		const size_t now = n < room ? n : room;
		memcpy(p, from, now);
		output_used(o, now);
		from += now;
		n -= now;
	}
	return 1;
}

int
output_copy(Output *o, Place from, size_t n)
{
	int done = 1;
	for (const Piece *p = from.piece; done && n; p = p->next, from.at = 0) {
		const size_t here = p->size - from.at, now = n < here ? n : here;
		done = output_write(o, p->data + from.at, now);
		n -= now;
	}
	return done;
}

int
output_take(Output *o, void *data, size_t n)
{
	Piece *const p = new_piece(0);
	if (!p) {
		free(data);
		return 0;
	}
	p->data = p->block = data;
	p->size = p->room = n;
	append(o, p);
	o->size += n;
	return 1;
}

uint8_t *
output_replace(Output *o, size_t old, size_t n)
{
	Piece *const p = new_piece(n);
	if (!p)
		return NULL;
	p->size = n;
	p->next = o->first;
	o->first->data += old;
	o->first->size -= old;
	o->first->room -= old;
	o->first = p;
	o->size += n - old;
	return p->data;
}

void
output_clear(Output *o)
{
	for (Piece *p = o->first; p;) {
		Piece *const next = p->next;
		free(p->block);
		free(p);
		p = next;
	}
	*o = (Output) { 0 };
}

Place
output_end(const Output *o)
{
	return (Place) { o->last, o->last->size };
}
