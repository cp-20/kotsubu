/* output.c against an array which gets the same bytes */
#include "../output.h"
#include "check.h"

enum { MOST = 1 << 21, STEPS = 60, PLACES = 8 };

static uint8_t wanted[MOST];
static size_t size;
static struct {
	Place place;
	size_t at;
} known[PLACES];                   /* earlier ends of the output */
static int places;
static long steps, copies, cuts;

static size_t
some_size(void)
{
	const size_t n = some(4) ? some(200) : some(4) ? some(9000) : some(200000);
	return n < MOST - size ? n : MOST - size;
}

/* Fill p with bytes that the array gets too. */
static void
draw(uint8_t *p, size_t n)
{
	for (size_t i = 0; i < n; i++)
		p[i] = wanted[size + i] = some(256);
	size += n;
}

static void
compare(const Output *o)
{
	size_t at = 0;
	for (const Piece *p = o->first; p; p = p == o->last ? NULL : p->next) {
		if (p->size > size - at || memcmp(p->data, wanted + at, p->size)) {
			fail("other bytes from %zu on, of %zu", at, size);
			return;
		}
		at += p->size;
	}
	if (at != size || o->size != size)
		fail("%zu bytes in pieces and %zu in the output, instead of %zu", at, o->size, size);
}

/* Even the pieces kept by output_rewind() still have their memory. A place
 * kept for copying has to be in the active part, at the byte we remember. */
static void
check_places(const Output *o)
{
	const Piece *slow = o->first;
	for (const Piece *fast = o->first; fast && fast->next; fast = fast->next->next) {
		slow = slow->next;
		if (slow == fast->next->next) {
			fail("a cycle in the list of pieces");
			return;
		}
	}
	int found = 0, behind = 0;
	uint64_t held = 0, used = 0;
	for (const Piece *p = o->first; p; p = p->next) {
		held += sizeof(Piece) + (uint64_t) p->room;
		if (p->size > p->room || (p->block && p->block != p->data) || held > UINT32_MAX)
			fail("a piece of %zu bytes in %zu", p->size, p->room);
		if (behind)
			continue;
		for (int i = 0; i < places; i++)
			if (known[i].place.piece == p) {
				const size_t at = known[i].place.at;
				if (at > p->size || used + at != known[i].at)
					fail("place %d has moved from byte %zu", i, known[i].at);
				found++;
			}
		used += p->size;
		behind = p == o->last;
	}
	if (found != places || used != size || !!o->first != behind || !!o->last != behind)
		fail("%d of %d places in the active pieces of %zu bytes", found, places, size);
}

/* Follow the links past empty pieces, cut there and lend the same room again. */
static void
empty_pieces(void)
{
	Output o = { 0 };
	Place first = { 0 }, back = { 0 };
	size_t room;
	for (int i = 1; i <= 128; i++) {
		if (!output_room(&o, i, i, &room) || room != (size_t) i) {
			fail("no piece of %d bytes", i);
			output_clear(&o);
			return;
		}
		if (i == 1)
			first = output_end(&o);
		if (i == 64)
			back = output_end(&o);
	}
	if (!output_write(&o, "abcd", 4) || !output_copy(&o, first, 4) ||
		o.size != 8 || !o.last || o.last->size != 8 || memcmp(o.last->data, "abcdabcd", 8))
		fail("copy across empty pieces");
	output_cut(&o, back, 0);
	if (o.size || !o.last || o.last != back.piece || o.last->next || o.last->size)
		fail("cut after an empty piece");
	output_rewind(&o);
	if (!output_room(&o, 2, 2, &room) || room != 2 || o.last != first.piece->next)
		fail("lost the second empty piece");
	output_clear(&o);
}

/* Use all of the room half of the time, so that pieces get full. */
static int
write_in_place(Output *o)
{
	size_t room;
	const size_t least = smaller(some_size(), MOST_ADDED);
	uint8_t *const p = some(2) ? output_space(o, least, &room) : output_room(o, least, 1 + some(70000), &room);
	if (!p || room < least)
		return 0;
	const size_t n = some(2) ? room : some(room + 1);
	const size_t used = n < MOST - size ? n : MOST - size;
	draw(p, used);
	output_used(o, used);
	return 1;
}

static int
copy(Output *o)
{
	if (!places)
		return 1;
	const int i = some(places);
	const size_t most = smaller(size - known[i].at, MOST - size), n = some(most + 1);
	memcpy(wanted + size, wanted + known[i].at, n);
	size += n;
	copies++;
	return output_copy(o, known[i].place, n);
}

static int
replace(Output *o)
{
	if (!o->first)
		return 1;
	const size_t old = some(o->first->size + 1), n = some_size();
	uint8_t *const p = output_replace(o, old, n);
	if (!p)
		return 0;
	memmove(wanted + n, wanted + old, size - old);
	size = 0;
	draw(p, n);
	size = o->size;
	places = 0;
	return 1;
}

static int
step(Output *o)
{
	const int kind = some(10);
	const size_t n = kind ? some_size() : smaller(some_size(), MOST_ADDED);
	uint8_t *const data = malloc(n);
	int done = 1;
	switch (kind) {
	case 0: {
		uint8_t *const p = output_add(o, n);
		if (p)
			draw(p, n);
		done = p != NULL;
		break;
	}
	case 1:
		draw(data, n);
		done = output_write(o, data, n);
		break;
	case 2:
		draw(data, n);
		return output_take(o, data, n);
	case 3:
		done = write_in_place(o);
		break;
	case 4:
		done = copy(o);
		break;
	case 5:
		done = replace(o);
		break;
	case 6: {
		const uint8_t *const p = output_start(o, n);
		if (p ? memcmp(p, wanted, n) : o->first && o->first->size >= n)
			fail("other first %zu bytes", n);
		break;
	}
	case 7:
		if (some(9))
			break;
		compare(o);
		(some(2) ? output_clear : output_rewind)(o);
		size = places = 0;
		break;
	case 8:
		/* Go back to one of the places. Those behind it are gone. */
		if (places) {
			const int i = some(places);
			const Place back = known[i].place;
			size = known[i].at;
			output_cut(o, back, size);
			int left = 0;
			for (int k = 0; k < places; k++)
				if (known[k].at < size || k == i)
					known[left++] = known[k];
			places = left;
			if (o->size != size || o->last != back.piece || o->last->next)
				fail("%zu bytes after going back to %zu", o->size, size);
			cuts++;
		}
		break;
	default:
		if (o->first && places < PLACES) {
			known[places].place = output_end(o);
			known[places++].at = size;
		}
	}
	free(data);
	return done;
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 400);
	_Static_assert(sizeof(void *) != 4 || sizeof(Piece) == 20, "Check the header in Claims.lean");
	empty_pieces();
	for (int i = 0; i < n; i++) {
		Output o = { 0 };
		size = places = 0;
		for (int k = 0; k < STEPS; k++, steps++) {
			if (!step(&o))
				fail("step %d of output %d didn't work", k, i);
			check_places(&o);
		}
		compare(&o);
		output_clear(&o);
	}
	printf("output: %ld steps, %ld copies, %ld times back\n", steps, copies, cuts);
	return finish();
}
