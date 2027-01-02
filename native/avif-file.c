#include "avif-file.h"
#include <stdlib.h>
#include <string.h>

#define NAME(a, b, c, d) ((uint32_t) (a) << 24 | (b) << 16 | (c) << 8 | (d))
enum {
	FTYP = NAME('f', 't', 'y', 'p'), META = NAME('m', 'e', 't', 'a'), MOOV = NAME('m', 'o', 'o', 'v'),
	/* What a file can be, and kinds of items */
	AVIF = NAME('a', 'v', 'i', 'f'), AVIS = NAME('a', 'v', 'i', 's'),
	PICT = NAME('p', 'i', 'c', 't'), AV01 = NAME('a', 'v', '0', '1'), GRID = NAME('g', 'r', 'i', 'd'),
	/* About items */
	HDLR = NAME('h', 'd', 'l', 'r'), PITM = NAME('p', 'i', 't', 'm'), ILOC = NAME('i', 'l', 'o', 'c'),
	IINF = NAME('i', 'i', 'n', 'f'), INFE = NAME('i', 'n', 'f', 'e'), IPRP = NAME('i', 'p', 'r', 'p'),
	IPCO = NAME('i', 'p', 'c', 'o'), IPMA = NAME('i', 'p', 'm', 'a'), IREF = NAME('i', 'r', 'e', 'f'),
	IDAT = NAME('i', 'd', 'a', 't'),
	/* What connects them */
	DIMG = NAME('d', 'i', 'm', 'g'), AUXL = NAME('a', 'u', 'x', 'l'), PREM = NAME('p', 'r', 'e', 'm'),
	/* Properties */
	ISPE = NAME('i', 's', 'p', 'e'), AUXC = NAME('a', 'u', 'x', 'C'), COLR = NAME('c', 'o', 'l', 'r'),
	NCLX = NAME('n', 'c', 'l', 'x'), PROF = NAME('p', 'r', 'o', 'f'), RICC = NAME('r', 'I', 'C', 'C'), AV1C = NAME('a', 'v', '1', 'C'), PASP = NAME('p', 'a', 's', 'p'),
	CLAP = NAME('c', 'l', 'a', 'p'), IROT = NAME('i', 'r', 'o', 't'), IMIR = NAME('i', 'm', 'i', 'r'),
	PIXI = NAME('p', 'i', 'x', 'i'), A1OP = NAME('a', '1', 'o', 'p'), LSEL = NAME('l', 's', 'e', 'l'),
	A1LX = NAME('a', '1', 'l', 'x'), CLLI = NAME('c', 'l', 'l', 'i'), AUXI = NAME('a', 'u', 'x', 'i'),
	/* The parts of a track */
	TRAK = NAME('t', 'r', 'a', 'k'), TKHD = NAME('t', 'k', 'h', 'd'), TREF = NAME('t', 'r', 'e', 'f'),
	EDTS = NAME('e', 'd', 't', 's'), ELST = NAME('e', 'l', 's', 't'), MDIA = NAME('m', 'd', 'i', 'a'),
	MDHD = NAME('m', 'd', 'h', 'd'), MINF = NAME('m', 'i', 'n', 'f'), STBL = NAME('s', 't', 'b', 'l'),
	STSD = NAME('s', 't', 's', 'd'), STTS = NAME('s', 't', 't', 's'), STSC = NAME('s', 't', 's', 'c'),
	STSZ = NAME('s', 't', 's', 'z'), STCO = NAME('s', 't', 'c', 'o'), CO64 = NAME('c', 'o', '6', '4'),
};

enum {
	/* The entry of an item has this many bytes at least. */
	LEAST_ITEM = 20,
	LONGEST = 16384,
	MOST_ITEMS = 1 << 16, MOST_FRAMES = 2000,
	/* The start of the description of the frames, before its properties */
	DESCRIPTION = 78,
};

/* The kind of items that have a picture */
#ifdef HEIC
enum {
	CODED = NAME('h', 'v', 'c', '1'), HVCC = NAME('h', 'v', 'c', 'C'),
	/* An item that only turns or cuts another one, and several of them on top of each other */
	IDEN = NAME('i', 'd', 'e', 'n'), IOVL = NAME('i', 'o', 'v', 'l'),
	/* So many of them can refer to each other. */
	MOST_STEPS = 8,
};
#else
enum { CODED = AV01 };
#endif

/* A number with up to 8 bytes */
static uint64_t
number(Cursor *c, int size)
{
	uint64_t n = 0;
	if (c->end - c->at < (uint32_t) size) {
		c->at = c->end;
		c->ended = 1;
		return 0;
	}
	for (int i = 0; i < size; i++)
		n = n << 8 | c->data[c->at++];
	return n;
}

static void
skip(Cursor *c, uint32_t size)
{
	if (c->end - c->at < size) {
		c->at = c->end;
		c->ended = 1;
	} else {
		c->at += size;
	}
}

/* Go on to the next box. Returns 0 if there is none, or if it's damaged. The
 * last one in the file may be incomplete, or doesn't tell its size. */
static int
next_box(Cursor *c, int outer, Box *b)
{
	if (c->at >= c->end)
		return 0;
	const uint32_t start = c->at, room = c->end - start;
	uint64_t size = number(c, 4);
	b->name = number(c, 4);
	if (size == 1)
		size = number(c, 8);
	else if (!size && outer)
		size = room;
	if (outer && size > room)
		size = room;
	if (c->ended || size < c->at - start || size > room) {
		c->ended = 1;
		return 0;
	}
	b->in = (Cursor) { c->data, c->at, start + size, 0 };
	c->at = start + size;
	return 1;
}

/* ---- Items ---- */

/* The table is almost always sorted already. */
static void
sort_items(AvifItem *items, uint32_t count)
{
	for (uint32_t gap = count / 2; gap; gap /= 2)
		for (uint32_t i = gap; i < count; i++) {
			const AvifItem item = items[i];
			uint32_t to = i;
			for (; to >= gap && items[to - gap].id > item.id; to -= gap)
				items[to] = items[to - gap];
			items[to] = item;
		}
}

static AvifItem *
find_item(const AvifFile *f, uint32_t id)
{
	uint32_t low = 0, high = f->item_count;
	while (low < high) {
		const uint32_t middle = low + (high - low) / 2;
		if (f->items[middle].id == id)
			return f->items + middle;
		if (f->items[middle].id < id)
			low = middle + 1;
		else
			high = middle;
	}
	return NULL;
}

/* Which items there are */
static int
read_items(AvifFile *f, Cursor c)
{
	const uint32_t version = number(&c, 4) >> 24, count = number(&c, version ? 4 : 2);
	if (!count || count > (c.end - c.at) / LEAST_ITEM)
		return 422;
	if (count > MOST_ITEMS)
		return 413;
	f->items = calloc(count, sizeof(AvifItem));
	if (!f->items)
		return 413;
	for (uint32_t i = 0; i < count; i++) {
		Box b;
		if (!next_box(&c, 0, &b) || b.name != INFE)
			return 422;
		const uint32_t version = number(&b.in, 4) >> 24;
		f->items[i].id = number(&b.in, version == 2 ? 2 : 4);
		skip(&b.in, 2);
		f->items[i].type = number(&b.in, 4);
		f->items[i].layer = -1;
		if (b.in.ended || (version != 2 && version != 3))
			return 422;
	}
	f->item_count = count;
	sort_items(f->items, count);
	return 0;
}

/* Where the data of items is */
static int
read_places(AvifFile *f, Cursor c)
{
	f->version = number(&c, 4) >> 24;
	const uint32_t sizes = number(&c, 2), id_bytes = f->version < 2 ? 2 : 4, count = number(&c, id_bytes);
	f->offset_bytes = sizes >> 12;
	f->length_bytes = sizes >> 8 & 15;
	f->base_bytes = sizes >> 4 & 15;
	f->index_bytes = f->version ? sizes & 15 : 0;
	/* 0, 4 or 8 bytes */
	if (f->version > 2 || sizes & 0x3330 || f->index_bytes & 3 ||
		f->offset_bytes > 8 || f->length_bytes > 8 || f->base_bytes > 8 || f->index_bytes > 8)
		return 422;
	for (uint32_t i = 0; i < count && !c.ended; i++) {
		AvifItem *const item = find_item(f, number(&c, id_bytes));
		if (item) {
			if (item->place)
				return 422;
			item->place = c.at;
		}
		skip(&c, (f->version ? 4 : 2) + f->base_bytes);
		skip(&c, number(&c, 2) * (f->index_bytes + f->offset_bytes + f->length_bytes));
	}
	return c.ended ? 422 : 0;
}

/* ---- Properties ---- */

/* Is this the property of alpha? */
static int
is_alpha(Cursor c)
{
	static const char *const names[] = { "urn:mpeg:mpegB:cicp:systems:auxiliary:alpha", "urn:mpeg:hevc:2015:auxid:1" };
	skip(&c, 4);
	for (int i = 0; i < 2; i++) {
		const uint32_t size = strlen(names[i]) + 1;
		if (c.end - c.at >= size && !memcmp(c.data + c.at, names[i], size))
			return 1;
	}
	return 0;
}

/* A part of one side: it has `n / d` pixels, and its center is `n / d` pixels
 * behind the one of the side. Returns where it starts, or -1 if these numbers
 * make no sense. */
static int
part_of(int side, Cursor *c, Cursor *middle, int *length)
{
	const int64_t n = (int32_t) number(c, 4), d = (int32_t) number(c, 4);
	const int64_t off_n = (int32_t) number(middle, 4), off_d = (int32_t) number(middle, 4);
	if (n <= 0 || d <= 0 || off_d <= 0 || n % d || n / d > side)
		return -1;
	*length = n / d;
	/* In halves of a pixel */
	const int64_t start = (side - n / d) * off_d + 2 * off_n;
	if (start < 0 || start % (2 * off_d) || start / (2 * off_d) > side - n / d)
		return -1;
	return start / (2 * off_d);
}

/* Like in browsers, damaged numbers have no effect. */
static void
cut(AvifFile *f, int all_w, int all_h, Cursor c)
{
	/* The sizes, and then both centers */
	Cursor middle = c;
	int w, h;
	skip(&middle, 16);
	const int x = part_of(all_w, &c, &middle, &w), y = x < 0 ? -1 : part_of(all_h, &c, &middle, &h);
	if (y < 0 || middle.ended)
		return;
	f->x = x;
	f->y = y;
	f->w = w;
	f->h = h;
}

static void
take_look(AvifLook *l, const Box *b)
{
	Cursor *to = b->name == CLAP ? &l->part : b->name == IROT ? &l->turn : b->name == IMIR ? &l->mirror : NULL;
	if (b->name == COLR) {
		/* There can be one with numbers, and another one with a profile. */
		Cursor c = b->in;
		const uint32_t kind = number(&c, 4);
		if (kind == NCLX && !l->colors.data)
			l->colors = c;
		if ((kind == PROF || kind == RICC) && !l->profile.data)
			l->profile = c;
	} else if (to && !to->data) {
		*to = b->in;
	}
}

/* As in EXIF data: turn it to the left, and then mirror it: not at all, from top to bottom, or from left to right. */
static const uint8_t orientations[3][4] = { { 1, 8, 3, 6 }, { 4, 5, 2, 7 }, { 2, 7, 4, 5 } };

static int
finish_colors(AvifFile *f, AvifLook *l)
{
	if (l->colors.data) {
		f->primaries = number(&l->colors, 2);
		f->transfer = number(&l->colors, 2);
		f->matrix = number(&l->colors, 2);
		f->full_range = number(&l->colors, 1) >> 7;
		f->colors_known = 1;
	}
	f->profile = l->profile;
	return l->colors.ended ? 422 : 0;
}

#ifndef HEIC
static int
finish_look(AvifFile *f, int w, int h, AvifLook *l)
{
	f->w = w;
	f->h = h;
	if (l->part.data)
		cut(f, w, h, l->part);
	const int turn = l->turn.data ? number(&l->turn, 1) & 3 : 0, mirror = l->mirror.data ? 1 + (number(&l->mirror, 1) & 1) : 0;
	f->orientation = orientations[mirror][turn];
	return finish_colors(f, l) || l->turn.ended || l->mirror.ended ? 422 : 0;
}
#endif

static void
take_property(AvifItem *item, const Box *b, int essential)
{
	Cursor c = b->in;
	switch (b->name) {
	case ISPE:
		if (item->w)
			return;
		skip(&c, 4);
		const uint32_t w = number(&c, 4), h = number(&c, 4);
		/* Larger ones are too large anyway. */
		item->w = w < 1 << 16 ? w : 1 << 16;
		item->h = h < 1 << 16 ? h : 1 << 16;
		return;
	case AUXC:
		item->is_alpha |= is_alpha(c);
		return;
	case A1OP:
		item->point = number(&c, 1) & 31;
		return;
	case LSEL:
		const uint32_t layer = number(&c, 2);
		item->layer = layer == 0xffff ? -1 : layer < 4 ? layer : 4;
		return;
	case A1LX:
		const int bytes = number(&c, 1) & 1 ? 4 : 2;
		for (int i = 0; i < 3; i++)
			item->layer_sizes[i] = number(&c, bytes);
		return;
#ifdef HEIC
	case HVCC:
		if (!item->config.data)
			item->config = c;
		return;
#endif
	case COLR: case AV1C: case PASP: case CLAP: case IROT: case IMIR: case PIXI: case CLLI:
		return;
	default:
		item->unknown |= essential;
	}
}

/* Which properties belong to which items */
static int
read_connections(AvifFile *f, Cursor c, AvifLook *look)
{
	const uint32_t head = number(&c, 4), wide = head & 1, count = number(&c, 4);
	for (uint32_t i = 0; i < count && !c.ended; i++) {
		AvifItem *const item = find_item(f, number(&c, head >> 24 ? 4 : 2));
		uint32_t left = number(&c, 1);
#ifdef HEIC
		if (item && !item->listed) {
			item->list = c.at;
			item->listed = left;
			item->wide = wide;
		}
#endif
		for (; left; left--) {
			const uint32_t v = number(&c, 1 + wide), essential = v >> (wide ? 15 : 7), index = v & (wide ? 0x7fff : 0x7f);
			if (index > f->property_count)
				return 422;
			if (!index || !item)
				continue;
			take_property(item, f->properties + index - 1, essential);
			if (item->id == f->primary)
				take_look(look, f->properties + index - 1);
		}
	}
	return c.ended ? 422 : 0;
}

static int
read_properties(AvifFile *f, Cursor c)
{
	Box all, b;
	if (!next_box(&c, 0, &all) || all.name != IPCO)
		return 422;
	uint32_t count = 0;
	Cursor in = all.in;
	while (next_box(&in, 0, &b))
		count++;
	if (!count || in.ended)
		return 422;
	f->properties = calloc(count, sizeof(Box));
	if (!f->properties)
		return 413;
	in = all.in;
	for (; f->property_count < count; f->property_count++)
		next_box(&in, 0, f->properties + f->property_count);
	AvifLook look = { 0 };
	while (next_box(&c, 0, &b)) {
		const int status = b.name == IPMA ? read_connections(f, b.in, &look) : 422;
		if (status)
			return status;
	}
	if (c.ended)
		return 422;
#ifdef HEIC
	return 0;
#else
	const AvifItem *const item = find_item(f, f->primary);
	return item && item->w && item->h ? finish_look(f, item->w, item->h, &look) : 422;
#endif
}

/* ---- What connects items ---- */

static int
read_references(AvifFile *f, Cursor c)
{
	const uint32_t version = number(&c, 4) >> 24, bytes = version ? 4 : 2;
	if (version > 1)
		return 0;
	f->wide_cells = version;
	Box b;
	while (next_box(&c, 0, &b)) {
		/* As in libavif, the next one follows on the last number, whatever the size
		 * of this one says. */
		Cursor ids = { c.data, b.in.at, c.end, 0 };
		AvifItem *const item = find_item(f, number(&ids, bytes));
		const uint32_t count = number(&ids, 2);
		if (count * bytes > ids.end - ids.at)
			return 422;
		c.at = ids.at + count * bytes;
		if (!item)
			continue;
		if (b.name == DIMG) {
			if (item->cells)
				return 422;
			item->cells = ids.at;
			item->cell_count = count;
		} else if (b.name == AUXL || b.name == PREM) {
			uint32_t *const to = b.name == AUXL ? &item->alpha_for : &item->multiplied_by;
			for (uint32_t i = 0; i < count; i++) {
				const uint32_t id = number(&ids, bytes);
				/* The primary item matters most. */
				if (*to != f->primary)
					*to = id;
			}
		}
	}
	return c.ended ? 422 : 0;
}

static int
is_usable(const AvifItem *item)
{
#ifdef HEIC
	if (item->type == IOVL && item->place && !item->unknown)
		return 1;
#endif
	return (item->type == CODED || item->type == GRID) && item->place && !item->unknown;
}

/* The pieces of the data of an item, and where they start counting */
static Cursor
find_pieces(const AvifFile *f, const AvifItem *item, int *method, uint64_t *base, uint32_t *count)
{
	Cursor c = { f->data, item->place, f->size, 0 };
	*method = f->version ? number(&c, 2) & 15 : 0;
	skip(&c, 2);
	*base = number(&c, f->base_bytes);
	*count = number(&c, 2);
	return c;
}

static int
has_data(const AvifFile *f, const AvifItem *item)
{
	int method;
	uint64_t base, all = 0;
	uint32_t count;
	Cursor c = find_pieces(f, item, &method, &base, &count);
	for (; count > 0 && !all; count--) {
		skip(&c, f->index_bytes + f->offset_bytes);
		all = number(&c, f->length_bytes);
	}
	return all > 0;
}

static void
connect_alpha(AvifFile *f)
{
	for (uint32_t i = 0; i < f->item_count; i++) {
		const AvifItem *const alpha = f->items + i;
		AvifItem *const colors = alpha->is_alpha && alpha->alpha_for && is_usable(alpha) && has_data(f, alpha) ? find_item(f, alpha->alpha_for) : NULL;
		if (colors && !colors->alpha)
			colors->alpha = i + 1;
	}
}

/* Another item that this one refers to: a cell of it, or NULL */
static AvifItem *
find_part(const AvifFile *f, const AvifItem *item, uint32_t i)
{
	Cursor c = { f->data, item->cells, f->size, 0 };
	const int bytes = f->wide_cells ? 4 : 2;
	skip(&c, i * bytes);
	return i < item->cell_count ? find_item(f, number(&c, bytes)) : NULL;
}

#ifdef HEIC
/* ---- What is shown ---- */

/* What is done to a picture: it's turned to the left, and then mirrored from left to right. */
typedef struct {
	int turn, mirror;
} Moves;

/* Cut what was turned and mirrored already. */
static void
cut_moved(AvifFile *f, Moves m, Cursor c)
{
	const int x = f->x, y = f->y, w = f->w, h = f->h, all_w = m.turn & 1 ? h : w, all_h = m.turn & 1 ? w : h;
	cut(f, all_w, all_h, c);
	/* Is there anything to cut? */
	if (f->w == w && f->h == h && f->x == x && f->y == y)
		return;
	const int part_w = f->w, part_h = f->h, left = m.mirror ? all_w - part_w - f->x : f->x, top = f->y;
	f->x = x + (m.turn == 0 ? left : m.turn == 1 ? w - top - part_h : m.turn == 2 ? w - left - part_w : top);
	f->y = y + (m.turn == 0 ? top : m.turn == 1 ? left : m.turn == 2 ? h - top - part_h : h - left - part_w);
	f->w = m.turn & 1 ? part_h : part_w;
	f->h = m.turn & 1 ? part_w : part_h;
}

/* Find the item with the pixels, and do what the properties of all items on the way say, in their order. */
static int
follow(AvifFile *f, AvifItem *item, AvifLook *look, Moves *m, int steps)
{
	Cursor list = { f->data, item->list, f->size, 0 };
	for (int pass = 0; pass < 2; pass++) {
		for (int i = 0; i < item->listed; i++) {
			const uint32_t index = number(&list, 1 + item->wide) & (item->wide ? 0x7fff : 0x7f);
			if (!index)
				continue;
			Box b = f->properties[index - 1];
			if (!pass) {
				take_look(look, &b);
			} else if (b.name == CLAP) {
				cut_moved(f, *m, b.in);
			} else if (b.name == IROT) {
				const int turn = number(&b.in, 1);
				m->turn = (m->turn + (m->mirror ? -turn : turn)) & 3;
			} else if (b.name == IMIR) {
				/* From top to bottom is the same as from left to right after two turns. */
				m->turn = (m->turn + (number(&b.in, 1) & 1 ? 0 : 2)) & 3;
				m->mirror ^= 1;
			}
			if (b.in.ended)
				return 422;
		}
		if (pass)
			break;
		list.at = item->list;
		if (item->type != IDEN) {
			if (!item->w || !item->h)
				return 422;
			f->shown = item;
			f->w = item->w;
			f->h = item->h;
			continue;
		}
		AvifItem *const next = item->cell_count == 1 && steps < MOST_STEPS ? find_part(f, item, 0) : NULL;
		const int status = next ? follow(f, next, look, m, steps + 1) : 422;
		if (status)
			return status;
		/* It can also have the alpha, in the form that it has until here. */
		if (item->alpha && !f->shown->alpha) {
			if (m->turn || m->mirror || f->w != f->shown->w || f->h != f->shown->h)
				return 415;
			f->shown->alpha = item->alpha;
			if (item->multiplied_by)
				f->shown->multiplied_by = item->multiplied_by;
		}
	}
	return 0;
}

static int
show(AvifFile *f, AvifItem *item)
{
	AvifLook look = { 0 };
	Moves m = { 0 };
	f->x = f->y = f->colors_known = 0;
	if (!item)
		return 422;
	const int status = follow(f, item, &look, &m, 0);
	if (status)
		return status;
	f->orientation = orientations[2 * m.mirror][m.turn];
	/* Sometimes, only the cells say what their colors mean. */
	AvifItem *const cell = f->shown->type == GRID ? find_part(f, f->shown, 0) : NULL;
	if (cell && (!look.colors.data || !look.profile.data)) {
		const AvifFile now = *f;
		const int status = follow(f, cell, &look, &m, MOST_STEPS);
		*f = now;
		if (status)
			return status;
	}
	return finish_colors(f, &look);
}

int
avif_is_pile(const AvifPicture *p)
{
	return p->item->type == IOVL;
}

/* A pile begins with a color and the size of the picture, and then it has the places of its parts. */
static int
open_pile(const AvifFile *f, const AvifPicture *p, Cursor *c, uint8_t **copy, int *bytes)
{
	const uint8_t *data;
	uint32_t size;
	const int status = avif_data(f, p->item, &data, &size, copy);
	if (status)
		return status;
	*c = (Cursor) { data, 0, size, 0 };
	const int version = number(c, 1);
	*bytes = number(c, 1) & 1 ? 4 : 2;
	return version ? 415 : 0;
}

int
avif_behind(const AvifFile *f, const AvifPicture *p, uint8_t color[3])
{
	Cursor c = { 0 };
	uint8_t *copy = NULL;
	int bytes;
	int status = open_pile(f, p, &c, &copy, &bytes);
	if (!status) {
		for (int i = 0; i < 3; i++)
			color[i] = number(&c, 2) >> 8;
		skip(&c, 2);
		const uint32_t w = number(&c, bytes), h = number(&c, bytes);
		status = w != (uint32_t) p->w || h != (uint32_t) p->h || c.ended ? 422 : 0;
	}
	free(copy);
	return status;
}

/* A number that can be less than 0. Pictures aren't larger than this. */
static int
place(Cursor *c, int bytes)
{
	const uint32_t n = number(c, bytes);
	const int32_t v = bytes == 2 ? (int16_t) n : (int32_t) n;
	return v < -(1 << 16) ? -(1 << 16) : v > 1 << 16 ? 1 << 16 : v;
}

int
avif_part(const AvifFile *f, const AvifPicture *p, uint32_t i, AvifFile *part, int *x, int *y)
{
	if (i >= p->item->cell_count)
		return 404;
	Cursor c = { 0 };
	uint8_t *copy = NULL;
	int bytes;
	int status = open_pile(f, p, &c, &copy, &bytes);
	if (!status) {
		skip(&c, 8 + 2 * bytes + 2 * bytes * i);
		*x = place(&c, bytes);
		*y = place(&c, bytes);
		*part = *f;
		status = c.ended ? 422 : show(part, find_part(f, p->item, i));
	}
	if (!status && part->shown->type == IOVL)
		status = 415;
	free(copy);
	return status;
}
#else
/* ---- Tracks ---- */

/* Three quarter turns and mirrors, as numbers of 16 or 30 bits behind the point: where a pixel to the right and one
 * below lead to */
static void
read_matrix(AvifTrack *t, Cursor c)
{
	uint32_t m[9];
	for (int i = 0; i < 9; i++)
		m[i] = number(&c, 4);
	const uint32_t one = 1 << 16;
	if (m[2] || m[5] || m[8] != 1 << 30)
		return;
	if (!m[1] && !m[3] && (m[0] == one || m[0] == -one) && (m[4] == one || m[4] == -one)) {
		t->turn = m[0] == one ? 0 : 2;
		t->mirror = m[0] != m[4];
	} else if (!m[0] && !m[4] && (m[1] == one || m[1] == -one) && (m[3] == one || m[3] == -one)) {
		t->turn = m[3] == one ? 1 : 3;
		t->mirror = m[1] == m[3];
	}
}

static int
read_track_head(AvifTrack *t, Cursor c)
{
	const uint32_t version = number(&c, 4) >> 24, bytes = version ? 8 : 4;
	skip(&c, 2 * bytes);
	t->id = number(&c, 4);
	skip(&c, 4);
	t->duration = number(&c, bytes);
	if (t->duration == (version ? UINT64_MAX : UINT32_MAX))
		t->duration = 0;
	skip(&c, 16);
	read_matrix(t, c);
	skip(&c, 36);
	t->w = number(&c, 4) >> 16;
	t->h = number(&c, 4) >> 16;
	return c.ended || version > 1 ? 422 : 0;
}

/* The first description of frames with AV1 data, and its properties */
static int
read_description(AvifTrack *t, Cursor c)
{
	Box b, property;
	skip(&c, 8);
	while (!t->is_av1 && next_box(&c, 0, &b)) {
		if (b.name != AV01)
			continue;
		t->is_av1 = 1;
		skip(&b.in, DESCRIPTION);
		while (next_box(&b.in, 0, &property)) {
			take_look(&t->look, &property);
			t->is_other |= property.name == AUXI && !is_alpha(property.in);
		}
	}
	return c.ended || b.in.ended ? 422 : 0;
}

/* A list with an entry for frames, chunks or times. It starts with its length. */
static int
take_list(Cursor *to, Cursor c, uint32_t bytes)
{
	if (to->data || number(&c, 4) >> 24)
		return 422;
	const uint32_t count = number(&c, 4);
	*to = c;
	if (c.ended || count > (c.end - c.at) / bytes)
		return 422;
	to->end = c.at + count * bytes;
	return 0;
}

static int
read_track(AvifTrack *t, Cursor c, int depth)
{
	Box b;
	int status = 0;
	while (!status && next_box(&c, 0, &b)) {
		Cursor in = b.in;
		switch (b.name) {
		case TREF: case EDTS: case MDIA: case MINF: case STBL:
			status = depth < 4 ? read_track(t, in, depth + 1) : 422;
			break;
		case TKHD:
			status = read_track_head(t, in);
			break;
		case AUXL:
			t->alpha_for = number(&in, 4);
			break;
		case PREM:
			t->multiplied_by = number(&in, 4);
			break;
		case MDHD:
			skip(&in, number(&in, 4) >> 24 ? 16 : 8);
			t->second = number(&in, 4);
			break;
		case ELST:
			const uint32_t head = number(&in, 4), count = number(&in, 4);
			t->edited = 1;
			if (!(head & 1))
				break;
			t->once = number(&in, head >> 24 ? 8 : 4);
			t->repeats = 1;
			if (count != 1 || !t->once)
				return 422;
			break;
		case STSD:
			status = read_description(t, in);
			break;
		case STTS:
			status = take_list(&t->times, in, 8);
			break;
		case STSC:
			status = take_list(&t->runs, in, 12);
			break;
		case STSZ:
			/* The size of all of them comes first. */
			Cursor size = in;
			skip(&size, 4);
			t->same_size = number(&size, 4);
			if (!t->same_size) {
				skip(&in, 4);
				status = take_list(&t->sizes, in, 4);
			}
			break;
		case STCO: case CO64:
			t->wide = b.name == CO64;
			status = take_list(&t->chunks, in, t->wide ? 8 : 4);
			break;
		}
		if (in.ended)
			return 422;
	}
	return c.ended ? 422 : status;
}

int
avif_frame(const AvifFile *f, const AvifTrack *t, AvifFrame *n)
{
	if (!n->chunk && !n->left) {
		n->chunks = t->chunks;
		n->runs = t->runs;
		n->sizes = t->sizes;
		n->times = t->times;
		n->next_run = number(&n->runs, 4);
		n->next_in_chunk = number(&n->runs, 4);
		skip(&n->runs, 4);
		if (n->next_run != 1)
			return 422;
		n->duration = 1;
	}
	if (!n->left) {
		n->at = number(&n->chunks, t->wide ? 8 : 4);
		n->chunk++;
		if (n->chunk == n->next_run) {
			/* The numbers of chunks grow. */
			n->in_chunk = n->next_in_chunk;
			if (n->runs.at < n->runs.end) {
				n->next_run = number(&n->runs, 4);
				n->next_in_chunk = number(&n->runs, 4);
				skip(&n->runs, 4);
				if (n->next_run <= n->chunk)
					return 422;
			}
		}
		n->left = n->in_chunk;
	}
	n->size = t->same_size ? t->same_size : number(&n->sizes, 4);
	if (n->chunks.ended || n->runs.ended || n->sizes.ended || !n->left || !n->size || n->at > f->size || n->size > f->size - n->at)
		return 422;
	n->data = f->data + n->at;
	n->at += n->size;
	n->left--;
	/* The last time is also for all frames after it. */
	while (!n->same_time && n->times.at < n->times.end) {
		n->same_time = number(&n->times, 4);
		n->duration = number(&n->times, 4);
	}
	n->same_time -= n->same_time > 0;
	return 0;
}

/* Is there a frame after this one? */
static int
has_more(const AvifFrame *n)
{
	return n->left || n->chunks.at < n->chunks.end;
}

/* The first track with colors, and the one with alpha for it */
static int
read_movie(AvifFile *f, Cursor c)
{
	Cursor again = c;
	Box b;
	AvifTrack *const t = &f->track;
	while (!t->id && next_box(&c, 0, &b)) {
		if (b.name != TRAK)
			continue;
		const int status = read_track(t, b.in, 0);
		if (status)
			return status;
		if (!t->is_av1 || t->alpha_for || t->chunks.at == t->chunks.end)
			*t = (AvifTrack) { 0 };
	}
	if (!t->id || !t->w || !t->h)
		return 422;
	while (!f->alpha_track.id && next_box(&again, 0, &b)) {
		AvifTrack *const alpha = &f->alpha_track;
		if (b.name != TRAK)
			continue;
		const int status = read_track(alpha, b.in, 0);
		if (status)
			return status;
		if (!alpha->is_av1 || alpha->is_other || alpha->alpha_for != t->id || alpha->chunks.at == alpha->chunks.end)
			*alpha = (AvifTrack) { 0 };
	}
	AvifFrame frame = { 0 };
	do {
		const int status = avif_frame(f, t, &frame);
		if (status)
			return status;
	} while (++f->frames <= MOST_FRAMES && has_more(&frame));
	if (f->frames > MOST_FRAMES)
		return 413;
	/* Without a length or this list, it goes on forever. */
	f->loops = t->edited && !t->repeats ? 1 : 0;
	if (t->repeats && t->duration) {
		const uint64_t loops = t->duration / t->once + (t->duration % t->once != 0);
		f->loops = loops > INT32_MAX ? 0 : loops;
	}
	const int status = finish_look(f, t->w, t->h, &t->look);
	if (!t->look.turn.data && !t->look.mirror.data)
		f->orientation = orientations[t->mirror][t->turn];
	return status;
}

#endif

/* ---- The file ---- */

static int
read_meta(AvifFile *f, Cursor c)
{
	static const uint32_t names[] = { PITM, IINF, ILOC, IPRP, IREF, IDAT };
	Cursor found[6] = { { 0 } };
	Box b;
	skip(&c, 4);
	if (!next_box(&c, 0, &b) || b.name != HDLR)
		return 422;
	skip(&b.in, 8);
	if (number(&b.in, 4) != PICT)
		return 422;
	while (next_box(&c, 0, &b))
		for (int i = 0; i < 6; i++)
			if (b.name == names[i]) {
				if (found[i].data)
					return 422;
				found[i] = b.in;
			}
	/* Only references and data between the boxes can be missing. */
	if (c.ended || !found[0].data || !found[1].data || !found[2].data || !found[3].data)
		return 422;
	f->primary = number(&found[0], number(&found[0], 4) >> 24 ? 4 : 2);
	f->stored = found[5];
	int status = f->primary ? read_items(f, found[1]) : 422;
	if (!status)
		status = read_places(f, found[2]);
	if (!status)
		status = read_properties(f, found[3]);
	if (!status && found[4].data)
		status = read_references(f, found[4]);
	if (!status)
		connect_alpha(f);
#ifdef HEIC
	if (!status)
		status = show(f, find_item(f, f->primary));
#endif
	return status;
}

int
avif_open(AvifFile *f, const uint8_t *data, uint32_t size)
{
	*f = (AvifFile) { .data = data, .size = size };
	Cursor c = { data, 0, size, 0 }, meta = { 0 }, movie = { 0 };
	Box b;
	if (size > INT32_MAX || !next_box(&c, 1, &b) || b.name != FTYP)
		return 415;
#ifdef HEIC
	/* identify() has seen that it's one of these. Their animations aren't supported. */
	while (!meta.data && next_box(&c, 1, &b))
		if (b.name == META)
			meta = b.in;
	(void) movie;
	f->described = meta.data && c.at < size;
	f->here = size;
#else
	const uint32_t brand = number(&b.in, 4);
	int still = brand == AVIF, moving = brand == AVIS;
	skip(&b.in, 4);
	while (b.in.end - b.in.at >= 4) {
		const uint32_t other = number(&b.in, 4);
		still |= other == AVIF;
		moving |= other == AVIS;
	}
	if (!still && !moving)
		return 415;
	while (next_box(&c, 1, &b)) {
		if (b.name == META && !meta.data)
			meta = b.in;
		if (b.name == MOOV && !movie.data)
			movie = b.in;
	}
	/* The first name decides what to show, if it's one of these two. */
	if (brand == AVIS || (brand != AVIF && moving && movie.data))
		return movie.data ? read_movie(f, movie) : 422;
#endif
	return meta.data ? read_meta(f, meta) : 422;
}

void
avif_close(AvifFile *f)
{
	free(f->items);
	free(f->properties);
	f->items = NULL;
	f->properties = NULL;
}

/* ---- Pictures ---- */

int
avif_data(const AvifFile *f, const AvifItem *item, const uint8_t **data, uint32_t *size, uint8_t **copy)
{
	int method;
	uint64_t base;
	uint32_t count;
	Cursor c = find_pieces(f, item, &method, &base, &count);
	const uint32_t start = c.at;
	/* The place is in the file, or in the data between the boxes. */
	const uint8_t *const from = method ? f->data + f->stored.at : f->data;
	const uint32_t room = method ? f->stored.end - f->stored.at : f->size;
	uint32_t all = 0;
	int later = 0;
	*copy = NULL;
	if (method > 1 || (method && !f->stored.data))
		return 422;
	for (int pass = 0; pass < 2; pass++) {
		uint32_t done = 0;
		c.at = start;
		for (uint32_t i = 0; i < count; i++) {
			skip(&c, f->index_bytes);
			const uint64_t offset = number(&c, f->offset_bytes), length = number(&c, f->length_bytes);
			if (base > room || offset > room - base || length > room - base - offset || length > INT32_MAX - done)
				return 422;
#ifdef HEIC
			later |= !method && base + offset + length > f->here;
#endif
			if (!pass)
				*data = from + base + offset;
			else
				memcpy(*copy + done, from + base + offset, length);
			done += length;
		}
		all = done;
		if (!all || c.ended)
			return 422;
		if (count == 1 || pass)
			break;
		if (later)
			return NOT_HERE;
		*copy = malloc(all);
		if (!*copy)
			return 413;
		*data = *copy;
	}
	*size = all;
	return later ? NOT_HERE : 0;
}

const AvifItem *
avif_cell(const AvifFile *f, const AvifPicture *p, uint32_t i)
{
	const AvifItem *item = p->item;
	if (item->type == GRID)
		item = find_part(f, item, i);
	if (item && p->alphas)
		item = item->alpha ? f->items + item->alpha - 1 : NULL;
	if (!item || item->type != CODED || !is_usable(item))
		return NULL;
	/* All cells have the same size. Only that of alpha can be another one, or missing. */
	const int other = item->w && p->cell_w && p->item->type == GRID && !p->alphas && (item->w != p->cell_w || item->h != p->cell_h);
	return other ? NULL : item;
}

/* How many cells a grid has, and which size the whole picture has */
static int
read_grid(const AvifFile *f, const AvifItem *item, AvifPicture *p)
{
	const uint8_t *data;
	uint8_t *copy;
	uint32_t size;
	const int status = avif_data(f, item, &data, &size, &copy);
	if (status) {
		free(copy);
		return status;
	}
	Cursor c = { data, 0, size, 0 };
	const int version = number(&c, 1), bytes = number(&c, 1) & 1 ? 4 : 2;
	p->down = 1 + number(&c, 1);
	p->across = 1 + number(&c, 1);
	const uint32_t w = number(&c, bytes), h = number(&c, bytes);
	free(copy);
	if (version || c.ended || !w || !h || (uint32_t) p->across * p->down != item->cell_count)
		return 422;
	if (w > LONGEST || h > LONGEST)
		return 413;
	p->w = w;
	p->h = h;
	/* The part that is shown belongs to the size that the item has. */
	return item->w && (p->w != item->w || p->h != item->h) ? 422 : 0;
}

static int
read_picture(const AvifFile *f, const AvifItem *item, AvifPicture *p)
{
	*p = (AvifPicture) { .item = item, .w = item->w, .h = item->h, .across = 1, .down = 1 };
	if (item->type != GRID) {
		p->cell_w = p->w;
		p->cell_h = p->h;
		return 0;
	}
	const int status = read_grid(f, item, p);
	if (status)
		return status;
	const AvifItem *const first = avif_cell(f, p, 0);
	if (!first)
		return 422;
	p->cell_w = first->w;
	p->cell_h = first->h;
#ifdef HEIC
	/* Some programs write small cells, or some that show nothing. */
	return p->cell_w > 0 && p->cell_h > 0 && p->cell_w <= 1 << 16 && p->cell_h <= 1 << 16 &&
		p->cell_w * p->across >= p->w && p->cell_h * p->down >= p->h ? 0 : 422;
#endif
	/* All cells show something, and nothing is missing. */
	return p->cell_w >= 64 && p->cell_h >= 64 && p->cell_w <= 1 << 16 && p->cell_h <= 1 << 16 &&
		p->cell_w * (p->across - 1) < p->w && p->cell_h * (p->down - 1) < p->h &&
		p->cell_w * p->across >= p->w && p->cell_h * p->down >= p->h ? 0 : 422;
}

int
avif_colors(const AvifFile *f, AvifPicture *p)
{
	if (f->frames) {
		*p = (AvifPicture) { .w = f->track.w, .h = f->track.h, .cell_w = f->track.w, .cell_h = f->track.h, .across = 1, .down = 1 };
		return 0;
	}
#ifdef HEIC
	const AvifItem *const item = f->shown;
	/* There are also pictures that were compressed in another way. */
	if (item->unknown || (item->type != CODED && item->type != GRID && item->type != IOVL))
		return 415;
#else
	const AvifItem *const item = find_item(f, f->primary);
#endif
	return item && is_usable(item) ? read_picture(f, item, p) : 422;
}

int
avif_alpha(const AvifFile *f, const AvifPicture *colors, AvifPicture *p)
{
	const AvifItem *const item = colors->item;
	if (f->frames)
		*p = *colors;
	if (f->frames)
		return f->alpha_track.id ? 0 : 404;
	if (item->alpha) {
		const AvifItem *const alpha = f->items + item->alpha - 1;
		const int status = read_picture(f, alpha, p);
		if (status)
			return status;
		if (alpha->type != GRID) {
			/* It can have another size, and some programs leave it out. */
			p->w = p->cell_w = colors->w;
			p->h = p->cell_h = colors->h;
		}
		return p->w && p->h && p->cell_w && p->cell_h ? 0 : 422;
	}
	if (item->type != GRID)
		return 404;
	/* Each cell can have its own alpha. If one has none, the others don't count. */
	*p = *colors;
	p->alphas = 1;
	for (int i = 0; i < p->across * p->down; i++)
		if (!avif_cell(f, p, i))
			return 404;
	return 0;
}
