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
	NCLX = NAME('n', 'c', 'l', 'x'), AV1C = NAME('a', 'v', '1', 'C'), PASP = NAME('p', 'a', 's', 'p'),
	CLAP = NAME('c', 'l', 'a', 'p'), IROT = NAME('i', 'r', 'o', 't'), IMIR = NAME('i', 'm', 'i', 'r'),
	PIXI = NAME('p', 'i', 'x', 'i'), A1OP = NAME('a', '1', 'o', 'p'), LSEL = NAME('l', 's', 'e', 'l'),
	A1LX = NAME('a', '1', 'l', 'x'), CLLI = NAME('c', 'l', 'l', 'i'),
};

enum {
	/* The entry of an item has this many bytes at least. */
	LEAST_ITEM = 20,
	MOST_ITEMS = 1 << 16,
};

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

/* What only matters for the primary item. Of several properties with the same
 * name, only the first one counts. */
typedef struct {
	Cursor colors, part, turn, mirror;
} Look;

static void
take_look(Look *l, const Box *b)
{
	Cursor *to = b->name == CLAP ? &l->part : b->name == IROT ? &l->turn : b->name == IMIR ? &l->mirror : NULL;
	if (b->name == COLR) {
		/* There can be another one with a profile. */
		Cursor c = b->in;
		if (number(&c, 4) == NCLX && !l->colors.data)
			l->colors = c;
	} else if (to && !to->data) {
		*to = b->in;
	}
}

static int
finish_look(AvifFile *f, const AvifItem *item, Look *l)
{
	f->w = item->w;
	f->h = item->h;
	if (l->part.data)
		cut(f, item->w, item->h, l->part);
	/* Turn it to the left, and then mirror it: not at all, from top to bottom, or
	 * from left to right. */
	static const uint8_t orientations[3][4] = { { 1, 8, 3, 6 }, { 4, 5, 2, 7 }, { 2, 7, 4, 5 } };
	const int turn = l->turn.data ? number(&l->turn, 1) & 3 : 0, mirror = l->mirror.data ? 1 + (number(&l->mirror, 1) & 1) : 0;
	f->orientation = orientations[mirror][turn];
	if (l->colors.data) {
		f->primaries = number(&l->colors, 2);
		f->transfer = number(&l->colors, 2);
		f->matrix = number(&l->colors, 2);
		f->full_range = number(&l->colors, 1) >> 7;
		f->colors_known = 1;
	}
	return l->colors.ended || l->turn.ended || l->mirror.ended ? 422 : 0;
}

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
		item->layered |= number(&c, 1) > 0;
		return;
	case LSEL:
		item->layered |= number(&c, 2) != 0xffff;
		return;
	case COLR: case AV1C: case PASP: case CLAP: case IROT: case IMIR: case PIXI: case A1LX: case CLLI:
		return;
	default:
		item->unknown |= essential;
	}
}

/* Which properties belong to which items */
static int
read_connections(AvifFile *f, Cursor c, Look *look)
{
	const uint32_t head = number(&c, 4), wide = head & 1, count = number(&c, 4);
	for (uint32_t i = 0; i < count && !c.ended; i++) {
		AvifItem *const item = find_item(f, number(&c, head >> 24 ? 4 : 2));
		for (uint32_t left = number(&c, 1); left; left--) {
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
	Look look = { 0 };
	while (next_box(&c, 0, &b)) {
		const int status = b.name == IPMA ? read_connections(f, b.in, &look) : 422;
		if (status)
			return status;
	}
	if (c.ended)
		return 422;
	const AvifItem *const item = find_item(f, f->primary);
	return item && item->w && item->h ? finish_look(f, item, &look) : 422;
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
	return (item->type == AV01 || item->type == GRID) && item->place && !item->unknown;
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
	return status;
}

int
avif_open(AvifFile *f, const uint8_t *data, uint32_t size)
{
	*f = (AvifFile) { .data = data, .size = size };
	Cursor c = { data, 0, size, 0 }, meta = { 0 };
	Box b;
	if (size > INT32_MAX || !next_box(&c, 1, &b) || b.name != FTYP)
		return 415;
	const uint32_t brand = number(&b.in, 4);
	int still = brand == AVIF, moving = brand == AVIS, movie = 0;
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
		movie |= b.name == MOOV;
	}
	/* The first name decides what to show, if it's one of these two. */
	if (brand == AVIS || (brand != AVIF && moving && movie))
		return 415;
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

static int
read_item(const AvifFile *f, const AvifItem *item, const uint8_t **data, uint32_t *size, uint8_t **copy)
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
	if (method > 1 || (method && !f->stored.data))
		return 422;
	*copy = NULL;
	for (int pass = 0; pass < 2; pass++) {
		uint32_t done = 0;
		c.at = start;
		for (uint32_t i = 0; i < count; i++) {
			skip(&c, f->index_bytes);
			const uint64_t offset = number(&c, f->offset_bytes), length = number(&c, f->length_bytes);
			if (base > room || offset > room - base || length > room - base - offset || length > INT32_MAX - done)
				return 422;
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
		*copy = malloc(all);
		if (!*copy)
			return 413;
		*data = *copy;
	}
	*size = all;
	return 0;
}

static const AvifItem *
cell_item(const AvifFile *f, const AvifPicture *p, uint32_t i)
{
	const AvifItem *item = p->item;
	if (item->type == GRID) {
		Cursor c = { f->data, item->cells, f->size, 0 };
		const int bytes = f->wide_cells ? 4 : 2;
		skip(&c, i * bytes);
		item = i < item->cell_count ? find_item(f, number(&c, bytes)) : NULL;
	}
	if (item && p->alphas)
		item = item->alpha ? f->items + item->alpha - 1 : NULL;
	return item && item->type == AV01 && is_usable(item) ? item : NULL;
}

int
avif_cell(const AvifFile *f, const AvifPicture *p, uint32_t i, const uint8_t **data, uint32_t *size, uint8_t **copy)
{
	const AvifItem *const item = cell_item(f, p, i);
	*copy = NULL;
	/* Alpha can be without a size. */
	if (!item || (item->w && (item->w != p->cell_w || item->h != p->cell_h)))
		return 422;
	return item->layered ? 415 : read_item(f, item, data, size, copy);
}

/* How many cells a grid has, and which size the whole picture has */
static int
read_grid(const AvifFile *f, const AvifItem *item, AvifPicture *p)
{
	const uint8_t *data;
	uint8_t *copy;
	uint32_t size;
	const int status = read_item(f, item, &data, &size, &copy);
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
	if (version)
		return 415;
	if (c.ended || !w || !h || (uint32_t) p->across * p->down != item->cell_count)
		return 422;
	if (w > 8192 || h > 8192)
		return 413;
	p->w = w;
	p->h = h;
	/* The part that is shown belongs to the size that the item has. libavif has an answer if this is another one. */
	return item->w && (p->w != item->w || p->h != item->h) ? 415 : 0;
}

static int
read_picture(const AvifFile *f, const AvifItem *item, AvifPicture *p)
{
	*p = (AvifPicture) { .item = item, .w = item->w, .h = item->h, .across = 1, .down = 1, .cell_w = item->w, .cell_h = item->h };
	if (item->type != GRID)
		return 0;
	const int status = read_grid(f, item, p);
	if (status)
		return status;
	const AvifItem *const first = cell_item(f, p, 0);
	if (!first)
		return 422;
	p->cell_w = first->w;
	p->cell_h = first->h;
	/* All cells show something, and nothing is missing. */
	return p->cell_w >= 64 && p->cell_h >= 64 && p->cell_w <= 1 << 16 && p->cell_h <= 1 << 16 &&
		p->cell_w * (p->across - 1) < p->w && p->cell_h * (p->down - 1) < p->h &&
		p->cell_w * p->across >= p->w && p->cell_h * p->down >= p->h ? 0 : 422;
}

int
avif_colors(const AvifFile *f, AvifPicture *p)
{
	const AvifItem *const item = find_item(f, f->primary);
	return item && is_usable(item) ? read_picture(f, item, p) : 422;
}

int
avif_alpha(const AvifFile *f, const AvifPicture *colors, AvifPicture *p)
{
	const AvifItem *const item = colors->item;
	if (item->alpha) {
		const AvifItem *const alpha = f->items + item->alpha - 1;
		const int status = read_picture(f, alpha, p);
		if (status)
			return status;
		if (!p->w && !p->h && alpha->type != GRID) {
			/* Some programs leave out the size. */
			p->w = p->cell_w = colors->w;
			p->h = p->cell_h = colors->h;
		}
		/* libavif can change the size of alpha. */
		return p->w == colors->w && p->h == colors->h ? 0 : 415;
	}
	if (item->type != GRID)
		return 404;
	/* Each cell can have its own alpha. If one has none, the others don't count. */
	*p = *colors;
	p->alphas = 1;
	for (int i = 0; i < p->across * p->down; i++)
		if (!cell_item(f, p, i))
			return 404;
	return 0;
}
