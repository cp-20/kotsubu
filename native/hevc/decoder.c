/* Leads the parts of the decoder through a picture: ITU-T H.265, sections 7.3.8.1
 * and 9.3.1 */
#include <stdlib.h>
#include <string.h>
#include "decoder.h"
#include "parse.h"
#include "pixels-all.h"
#include "tables.h"
#include "transforms.h"

typedef struct {
	const uint8_t *data;
	uint32_t size;
} Unit;

/* The current tile of a lane, and where its data is */
typedef struct {
	Lane lane;
	/* Is there a slice, or one that begins later? */
	int running, waiting;
	Slice next;
	Unit next_unit;
	/* Where the unit after that is in the data */
	uint32_t at;
	/* For each row of tiles, if there are columns: the units of the slice with the
	 * beginning of the tile, and of the one that this slice depends on */
	uint32_t units[ROWS], parents[ROWS];
} Column;

typedef struct HevcDecoder {
	Sequence sequence;
	Picture picture;
	/* Where these were found outside of the data, or NULL, and the number of the picture's description */
	const uint8_t *sets;
	int id;
	const uint8_t *data;
	uint32_t size;
	/* Where its first slice is in the data */
	uint32_t at;
	/* The next row of trees */
	int row;
	int rough;
	Column *column;
	/* For the whole width */
	Notes notes;
	void *plain[3], *before[3], *line;
} Frame;

/* Nothing stays in it from one tree to the next one, so all decoders share it. */
static Tree tree;

static uint32_t
number_at(const uint8_t *p)
{
	return (uint32_t) p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3];
}

/* The unit of an item at `at`, which goes on to the next one */
static int
item_unit(const uint8_t *data, uint32_t size, uint32_t *at, Unit *unit)
{
	if (size - *at < 4)
		return 0;
	const uint32_t length = number_at(data + *at);
	if (length < 2 || length > size - *at - 4)
		return 0;
	*unit = (Unit) { data + *at + 4, length };
	*at += 4 + length;
	return 1;
}

/* Is this a part of a picture, and not of additional layers? */
static int
is_slice(Unit u)
{
	const int kind = unit_kind(u.data);
	return u.size > 2 && !(u.data[0] & 1) && u.data[1] < 8 && (kind < 10 || (kind >= UNIT_IRAP && kind < 22));
}

static int
is_layer_0(Unit u)
{
	return !(u.data[0] & 1) && u.data[1] < 8;
}

/* The descriptions of pictures that were found */
typedef struct {
	Unit sequences[SEQUENCES], pictures[PICTURES], of[PICTURES];
} Sets;

static void
add_set(Sets *s, Unit u)
{
	int id, sequence;
	if (u.size < 3 || !is_layer_0(u))
		return;
	if (unit_kind(u.data) == UNIT_SEQUENCE) {
		Sequence unused;
		if (hevc_sequence(&unused, u.data, u.size, &id))
			s->sequences[id] = u;
	} else if (unit_kind(u.data) == UNIT_PICTURE && hevc_picture_ids(u.data, u.size, &id, &sequence)) {
		s->pictures[id] = u;
		s->of[id] = s->sequences[sequence];
	}
}

/* The number of the description for a picture that begins here, or -1 */
static int
first_id(Unit u)
{
	Bits b = bits_of(u.data, u.size);
	skip(&b, 16);
	const int first = take(&b, 1);
	if (unit_kind(u.data) >= UNIT_IRAP)
		take(&b, 1);
	const int id = number(&b, PICTURES - 1);
	return first && !b.wrong ? id : -1;
}

/* The cells of a photo have the same descriptions, which take a while to read. Returns like open_source(), or -1 if there are
 * others. */
static int64_t
open_like(Frame *f, const HevcSource *source, const Frame *like)
{
	Unit u;
	uint32_t at = 0;
	if (!like || !like->sets || like->sets != source->sets || !item_unit(source->data, source->size, &at, &u) || !is_slice(u) || first_id(u) != like->id)
		return -1;
	Slice slice = { 0 };
	f->sequence = like->sequence;
	f->picture = like->picture;
	f->sets = like->sets;
	f->id = like->id;
	return hevc_slice(&slice, &f->sequence, &f->picture, u.data, u.size) ? 0 : -1;
}

/* Finds the first slice of the first picture, and what describes it. Returns its
 * place in the data, -1, or -2 if this decoder can't read it. */
static int64_t
open_source(Frame *f, const HevcSource *source)
{
	Sequence *const sequence = &f->sequence;
	Picture *const picture = &f->picture;
	Slice first_slice = { 0 }, *const slice = &first_slice;
	Sets s;
	memset(&s, 0, sizeof s);
	f->sets = source->sets;
	/* ISO/IEC 14496-15: 22 bytes, and lists of units with 16 bits for sizes */
	const uint8_t *const sets = source->sets;
	uint32_t at = 23;
	for (int lists = source->sets_size > 22 ? sets[22] : 0; lists && source->sets_size - at >= 3 && at < source->sets_size; lists--) {
		int count = sets[at + 1] << 8 | sets[at + 2];
		for (at += 3; count && at + 2 <= source->sets_size; count--) {
			const uint32_t length = sets[at] << 8 | sets[at + 1];
			at += 2;
			if (length > source->sets_size - at)
				return -1;
			if (length > 2)
				add_set(&s, (Unit) { sets + at, length });
			at += length;
		}
	}
	Unit u;
	uint32_t place = 0;
	for (at = 0; place = at, item_unit(source->data, source->size, &at, &u);) {
		if (!is_slice(u)) {
			if (unit_kind(u.data) == UNIT_SEQUENCE || unit_kind(u.data) == UNIT_PICTURE)
				f->sets = NULL;
			add_set(&s, u);
			continue;
		}
		const int id = first_id(u);
		if (id < 0 || !s.pictures[id].size || !s.of[id].size)
			continue;
		f->id = id;
		int same;
		if (hevc_sequence(sequence, s.of[id].data, s.of[id].size, &same)
			&& hevc_picture(picture, sequence, s.pictures[id].data, s.pictures[id].size)
			&& hevc_slice(slice, sequence, picture, u.data, u.size) && !sequence->unknown && !picture->unknown)
			return place;
		if (slice->refers || sequence->unknown || picture->unknown)
			return -2;
	}
	return -1;
}

static HevcInfo
describe(const Sequence *s, const Picture *p)
{
	return (HevcInfo) {
		.w = s->w, .h = s->h, .hidden = { s->hidden[0], s->hidden[1], s->hidden[2], s->hidden[3] }, .chroma = s->chroma,
		.bits = { s->bits[0], s->bits[1] }, .full_range = s->full_range, .colors = { s->colors[0], s->colors[1], s->colors[2] },
		.side = 1 << s->block, .columns = p->columns
	};
}

/* Everything is in one piece of memory. This is where a part of `size` bytes
 * goes. */
static size_t
place(size_t *end, size_t size)
{
	const size_t at = *end;
	*end += (size + 15) & ~(size_t) 15;
	return at;
}

typedef struct {
	size_t column, marks, qp, depth, above, here, plain[3], before[3], line, end;
} Layout;

static Layout
layout(const Sequence *s, const Picture *p)
{
	Layout l;
	size_t end = (sizeof(Frame) + 15) & ~(size_t) 15;
	const size_t squares = s->w / 8, row = (size_t) s->w << (s->bits[0] > 8 || s->bits[1] > 8);
	l.column = place(&end, p->columns * sizeof(Column));
	l.marks = place(&end, squares * (1 + SIDE / 8));
	l.qp = place(&end, squares * (1 + SIDE / 8));
	l.depth = place(&end, squares);
	l.above = place(&end, s->across * sizeof(Around));
	l.here = place(&end, s->across * sizeof(Around));
	for (int i = 0; i < 3; i++) {
		l.plain[i] = place(&end, i && !s->chroma ? 0 : row);
		l.before[i] = place(&end, i && !s->chroma ? 0 : row);
	}
	l.line = place(&end, row);
	l.end = end;
	return l;
}

void
hevc_free(HevcDecoder *d)
{
	free(d);
}

/* The place of a tree in the order of the decoder: section 6.5.1 */
static int
order_of(const Sequence *s, const Picture *p, int column, int row)
{
	int i = 0, j = 0;
	while (i < p->columns - 1 && p->column[i + 1] <= column)
		i++;
	while (j < p->rows - 1 && p->row[j + 1] <= row)
		j++;
	const int left = p->column[i], top = p->row[j], w = p->column[i + 1] - left, h = p->row[j + 1] - top;
	return top * s->across + left * h + (row - top) * w + column - left;
}

/* Which part of a slice begins with the first tree of a tile */
static int
part_of(const Frame *f, const Slice *slice, int column, int row)
{
	const Picture *const p = &f->picture;
	const int x = slice->address % f->sequence.across, y = slice->address / f->sequence.across;
	int part = 0;
	for (int j = 0; j < p->rows; j++)
		for (int i = 0; i < p->columns; i++) {
			if (j == row && i == column)
				return part;
			/* The slice begins in this tile or earlier. */
			if ((j < p->rows - 1 && y >= p->row[j + 1]) || (y >= p->row[j] && i < p->columns - 1 && x >= p->column[i + 1]))
				continue;
			const int inside = y >= p->row[j] && y < p->row[j + 1] && x >= p->column[i] && x < p->column[i + 1];
			part += p->sync ? p->row[j + 1] - (inside ? y : p->row[j]) : 1;
		}
	return part;
}

/* Finds the slices in which the tiles begin, if there are columns of them. */
static void
find_tiles(Frame *f, Column *c, uint32_t at)
{
	const Sequence *const s = &f->sequence;
	const Picture *const p = &f->picture;
	int tile = 0;
	Slice slice;
	memset(&slice, 0, sizeof slice);
	Unit u;
	uint32_t place, parent = 0, last = ~0u, last_parent = 0;
	int begun = 0;
	for (; place = at, item_unit(f->data, f->size, &at, &u);) {
		if (!is_slice(u))
			continue;
		if (u.data[2] >> 7 && begun)
			break;
		if (!hevc_slice(&slice, s, p, u.data, u.size))
			continue;
		begun = 1;
		if (!slice.dependent)
			parent = place;
		/* All tiles before this slice belong to the one before. */
		const int order = order_of(s, p, slice.address % s->across, slice.address / s->across);
		for (; tile < p->columns * p->rows && order_of(s, p, p->column[tile % p->columns], p->row[tile / p->columns]) < order; tile++) {
			c[tile % p->columns].units[tile / p->columns] = last;
			c[tile % p->columns].parents[tile / p->columns] = last_parent;
		}
		last = place;
		last_parent = parent;
	}
	for (; tile < p->columns * p->rows; tile++) {
		c[tile % p->columns].units[tile / p->columns] = last;
		c[tile % p->columns].parents[tile / p->columns] = last_parent;
	}
}

int
hevc_open(HevcDecoder **decoder, HevcInfo *info, const HevcSource *source, int rough, const HevcDecoder *like)
{
	Frame new = { .rough = rough, .data = source->data, .size = source->size };
	const Sequence *const s = &new.sequence;
	const Picture *const p = &new.picture;
	*decoder = NULL;
	int64_t at = open_like(&new, source, like);
	if (at < 0)
		at = open_source(&new, source);
	if (at < 0)
		return at == -1 ? 422 : 415;
	new.at = at;
	*info = describe(s, p);
	const Layout l = layout(s, p);
	char *const base = malloc(l.end);
	if (!base)
		return 413;
	new.column = (Column *) (base + l.column);
	for (int i = 0; i < 1 + SIDE / 8; i++) {
		new.notes.marks[i] = (uint8_t *) base + l.marks + i * (s->w / 8);
		new.notes.qp[i] = (int8_t *) base + l.qp + i * (s->w / 8);
	}
	new.notes.depth = (uint8_t *) base + l.depth;
	new.notes.above = (Around *) (base + l.above);
	new.notes.here = (Around *) (base + l.here);
	for (int i = 0; i < 3; i++) {
		new.plain[i] = base + l.plain[i];
		new.before[i] = base + l.before[i];
	}
	new.line = base + l.line;
	Frame *const f = *decoder = (Frame *) base;
	*f = new;
	for (int i = 0; i < p->columns; i++) {
		Column *const c = f->column + i;
		memset(c, 0, sizeof *c);
		c->lane.sequence = &f->sequence;
		c->lane.picture = &f->picture;
		c->lane.left = p->column[i];
		c->lane.right = p->column[i + 1];
		c->at = f->at;
	}
	if (p->columns > 1)
		find_tiles(f, f->column, f->at);
	if (!hevc_ranks[1][1])
		hevc_make_ranks();
	return 0;
}

/* Reads the headers of the next slice of the same picture. Returns 0 at its
 * end. */
static int
find_slice(const Frame *f, Column *c, int begun)
{
	Unit u;
	while (item_unit(f->data, f->size, &c->at, &u)) {
		if (!is_slice(u))
			continue;
		if (u.data[2] >> 7 && begun)
			break;
		if (hevc_slice(&c->next, &f->sequence, &f->picture, u.data, u.size)) {
			c->next_unit = u;
			return 1;
		}
	}
	c->at = f->size;
	return 0;
}

/* The place of the slice in this tile, or 0 if it began earlier */
static void
place_slice(const Frame *f, Lane *l)
{
	const int across = f->sequence.across, x = l->slice.start % across, y = l->slice.start / across;
	l->start = x >= l->left && x < l->right && y >= l->top && y < l->bottom ? (y - l->top) * (l->right - l->left) + x - l->left : 0;
	l->order = order_of(&f->sequence, &f->picture, x, y);
}

static void
use_unit(const Frame *f, Column *c)
{
	c->lane.slice = c->next;
	/* Then nobody asks for the edges of blocks. */
	c->lane.slice.unfiltered |= f->rough;
	c->lane.data = c->next_unit.data;
	c->lane.size = c->next_unit.size;
}

/* Continues with another tile. */
static void
start_tile(const Frame *f, Column *c)
{
	const Picture *const p = &f->picture;
	Lane *const l = &c->lane;
	int tile = 0;
	while (p->row[tile + 1] <= l->row)
		tile++;
	l->top = p->row[tile];
	l->bottom = p->row[tile + 1];
	if (p->columns > 1) {
		/* Its data can be anywhere. */
		c->running = c->waiting = 0;
		c->next.known = 0;
		if (c->units[tile] == ~0u) {
			c->at = f->size;
			return;
		}
		c->at = c->parents[tile];
		int found = find_slice(f, c, 0);
		if (found && c->units[tile] != c->parents[tile]) {
			c->at = c->units[tile];
			found = find_slice(f, c, 1);
		}
		if (!found)
			return;
		if (c->next.address == l->row * f->sequence.across + l->left) {
			c->waiting = 1;
			return;
		}
		int column = 0;
		while (p->column[column] != l->left)
			column++;
		const int part = part_of(f, &c->next, column, tile);
		if (part > c->next.parts)
			return;
		uint64_t at = c->next.data;
		Bits sizes = c->next.sizes;
		for (int i = 0; i < part; i++)
			at += (uint64_t) take(&sizes, c->next.size_bits) + 1;
		if (at >= c->next_unit.size)
			return;
		use_unit(f, c);
		hevc_start_data(l, at);
		c->running = 1;
	}
	if (c->running) {
		place_slice(f, l);
		hevc_first_states_of(l);
		l->last_qp = l->slice.qp;
	}
}

static void
start_slice(const Frame *f, Column *c, int first)
{
	Lane *const l = &c->lane;
	const int dependent = c->next.dependent;
	use_unit(f, c);
	c->waiting = 0;
	c->running = 1;
	hevc_start_data(l, l->slice.data);
	place_slice(f, l);
	if (!dependent)
		l->more_offsets[0] = l->more_offsets[1] = 0;
	if (!dependent || first) {
		hevc_first_states_of(l);
		l->last_qp = l->slice.qp;
	}
}

/* Do samples have two bytes? */
static int
is_wide(const Sequence *s)
{
	return s->bits[0] > 8 || s->bits[1] > 8;
}

/* Decodes a row of trees of a tile. */
static void
decode_row(const Frame *f, Column *c, const Strip *r)
{
	const Sequence *const s = &f->sequence;
	const Picture *const p = &f->picture;
	Lane *const l = &c->lane;
	const int wide = is_wide(s);
	l->row = f->row;
	if (l->row == l->bottom || !l->row)
		start_tile(f, c);
	for (l->column = l->left; l->column < l->right; l->column++) {
		const int first = l->row == l->top && l->column == l->left;
		const int order = order_of(s, p, l->column, l->row);
		while (!c->running) {
			if (!c->waiting && !(c->waiting = find_slice(f, c, l->row > 0 || l->column > 0)))
				break;
			const int next = order_of(s, p, c->next.address % s->across, c->next.address / s->across);
			if (next > order)
				break;
			if (next == order)
				start_slice(f, c, first);
			else
				c->waiting = 0;
		}
		const int around = hevc_neighbours(l);
		if (c->running && p->sync && l->column == l->left && !first) {
			if (around & RIGHT)
				memcpy(l->states, l->earlier, sizeof l->states);
			else
				hevc_first_states_of(l);
			l->last_qp = l->slice.qp;
		}
		if (!c->running) {
			hevc_empty(wide, r, l->column);
			r->notes.here[l->column] = (Around) { .slice = -1, .across = 1 };
			continue;
		}
		const int whole = hevc_read_tree(l, &tree, &r->notes, around);
		if (!whole)
			hevc_empty(wide, r, l->column);
		hevc_build(wide, r, &tree, l->column, l->left_samples);
		if (!whole) {
			c->running = 0;
			continue;
		}
		if (p->sync && l->column == l->left + 1)
			memcpy(l->earlier, l->states, sizeof l->states);
		if (hevc_is_end(l)) {
			c->running = 0;
			continue;
		}
		const int row_ends = l->column == l->right - 1, tile_ends = row_ends && l->row == l->bottom - 1;
		if (tile_ends || (row_ends && p->sync)) {
			if (!hevc_is_end(l) || (tile_ends && p->columns > 1))
				c->running = 0;
			else
				hevc_next_data(l);
		}
	}
}

/* Section 8.7.2.1: removes the marks at the edges of the picture, and at those of
 * slices and tiles where no filter is allowed. */
static void
limit_edges(const Strip *r)
{
	const Sequence *const s = r->sequence;
	const Picture *const p = r->picture;
	const Notes *const n = &r->notes;
	const int side = 1 << (s->block - 3), squares = s->w >> 3;
	for (int column = 0; column < s->across; column++) {
		const Around *const here = n->here + column;
		const int first = column * side;
		if (!column || (here[-1].slice != here->slice && !here->across)
			|| !(p->across_tiles || hevc_same_tile(p, column, r->row, column - 1, r->row)))
			for (int i = 1; i <= side; i++)
				n->marks[i][first] &= ~EDGE_LEFT;
		if (!r->row || (n->above[column].slice != here->slice && !here->across)
			|| !(p->across_tiles || hevc_same_tile(p, column, r->row, column, r->row - 1)))
			for (int i = first; i < first + side && i < squares; i++)
				n->marks[1][i] &= ~EDGE_ABOVE;
	}
}

void
hevc_rows(HevcDecoder *f, void *const planes[3], const int stride[3])
{
	const Sequence *const s = &f->sequence;
	const int wide = is_wide(s), squares = s->w >> 3, rows = 1 << (s->block - 3);
	if (f->row >= s->down)
		return;
	Strip r = { .sequence = s, .picture = &f->picture, .notes = f->notes, .line = f->line, .row = f->row };
	for (int i = 0; i < (s->chroma ? 3 : 1); i++) {
		r.stride[i] = stride[i];
		r.samples[i] = planes[i];
		r.plain[i] = f->plain[i];
		r.before[i] = f->before[i];
	}
	for (int i = 1; i <= rows; i++) {
		memset(r.notes.marks[i], 0, squares);
		memset(r.notes.qp[i], 0, squares);
	}
	if (!f->rough)
		hevc_before(wide, &r);
	for (int i = 0; i < f->picture.columns; i++)
		decode_row(f, f->column + i, &r);
	if (!f->rough) {
		limit_edges(&r);
		hevc_after(wide, &r);
	}
	memcpy(r.notes.marks[0], r.notes.marks[rows], squares);
	memcpy(r.notes.qp[0], r.notes.qp[rows], squares);
	memcpy(r.notes.above, r.notes.here, s->across * sizeof(Around));
	f->row++;
}
