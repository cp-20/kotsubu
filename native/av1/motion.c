/* Vectors are predicted from those of the blocks around, section 7.10.2 of the
 * specification. They count eighths of a pixel. */
#include <stdlib.h>
#include "motion.h"

/* Different vectors around a block, and how much of its sides they have */
typedef struct {
	Vector list[8];
	int weights[8];
	int count;
} Candidates;

static int
is_inside(const Tile *t, int x, int y)
{
	return x >= t->left && x < t->right && y >= t->top && y < t->bottom;
}

static const Motion *
motion_at(const Decoder *d, int x, int y)
{
	return d->motions + (y - d->top) * d->motion_stride + x;
}

static void
add_candidate(Candidates *c, const Motion *m, int weight)
{
	if (!m->copied)
		return;
	int i = 0;
	while (i < c->count && (c->list[i].x != m->vectors[0].x || c->list[i].y != m->vectors[0].y))
		i++;
	if (i == 8)
		return;
	if (i == c->count) {
		c->list[i] = m->vectors[0];
		c->weights[i] = 0;
		c->count++;
	}
	c->weights[i] += weight;
}

/* A row above the block, 1 or about 3 or 5 units away. The ones that are
 * farther away have only one vector for 2x2 units. */
static void
scan_row(const Decoder *d, const Tile *t, const Block *b, Candidates *c, int away)
{
	const int y = b->y - away + (away > 1 ? b->y & 1 : 0), x = b->x + (away > 1 ? 1 - (b->x & 1) : 0);
	const int end = smaller(smaller(b->w, d->columns[0] - b->x), 16), least = b->w >= 16 ? 4 : away > 1 ? 2 : 1;
	for (int i = 0; i < end && is_inside(t, x + i, y);) {
		const Motion *const m = motion_at(d, x + i, y);
		const int w = larger(smaller(b->w, 1 << m->lw), least);
		add_candidate(c, m, w * 2);
		i += w;
	}
}

static void
scan_column(const Decoder *d, const Tile *t, const Block *b, Candidates *c, int away)
{
	const int x = b->x - away + (away > 1 ? b->x & 1 : 0), y = b->y + (away > 1 ? 1 - (b->y & 1) : 0);
	const int end = smaller(smaller(b->h, d->rows[0] - b->y), 16), least = b->h >= 16 ? 4 : away > 1 ? 2 : 1;
	for (int i = 0; i < end && is_inside(t, x, y + i);) {
		const Motion *const m = motion_at(d, x, y + i);
		const int h = larger(smaller(b->h, 1 << m->lh), least);
		add_candidate(c, m, h * 2);
		i += h;
	}
}

/* The largest weights come first, and equal ones stay in their order. */
static void
sort(Candidates *c, int first, int end)
{
	for (int i = first + 1; i < end; i++)
		for (int j = i; j > first && c->weights[j - 1] < c->weights[j]; j--) {
			const Vector v = c->list[j];
			const int weight = c->weights[j];
			c->list[j] = c->list[j - 1];
			c->weights[j] = c->weights[j - 1];
			c->list[j - 1] = v;
			c->weights[j - 1] = weight;
		}
}

static void
find_vectors(const Decoder *d, const Tile *t, const Block *b, Candidates *c)
{
	c->count = 0;
	scan_row(d, t, b, c, 1);
	scan_column(d, t, b, c, 1);
	/* The unit above on the right, if it's finished */
	const int column = (b->x & (d->square - 1)) + b->w, row = b->y - d->top;
	if (larger(b->w, b->h) <= 16 && is_inside(t, b->x + b->w, b->y - 1) && d->finished[0][1 + column] > row)
		add_candidate(c, motion_at(d, b->x + b->w, b->y - 1), 4);
	/* All of these come before the others. */
	const int near = c->count;
	for (int i = 0; i < near; i++)
		c->weights[i] += 640;
	if (is_inside(t, b->x - 1, b->y - 1))
		add_candidate(c, motion_at(d, b->x - 1, b->y - 1), 4);
	scan_row(d, t, b, c, 3);
	scan_column(d, t, b, c, 3);
	if (b->h > 1)
		scan_row(d, t, b, c, 5);
	if (b->w > 1)
		scan_column(d, t, b, c, 5);
	sort(c, 0, near);
	sort(c, near, c->count);
	/* Not too far outside of the picture */
	for (int i = 0; i < c->count; i++) {
		Vector *const v = c->list + i;
		v->x = limit(v->x, -32 * (b->x + b->w) - 128, 32 * (d->columns[0] - b->x) + 128);
		v->y = limit(v->y, -32 * (b->y + b->h) - 128, 32 * (d->rows[0] - b->y) + 128);
	}
}

/* Section 5.11.32, for vectors of whole pixels */
static int
read_distance(Symbols *s, struct VectorOdds *odds, int axis)
{
	const int negative = read_flag(s, odds->axis[axis].sign), kind = read_symbol(s, odds->axis[axis].class, 16, 11);
	int value = 0;
	if (!kind) {
		value = read_flag(s, odds->axis[axis].whole0);
	} else {
		for (int i = 0; i < kind; i++)
			value |= read_flag(s, odds->axis[axis].bits[i]) << i;
		value += 1 << kind;
	}
	return (negative ? -1 : 1) * 8 * (value + 1);
}

/* Copies come from the same tile, and from squares that a decoder with one
 * thread for each row has already finished. */
static int
is_finished(const Decoder *d, const Tile *t, const Block *b, int x, int y)
{
	if (abs(x) >= 1 << 14 || abs(y) >= 1 << 14 || (x | y) & 7)
		return 0;
	const int left = 4 * b->x + (x >> 3), top = 4 * b->y + (y >> 3), right = left + 4 * b->w, bottom = top + 4 * b->h;
	/* Small blocks also copy the chroma of the ones before them. */
	const int more_x = b->chroma && d->sequence->half_w && !b->lw ? 4 : 0, more_y = b->chroma && d->sequence->half_h && !b->lh ? 4 : 0;
	if (left - more_x < 4 * t->left || top - more_y < 4 * t->top || right > 4 * t->right || bottom > 4 * t->bottom)
		return 0;
	/* Places in squares of 64x64 pixels */
	const int row = b->y >> d->shift, from_row = (bottom - 1) >> (d->shift + 2), column = b->x >> 4, from_column = (right - 1) >> 6;
	const int in_row = ((t->right - t->left - 1) >> 4) + 1;
	return from_row <= row && from_row * in_row + from_column < row * in_row + column - 4
		&& from_column < column - 4 + (d->shift + 1) * (row - from_row);
}

int
read_vector(Decoder *d, Tile *t, Block *b)
{
	Candidates c;
	find_vectors(d, t, b, &c);
	Vector v = { 0, 0 };
	for (int i = 0; i < 2 && i < c.count && !(v.x | v.y); i++)
		v = c.list[i];
	if (!(v.x | v.y)) {
		if (b->y - d->square < t->top)
			v.x = -8 * (4 * d->square + 256);
		else
			v.y = -8 * 4 * d->square;
	}
	/* Does it change in this direction? */
	struct VectorOdds *const odds = t->modes.vector + 1;
	const int axes = SYMBOL(&t->symbols, odds->joint);
	const int y = v.y + (axes & 2 ? read_distance(&t->symbols, odds, 0) : 0), x = v.x + (axes & 1 ? read_distance(&t->symbols, odds, 1) : 0);
	if (!is_finished(d, t, b, x, y))
		return 422;
	b->vectors[0].x = x;
	b->vectors[0].y = y;
	return 0;
}

Motion
motion_of(const Block *b)
{
	Motion m = { .vectors = { b->vectors[0] }, .copied = b->copied, .lw = b->lw, .lh = b->lh };
	m.vectors[1] = b->vectors[1];
	m.references[0] = b->references[0];
	m.references[1] = b->references[1];
	m.filters[0] = b->filters[0];
	m.filters[1] = b->filters[1];
	m.flags = b->flags;
	return m;
}

void
write_motion(Decoder *d, const Block *b)
{
	const Motion m = motion_of(b);
	Motion *const to = d->motions + (b->y - d->top) * d->motion_stride + b->x;
	for (int i = 0; i < b->h; i++)
		for (int j = 0; j < b->w; j++)
			to[i * d->motion_stride + j] = m;
}
