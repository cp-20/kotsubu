/* The vectors of blocks that refer to other frames, from those of the blocks around
 * and of other frames, sections 7.9 and 7.10 of the specification. Everything is in
 * eighths of a pixel. */
#include <stdlib.h>
#include "later.h"

enum { MOST_VECTOR = (1 << 14) - 1, MOST_TIME = 31 };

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

static const Motion no_motion = { .references = { 0, -1 } };

const Motion *
motion_above(const Decoder *d, const Block *b)
{
	return b->above ? motion_at(d, b->x, b->y - 1) : &no_motion;
}

const Motion *
motion_left(const Decoder *d, const Block *b)
{
	return b->left ? motion_at(d, b->x - 1, b->y) : &no_motion;
}

/* Is the unit above the block's right end already decoded? */
static int
has_corner(const Decoder *d, const Tile *t, const Block *b)
{
	return larger(b->w, b->h) <= 16 && is_inside(t, b->x + b->w, b->y - 1)
		&& d->finished[0][1 + (b->x & (d->square - 1)) + b->w] > b->y - d->top;
}

/* Divide by 1 << shift, with halves away from 0. */
static int64_t
divide(int64_t x, int shift)
{
	const int64_t half = (int64_t) 1 << shift >> 1;
	return x < 0 ? -((-x + half) >> shift) : (x + half) >> shift;
}

/* Section 7.10.2.10: some frames only have vectors of fourths, or of whole pixels. */
static int
coarser(const Frame *f, int v)
{
	if (f->fine_vectors)
		return v;
	if (!f->whole_vectors)
		return v - (v & 1 ? (v > 0 ? 1 : -1) : 0);
	const int whole = (abs(v) + 3) & -8;
	return v > 0 ? whole : -whole;
}

static Vector
coarser_vector(const Frame *f, Vector v)
{
	return (Vector) { coarser(f, v.x), coarser(f, v.y) };
}

/* Section 7.10.2.1: how the center of the block moves with the whole frame */
static Vector
find_global(const Frame *f, const Block *b, int reference)
{
	const int32_t *const m = f->carried.motion[reference];
	const int type = f->motion_type[reference];
	Vector v = { 0, 0 };
	if (reference < 1 || type == NOT_MOVED)
		return v;
	if (type == MOVED) {
		v.y = m[0] >> 13;
		v.x = m[1] >> 13;
	} else {
		const int x = 4 * b->x + 2 * b->w - 1, y = 4 * b->y + 2 * b->h - 1, shift = 14 - f->fine_vectors;
		const int64_t across = (int64_t) (m[2] - (1 << 16)) * x + (int64_t) m[3] * y + m[0];
		const int64_t down = (int64_t) m[4] * x + (int64_t) (m[5] - (1 << 16)) * y + m[1];
		v.x = divide(across, shift) * (2 - f->fine_vectors);
		v.y = divide(down, shift) * (2 - f->fine_vectors);
	}
	return coarser_vector(f, v);
}

static int
is_same(const Vector *a, const Vector *b)
{
	return a[0].x == b[0].x && a[0].y == b[0].y && a[1].x == b[1].x && a[1].y == b[1].y;
}

static void
add_candidate(Candidates *c, const Vector *v, int weight)
{
	int i = 0;
	while (i < c->count && !is_same(c->list[i], v))
		i++;
	if (i == 8)
		return;
	if (i == c->count) {
		c->list[i][0] = v[0];
		c->list[i][1] = v[1];
		c->weights[i] = 0;
		c->count++;
	}
	c->weights[i] += weight;
}

/* What was found in a row or column: some block with the same references, and also one
 * with a new vector */
enum { FOUND = 1, FOUND_NEW = 2 };

/* Sections 7.10.2.7 to 7.10.2.9 */
static int
add_motion(const Decoder *d, const Block *b, Candidates *c, const Motion *m, int weight)
{
	const Frame *const f = d->frame;
	const int8_t *const wanted = b->references, *const has = m->references;
	const int global = m->flags & IS_GLOBAL && smaller(m->lw, m->lh) > 0;
	int found = 0;
	if (wanted[1] > 0) {
		if (has[0] != wanted[0] || has[1] != wanted[1])
			return 0;
		Vector v[2];
		for (int i = 0; i < 2; i++)
			v[i] = coarser_vector(f, global && f->motion_type[wanted[i]] > MOVED ? c->global[i] : m->vectors[i]);
		add_candidate(c, v, weight);
		found = 1;
	} else {
		for (int i = 0; i < 2; i++) {
			if (has[i] != wanted[0])
				continue;
			const Vector v[2] = { coarser_vector(f, global && f->motion_type[wanted[0]] > MOVED ? c->global[0] : m->vectors[i]) };
			add_candidate(c, v, weight);
			found = 1;
		}
	}
	return !found ? 0 : m->flags & HAS_NEW ? FOUND | FOUND_NEW : FOUND;
}

/* A row above the block, 1 or about 3 or 5 units away. The ones that are farther away have
 * only one vector for 2x2 units. */
static int
scan_row(const Decoder *d, const Tile *t, const Block *b, Candidates *c, int away)
{
	const int y = b->y - away + (away > 1 ? b->y & 1 : 0), x = b->x + (away > 1 ? 1 - (b->x & 1) : 0);
	const int end = smaller(smaller(b->w, d->columns[0] - b->x), 16), least = b->w >= 16 ? 4 : away > 1 ? 2 : 1;
	int found = 0;
	for (int i = 0; i < end && is_inside(t, x + i, y);) {
		const Motion *const m = motion_at(d, x + i, y);
		const int w = larger(smaller(b->w, 1 << m->lw), least);
		found |= add_motion(d, b, c, m, w * 2);
		i += w;
	}
	return found;
}

static int
scan_column(const Decoder *d, const Tile *t, const Block *b, Candidates *c, int away)
{
	const int x = b->x - away + (away > 1 ? b->x & 1 : 0), y = b->y + (away > 1 ? 1 - (b->y & 1) : 0);
	const int end = smaller(smaller(b->h, d->rows[0] - b->y), 16), least = b->h >= 16 ? 4 : away > 1 ? 2 : 1;
	int found = 0;
	for (int i = 0; i < end && is_inside(t, x, y + i);) {
		const Motion *const m = motion_at(d, x, y + i);
		const int h = larger(smaller(b->h, 1 << m->lh), least);
		found |= add_motion(d, b, c, m, h * 2);
		i += h;
	}
	return found;
}

/* Section 7.9.3: a vector for `time` in place of `all` */
static Vector
shorten(Vector v, int time, int all)
{
	const int part = limit(time, -MOST_TIME, MOST_TIME) * ((1 << 14) / smaller(all, MOST_TIME));
	return (Vector) { limit(divide((int64_t) v.x * part, 14), -MOST_VECTOR, MOST_VECTOR), limit(divide((int64_t) v.y * part, 14), -MOST_VECTOR, MOST_VECTOR) };
}

/* Section 7.10.2.6: a vector from other frames that crosses this place */
static void
add_flow(const Decoder *d, const Tile *t, const Block *b, Candidates *c, int across, int down)
{
	const Frame *const f = d->frame;
	const int x = (b->x + across) | 1, y = (b->y + down) | 1, first = !across && !down, pair = b->references[1] > 0;
	if (!is_inside(t, x, y))
		return;
	if (first)
		c->near_global = 1;
	const Flow *const flow = d->flows + (y >> 1) * (d->columns[0] >> 1) + (x >> 1);
	if (!flow->time)
		return;
	Vector v[2] = { { 0 } };
	int far = 0;
	for (int i = 0; i <= pair; i++) {
		v[i] = coarser_vector(f, shorten(flow->vector, time_between(d->sequence, f->order, f->orders[b->references[i]]), flow->time));
		far |= abs(v[i].x - c->global[i].x) >= 16 || abs(v[i].y - c->global[i].y) >= 16;
	}
	if (first)
		c->near_global = far;
	add_candidate(c, v, 2);
}

/* Section 7.10.2.5: in the block, and three places next to it in the same 64x64 pixels */
static void
scan_flows(const Decoder *d, const Tile *t, const Block *b, Candidates *c)
{
	for (int y = 0; y < smaller(b->h, 16); y += b->h >= 16 ? 4 : 2)
		for (int x = 0; x < smaller(b->w, 16); x += b->w >= 16 ? 4 : 2)
			add_flow(d, t, b, c, x, y);
	if (smaller(b->lw, b->lh) < 1 || larger(b->lw, b->lh) > 3)
		return;
	const int places[3][2] = { { -2, b->h }, { b->w, b->h }, { b->w, b->h - 2 } };
	for (int i = 0; i < 3; i++) {
		const int x = (b->x & 15) + places[i][0], y = (b->y & 15) + places[i][1];
		if (x >= 0 && x < 16 && y < 16)
			add_flow(d, t, b, c, places[i][0], places[i][1]);
	}
}

/* The largest weights come first, and equal ones stay in their order. */
static void
sort(Candidates *c, int first, int end)
{
	for (int i = first + 1; i < end; i++)
		for (int j = i; j > first && c->weights[j - 1] < c->weights[j]; j--) {
			const Vector a = c->list[j][0], b = c->list[j][1];
			const int weight = c->weights[j];
			c->list[j][0] = c->list[j - 1][0];
			c->list[j][1] = c->list[j - 1][1];
			c->weights[j] = c->weights[j - 1];
			c->list[j - 1][0] = a;
			c->list[j - 1][1] = b;
			c->weights[j - 1] = weight;
		}
}

/* A vector to a frame on the other side in time is turned around. */
static Vector
turned(const Frame *f, const Motion *m, int i, int reference)
{
	const Vector v = m->vectors[i];
	return f->from_later[m->references[i]] == f->from_later[reference] ? v : (Vector) { -v.x, -v.y };
}

/* Vectors for a pair of references from blocks that only have one of them, or others */
typedef struct {
	Vector same[2][2], other[2][2];
	int same_count[2], other_count[2];
} Parts;

/* Section 7.10.2.13 */
static void
add_others(const Decoder *d, const Block *b, Candidates *c, Parts *p, const Motion *m)
{
	for (int i = 0; i < 2; i++) {
		if (m->references[i] < 1)
			continue;
		if (b->references[1] < 1) {
			const Vector v[2] = { turned(d->frame, m, i, b->references[0]) };
			int j = 0;
			while (j < c->count && !is_same(c->list[j], v))
				j++;
			if (j == c->count)
				add_candidate(c, v, 2);
			continue;
		}
		for (int j = 0; j < 2; j++)
			if (m->references[i] == b->references[j] && p->same_count[j] < 2)
				p->same[j][p->same_count[j]++] = m->vectors[i];
			else if (p->other_count[j] < 2)
				p->other[j][p->other_count[j]++] = turned(d->frame, m, i, b->references[j]);
	}
}

/* Section 7.10.2.12: if there are less than two, others that almost fit */
static void
find_others(const Decoder *d, const Tile *t, const Block *b, Candidates *c)
{
	Parts p = { 0 };
	const int most = smaller(smaller(smaller(b->w, d->columns[0] - b->x), smaller(b->h, d->rows[0] - b->y)), 16);
	for (int i = 0; i < most && c->count < 2 && is_inside(t, b->x + i, b->y - 1);) {
		const Motion *const m = motion_at(d, b->x + i, b->y - 1);
		add_others(d, b, c, &p, m);
		i += 1 << m->lw;
	}
	for (int i = 0; i < most && c->count < 2 && is_inside(t, b->x - 1, b->y + i);) {
		const Motion *const m = motion_at(d, b->x - 1, b->y + i);
		add_others(d, b, c, &p, m);
		i += 1 << m->lh;
	}
	if (b->references[1] < 1) {
		/* These aren't counted. */
		for (int i = c->count; i < 2; i++)
			c->list[i][0] = c->global[0];
		return;
	}
	Vector pairs[2][2];
	for (int j = 0; j < 2; j++) {
		int n = 0;
		for (int i = 0; i < p.same_count[j]; i++)
			pairs[n++][j] = p.same[j][i];
		for (int i = 0; i < p.other_count[j] && n < 2; i++)
			pairs[n++][j] = p.other[j][i];
		while (n < 2)
			pairs[n++][j] = c->global[j];
	}
	const int first = c->count == 1 && is_same(pairs[0], c->list[0]);
	for (int i = first; c->count < 2; i++) {
		c->list[c->count][0] = pairs[i][0];
		c->list[c->count][1] = pairs[i][1];
		c->weights[c->count++] = 2;
	}
}

void
find_candidates(const Decoder *d, const Tile *t, const Block *b, Candidates *c)
{
	const int pair = b->references[1] > 0;
	*c = (Candidates) { 0 };
	for (int i = 0; i <= pair; i++)
		c->global[i] = find_global(d->frame, b, b->references[i]);
	int above = scan_row(d, t, b, c, 1), left = scan_column(d, t, b, c, 1);
	if (has_corner(d, t, b))
		above |= add_motion(d, b, c, motion_at(d, b->x + b->w, b->y - 1), 4);
	const int near = (above & FOUND) + (left & FOUND), new = (above | left) >> 1, count = c->count;
	/* All of these come before the others. */
	for (int i = 0; i < count; i++)
		c->weights[i] += 640;
	if (d->frame->motion_field)
		scan_flows(d, t, b, c);
	if (is_inside(t, b->x - 1, b->y - 1))
		above |= add_motion(d, b, c, motion_at(d, b->x - 1, b->y - 1), 4);
	above |= scan_row(d, t, b, c, 3);
	left |= scan_column(d, t, b, c, 3);
	if (b->h > 1)
		above |= scan_row(d, t, b, c, 5);
	if (b->w > 1)
		left |= scan_column(d, t, b, c, 5);
	const int all = (above & FOUND) + (left & FOUND);
	sort(c, 0, count);
	sort(c, count, c->count);
	if (c->count < 2)
		find_others(d, t, b, c);
	/* Not too far outside of the picture */
	for (int i = 0; i < c->count; i++)
		for (int j = 0; j <= pair; j++) {
			Vector *const v = c->list[i] + j;
			v->x = limit(v->x, -32 * (b->x + b->w) - 128, 32 * (d->columns[0] - b->x) + 128);
			v->y = limit(v->y, -32 * (b->y + b->h) - 128, 32 * (d->rows[0] - b->y) + 128);
		}
	c->near_new = !near ? all > 0 : near == 1 ? 3 - new : 5 - new;
	c->near_any = !near ? all : near == 1 ? 2 + all : 5;
}

int
has_overlap(const Decoder *d, const Block *b)
{
	if (b->above)
		for (int x = b->x; x < smaller(d->columns[0], b->x + b->w); x += 2)
			if (motion_at(d, x | 1, b->y - 1)->references[0] > 0)
				return 1;
	if (b->left)
		for (int y = b->y; y < smaller(d->rows[0], b->y + b->h); y += 2)
			if (motion_at(d, b->x - 1, y | 1)->references[0] > 0)
				return 1;
	return 0;
}

/* Section 7.10.4.2 */
static void
add_sample(const Decoder *d, const Tile *t, const Block *b, Samples *s, int x, int y)
{
	if (s->seen >= 8 || !is_inside(t, x, y))
		return;
	const Motion *const m = motion_at(d, x, y);
	if (m->references[0] != b->references[0] || m->references[1] != -1)
		return;
	const int most = limit(4 * larger(b->w, b->h), 16, 112);
	const int fits = abs(m->vectors[0].x - b->vectors[0].x) + abs(m->vectors[0].y - b->vectors[0].y) <= most;
	if (!fits && s->seen++)
		return;
	const int middle_x = 32 * (x & -(1 << m->lw)) + (16 << m->lw) - 8, middle_y = 32 * (y & -(1 << m->lh)) + (16 << m->lh) - 8;
	int *const to = s->list[s->count];
	to[0] = middle_x;
	to[1] = middle_y;
	to[2] = middle_x + m->vectors[0].x;
	to[3] = middle_y + m->vectors[0].y;
	s->count += fits;
	s->seen += fits;
}

int
find_samples(const Decoder *d, const Tile *t, const Block *b, Samples *s)
{
	int corner = 1, right = 1;
	*s = (Samples) { 0 };
	if (b->above) {
		const int w = 1 << motion_at(d, b->x, b->y - 1)->lw, before = b->x & (w - 1);
		if (b->w <= w) {
			corner &= !before;
			right &= w - before <= b->w;
			add_sample(d, t, b, s, b->x, b->y - 1);
		} else {
			for (int x = b->x; x < smaller(b->x + b->w, d->columns[0]); x += smaller(b->w, 1 << motion_at(d, x, b->y - 1)->lw))
				add_sample(d, t, b, s, x, b->y - 1);
		}
	}
	if (b->left) {
		const int h = 1 << motion_at(d, b->x - 1, b->y)->lh, before = b->y & (h - 1);
		if (b->h <= h) {
			corner &= !before;
			add_sample(d, t, b, s, b->x - 1, b->y);
		} else {
			for (int y = b->y; y < smaller(b->y + b->h, d->rows[0]); y += smaller(b->h, 1 << motion_at(d, b->x - 1, y)->lh))
				add_sample(d, t, b, s, b->x - 1, y);
		}
	}
	if (corner)
		add_sample(d, t, b, s, b->x - 1, b->y - 1);
	if (right && has_corner(d, t, b))
		add_sample(d, t, b, s, b->x + b->w, b->y - 1);
	if (!s->count && s->seen)
		s->count = 1;
	return s->count;
}

/* 1 / d is the result / (1 << *shift), section 7.11.3.7. */
static int
invert(int64_t d, int *shift)
{
	const uint64_t size = d < 0 ? -d : d;
	const int n = 63 - __builtin_clzll(size);
	const uint64_t rest = size - ((uint64_t) 1 << n);
	const int part = 256 + (n > 8 ? (rest + ((uint64_t) 1 << (n - 8) >> 1)) >> (n - 8) : rest << (8 - n));
	*shift = n + 14;
	return ((1 << 22) + part / 2) / part * (d < 0 ? -1 : 1);
}

int
find_shear(const int32_t *warp, int *shear)
{
	int shift;
	const int inverse = invert(warp[2], &shift);
	const int64_t v = (int64_t) warp[4] * (1 << 16), w = (int64_t) warp[3] * warp[4];
	const int64_t all[4] = {
		warp[2] - (1 << 16), warp[3], divide(v * inverse, shift), warp[5] - divide(w * inverse, shift) - (1 << 16)
	};
	for (int i = 0; i < 4; i++)
		shear[i] = divide(all[i] < -32768 ? -32768 : all[i] > 32767 ? 32767 : all[i], 6) * 64;
	return 4 * abs(shear[0]) + 7 * abs(shear[1]) < 1 << 16 && 4 * abs(shear[2]) + 4 * abs(shear[3]) < 1 << 16;
}

static int64_t
product(int a, int b)
{
	return (((int64_t) a * b) >> 2) + a + b;
}

/* A quotient that is at most 8191 away from `middle` */
static int
quotient(int64_t x, int inverse, int shift, int middle)
{
	const int64_t change = divide(x * inverse, shift) - middle;
	return middle + (change < -8191 ? -8191 : change > 8191 ? 8191 : change);
}

void
find_warp(Block *b, const Samples *s)
{
	b->warped = 0;
	/* The transformation with the least squares of its errors */
	const int middle_x = 4 * b->x + 2 * b->w - 1, middle_y = 4 * b->y + 2 * b->h - 1;
	int64_t xx = 0, xy = 0, yy = 0, x_to_x = 0, y_to_x = 0, x_to_y = 0, y_to_y = 0;
	for (int i = 0; i < s->count; i++) {
		const int x = s->list[i][0] - 8 * middle_x, y = s->list[i][1] - 8 * middle_y;
		const int to_x = s->list[i][2] - 8 * middle_x - b->vectors[0].x, to_y = s->list[i][3] - 8 * middle_y - b->vectors[0].y;
		if (abs(x - to_x) >= 256 || abs(y - to_y) >= 256)
			continue;
		xx += product(x, x) + 8;
		xy += product(x, y) + 4;
		yy += product(y, y) + 8;
		x_to_x += product(x, to_x) + 8;
		y_to_x += product(y, to_x) + 4;
		x_to_y += product(x, to_y) + 4;
		y_to_y += product(y, to_y) + 8;
	}
	const int64_t all = xx * yy - xy * xy;
	if (!all)
		return;
	int shift, inverse = invert(all, &shift);
	shift -= 16;
	if (shift < 0) {
		inverse *= 1 << -shift;
		shift = 0;
	}
	int32_t *const w = b->warp;
	w[2] = quotient(yy * x_to_x - xy * y_to_x, inverse, shift, 1 << 16);
	w[3] = quotient(xx * y_to_x - xy * x_to_x, inverse, shift, 0);
	w[4] = quotient(yy * x_to_y - xy * y_to_y, inverse, shift, 0);
	w[5] = quotient(xx * y_to_y - xy * x_to_y, inverse, shift, 1 << 16);
	const int64_t x = b->vectors[0].x * (1 << 13) - ((int64_t) middle_x * (w[2] - (1 << 16)) + (int64_t) middle_y * w[3]);
	const int64_t y = b->vectors[0].y * (1 << 13) - ((int64_t) middle_x * w[4] + (int64_t) middle_y * (w[5] - (1 << 16)));
	const int most = 1 << 23;
	w[0] = x < -most ? -most : x > most - 1 ? most - 1 : x;
	w[1] = y < -most ? -most : y > most - 1 ? most - 1 : y;
	int shear[4];
	b->warped = find_shear(w, shear);
}

/* Section 7.9.4: where something moves to in units of 8 pixels, or -1 if that is too far */
static int
move(int at, int change, int all, int reach)
{
	const int base = at & -8, to = at + (change < 0 ? -(-change >> 6) : change >> 6);
	return to < 0 || to >= all || to < base - reach || to >= base + 8 + reach ? -1 : to;
}

/* Section 7.9.2: the vectors of a reference cross the current frame. `direction` is -1 for
 * an earlier one. */
static int
add_flows(Decoder *d, int from, int direction)
{
	const Frame *const f = d->frame;
	const Slot *const slot = d->stream.slots + f->slots[from - 1];
	const Picture *const p = d->references[from];
	const int columns = d->columns[0] >> 1, rows = d->rows[0] >> 1;
	if (slot->rows != d->rows[0] || slot->columns != d->columns[0] || slot->type == KEY_FRAME || slot->type == INTRA_FRAME)
		return 0;
	const int to_here = time_between(d->sequence, slot->order, f->order);
	for (int y = 0; y < rows; y++)
		for (int x = 0; x < columns; x++) {
			const Trace *const trace = p->traces + y * columns + x;
			if (!trace->reference)
				continue;
			const int all = time_between(d->sequence, slot->order, slot->orders[trace->reference]);
			if (abs(to_here) > MOST_TIME || all > MOST_TIME || all <= 0)
				continue;
			const Vector v = shorten(trace->vector, to_here * direction, all);
			const int to_y = move(y, direction * v.y, rows, 0), to_x = move(x, direction * v.x, columns, 8);
			if (to_x >= 0 && to_y >= 0)
				d->flows[to_y * columns + to_x] = (Flow) { trace->vector, all };
		}
	return 1;
}

void
find_flows(Decoder *d)
{
	const Frame *const f = d->frame;
	/* An earlier frame, up to two later ones, and one more earlier one if there are less */
	int left = 1;
	if (d->stream.slots[f->slots[0]].orders[7] != f->orders[4])
		add_flows(d, 1, -1);
	if (f->from_later[5])
		left -= add_flows(d, 5, 1);
	if (f->from_later[6])
		left -= add_flows(d, 6, 1);
	if (f->from_later[7] && left >= 0)
		left -= add_flows(d, 7, 1);
	if (left >= 0)
		add_flows(d, 2, -1);
}
