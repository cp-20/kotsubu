/* How blocks of frames that refer to others are predicted, sections 5.11.18 to 5.11.32 of
 * the specification. The odds depend on the blocks above and on the left. */
#include <stdlib.h>
#include "later.h"
#include "modes.h"

/* Frames in the order of their numbers: four are mostly earlier ones, and three later. */
enum { LAST = 1, LAST2, LAST3, GOLDEN, BACKWARD, ALTERNATIVE2, ALTERNATIVE };

static int
is_inner(const Motion *m)
{
	return m->references[0] < 1;
}

static int
is_single(const Motion *m)
{
	return m->references[1] < 1;
}

static int
is_later(int reference)
{
	return reference >= BACKWARD;
}

/* Is a feature of the segment on that chooses references? */
static int
has_choice(const Frame *f, const Block *b)
{
	return f->carried.features[b->segment] >> SEGMENT_REFERENCE & 7;
}

/* Section 5.11.21: the smallest number of a segment in the same place of the frame before */
static int
old_segment(const Decoder *d, const Block *b)
{
	int least = d->old_segments ? SEGMENTS - 1 : 0;
	for (int y = b->y; y < smaller(b->y + b->h, d->rows[0]) && least; y++)
		for (int x = b->x; x < smaller(b->x + b->w, d->columns[0]); x++)
			least = smaller(least, d->old_segments[y * d->columns[0] + x]);
	return least;
}

/* Section 5.11.19, before or after the flag for blocks without coefficients */
static int
read_later_segment(Decoder *d, Tile *t, Block *b, int before)
{
	const Frame *const f = d->frame;
	if (!f->segments || (before && f->segment_map && !f->segment_first))
		return 0;
	b->segment = old_segment(d, b);
	if (!f->segment_map)
		return 0;
	if (f->segment_prediction && !b->skipped) {
		const int near = !!(motion_above(d, b)->flags & OLD_SEGMENT) + !!(motion_left(d, b)->flags & OLD_SEGMENT);
		if (read_flag(&t->symbols, t->modes.segment_known[near])) {
			b->flags |= OLD_SEGMENT;
			write_segment(d, b);
			return 0;
		}
	}
	return read_segment(d, t, b);
}

int
read_later_start(Decoder *d, Tile *t, Block *b)
{
	const Frame *const f = d->frame;
	const Motion *const above = motion_above(d, b), *const left = motion_left(d, b);
	if (read_later_segment(d, t, b, 1))
		return 422;
	if (f->skip_modes && !has_choice(f, b) && b->lw && b->lh
		&& read_flag(&t->symbols, t->later.usual[(above->flags & USUAL) + (left->flags & USUAL)]))
		b->flags |= USUAL;
	b->skipped = b->flags & USUAL || read_skip(d, t, b);
	return f->segments && f->segment_map && !f->segment_first ? read_later_segment(d, t, b, 0) : 0;
}

int
read_inter(Decoder *d, Tile *t, const Block *b)
{
	const Frame *const f = d->frame;
	const int features = f->carried.features[b->segment];
	if (b->flags & USUAL)
		return 1;
	if (features >> SEGMENT_REFERENCE & 1)
		return f->carried.values[b->segment][SEGMENT_REFERENCE] > 0;
	if (features >> SEGMENT_GLOBAL & 1)
		return 1;
	const int above = b->above && is_inner(motion_above(d, b)), left = b->left && is_inner(motion_left(d, b));
	return read_flag(&t->symbols, t->later.inter[above && left ? 3 : b->above && b->left ? above | left : 2 * (above | left)]);
}

/* How often the blocks around have each reference */
typedef struct {
	int of[8];
} Counts;

/* 0, 1 or 2 if the first references are less often there than the others, equally often, or
 * more often. Each bit is for one of them. */
static int
compare(const Counts *c, int first, int second)
{
	int change = 0;
	for (int i = 1; i < 8; i++)
		change += (first >> i & 1) * c->of[i] - (second >> i & 1) * c->of[i];
	return change < 0 ? 0 : change ? 2 : 1;
}

enum {
	ONE = 1 << LAST, TWO = 1 << LAST2, THREE = 1 << LAST3, FOUR = 1 << GOLDEN,
	FIVE = 1 << BACKWARD, SIX = 1 << ALTERNATIVE2, SEVEN = 1 << ALTERNATIVE
};

static int
near_pairs(const Decoder *d, const Block *b)
{
	const Motion *const above = motion_above(d, b), *const left = motion_left(d, b);
	const int later = is_later(above->references[0]), later_left = is_later(left->references[0]);
	if (!b->above && !b->left)
		return 1;
	if (!b->above)
		return is_single(left) ? later_left : 3;
	if (!b->left)
		return is_single(above) ? later : 3;
	if (is_single(above) && is_single(left))
		return later ^ later_left;
	if (is_single(above))
		return 2 + (later || is_inner(above));
	if (is_single(left))
		return 2 + (later_left || is_inner(left));
	return 4;
}

/* Are both references of a pair on the same side in time? */
static int
is_one_side(const Motion *m)
{
	return !is_single(m) && is_later(m->references[0]) == is_later(m->references[1]);
}

static int
near_sides(const Decoder *d, const Block *b)
{
	const Motion *const above = motion_above(d, b), *const left = motion_left(d, b);
	const int pair = !is_single(above), pair_left = !is_single(left), one = is_one_side(above), one_left = is_one_side(left);
	const int same = is_later(above->references[0]) == is_later(left->references[0]);
	if (!is_inner(above) && !is_inner(left)) {
		if (!pair && !pair_left)
			return 1 + 2 * same;
		if (!pair || !pair_left)
			return (pair ? one : one_left) ? 3 + same : 1;
		if (!one && !one_left)
			return 0;
		return !one || !one_left ? 2 : 3 + ((above->references[0] == BACKWARD) == (left->references[0] == BACKWARD));
	}
	if (b->above && b->left)
		return pair ? 1 + 2 * one : pair_left ? 1 + 2 * one_left : 2;
	return pair ? 4 * one : pair_left ? 4 * one_left : 2;
}

/* Section 5.11.25 */
static void
read_references(Decoder *d, Tile *t, Block *b)
{
	const Frame *const f = d->frame;
	const Motion *const near[2] = { motion_above(d, b), motion_left(d, b) };
	Symbols *const s = &t->symbols;
	struct LaterOdds *const odds = &t->later;
	int8_t *const r = b->references;
	Counts c = { 0 };
	r[1] = -1;
	if (b->flags & USUAL) {
		r[0] = f->skip_references[0];
		r[1] = f->skip_references[1];
		return;
	}
	if (has_choice(f, b)) {
		r[0] = f->carried.features[b->segment] >> SEGMENT_REFERENCE & 1 ? f->carried.values[b->segment][SEGMENT_REFERENCE] : LAST;
		return;
	}
	for (int i = 0; i < 2; i++)
		for (int j = 0; j < 2; j++)
			if (near[i]->references[j] > 0)
				c.of[near[i]->references[j]]++;
	const int later = compare(&c, ONE | TWO | THREE | FOUR, FIVE | SIX | SEVEN), early = compare(&c, ONE | TWO, THREE | FOUR);
	const int first = compare(&c, ONE, TWO), golden = compare(&c, THREE, FOUR);
	const int last = compare(&c, FIVE | SIX, SEVEN), alternative = compare(&c, FIVE, SIX);
	if (!f->choose_references || !b->lw || !b->lh || !read_flag(s, odds->two[near_pairs(d, b)])) {
		if (read_flag(s, odds->single[later][0]))
			r[0] = read_flag(s, odds->single[last][1]) ? ALTERNATIVE : BACKWARD + read_flag(s, odds->single[alternative][5]);
		else if (read_flag(s, odds->single[early][2]))
			r[0] = LAST3 + read_flag(s, odds->single[golden][4]);
		else
			r[0] = LAST + read_flag(s, odds->single[first][3]);
		return;
	}
	if (read_flag(s, odds->one_side[near_sides(d, b)])) {
		if (read_flag(s, odds->first[early][0]))
			r[0] = LAST3 + read_flag(s, odds->first[golden][2]);
		else
			r[0] = LAST + read_flag(s, odds->first[first][1]);
		r[1] = read_flag(s, odds->second[last][0]) ? ALTERNATIVE : BACKWARD + read_flag(s, odds->second[alternative][1]);
	} else if (read_flag(s, odds->same_side[later][0])) {
		r[0] = BACKWARD;
		r[1] = ALTERNATIVE;
	} else {
		r[0] = LAST;
		r[1] = !read_flag(s, odds->same_side[compare(&c, TWO, THREE | FOUR)][1]) ? LAST2
			: LAST3 + read_flag(s, odds->same_side[golden][2]);
	}
}

static void
read_ways(Decoder *d, Tile *t, Block *b, const Candidates *c)
{
	static const uint8_t pairs[8][2] = {
		{ NEAREST, NEAREST }, { NEXT, NEXT }, { NEAREST, NEW }, { NEW, NEAREST }, { NEXT, NEW }, { NEW, NEXT }, { GLOBAL, GLOBAL }, { NEW, NEW }
	};
	static const uint8_t places[3][5] = { { 0, 1, 1, 1, 1 }, { 1, 2, 3, 4, 4 }, { 4, 4, 5, 6, 7 } };
	Symbols *const s = &t->symbols;
	struct LaterOdds *const odds = &t->later;
	b->ways[0] = b->ways[1] = NEAREST;
	if (b->flags & USUAL)
		return;
	if (has_choice(d->frame, b) & ~1) {
		b->ways[0] = GLOBAL;
	} else if (b->references[1] > 0) {
		const uint8_t *const both = pairs[SYMBOL(s, odds->ways[places[c->near_any >> 1][smaller(c->near_new, 4)]])];
		b->ways[0] = both[0];
		b->ways[1] = both[1];
	} else {
		b->ways[0] = !read_flag(s, odds->new[c->near_new]) ? NEW : !read_flag(s, odds->global[c->near_global]) ? GLOBAL
			: read_flag(s, odds->nearest[c->near_any]) ? NEXT : NEAREST;
	}
}

/* Section 5.11.32 */
static int
read_distance(Symbols *s, struct VectorOdds *odds, int axis, const Frame *f)
{
	const int negative = read_flag(s, odds->axis[axis].sign), kind = read_symbol(s, odds->axis[axis].class, 16, 11);
	int whole = 0, part = 3, fine = 1;
	if (!kind)
		whole = read_flag(s, odds->axis[axis].whole0);
	for (int i = 0; i < kind; i++)
		whole |= read_flag(s, odds->axis[axis].bits[i]) << i;
	if (!f->whole_vectors)
		part = SYMBOL(s, *(kind ? &odds->axis[axis].part : &odds->axis[axis].part0[whole]));
	if (f->fine_vectors)
		fine = read_flag(s, kind ? odds->axis[axis].fine : odds->axis[axis].fine0);
	const int value = ((kind ? 2 << kind >> 1 : 0) + whole) * 8 + part * 2 + fine + 1;
	return negative ? -value : value;
}

/* Section 5.11.26 */
static int
read_vectors(Decoder *d, Tile *t, Block *b, const Candidates *c)
{
	const int pair = b->references[1] > 0, both_new = b->ways[0] == NEW && (!pair || b->ways[1] == NEW);
	Symbols *const s = &t->symbols;
	int place = 0;
	if (both_new || b->ways[0] == NEXT || (pair && b->ways[1] == NEXT)) {
		const int first = !both_new;
		for (place = first; place < first + 2 && c->count > place + 1; place++) {
			const int near = c->weights[place] < 640 ? 2 : c->weights[place + 1] < 640;
			if (!read_flag(s, t->later.further[near]))
				break;
		}
	}
	for (int i = 0; i <= pair; i++) {
		const int way = b->ways[i];
		Vector v = way == GLOBAL ? c->global[i] : c->list[way == NEAREST || (way == NEW && c->count < 2) ? 0 : place][i];
		if (way == NEW) {
			struct VectorOdds *const odds = t->modes.vector;
			const int axes = SYMBOL(s, odds->joint);
			const int y = v.y + (axes & 2 ? read_distance(s, odds, 0, d->frame) : 0), x = v.x + (axes & 1 ? read_distance(s, odds, 1, d->frame) : 0);
			if (abs(x) >= 1 << 14 || abs(y) >= 1 << 14)
				return 422;
			v = (Vector) { x, y };
			b->flags |= HAS_NEW;
		} else if (way == GLOBAL) {
			b->flags |= IS_GLOBAL;
		}
		if (abs(v.x) >= 1 << 14 || abs(v.y) >= 1 << 14)
			return 422;
		b->vectors[i] = v;
	}
	return 0;
}

/* Section 5.11.28: a mixture with a prediction from the pixels around */
static void
read_inner(Decoder *d, Tile *t, Block *b)
{
	const int number = size_numbers[b->lw][b->lh], size = smaller(b->lw, b->lh) - 1;
	Symbols *const s = &t->symbols;
	if (b->flags & USUAL || !d->sequence->interintra || b->references[1] > 0 || number < 3 || number > 9)
		return;
	if (!read_flag(s, t->later.inner[size]))
		return;
	b->references[1] = 0;
	b->inner = SYMBOL(s, t->later.inner_mode[size]);
	b->mix = INNER;
	if (read_flag(s, t->later.inner_wedge[number])) {
		b->mix = INNER_EDGE;
		b->wedge = read_symbol(s, t->later.wedge[number], 16, 16);
		b->inverse = 0;
	}
}

/* Section 5.11.27 */
static void
read_moves(Decoder *d, Tile *t, Block *b)
{
	const Frame *const f = d->frame;
	const int reference = b->references[0], number = size_numbers[b->lw][b->lh];
	b->moves = STRAIGHT;
	if (b->flags & USUAL || !f->switchable_motion || !b->lw || !b->lh || b->references[1] >= 0)
		return;
	if ((!f->whole_vectors && b->flags & IS_GLOBAL && f->motion_type[reference] > MOVED) || !has_overlap(d, b))
		return;
	Samples s;
	if (!f->whole_vectors && f->warps && !is_scaled(d, reference) && find_samples(d, t, b, &s)) {
		b->moves = read_symbol(&t->symbols, t->later.moves[number], 4, 3);
		if (b->moves == WARPED)
			find_warp(b, &s);
	} else {
		b->moves = read_flag(&t->symbols, t->later.overlap[number]) ? OVERLAPPED : STRAIGHT;
	}
}

/* Section 5.11.29 */
static void
read_mix(Decoder *d, Tile *t, Block *b)
{
	const Frame *const f = d->frame;
	const Motion *const near[2] = { motion_above(d, b), motion_left(d, b) };
	const int number = size_numbers[b->lw][b->lh];
	Symbols *const s = &t->symbols;
	b->flags |= IS_EVEN;
	if (b->flags & USUAL || b->references[1] < 1)
		return;
	int masked = 0, even = 0;
	for (int i = 0; i < 2; i++) {
		const int single = is_single(near[i]), alternative = single && near[i]->references[0] == ALTERNATIVE;
		masked += alternative ? 3 : !single && near[i]->flags & HAS_MASK;
		even += alternative || (!single && near[i]->flags & IS_EVEN);
	}
	if (d->sequence->masks && read_flag(s, t->later.masked[smaller(masked, 5)])) {
		b->flags |= HAS_MASK;
		b->mix = has_wedges(b) && !read_flag(s, t->later.mask[number]) ? EDGE : DIFFERENCE;
		if (b->mix == EDGE)
			b->wedge = read_symbol(s, t->later.wedge[number], 16, 16);
		b->inverse = read_bit(s);
	} else if (d->sequence->distances) {
		const int first = abs(time_between(d->sequence, f->orders[b->references[0]], f->order));
		const int second = abs(time_between(d->sequence, f->orders[b->references[1]], f->order));
		if (!read_flag(s, t->later.evenly[even + 3 * (first == second)])) {
			b->flags &= ~IS_EVEN;
			b->mix = BY_TIME;
		}
	}
}

/* Is there a choice of filters? It has no effect if the pixels move with the whole frame. */
static int
needs_filter(const Frame *f, const Block *b)
{
	if (b->flags & USUAL || b->moves == WARPED)
		return 0;
	if (!b->lw || !b->lh || !(b->flags & IS_GLOBAL))
		return 1;
	return f->motion_type[b->references[0]] == MOVED || (b->references[1] > 0 && f->motion_type[b->references[1]] == MOVED);
}

static void
read_filters(Decoder *d, Tile *t, Block *b)
{
	const Frame *const f = d->frame;
	const Motion *const near[2] = { motion_above(d, b), motion_left(d, b) };
	const int reference = b->references[0], pair = b->references[1] > 0;
	b->filters[0] = b->filters[1] = f->filter & 3;
	if (f->filter < 4)
		return;
	const int choice = needs_filter(f, b), both = d->sequence->two_filters;
	for (int i = 0; i < 1 + both && choice; i++) {
		int types[2];
		for (int j = 0; j < 2; j++)
			types[j] = near[j]->references[0] == reference || near[j]->references[1] == reference ? near[j]->filters[i] : 3;
		const int type = types[0] == types[1] ? types[0] : types[0] == 3 ? types[1] : types[1] == 3 ? types[0] : 3;
		b->filters[i] = read_symbol(&t->symbols, t->later.filter[(2 * i + pair) * 4 + type], 4, 3);
	}
	if (!both)
		b->filters[1] = b->filters[0];
}

int
read_later_block(Decoder *d, Tile *t, Block *b)
{
	Candidates c;
	b->mix = MEAN;
	read_references(d, t, b);
	find_candidates(d, t, b, &c);
	read_ways(d, t, b, &c);
	if (read_vectors(d, t, b, &c))
		return 422;
	read_inner(d, t, b);
	read_moves(d, t, b);
	read_mix(d, t, b);
	read_filters(d, t, b);
	return 0;
}
