/* How blocks are predicted and transformed, sections 5.11.4 to 5.11.28 and
 * 5.11.46 to 5.11.50 of the specification */
#include <string.h>
#include "later.h"
#include "modes.h"
#include "motion.h"

const uint8_t size_numbers[6][6] = {
	{ 0, 1, 16 }, { 2, 3, 4, 18 }, { 17, 5, 6, 7, 20 }, { 0, 19, 8, 9, 10 }, { 0, 0, 21, 11, 12, 13 }, { 0, 0, 0, 0, 14, 15 }
};

/* Four bits for each direction. For the odds, some of them are the same. */
static const uint8_t mode_kinds[14] = { 0, 1, 2, 3, 4, 4, 4, 4, 3, 0, 1, 2, 0, 0 };

static int
side(uint32_t of, int what, int bits)
{
	return of >> what & ((1 << bits) - 1);
}

/* How the difference from the most likely segment is written: 0, 1, -1, 2, ...,
 * and only one sign where the other one isn't possible any more */
static int
find_segment(int change, int likely, int count)
{
	if (!likely)
		return change;
	if (likely >= count - 1)
		return count - change - 1;
	const int near = 2 * likely < count ? 2 * likely : 2 * (count - likely - 1);
	if (change <= near)
		return change & 1 ? likely + ((change + 1) >> 1) : likely - (change >> 1);
	return 2 * likely < count ? change : count - (change + 1);
}

void
write_segment(Decoder *d, const Block *b)
{
	const int w = smaller(b->w, d->columns[0] - b->x), h = smaller(b->h, d->rows[0] - b->y);
	for (int i = 0; i < h; i++)
		memset(d->segments + (b->y + i) * d->columns[0] + b->x, b->segment, w);
}

/* Section 5.11.9 */
int
read_segment(Decoder *d, Tile *t, Block *b)
{
	const uint8_t *const at = d->segments + b->y * d->columns[0] + b->x;
	const int above = b->above ? at[-d->columns[0]] : -1, left = b->left ? at[-1] : -1;
	const int corner = b->above && b->left ? at[-d->columns[0] - 1] : -1;
	const int likely = above < 0 ? left < 0 ? 0 : left : left < 0 || corner == above ? above : left;
	b->segment = likely;
	if (!b->skipped) {
		const int c = corner < 0 ? 0 : corner == above && corner == left ? 2 : corner == above || corner == left || above == left;
		const int change = SYMBOL(&t->symbols, t->modes.segment[c]);
		b->segment = find_segment(change, likely, d->frame->last_segment + 1);
		if (b->segment < 0 || b->segment > d->frame->last_segment)
			return 422;
	}
	write_segment(d, b);
	return 0;
}

/* Section 5.11.56: which filter against ringing a square of 64x64 pixels has */
static void
read_strength(Decoder *d, Tile *t, const Block *b)
{
	if (b->skipped || !d->frame->cdef)
		return;
	const int columns = (d->columns[0] + 15) >> 4, x = b->x >> 4, y = (b->y - d->top) >> 4;
	int8_t *const at = d->strengths + y * columns + x;
	if (*at >= 0)
		return;
	const int strength = read_bits(&t->symbols, d->frame->cdef_bits);
	for (int i = 0; i < b->h; i += 16)
		for (int j = 0; j < b->w && x + (j >> 4) < columns; j += 16)
			at[(i >> 4) * columns + (j >> 4)] = strength;
}

/* A number from 0 on that is mostly small, with a sign */
static int
read_change(Symbols *s, uint16_t *odds)
{
	int value = read_symbol(s, odds, 4, 4);
	if (value == 3) {
		const int bits = read_bits(s, 3) + 1;
		value = read_bits(s, bits) + (1 << bits) + 1;
	}
	return value && read_bit(s) ? -value : value;
}

/* Sections 5.11.35 and 5.11.36 */
static void
read_changes(Decoder *d, Tile *t, const Block *b)
{
	const Frame *const f = d->frame;
	const int first = d->deltas_read;
	d->deltas_read = 0;
	if (!first || (b->skipped && b->w == d->square && b->h == d->square))
		return;
	const int change = read_change(&t->symbols, t->modes.delta_q);
	if (change)
		t->step = limit(t->step + change * (1 << f->delta_step_shift), 1, 255);
	if (!f->delta_level)
		return;
	const int count = !f->delta_levels ? 1 : d->sequence->planes > 1 ? 4 : 2;
	for (int i = 0; i < count; i++) {
		const int level = read_change(&t->symbols, f->delta_levels ? t->modes.delta_levels[i] : t->modes.delta_level);
		t->levels_change[i] = limit(t->levels_change[i] + level * (1 << f->delta_level_shift), -63, 63);
	}
}

static int
read_angle(Tile *t, const Block *b, int mode)
{
	if (b->lw + b->lh < 2 || mode < V || mode > D67)
		return 0;
	return read_symbol(&t->symbols, t->modes.angle[mode - V], 8, 7) - 3;
}

/* Section 5.11.45: how much of luma's structure chroma has. The signs are 0 for
 * none, 1 for negative and 2 for positive. */
static void
read_alphas(Tile *t, Block *b)
{
	const int signs = SYMBOL(&t->symbols, t->modes.alpha_signs) + 1, u = signs / 3, v = signs % 3;
	b->alpha[0] = b->alpha[1] = 0;
	if (u) {
		const int alpha = SYMBOL(&t->symbols, t->modes.alpha[(u - 1) * 3 + v]) + 1;
		b->alpha[0] = u == 1 ? -alpha : alpha;
	}
	if (v) {
		const int alpha = SYMBOL(&t->symbols, t->modes.alpha[(v - 1) * 3 + u]) + 1;
		b->alpha[1] = v == 1 ? -alpha : alpha;
	}
}

/* All colors of the palettes above and on the left, in order and without
 * repetitions */
static int
merge_colors(const Decoder *d, const Block *b, int plane, uint16_t *out)
{
	const int what = plane ? SIDE_CHROMA_COLORS : SIDE_COLORS, y = b->y & (SQUARE - 1);
	/* Each 64 rows, the blocks above are forgotten. */
	const int above = b->y & 15 ? side(d->above[b->x], what, 4) : 0, left = side(d->left[y], what, 4);
	const uint16_t *const p = d->above_colors[plane][b->x], *const q = d->left_colors[plane][y];
	int i = 0, j = 0, n = 0;
	while (i < above || j < left) {
		const int color = j >= left || (i < above && p[i] <= q[j]) ? p[i++] : q[j++];
		if (!n || out[n - 1] != color)
			out[n++] = color;
	}
	return n;
}

static void
sort(uint16_t *a, int n)
{
	for (int i = 1; i < n; i++) {
		const int x = a[i];
		int j = i;
		for (; j > 0 && a[j - 1] > x; j--)
			a[j] = a[j - 1];
		a[j] = x;
	}
}

/* Colors of luma or U: some of the known ones, and new ones with their
 * differences. In luma, all of them are different. */
static void
read_colors(Decoder *d, Symbols *s, const Block *b, int plane, int count)
{
	uint16_t known[16], *const colors = d->colors[plane];
	const int depth = d->sequence->bits, most = (1 << depth) - 1, all = merge_colors(d, b, plane, known);
	int n = 0;
	for (int i = 0; i < all && n < count; i++)
		if (read_bit(s))
			colors[n++] = known[i];
	if (n < count) {
		colors[n++] = read_bits(s, depth);
		int bits = n < count ? depth - 3 + read_bits(s, 2) : 0;
		for (; n < count; n++) {
			colors[n] = limit(colors[n - 1] + read_bits(s, bits) + !plane, 0, most);
			/* The number of bits for the values that are left */
			const int left = most + 1 - colors[n] - !plane, need = left > 1 ? 32 - __builtin_clz(left - 1) : 0;
			bits = bits < need ? bits : need;
		}
	}
	sort(colors, count);
}

static void
read_v_colors(Decoder *d, Symbols *s, int count)
{
	uint16_t *const colors = d->colors[2];
	const int depth = d->sequence->bits, all = 1 << depth;
	if (!read_bit(s)) {
		for (int i = 0; i < count; i++)
			colors[i] = read_bits(s, depth);
		return;
	}
	const int bits = depth - 4 + read_bits(s, 2);
	colors[0] = read_bits(s, depth);
	for (int i = 1; i < count; i++) {
		int change = read_bits(s, bits);
		if (change && read_bit(s))
			change = -change;
		colors[i] = limit(colors[i - 1] + change + (colors[i - 1] + change < 0 ? all : colors[i - 1] + change >= all ? -all : 0), 0, all - 1);
	}
}

/* Section 5.11.46 */
static void
read_palettes(Decoder *d, Tile *t, Block *b)
{
	Symbols *const s = &t->symbols;
	const int size = b->lw + b->lh - 2;
	if (b->mode == DC) {
		const int near = (side(d->above[b->x], SIDE_COLORS, 4) > 0) + (side(d->left[b->y & (SQUARE - 1)], SIDE_COLORS, 4) > 0);
		if (read_flag(s, t->modes.palette[size][near])) {
			b->colors = 2 + read_symbol(s, t->modes.palette_size[0][size], 8, 7);
			read_colors(d, s, b, 0, b->colors);
		}
	}
	if (b->chroma && b->chroma_mode == DC && read_flag(s, t->modes.chroma_palette[b->colors > 0])) {
		b->chroma_colors = 2 + read_symbol(s, t->modes.palette_size[1][size], 8, 7);
		read_colors(d, s, b, 1, b->chroma_colors);
		read_v_colors(d, s, b->chroma_colors);
	}
}

/* The color of a pixel from the ones on the left, above, and between them.
 * *kind chooses the odds. The most likely colors come first, and then the
 * others in their order. */
static int
order_colors(int left, int corner, int above, uint8_t *order)
{
	if (left == above) {
		order[0] = left;
		order[1] = corner;
		return left == corner ? 4 : 3;
	}
	if (left == corner || above == corner) {
		order[0] = corner;
		order[1] = left == corner ? above : left;
		return 2;
	}
	order[0] = left < above ? left : above;
	order[1] = left < above ? above : left;
	order[2] = corner;
	return 1;
}

/* Section 5.11.49: the pixels in diagonal lines, from the upper right to the
 * lower left. w and h are the part inside of the picture. */
static void
read_color_map(Decoder *d, Tile *t, int plane, int colors, int w, int h, int all_w, int all_h)
{
	uint8_t *const map = d->color_map[plane];
	Symbols *const s = &t->symbols;
	map[0] = read_uniform(s, colors);
	for (int i = 1; i < w + h - 1; i++)
		for (int x = i < w - 1 ? i : w - 1; x >= 0 && x > i - h; x--) {
			uint8_t *const p = map + (i - x) * 64 + x;
			uint8_t order[4] = { 0 };
			int kind = 0, first = 1;
			if (i == x) {
				order[0] = p[-1];
			} else if (!x) {
				order[0] = p[-64];
			} else {
				kind = order_colors(p[-1], p[-65], p[-64], order);
				first = kind == 4 ? 1 : kind == 1 ? 3 : 2;
			}
			int color = read_symbol(s, t->modes.color[plane][colors - 2][kind], 8, colors);
			if (color < first) {
				color = order[color];
			} else {
				/* Count only the ones that aren't at the beginning. */
				int left = color - first;
				for (color = 0;; color++) {
					int used = 0;
					for (int j = 0; j < first; j++)
						used |= order[j] == color;
					if (!used && !left--)
						break;
				}
			}
			*p = color;
		}
	for (int y = 0; y < h; y++)
		memset(map + y * 64 + w, map[y * 64 + w - 1], all_w - w);
	for (int y = h; y < all_h; y++)
		memcpy(map + y * 64, map + (h - 1) * 64, all_w);
}

static void
read_color_maps(Decoder *d, Tile *t, const Block *b)
{
	const Sequence *const q = d->sequence;
	int w = 4 * b->w, h = 4 * b->h, in_w = 4 * (d->columns[0] - b->x), in_h = 4 * (d->rows[0] - b->y);
	in_w = in_w < w ? in_w : w;
	in_h = in_h < h ? in_h : h;
	if (b->colors)
		read_color_map(d, t, 0, b->colors, in_w, in_h, w, h);
	if (!b->chroma_colors)
		return;
	/* Blocks with 2 pixels also have those of the block before them. */
	const int more_w = w >> q->half_w < 4 ? 2 : 0, more_h = h >> q->half_h < 4 ? 2 : 0;
	read_color_map(d, t, 1, b->chroma_colors, (in_w >> q->half_w) + more_w, (in_h >> q->half_h) + more_h,
		(w >> q->half_w) + more_w, (h >> q->half_h) + more_h);
}

/* One size smaller: the longer side is halved, or both of them */
void
split_transform(int *w, int *h)
{
	const int lw = *w, lh = *h;
	*w -= lw >= lh && lw > 0;
	*h -= lh >= lw && lh > 0;
}

/* Is a transform of this size divided? The odds depend on the ones above and
 * on the left, or on their blocks if they have no transforms. */
static int
read_split(Decoder *d, Tile *t, const Block *b, int x, int y, int tw, int th)
{
	const uint32_t above = d->above[x], left = d->left[y & (SQUARE - 1)], none = 1 << SIDE_SKIPPED | 1 << SIDE_COPIED;
	const int w = (above & none) == none ? 6 - side(above, SIDE_SIZE, 3) : side(above, SIDE_TRANSFORM, 3);
	const int h = (left & none) == none ? 6 - side(left, SIDE_SIZE, 3) : side(left, SIDE_TRANSFORM, 3);
	const int most = larger(b->tw, b->th), all = smaller(larger(b->lw, b->lh), 4);
	const int near = (w && w <= tw) + (h && h <= th);
	return read_flag(&t->symbols, t->modes.tree[(larger(tw, th) != all) * 3 + (4 - most) * 6 + near]);
}

static void
add_leaf(Decoder *d, Block *b, int x, int y, int tw, int th)
{
	const Leaf leaf = { x - b->x, y - b->y, tw, th };
	d->leaves[b->leaves++] = leaf;
	for (int i = 0; i < 1 << tw; i++)
		d->above[x + i] = (tw + 1) << SIDE_TRANSFORM;
	for (int i = 0; i < 1 << th; i++)
		d->left[(y & (SQUARE - 1)) + i] = (th + 1) << SIDE_TRANSFORM;
}

/* A part of a block, which can be divided once more */
static void
read_part(Decoder *d, Tile *t, Block *b, int left, int top, int tw, int th)
{
	if (left >= d->columns[0] || top >= d->rows[0])
		return;
	int w = tw, h = th;
	if (tw + th && read_split(d, t, b, left, top, tw, th))
		split_transform(&w, &h);
	for (int y = top; y < top + (1 << th); y += 1 << h)
		for (int x = left; x < left + (1 << tw); x += 1 << w)
			if (x < d->columns[0] && y < d->rows[0])
				add_leaf(d, b, x, y, w, h);
}

/* Section 5.11.17: the transforms of a copied block, starting with the largest
 * possible size */
static void
read_tree(Decoder *d, Tile *t, Block *b)
{
	for (int y = b->y; y < b->y + b->h; y += 1 << b->th)
		for (int x = b->x; x < b->x + b->w; x += 1 << b->tw) {
			if (x >= d->columns[0] || y >= d->rows[0])
				continue;
			if (!read_split(d, t, b, x, y, b->tw, b->th)) {
				add_leaf(d, b, x, y, b->tw, b->th);
				continue;
			}
			int tw = b->tw, th = b->th;
			split_transform(&tw, &th);
			for (int i = 0; i < 1 << b->th; i += 1 << th)
				for (int j = 0; j < 1 << b->tw; j += 1 << tw)
					read_part(d, t, b, x + j, y + i, tw, th);
		}
}

/* Sections 5.11.15 and 5.11.16 */
static void
read_transform_size(Decoder *d, Tile *t, Block *b)
{
	b->tw = b->lw < 4 ? b->lw : 4;
	b->th = b->lh < 4 ? b->lh : 4;
	if (b->lossless) {
		b->tw = b->th = 0;
		return;
	}
	const int size = b->tw > b->th ? b->tw : b->th;
	if (!size || !d->frame->choose_size || (b->skipped && b->copied))
		return;
	if (b->copied) {
		read_tree(d, t, b);
		return;
	}
	const uint32_t above = d->above[b->x], left = d->left[b->y & (SQUARE - 1)];
	const int near = (side(above, SIDE_COPIED, 1) ? 6 - side(above, SIDE_SIZE, 3) : side(above, SIDE_TRANSFORM, 3)) > b->tw;
	const int near_left = (side(left, SIDE_COPIED, 1) ? 6 - side(left, SIDE_SIZE, 3) : side(left, SIDE_TRANSFORM, 3)) > b->th;
	const int depth = size == 1 ? read_flag(&t->symbols, t->modes.depth8[near + near_left])
		: read_symbol(&t->symbols, t->modes.depth[size - 2][near + near_left], 4, 3);
	for (int i = 0; i < depth; i++)
		split_transform(&b->tw, &b->th);
}

int
read_skip(Decoder *d, Tile *t, const Block *b)
{
	const Frame *const f = d->frame;
	if (f->segment_first && f->carried.features[b->segment] >> SEGMENT_SKIP & 1)
		return 1;
	return read_flag(&t->symbols, t->modes.skip[side(d->above[b->x], SIDE_SKIPPED, 1) + side(d->left[b->y & (SQUARE - 1)], SIDE_SKIPPED, 1)]);
}

/* The segment, and if there are coefficients, sections 5.11.7 and 5.11.18 */
static int
read_start(Decoder *d, Tile *t, Block *b)
{
	const Frame *const f = d->frame;
	if (!f->intra)
		return read_later_start(d, t, b);
	if (f->segments && f->segment_first && read_segment(d, t, b))
		return 422;
	b->skipped = read_skip(d, t, b);
	return f->segments && !f->segment_first ? read_segment(d, t, b) : 0;
}

/* Sections 5.11.7 and 5.11.18 */
int
read_block(Decoder *d, Tile *t, Block *b)
{
	const Sequence *const q = d->sequence;
	const Frame *const f = d->frame;
	Symbols *const s = &t->symbols;
	const uint32_t above = d->above[b->x], left = d->left[b->y & (SQUARE - 1)];
	b->segment = b->skipped = b->copied = b->colors = b->chroma_colors = b->leaves = 0;
	b->mode = b->chroma_mode = b->angle = b->chroma_angle = 0;
	b->filter = -1;
	b->flags = b->references[0] = 0;
	b->references[1] = -1;
	if (read_start(d, t, b))
		return 422;
	b->lossless = f->lossless[b->segment];
	read_strength(d, t, b);
	read_changes(d, t, b);
	const int large = (b->lw > b->lh ? b->lw : b->lh) > 3;
	if (f->copies && read_flag(s, t->modes.copied)) {
		b->copied = 1;
		const int status = read_vector(d, t, b);
		read_transform_size(d, t, b);
		return status;
	}
	if (!f->intra && read_inter(d, t, b)) {
		b->copied = 1;
		const int status = read_later_block(d, t, b);
		read_transform_size(d, t, b);
		return status;
	}
	b->mode = read_symbol(s, f->intra ? t->modes.key_luma[side(above, SIDE_MODE, 3)][side(left, SIDE_MODE, 3)]
		: t->modes.luma[smaller(smaller(b->lw, b->lh), 3)], 16, 13);
	b->angle = read_angle(t, b, b->mode);
	if (b->chroma) {
		const int from_luma = b->lossless ? b->lw <= q->half_w && b->lh <= q->half_h : !large;
		b->chroma_mode = read_symbol(s, t->modes.chroma[from_luma][b->mode], 16, 13 + from_luma);
		if (b->chroma_mode == FROM_LUMA)
			read_alphas(t, b);
		b->chroma_angle = read_angle(t, b, b->chroma_mode);
	}
	if (f->screen_tools && b->lw + b->lh > 1 && b->lw < 5 && b->lh < 5)
		read_palettes(d, t, b);
	if (q->filter_intra && b->mode == DC && !b->colors && !large && read_flag(s, t->modes.filter[size_numbers[b->lw][b->lh]]))
		b->filter = read_symbol(s, t->modes.filter_mode, 8, 5);
	read_color_maps(d, t, b);
	read_transform_size(d, t, b);
	return 0;
}

void
write_sides(Decoder *d, const Block *b)
{
	const int smooth = b->mode >= SMOOTH && b->mode <= SMOOTH_H, y = b->y & (SQUARE - 1);
	const uint32_t both = mode_kinds[b->mode] << SIDE_MODE | b->skipped << SIDE_SKIPPED | b->copied << SIDE_COPIED | smooth << SIDE_SMOOTH
		| b->segment << SIDE_SEGMENT | b->colors << SIDE_COLORS | b->chroma_colors << SIDE_CHROMA_COLORS;
	const uint32_t above = both | (5 - b->lw) << SIDE_SIZE | (b->tw + 1) << SIDE_TRANSFORM;
	const uint32_t left = both | (5 - b->lh) << SIDE_SIZE | (b->th + 1) << SIDE_TRANSFORM;
	/* The sizes of different transforms are already there. */
	const uint32_t transform = b->leaves ? 7 << SIDE_TRANSFORM : 0;
	for (int i = 0; i < b->w; i++)
		d->above[b->x + i] = (above & ~transform) | (d->above[b->x + i] & transform);
	for (int i = 0; i < b->h; i++)
		d->left[y + i] = (left & ~transform) | (d->left[y + i] & transform);
	for (int plane = 0; plane < 3; plane++) {
		if (!(plane ? b->chroma_colors : b->colors))
			continue;
		for (int i = 0; i < b->w; i++)
			memcpy(d->above_colors[plane][b->x + i], d->colors[plane], 16);
		for (int i = 0; i < b->h; i++)
			memcpy(d->left_colors[plane][y + i], d->colors[plane], 16);
	}
	if (!b->chroma)
		return;
	const int half_w = d->sequence->half_w, half_h = d->sequence->half_h;
	const int chroma_smooth = b->chroma_mode >= SMOOTH && b->chroma_mode <= SMOOTH_H;
	memset(d->above_smooth + (b->x >> half_w), chroma_smooth, (b->w + half_w) >> half_w);
	memset(d->left_smooth + (y >> half_h), chroma_smooth, (b->h + half_h) >> half_h);
}

/* Section 5.11.4. The size of the square is 8 << size pixels. */
int
read_partition(Decoder *d, Tile *t, int x, int y, int size)
{
	const int half = 1 << size;
	const int in_rows = y + half < d->rows[0], in_columns = x + half < d->columns[0];
	if (!in_rows && !in_columns)
		return QUARTERS;
	const int above = side(d->above[x], SIDE_SIZE, 3) > 4 - size, left = side(d->left[y & (SQUARE - 1)], SIDE_SIZE, 3) > 4 - size;
	const int near = left * 2 + above;
	uint16_t *const odds = !size ? t->modes.split8[near] : size == 4 ? t->modes.split128[near] : t->modes.split[size - 1][near];
	if (in_rows && in_columns)
		return !size ? SYMBOL(&t->symbols, t->modes.split8[near]) : size == 4 ? SYMBOL(&t->symbols, t->modes.split128[near])
			: read_symbol(&t->symbols, odds, 16, 10);
	/* At the end of the picture, there are only two possibilities, and the odds
	 * are the sums of those of similar ones. odds[i - 1] - odds[i] is for i. The
	 * largest square has no fourths. */
	const uint16_t *const o = odds;
	uint16_t all;
	if (in_columns)
		all = o[COLUMNS - 1] - o[ROWS_A] + o[COLUMNS_A - 1] + (size < 4 ? o[COLUMNS_4 - 1] - o[COLUMNS_B] : 0);
	else
		all = o[ROWS - 1] - o[ROWS] + o[QUARTERS - 1] - o[COLUMNS_A] + (size < 4 ? o[ROWS_4 - 1] - o[ROWS_4] : 0);
	return pick_flag(&t->symbols, all) ? QUARTERS : in_columns ? ROWS : COLUMNS;
}

/* A number from low to high that is mostly near `last`, sections 5.11.58 and
 * 4.10.11: first how many bits it has, and then these */
static int
read_near(Symbols *s, int low, int high, int k, int last)
{
	const int all = high - low + 1, near = last - low;
	int start = 0, value;
	for (int i = 0;; i++) {
		const int bits = i ? k + i - 1 : k;
		if (all <= start + (3 << bits)) {
			value = start + read_uniform(s, all - start);
			break;
		}
		if (!read_bit(s)) {
			value = start + read_bits(s, bits);
			break;
		}
		start += 1 << bits;
	}
	/* The nearest ones come first, from the end that is closer. */
	const int turned = 2 * near > all, from = turned ? all - 1 - near : near;
	const int there = value > 2 * from ? value : value & 1 ? from - ((value + 1) >> 1) : from + (value >> 1);
	return low + (turned ? all - 1 - there : there);
}

static void
read_restoration(Decoder *d, Tile *t, int plane, Restoration *r)
{
	static const int8_t least[3] = { -5, -23, -17 }, most[3] = { 10, 8, 46 };
	Symbols *const s = &t->symbols;
	const int kind = d->frame->restoration[plane];
	r->type = kind == SWITCHABLE ? read_symbol(s, t->modes.restoration, 4, 3)
		: read_flag(s, kind == WIENER ? t->modes.wiener : t->modes.guided) ? kind : NOT_RESTORED;
	if (r->type == WIENER) {
		for (int i = 0; i < 2; i++) {
			r->taps[i][0] = 0;
			for (int j = plane > 0; j < 3; j++)
				r->taps[i][j] = t->wiener[plane][i][j] = read_near(s, least[j], most[j], j + 1, t->wiener[plane][i][j]);
		}
	} else if (r->type == GUIDED) {
		int8_t *const last = t->guided[plane];
		r->set = read_bits(s, 4);
		/* Some sets have only one of the two filters. */
		last[0] = r->set >= 10 && r->set < 14 ? 0 : read_near(s, -96, 31, 4, last[0]);
		last[1] = r->set >= 14 ? limit(128 - last[0], -32, 95) : read_near(s, -32, 95, 4, last[1]);
		r->weights[0] = last[0];
		r->weights[1] = last[1];
	}
}

/* Section 5.11.57. The parts have places in the final picture, which can be
 * wider. */
void
read_restorations(Decoder *d, Tile *t, int x, int y)
{
	const Frame *const f = d->frame;
	for (int plane = 0; plane < d->sequence->planes; plane++) {
		if (f->restoration[plane] == NOT_RESTORED)
			continue;
		const int half_w = plane ? d->sequence->half_w : 0, half_h = plane ? d->sequence->half_h : 0, shift = f->unit_shift[plane], size = 1 << shift;
		const int h = (f->h + half_h) >> half_h, rows = larger((h + (size >> 1)) >> shift, 1);
		const int row = ((y * 4 >> half_h) + size - 1) >> shift, end = (((y + d->square) * 4 >> half_h) + size - 1) >> shift;
		if (row >= end || row >= rows)
			continue;
		const int step = (4 >> half_w) * f->denominator, all = 8 << shift;
		const int first = (x * step + all - 1) / all, last = smaller(((x + d->square) * step + all - 1) / all, d->parts_in_row[plane]);
		for (int i = first; i < last; i++)
			read_restoration(d, t, plane, d->restoration[plane] + i);
	}
}
