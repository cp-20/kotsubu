/* Reads the trees of blocks of a slice: ITU-T H.265, sections 7.3.8 and 9.3 */
#include <string.h>
#include "parse.h"

/* Unpacks the next bytes. They are in the opposite order, so that one of them
 * after the other can be added to a number. The 8 bytes before them stay, because
 * the next part of the data can start there. */
STEP void
feed(Lane *l)
{
	const int unread = l->bins.at + 8;
	memmove(l->bytes + FEED - unread, l->bytes, unread + 8);
	uint32_t at = l->at;
	for (int i = FEED - unread; i > 0;) {
		/* 16 bytes at once, if there aren't two zeros in a row, which can have a byte behind them that doesn't count */
		if (i >= 16 && at >= 2 && at + 16 <= l->size) {
			const vec now = wasm_v128_load(l->data + at), zero = wasm_i8x16_const_splat(0);
			const vec before = wasm_v128_and(wasm_i8x16_eq(wasm_v128_load(l->data + at - 1), zero), wasm_i8x16_eq(wasm_v128_load(l->data + at - 2), zero));
			if (!wasm_v128_any_true(before)) {
				i -= 16;
				wasm_v128_store(l->bytes + i, wasm_i8x16_shuffle(now, now, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0));
				at += 16;
				continue;
			}
		}
		if (at < l->size && is_stuffing(l->data, at))
			at++;
		l->bytes[--i] = at < l->size ? l->data[at++] : 0;
	}
	l->at = at;
	l->bins.at = FEED - 8;
}

INLINE void
check_feed(Lane *l)
{
	if (l->bins.at < NEEDED)
		feed(l);
}

void
hevc_start_data(Lane *l, uint32_t at)
{
	l->at = at;
	l->bins.at = -8;
	feed(l);
	start_bins(&l->bins, l->bytes, l->bins.at);
}

void
hevc_next_data(Lane *l)
{
	l->bins.at = next_part(&l->bins);
	check_feed(l);
	start_bins(&l->bins, l->bytes, l->bins.at);
}

/* A bin with a state, and up to AHEAD without */
INLINE int
flag(Lane *l, int state)
{
	return decide_and_keep(&l->bins, l->bytes, l->states + state);
}

STEP int
equal(Lane *l, int n)
{
	return equal_bins(&l->bins, l->bytes, n);
}

/* How many bins are 1 before the first 0, which is missing after `most` */
static int
count_ones(Lane *l, int most)
{
	int n = 0;
	while (n < most && equal(l, 1))
		n++;
	return n;
}

int
hevc_is_end(Lane *l)
{
	return is_end(&l->bins, l->bytes);
}

/* Section 9.3.2.2 */
void
hevc_first_states_of(Lane *l)
{
	const int qp = l->slice.qp < 0 ? 0 : l->slice.qp;
	for (int i = 0; i < CONTEXTS; i++) {
		const int first = hevc_first_states[i], state = (((first >> 4) * 5 - 45) * qp >> 4) + ((first & 15) << 3) - 16;
		const int s = state < 1 ? 1 : state > 126 ? 126 : state;
		l->states[i] = s < 64 ? 4 * (63 - s) : 4 * (s - 64) + 2;
	}
	memset(l->states + CONTEXTS, 0, 4);
}

int
hevc_neighbours(const Lane *l)
{
	const int across = l->right - l->left, x = l->column - l->left, y = l->row - l->top, at = y * across + x;
	return (x > 0 && at - 1 >= l->start) * LEFT
		| (y > 0 && at - across >= l->start) * ABOVE
		| (x > 0 && y > 0 && at - across - 1 >= l->start) * CORNER
		| (x < across - 1 && y > 0 && at - across + 1 >= l->start) * RIGHT;
}

/* Section 7.3.8.3 */
static void
read_offsets(Lane *l, Around *here, const Around *left, const Around *above, int around)
{
	const Sequence *const s = l->sequence;
	const int *const on = l->slice.sao;
	memset(here->kind, 0, sizeof here->kind);
	if (!on[0] && !on[1])
		return;
	const Around *same = 0;
	if (around & LEFT && flag(l, SAO_SAME))
		same = left;
	else if (around & ABOVE && flag(l, SAO_SAME))
		same = above;
	if (same) {
		memcpy(here->kind, same->kind, sizeof here->kind);
		memcpy(here->place, same->place, sizeof here->place);
		memcpy(here->change, same->change, sizeof here->change);
		return;
	}
	for (int plane = 0; plane < (s->chroma ? 3 : 1); plane++) {
		if (!on[plane > 0])
			continue;
		const int kind = here->kind[plane] = plane == 2 ? here->kind[1] : flag(l, SAO_KIND) ? 1 + equal(l, 1) : 0;
		if (!kind)
			continue;
		int16_t *const change = here->change[plane];
		const int bits = s->bits[plane > 0], most = (1 << ((bits < 10 ? bits : 10) - 5)) - 1;
		for (int i = 0; i < 4; i++)
			change[i] = count_ones(l, most) << l->picture->sao_shift[plane > 0];
		if (kind == 1) {
			for (int i = 0; i < 4; i++)
				if (change[i] && equal(l, 1))
					change[i] = -change[i];
			here->place[plane] = equal(l, 5);
		} else {
			change[2] = -change[2];
			change[3] = -change[3];
			here->place[plane] = plane == 2 ? here->place[1] : equal(l, 2);
		}
	}
}

/* Table 8-10 */
static int
color_qp(const Sequence *s, int qp)
{
	static const uint8_t less[14] = { 29, 30, 31, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37 };
	if (s->chroma != 1)
		return qp < 51 ? qp : 51;
	return qp < 30 ? qp : qp < 44 ? less[qp - 30] : qp - 6;
}

/* What the factors of a plane depend on: section 8.6.1 */
static int
plane_qp(const Lane *l, int plane)
{
	const Sequence *const s = l->sequence;
	const int more = 6 * (s->bits[plane > 0] - 8);
	if (!plane)
		return l->qp + more;
	const int qp = l->qp + l->slice.offsets[plane - 1] + l->more_offsets[plane - 1];
	return color_qp(s, qp < -more ? -more : qp > 57 ? 57 : qp) + more;
}

static Block *
add_block(Lane *l, Tree *t, int plane, int x, int y, int size, int mode, int around)
{
	const Sequence *const s = l->sequence;
	const int shift_x = shift_w(s, plane), shift_y = shift_h(s, plane), side = 1 << size;
	const int right = ((s->w - (l->column << s->block)) >> shift_x) - x - side;
	const int below = ((s->h - (l->row << s->block)) >> shift_y) - y - side;
	Block *const b = &t->blocks[plane][t->count[plane]++ & (SIDE * SIDE / 16 - 1)];
	*b = (Block) {
		.x = x, .y = y, .size = size, .mode = mode, .around = around,
		.right = !(around & RIGHT) || right < 0 ? 0 : right < side ? right : side,
		.below = !(around & BELOW) || below < 0 ? 0 : below < side ? below : side,
		.plain = l->exact && s->straight,
		.levels = t->used,
	};
	return b;
}

/* The blocks for the colors of a transform, which is at x, y. Returns the first
 * one. */
static Block *
add_colors(Lane *l, Tree *t, int plane, int x, int y, int size, int mode, int around)
{
	if (l->sequence->chroma != 2)
		return add_block(l, t, plane, x, y, size, mode, around);
	/* Two squares, one above the other */
	const int rest = around & LEFT ? LEFT | CORNER : 0;
	Block *const b = add_block(l, t, plane, x, y, size, mode, (around & ~BELOW) | (around & LEFT ? BELOW : 0));
	add_block(l, t, plane, x, y + (1 << size), size, mode, ABOVE | rest | (around & BELOW));
	return b;
}

/* The levels of a transform. */
#include "levels.h"

/* Section 7.3.8.14 */
static int
read_qp(Lane *l)
{
	int change = 0;
	while (change < 5 && flag(l, DELTA_QP + (change > 0)))
		change++;
	if (change == 5) {
		const int more = count_ones(l, 8);
		change += (1 << more) - 1 + equal(l, more);
	}
	if (change && equal(l, 1))
		change = -change;
	const int more = 6 * (l->sequence->bits[0] - 8);
	if (change < -(26 + more / 2) || change > 25 + more / 2)
		return 0;
	l->qp = (l->base_qp + change + 52 + 2 * more) % (52 + more) - more;
	l->qp_known = 1;
	return 1;
}

/* Section 7.3.8.15: other quantization for the colors */
static void
read_color_offsets(Lane *l)
{
	const Picture *const p = l->picture;
	l->offsets_known = 1;
	l->more_offsets[0] = l->more_offsets[1] = 0;
	if (!flag(l, LIST))
		return;
	int i = 0;
	while (i < p->offset_lists - 1 && flag(l, LIST_PLACE))
		i++;
	l->more_offsets[0] = p->list_offsets[0][i];
	l->more_offsets[1] = p->list_offsets[1][i];
}

/* Section 7.3.8.12: a part of the first difference is added to this one. */
static int
read_cross(Lane *l, int plane)
{
	int n = 0;
	while (n < 4 && flag(l, CROSS + 4 * (plane - 1) + n))
		n++;
	if (!n)
		return 0;
	return flag(l, CROSS_SIGN + plane - 1) ? -(1 << (n - 1)) : 1 << (n - 1);
}

/* Section 7.3.8.10. The first plane has levels if `first` is set. */
static int
read_unit(Lane *l, Tree *t, Node n, int first)
{
	const Sequence *const s = l->sequence;
	const Picture *const p = l->picture;
	const int half = 1 << (l->block_size - 3);
	const int part = l->parts == 1 ? 0 : (n.x - l->block_x >= half) + 2 * (n.y - l->block_y >= half);
	if (first || n.colors) {
		if (p->delta_qp && !l->qp_known && !read_qp(l))
			return 0;
		if (n.colors && !l->exact && l->slice.lists && !l->offsets_known)
			read_color_offsets(l);
	}
	Block *const b = add_block(l, t, 0, 4 * n.x, 4 * n.y, n.size, l->modes[part], n.around);
	if (first)
		read_levels(l, t, b, 0);
	int size = n.size - (s->chroma != 3), x = n.x, y = n.y, around = n.around;
	if (!s->chroma)
		return 1;
	/* The colors of 4 small blocks follow the last one of them. */
	if (size < 2) {
		if (n.part < 3)
			return 1;
		size = 2;
		x &= ~1;
		y &= ~1;
		around = l->corner_around;
	}
	const int color_part = s->chroma == 3 ? part : 0;
	for (int plane = 1; plane < 3; plane++) {
		const int cross = p->cross && first && l->same_mode[color_part] ? read_cross(l, plane) : 0;
		Block *const c = add_colors(l, t, plane, 4 * x >> s->half_w, 4 * y >> s->half_h, size, l->color_modes[color_part], around);
		c->cross = cross;
		for (int i = 0; i < (s->chroma == 2 ? 2 : 1); i++)
			if (n.colors >> (2 * (plane - 1) + i) & 1)
				read_levels(l, t, c + i, plane);
	}
	return 1;
}

/* Which neighbours the four parts of a block have */
static int
part_around(int around, int part)
{
	switch (part) {
	case 0:
		return (around & (ABOVE | LEFT | CORNER)) | (around & ABOVE ? RIGHT : 0) | (around & LEFT ? BELOW : 0);
	case 1:
		return LEFT | (around & (ABOVE | RIGHT)) | (around & ABOVE ? CORNER : 0);
	case 2:
		return ABOVE | RIGHT | (around & (LEFT | BELOW)) | (around & LEFT ? CORNER : 0);
	default:
		return ABOVE | LEFT | CORNER;
	}
}

static void
push(Lane *l, Node n)
{
	if (l->nodes < NODES)
		l->node[l->nodes++] = n;
}

/* The four parts of a block. Those outside of the picture don't exist. */
static void
divide(Lane *l, Node n, int colors)
{
	const Sequence *const s = l->sequence;
	const int half = 1 << (n.size - 3);
	const int w = (s->w - (l->column << s->block)) >> 2, h = (s->h - (l->row << s->block)) >> 2;
	for (int part = 3; part >= 0; part--) {
		const int x = n.x + (part & 1) * half, y = n.y + (part >> 1) * half;
		if (x < w && y < h)
			push(l, (Node) {
				.kind = n.kind, .x = x, .y = y, .size = n.size - 1, .depth = n.depth + 1,
				.around = part_around(n.around, part), .part = part, .colors = colors
			});
	}
}

/* Marks the edges of a block for the filters. They see later whether those of the
 * tree separate slices or tiles. */
static void
mark_edges(const Lane *l, const Notes *notes, Node n)
{
	if (l->slice.unfiltered || (n.x | n.y) & 1)
		return;
	const int left = (l->column << (l->sequence->block - 3)) + (n.x >> 1), top = n.y >> 1, side = n.size > 3 ? 1 << (n.size - 3) : 1;
	for (int i = 0; i < side; i++) {
		notes->marks[1 + top][left + i] |= EDGE_ABOVE;
		notes->marks[1 + top + i][left] |= EDGE_LEFT;
	}
}

/* Section 7.3.8.8 */
static int
read_transforms(Lane *l, Tree *t, const Notes *notes, Node n)
{
	const Sequence *const s = l->sequence;
	const int whole = n.depth || l->parts == 1;
	int divided;
	if (whole && n.size <= s->max_transform && n.size > s->min_transform && n.depth < l->most_depth)
		divided = flag(l, DIVIDE + 5 - n.size);
	else
		divided = !whole || n.size > s->max_transform;
	int colors = n.colors;
	if (s->chroma == 3 || (s->chroma && n.size > 2)) {
		const int two = s->chroma == 2 && (!divided || n.size == 3);
		colors = 0;
		for (int i = 0; i < 4; i += 2)
			if (n.colors >> i & 3) {
				colors |= flag(l, CODED_COLOR + n.depth) << i;
				if (two)
					colors |= flag(l, CODED_COLOR + n.depth) << (i + 1);
			}
	}
	if (divided) {
		if (n.size == 3)
			l->corner_around = n.around;
		divide(l, n, colors);
		return 1;
	}
	mark_edges(l, notes, n);
	n.colors = colors;
	return read_unit(l, t, n, flag(l, CODED + !n.depth));
}

/* Section 7.3.8.7: samples that aren't compressed */
static void
read_raw(Lane *l, Tree *t, Node n)
{
	const Sequence *const s = l->sequence;
	l->bins.at = next_part(&l->bins);
	uint64_t value = 0;
	int known = 0;
	for (int plane = 0; plane < (s->chroma ? 3 : 1); plane++) {
		const int size = n.size - shift_w(s, plane), x = 4 * n.x >> shift_w(s, plane), y = 4 * n.y >> shift_h(s, plane);
		Block *const b = plane ? add_colors(l, t, plane, x, y, size, 1, 0) : add_block(l, t, 0, x, y, size, 1, 0);
		const int bits = s->raw_bits[plane > 0], shift = s->bits[plane > 0] - bits;
		for (int i = 0; i < (plane && s->chroma == 2 ? 2 : 1); i++) {
			b[i].kind = RAW;
			b[i].levels = t->used;
			int16_t *const levels = t->levels + 16 * t->used;
			for (int j = 0; j < 1 << 2 * size; j++) {
				if (known < bits) {
					check_feed(l);
					uint64_t next;
					memcpy(&next, l->bytes + l->bins.at, 8);
					value |= next >> known;
					l->bins.at -= (63 - known) >> 3;
					known |= 56;
				}
				levels[j] = value >> (64 - bits) << shift;
				value <<= bits;
				known -= bits;
			}
			t->used += 1 << (2 * size - 4);
		}
	}
	l->bins.at += known >> 3;
	check_feed(l);
	start_bins(&l->bins, l->bytes, l->bins.at);
}

/* Sections 7.3.8.5 and 8.4.2: how the samples of a block are predicted */
static void
read_modes(Lane *l, Node n)
{
	const int count = l->parts, side = 1 << (n.size - 2 - (count > 1));
	int usual[4];
	for (int i = 0; i < count; i++)
		usual[i] = flag(l, USUAL_MODE);
	for (int i = 0; i < count; i++) {
		const int x = n.x + (i & 1) * side, y = n.y + (i >> 1) * side;
		const int a = l->left_mode[y], b = l->above_mode[x];
		int likely[3];
		if (a != b) {
			likely[0] = a;
			likely[1] = b;
			likely[2] = a && b ? 0 : a != 1 && b != 1 ? 1 : 26;
		} else if (a < 2) {
			likely[0] = 0;
			likely[1] = 1;
			likely[2] = 26;
		} else {
			likely[0] = a;
			likely[1] = 2 + (a + 29) % 32;
			likely[2] = 2 + (a - 1) % 32;
		}
		int mode;
		if (usual[i])
			mode = likely[count_ones(l, 2)];
		else {
			/* The number among the others */
			mode = equal(l, 5);
			int last = -1;
			for (int j = 0; j < 3; j++) {
				int least = 35;
				for (int k = 0; k < 3; k++)
					if (likely[k] > last && likely[k] < least)
						least = likely[k];
				mode += mode >= least;
				last = least;
			}
		}
		l->modes[i] = mode;
		memset(l->left_mode + y, mode, side);
		memset(l->above_mode + x, mode, side);
	}
}

/* Section 8.4.3 */
static void
read_color_modes(Lane *l)
{
	/* For colors with half the width: table 8-3 */
	static const uint8_t half[35] = {
		0, 1, 2, 2, 2, 2, 3, 5, 7, 8, 10, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 23, 24, 24, 25, 25, 26, 27, 27, 28, 28, 29, 29, 30, 31
	};
	static const uint8_t usual[4] = { 0, 26, 10, 1 };
	const int chroma = l->sequence->chroma;
	for (int i = 0; i < (chroma == 3 ? l->parts : 1) && chroma; i++) {
		int mode = l->modes[i];
		l->same_mode[i] = !flag(l, COLOR_MODE);
		if (!l->same_mode[i]) {
			const int other = usual[equal(l, 2)];
			mode = other == mode ? 34 : other;
		}
		l->color_modes[i] = chroma == 2 ? half[mode] : mode;
	}
}

/* Section 7.3.8.5 */
static int
read_coding(Lane *l, Tree *t, const Notes *notes, Node n)
{
	const Sequence *const s = l->sequence;
	const Picture *const p = l->picture;
	const int side = 1 << (n.size - 3), column = (l->column << (s->block - 3)) + (n.x >> 1);
	memset(l->left_depth + (n.y >> 1), n.depth, side);
	memset(notes->depth + column, n.depth, side);
	l->block_x = n.x;
	l->block_y = n.y;
	l->block_size = n.size;
	l->exact = p->bypass && flag(l, BYPASS);
	l->parts = n.size == s->min_block && !flag(l, WHOLE) ? 4 : 1;
	const int raw = l->parts == 1 && s->raw && n.size >= s->min_raw && n.size <= s->max_raw && is_end(&l->bins, l->bytes);
	if (l->exact || (raw && s->raw_unfiltered))
		for (int i = 0; i < side; i++)
			for (int j = 0; j < side; j++)
				notes->marks[1 + (n.y >> 1) + i][column + j] |= STILL;
	n.kind = FINISH;
	push(l, n);
	if (raw) {
		mark_edges(l, notes, n);
		memset(l->left_mode + n.y, 1, 2 * side);
		memset(l->above_mode + n.x, 1, 2 * side);
		read_raw(l, t, n);
		return 1;
	}
	read_modes(l, n);
	read_color_modes(l);
	l->most_depth = s->depth + (l->parts > 1);
	n.kind = TRANSFORMS;
	n.depth = 0;
	n.part = 0;
	n.colors = s->chroma ? 5 : 0;
	return read_transforms(l, t, notes, n);
}

/* Section 8.6.1: a new area for which the quantization can change */
static void
start_group(Lane *l, const Notes *notes, Node n)
{
	const int8_t *const row = notes->qp[1 + (n.y >> 1)] + (l->column << (l->sequence->block - 3));
	const int left = n.x ? row[(n.x >> 1) - 1] : l->last_qp;
	const int above = n.y ? notes->qp[n.y >> 1][(l->column << (l->sequence->block - 3)) + (n.x >> 1)] : l->last_qp;
	l->qp = l->base_qp = (left + above + 1) >> 1;
	l->qp_known = 0;
}

/* Section 7.3.8.4 */
static int
is_divided(Lane *l, const Notes *notes, Node n)
{
	const Sequence *const s = l->sequence;
	const int side = 1 << n.size;
	if ((l->column << s->block) + 4 * n.x + side > s->w || (l->row << s->block) + 4 * n.y + side > s->h || n.size == s->min_block)
		return n.size > s->min_block;
	const int above = notes->depth[(l->column << (s->block - 3)) + (n.x >> 1)];
	return flag(l, SPLIT + (l->left_depth[n.y >> 1] > n.depth) + (above > n.depth));
}

static void
finish(Lane *l, const Notes *notes, Node n)
{
	const int column = (l->column << (l->sequence->block - 3)) + (n.x >> 1), side = 1 << (n.size - 3);
	for (int i = 0; i < side; i++)
		memset(notes->qp[1 + (n.y >> 1) + i] + column, l->qp, side);
	l->last_qp = l->qp;
}

int
hevc_read_tree(Lane *l, Tree *t, const Notes *notes, int around)
{
	const Sequence *const s = l->sequence;
	const Picture *const p = l->picture;
	const int columns = 1 << (s->block - 3);
	Around *const here = notes->here + l->column;
	t->count[0] = t->count[1] = t->count[2] = t->used = 0;
	/* What isn't there counts as not divided, and as evenly gray. */
	if (!(around & LEFT)) {
		memset(l->left_depth, 0, sizeof l->left_depth);
		memset(l->left_mode, 1, sizeof l->left_mode);
	}
	if (!(around & ABOVE)) {
		const int column = l->column << (s->block - 3), rest = ((s->w + 7) >> 3) - column;
		memset(notes->depth + column, 0, rest < columns ? rest : columns);
	}
	memset(l->above_mode, 1, sizeof l->above_mode);
	check_feed(l);
	*here = (Around) { .slice = l->order, .across = l->slice.across, .beta = l->slice.beta, .tc = l->slice.tc };
	read_offsets(l, here, here - 1, notes->above + l->column, around);
	l->nodes = 0;
	push(l, (Node) { .kind = CODING, .size = s->block, .around = around });
	while (l->nodes) {
		const Node n = l->node[--l->nodes];
		check_feed(l);
		if (n.kind == TRANSFORMS) {
			if (!read_transforms(l, t, notes, n))
				return 0;
		} else if (n.kind == FINISH)
			finish(l, notes, n);
		else {
			if (n.size >= p->delta_qp_size)
				start_group(l, notes, n);
			if (n.size >= p->offset_size)
				l->offsets_known = 0;
			if (is_divided(l, notes, n))
				divide(l, n, 0);
			else if (!read_coding(l, t, notes, n))
				return 0;
		}
	}
	return 1;
}
