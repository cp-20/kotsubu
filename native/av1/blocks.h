/* Decodes blocks: predictions and what is added to them. This file is included
 * for samples of 1 and of 2 bytes, with Sample as their type and NAME() for the
 * names. */

/* The pixels at a unit of a plane */
static Sample *
NAME(place)(const Decoder *d, int plane, int x, int y)
{
	const int row = (y - (d->top >> (plane ? d->sequence->half_h : 0))) * 4;
	return (Sample *) (d->pixels[plane] + row * d->stride[plane]) + x * 4;
}

/* Copies are made of whole pixels of luma, but those of chroma can be the mean
 * of two or four. */
static void
NAME(copy_block)(Decoder *d, const Block *b)
{
	const int across = b->vectors[0].x >> 3, down = b->vectors[0].y >> 3;
	for (int plane = 0; plane < (b->chroma ? 3 : 1); plane++) {
		const int half_w = plane ? d->sequence->half_w : 0, half_h = plane ? d->sequence->half_h : 0;
		const int w = larger(b->w * 4 >> half_w, 4), h = larger(b->h * 4 >> half_h, 4), stride = d->stride[plane] / (int) sizeof(Sample);
		Sample *const to = NAME(place)(d, plane, b->x >> half_w, b->y >> half_h);
		const Sample *const from = to + (down >> half_h) * stride + (across >> half_w);
		const int more_x = across & half_w, more_y = down & half_h ? stride : 0;
		for (int y = 0; y < h; y++)
			for (int x = 0; x < w; x += NAME(LANES))
				wasm_v128_store(to + y * stride + x, NAME(mean_of_four)(from + y * stride + x, more_x, more_y));
	}
}

/* Everything inside of a block that has the size of a transform. x and y are
 * units of the plane, and in_x and in_y are the place in the block. */
static void
NAME(predict)(Decoder *d, const Block *b, int plane, int x, int y, int in_x, int in_y, int tw, int th)
{
	static const uint8_t angles[8] = { 90, 180, 45, 135, 113, 157, 203, 67 };
	const Sequence *const q = d->sequence;
	const int chroma = plane > 0, w = 4 << tw, h = 4 << th, stride = d->stride[plane] / (int) sizeof(Sample);
	Sample *const p = NAME(place)(d, plane, x, y);
	if (chroma ? b->chroma_colors : b->colors) {
		NAME(paint)(p, stride, w, h, d->color_map[chroma] + in_y * 4 * 64 + in_x * 4, d->colors[plane]);
		return;
	}
	const int have_above = in_y || (chroma ? b->chroma_above : b->above), have_left = in_x || (chroma ? b->chroma_left : b->left);
	const int in_w = 4 * (d->columns[chroma] - x), in_h = 4 * (d->rows[chroma] - y);
	const int mode = chroma ? b->chroma_mode : b->mode;
	const int angle = mode >= V && mode <= D67 ? angles[mode - V] + 3 * (chroma ? b->chroma_angle : b->angle) : 0;
	const int half_w = chroma & q->half_w, half_h = chroma & q->half_h;
	if (angle && angle != 90 && angle != 180) {
		const int column = x & ((d->square >> half_w) - 1), row = y & ((d->square >> half_h) - 1);
		/* Are there also pixels above the next transform, and next to the one below? */
		const uint8_t *const finished = d->finished[plane] + 1 + column;
		const int right = finished[1 << tw] > row, below = finished[-1] > row + (1 << th) + 1;
		const int smooth = !chroma ? (d->above[b->x] | d->left[b->y & (SQUARE - 1)]) >> SIDE_SMOOTH & 1
			: d->above_smooth[b->x >> half_w] | d->left_smooth[(b->y & (SQUARE - 1)) >> half_h];
		NAME(predict_angle)(p, stride, w, h, angle, have_above ? smaller(in_w, w << right) : 0, have_left ? smaller(in_h, h << below) : 0,
			smooth, q->edge_filter, q->bits);
		return;
	}
	const Sample *above = p - stride, *left = p - 1;
	int step = stride;
	NAME(Edges) e;
	if (!have_above || !have_left || w > in_w || h > in_h) {
		NAME(complete_edges)(&e, p, stride, w, h, have_above ? in_w : 0, have_left ? in_h : 0, q->bits);
		above = e.above + 16;
		left = e.left;
		step = 1;
	}
	if (!chroma && b->filter >= 0) {
		NAME(predict_filtered)(p, stride, w, h, b->filter, above, left, step, q->bits);
	} else if (angle) {
		NAME(predict_straight)(p, stride, w, h, above, left, step, angle == 90);
	} else if (mode >= SMOOTH && mode <= SMOOTH_H) {
		NAME(predict_smooth)(p, stride, w, h, mode, above, left, step);
	} else if (mode == PAETH) {
		NAME(predict_paeth)(p, stride, w, h, above, left, step);
	} else {
		const int mean = NAME(mean_of_edges)(above, left, step, w, h, have_above, have_left, q->bits);
		if (mode == FROM_LUMA)
			NAME(add_luma)(p, stride, NAME(place)(d, 0, x << half_w, y << half_h), d->stride[0] / (int) sizeof(Sample), w, h,
				smaller(w, (b->known_w >> half_w) - x * 4), smaller(h, (b->known_h >> half_h) - y * 4), half_w, half_h, tw + th + 4,
				b->alpha[plane - 1], mean, q->bits);
		else
			NAME(fill)(p, stride, w, h, NAME(all)(mean));
	}
}

#include "later-predict.h"

/* Section 5.11.35 */
static int
NAME(decode_transform)(Decoder *d, Tile *t, Block *b, int plane, int x, int y, int in_x, int in_y, int tw, int th)
{
	const int chroma = plane > 0;
	if (x >= d->columns[chroma] || y >= d->rows[chroma])
		return 0;
	if (!b->copied)
		NAME(predict)(d, b, plane, x, y, in_x, in_y, tw, th);
	if (!chroma) {
		b->known_w = 4 * (x + (1 << tw));
		b->known_h = 4 * (y + (1 << th));
	}
	if (!b->skipped) {
		Coefficients c;
		if (read_coefficients(d, t, b, plane, x, y, tw, th, &c))
			return 422;
		if (b->copied && !plane)
			for (int i = 0; i < 1 << th; i++)
				memset(d->kinds[(y & (SQUARE - 1)) + i] + (x & (SQUARE - 1)), c.kind, 1 << tw);
		if (c.end)
			add_transform((uint8_t *) NAME(place)(d, plane, x, y), d->stride[plane], d->values, d->items, &c, tw, th, d->sequence->bits, b->lossless);
	}
	finish_transform(d, plane, x, y, tw, th);
	return 0;
}

/* Section 5.11.34: pieces of 64x64 pixels with all of their planes */
static int
NAME(decode_block)(Decoder *d, Tile *t, int x, int y, int lw, int lh)
{
	const Sequence *const q = d->sequence;
	Block b;
	place_block(d, t, &b, x, y, lw, lh);
	int status = read_block(d, t, &b);
	if (status)
		return status;
	if (b.skipped)
		clear_levels(d, &b);
	if (b.copied && !d->frame->intra)
		NAME(predict_later)(d, &b);
	else
	if (b.copied)
		NAME(copy_block)(d, &b);
	choose_steps(d, t, &b);
	int leaf = 0;
	for (int down = 0; down < b.h; down += 16)
		for (int across = 0; across < b.w; across += 16)
			for (int plane = 0; plane < (b.chroma ? 3 : 1); plane++) {
				if (!plane && b.leaves) {
					for (; leaf < b.leaves && d->leaves[leaf].x >> 4 == across >> 4 && d->leaves[leaf].y >> 4 == down >> 4; leaf++) {
						const Leaf l = d->leaves[leaf];
						status = NAME(decode_transform)(d, t, &b, 0, x + l.x, y + l.y, l.x, l.y, l.tw, l.th);
						if (status)
							return status;
					}
					continue;
				}
				const int half_w = plane ? q->half_w : 0, half_h = plane ? q->half_h : 0;
				const int w = larger(smaller(b.w, 16) >> half_w, 1), h = larger(smaller(b.h, 16) >> half_h, 1);
				const int tw = b.lossless ? 0 : plane ? smaller(larger(lw - half_w, 0), 3) : b.tw;
				const int th = b.lossless ? 0 : plane ? smaller(larger(lh - half_h, 0), 3) : b.th;
				for (int i = down >> half_h; i < (down >> half_h) + h; i += 1 << th)
					for (int j = across >> half_w; j < (across >> half_w) + w; j += 1 << tw) {
						status = NAME(decode_transform)(d, t, &b, plane, (x >> half_w) + j, (y >> half_h) + i, j, i, tw, th);
						if (status)
							return status;
					}
			}
	if (b.copied && b.skipped)
		clear_edges(d, &b);
	finish_block(d, t, &b);
	return 0;
}

/* A square in the order of its quarters, their quarters, and so on. `at` counts
 * pieces of 8x8 pixels, so each two of its bits are the place in one of these
 * levels. */
static int
NAME(decode_square)(Decoder *d, Tile *t, int left, int top)
{
	const int largest = d->shift - 1;
	int size = largest;
	for (int at = 0; at < 1 << 2 * largest;) {
		int x = left, y = top;
		for (int i = 0; i < largest; i++) {
			x += (at >> 2 * i & 1) << (i + 1);
			y += (at >> (2 * i + 1) & 1) << (i + 1);
		}
		if (x < d->columns[0] && y < d->rows[0]) {
			const int kind = read_partition(d, t, x, y, size);
			if (kind == QUARTERS && size) {
				size--;
				continue;
			}
			/* Tall blocks have no chroma of a possible size if only its width is halved. */
			if ((kind == COLUMNS || kind == COLUMNS_A || kind == COLUMNS_B || kind == COLUMNS_4) && d->sequence->half_w > d->sequence->half_h)
				return 422;
			for (int i = 0; i < divisions[kind].count; i++) {
				const uint8_t *const part = divisions[kind].parts[i];
				const int part_x = x + (part[0] << size >> 1), part_y = y + (part[1] << size >> 1);
				if (part_x >= d->columns[0] || part_y >= d->rows[0])
					continue;
				const int status = NAME(decode_block)(d, t, part_x, part_y, size + 1 - part[2], size + 1 - part[3]);
				if (status)
					return status;
			}
		}
		at += 1 << 2 * size;
		size = smaller(largest, __builtin_ctz(at) >> 1);
	}
	return 0;
}
