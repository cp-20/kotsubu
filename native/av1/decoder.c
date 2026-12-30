/* Decodes one row of squares after the other, with all filters. A picture
 * never has to be in memory completely, except if it refers to itself. */
#include <stdlib.h>
#include <string.h>
#include "angles.h"
#include "coefficients.h"
#include "details.h"
#include "lanes.h"
#include "modes.h"
#include "motion.h"
#include "tables.h"
#include "transforms.h"
#include "later-masks.h"
#include "movie.h"

enum {
	/* Filters change up to 6 rows above an edge, and read some more. The rows
	 * that are ready end 8 rows above the last one that was decoded. */
	KEPT = 16,
	/* Pixels on both sides of a row, for blocks and vectors beyond the edge */
	BEFORE = 32, BEHIND = 80,
	/* Units above the current ones whose vectors are used */
	MOTIONS = 5,
};


/* The blocks of each kind of a division: their place in quarters of the square,
 * and how many times the width and the height are halved */
static const struct {
	uint8_t count, parts[4][4];
} divisions[10] = {
	{ 1, { { 0, 0, 0, 0 } } },
	{ 2, { { 0, 0, 0, 1 }, { 0, 2, 0, 1 } } },
	{ 2, { { 0, 0, 1, 0 }, { 2, 0, 1, 0 } } },
	{ 4, { { 0, 0, 1, 1 }, { 2, 0, 1, 1 }, { 0, 2, 1, 1 }, { 2, 2, 1, 1 } } },
	{ 3, { { 0, 0, 1, 1 }, { 2, 0, 1, 1 }, { 0, 2, 0, 1 } } },
	{ 3, { { 0, 0, 0, 1 }, { 0, 2, 1, 1 }, { 2, 2, 1, 1 } } },
	{ 3, { { 0, 0, 1, 1 }, { 0, 2, 1, 1 }, { 2, 0, 1, 0 } } },
	{ 3, { { 0, 0, 1, 0 }, { 2, 0, 1, 1 }, { 2, 2, 1, 1 } } },
	{ 4, { { 0, 0, 0, 2 }, { 0, 1, 0, 2 }, { 0, 2, 0, 2 }, { 0, 3, 0, 2 } } },
	{ 4, { { 0, 0, 2, 0 }, { 1, 0, 2, 0 }, { 2, 0, 2, 0 }, { 3, 0, 2, 0 } } }
};

/* Where a block is, and what is around it. The chroma of blocks with 4 pixels
 * belongs to the last one of them, but it also has the place of the others. */
static void
place_block(const Decoder *d, const Tile *t, Block *b, int x, int y, int lw, int lh)
{
	const Sequence *const q = d->sequence;
	b->x = x;
	b->y = y;
	b->lw = lw;
	b->lh = lh;
	b->w = 1 << lw;
	b->h = 1 << lh;
	b->above = y > t->top;
	b->left = x > t->left;
	const int shared_w = q->half_w && !lw, shared_h = q->half_h && !lh;
	b->chroma = q->planes > 1 && !(shared_w && !(x & 1)) && !(shared_h && !(y & 1));
	b->chroma_above = y - shared_h > t->top;
	b->chroma_left = x - shared_w > t->left;
}

/* A block without coefficients */
static void
clear_levels(Decoder *d, const Block *b)
{
	for (int plane = 0; plane < (b->chroma ? 3 : 1); plane++) {
		const int half_w = plane ? d->sequence->half_w : 0, half_h = plane ? d->sequence->half_h : 0;
		memset(d->above_levels[plane] + (b->x >> half_w), 0, larger(b->w >> half_w, 1));
		memset(d->left_levels[plane] + ((b->y & (SQUARE - 1)) >> half_h), 0, larger(b->h >> half_h, 1));
	}
}


/* Later blocks can use the pixels of this transform, and the filters have to
 * know its size. */
static void
finish_transform(Decoder *d, int plane, int x, int y, int tw, int th)
{
	const int half_w = plane ? d->sequence->half_w : 0, half_h = plane ? d->sequence->half_h : 0;
	const int row = y - (d->top >> half_h), column = x & ((d->square >> half_w) - 1);
	const vec w = first_bytes(1 << tw), h = first_bytes(1 << th), one = SPLAT8(1);
	put_bytes(d->finished[plane] + 1 + column, wasm_i8x16_splat(row + (1 << th) + 1), w);
	if (plane == 2)
		return;
	uint8_t *const above = d->heights[plane] + x, *const left = d->widths[plane] + row;
	const vec height = wasm_i8x16_splat(smaller(th, 2)), width = wasm_i8x16_splat(smaller(tw, 2));
	put_bytes(d->edge_rows[plane] + row * d->edge_stride + x, wasm_i8x16_add(wasm_i8x16_min(wasm_v128_load(above), height), one), w);
	put_bytes(d->edge_columns[plane] + x * SQUARE + row, wasm_i8x16_add(wasm_i8x16_min(wasm_v128_load(left), width), one), h);
	put_bytes(above, height, w);
	put_bytes(left, width, h);
}

/* A block without coefficients that refers to another frame has no edges inside. */
static void
clear_edges(Decoder *d, const Block *b)
{
	if (!b->lossless && b->w <= 8 && b->h <= 8)
		return;
	for (int chroma = 0; chroma < 1 + b->chroma; chroma++) {
		const int half_w = chroma & d->sequence->half_w, half_h = chroma & d->sequence->half_h;
		const int x = b->x >> half_w, y = (b->y - d->top) >> half_h, w = larger(b->w >> half_w, 1), h = larger(b->h >> half_h, 1);
		for (int i = 1; i < h; i++)
			memset(d->edge_rows[chroma] + (y + i) * d->edge_stride + x, 0, w);
		for (int i = 1; i < w; i++)
			memset(d->edge_columns[chroma] + (x + i) * SQUARE + y, 0, h);
	}
}

/* Section 7.14.5: the filter for edges, for blocks that are predicted from
 * their neighbours (reference 0) or from another frame */
static int
edge_level(const Frame *f, int which, int segment, int change, int reference, int moves)
{
	int level = limit(f->levels[which] + change, 0, 63);
	if (f->carried.features[segment] >> (SEGMENT_LEVEL + which) & 1)
		level = limit(level + f->carried.values[segment][SEGMENT_LEVEL + which], 0, 63);
	if (f->level_deltas)
		level = limit(level + (f->carried.reference_deltas[reference] + (reference ? f->carried.mode_deltas[moves] : 0)) * (1 << (level >> 5)), 0, 63);
	return level;
}

/* What filters have to know about a block, and the next blocks */
static void
finish_block(Decoder *d, const Tile *t, const Block *b)
{
	const Frame *const f = d->frame;
	const int row = b->y - d->top;
	const int reference = b->references[0], moves = !(b->flags & IS_GLOBAL);
	for (int which = 0; which < 4; which++) {
		if (!d->levels[which] || (which > 1 && !b->chroma))
			continue;
		const int half_w = which > 1 ? d->sequence->half_w : 0, half_h = which > 1 ? d->sequence->half_h : 0;
		const int level = edge_level(f, which, b->segment, t->levels_change[f->delta_levels ? which : 0], reference, moves);
		for (int i = 0; i < larger(b->h >> half_h, 1); i++)
			memset(d->levels[which] + ((row >> half_h) + i) * d->edge_stride + (b->x >> half_w), level, larger(b->w >> half_w, 1));
	}
	if (!b->skipped)
		for (int i = 0; i < b->h; i += 2)
			memset(d->busy + ((row + i) >> 1) * d->busy_stride + (b->x >> 1), 1, larger(b->w >> 1, 1));
	write_sides(d, b);
	if (d->motions)
		write_motion(d, b);
}

#define Sample uint8_t
#define NAME(x) x##_8
#include "predict.h"
#include "blocks.h"
#include "deblock.h"
#include "cdef.h"
#include "restore.h"
#include "widen.h"
#include "grain.h"
#undef Sample
#undef NAME
#define Sample uint16_t
#define NAME(x) x##_16
#include "predict.h"
#include "blocks.h"
#include "deblock.h"
#include "cdef.h"
#include "restore.h"
#include "widen.h"
#include "grain.h"
#undef Sample
#undef NAME

/* The first units: headers and the places of all tiles. Later frames are
 * something for other decoders. `own` is whether the tiles have a unit of their own. */
int
read_tiles(Decoder *d, const uint8_t *data, uint32_t size, int own, int *next)
{
	const Frame *const f = d->frame;
	const int count = f->tile_columns * f->tile_rows;
	/* In front of the first tile */
	int bits_before = 0, first = 0, last = count - 1;
	if (count > 1 && size && data[0] >> 7) {
		/* The numbers of the first and the last tile in up to 12 bits each. Behind a header are always all tiles. */
		if (size < 4 || !own)
			return 422;
		const uint32_t bits = (uint32_t) data[0] << 24 | data[1] << 16 | data[2] << 8 | data[3], mask = (1 << f->tile_bits) - 1;
		first = bits >> (31 - f->tile_bits) & mask;
		last = bits >> (31 - 2 * f->tile_bits) & mask;
		bits_before = 1 + 2 * f->tile_bits;
	} else if (count > 1) {
		bits_before = 1;
	}
	/* The rest of the last byte is 0. */
	if (bits_before & 7 && size && data[bits_before >> 3] & 0xff >> (bits_before & 7))
		return 422;
	uint32_t at = (bits_before + 7) >> 3;
	if (first != *next || last < first || last >= count)
		return 422;
	for (int i = first; i <= last; i++) {
		uint32_t length = size - at;
		if (at >= size)
			return 422;
		if (i < last) {
			if (length < (uint32_t) f->tile_size_bytes)
				return 422;
			length = 0;
			for (int j = 0; j < f->tile_size_bytes; j++)
				length |= (uint32_t) data[at + j] << 8 * j;
			at += f->tile_size_bytes;
			if (length >= size - at)
				return 422;
			length++;
		}
		d->parts[i].at = data + at - d->data;
		d->parts[i].size = length;
		at += length;
	}
	*next = last + 1;
	return 0;
}

int
is_chosen(const Sequence *q, const Unit *u, int point)
{
	const int layers = q->point_layers[point < q->points ? point : 0];
	return !layers || !u->has_layer || layers >> u->time_layer & layers >> (u->space_layer + 8) & 1;
}

/* A header, and the tiles after it in the same unit */
static int
start_frame(Decoder *d, const Unit *u, int *next)
{
	uint32_t end;
	d->stream.time_layer = u->time_layer;
	d->stream.space_layer = u->space_layer;
	const int status = read_frame_header(&d->header, &d->stream, u->data, u->size, &end);
	if (status)
		return status;
	if (d->header.existing >= 0 || !d->header.intra || !d->header.shown)
		return 415;
	d->parts = calloc(d->header.tile_columns * d->header.tile_rows, sizeof(Part));
	if (!d->parts)
		return 413;
	if (u->type == FRAME_HEADER)
		return is_end(u->data, u->size, end) ? 0 : 422;
	/* The rest of the last byte is 0. */
	const uint32_t from = (end + 7) >> 3;
	if (end & 7 && u->data[end >> 3] & 0xff >> (end & 7))
		return 422;
	return read_tiles(d, u->data + from, u->size - from, 0, next);
}

static int
read_headers(Decoder *d, uint32_t size)
{
	int known = 0, started = 0, complete = 0, next = 0;
	for (uint32_t at = 0; at < size;) {
		/* Zeros after a frame are no units. */
		if (complete && !d->data[at]) {
			at++;
			continue;
		}
		Unit u;
		int status = 0;
		at = next_unit(d->data, size, at, &u);
		if (!at)
			return 422;
		if (u.type == SEQUENCE) {
			if (started)
				return complete ? 415 : 422;
			status = read_sequence(&d->stream.sequence, u.data, u.size);
			known = 1;
		} else if (u.type == FRAME || u.type == FRAME_HEADER) {
			if (!known || started)
				return complete ? 415 : 422;
			if (!is_chosen(d->sequence, &u, 0))
				continue;
			status = start_frame(d, &u, &next);
			started = 1;
		} else if (u.type == TILES) {
			if (!started || complete)
				return 422;
			status = read_tiles(d, u.data, u.size, 1, &next);
		} else if (u.type == TILE_LIST) {
			return 415;
		}
		if (status)
			return status;
		complete = started && next == d->header.tile_columns * d->header.tile_rows;
	}
	return complete ? 0 : 422;
}

/* All arrays. Their sizes follow from the width, except for pictures that
 * refer to themselves. */
int
allocate(Decoder *d)
{
	const Sequence *const q = d->sequence;
	const Frame *const f = d->frame;
	const int bytes = q->bits > 8 ? 2 : 1, side = d->square * 4, all_w = (d->columns[0] + d->square - 1) & -d->square;
	const int filter = !d->rough && !d->whole && (f->levels[0] || f->levels[1]), wide = f->denominator > 8;
	d->tiles = calloc(f->tile_columns, sizeof(Tile));
	d->above = calloc(all_w, 4);
	d->above_smooth = calloc(all_w, 1);
	if (!prepare_steps(d))
		return 0;
	/* Those of movies belong to the frame. */
	if (!d->now && f->segments)
		d->segments = calloc(d->columns[0] * d->rows[0], 1);
	d->edge_stride = all_w;
	d->busy_stride = all_w >> 1;
	const int pieces = (d->columns[0] + 15) >> 4;
	d->memory.busy = calloc(d->square / 2 + 1, d->busy_stride);
	d->memory.strengths = calloc((d->square >> 4) + 1, pieces);
	if (!d->tiles || !d->above || !d->above_smooth || !d->memory.busy || !d->memory.strengths || (f->segments && !d->segments))
		return 0;
	if (f->copies || !f->intra) {
		d->motion_stride = all_w;
		d->memory.motions = calloc((d->square + MOTIONS) * all_w, sizeof(Motion));
		if (!d->memory.motions)
			return 0;
		d->motions = d->memory.motions + MOTIONS * all_w;
	}
	d->busy = d->memory.busy + d->busy_stride;
	d->strengths = d->memory.strengths + pieces;
	/* The filter of edges can change with each block, or not at all. */
	int varies = f->delta_level || (!f->intra && f->level_deltas);
	for (int i = 0; i < SEGMENTS; i++)
		varies |= f->carried.features[i] >> SEGMENT_LEVEL & 15;
	for (int i = 0; i < 4; i++) {
		d->level[i] = edge_level(f, i, 0, 0, 0, 0);
		if (!varies)
			continue;
		d->memory.levels[i] = calloc(d->square + 1, d->edge_stride);
		if (!d->memory.levels[i])
			return 0;
		d->levels[i] = d->memory.levels[i] + d->edge_stride;
	}
	for (int i = 0; i < 64; i++) {
		const int inner = larger(f->sharpness ? smaller(i >> (f->sharpness > 4 ? 2 : 1), 9 - f->sharpness) : i, 1);
		d->limits[i][0] = inner;
		d->limits[i][1] = 2 * (i + 2) + inner;
		d->limits[i][2] = i >> 4;
	}
	/* finish_transform() reaches up to 15 bytes too far. */
	for (int chroma = 0; chroma < (q->planes > 1 ? 2 : 1); chroma++) {
		d->edge_rows[chroma] = malloc(d->square * d->edge_stride + 16);
		d->edge_columns[chroma] = malloc(d->edge_stride * SQUARE + 16);
		d->heights[chroma] = malloc(d->edge_stride + 16);
		if (!d->edge_rows[chroma] || !d->edge_columns[chroma] || !d->heights[chroma])
			return 0;
		memset(d->heights[chroma], -1, d->edge_stride + 16);
	}
	int fine = 1;
	for (int plane = 0; plane < q->planes; plane++) {
		const int half_w = plane ? q->half_w : 0, half_h = plane ? q->half_h : 0;
		const int rows = (KEPT + (d->whole ? d->rows[0] * 4 + side : side)) >> half_h;
		d->stride[plane] = (BEFORE + (all_w * 4 >> half_w) + BEHIND) * bytes;
		d->memory.pixels[plane] = calloc(rows, d->stride[plane]);
		if (!d->memory.pixels[plane])
			return 0;
		d->pixels[plane] = d->memory.pixels[plane] + (KEPT >> half_h) * d->stride[plane] + BEFORE * bytes;
		d->above_levels[plane] = calloc(all_w + 16, 1);
		d->above_colors[plane] = calloc(all_w, 16);
		fine = d->above_levels[plane] && d->above_colors[plane] && fine;
		if (filter)
			fine = (d->plain[plane] = calloc(2, d->stride[plane])) && fine;
		if (f->cdef == 2 && !d->rough)
			fine = (d->cleaned[plane] = calloc((side + 8) >> half_h, d->stride[plane])) && fine;
		const int out_w = (f->w + half_w) >> half_w;
		d->wide_stride[plane] = wide ? (BEFORE + out_w + BEHIND) * bytes : d->stride[plane];
		if (wide)
			fine = (d->widened[plane] = calloc(((side + 8) >> half_h) + 4, d->wide_stride[plane])) && fine;
		if (f->grain.on)
			fine = (d->noisy[plane] = calloc((side + 8) >> half_h, d->wide_stride[plane])) && fine;
		if (f->restoration[plane]) {
			d->parts_in_row[plane] = larger((out_w + (1 << f->unit_shift[plane] >> 1)) >> f->unit_shift[plane], 1);
			d->restoration[plane] = calloc(d->parts_in_row[plane], sizeof(Restoration));
			d->restored[plane] = calloc((side + 8) >> half_h, d->wide_stride[plane]);
			if (!d->boxes)
				d->boxes = calloc(2, sizeof(*d->boxes));
			fine = d->restoration[plane] && d->restored[plane] && d->boxes && fine;
		}
	}
	if (f->grain.on) {
		d->noise = calloc(1, sizeof(Noise));
		d->noise_row = calloc(f->w + 34, 2 * sizeof(int16_t));
		if (!d->noise || !d->noise_row)
			return 0;
		prepare_noise(d->noise, &f->grain, q);
	}
	return fine;
}

void
free_arrays(Decoder *d)
{
	free(d->parts);
	free(d->tiles);
	free(d->above);
	free(d->above_smooth);
	if (!d->now)
		free(d->segments);
	free(d->boxes);
	free(d->memory.busy);
	free(d->memory.motions);
	free(d->memory.strengths);
	for (int i = 0; i < 4; i++)
		free(d->memory.levels[i]);
	for (int i = 0; i < 2; i++) {
		free(d->edge_rows[i]);
		free(d->edge_columns[i]);
		free(d->heights[i]);
	}
	for (int plane = 0; plane < 3; plane++) {
		free(d->memory.pixels[plane]);
		free(d->above_levels[plane]);
		free(d->all_weights[plane]);
		free(d->above_colors[plane]);
		free(d->plain[plane]);
		free(d->cleaned[plane]);
		free(d->widened[plane]);
		free(d->restoration[plane]);
		free(d->restored[plane]);
		free(d->noisy[plane]);
	}
	free(d->noise);
	free(d->noise_row);
}

void
decoder_close(Decoder *d)
{
	free_arrays(d);
	free(d);
}

/* Everything that follows from the headers */
void
use_headers(Decoder *d, int rough)
{
	const Sequence *const q = d->sequence;
	d->shift = q->big_squares ? 5 : 4;
	d->square = 1 << d->shift;
	d->columns[0] = d->header.columns;
	d->rows[0] = d->header.rows;
	d->columns[1] = d->header.columns >> q->half_w;
	d->rows[1] = d->header.rows >> q->half_h;
	d->whole = d->header.copies;
	/* Lines and letters show the difference. */
	d->rough = rough && !d->header.screen_tools;
	d->shown = (Shown) { .w = d->header.w, .h = d->header.h, .bits = q->bits,
		.planes = q->planes, .half_w = q->half_w, .half_h = q->half_h,
		.primaries = q->primaries, .transfer = q->transfer, .matrix = q->matrix, .full_range = q->full_range,
		.drawing = d->header.screen_tools };
}

int
decoder_open(Decoder **out, const uint8_t *data, uint32_t size, int rough)
{
	Decoder *const d = calloc(1, sizeof(Decoder));
	if (!d)
		return 413;
	d->sequence = &d->stream.sequence;
	d->frame = &d->header;
	d->data = data;
	int status = size <= INT32_MAX / 8 ? read_headers(d, size) : 413;
	if (!status) {
		use_headers(d, rough);
		status = allocate(d) ? 0 : 413;
	}
	if (status) {
		decoder_close(d);
		return status;
	}
	*out = d;
	return 0;
}

const Shown *
decoder_shown(const Decoder *d)
{
	return &d->shown;
}

/* The first odds of all symbols, for a structure of tables with this size */
static void
set_odds(uint16_t *to, size_t size, const uint16_t *numbers, const OddsShape *shapes)
{
	const uint16_t *const end = to + size / sizeof(*to);
	for (; to < end; shapes++)
		for (int table = 0; table < shapes->tables; table++)
			for (int i = 0; i < shapes->places; i++)
				*to++ = i < shapes->numbers ? *numbers++ : 0;
}

/* The first odds of a frame that doesn't take over those of another one */
static void
set_first_odds(const Frame *f, struct LevelOdds *levels, struct ModeOdds *modes)
{
	set_odds((uint16_t *) levels, sizeof(*levels), level_numbers[(f->step > 20) + (f->step > 60) + (f->step > 120)], level_shapes);
	set_odds((uint16_t *) modes, sizeof(*modes), mode_numbers, mode_shapes);
}

/* Section 5.11.2: a new tile in one of the columns */
static void
start_tile(Decoder *d, int column)
{
	const Frame *const f = d->frame;
	const Part *const part = d->parts + d->tile_row * f->tile_columns + column;
	Tile *const t = d->tiles + column;
	t->left = f->column_starts[column];
	t->right = f->column_starts[column + 1];
	t->top = f->row_starts[d->tile_row];
	t->bottom = f->row_starts[d->tile_row + 1];
	t->step = f->step;
	memset(t->levels_change, 0, sizeof(t->levels_change));
	for (int plane = 0; plane < 3; plane++) {
		t->guided[plane][0] = -32;
		t->guided[plane][1] = 31;
		for (int i = 0; i < 2; i++) {
			t->wiener[plane][i][0] = 3;
			t->wiener[plane][i][1] = -7;
			t->wiener[plane][i][2] = 15;
		}
	}
	if (d->odds)
		t->odds = *d->odds;
	else
		set_first_odds(f, &t->levels, &t->modes);
	t->symbols.data = d->data + part->at;
	t->symbols.size = part->size;
	if (part->size < 8) {
		memset(t->few, 0, 8);
		memcpy(t->few, d->data + part->at, part->size);
		t->symbols.data = t->few;
		t->symbols.size = 8;
	}
	start_symbols(&t->symbols, !f->fixed_odds);
	/* Nothing is known above the tile. */
	const int w = ((t->right + d->square - 1) & -d->square) - t->left;
	memset(d->above + t->left, 0, w * 4);
	memset(d->above_smooth + t->left, 0, w);
	for (int plane = 0; plane < d->sequence->planes; plane++) {
		const int half_w = plane ? d->sequence->half_w : 0;
		memset(d->above_levels[plane] + (t->left >> half_w), 0, w >> half_w);
	}
}

/* Section 5.11.3: rows of a column that later blocks can use, one more than
 * there are because the first one is above the square */
static void
start_square(Decoder *d, const Tile *t, int x)
{
	for (int plane = 0; plane < d->sequence->planes; plane++) {
		const int half_w = plane ? d->sequence->half_w : 0, half_h = plane ? d->sequence->half_h : 0;
		const int w = d->square >> half_w, known = smaller((t->right - x) >> half_w, w + 1);
		memset(d->finished[plane] + 1, 1, known);
		memset(d->finished[plane] + 1 + known, 0, w + 1 - known);
		d->finished[plane][0] = smaller((t->bottom - d->top) >> half_h, d->square >> half_h) + 1;
	}
	d->deltas_read = d->frame->delta_step;
}

/* One row of squares of a tile */
static int
decode_row(Decoder *d, Tile *t)
{
	memset(d->left, 0, sizeof(d->left));
	memset(d->left_smooth, 0, sizeof(d->left_smooth));
	memset(d->left_levels, 0, sizeof(d->left_levels));
	/* The steps belong to the last block of another tile. */
	d->current_step = -1;
	for (int x = t->left; x < t->right; x += d->square) {
		start_square(d, t, x);
		read_restorations(d, t, x, d->top);
		const int status = d->sequence->bits > 8 ? decode_square_16(d, t, x, d->top) : decode_square_8(d, t, x, d->top);
		if (status)
			return status;
	}
	return 0;
}


/* The numbers for filters move up by one row of squares. */
static void
start_filters(Decoder *d)
{
	const int pieces = (d->columns[0] + 15) >> 4, rows = d->square >> 4;
	memcpy(d->strengths - pieces, d->strengths + (rows - 1) * pieces, pieces);
	memset(d->strengths, -1, rows * pieces);
	memcpy(d->busy - d->busy_stride, d->busy + (d->square / 2 - 1) * d->busy_stride, d->busy_stride);
	memset(d->busy, 0, d->square / 2 * d->busy_stride);
	for (int chroma = 0; chroma < (d->sequence->planes > 1 ? 2 : 1); chroma++) {
		memset(d->edge_rows[chroma], 0, d->square * d->edge_stride);
		memset(d->edge_columns[chroma], 0, d->edge_stride * SQUARE);
	}
	memset(d->widths, -1, sizeof(d->widths));
	for (int i = 0; i < 4; i++)
		if (d->levels[i]) {
			const int rows = d->square >> (i > 1 ? d->sequence->half_h : 0);
			memcpy(d->levels[i] - d->edge_stride, d->levels[i] + (rows - 1) * d->edge_stride, d->edge_stride);
		}
}

/* All filters for the rows that don't change any more */
static void
filter_rows(Decoder *d)
{
	const Sequence *const q = d->sequence;
	const Frame *const f = d->frame;
	const int large = q->bits > 8, bytes = 1 + large;
	const int from = d->top ? d->top - 2 : 0, to = d->top + d->square >= d->rows[0] ? d->rows[0] : d->top + d->square - 2;
	const int wide = f->denominator > 8, clean = f->cdef == 2 && !d->rough;
	if (!d->rough && !d->whole && (f->levels[0] || f->levels[1]))
		for (int plane = 0; plane < q->planes; plane++)
			if (!plane || f->levels[plane + 1])
				(large ? deblock_plane_16 : deblock_plane_8)(d, plane);
	if (clean)
		(large ? clean_rows_16 : clean_rows_8)(d, d->cleaned, from, to);
	d->shown.first = from * 4;
	d->shown.end = smaller(to * 4, f->h);
	for (int plane = 0; plane < q->planes; plane++) {
		const int half_h = plane ? q->half_h : 0, stride = d->stride[plane], wide_stride = d->wide_stride[plane];
		const int first = from * 4 >> half_h, last = (d->shown.end + half_h) >> half_h;
		/* A row of the plane before the filter against ringing */
		const uint8_t *const rows = d->pixels[plane] - (d->top * 4 >> half_h) * stride;
		const uint8_t *now = clean ? d->cleaned[plane] : rows + first * stride;
		if (wide) {
			(large ? widen_rows_16 : widen_rows_8)(d, plane, d->widened[plane] + BEFORE * bytes, now, last - first);
			now = d->widened[plane] + BEFORE * bytes;
		}
		d->shown.rows[plane] = now;
		d->shown.stride[plane] = wide_stride;
		if (!f->restoration[plane] || d->rough)
			continue;
		/* Pieces of 64 rows of luma, which start 8 rows above a multiple of 64 */
		for (int y = first; y < last;) {
			const int end = smaller((((y * (1 << half_h) + 8) / 64 + 1) * 64 - 8) >> half_h, last), all = (f->h + half_h) >> half_h;
			const uint8_t *const here = now + (y - first) * wide_stride, *around[4];
			for (int i = 0; i < 4; i++) {
				const int row = i < 2 ? y - 2 + i : smaller(end + i - 2, all - 1);
				if (i < 2 ? !y : row < end) {
					around[i] = i < 2 ? here : here + (end - 1 - y) * wide_stride;
				} else if (wide) {
					uint8_t *const border = d->widened[plane] + (((d->square * 4 + 8) >> half_h) + i) * wide_stride + BEFORE * bytes;
					(large ? widen_rows_16 : widen_rows_8)(d, plane, border, rows + row * stride, 1);
					around[i] = border;
				} else {
					around[i] = rows + row * stride;
				}
			}
			(large ? restore_stripe_16 : restore_stripe_8)(d, plane, d->restored[plane] + (y - first) * wide_stride, here, around, wide_stride, end - y);
			y = end;
		}
		d->shown.rows[plane] = d->restored[plane];
	}
}

void
add_noise(Decoder *d)
{
	/* The one of chroma depends on luma without it. */
	for (int plane = d->sequence->planes - 1; plane >= 0; plane--)
		if (d->noise->used[plane]) {
			(d->sequence->bits > 8 ? add_grain_16 : add_grain_8)(d, plane);
			d->shown.rows[plane] = d->noisy[plane];
		}
}

/* Predictions use the pixels before all filters. The last row of the squares
 * above is only needed while the current ones are decoded. */
static void
exchange_rows(Decoder *d, int plane, int back)
{
	const int bytes = d->sequence->bits > 8 ? 2 : 1, stride = d->stride[plane];
	uint8_t *const above = d->pixels[plane] - stride - BEFORE * bytes, *const plain = d->plain[plane], *const filtered = plain + stride;
	const int rows = d->square * 4 >> (plane ? d->sequence->half_h : 0);
	if (!back && d->top) {
		memcpy(filtered, above, stride);
		memcpy(above, plain, stride);
	} else if (back) {
		if (d->top)
			memcpy(above, filtered, stride);
		memcpy(plain, above + rows * stride, stride);
	}
}

/* The counters start again in each frame. */
static void
clear_counters(uint16_t *at, size_t size, const OddsShape *shapes)
{
	const uint16_t *const end = at + size / sizeof(*at);
	for (; at < end; at += shapes->tables * shapes->places, shapes++)
		for (int i = 1; i <= shapes->tables; i++)
			at[i * shapes->places - 1] = 0;
}

static void
keep_odds(Odds *to, const Tile *t)
{
	*to = t->odds;
	clear_counters((uint16_t *) &to->levels, sizeof(to->levels), level_shapes);
	clear_counters((uint16_t *) &to->modes, sizeof(to->modes), mode_shapes);
	clear_counters((uint16_t *) &to->later, sizeof(to->later), later_shapes);
}

void
start_odds(const Frame *f, Odds *odds)
{
	set_first_odds(f, &odds->levels, &odds->modes);
	set_odds((uint16_t *) &odds->later, sizeof(odds->later), later_numbers, later_shapes);
}

/* Section 7.19: vectors to earlier frames, from the current row of squares */
static void
keep_traces(Decoder *d)
{
	const Frame *const f = d->frame;
	enum { MOST = (1 << 12) - 1 };
	for (int y = 1; y < smaller(d->square, d->rows[0] - d->top); y += 2)
		for (int x = 1; x < d->columns[0]; x += 2) {
			const Motion *const m = d->motions + y * d->motion_stride + x;
			Trace *const to = d->now->traces + ((d->top + y) >> 1) * (d->columns[0] >> 1) + (x >> 1);
			for (int i = 0; i < 2; i++) {
				const int reference = m->references[i];
				const Vector v = m->vectors[i];
				if (reference > 0 && time_between(d->sequence, f->orders[reference], f->order) < 0 && abs(v.x) <= MOST && abs(v.y) <= MOST)
					*to = (Trace) { v, reference };
			}
		}
}

int
decoder_next(Decoder *d)
{
	const Frame *const f = d->frame;
	if (d->next) {
		/* The last rows stay above the next ones. */
		for (int plane = 0; plane < d->sequence->planes; plane++) {
			const int half_h = plane ? d->sequence->half_h : 0, stride = d->stride[plane], before = BEFORE * (d->sequence->bits > 8 ? 2 : 1);
			const int rows = d->square * 4 >> half_h, kept = KEPT >> half_h;
			if (d->whole)
				d->pixels[plane] += rows * stride;
			else
				memcpy(d->pixels[plane] - kept * stride - before, d->pixels[plane] + (rows - kept) * stride - before, kept * stride);
		}
		if (d->motions)
			memcpy(d->memory.motions, d->motions + (d->square - MOTIONS) * d->motion_stride, MOTIONS * d->motion_stride * sizeof(Motion));
		d->top += d->square;
		if (d->top >= f->row_starts[d->tile_row + 1])
			d->tile_row++;
	}
	d->next = 1;
	start_filters(d);
	for (int plane = 0; plane < d->sequence->planes; plane++)
		if (d->plain[plane])
			exchange_rows(d, plane, 0);
	for (int i = 0; i < f->tile_columns; i++) {
		Tile *const t = d->tiles + i;
		if (d->top == f->row_starts[d->tile_row])
			start_tile(d, i);
		const int status = decode_row(d, t);
		if (status)
			return status;
		const Part *const part = d->parts + d->tile_row * f->tile_columns + i;
		if (d->top + d->square >= t->bottom && !is_end(d->data + part->at, part->size, end_of_symbols(&t->symbols) - 1))
			return 422;
		if (d->top + d->square >= t->bottom && d->tile_row * f->tile_columns + i == f->context_tile && !f->keep_odds && d->now)
			keep_odds(&d->now->odds, t);
	}
	if (!f->intra)
		keep_traces(d);
	for (int plane = 0; plane < d->sequence->planes; plane++)
		if (d->plain[plane])
			exchange_rows(d, plane, 1);
	filter_rows(d);
	if (d->noise)
		add_noise(d);
	return 0;
}
