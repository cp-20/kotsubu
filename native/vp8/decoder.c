#include "decoder.h"
#include <stdlib.h>
#include <string.h>
#include "../bytes.h"
#include "draw.h"
#include "smooth.h"
#include "tables.h"
#include "tokens.h"

/* Kinds of squares, in the order of the tables: those of a macroblock whose first
 * levels are in a square of their own, that square, colors, and all others */
enum { WITHOUT_FIRST, SECOND, COLOR, COMPLETE, KINDS };

/* The squares of a macroblock: brightness, both colors, and the one for all first
 * levels. For a row or column of them, it only matters whether they are empty. */
enum { FIRST_U = 16, FIRST_V = 20, FIRST_LEVELS = 24, SQUARES = 25, SIDE_SQUARES = 9 };

/* What the next macroblock below has to know */
typedef struct {
	uint8_t y[16], u[8], v[8];   /* the last row, before the edges are smoothed */
	uint8_t modes[4];
	uint8_t full[SIDE_SQUARES];
	uint8_t smoothing;           /* 8 for smooth edges inside, 4 for small squares, and the segment */
} Column;

typedef struct {
	int segment, skipped;
	int brightness, color;       /* predictions */
	uint8_t small[16];
} Modes;

typedef struct {
	int across, down;            /* macroblocks */
	/* ---- The header ---- */
	int has_map, has_skips, skip_chance;
	uint8_t segment_chances[3];
	int simple, smooth;
	uint16_t steps[4][KINDS][2]; /* for each segment: the first level, and the others */
	Smoothing smoothing[4][2];   /* for each segment: large predictions, and small ones */
	Chances chances[KINDS][8];
	Bools modes, parts[8];
	int last_part;
	/* ---- Macroblocks ---- */
	Column *columns;
	uint8_t left_modes[4], left_full[SIDE_SQUARES];
	Canvas canvas;
	int16_t levels[SQUARES][16];
	/* ---- Finished rows ---- */
	uint8_t *y, *u, *v;
	int stride, room, first, kept;
} Decoder;

/* ---- The header ---- */

static int
limited(int v, int most)
{
	return v < 0 ? 0 : v > most ? most : v;
}

typedef struct {
	int used, absolute;
	int step[4], level[4];
} Segments;

/* RFC 6386, 9.3 */
static Segments
read_segments(Decoder *d)
{
	Bools *const b = &d->modes;
	Segments s = { .used = next_bits(b, 1) };
	if (!s.used)
		return s;
	d->has_map = next_bits(b, 1);
	if (next_bits(b, 1)) {
		s.absolute = next_bits(b, 1);
		for (int i = 0; i < 4; i++)
			s.step[i] = next_change(b, 7);
		for (int i = 0; i < 4; i++)
			s.level[i] = next_change(b, 6);
	}
	for (int i = 0; i < 3; i++)
		d->segment_chances[i] = d->has_map && next_bits(b, 1) ? next_bits(b, 8) : 255;
	return s;
}

/* 9.6 and 9.3: how much of its edges is smoothed depends on the segment of a
 * macroblock, and on its prediction. */
static void
read_smoothing(Decoder *d, const Segments *s)
{
	Bools *const b = &d->modes;
	d->simple = next_bits(b, 1);
	const int level = next_bits(b, 6), sharpness = next_bits(b, 3);
	d->smooth = level > 0;
	int changes[8] = { 0 };
	if (next_bits(b, 1) && next_bits(b, 1))
		for (int i = 0; i < 8; i++)
			changes[i] = next_change(b, 6);
	for (int i = 0; i < 4; i++) {
		const int base = limited(s->level[i] + (s->used && s->absolute ? 0 : level), 63) + changes[0];
		d->smoothing[i][0] = smoothing_of(limited(base, 63), sharpness);
		d->smoothing[i][1] = smoothing_of(limited(base + changes[4], 63), sharpness);
	}
}

/* 9.6 and 14.1 */
static void
read_steps(Decoder *d, const Segments *s)
{
	Bools *const b = &d->modes;
	const int base = next_bits(b, 7);
	int changes[5];
	for (int i = 0; i < 5; i++)
		changes[i] = next_change(b, 4);
	for (int i = 0; i < 4; i++) {
		const int at = s->step[i] + (s->used && s->absolute ? 0 : base);
		const int others = vp8_ac_steps[limited(at, 127)];
		const int second = vp8_ac_steps[limited(at + changes[2], 127)] * 155 / 100;
		const uint16_t steps[KINDS][2] = {
			[WITHOUT_FIRST] = { 0, others },
			[SECOND] = { 2 * vp8_dc_steps[limited(at + changes[1], 127)], second < 8 ? 8 : second },
			[COLOR] = { vp8_dc_steps[limited(at + changes[3], 117)], vp8_ac_steps[limited(at + changes[4], 127)] },
			[COMPLETE] = { vp8_dc_steps[limited(at + changes[0], 127)], others },
		};
		memcpy(d->steps[i], steps, sizeof(steps));
	}
}

/* 9.5: the levels of the macroblocks in row y are in partition y modulo their
 * number. Returns 0 if there are no sizes, or nothing for the last one. */
static int
open_parts(Decoder *d, const uint8_t *data, size_t size)
{
	d->last_part = (1 << next_bits(&d->modes, 2)) - 1;
	const size_t sizes = 3 * d->last_part;
	if (size <= sizes)
		return 0;
	const uint8_t *at = data + sizes;
	size -= sizes;
	for (int i = 0; i < d->last_part; i++) {
		const uint8_t *const s = data + 3 * i;
		const size_t wanted = s[0] | s[1] << 8 | s[2] << 16, part = wanted < size ? wanted : size;
		start_bools(&d->parts[i], at, part);
		at += part;
		size -= part;
	}
	start_bools(&d->parts[d->last_part], at, size);
	return size > 0;
}

/* 9.1 and 19.2. Returns 0 if something is wrong. */
static int
read_header(Decoder *d, const uint8_t *data, size_t size, int w, int h)
{
	if (size < 10)
		return 0;
	const uint32_t tag = data[0] | data[1] << 8 | data[2] << 16, first = tag >> 5;
	const int key = !(tag & 1), version = tag >> 1 & 7, shown = tag >> 4 & 1;
	if (!key || version > 3 || !shown || data[3] != 0x9d || data[4] != 1 || data[5] != 0x2a ||
		(little16(data + 6) & 0x3fff) != w || (little16(data + 8) & 0x3fff) != h || first > size - 10)
		return 0;
	Bools *const b = &d->modes;
	start_bools(b, data + 10, first);
	/* Two bits don't matter: the space of the colors, and whether samples can leave their range. */
	next_bits(b, 2);
	const Segments segments = read_segments(d);
	read_smoothing(d, &segments);
	if (!open_parts(d, data + 10 + first, size - 10 - first))
		return 0;
	read_steps(d, &segments);
	next_bits(b, 1);
	/* 13.4 and 13.5 */
	uint8_t *const chances = d->chances[0][0][0];
	const uint8_t *const updates = vp8_update_probs[0][0][0], *const usual = vp8_token_probs[0][0][0];
	for (size_t i = 0; i < sizeof(d->chances); i++)
		chances[i] = next_bool(b, updates[i]) ? next_bits(b, 8) : usual[i];
	d->has_skips = next_bits(b, 1);
	d->skip_chance = d->has_skips ? next_bits(b, 8) : 0;
	return 1;
}

/* ---- Modes ---- */

/* 11.2 to 11.4: the prediction of 4 x 4 samples */
static int
next_small_mode(Bools *b, const uint8_t *p)
{
	if (!next_bool(b, p[0]))
		return MEAN;
	if (!next_bool(b, p[1]))
		return SLOPE;
	if (!next_bool(b, p[2]))
		return DOWN;
	if (!next_bool(b, p[3]))
		return !next_bool(b, p[4]) ? ACROSS : !next_bool(b, p[5]) ? RIGHT_DOWN : DOWN_RIGHT;
	return !next_bool(b, p[6]) ? LEFT_DOWN : !next_bool(b, p[7]) ? DOWN_LEFT : !next_bool(b, p[8]) ? ACROSS_DOWN : ACROSS_UP;
}

/* 19.3 */
static void
read_modes(Decoder *d, Column *c, Modes *m)
{
	Bools *const b = &d->modes;
	m->segment = 0;
	if (d->has_map)
		m->segment = next_bool(b, d->segment_chances[0]) ? 2 + next_bool(b, d->segment_chances[2]) : next_bool(b, d->segment_chances[1]);
	m->skipped = d->has_skips && next_bool(b, d->skip_chance);
	if (next_bool(b, 145)) {
		m->brightness = next_bool(b, 156) ? next_bool(b, 128) ? SLOPE : ACROSS : next_bool(b, 163) ? DOWN : MEAN;
		memset(c->modes, m->brightness, 4);
		memset(d->left_modes, m->brightness, 4);
	}
	else {
		m->brightness = SMALL;
		for (int i = 0; i < 16; i++) {
			uint8_t *const above = &c->modes[i % 4], *const left = &d->left_modes[i / 4];
			m->small[i] = *above = *left = next_small_mode(b, vp8_mode_probs[*above][*left]);
		}
	}
	m->color = !next_bool(b, 142) ? MEAN : !next_bool(b, 114) ? DOWN : next_bool(b, 183) ? SLOPE : ACROSS;
}

/* ---- Levels ---- */

/* 13.3. Notes for each square: 0 if it's empty, 1 if it has only its first level, 2
 * if there are others. Returns whether there are any levels. */
static int
read_levels(Decoder *d, Column *c, const Modes *m, Bools *b, uint8_t notes[SQUARES])
{
	uint8_t *const above = c->full, *const left = d->left_full;
	const int large = m->brightness != SMALL;
	int any = 0;
	memset(d->levels, 0, sizeof(d->levels));
	if (large) {
		int16_t first[16] = { 0 };
		const int end = next_square(b, d->chances[SECOND], 0, above[8] + left[8], d->steps[m->segment][SECOND], first);
		above[8] = left[8] = end > 0;
		inverse_second(first, d->levels[0]);
	}
	for (int i = 0; i < FIRST_LEVELS; i++) {
		/* 4 x 4 squares, then 2 x 2 for each color */
		const int color = i >= FIRST_U, x = color ? 4 + (i >= FIRST_V) * 2 + i % 2 : i % 4, y = color ? x - i % 2 + i / 2 % 2 : i / 4;
		const int kind = color ? COLOR : large ? WITHOUT_FIRST : COMPLETE, from = kind == WITHOUT_FIRST;
		const int end = next_square(b, d->chances[kind], from, above[x] + left[y], d->steps[m->segment][kind], d->levels[i]);
		above[x] = left[y] = end > from;
		notes[i] = end > 1 ? 2 : d->levels[i][0] != 0;
		any |= notes[i];
	}
	return any;
}

/* ---- Macroblocks ---- */

static void
add_square(const int16_t *levels, int note, uint8_t *to)
{
	if (note == 2)
		add_block(levels, to);
	else if (note)
		add_constant(levels, to);
}

/* Draw a macroblock on the canvas, where the samples around it already are. */
static void
draw_macroblock(Decoder *d, const Modes *m, int x, int y, const uint8_t notes[SQUARES])
{
	Canvas *const c = &d->canvas;
	if (m->brightness == SMALL)
		/* The four samples to the right of the row above are also those for the squares below. */
		for (int i = 4; i < 16; i += 4)
			memcpy(c->y + PLACE(16, i - 1), c->y + PLACE(16, -1), 4);
	else
		predict_large(c->y + PLACE(0, 0), 16, m->brightness, x > 0, y > 0);
	for (int i = 0; i < 16; i++) {
		uint8_t *const to = c->y + PLACE(i % 4 * 4, i / 4 * 4);
		if (m->brightness == SMALL)
			predict_small(to, m->small[i]);
		add_square(d->levels[i], notes[i], to);
	}
	for (int i = 0; i < 2; i++) {
		uint8_t *const plane = i ? c->v : c->u;
		predict_large(plane + PLACE(0, 0), 8, m->color, x > 0, y > 0);
		for (int k = 0; k < 4; k++)
			add_square(d->levels[FIRST_U + 4 * i + k], notes[FIRST_U + 4 * i + k], plane + PLACE(k % 2 * 4, k / 2 * 4));
	}
}

/* Put the samples around macroblock (x, y) on the canvas (12.2 and 12.3). */
static void
place_edges(Decoder *d, int x, int y)
{
	Canvas *const c = &d->canvas;
	uint8_t *const planes[3] = { c->y, c->u, c->v };
	for (int i = 0; i < 3; i++) {
		uint8_t *const p = planes[i];
		const int size = i ? 8 : 16;
		const uint8_t *const above = !i ? d->columns[x].y : i == 1 ? d->columns[x].u : d->columns[x].v;
		/* Those on the left are 129 outside of the picture, and those above 127. The
		 * corner is one of the latter in the first row. */
		for (int k = -1; k < size; k++)
			p[PLACE(-1, k)] = x ? p[PLACE(size - 1, k)] : k < 0 && !y ? 127 : 129;
		if (y)
			memcpy(p + PLACE(0, -1), above, size);
		else
			memset(p + PLACE(0, -1), 127, size);
	}
	/* Behind the last column, its last sample is repeated. */
	if (!y)
		memset(c->y + PLACE(16, -1), 127, 4);
	else if (x + 1 < d->across)
		memcpy(c->y + PLACE(16, -1), d->columns[x + 1].y, 4);
	else
		memset(c->y + PLACE(16, -1), d->columns[x].y[15], 4);
}

/* Copy a finished macroblock from the canvas to its row. */
static void
keep_macroblock(Decoder *d, int x, int y)
{
	const Canvas *const c = &d->canvas;
	Column *const column = &d->columns[x];
	memcpy(column->y, c->y + PLACE(0, 15), 16);
	memcpy(column->u, c->u + PLACE(0, 7), 8);
	memcpy(column->v, c->v + PLACE(0, 7), 8);
	const int row = 16 * y - d->first, half = d->stride / 2;
	for (int i = 0; i < 16; i++)
		memcpy(d->y + (size_t) (row + i) * d->stride + 16 * x, c->y + PLACE(0, i), 16);
	for (int i = 0; i < 8; i++) {
		memcpy(d->u + (size_t) (row / 2 + i) * half + 8 * x, c->u + PLACE(0, i), 8);
		memcpy(d->v + (size_t) (row / 2 + i) * half + 8 * x, c->v + PLACE(0, i), 8);
	}
}

/* ---- Rows ---- */

static void
smooth_row(Decoder *d, int y)
{
	const int row = 16 * y - d->first, half = d->stride / 2;
	for (int x = 0; x < d->across; x++) {
		const int about = d->columns[x].smoothing, inside = about >> 3;
		const Smoothing *const s = &d->smoothing[about & 3][about >> 2 & 1];
		if (!s->level)
			continue;
		smooth_macroblock(d->y + (size_t) row * d->stride + 16 * x, d->stride, 16, s, d->simple, x > 0, y > 0, inside);
		if (d->simple)
			continue;
		smooth_macroblock(d->u + (size_t) (row / 2) * half + 8 * x, half, 8, s, 0, x > 0, y > 0, inside);
		smooth_macroblock(d->v + (size_t) (row / 2) * half + 8 * x, half, 8, s, 0, x > 0, y > 0, inside);
	}
}

/* Make room for row y of macroblocks. The next rows change the last eight before
 * it, and the reader can still want to see some. */
static void
make_room(Decoder *d, int y)
{
	if (16 * y + 16 - d->first <= d->room)
		return;
	const int next = 16 * y - 16 - d->kept, gone = next - d->first, left = 16 * y - next, half = d->stride / 2;
	memmove(d->y, d->y + (size_t) gone * d->stride, (size_t) left * d->stride);
	memmove(d->u, d->u + (size_t) (gone / 2) * half, (size_t) (left / 2) * half);
	memmove(d->v, d->v + (size_t) (gone / 2) * half, (size_t) (left / 2) * half);
	d->first = next;
}

static int
read_rows(Decoder *d, int h, TakePlanes *take, void *to)
{
	for (int y = 0; y < d->down; y++) {
		Bools *const b = &d->parts[y & d->last_part];
		make_room(d, y);
		memset(d->left_modes, MEAN, sizeof(d->left_modes));
		memset(d->left_full, 0, sizeof(d->left_full));
		for (int x = 0; x < d->across; x++) {
			Column *const c = &d->columns[x];
			Modes m;
			uint8_t notes[SQUARES] = { 0 };
			read_modes(d, c, &m);
			int any = 0;
			if (!m.skipped)
				any = read_levels(d, c, &m, b, notes);
			else {
				/* Without a square for the first levels, the last one still counts. */
				const int kept = m.brightness == SMALL ? 8 : 9;
				memset(c->full, 0, kept);
				memset(d->left_full, 0, kept);
			}
			if (b->missing)
				return 422;
			c->smoothing = m.segment | (m.brightness == SMALL) << 2 | (any || m.brightness == SMALL) << 3;
			place_edges(d, x, y);
			draw_macroblock(d, &m, x, y, notes);
			keep_macroblock(d, x, y);
		}
		if (d->modes.missing)
			return 422;
		if (d->smooth)
			smooth_row(d, y);
		const int last = y + 1 == d->down, end = last ? h : 16 * y + 8;
		if (!take(to, &(Vp8Rows) { d->y, d->u, d->v, d->stride, d->stride / 2, d->first, end }))
			return 422;
	}
	return 0;
}

int
vp8_read(const uint8_t *data, size_t size, int w, int h, int kept, TakePlanes *take, void *to)
{
	Decoder *const d = calloc(1, sizeof(*d));
	if (!d)
		return 413;
	d->across = (w + 15) / 16;
	d->down = (h + 15) / 16;
	d->kept = (kept + 15) / 16 * 16;
	int status = 422;
	if (read_header(d, data, size, w, h)) {
		/* Rows that take turns in the same place of a cache make it slow, so their
		 * distance isn't a multiple of a large power of two. */
		d->stride = (16 * d->across + 63) / 64 * 64 + 64;
		const int all = 16 * d->down, some = 2 * (d->kept + 32);
		d->room = all < some ? all : some;
		d->columns = calloc(d->across, sizeof(*d->columns));
		d->y = malloc((size_t) d->room * d->stride / 2 * 3);
		if (!d->columns || !d->y)
			status = 413;
		else {
			d->u = d->y + (size_t) d->room * d->stride;
			d->v = d->u + (size_t) (d->room / 2) * (d->stride / 2);
			status = read_rows(d, h, take, to);
		}
	}
	free(d->columns);
	free(d->y);
	free(d);
	return status;
}
