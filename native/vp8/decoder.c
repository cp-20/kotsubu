#include "decoder.h"
#include <stdlib.h>
#include <string.h>
#include "../bytes.h"
#include "draw.h"
#include "smooth.h"
#include "tables.h"
#include "tokens.h"

/* Kinds of blocks, in the order of the tables: those of a macroblock whose first
 * levels are in a block of their own, that block, colors, and all others */
enum { WITHOUT_FIRST, SECOND, COLOR, COMPLETE, KINDS };

/* Macroblocks have 16 blocks of brightness, four of each color, and may have one
 * for all first levels. Of those on one side, the next macroblock has to know
 * whether they are empty. */
enum { FIRST_COLOR = 16, FIRST_V = 20, BLOCKS = 24, SIDE_BLOCKS = 9 };

/* The prediction of a macroblock with one for each small block */
enum { MODE_SMALL = 10 };

/* What the macroblocks below and on the right have to know */
typedef struct {
	Side samples;                /* before the edges are smoothed */
	uint8_t modes[4];
	uint8_t full[SIDE_BLOCKS];
} Neighbour;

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
	int simple;                  /* Only brightness is smoothed, in a simple way. */
	uint16_t steps[4][KINDS][2]; /* for each segment: the first level, and the others */
	Smoothing smoothing[4][2];   /* for each segment: one prediction for all, and small ones */
	Chances chances[KINDS][8];
	Bools modes, parts[8];
	int last_part;
	/* ---- Macroblocks ---- */
	Neighbour *above, left;      /* one more than there are columns */
	Corner corner;
	Changes changes;
	Blocks blocks;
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
	int changes[8] = { 0 };
	if (next_bits(b, 1) && next_bits(b, 1))
		for (int i = 0; i < 8; i++)
			changes[i] = next_change(b, 6);
	/* Without a level for the picture, those of its segments don't matter. */
	const int most = level ? 63 : 0;
	for (int i = 0; i < 4; i++) {
		const int base = limited(s->level[i] + (s->used && s->absolute ? 0 : level), 63) + changes[0];
		d->smoothing[i][0] = smoothing_of(limited(base, most), sharpness, d->simple);
		d->smoothing[i][1] = smoothing_of(limited(base + changes[4], most), sharpness, d->simple);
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

/* 11.2 to 11.4: the prediction of a small block. Its number is the place in the
 * tables. */
static int
next_small_mode(Bools *b, const uint8_t *p)
{
	enum { RIGHT_DOWN = 4, DOWN_RIGHT, LEFT_DOWN, DOWN_LEFT, ACROSS_DOWN, ACROSS_UP };
	if (!next_bool(b, p[0]))
		return MODE_DC;
	if (!next_bool(b, p[1]))
		return MODE_TM;
	if (!next_bool(b, p[2]))
		return MODE_V;
	if (!next_bool(b, p[3]))
		return !next_bool(b, p[4]) ? MODE_H : !next_bool(b, p[5]) ? RIGHT_DOWN : DOWN_RIGHT;
	return !next_bool(b, p[6]) ? LEFT_DOWN : !next_bool(b, p[7]) ? DOWN_LEFT : !next_bool(b, p[8]) ? ACROSS_DOWN : ACROSS_UP;
}

/* 19.3 */
static void
read_modes(Decoder *d, Neighbour *above, Modes *m)
{
	Bools *const b = &d->modes;
	uint8_t *const up = above->modes, *const side = d->left.modes;
	m->segment = 0;
	if (d->has_map)
		m->segment = next_bool(b, d->segment_chances[0]) ? 2 + next_bool(b, d->segment_chances[2]) : next_bool(b, d->segment_chances[1]);
	m->skipped = d->has_skips && next_bool(b, d->skip_chance);
	if (next_bool(b, 145)) {
		m->brightness = next_bool(b, 156) ? next_bool(b, 128) ? MODE_TM : MODE_H : next_bool(b, 163) ? MODE_V : MODE_DC;
		memset(up, m->brightness, 4);
		memset(side, m->brightness, 4);
	}
	else {
		m->brightness = MODE_SMALL;
		for (int i = 0; i < 16; i++)
			m->small[i] = up[i % 4] = side[i / 4] = next_small_mode(b, vp8_mode_probs[up[i % 4]][side[i / 4]]);
	}
	m->color = !next_bool(b, 142) ? MODE_DC : !next_bool(b, 114) ? MODE_V : next_bool(b, 183) ? MODE_TM : MODE_H;
}

/* ---- Levels ---- */

/* A bit for each block, first those of brightness */
typedef struct {
	uint32_t many;               /* It has more than its first level. */
	uint32_t one;                /* It only has that. */
} Found;

/* 13.3 */
static Found
read_levels(Decoder *d, Neighbour *above, const Modes *m, Bools *b)
{
	static const uint8_t rows[16] = { 0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15 }, pairs[16] = { ZIGZAG_PAIRED };
	uint8_t *const up = above->full, *const side = d->left.full;
	const int large = m->brightness != MODE_SMALL;
	const uint16_t (*const steps)[2] = d->steps[m->segment];
	Found found = { 0, 0 };
	if (large) {
		int16_t first[16] = { 0 };
		const int end = next_block(b, d->chances[SECOND], 0, up[8] + side[8], steps[SECOND], rows, first);
		up[8] = side[8] = end > 0;
		if (end)
			second_transform(first, d->changes.y);
	}
	for (int i = 0; i < BLOCKS; i++) {
		/* 4 x 4 blocks, then 2 x 2 for each color */
		const int color = i >= FIRST_COLOR, x = color ? 4 + (i >= FIRST_V) * 2 + i % 2 : i % 4, y = color ? x - i % 2 + i / 2 % 2 : i / 4;
		const int kind = color ? COLOR : large ? WITHOUT_FIRST : COMPLETE, from = kind == WITHOUT_FIRST;
		int16_t *const levels = color ? d->changes.color[i - FIRST_COLOR] : d->changes.y[i];
		const int end = next_block(b, d->chances[kind], from, up[x] + side[y], steps[kind], pairs, levels);
		up[x] = side[y] = end > from;
		found.many |= (uint32_t) (end > 1) << i;
		found.one |= (uint32_t) (end <= 1 && levels[0]) << i;
	}
	return found;
}

/* ---- Macroblocks ---- */

/* Draw a macroblock from its modes and changes. */
static void
draw(Decoder *d, int x, int y, const Modes *m, Found found)
{
	Neighbour *const above = &d->above[x];
	const int luma = (1 << FIRST_COLOR) - 1, all = found.many | found.one;
	Blocks *const b = &d->blocks;
	Changes *const c = &d->changes;
	if (all) {
		transform_blocks(c->y, found.many & luma, found.one & luma);
		transform_blocks(c->color, found.many >> FIRST_COLOR, found.one >> FIRST_COLOR);
	}
	if (m->brightness == MODE_SMALL)
		draw_small(b, c, m->small, &above->samples, above[1].samples.y, &d->left.samples, &d->corner);
	else
		draw_large(b, c, all & luma, m->brightness, &above->samples, &d->left.samples, &d->corner, y > 0, x > 0);
	draw_colors(b, c, all >> FIRST_COLOR, m->color, &above->samples, &d->left.samples, &d->corner, y > 0, x > 0);
	keep_sides(b, &above->samples, &d->left.samples, &d->corner);
}

/* Read macroblock x of row y, and put it into the picture. Returns 0 if data are
 * missing. */
static int
next_macroblock(Decoder *d, Bools *b, int x, int y)
{
	Neighbour *const above = &d->above[x];
	Modes m;
	read_modes(d, above, &m);
	Found found = { 0, 0 };
	if (!m.skipped)
		found = read_levels(d, above, &m, b);
	else {
		/* Without a block for the first levels, the last one still counts. */
		const int count = m.brightness == MODE_SMALL ? SIDE_BLOCKS - 1 : SIDE_BLOCKS;
		memset(above->full, 0, count);
		memset(d->left.full, 0, count);
	}
	if (b->missing)
		return 0;
	draw(d, x, y, &m, found);
	const int small = m.brightness == MODE_SMALL, row = 16 * y - d->first, half = d->stride / 2;
	const Smoothing *const s = &d->smoothing[m.segment][small];
	const Seams seams = { s->level && x, s->level && y, s->level && (small || found.many | found.one) };
	put_brightness(d->blocks.y, d->y + (size_t) row * d->stride + 16 * x, d->stride, s, seams);
	const size_t place = (size_t) (row / 2) * half + 8 * x;
	const Seams none = { 0, 0, 0 };
	put_colors(d->blocks.color, d->u + place, d->v + place, half, s, d->simple ? none : seams);
	return 1;
}

/* ---- Rows ---- */

/* The samples and blocks outside of the picture: those above are 127, and those on
 * the left 129. The corner is one of the latter, except in the first row. The last
 * macroblock has nobody above it on the right, so the last sample goes on. */
static void
start_row(Decoder *d, int y)
{
	memset(&d->left, 0, sizeof(d->left));
	memset(&d->left.samples, 129, sizeof(d->left.samples));
	memset(&d->corner, y ? 129 : 127, sizeof(d->corner));
	if (y)
		memset(d->above[d->across].samples.y, d->above[d->across - 1].samples.y[15], 4);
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
	for (int x = 0; x <= d->across; x++)
		memset(&d->above[x].samples, 127, sizeof(d->above[x].samples));
	for (int y = 0; y < d->down; y++) {
		Bools *const b = &d->parts[y & d->last_part];
		make_room(d, y);
		start_row(d, y);
		for (int x = 0; x < d->across; x++)
			if (!next_macroblock(d, b, x, y))
				return 422;
		if (d->modes.missing)
			return 422;
		const int last = y + 1 == d->down, end = last ? h : 16 * y + 8;
		if (!take(to, &(Vp8Rows) { d->y, d->u, d->v, d->stride, d->stride / 2, d->first, end }))
			return 422;
	}
	return 0;
}

int
vp8_read(const uint8_t *data, size_t size, int w, int h, int kept, TakePlanes *take, void *to)
{
	Decoder *const d = aligned_alloc(16, sizeof(*d));
	if (!d)
		return 413;
	memset(d, 0, sizeof(*d));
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
		d->above = calloc(d->across + 1, sizeof(*d->above));
		d->y = malloc((size_t) (d->room / 2 * 3 + 1) * d->stride);
		if (!d->above || !d->y)
			status = 413;
		else {
			d->u = d->y + (size_t) d->room * d->stride;
			d->v = d->u + (size_t) (d->room / 2) * (d->stride / 2);
			status = read_rows(d, h, take, to);
		}
	}
	free(d->above);
	free(d->y);
	free(d);
	return status;
}
