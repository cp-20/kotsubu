#include "decoder.h"
#include <stdlib.h>
#include <string.h>
#include "../bytes.h"
#include "draw.h"
#include "smooth.h"
#include "tables.h"
#include "tokens.h"

/* If there are less bytes of levels, making the tables would take longer than it
 * saves. */
#if !defined(FEW_BYTES)
#define FEW_BYTES 3000
#endif

/* The prediction of a macroblock with one for each small block */
enum { MODE_SMALL = 10 };

/* What the macroblocks below and on the right have to know */
typedef struct {
	Side samples;                /* before the edges are smoothed */
	uint8_t modes[4];
	uint64_t full;               /* what its levels add to the contexts of their blocks */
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
	Steps steps[4][KINDS];       /* for each segment */
	Smoothing smoothing[4][2];   /* for each segment: one prediction for all, and small ones */
	Chances chances[KINDS][8];
	Bools modes, parts[8];
	int last_part;
	size_t bytes;                /* of all these parts */
	Tables *tables;              /* NULL if there are few levels */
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
		const Steps steps[KINDS] = {
			[WITHOUT_FIRST] = { 1, others },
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
	d->bytes = size;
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
STEP int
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
	for (int kind = 0; kind < KINDS; kind++)
		for (int i = 0; i < 8 * 3; i++)
			for (int k = 0; k < 11; k++)
				d->chances[kind][i / 3][i % 3][k] = next_bool(b, vp8_update_probs[kind][i / 3][i % 3][k]) ?
					next_bits(b, 8) : vp8_token_probs[kind][i / 3][i % 3][k];
	d->has_skips = next_bits(b, 1);
	d->skip_chance = d->has_skips ? next_bits(b, 8) : 0;
	return 1;
}

/* ---- Modes ---- */

/* If this many bytes are left, there are enough for the modes of a macroblock: they
 * are up to 151 bools, which move the bits by up to 7 places each. */
enum { ENOUGH_FOR_MODES = 160 };

typedef int NextBool(Bools *b, int chance);

/* 11.2 to 11.4: the prediction of a small block. Its number is the place in the
 * tables. */
INLINE int
next_small_mode(Bools *b, const uint8_t *p, NextBool *next)
{
	enum { RIGHT_DOWN = 4, DOWN_RIGHT, LEFT_DOWN, DOWN_LEFT, ACROSS_DOWN, ACROSS_UP };
	if (!next(b, p[0]))
		return MODE_DC;
	if (!next(b, p[1]))
		return MODE_TM;
	if (!next(b, p[2]))
		return MODE_V;
	if (!next(b, p[3]))
		return !next(b, p[4]) ? MODE_H : !next(b, p[5]) ? RIGHT_DOWN : DOWN_RIGHT;
	return !next(b, p[6]) ? LEFT_DOWN : !next(b, p[7]) ? DOWN_LEFT : !next(b, p[8]) ? ACROSS_DOWN : ACROSS_UP;
}

/* 19.3 */
INLINE void
modes_of(Decoder *d, uint8_t up[4], uint8_t side[4], Modes *m, NextBool *next)
{
	Bools bools = d->modes, *const b = &bools;
	m->segment = 0;
	if (d->has_map)
		m->segment = next(b, d->segment_chances[0]) ? 2 + next(b, d->segment_chances[2]) : next(b, d->segment_chances[1]);
	m->skipped = d->has_skips && next(b, d->skip_chance);
	if (next(b, 145)) {
		m->brightness = next(b, 156) ? next(b, 128) ? MODE_TM : MODE_H : next(b, 163) ? MODE_V : MODE_DC;
		memset(up, m->brightness, 4);
		memset(side, m->brightness, 4);
	}
	else {
		m->brightness = MODE_SMALL;
		for (int y = 0; y < 4; y++) {
			int left = side[y];
			for (int x = 0; x < 4; x++)
				m->small[4 * y + x] = up[x] = left = next_small_mode(b, vp8_mode_probs[up[x]][left], next);
			side[y] = left;
		}
	}
	m->color = !next(b, 142) ? MODE_DC : !next(b, 114) ? MODE_V : next(b, 183) ? MODE_TM : MODE_H;
	d->modes = bools;
}

STEP void
read_modes(Decoder *d, uint8_t up[4], uint8_t side[4], Modes *m)
{
	modes_of(d, up, side, m, sure_bool);
}

STEP void
read_last_modes(Decoder *d, uint8_t up[4], uint8_t side[4], Modes *m)
{
	modes_of(d, up, side, m, next_bool);
}

/* ---- Levels ---- */

/* Read the levels of a macroblock. */
static Found
read_levels(Decoder *d, Neighbour *above, int large, Bools *b)
{
	int16_t (*const levels)[16] = d->changes.second;
	const uint64_t contexts = above->full + d->left.full;
	const Bools start = *b;
	Found found;
	if (!d->tables || !read_quickly(d->tables, b, large, contexts, levels, &found)) {
		if (d->tables) {
			/* It came near the end of the data, so read the macroblock again. */
			*b = start;
			memset(&d->changes, 0, sizeof(d->changes));
		}
		found = read_slowly(d->chances, b, large, contexts, levels);
	}
	keep_full(&above->full, &d->left.full, found, large);
	return found;
}

/* ---- Macroblocks ---- */

/* Draw a macroblock from its modes and levels. Returns whether anything was added
 * to the predictions. */
static int
draw(Decoder *d, int x, int y, const Modes *m, Found found)
{
	Neighbour *const above = &d->above[x];
	const int large = m->brightness != MODE_SMALL;
	const Steps *const steps = d->steps[m->segment];
	Blocks *const b = &d->blocks;
	Changes *const c = &d->changes;
	Found brightness = (uint32_t) (found >> 2 * FIRST_BRIGHTNESS), colors = found >> 2 * FIRST_COLOR;
	/* Without levels in their block, the first ones of all others are zero. */
	if (found & 3)
		brightness |= second_transform(c->second[0], steps[SECOND], c->y) & ~(brightness / MANY);
	if (brightness)
		transform_blocks(c->y, brightness, steps[large ? WITHOUT_FIRST : COMPLETE]);
	if (colors)
		transform_blocks(c->color, colors, steps[COLOR]);
	if (m->brightness == MODE_SMALL)
		draw_small(b, c, m->small, &above->samples, above[1].samples.y, &d->left.samples, &d->corner);
	else
		draw_large(b, c, brightness != 0, m->brightness, &above->samples, &d->left.samples, &d->corner, y > 0, x > 0);
	draw_colors(b, c, colors != 0, m->color, &above->samples, &d->left.samples, &d->corner, y > 0, x > 0);
	keep_sides(b, &above->samples, &d->left.samples, &d->corner);
	return (brightness | colors) != 0;
}

/* Read macroblock x of row y, and put it into the picture. Returns 0 if data are
 * missing. */
static int
next_macroblock(Decoder *d, Bools *b, int x, int y)
{
	Neighbour *const above = &d->above[x];
	Modes m;
	(d->modes.end - d->modes.at >= ENOUGH_FOR_MODES ? read_modes : read_last_modes)(d, above->modes, d->left.modes, &m);
	Found found = 0;
	const int small = m.brightness == MODE_SMALL;
	if (!m.skipped)
		found = read_levels(d, above, !small, b);
	else {
		/* Without a block for the first levels, the last one still counts. */
		above->full &= small;
		d->left.full &= small;
	}
	if (b->missing)
		return 0;
	const int changed = draw(d, x, y, &m, found);
	const int row = 16 * y - d->first, half = d->stride / 2;
	const Smoothing *const s = &d->smoothing[m.segment][small];
	const Seams seams = { s->level && x, s->level && y, s->level && (small || changed) };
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
	Decoder *const d = aligned_alloc(32, sizeof(*d));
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
		if (d->bytes >= FEW_BYTES)
			d->tables = aligned_alloc(16, KINDS * sizeof(*d->tables));
		if (!d->above || !d->y || (d->bytes >= FEW_BYTES && !d->tables))
			status = 413;
		else {
			for (int i = 0; d->tables && i < KINDS; i++)
				make_tables(&d->tables[i], d->chances[i], i == WITHOUT_FIRST);
			d->u = d->y + (size_t) d->room * d->stride;
			d->v = d->u + (size_t) (d->room / 2) * (d->stride / 2);
			status = read_rows(d, h, take, to);
		}
	}
	free(d->tables);
	free(d->above);
	free(d->y);
	free(d);
	return status;
}
