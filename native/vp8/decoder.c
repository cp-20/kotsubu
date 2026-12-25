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

typedef struct {
	int segment, skipped;
	int brightness, color;       /* predictions */
	uint8_t small[16];
} Modes;
#define MODES(m) ((m)->segment >= 0 && (m)->segment <= 3 && (m)->brightness >= 0 && (m)->brightness <= MODE_SMALL && \
	(m)->color >= 0 && (m)->color <= 3 && ((m)->brightness != MODE_SMALL || SMALL_MODES((m)->small)))

/* ---- The header ---- */

static int
clamped(int v, int most)
PROMISE(needs(most >= 0) writes() gives(returned >= 0 && returned <= most))
{
	return v < 0 ? 0 : v > most ? most : v;
}

typedef struct {
	int used, absolute;
	int step[4], level[4];
} Segments;
#define SEGMENTS(s) (every(i, 4, (s)->step[i] > -128 && (s)->step[i] < 128) && every(i, 4, (s)->level[i] > -128 && (s)->level[i] < 128))

/* In promises: the decoder and its first partition */
#define HEADER(d) (object(d, sizeof(Vp8Reader)) && PARTITION(&(d)->modes) && (d)->modes.end <= (d)->size && (d)->size <= 1u << 28 && \
	object((d)->modes.data, (d)->size))

/* RFC 6386, 9.3 */
static void
read_segments(Vp8Reader *d, Segments *s)
PROMISE(
	needs(HEADER(d) && object(s, sizeof(*s)))
	writes(READING(&d->modes), d->has_map, bytes(d->segment_chances, 3), *s)
	gives(PARTITION(&d->modes) && SEGMENTS(s))
)
{
	Bools *const b = &d->modes;
	*s = (Segments) { .used = next_bits(b, 1) };
	if (!s->used)
		return;
	d->has_map = next_bits(b, 1);
	if (next_bits(b, 1)) {
		s->absolute = next_bits(b, 1);
		for (int i = 0; i < 4; i++)
			s->step[i] = next_signed(b, 7);
		for (int i = 0; i < 4; i++)
			s->level[i] = next_signed(b, 6);
	}
	for (int i = 0; i < 3; i++)
		d->segment_chances[i] = d->has_map && next_bits(b, 1) ? next_bits(b, 8) : 255;
}

/* 9.6 and 9.3: how much of its edges is smoothed depends on the segment of a
 * macroblock, and on its prediction. */
static void
read_smoothing(Vp8Reader *d, const Segments *s)
PROMISE(
	needs(HEADER(d) && object(s, sizeof(*s)) && SEGMENTS(s))
	writes(READING(&d->modes), d->simple, bytes(d->smoothing, sizeof(d->smoothing)))
	gives(PARTITION(&d->modes))
)
{
	Bools *const b = &d->modes;
	d->simple = next_bits(b, 1);
	const int level = next_bits(b, 6), sharpness = next_bits(b, 3);
	int changes[8] = { 0 };
	if (next_bits(b, 1) && next_bits(b, 1))
		for (int i = 0; i < 8; i++)
			changes[i] = next_signed(b, 6);
	/* Without a level for the picture, those of its segments don't matter. */
	const int most = level ? 63 : 0;
	for (int i = 0; i < 4; i++) {
		const int base = clamped(s->level[i] + (s->used && s->absolute ? 0 : level), 63) + changes[0];
		d->smoothing[i][0] = smoothing_of(clamped(base, most), sharpness, d->simple);
		d->smoothing[i][1] = smoothing_of(clamped(base + changes[4], most), sharpness, d->simple);
	}
}

/* 9.6 and 14.1 */
static void
read_steps(Vp8Reader *d, const Segments *s)
PROMISE(
	needs(HEADER(d) && object(s, sizeof(*s)) && SEGMENTS(s))
	writes(READING(&d->modes), bytes(d->steps, sizeof(d->steps)))
	gives(PARTITION(&d->modes))
)
{
	Bools *const b = &d->modes;
	const int base = next_bits(b, 7);
	int changes[5];
	for (int i = 0; i < 5; i++)
		changes[i] = next_signed(b, 4);
	for (int i = 0; i < 4; i++) {
		const int at = s->step[i] + (s->used && s->absolute ? 0 : base);
		const int others = vp8_ac_steps[clamped(at, 127)];
		const int second = vp8_ac_steps[clamped(at + changes[2], 127)] * 155 / 100;
		const Steps steps[KINDS] = {
			[WITHOUT_FIRST] = { 1, others },
			[SECOND] = { 2 * vp8_dc_steps[clamped(at + changes[1], 127)], second < 8 ? 8 : second },
			[COLOR] = { vp8_dc_steps[clamped(at + changes[3], 117)], vp8_ac_steps[clamped(at + changes[4], 127)] },
			[COMPLETE] = { vp8_dc_steps[clamped(at + changes[0], 127)], others },
		};
		memcpy(d->steps[i], steps, sizeof(steps));
	}
}

/* 9.5: the levels of the macroblocks in row y are in partition y modulo their
 * number. All of them begin behind the first one. Returns 0 if there are no sizes, or
 * nothing for the last one. */
static int
open_parts(Vp8Reader *d)
PROMISE(
	needs(HEADER(d))
	writes(READING(&d->modes), d->last_part, d->bytes, bytes(d->parts, sizeof(d->parts)))
	gives(PARTITION(&d->modes) && (!returned || VP8_PARTS(d)))
)
{
	const uint8_t *const data = d->modes.data;
	const uint32_t sizes = d->modes.end;
	d->last_part = (1 << next_bits(&d->modes, 2)) - 1;
	if (d->size - sizes <= 3 * (uint32_t) d->last_part)
		return 0;
	uint32_t at = sizes + 3 * d->last_part;
	d->bytes = d->size - at;
	for (int i = 0; i < 8; i++)
	LOOP(
		writes(i, at, bytes(d->parts, sizeof(d->parts)))
		keeps(i >= 0 && i <= 8 && at <= d->size && every(k, 8, k >= i || (PARTITION(&d->parts[k]) && d->parts[k].end <= d->size)))
		lessens(8 - i)
	)
	{
		uint32_t part = d->size - at;
		if (i < d->last_part) {
			const uint8_t *const s = data + sizes + 3 * i;
			const uint32_t wanted = s[0] | s[1] << 8 | s[2] << 16;
			part = wanted < part ? wanted : part;
		}
		else if (i == d->last_part && !part)
			return 0;
		/* Those behind the last one are never used. */
		d->parts[i] = start_bools(data, at, at + part);
		at += part;
	}
	return 1;
}

/* 9.1: the size of the first partition, or -1 if this isn't a key frame of this size */
static int
first_part(const uint8_t *data, size_t size, int w, int h)
PROMISE(needs(size <= 1 << 28 && object(data, size)) writes() gives(returned >= -1 && (returned < 0 || (size >= 10 && returned <= size - 10))))
{
	if (size < 10)
		return -1;
	const uint32_t tag = data[0] | data[1] << 8 | data[2] << 16, first = tag >> 5;
	const int key = !(tag & 1), version = tag >> 1 & 7, shown = tag >> 4 & 1;
	if (!key || version > 3 || !shown || data[3] != 0x9d || data[4] != 1 || data[5] != 0x2a ||
		(little16(data + 6) & 0x3fff) != w || (little16(data + 8) & 0x3fff) != h || first > size - 10)
		return -1;
	return first;
}

/* 13.4: read the chances for a place and a context. Those that don't change have
 * their usual values. */
static void
read_changes(Bools *b, uint8_t chances[16], const uint8_t updates[11], const uint8_t usual[11])
PROMISE(
	needs(BOOLS(b) && object(chances, 16) && object(updates, 11) && object(usual, 11))
	writes(READING(b), bytes(chances, 16))
	gives(PARTITION(b))
)
{
	for (int i = 0; i < 11; i++)
	LOOP(writes(i, READING(b), bytes(chances, 16)) keeps(i >= 0 && i <= 11 && PARTITION(b)) lessens(11 - i))
		chances[i] = next_bool(b, updates[i]) ? next_bits(b, 8) : usual[i];
}

static void
read_chances(Vp8Reader *d)
PROMISE(needs(HEADER(d)) writes(READING(&d->modes), bytes(d->chances, sizeof(d->chances))) gives(PARTITION(&d->modes)))
{
	for (int i = 0; i < KINDS * 8 * 3; i++)
	LOOP(
		writes(i, READING(&d->modes), bytes(d->chances, sizeof(d->chances)))
		keeps(i >= 0 && i <= KINDS * 8 * 3 && PARTITION(&d->modes))
		lessens(KINDS * 8 * 3 - i)
	)
	{
		const int kind = i / 24, band = i / 3 % 8, context = i % 3;
		read_changes(&d->modes, d->chances[kind][band][context], vp8_update_probs[kind][band][context], vp8_token_probs[kind][band][context]);
	}
}

/* 19.2. Returns 0 if something is wrong. */
STEP int
read_header(Vp8Reader *d)
PROMISE(
	needs(HEADER(d))
	writes(READING(&d->modes), d->has_map, bytes(d->segment_chances, 3), d->simple, bytes(d->smoothing, sizeof(d->smoothing)))
	writes(bytes(d->steps, sizeof(d->steps)), d->last_part, d->bytes, bytes(d->parts, sizeof(d->parts)))
	writes(bytes(d->chances, sizeof(d->chances)), d->has_skips, d->skip_chance)
	gives(!returned || VP8_HEADER_DONE(d))
)
{
	Bools *const b = &d->modes;
	/* Two bits don't matter: the space of the colors, and whether samples can leave their range. */
	next_bits(b, 2);
	Segments segments;
	read_segments(d, &segments);
	read_smoothing(d, &segments);
	if (!open_parts(d))
		return 0;
	read_steps(d, &segments);
	next_bits(b, 1);
	read_chances(d);
	/* 13.5 */
	d->has_skips = next_bits(b, 1);
	d->skip_chance = d->has_skips ? next_bits(b, 8) : 0;
	return 1;
}

/* ---- Modes ---- */

/* If this many bytes are left, there are enough for the modes of a macroblock: they
 * are up to 151 bools, which take up to 7 bits each. */
enum { ENOUGH_FOR_MODES = 160 };

/* 11.2 to 11.4: the prediction of a small block. Its number is the place in the
 * tables. */
INLINE int
next_small_mode(Bools *b, const uint8_t *p, How how)
PROMISE(
	needs(BOOLS(b) && object(p, 9) && (how == CALLED || (how == SURE && ENOUGH(b, 9))))
	writes(READING(b))
	gives(PARTITION(b) && returned >= 0 && returned < MODE_SMALL && (how != SURE || BITS_READ(b) <= BITS_BEFORE(b) + 9 * 7))
)
{
	enum { RIGHT_DOWN = 4, DOWN_RIGHT, LEFT_DOWN, DOWN_LEFT, ACROSS_DOWN, ACROSS_UP };
#define NEXT(i) read_bool(b, p[i], how)
	if (!NEXT(0))
		return MODE_DC;
	if (!NEXT(1))
		return MODE_TM;
	if (!NEXT(2))
		return MODE_V;
	if (!NEXT(3))
		return !NEXT(4) ? MODE_H : !NEXT(5) ? RIGHT_DOWN : DOWN_RIGHT;
	return !NEXT(6) ? LEFT_DOWN : !NEXT(7) ? DOWN_LEFT : !NEXT(8) ? ACROSS_DOWN : ACROSS_UP;
#undef NEXT
}

/* The predictions of all small blocks, from those above and on the left. These get the
 * last ones. */
INLINE void
read_small_modes(Bools *b, uint8_t up[4], uint8_t side[4], uint8_t small[16], How how)
PROMISE(
	needs(BOOLS(b) && object(up, 4) && object(side, 4) && object(small, 16) && (how == CALLED || (how == SURE && ENOUGH(b, 16 * 9))))
	writes(READING(b), bytes(up, 4), bytes(side, 4), bytes(small, 16))
	gives(PARTITION(b) && SMALL_MODES(small) && (how != SURE || BITS_READ(b) <= BITS_BEFORE(b) + 16 * 9 * 7))
)
{
	for (int y = 0; y < 4; y++)
	LOOP(
		writes(y, READING(b), bytes(small, 16), bytes(up, 4), bytes(side, 4))
		keeps(y >= 0 && y <= 4 && PARTITION(b) && (how != SURE || BITS_READ(b) <= BITS_UP_TO(entered(b->at), entered(b->value)) + 36 * 7 * y))
		keeps(every(i, 16, i >= 4 * y || small[i] < 16))
		lessens(4 - y)
	)
	{
		/* They are always less than 10. */
		int left = side[y] & 15;
		for (int x = 0; x < 4; x++)
		LOOP(
			writes(x, left, READING(b), bytes(small, 16), bytes(up, 4))
			keeps(x >= 0 && x <= 4 && left >= 0 && left < 16 && PARTITION(b) && (how != SURE || BITS_READ(b) <= BITS_UP_TO(entered(b->at), entered(b->value)) + 9 * 7 * x))
			keeps(every(i, 16, i >= 4 * y + x || small[i] < 16))
			lessens(4 - x)
		)
			small[4 * y + x] = up[x] = left = next_small_mode(b, vp8_mode_probs[up[x] & 15][left], how);
		side[y] = left;
	}
}

/* In promises: a macroblock below these modes */
#define NEXT_MODES(d, up, m) (HEADER(d) && object(up, 4) && object(m, sizeof(Modes)))
#define CHANGED_MODES(d, up, m) READING(&(d)->modes), bytes((d)->left.modes, 4), bytes(up, 4), *(m)

/* 19.3 */
INLINE void
modes_of(Vp8Reader *d, uint8_t up[4], Modes *m, How how)
{
#define NEXT(chance) read_bool(b, chance, how)
	Bools bools = d->modes, *const b = &bools;
	uint8_t *const side = d->left.modes;
	m->segment = 0;
	if (d->has_map)
		m->segment = NEXT(d->segment_chances[0]) ? 2 + NEXT(d->segment_chances[2]) : NEXT(d->segment_chances[1]);
	m->skipped = d->has_skips && NEXT(d->skip_chance);
	if (NEXT(145)) {
		m->brightness = NEXT(156) ? NEXT(128) ? MODE_TM : MODE_H : NEXT(163) ? MODE_V : MODE_DC;
		memset(up, m->brightness, 4);
		memset(side, m->brightness, 4);
	}
	else {
		m->brightness = MODE_SMALL;
		read_small_modes(b, up, side, m->small, how);
	}
	m->color = !NEXT(142) ? MODE_DC : !NEXT(114) ? MODE_V : NEXT(183) ? MODE_TM : MODE_H;
	d->modes.at = b->at;
	d->modes.value = b->value;
	d->modes.range = b->range;
	d->modes.missing = b->missing;
#undef NEXT
}

STEP void
read_modes(Vp8Reader *d, uint8_t up[4], Modes *m)
PROMISE(
	needs(NEXT_MODES(d, up, m) && d->modes.end - d->modes.at >= ENOUGH_FOR_MODES)
	writes(CHANGED_MODES(d, up, m))
	gives(PARTITION(&d->modes) && MODES(m))
)
{
	modes_of(d, up, m, SURE);
}

STEP void
read_last_modes(Vp8Reader *d, uint8_t up[4], Modes *m)
PROMISE(needs(NEXT_MODES(d, up, m)) writes(CHANGED_MODES(d, up, m)) gives(PARTITION(&d->modes) && MODES(m)))
{
	modes_of(d, up, m, CALLED);
}

/* ---- Macroblocks ---- */

/* In promises: a macroblock in row d->next, and the partition with its levels */
#define NEXT_MACROBLOCK(d, b, x) (VP8_READER(d) && VP8_ROW_FITS(d) && (x) >= 0 && (x) < (d)->across && \
	object(b, sizeof(Bools)) && points((b)->data, (d)->modes.data) && PARTITION(b) && (b)->end <= (d)->size)

/* Read the levels of a macroblock. */
static Found
read_levels(Vp8Reader *d, int x, int large, Bools *b)
PROMISE(
	needs(NEXT_MACROBLOCK(d, b, x) && large >= 0 && large <= 1)
	writes(READING(b), bytes(&d->changes, sizeof(d->changes)), d->left.full, whole(d->above))
	gives(PARTITION(b) && returned >> 2 * BLOCKS == 0)
)
{
	int16_t (*const levels)[16] = d->changes.second;
	Neighbour *const above = &d->above[x];
	const uint64_t contexts = above->full + d->left.full;
	const Bools start = *b;
	Found found;
	if (!d->tables || !read_quickly(d->tables, b, large, contexts, levels, &found)) {
		if (d->tables) {
			/* It came near the end of the data, so read the macroblock again. */
			b->at = start.at;
			b->value = start.value;
			b->range = start.range;
			memset(&d->changes, 0, sizeof(d->changes));
		}
		found = read_slowly(d->chances, b, large, contexts, levels);
	}
	keep_full(&above->full, &d->left.full, found, large);
	return found;
}

/* Turn the levels of a macroblock into changes. Returns which blocks have some: those
 * of brightness from bit 0 on, and those of the colors from bit 32 on. */
static Found
transform(Changes *c, const Steps steps[KINDS], int large, Found found)
PROMISE(
	needs(object(c, sizeof(Changes)) && object(steps, KINDS * sizeof(Steps)) && found >> 2 * BLOCKS == 0)
	writes(bytes(c, sizeof(Changes)))
)
{
	Found brightness = (uint32_t) (found >> 2 * FIRST_BRIGHTNESS), colors = found >> 2 * FIRST_COLOR;
	/* Without levels in their block, the first ones of all others are zero. */
	if (found & 3)
		brightness |= second_transform(c->second[0], steps[SECOND], c->y) & ~(brightness / MANY);
	if (brightness)
		transform_blocks(c->y, brightness, steps[large ? WITHOUT_FIRST : COMPLETE]);
	if (colors)
		transform_blocks(c->color, colors, steps[COLOR]);
	return brightness | colors << 32;
}

/* Draw a macroblock from its modes and levels. Returns whether anything was added
 * to the predictions. */
static int
draw(Vp8Reader *d, int x, const Modes *m, Found found)
PROMISE(
	needs(object(d, sizeof(Vp8Reader)) && d->across >= 1 && d->across <= 1 << 10 && object(d->above, (d->across + 1) * sizeof(Neighbour)))
	needs(x >= 0 && x < d->across && object(m, sizeof(*m)) && MODES(m) && found >> 2 * BLOCKS == 0)
	writes(bytes(&d->changes, sizeof(d->changes)), bytes(&d->blocks, sizeof(d->blocks)))
	writes(bytes(&d->left, sizeof(d->left)), d->corner, whole(d->above))
	gives(returned >= 0 && returned <= 1)
)
{
	Neighbour *const above = &d->above[x];
	const int large = m->brightness != MODE_SMALL, up = d->next > 0, side = x > 0;
	Blocks *const b = &d->blocks;
	Changes *const c = &d->changes;
	const Found changed = transform(c, d->steps[m->segment], large, found);
	const int light = (uint32_t) changed != 0, colors = changed >> 32 != 0;
	if (large)
		draw_large(b, c, light, m->brightness, &above->samples, &d->left.samples, &d->corner, up, side);
	else
		draw_small(b, c, m->small, &above->samples, above[1].samples.y, &d->left.samples, &d->corner);
	draw_colors(b, c, colors, m->color, &above->samples, &d->left.samples, &d->corner, up, side);
	keep_sides(b, &above->samples, &d->left.samples, &d->corner);
	return light | colors;
}

/* Put macroblock x into the picture, and smooth its edges. Those between its blocks
 * stay if nothing was added to a single prediction. */
static void
put_macroblock(Vp8Reader *d, int x, int segment, int small, int changed)
PROMISE(
	needs(VP8_READER(d) && VP8_ROW_FITS(d) && x >= 0 && x < d->across && segment >= 0 && segment <= 3 && small >= 0 && small <= 1)
	writes(whole(d->planes))
)
{
	const Smoothing *const s = &d->smoothing[segment][small];
	const Seams seams = { s->level && x, s->level && d->next, s->level && (small || changed) }, none = { 0, 0, 0 };
	const int stride = d->rows.stride, y = d->next - d->first;
	/* Each plane of a color has a quarter of the samples. */
	const uint32_t plane = product(d->room, stride), row = line_start(y, d->room, stride);
	(void) product(y, stride);
	put_brightness(d->blocks.y, d->planes, 16 * row + 16 * x, stride, s, seams);
	put_colors(d->blocks.color, d->planes, 16 * plane + 4 * row + 8 * x, 4 * plane, stride / 2, s, d->simple ? none : seams);
}

/* Read macroblock x of the next row, and put it into the picture. Returns 0 if data
 * are missing. */
static int
next_macroblock(Vp8Reader *d, Bools *b, int x)
PROMISE(
	needs(NEXT_MACROBLOCK(d, b, x))
	writes(READING(b), VP8_CHANGED_MACROBLOCK(d))
	gives(PARTITION(b) && PARTITION(&d->modes))
)
{
	Neighbour *const above = &d->above[x];
	Modes m;
	if (d->modes.end - d->modes.at >= ENOUGH_FOR_MODES)
		read_modes(d, above->modes, &m);
	else
		read_last_modes(d, above->modes, &m);
	Found found = 0;
	const int small = m.brightness == MODE_SMALL;
	if (!m.skipped)
		found = read_levels(d, x, !small, b);
	else {
		/* Without a block for the first levels, the last one still counts. */
		above->full &= small;
		d->left.full &= small;
	}
	if (b->missing)
		return 0;
	const int changed = draw(d, x, &m, found);
	put_macroblock(d, x, m.segment, small, changed);
	return 1;
}

/* ---- Rows ---- */

/* The samples and blocks outside of the picture: those above are 127, and those on
 * the left 129. The corner is one of the latter, except in the first row. The last
 * macroblock has nobody above it on the right, so the last sample goes on. */
static void
set_outside(Vp8Reader *d)
PROMISE(needs(VP8_READER(d)) writes(bytes(&d->left, sizeof(d->left)), d->corner, whole(d->above)))
{
	memset(&d->left, 0, sizeof(d->left));
	memset(&d->left.samples, 129, sizeof(d->left.samples));
	memset(&d->corner, d->next ? 129 : 127, sizeof(d->corner));
	if (d->next)
		memset(d->above[d->across].samples.y, d->above[d->across - 1].samples.y[15], 4);
}

/* Make room for the next row of macroblocks. It changes the last eight rows before
 * it, and the reader can still want to see some. */
static void
move_rows(Vp8Reader *d)
PROMISE(
	needs(VP8_READER(d) && d->next < d->down)
	writes(d->first, d->rows.first, whole(d->planes))
	gives(VP8_READER_STATE(d) && VP8_ROW_FITS(d) && VP8_STILL_THERE(d))
)
{
	const int now = d->next - d->first;
	if (now < d->room)
		return;
	const int left = d->kept + 1, gone = now - left, stride = d->rows.stride;
	inside(gone, left, d->room, stride);
	const uint32_t plane = product(d->room, stride), from = product(gone, stride), size = product(left, stride);
	uint8_t *const y = d->planes, *const u = y + 16 * plane, *const v = u + 4 * plane;
	memmove(y, y + 16 * from, 16 * size);
	memmove(u, u + 4 * from, 4 * size);
	memmove(v, v + 4 * from, 4 * size);
	d->first += gone;
	d->rows.first = 16 * d->first;
}

int
vp8_more(Vp8Reader *d)
{
	/* All partitions are from the same data. */
	Bools *const part = &d->parts[d->next & d->last_part], b = *part;
	b.data = d->modes.data;
	move_rows(d);
	set_outside(d);
	for (int x = 0; x < d->across; x++)
	LOOP(
		writes(x, READING(&b), VP8_CHANGED_MACROBLOCK(d))
		keeps(x >= 0 && x <= d->across && PARTITION(&b) && PARTITION(&d->modes))
		lessens(d->across - x)
	)
		if (!next_macroblock(d, &b, x))
			return 0;
	if (d->modes.missing)
		return 0;
	*part = b;
	d->next++;
	d->rows.end = d->next == d->down ? d->h : 16 * d->next - 8;
	return 1;
}

/* ---- The beginning and the end ---- */

/* The bytes of all planes with room for so many rows of macroblocks, and one row
 * that a reader can see behind them */
/* Proof: products */
static uint32_t
planes_size(int room, int stride)
PROMISE(
	needs(room >= 1 && room <= 1 << 10 && stride >= 1 && stride <= 1 << 15 && stride % 64 == 0)
	writes()
	gives(returned == VP8_PLANES_SIZE(room, stride) && PRODUCT(room, stride) <= 1 << 25 && PRODUCT(16 * room, stride) == 16 * PRODUCT(room, stride))
	gives(PRODUCT(room, stride) % 64 == 0)
)
{
	return 24 * (uint32_t) room * stride + stride;
}

/* Get the memory for the rows. Returns 0 if there isn't enough. */
static int
get_memory(Vp8Reader *d)
PROMISE(
	needs(object(d, sizeof(Vp8Reader)) && VP8_READER_SIZES(d) && d->rows.stride <= 1 << 15 && d->tables == NULL)
	writes(pointer(d->above), pointer(d->planes), pointer(d->tables), heap)
	gives(returned ? VP8_READER_MEMORY(d) : OWNED(d->above) && OWNED(d->planes) && OWNED(d->tables))
)
{
	const int stride = d->rows.stride;
	d->above = calloc(d->across + 1, sizeof(*d->above));
	d->planes = malloc(planes_size(d->room, stride));
	if (!d->above || !d->planes)
		return 0;
	if (d->bytes < FEW_BYTES)
		return 1;
	d->tables = aligned_alloc(16, KINDS * sizeof(*d->tables));
	return d->tables != NULL;
}

int
vp8_open(Vp8Reader *d, const uint8_t *data, size_t size, int w, int h, int kept)
{
	const int first = first_part(data, size, w, h);
	if (first < 0)
		return 422;
	memset(d, 0, sizeof(*d));
	d->size = size;
	d->modes = start_bools(data, 10, 10 + first);
	d->h = h;
	d->across = (w + 15) / 16;
	d->down = (h + 15) / 16;
	d->kept = ((kept < h ? kept : h) + 15) / 16;
	const int some = 2 * (d->kept + 2);
	d->room = d->down < some ? d->down : some;
	/* Rows that take turns in the same place of a cache make it slow, so their
	 * distance isn't a multiple of a large power of two. */
	d->rows.stride = (16 * d->across + 63) / 64 * 64 + 64;
	d->rows.color_stride = d->rows.stride / 2;
	const int good = read_header(d);
	if (!good || !get_memory(d)) {
		vp8_close(d);
		return good ? 413 : 422;
	}
	const uint32_t all = planes_size(d->room, d->rows.stride), plane = (all - d->rows.stride) / 6 * 4;
	d->rows.y = d->planes;
	d->rows.u = plane;
	d->rows.v = plane + plane / 4;
	d->rows.room = 16 * d->room;
	for (int x = 0; x <= d->across; x++)
	COUNTS(x, d->across + 1, whole(d->above))
		memset(&d->above[x].samples, 127, sizeof(d->above[x].samples));
	for (int i = 0; d->tables && i < KINDS; i++)
	LOOP(writes(i; d->tables != NULL: whole(d->tables)) keeps(i >= 0 && i <= KINDS) lessens(KINDS - i))
		level_tables(&d->tables[i], d->chances[i], i == WITHOUT_FIRST);
	return 0;
}

void
vp8_close(Vp8Reader *d)
{
	free(d->tables);
	free(d->above);
	free(d->planes);
}
