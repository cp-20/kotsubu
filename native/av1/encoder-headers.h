/* The headers of a picture, section 5.5 and 5.9 of the specification, and what
 * follows from the size and the quality of a picture */
#pragma once
#include <string.h>
#include "encoder.h"
#include "encoder-later.h"

/* These run once for a picture, or for few blocks. */
#pragma clang attribute push(__attribute__((minsize)), apply_to = function)

typedef struct {
	uint8_t bytes[64];
	int count;                   /* of bits */
} Bits;

/* About a hundred places call it for each frame. Copies of it there would take 4 KB. */
STEP void
add_bits(Bits *b, unsigned value, int n)
{
	while (--n >= 0) {
		b->bytes[b->count >> 3] |= (value >> n & 1) << (7 - (b->count & 7));
		b->count++;
	}
}

static int
bits_for(unsigned x)
{
	return x ? 32 - __builtin_clz(x) : 1;
}

/* How decoders filter the finished picture. No pixel is predicted from filtered
 * ones, so the encoder doesn't have to do the same. */
typedef struct {
	uint8_t quantizer;           /* these are good for this index */
	uint8_t edges;               /* between blocks */
	uint8_t damping, luma, colors; /* along lines: 4 bits for the first filter, 2 for the second */
} Filters;

static Filters
filters_for(int quantizer)
{
	static const Filters all[] = {
		{ 22, 0, 3, 0, 0 }, { 36, 1, 3, 0, 4 }, { 48, 2, 3, 0, 4 }, { 60, 3, 3, 4, 4 }, { 84, 4, 4, 4, 4 }, { 112, 8, 4, 4, 8 },
		{ 136, 12, 5, 9, 8 }, { 160, 19, 5, 13, 12 }, { 184, 30, 5, 22, 13 }, { 212, 52, 6, 39, 10 }, { 232, 63, 6, 59, 3 },
	};
	const Filters *best = all;
	for (unsigned i = 1; i < sizeof(all) / sizeof(*all); i++) {
		if (abs(all[i].quantizer - quantizer) < abs(best->quantizer - quantizer))
			best = all + i;
	}
	return *best;
}

/* Which waves get larger steps than others, by the numbers of tables for the brightness and the colors, and
 * how much larger the index of the quantizer is for the first wave of colors and the others */
typedef struct {
	int luma, colors, first, others;
} Weights;

/* The quantizers of superblocks differ by a multiple of this. */
enum { LOG_OF_STEP = 3, STEP_OF_INDEX = 1 << LOG_OF_STEP };

static Weights
weights_for(int quantizer, int halved, int animated, int drawn)
{
	return (Weights) { WEIGHTS_OF_LUMA(quantizer, animated, drawn), WEIGHTS_OF_COLORS(halved, drawn), FIRST_COLORS(halved), OTHER_COLORS(halved, drawn) };
}

/* The index of the quantizer for a quality from 1 to 99: for photos with all colors and with halved ones, animations, and drawings with
 * all colors and with halved ones. The points have the same mean score (SSIMULACRA2) as files from libavif 1.4.2 with libaom at speed 9,
 * over many pictures. For animations, these were 42 GIF files. */
enum Steps { ALL_COLORS = 1, SIMPLE_COLORS, ANIMATED, DRAWN_COLORS /* and then with halved ones */ };
static int
quantizer_for(int quality, enum Steps kind)
{
	static const uint8_t points[][6] = {
		{ 1, 224, 223, 220, 231, 229 }, { 10, 202, 201, 198, 211, 206 }, { 20, 173, 172, 169, 183, 179 }, { 30, 146, 143, 145, 161, 156 },
		{ 40, 126, 123, 124, 147, 142 }, { 50, 118, 115, 103, 142, 136 }, { 60, 92, 86, 77, 126, 119 }, { 70, 65, 59, 53, 98, 87 },
		{ 80, 49, 42, 32, 81, 56 }, { 90, 27, 11, 14, 43, 20 }, { 95, 13, 5, 6, 27, 13 }, { 99, 3, 2, 1, 10, 5 },
	};
	int i = 1;
	while (points[i][0] < quality)
		i++;
	const uint8_t *const a = points[i - 1], *const b = points[i];
	const int length = b[0] - a[0];
	return a[kind] - ((a[kind] - b[kind]) * (quality - a[0]) + length / 2) / length;
}

/* The smallest level whose limits the picture keeps, section A.3 */
static int
level_of(int width, int height)
{
	static const struct { uint8_t level; int pixels, width, height; } levels[] = {
		{ 0, 147456, 2048, 1152 }, { 1, 278784, 2816, 1584 }, { 4, 665856, 4352, 2448 },
		{ 5, 1065024, 5504, 3096 }, { 8, 2359296, 6144, 3456 }, { 12, 8912896, 8192, 4352 },
	};
	for (unsigned i = 0; i < sizeof(levels) / sizeof(*levels); i++) {
		if (width * height <= levels[i].pixels && width <= levels[i].width && height <= levels[i].height)
			return levels[i].level;
	}
	return 31;
}

static int
is_lossless(const Av1Settings *s)
{
	return s->quality == 100;
}

/* Whether all shapes of blocks are searched, see encoder-search.h */
#define SEARCHED(s) ((s)->searched && (s)->effort == EFFORT_SMALL && !(s)->animated && !is_lossless(s))

static int
is_halved(const Av1Settings *s)
{
	return s->halved && !s->alpha && !is_lossless(s);
}

Av1Format
av1_format(const Av1Settings *s)
{
	const int level = level_of(s->width, s->height);
	Av1Format f = { .configuration = { 0x81, level, 0, 0 }, .primaries = s->primaries ? s->primaries : 1, .transfer = s->transfer ? s->transfer : 13,
		.matrix = is_lossless(s) || s->alpha ? 0 : 6 };
	if (s->alpha)
		f.configuration[2] = 0x1c;
	else if (is_halved(s))
		f.configuration[2] = 0x0c;
	else
		f.configuration[1] |= 1 << 5;
	return f;
}

static Bits
sequence_header(const Av1Settings *s)
{
	const Av1Format format = av1_format(s);
	Bits b = { 0 };
	const int level = format.configuration[1] & 31;
	add_bits(&b, format.configuration[1] >> 5, 3);
	if (s->animated) {
		add_bits(&b, 0, 2 + 2 + 5 + 12); /* no still picture. Nothing about times or layers */
		add_bits(&b, level, 5);
		if (level > 7)
			add_bits(&b, 0, 1);
	}
	else {
		add_bits(&b, 3, 2);  /* a still picture with a short header */
		add_bits(&b, level, 5);
	}
	const int across = bits_for(s->width - 1), down = bits_for(s->height - 1);
	add_bits(&b, across - 1, 4);
	add_bits(&b, down - 1, 4);
	add_bits(&b, s->width - 1, across);
	add_bits(&b, s->height - 1, down);
	/* No superblocks of 128 pixels, filters inside of predictions, filters
	 * of edges and scaling, but the filter along lines. No restoration. */
	if (s->animated) {
		/* The same, and nothing that mixes several predictions, moves them or has a filter for each direction. Frames say
		 * whether they have palettes and only whole vectors. None has a filter, because the next one comes from it. */
		add_bits(&b, 0, 1 + 3 + 5);
		add_bits(&b, 3, 2);
		add_bits(&b, 0, 3);
	}
	else
		add_bits(&b, 2, 6);
	add_bits(&b, 0, 1);          /* 8 bits */
	if (s->alpha || is_halved(s))
		add_bits(&b, s->alpha, 1); /* only brightness */
	add_bits(&b, !s->alpha, 1);
	if (!s->alpha) {
		add_bits(&b, format.primaries, 8);
		add_bits(&b, format.transfer, 8);
		add_bits(&b, format.matrix, 8);
	}
	/* sRGB without planes always has the full range. */
	if (s->alpha || format.matrix || format.primaries != 1 || format.transfer != 13)
		add_bits(&b, 1, 1);      /* full range */
	if (is_halved(s))
		add_bits(&b, 0, 2);      /* where the halved colors are: not said */
	if (!s->alpha)
		add_bits(&b, 0, 1);      /* no separate quantizers for both colors */
	add_bits(&b, 0, 1);          /* no film grain */
	add_bits(&b, 1, 1);          /* the end */
	return b;
}

/* The width of a tile. Pictures with more than 4096 pixels in a row have two,
 * which are coded independently. */
static int
tile_side(int width)
{
	return width <= 4096 ? width : (width + 2 * SIDE - 1) / (2 * SIDE) * SIDE;
}

/* What moves in a later frame, see encoder-later.h */
typedef struct {
	int kinds;                   /* of blocks */
	int guided;                  /* Blocks can have vectors, and kinds other numbers. */
	int parts;                   /* Vectors can have parts of a pixel. */
	int new;                     /* The frame before had other ones, or none. */
	Shift shift, before;         /* of this frame and the last one */
	/* Where decoders have the last frame and the earlier one that is used, and where they put this one */
	int last, earlier, place;
} Moves;

/* The kinds of blocks: for each segment, which features it has */
static void
add_segments(Bits *b, const Moves *m)
{
	add_bits(b, 1, 1);
	if (!m->new) {
		add_bits(b, 4, 3);   /* A map follows, but the kinds are those of the frame before. */
		return;
	}
	add_bits(b, 5, 3);
	/* Where all blocks of a kind come from: this frame (0), the last one (1), the last one that moves as a whole (2), or an earlier one
	 * (3). Then whether they have no difference, and no vectors. */
	static const uint8_t features[ALL_KINDS][3] = { [OWN] = { 0, 0, 0 }, [CHANGED] = { 1, 0, 1 }, [SAME] = { 1, 1, 1 }, [MOVED] = { 2, 0, 1 }, [BACK] = { 3, 0, 1 }, [GUIDED] = { 1, 0, 0 } };
	uint8_t kinds[ALL_KINDS];
	for (int i = 0; i < ALL_KINDS; i++)
		kinds[number_of_kind(i, m->guided)] = i;
	for (int i = 0; i < m->kinds; i++) {
		const uint8_t *const f = features[kinds[i]];
		add_bits(b, 0, 5);
		add_bits(b, 8 + f[0], 4);
		add_bits(b, 2 * f[1] + f[2], 2);
	}
	for (int i = m->kinds; i < 8; i++)
		add_bits(b, 0, 8);
}

/* A number from -256 to 256 that is probably close to another one, section 5.9.26 */
STEP void
add_near(Bits *b, int x, int near)
{
	enum { MOST = 256, COUNT = 2 * MOST + 1 };
	const int up = near <= 0, center = MOST - abs(near), distance = up ? x - near : near - x;
	int rest = distance > center ? center + distance : distance >= 0 ? 2 * distance : -2 * distance - 1, bits = 3;
	/* The first numbers have a few bits, and then more and more. */
	for (int from = 0, more = 0; ; more++) {
		bits = more ? 2 + more : 3;
		if (COUNT <= from + (3 << bits)) {
			/* As section 4.10.7 for the numbers that are left: only the last ones need all bits. */
			const int left = COUNT - from, all = bits_for(left), short_ones = (1 << all) - left;
			if (rest < short_ones)
				add_bits(b, rest, all - 1);
			else
				add_bits(b, rest + short_ones, all);
			return;
		}
		add_bits(b, rest >= 1 << bits, 1);
		if (rest < 1 << bits) {
			add_bits(b, rest, bits);
			return;
		}
		rest -= 1 << bits;
		from += 1 << bits;
	}
}

/* How each reference moves as a whole: only the second one does. Section 5.9.24 */
static void
add_shift(Bits *b, const Moves *m)
{
	const int moves = m->shift.x || m->shift.y;
	add_bits(b, 0, 1);
	add_bits(b, moves, 1);
	if (moves) {
		add_bits(b, 1, 2);           /* It isn't turned. */
		add_near(b, m->shift.y, m->before.y);
		add_near(b, m->shift.x, m->before.x);
	}
	add_bits(b, 0, 5);
}

/* The start of a header if there is more than one frame. `number` counts them. The first one goes to all eight places. */
static void
add_place(Bits *b, int number, const Moves *m)
{
	add_bits(b, 0, 1);           /* not one of the frames before */
	add_bits(b, number > 0, 2);
	add_bits(b, 1, 1);           /* it is shown, */
	if (number)
		add_bits(b, 0, 1);   /* and needs others. */
	add_bits(b, 0, 1);           /* Probabilities adapt. */
	/* With palettes, and only with whole vectors if nothing moves by a part of a pixel */
	const int parts = number && m->parts;
	add_bits(b, 2 + !parts, 2);
	add_bits(b, 0, 1);           /* in the size of the sequence */
	if (!number) {
		add_bits(b, 0, 2);   /* The same when it is shown. No copies of other blocks */
		return;
	}
	add_bits(b, 0, 3);           /* with the probabilities of the last frame, */
	add_bits(b, 1 << m->place, 8);
	for (int i = 0; i < 7; i++)
		add_bits(b, i == 2 ? m->earlier : m->last, 3);
	add_bits(b, 0, 1);           /* the same size when it is shown */
	if (parts)
		add_bits(b, 0, 1);   /* no steps of 1 / 8, */
	add_bits(b, 0, 1 + 2 + 1);   /* and always the usual filter for them */
}

/* `number` is 0 for a still picture and the first one of an animation, where nothing moves. */
static Bits
frame_header(const Av1Settings *s, int number, int quantizer, const Weights *w, const Filters *f, const Moves *m)
{
	Bits b = { 0 };
	const int colors = !s->alpha;
	if (s->animated) {
		add_place(&b, number, m);
		add_bits(&b, 0, 1);  /* The next frame goes on with these probabilities. */
	}
	else {
		add_bits(&b, 0, 1);  /* probabilities adapt */
		add_bits(&b, 2, 2);  /* with palettes, and no whole vectors, which there aren't */
		add_bits(&b, 0, 1);  /* it is shown in its own size */
		add_bits(&b, 0, 1);  /* no copies of other blocks */
	}
	const int across = (s->width + SIDE - 1) / SIDE, down = (s->height + SIDE - 1) / SIDE;
	const int tiles = tile_side(s->width) < s->width;
	add_bits(&b, 1, 1);          /* as few tiles as possible, with the same width */
	add_bits(&b, 0, (across > 1) + (down > 1));
	if (tiles) {
		add_bits(&b, 0, 1);
		add_bits(&b, 3, 2);  /* their sizes have 4 bytes */
	}
	add_bits(&b, quantizer, 8);
	add_bits(&b, 0, 1);
	for (int i = 0; i < 2 && colors; i++) {
		const int more = quantizer ? i ? w->others : w->first : 0;
		add_bits(&b, more != 0, 1);
		if (more)
			add_bits(&b, more & 127, 7);
	}
	add_bits(&b, quantizer > 0, 1);
	if (quantizer) {
		add_bits(&b, w->luma, 4);
		add_bits(&b, w->colors, 4);
	}
	if (number)
		add_segments(&b, m);
	else
		add_bits(&b, 0, 1);  /* no segments */
	if (quantizer) {
		add_bits(&b, 1, 1);      /* superblocks have quantizers of their own, */
		add_bits(&b, LOG_OF_STEP, 2);
		add_bits(&b, 0, 1);      /* but the same filters. */
		add_bits(&b, f->edges, 6);
		add_bits(&b, f->edges, 6);
		if (f->edges && colors) {
			add_bits(&b, f->edges, 6);
			add_bits(&b, f->edges, 6);
		}
		add_bits(&b, 0, 4);      /* not sharper, and the same for all modes */
		if (!s->animated) {
			add_bits(&b, f->damping - 3, 2);
			add_bits(&b, 0, 2); /* the same everywhere */
			add_bits(&b, f->luma, 6);
			if (colors)
				add_bits(&b, f->colors, 6);
		}
		add_bits(&b, !SEARCHED(s), 1); /* whether blocks choose the size of their transforms, or always take the largest one */
	}
	if (number)
		add_bits(&b, 0, 1);  /* one frame for each prediction */
	add_bits(&b, 0, 1);          /* all types of transforms */
	if (number)
		add_shift(&b, m);
	b.count = (b.count + 7) & ~7;
	return b;
}

/* A size with 7 bits in each byte. It gets at least `least` ones. */
static int
put_size(uint8_t *to, size_t size, int least)
{
	int n = 0;
	for (; size > 127 || n < least - 1; size >>= 7)
		to[n++] = size | 128;
	to[n++] = size;
	return n;
}

/* A unit of the bitstream, section 5.3. If more follows its header, there is
 * room for the size of both in `later` bytes. */
static size_t
put_unit(uint8_t *to, int type, const Bits *header, int later)
{
	const size_t bytes = (header->count + 7) / 8;
	size_t n = 0;
	to[n++] = type << 3 | 2;
	n += put_size(to + n, bytes, later);
	memcpy(to + n, header->bytes, bytes);
	return n + bytes;
}

#pragma clang attribute pop
