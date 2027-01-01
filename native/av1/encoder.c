/* Pictures of AV1. See encoder.h. */
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include "encoder.h"
#include "encoder-blocks.h"
#include "encoder-colors.h"
#include "encoder-exact.h"
#include "encoder-fourths.h"
#include "encoder-headers.h"
#include "encoder-hidden.h"
#include "encoder-later.h"
#include "encoder-vectors.h"
#include "encoder-levels.h"
#include "encoder-shapes.h"
#include "encoder-sizes.h"

/* Tests look at the pixels of a superblock when it is complete. */
#ifndef AFTER_SUPERBLOCK
#define AFTER_SUPERBLOCK(a)
#endif
/* They can also choose what moves. */
#ifndef SHIFT
#define SHIFT(found) (found)
#endif
/* And they can leave something in variables that have no value yet. */
#ifndef UNKNOWN
#define UNKNOWN(x) ((void) 0)
#endif

enum {
	/* The index of a quantizer can be this much smaller or larger in a superblock, in units of STEP_OF_INDEX. */
	MOST_LESS = 6,
	MOST_MORE = 4,
	CHANGES = MOST_LESS + 1 + MOST_MORE,
	/* Symbols of a block without its levels, and those which are coded at once */
	WORDS_FOR_HEAD = 64 + 2 * WORDS_FOR_PALETTE,
	MOST_WORDS = 4096 + WORDS_FOR_TRANSFORM + WORDS_FOR_HEAD,
	/* The headers of a picture, with the size of the pixels in SIZE_BYTES */
	ROOM_FOR_HEADERS = 160,
	SIZE_BYTES = 4,
};

struct Av1 {
	Av1Settings settings;
	int lossless, planes, quantizer;
	Weights weights;
	int framed;                  /* whether all pixels at the edge of a still picture are the same, and EXACT if they are white or black */
	int drawn;                   /* 1 for a screenshot, logo or chart, see av1_is_drawn() */
	/* Each superblock has one of these quantizers, of which most are never needed. For the superblock before and this one:
	 * how far they are from that of the picture, in STEP_OF_INDEX */
	int before, change;
	uint8_t ready[CHANGES];
	Quantizer (*sets)[QUANTIZERS][SIZES];
	Filters filters;
	/* For an animation, or NULL. `number` counts the pictures before this one. */
	Later *later;
	int number;
	int width, height;           /* rounded up to a multiple of 8 */
	int x, y;                    /* of the superblock */
	int first;                   /* column of its tile */
	int right, bottom;           /* how much of it is in the picture */

	/* The last piece of the output: the part which it doesn't know yet, and the end */
	Output *out;
	uint8_t *from, *at, *end;
	int failed;                  /* no memory */
	/* The last pixels of the superblocks above, and for each plane that of the one above on the left */
	uint8_t *lines, corner[PLANES];

	Note above[AV1_SIDE / 8], left[SIDE / 8];
	/* For each 4 pixels: the sum of the levels, and whether the first one is
	 * negative (64) or positive (128). 8 of them are read at once. */
	uint8_t sums_above[PLANES][AV1_SIDE / 4 + 8], sums_left[PLANES][SIDE / 4 + 8];
	/* In this superblock, for the brightness and the colors */
	KnownColors known_above[2][SIDE / 8], known_left[2][SIDE / 8];

	uint16_t tables[8 * PROBABILITY_VECTORS] __attribute__((aligned(16)));
	Coder coder;
	Scene scene;
	Seen seen;
	PriceList prices;
	/* Blocks that were tried in many ways without a transform that leaves out a cosine, and how many more try these */
	unsigned tried;
	int others;
	/* While ways are tried, their symbols stay in `words`. `overfull` says that there wasn't enough room for them. */
	int trying, overfull;
	int price;                   /* of the last area if both ways were tried there, or -1 */
	Exact exact;
	struct Finder *search;      /* for the smallest still pictures, or NULL */
	uint32_t words[MOST_WORDS + 3]; /* price_of_words() reads the last ones, but doesn't use them. */
};

/* Make room for symbols. A carry changes all bytes after the last one which
 * isn't 255, so these have to stay together. */
static int
reserve(Av1 *a, size_t words)
{
	const size_t need = SYMBOL_BYTES * words + CODER_SPARE;
	if ((size_t) (a->end - a->at) >= need)
		return !a->failed;
	const uint8_t *tail = a->at;
	while (tail > a->from && *--tail == 255)
		;
	const size_t n = a->at - tail;
	size_t room;
	output_used(a->out, tail - a->from);
	uint8_t *const next = output_space(a->out, n + need, &room);
	if (!next) {
		a->failed = 1;
		return 0;
	}
	memcpy(next, tail, n);
	a->from = next;
	a->at = next + n;
	a->end = next + room;
	return 1;
}

/* Code all symbols up to `to`. Returns where the next ones go. */
STEP uint32_t *
flush(Av1 *a, const uint32_t *to)
{
	if (a->trying) {
		a->overfull = 1;
		return a->words;
	}
	if (reserve(a, to - a->words))
		a->at = code_symbols(&a->coder, a->tables, a->words, to, a->at);
	return a->words;
}

/* The next blocks only need to know this about a mode. */
static const uint8_t mode_groups[MODES] = { 0, 1, 2, 3, 4, 4, 4, 4, 3, 0, 1, 2, 0 };

/* Modes with a direction can be turned by up to 3 steps. */
INLINE uint32_t *
put_angle(uint32_t *to, int mode, int steps)
{
	return mode != FLAT && mode <= LAST_DIRECTION ? put(to, AT_ANGLE + mode - 1, 3 + steps, 7) : to;
}

/* Whether a block has palettes, and their pixels. x and y are in 8 pixels. */
STEP uint32_t *
put_palettes(Av1 *a, uint32_t *to, const Block *b, int x, int y, int context)
{
	static const KnownColors none;
	for (int i = 0; i < 1 + (a->planes > 1); i++) {
		const Palette *const p = b->palettes[i];
		if ((i ? b->color_mode : b->mode) != FLAT)
			continue;
		to = put(to, i ? AT_PALETTE_COLOR + !!b->palettes[0] : AT_PALETTE + 3 * (b->log - 3) + context, !!p, 2);
		if (p)
			to = put_palette(to, p, i, b->log, y ? &a->known_above[i][x] : &none, a->x > a->first || x ? &a->known_left[i][y] : &none);
	}
	for (int i = 0; i < 2; i++) {
		KnownColors now = { 0 };
		if (b->palettes[i]) {
			to = put_pixels(to, b->palettes[i], i, i ? NULL : b->large);
			now.count = b->palettes[i]->count;
			memcpy(now.colors, b->palettes[i]->colors[0], MOST_COLORS);
		}
		for (int k = 0; k < 1 << (b->log - 3); k++)
			a->known_above[i][x + k] = a->known_left[i][y + k] = now;
	}
	return to;
}

/* A number below `count` if another one is likely: that one is 0, those closest to it on both sides are next, and all others follow. This
 * is the inverse of neg_deinterleave() in section 5.11.9. */
INLINE int
number_near(int x, int likely, int count)
{
	const int distance = abs(x - likely), room = at_most(likely, count - 1 - likely);
	if (distance <= room)
		return 2 * distance - (x > likely);
	return 2 * likely < count ? x : count - 1 - x;
}

/* The kind of a block in a later frame, section 5.11.9. Which number it has there depends on the kinds next to it. */
STEP uint32_t *
put_kind(Av1 *a, uint32_t *to, enum Kind kind, int x, int y, int log)
{
	const int columns = a->later->columns, across = at_most(1 << log, a->width - a->x - x) / 8, down = at_most(1 << log, a->height - a->y - y) / 8;
	uint8_t *const at = a->later->kinds + ((a->y + y) / 8 + 1) * columns + (a->x + x) / 8 + 1;
	const int has_left = a->x + x > a->first, above = at[-columns], left = has_left ? at[-1] : 0, corner = has_left ? at[-columns - 1] : 0;
	const int likely = !above ? left : !left || corner == above ? above : left;
	const int context = !corner ? 0 : corner == above && corner == left ? 2 : corner == above || corner == left || above == left;
	const int number = number_of_kind(kind, a->later->guides != NULL);
	for (int i = 0; i < down; i++)
		memset(at + i * columns, number + 1, across);
	return put(to, AT_SEGMENT + 2 * context, number_near(number, likely ? likely - 1 : 0, a->later->kinds_used), 8);
}

/* The quantizer of this superblock, as a difference from the last one. Section 5.11.35 */
STEP uint32_t *
put_change(Av1 *a, uint32_t *to)
{
	const int more = a->change - a->before, size = abs(more);
	a->before = a->change;
	to = put(to, AT_CHANGE, at_most(size, 3), 4);
	if (size > 2) {
		const int bits = 31 - __builtin_clz(size - 1);
		to = put_bits(put_bits(to, bits - 1, 3), size - 1 - (1 << bits), bits);
	}
	if (size)
		*to++ = nth(BIT_WORD, more < 0);
	return to;
}

/* The vector of a block, if it has one of its own. Later ones need to know where each block comes from. */
STEP uint32_t *
put_track(Av1 *a, uint32_t *to, enum Kind kind, int x, int y, int log)
{
	static const uint8_t from[ALL_KINDS] = { [OWN] = FROM_ITSELF, [CHANGED] = FROM_LAST, [SAME] = FROM_LAST, [MOVED] = FROM_SHIFTED, [BACK] = FROM_EARLIER, [GUIDED] = FROM_LAST };
	Later *const l = a->later;
	Guides *const g = l->guides;
	const int columns = a->width / 8, left = a->x + x, top = a->y + y;
	Track t = { .from = from[kind], .log = log };
	if (kind == MOVED)
		t.vector = (Vector) { 2 * l->shift.x, 2 * l->shift.y };
	if (kind == GUIDED) {
		t.vector = g->vectors[y + x / 8];
		g->found += 1 << 2 * (log - 3);
		to = put_vector(to, &(Field) { g->tracks, a->width / 4, a->height / 4 }, t.vector, left, top, log, l->parts, &t.is_new);
	}
	const int across = at_most(1 << log, a->width - left) / 8, down = at_most(1 << log, a->height - top) / 8;
	for (int i = 0; i < down; i++)
		for (int k = 0; k < across; k++)
			g->tracks[(top / 8 + i) * columns + left / 8 + k] = t;
	return to;
}

/* How a block of a later frame with a difference is split into transforms, section 5.11.17 */
INLINE uint32_t *
put_parts(uint32_t *to, const Block *b, const Note *above, const Note *left)
{
	const int log = b->log;
	to = put(to, AT_PARTS_LATER + 3 * (5 - log) + (above[0].rest < log) + (left[0].rest < log), b->split || b->parted, 2);
	for (int i = 0; i < 4 && b->parted; i++) {
		const int up = i > 1 ? b->quartered[i - 2] : above[i].rest < 3, before = i & 1 ? b->quartered[i - 1] : left[i / 2].rest < 3;
		to = put(to, AT_PARTS_INSIDE + up + before, b->quartered[i], 2);
	}
	return to;
}

/* How much the colors follow the brightness, section 5.11.45. One of both factors isn't 0. */
STEP uint32_t *
put_factors(uint32_t *to, const int factors[2])
{
	const int u = factors[0], v = factors[1];
	const int sign_u = !u ? 0 : u < 0 ? 1 : 2, sign_v = !v ? 0 : v < 0 ? 1 : 2;
	to = put(to, AT_LUMA_SIGNS, 3 * sign_u + sign_v - 1, 8);
	if (u)
		to = put(to, AT_LUMA_FACTOR + 4 * (3 * (sign_u - 1) + sign_v), abs(u) - 1, 16);
	if (v)
		to = put(to, AT_LUMA_FACTOR + 4 * (3 * (sign_v - 1) + sign_u), abs(v) - 1, 16);
	return to;
}

/* Section 5.11.5, 5.11.7 and 5.11.18 */
INLINE uint32_t *
put_head(Av1 *a, uint32_t *to, const Block *b, enum Kind kind, Note above, Note left, int skip, int x, int y)
{
	const int log = b->log;
	if (a->number)
		to = put_kind(a, to, kind, x, y, log);
	if (kind != SAME)
		to = put(to, AT_SKIP + above.skip[0] + left.skip[0], skip, 2);
	if (!a->lossless && !x && !y && (!skip || log < 6))
		to = put_change(a, to);
	if (a->number && a->later->guides && a->later->guides->used)
		to = put_track(a, to, kind, x, y, log);
	if (kind != OWN) {
		if (!skip && !a->lossless)
			to = put_parts(to, b, a->above + (a->x + x) / 8, a->left + y / 8);
		for (int i = 0; i < 2; i++)
			for (int k = 0; k < 1 << (log - 3); k++)
				a->known_above[i][x / 8 + k].count = a->known_left[i][y / 8 + k].count = 0;
		return to;
	}
	to = put(to, a->number ? AT_MODE_LATER + 2 * at_most(log - 2, 3) : AT_MODE + 2 * (5 * above.mode[0] + left.mode[0]), b->mode, MODES);
	to = put_angle(to, b->mode, b->steps);
	if (a->planes > 1) {
		const int luma = !a->lossless;
		to = put(to, (luma ? AT_COLOR_MODE_LUMA : AT_COLOR_MODE) + 2 * b->mode, b->color_mode, MODES + luma);
		if (b->color_mode == FROM_LUMA)
			to = put_factors(to, b->factors);
		else
			to = put_angle(to, b->color_mode, b->color_steps);
	}
	to = put_palettes(a, to, b, x / 8, y / 8, above.palette + left.palette);
	if (!a->lossless) {
		const int context = (above.transform >= log) + (left.transform >= log);
		to = log == 3 ? put(to, AT_DEPTH8 + context, b->split, 2) : put(to, AT_DEPTH16 + 3 * (log - 4) + context, b->split, 3);
	}
	return to;
}

/* The first `bytes` of 8 bytes */
INLINE uint64_t
first_bytes(int bytes)
{
	return ~(uint64_t) 0 >> (64 - 8 * bytes);
}

INLINE void
replace_bytes(uint8_t *at, uint64_t mask, uint64_t all)
{
	uint64_t x;
	memcpy(&x, at, 8);
	x = (x & ~mask) | (all & mask);
	memcpy(at, &x, 8);
}

/* The symbols of one transform with a side of 2^log. `small` says that its
 * block is larger. */
INLINE uint32_t *
put_transform(Av1 *a, uint32_t *to, const Block *b, enum Kind kind, int plane, int number, int x, int y, int log, int small)
{
	const int16_t *const levels = a->scene.levels[plane] + 16 * number;
	const int end = b->ends[plane][number], transform = plane ? COSINES : b->transforms[number];
	const uint64_t mask = first_bytes(1 << (log - 2)), ones = 0x0101010101010101;
	uint8_t *const above = a->sums_above[plane] + ((a->x >> (plane ? a->scene.halved : 0)) + x) / 4, *const left = a->sums_left[plane] + y / 4;
	uint64_t up, before;
	memcpy(&up, above, 8);
	memcpy(&before, left, 8);
	up &= mask;
	before &= mask;
	const Words *const w = &words_for[log - 2][plane > 0];
	int context = 0;
	if (plane)
		context = 7 + !!up + !!before + 3 * small;
	else if (small) {
		int p = up & 63, q = before & 63;
		/* 8 pixels have two sums. */
		if (log == 3) {
			p = p > (int) (up >> 8 & 63) ? p : (int) (up >> 8 & 63);
			q = q > (int) (before >> 8 & 63) ? q : (int) (before >> 8 & 63);
		}
		const int most = p > q ? p : q, least = p < q ? p : q;
		context = !most ? 1 : !least ? 2 + (most > 3) : most <= 3 ? 4 : least <= 3 ? 5 : 6;
	}
	*to++ = nth(in_table(w->zero, context), !end);
	int summary = 0;
	if (end) {
		if (!plane && !a->lossless && kind != OWN)
			to = log < 4 ? put(to, AT_TYPE_LATER + 4 * (log - 2), 7, 16) : log == 4 ? put(to, AT_TYPE_LATER16, 3, 12) : put(to, AT_TYPE_LATER32, 1, 2);
		else if (!plane && !a->lossless && log < 5)
			to = log < 4 ? put(to, AT_TYPE + 13 * (log - 2) + b->mode, numbers_of_transforms[transform], 7) : put(to, AT_TYPE16 + 26 + b->mode, 1, 5);
		const int signs = __builtin_popcountll((up >> 7 & ones) | (before >> 6 & (ones << 1))) -
			__builtin_popcountll((up >> 6 & ones) | (before >> 5 & (ones << 1)));
		const uint32_t sign = in_table(WORD(AT_DC_SIGN + 3 * (plane > 0), 2), signs < 0 ? 1 : signs > 0 ? 2 : 0);
		int sum = 0;
		to = !is_lines(transform) ? put_levels(to, levels, log, w, end, sign, &sum) :
			log == 2 ? put_lines4(to, levels, &words_for_lines[0], end, sign, &sum) : put_lines8(to, levels, &words_for_lines[1], end, sign, &sum);
		summary = sum | (!levels[0] ? 0 : levels[0] < 0 ? 64 : 128);
	}
	replace_bytes(above, mask, summary * ones);
	replace_bytes(left, mask, summary * ones);
	return to;
}

/* All symbols of a block that is coded. If nothing is left of the difference from the last frame, it's the same. */
STEP uint32_t *
put_block(Av1 *a, uint32_t *to, const Block *b, enum Kind kind, int x, int y)
{
	const int log = b->log;
	Note *const above = a->above + (a->x + x) / 8, *const left = a->left + y / 8;
	int any = 0;
#pragma clang loop unroll(full)
	for (int plane = 0; plane < PLANES; plane++) {
#pragma clang loop unroll(full)
		for (int i = 0; i < 4; i++)
			any |= b->ends[plane][i];
	}
	for (int i = 4; i < MOST_PARTS && b->parted; i++)
		any |= b->ends[LUMA][i];
	if (!any && kind == CHANGED)
		kind = SAME;
	to = put_head(a, to, b, kind, *above, *left, !any, x, y);
	const int transform = b->split && (any || kind == OWN) ? 2 : log, group = mode_groups[b->mode];
	for (int i = 0; i < 1 << (log - 3); i++)
		above[i] = left[i] = (Note) { { !any, !any }, { group, group }, log, kind == OWN ? transform : log, transform, !!b->palettes[0] };
	for (int i = 0; i < 2 && b->parted && any; i++) {
		above[i].rest = 3 - b->quartered[2 + i];
		left[i].rest = 3 - b->quartered[2 * i + 1];
	}
	for (int plane = 0; plane < a->planes; plane++) {
		const int halved = plane ? a->scene.halved : 0;
		if (!any) {
			uint8_t *const over = a->sums_above[plane] + ((a->x + x) >> halved) / 4, *const beside = a->sums_left[plane] + (y >> halved) / 4;
			for (int i = 0; i < 1 << (log - halved - 2); i++)
				over[i] = beside[i] = 0;
			continue;
		}
		if (!plane && b->parted) {
			/* In the order of the quarters, with 4 pixels for each number */
			for (int i = 0; i < MOST_PARTS; i += b->quartered[i / 4] ? 1 : 4) {
				if (to - a->words > MOST_WORDS - WORDS_FOR_TRANSFORM)
					to = flush(a, to);
				to = put_transform(a, to, b, kind, LUMA, i, x + across_of(i) / 2, y + down_of(i) / 2, 3 - b->quartered[i / 4], 1);
			}
			continue;
		}
		const int small = b->split > (plane > 0);
		for (int i = 0; i < (small ? 4 : 1); i++) {
			if (to - a->words > MOST_WORDS - WORDS_FOR_TRANSFORM)
				to = flush(a, to);
			to = put_transform(a, to, b, kind, plane, i, (x >> halved) + (i & 1) * 4, (y >> halved) + (i >> 1) * 4, small ? 2 : log - halved, small);
		}
	}
	return to;
}

/* Code the brightness of 8 x 8 pixels in the best of many ways. Returns 0 if there is none that costs less than `most`. */
STEP int
find_way(Av1 *a, Block *b, uint8_t *at, int x, int y, int number, int most)
{
	Scene *const s = &a->scene;
	const Plan *const p = &s->plan;
	/* Where the last blocks had only cosines and sines, the other transforms are tried in some of them. */
	const int others = a->drawn || a->others > 0 || !(++a->tried & 7);
	Trial t = { .tables = a->tables, .prices = &a->prices, .q = s->quantizers, .kinds = !others ? 2 : p->search->thorough ? 7 : 5, .drawn = a->drawn,
		.most = most, .no_above = !b->has_above, .no_left = !b->has_left };
	b->around = around_of(p, at, x, y, 8);
	prepare_price_list(&a->prices, a->tables, t.kinds > 2);
	Way ways[2];
	const int context = AT_MODE + 2 * (5 * a->above[(a->x + x) / 8].mode[0] + a->left[y / 8].mode[0]);
	const Way *const w = try_block(&t, at, &p->known[number], context, &b->around, p->search, ways, s->levels[LUMA]);
	if (!w)
		return 0;
	b->split = w->split;
	b->mode = w->guess.mode;
	b->steps = w->guess.steps;
	b->angle = w->guess.number < 0 ? 0 : all_angles[w->guess.number];
	int other = 0;
	for (int i = 0; i < 4; i++) {
		b->ends[LUMA][i] = w->ends[i];
		b->transforms[i] = w->transforms[i];
		other |= w->transforms[i] >= PLAIN;
	}
	if (other)
		a->others = at_most(a->others + MORE_OTHERS, MOST_OTHERS);
	else if (others && a->others)
		a->others--;
	if (a->planes > 1)
		forward8(at, s->seen);
	return 1;
}

/* Code the brightness of a block as its plan says. */
STEP void
code_brightness(Av1 *a, Block *b, uint8_t *const at[PLANES], int x, int y, int log, int number)
{
	Scene *const s = &a->scene;
	const Plan *const p = &s->plan;
	b->split = log == 3 && p->parts[number] == SPLIT;
	b->angle = log == 3 ? p->angle8[number] : log == 4 ? p->angle16[number / 4] : 0;
	if (b->angle)
		b->around = around_of(p, at[LUMA], x, y, 1 << log);
	const Palette *const palette = log == 3 && p->parts[number] == WITH_PALETTE ? &p->palettes[number] : NULL;
	/* The plan compares palettes only with quick estimates of other ways. */
	const int tried = log == 3 && p->known[number].tried && (!palette || a->drawn);
	if (tried && find_way(a, b, at[LUMA], x, y, number, palette ? palette->cost : MOST_COST))
		;
	else if (palette) {
		b->palettes[0] = palette;
		fill_palette(palette, at[LUMA], 1);
		forward8(at[LUMA], s->seen);
	}
	else if (log == 4 && p->has_large[number / 4]) {
		b->large = &p->large_palettes[number / 4];
		b->palettes[0] = &b->large->list;
		b->angle = 0;
		fill_large_palette(b->large, at[LUMA], 1);
		forward16(at[LUMA], s->seen);
	}
	else if (b->split)
		code_split(s, b, at[LUMA], p->of4[number]);
	else if (b->angle)
		code_slanted(s, b, at[LUMA], log == 3 ? p->of8[number] : p->of16[number / 4], log);
	else if (log == 3)
		code_whole8(s, b, at[LUMA], p->of8[number]);
	else if (log == 4)
		code_whole16(s, b, at[LUMA], p->of16[number / 4]);
	else
		code_whole32(s, b, at[LUMA], p->of32);
}

/* ---- The edge of a picture with one color ----
 *
 * See code_ground(). Blocks at the edge can also have other colors on the inside, whose errors would reach the edge. */

/* Whether the pixel at u, v of a block with 8 x 8 pixels, or 4 x 4 colors if they are halved, is at the edge of the picture */
INLINE int
is_edge_pixel(const Av1 *a, int x, int y, int u, int v, int halved)
{
	const int column = ((a->x + x) >> halved) + u, row = ((a->y + y) >> halved) + v;
	return !column || !row || column == (a->settings.width - 1) >> halved || row == (a->settings.height - 1) >> halved;
}

/* Whether the pixels of a block at the edge of the picture differ from the source in the planes from `first` to before `end` */
STEP int
is_edge_stained(const Av1 *a, uint8_t *const at[PLANES], uint8_t source[PLANES][8 * PITCH], int first, int end, int x, int y)
{
	for (int k = first; k < end; k++) {
		const int halved = k ? a->scene.halved : 0;
		for (int v = 0; v < 8 >> halved; v++)
			for (int u = 0; u < 8 >> halved; u++)
				if (at[k][v * PITCH + u] != source[k][v * PITCH + u] && is_edge_pixel(a, x, y, u, v, halved))
					return 1;
	}
	return 0;
}

/* A palette for the brightness of a block at the edge which has the color of the edge, and others for about the same colors if there are too many.
 * Returns 0 for a single color. */
STEP int
find_edge_palette(const Av1 *a, Palette *p, const uint8_t *source, int x, int y)
{
	find_palette(p, source, 0);
	for (int width = 3; !p->count; width *= 2)
		find_palette(p, source, width);
	for (int i = 0; i < 64; i++)
		if (is_edge_pixel(a, x, y, i % 8, i / 8, 0))
			p->colors[0][((const uint8_t *) p->places)[i]] = source[i / 8 * PITCH + i % 8];
	return p->count > 1;
}

/* The filters between blocks reach 6 pixels far. So if the last block of a row or column has less in the picture, the one before it counts as the edge, too.
 * This is how many pixels the last one has then, or 0. */
INLINE int
within_end(int side)
{
	return side % 8 < 7 ? side % 8 : 0;
}

INLINE int
is_at_edge(const Av1 *a, int x, int y, int side)
{
	const int right = a->settings.width - within_end(a->settings.width), bottom = a->settings.height - within_end(a->settings.height);
	return a->framed && (a->x + x == 0 || a->y + y == 0 || a->x + x + side >= right || a->y + y + side >= bottom);
}

/* Code 8 x 8 pixels again with palettes that have the color of the edge, where the first way changed that. Returns 0 if there are none. */
STEP int
code_edge_again(Av1 *a, Block *b, uint8_t *const at[PLANES], uint8_t source[PLANES][8 * PITCH], int x, int y, int number)
{
	Scene *const s = &a->scene;
	Palette *const palettes = s->palettes;
	int again[2] = { 0 };
	if (is_edge_stained(a, at, source, LUMA, BLUE, x, y))
		again[0] = find_edge_palette(a, &palettes[0], source[LUMA], x, y);
	if (a->planes > 1 && !s->halved && is_edge_stained(a, at, source, BLUE, PLANES, x, y)) {
		find_pairs(&palettes[1], source[BLUE], source[RED]);
		again[1] = palettes[1].count > 1;
	}
	if (!again[0] && !again[1])
		return 0;
	*b = (Block) { .log = 3, .has_above = b->has_above, .has_left = b->has_left };
	for (int k = 0; k < a->planes; k++)
		copy_block(at[k], source[k], 8 >> (k ? s->halved : 0));
	if (again[0]) {
		b->palettes[0] = &palettes[0];
		fill_palette(&palettes[0], at[LUMA], 1);
		forward8(at[LUMA], s->seen);
	}
	else
		code_brightness(a, b, at, x, y, 3, number);
	if (again[1])
		b->palettes[1] = &palettes[1];
	else if (a->planes > 1)
		code_colors(s, b, at, x, y);
	return 1;
}

/* Whether a large block at the edge keeps its color. Others are divided until the blocks there have 8 x 8 pixels: errors of what is on the inside can't
 * reach the edge then, and each of them can go on from the one before. White and black are always exact that way. Other colors can be between two steps
 * of the quantizer, which smaller blocks don't change. */
STEP int
keeps_edge(Av1 *a, int x, int y, int log)
{
	uint8_t *at[PLANES];
	Block b = { .log = log, .has_above = a->y + y > 0, .has_left = a->x + x > a->first };
	find_planes(&a->scene, x, y, at);
	for (int k = 0; k < a->planes; k++)
		if (!is_filled(at[k], 1 << log >> (k ? a->scene.halved : 0), *at[k]))
			return 0;
	return a->framed < EXACT || code_ground(&a->scene, &b, at, a->planes) == a->planes;
}

/* Code a block of the plan, where its number is that of its first 8 x 8 pixels. */
STEP uint32_t *
code_block(Av1 *a, uint32_t *to, int x, int y, int log, int number)
{
	Scene *const s = &a->scene;
	uint8_t *at[PLANES];
	find_planes(s, x, y, at);
	if (a->number && a->later->kind[number] != OWN) {
		const enum Kind kind = a->later->kind[number];
		Block b = { .log = log };
		if (code_change(s, a->later, &b, at, a->planes, number, kind))
			return put_block(a, to, &b, kind, x, y);
	}
	Block b = { .log = log, .has_above = a->y + y > 0, .has_left = a->x + x > a->first };
	if (a->framed) {
		const int done = code_ground(s, &b, at, a->planes);
		if (done && done < a->planes)
			code_colors(s, &b, at, x, y);
		if (done)
			return put_block(a, to, &b, OWN, x, y);
	}
	uint8_t source[PLANES][8 * PITCH];
	const int edge = log == 3 && is_at_edge(a, x, y, 8);
	for (int k = 0; k < a->planes && edge; k++)
		copy_block(source[k], at[k], 8 >> (k ? s->halved : 0));
	code_brightness(a, &b, at, x, y, log, number);
	if (a->planes > 1)
		code_colors(s, &b, at, x, y);
	if (edge)
		code_edge_again(a, &b, at, source, x, y, number);
	return put_block(a, to, &b, OWN, x, y);
}

/* An area without a loss: a block that doesn't need anything but its modes, or
 * 8 x 8 pixels */
STEP uint32_t *
code_block_exactly(Av1 *a, uint32_t *to, int x, int y, int log, int predictions)
{
	Scene *const s = &a->scene;
	Block b = { .log = log, .split = 2 };
	b.mode = predictions & LUMA_FROM_ABOVE ? FROM_ABOVE : FROM_LEFT;
	b.color_mode = predictions & COLORS_FROM_ABOVE ? FROM_ABOVE : FROM_LEFT;
	const int has_above = a->y + y > 0, has_left = a->x + x > a->first;
	uint8_t *at[PLANES];
	int own = COST_OF_BLOCK;
	find_planes(s, x, y, at);
	for (int i = 0; i < 1 + (a->planes > 1); i++) {
		if (predictions & (i ? COLORS_PREDICTED : LUMA_PREDICTED))
			continue;
		Palette *const p = &s->palettes[i];
		if (i)
			find_pairs(p, at[BLUE], at[RED]);
		else
			find_palette(p, at[LUMA], 0);
		int cost = p->count > 1 ? p->cost - (COST_OF_OTHER - COST_OF_EXACT_OTHER) * p->others : INT32_MAX;
		int mode = code_exactly(at + i, 1 + i, has_above, has_left, &cost, s->levels + i, b.ends + i);
		own += cost;
		if (mode < 0) {
			mode = FLAT;
			b.palettes[i] = p;
		}
		*(i ? &b.color_mode : &b.mode) = mode;
	}
	if (a->number && log == 3) {
		enum Kind kind = OWN;
		for (int i = 0; i < 3; i++) {
			const enum Kind new = i == 2 ? BACK : i ? MOVED : CHANGED;
			if ((i == 1 && !a->later->moves) || (i == 2 && !a->later->has_back))
				continue;
			vec waves[PLANES][8];
			int change = COST_OF_EXACT_CHANGE;
			for (int k = 0; k < a->planes; k++)
				change += exact_change(at[k], source_of(a->later, k, new, log) + (at[k] - s->pixels[k]), waves[k]);
			if (change >= own)
				continue;
			own = change;
			kind = new;
			b = (Block) { .log = log, .split = 2 };
			for (int k = 0; k < a->planes; k++)
				keep_exact(waves[k], s->levels[k], b.ends[k]);
		}
		return put_block(a, to, &b, kind, x, y);
	}
	return put_block(a, to, &b, OWN, x, y);
}

/* Section 5.11.4: whether an area is split into four */
STEP uint32_t *
put_split(Av1 *a, uint32_t *to, int x, int y, int log, int split)
{
	const int half = 1 << log >> 1, columns = x + half < a->right, rows = y + half < a->bottom;
	const int context = 2 * (a->left[y / 8].side < log) + (a->above[(a->x + x) / 8].side < log);
	const int at = AT_SPLIT16 + 2 * (4 * (log - 4) + context);
	if (log == 3)
		return put(to, AT_SPLIT8 + context, split ? 3 : 0, 4);
	if (columns && rows)
		return put(to, at, split ? 3 : 0, 10);
	if (!columns && !rows)
		return to;
	/* One bit with the probability of all kinds that split the side */
	to = flush(a, to);
	uint16_t *const table = a->tables + 8 * at;
	static const uint8_t kinds[2][6] = { { 1, 3, 4, 5, 6, 8 }, { 2, 3, 4, 6, 7, 9 } };
	int sum = 0;
	for (int i = 0; i < 6; i++) {
		const int kind = kinds[columns][i];
		sum += table[kind] - table[kind + 1];
	}
	uint16_t only[8] __attribute__((aligned(16))) = { COUNTER, sum };
	const uint32_t word = nth(WORD(0, 2), 1);
	if (reserve(a, 1))
		a->at = code_symbols(&a->coder, only, &word, &word + 1, a->at);
	return to;
}

/* Put the pixels of the last frame into the superblock. */
STEP void
copy_last(Av1 *a, int x, int y, int log, enum Kind kind)
{
	uint8_t *at[PLANES];
	find_planes(&a->scene, x, y, at);
	for (int k = 0; k < a->planes; k++) {
		const int side = 1 << (log - (k ? a->scene.halved : 0));
		copy_block(at[k], source_of(a->later, k, kind, log) + (at[k] - a->scene.pixels[k]), side);
	}
}

/* Is the superblock as it was, with all blocks copies of the same place? Then nobody needs its pixels, except for those at two edges. */
INLINE int
is_kept(const Av1 *a)
{
	return a->number && !~a->later->same && !a->later->moves;
}

STEP uint32_t *code_area(Av1 *a, uint32_t *to, int x, int y, int log, int number);

/* Keep what coding an area of the superblock changes, or go back to that. */
STEP void
keep_area(Av1 *a, Before *k, int x, int y, int log, int back)
{
	uint8_t *at[PLANES];
	find_planes(&a->scene, x, y, at);
#define KEEP(kept, now, bytes) copy_there_or_back(kept, now, bytes, back)
	const int places = 1 << (log - 3);
	KEEP(k->above, a->above + (a->x + x) / 8, places * sizeof(Note));
	KEEP(k->left, a->left + y / 8, places * sizeof(Note));
	for (int i = 0; i < 2; i++) {
		KEEP(k->known_above[i], a->known_above[i] + x / 8, places * sizeof(KnownColors));
		KEEP(k->known_left[i], a->known_left[i] + y / 8, places * sizeof(KnownColors));
	}
	for (int i = 0; i < a->planes; i++) {
		const int halved = i ? a->scene.halved : 0, n = 1 << log >> halved;
		KEEP(k->sums_above[i], a->sums_above[i] + ((a->x + x) >> halved) / 4, n / 4);
		KEEP(k->sums_left[i], a->sums_left[i] + (y >> halved) / 4, n / 4);
		if (back)
			copy_square(at[i], PITCH, k->pixels[i], n, n);
		else
			copy_square(k->pixels[i], n, at[i], PITCH, n);
	}
	KEEP(&k->before, &a->before, sizeof(int));
#undef KEEP
	k->side = 1 << log;
}

/* Code an area of the superblock as one block. */
STEP uint32_t *
code_as_one(Av1 *a, uint32_t *to, int x, int y, int log, int number)
{
	if (to - a->words > MOST_WORDS - WORDS_FOR_TRANSFORM - WORDS_FOR_HEAD)
		to = flush(a, to);
	return code_block(a, put_split(a, to, x, y, log, 0), x, y, log, number);
}

/* Number i of four blocks with 4 x 4 pixels, at x, y of the superblock. If colors are halved, only the last one has them, for all four. */
STEP uint32_t *
put_fourth(Av1 *a, uint32_t *to, const Block *b, int i, int x, int y)
{
	Note *const above = a->above + (a->x + x) / 8, *const left = a->left + y / 8;
	const int u = i & 1, v = i >> 1, halved = a->scene.halved, planes = halved && i < 3 ? 1 : a->planes;
	const int skip = !b->ends[LUMA][0] && !b->ends[BLUE][0] && !b->ends[RED][0];
	to = put(to, AT_SKIP + above->skip[u] + left->skip[v], skip, 2);
	if (!x && !y)
		to = put_change(a, to);
	to = put(to, AT_MODE + 2 * (5 * above->mode[u] + left->mode[v]), b->mode, MODES);
	if (planes > 1) {
		to = put(to, AT_COLOR_MODE_LUMA + 2 * b->mode, b->color_mode, MODES + 1);
		if (b->color_mode == FROM_LUMA)
			to = put_factors(to, b->factors);
	}
	above->skip[u] = left->skip[v] = skip;
	above->mode[u] = left->mode[v] = mode_groups[b->mode];
	for (int k = 0; k < planes; k++) {
		const int half = k && halved;
		if (skip)
			a->sums_above[k][((a->x + x) >> half) / 4] = a->sums_left[k][(y >> half) / 4] = 0;
		else
			to = put_transform(a, to, b, OWN, k, 0, x >> half, y >> half, 2, 0);
	}
	return to;
}

/* Code 8 x 8 pixels as four blocks. Returns NULL if the fast functions can't do that. */
STEP uint32_t *
code_fourths(Av1 *a, uint32_t *to, int x, int y)
{
	Scene *const s = &a->scene;
	const int has_above = a->y + y > 0, has_left = a->x + x > a->first, columns = (a->x + x) / 8;
	uint8_t *corner[PLANES];
	Guess list[MOST_FOR_FOURTH];
	vec done[4];
	find_planes(s, x, y, corner);
	Trial t = { .tables = a->tables, .prices = &a->prices, .q = s->quantizers, .kinds = MOST_KINDS, .no_above = !has_above, .no_left = !has_left };
	const Around around = around_of(&s->plan, corner[LUMA], x, y, 8);
	const int count = list_for_fourth(!has_above, !has_left, list);
	prepare_price_list(&a->prices, a->tables, 1);
	load_trial(&t, corner[LUMA], &around);
	if (to - a->words > MOST_WORDS - WORDS_FOR_TRANSFORM - WORDS_FOR_HEAD)
		to = flush(a, to);
	to = put_split(a, to, x, y, 3, 1);
	for (int i = 0; i < 4; i++) {
		const int u = i & 1, v = i >> 1;
		Block b = { .log = 2, .has_above = has_above || v, .has_left = has_left || u };
		uint8_t *at[PLANES];
		Guess g;
		b.ends[LUMA][0] = code_fourth(&t, done, i, AT_MODE + 2 * (5 * a->above[columns].mode[u] + a->left[y / 8].mode[v]), list, count, &g, &b.transforms[0], s->levels[LUMA]);
		if (b.ends[LUMA][0] < 0)
			return NULL;
		b.mode = g.mode;
		b.angle = g.number < 0 ? 0 : all_angles[g.number];
		for (int k = 0; k < PLANES; k++)
			at[k] = corner[k] + 4 * v * PITCH + 4 * u;
		const vec pixels = wasm_v128_xor(done[i], SPLAT8(-128));
#define STORE(row) wasm_v128_store32_lane(at[LUMA] + (row) * PITCH, pixels, row)
		STORE(0), STORE(1), STORE(2), STORE(3);
#undef STORE
		if (a->planes > 1 && !s->halved) {
			if (b.angle)
				b.around = quarter_of(&around, at[LUMA], i);
			forward(at[LUMA], s->seen, 2);
			code_colors(s, &b, at, x + 4 * u, y + 4 * v);
		}
		else if (a->planes > 1 && i == 3) {
			/* The colors are those of all 8 x 8 pixels. */
			Block all = { .log = 3, .has_above = has_above, .has_left = has_left, .mode = b.mode, .angle = b.angle, .around = around };
			code_colors(s, &all, corner, x, y);
			b.color_mode = all.color_mode;
			for (int k = 0; k < 2; k++) {
				b.factors[k] = all.factors[k];
				b.ends[BLUE + k][0] = all.ends[BLUE + k][0];
			}
		}
		to = put_fourth(a, to, &b, i, x + 4 * u, y + 4 * v);
	}
	Note *const notes[2] = { a->above + columns, a->left + y / 8 };
	for (int i = 0; i < 2; i++) {
		notes[i]->side = notes[i]->transform = notes[i]->rest = 2;
		notes[i]->palette = 0;
		a->known_above[i][x / 8].count = a->known_left[i][y / 8].count = 0;
	}
	return to;
}

/* Code 8 x 8 pixels as one block and as four, and keep the better way. */
STEP uint32_t *
code_one_or_fourths(Av1 *a, uint32_t *to, int x, int y, int number)
{
	/* Halved colors are 4 x 4, and nearly the same in both ways. Then they count later, see code_as_four(). */
	const int planes = a->scene.halved ? 1 : a->planes;
	Before before, one;
	UNKNOWN(before);
	UNKNOWN(one);
	if (!a->trying)
		to = flush(a, to);
	keep_area(a, &before, x, y, 3, 0);
	a->trying++;
	uint32_t *const middle = code_as_one(a, to, x, y, 3, number);
	const int whole = a->overfull ? 0 : price_of_words(a->tables, to, middle) + price_of_errors(&a->scene, &before, 0, planes, x, y, 3);
	uint32_t *end = NULL;
	int parts = INT_MAX;
	if (!a->overfull && whole >= LEAST_FOR_FOURTHS) {
		keep_area(a, &one, x, y, 3, 0);
		keep_area(a, &before, x, y, 3, 1);
		end = code_fourths(a, middle, x, y);
		if (end && !a->overfull)
			parts = price_of_words(a->tables, middle, end) + price_of_errors(&a->scene, &before, 0, planes, x, y, 3);
		if (whole <= parts)
			keep_area(a, &one, x, y, 3, 1);
	}
	a->trying--;
	if (a->overfull) {
		if (a->trying)
			return a->words;
		a->overfull = 0;
		keep_area(a, &before, x, y, 3, 1);
		to = code_as_one(a, to, x, y, 3, number);
		a->price = -1;
		return to;
	}
	a->price = at_most(whole, parts);
	if (whole <= parts)
		return middle;
	memmove(to, middle, (end - middle) * sizeof(*to));
	return to + (end - middle);
}

/* The same as four areas. If `source` isn't NULL, `cost` gets the price of that, and this stops when it is at least `most`. */
STEP uint32_t *
code_as_four(Av1 *a, uint32_t *to, int x, int y, int log, int number, const Before *source, int most, int *cost)
{
	const int half = 1 << log >> 1, quarter = 1 << 2 * (log - 4);
	/* The colors of 8 x 8 pixels can be 4 x 4. Then they count all together. */
	const int together = log == 4 && a->scene.halved && a->planes > 1;
	uint32_t *next = put_split(a, to, x, y, log, 1), *start = to;
	int i;
	*cost = 0;
	for (i = 0; i < 4 && *cost < most && !a->overfull; i++, start = next) {
		const int u = x + (i & 1) * half, v = y + (i >> 1) * half;
		a->price = -1;
		next = code_area(a, next, u, v, log - 1, number + i * quarter);
		if (source && !a->overfull)
			*cost += a->price >= 0 ? a->price : price_of_words(a->tables, start, next) + price_of_errors(&a->scene, source, 0, together ? 1 : a->planes, u, v, log - 1);
	}
	if (source && together && i == 4 && !a->overfull)
		*cost += price_of_errors(&a->scene, source, BLUE, a->planes, x, y, log);
	return next;
}

/* Code an area only in one way. */
STEP uint32_t *
code_as_planned(Av1 *a, uint32_t *to, int x, int y, int log, int number, int split)
{
	int cost;
	to = split ? code_as_four(a, to, x, y, log, number, NULL, 1, &cost) : code_as_one(a, to, x, y, log, number);
	a->price = -1;
	return to;
}

/* Code an area in both ways, and keep the better one. */
STEP uint32_t *
code_both(Av1 *a, uint32_t *to, int x, int y, int log, int number)
{
	Plan *const p = &a->scene.plan;
	const int i = log == 4 ? number / 4 : 4, guess = p->as_one[i], guess4 = p->as_four[i];
	const float part = 100 * (float) guess / (float) (guess4 + 1);
	if (part > SURELY_FOUR(log, a->drawn) || part < (guess < SURELY_FLAT ? 30 : a->drawn ? 0 : SURELY_ONE(log)))
		return code_as_planned(a, to, x, y, log, number, guess >= guess4);
	int parts;
	Before before, one;
	UNKNOWN(before);
	UNKNOWN(one);
	if (!a->trying)
		to = flush(a, to);
	keep_area(a, &before, x, y, log, 0);
	a->trying++;
	uint32_t *const middle = code_as_one(a, to, x, y, log, number);
	const int whole = a->overfull ? 0 : price_of_words(a->tables, to, middle) + price_of_errors(&a->scene, &before, 0, a->planes, x, y, log);
	keep_area(a, &one, x, y, log, 0);
	keep_area(a, &before, x, y, log, 1);
	/* A quick search first shows if four blocks can be better at all. */
	int promising = 1;
	if (log == 4) {
		const Search *const usual = p->search;
		const int most = (int) ((float) whole * (PROMISING / 100.0f));
		p->search = &searches[EFFORT_BALANCED];
		code_as_four(a, middle, x, y, log, number, &before, most, &parts);
		p->search = usual;
		keep_area(a, &before, x, y, log, 1);
		promising = parts < most;
	}
	parts = whole;
	uint32_t *const end = promising ? code_as_four(a, middle, x, y, log, number, &before, whole, &parts) : middle;
	a->trying--;
	if (a->overfull) {
		if (a->trying)
			return a->words;
		a->overfull = 0;
		keep_area(a, &before, x, y, log, 1);
		return code_as_planned(a, to, x, y, log, number, p->log[number] < log);
	}
	a->price = at_most(whole, parts);
	if (whole <= parts) {
		keep_area(a, &one, x, y, log, 1);
		return middle;
	}
	memmove(to, middle, (end - middle) * sizeof(*to));
	return to + (end - middle);
}

/* Code an area of the current superblock: the part in the picture. `number` is
 * the one of its first 8 x 8 pixels in the plan. */
STEP uint32_t *
code_area(Av1 *a, uint32_t *to, int x, int y, int log, int number)
{
	if (x >= a->right || y >= a->bottom)
		return to;
	const uint64_t squares = squares_of(x, y, log);
	const int stays = a->number && (a->later->same & squares) == squares, moved = a->number && (a->later->moved_same & squares) == squares;
	const Guides *const g = a->number ? a->later->guides : NULL;
	const int back = a->number && (a->later->back_same & squares) == squares, guided = g && (g->same & squares) == squares && has_one_vector(g, x, y, log);
	const int same = stays || moved || back || guided;
	if (log == 5 && !a->lossless && !same) {
		uint8_t *at[PLANES];
		find_planes(&a->scene, x, y, at);
		Plan *const plan = &a->scene.plan;
		plan->least_tried = a->number ? INT_MAX : a->others > 0 ? plan->search->least_tried : plan->search->least_usually;
		if (a->number)
			plan_changes(a->later, &a->scene, a->planes > 1, x, y, a->right - x, a->bottom - y);
		else
			plan_area(plan, at, a->planes > 1 ? 1 + a->scene.halved : 0, x, y, a->right - x, a->bottom - y, a->scene.quantizers);
	}
	const int stained = (log == 4 || log == 5) && is_at_edge(a, x, y, 1 << log) && !keeps_edge(a, x, y, log);
	if ((log == 4 || log == 5) && !stained && a->scene.plan.search->thorough && !a->number && !a->lossless && x + (1 << log) <= a->right && y + (1 << log) <= a->bottom)
		return code_both(a, to, x, y, log, number);
	if (log == 3 && a->drawn && a->scene.plan.search->thorough)
		return code_one_or_fourths(a, to, x, y, number);
	const int half = 1 << log >> 1, inside = x + half < a->right && y + half < a->bottom;
	const int predictions = a->lossless ? a->exact.of[log - 3][y >> log][x >> log] : 0;
	const int split = log > 3 && (same ? !inside : a->lossless ? !inside || !is_exact(predictions) : log == 6 || a->scene.plan.log[number] < log || stained);
	to = put_split(a, to, x, y, log, split);
	if (split) {
		const int quarter = log == 6 ? 0 : 1 << 2 * (log - 4);
		for (int i = 0; i < 4; i++)
			to = code_area(a, to, x + (i & 1) * half, y + (i >> 1) * half, log - 1, number + i * quarter);
		return to;
	}
	if (to - a->words > MOST_WORDS - WORDS_FOR_TRANSFORM - WORDS_FOR_HEAD)
		to = flush(a, to);
	if (same) {
		const enum Kind kind = stays ? SAME : moved ? MOVED : back ? BACK : GUIDED;
		if (!is_kept(a))
			copy_last(a, x, y, log, kind);
		return put_block(a, to, &(Block) { .log = log }, kind, x, y);
	}
	return a->lossless ? code_block_exactly(a, to, x, y, log, predictions) : code_block(a, to, x, y, log, number);
}

#include "encoder-search.h"

/* The pixels of a superblock and those around it */
STEP void
load_superblock(Av1 *a, const Av1Picture *p)
{
	const int width = at_most(a->settings.width - a->x, SIDE), height = at_most(a->settings.height - a->y, SIDE);
	uint8_t (*const planes)[PLANE_BYTES] = a->scene.pixels;
	for (int k = 0; k < a->planes; k++) {
		uint8_t *const corner = planes[k] + CORNER;
		const int halved = k ? a->scene.halved : 0, last = (SIDE >> halved) - 1;
		memcpy(corner - PITCH, a->lines + k * a->width + (a->x >> halved), a->right >> halved);
		for (int y = 0; y < SIDE; y++)
			corner[y * PITCH - 1] = corner[y * PITCH + last];
	}
	const uint8_t *from = p->rgba ? p->rgba + a->y * p->stride + 4 * a->x : NULL;
	size_t stride = p->stride;
	a->seen.hidden = 0;
	if (p->rgba && !a->settings.alpha && !a->lossless && hide_colors(&a->seen, from, stride, width, height)) {
		from = a->seen.pixels;
		stride = SEEN_STRIDE;
	}
	if (!p->rgba)
		load_planes(planes, p, a->x, a->y, a->right, a->bottom, a->scene.halved);
	else if (a->settings.alpha)
		load_alpha(planes, from, stride, width, height);
	else if (a->lossless)
		load_pixels(planes, from, stride, width, height);
	else if (a->scene.halved)
		load_halved(planes, from, stride, width, height);
	else
		load_colors(planes, from, stride, width, height);
	if (a->lossless) {
		fill_edges(planes, a->planes, a->y > 0, a->x > a->first);
		find_exact(&a->exact, planes, a->planes, a->right, a->bottom);
	}
}

/* The place of the superblock in the last frame */
INLINE uint8_t *
place_of(const Av1 *a, int plane)
{
	const int halved = plane ? a->scene.halved : 0;
	return a->later->planes[plane] + (a->y >> halved) * a->later->strides[plane] + (a->x >> halved);
}

/* The number of the superblock */
INLINE int
number_of(const Av1 *a)
{
	return a->y / SIDE * ((a->width + SIDE - 1) / SIDE) + a->x / SIDE;
}

/* The bits of a pixel that count */
INLINE uint32_t
mask_of(const Av1 *a)
{
	return a->settings.alpha ? 0xff000000 : -1;
}

/* Which squares of a superblock are exactly in the last frame, with a shift. Squares behind an edge of it don't count. */
STEP uint64_t
find_moved(const Av1 *a, const Av1Picture *p, int width, int height, uint32_t mask)
{
	const Shift shift = { a->later->shift.x / 4, a->later->shift.y / 4 };
	const int least_x = a->x + shift.x, least_y = a->y + shift.y;
	/* Whole squares that are inside there */
	const int left = least_x < 0 ? (7 - least_x) & ~7 : 0, top = least_y < 0 ? (7 - least_y) & ~7 : 0;
	const int right = at_most(width, a->settings.width - least_x), bottom = at_most(height, a->settings.height - least_y);
	if (right <= left || bottom <= top)
		return 0;
	const uint8_t *const now = p->rgba + (a->y + top) * p->stride + 4 * (a->x + left);
	const uint8_t *const before = p->before + (least_y + top) * p->stride + 4 * (least_x + left);
	uint64_t found = find_same(now, before, p->stride, right - left, bottom - top, mask) << (top + left / 8), all = 0;
	/* Those at the edge of the frame are complete there, too. */
	const int columns = right == width ? 8 : right / 8, rows = bottom == height ? 8 : bottom / 8;
	for (int y = top / 8; y < rows; y++)
		all |= (uint64_t) ((1 << columns) - (1 << left / 8)) << 8 * y;
	return found & all;
}

/* What the last frame has for a superblock if something moves */
STEP void
load_moved(Av1 *a, const Av1Picture *p, int width, int height, uint32_t mask)
{
	Later *const l = a->later;
	const int halved = a->scene.halved;
	for (int k = 0; k < a->planes; k++) {
		const int half = k ? halved : 0, w = (a->settings.width + half) >> half, h = (a->settings.height + half) >> half, side = SIDE >> half;
		const int x = (a->x >> half) + (l->shift.x >> (2 + half)), y = (a->y >> half) + (l->shift.y >> (2 + half));
		/* How far it's from there to the next one, in steps of 1 / 8 */
		const int part = half ? (l->shift.x | l->shift.y) & 7 : 2 * ((l->shift.x | l->shift.y) & 3);
		if (!part) {
			load_square(l->moved[k] + CORNER, l->planes[k], l->strides[k], w, h, x, y, side);
			if (half && l->between)
				load_square(l->moved[k + 2] + CORNER, l->planes[k], l->strides[k], w, h, x, y, side);
			continue;
		}
		/* A row has room for these. */
		uint8_t around[(SIDE + 5) * PITCH];
		load_square(around, l->planes[k], l->strides[k], w, h, x - 2, y - 2, side + 5);
		load_between(half ? l->moved[k + 2] + CORNER : NULL, l->moved[k] + CORNER, around + 2 * PITCH + 2, PITCH, l->shift.x ? 1 : PITCH, part, side);
	}
	l->moved_same = l->between || (l->shift.x | l->shift.y) & 3 ? 0 : find_moved(a, p, width, height, mask);
}

/* What an earlier frame has for a superblock */
STEP void
load_earlier(Av1 *a, int width, int height)
{
	Later *const l = a->later;
	const int number = number_of(a);
	const Earlier *const e = &l->earlier;
	const Kept *const kept = e->kept[e->used][number];
	/* Without its own pixels, it's as in the last frame. */
	if (!kept)
		return;
	l->back_same = equal_marks(kept->marks, e->new_marks + number * SQUARES) & ~l->same;
	/* It isn't worth a try if the last frame is as good for all that is new. */
	if (!l->back_same && !(e->new_near[number][e->used] & ~e->new_near[number][e->last]))
		return;
	l->has_back = 1;
	/* A larger block can also have squares that stay in both. */
	l->back_same |= equal_marks(kept->marks, e->marks + number * SQUARES) & l->same;
	const uint8_t *from = kept->pixels;
	for (int k = 0; k < a->planes; k++) {
		const int halved = k ? a->scene.halved : 0, side = SIDE >> halved;
		load_square(l->back[k] + CORNER, from, side, at_most((width + halved) >> halved, side), at_most((height + halved) >> halved, side), 0, 0, side);
		from += side * side;
	}
}

/* The last column and the last row of a superblock that stays, if a superblock changes that needs them: the next one, or one of those
 * below. */
STEP void
load_ends(Av1 *a, int width, int height)
{
	const int across = (a->width + SIDE - 1) / SIDE, x = a->x / SIDE;
	const uint64_t *const here = a->later->all_same + a->y / SIDE * across + x, *const below = here + across;
	const int is_last = x + 1 == across, column = !is_last && ~here[1];
	const int row = a->y + SIDE < a->height && (~below[0] || (x && ~below[-1]) || (!is_last && ~below[1]));
	if (!column && !row)
		return;
	for (int k = 0; k < a->planes; k++) {
		const int halved = k ? a->scene.halved : 0, w = (width + halved) >> halved, h = (height + halved) >> halved, side = SIDE >> halved;
		const int stride = a->later->strides[k];
		const uint8_t *const last = place_of(a, k), *const end = last + (h - 1) * stride;
		uint8_t *const to = a->scene.pixels[k] + CORNER, *const lowest = to + (side - 1) * PITCH;
		for (int y = 0; y < side && column; y++)
			to[y * PITCH + side - 1] = last[at_most(y, h - 1) * stride + w - 1];
		copy_row(lowest, end, side);
		if (w < side)
			memset(lowest + w, lowest[w - 1], side - w);
	}
}

/* Compare a superblock with the last frame. */
STEP void
load_last(Av1 *a, const Av1Picture *p)
{
	const uint32_t mask = mask_of(a);
	const int width = at_most(a->settings.width - a->x, SIDE), height = at_most(a->settings.height - a->y, SIDE);
	a->later->same = a->later->all_same[number_of(a)];
	a->later->moved_same = a->later->back_same = 0;
	a->later->has_back = 0;
	if (a->later->guides) {
		a->later->guides->same = 0;
		a->later->guides->any = 0;
	}
	if (is_kept(a)) {
		load_ends(a, width, height);
		return;
	}
	for (int k = 0; k < a->planes; k++) {
		const int halved = k ? a->scene.halved : 0, w = (width + halved) >> halved, h = (height + halved) >> halved, side = SIDE >> halved;
		const uint8_t *const last = place_of(a, k);
		uint8_t *const to = a->later->pixels[k] + CORNER;
		/* What is behind the picture repeats its edge. */
		for (int y = 0; y < side; y++) {
			copy_row(to + y * PITCH, last + at_most(y, h - 1) * a->later->strides[k], side);
			if (w < side)
				memset(to + y * PITCH + w, to[y * PITCH + w - 1], side - w);
		}
	}
	if (a->later->moves && ~a->later->same)
		load_moved(a, p, width, height, mask);
	if (a->later->earlier.used >= 0 && ~a->later->same)
		load_earlier(a, width, height);
}

/* and keep it for the next one. If something moves in the frame, it waits. */
STEP void
keep_superblock(Av1 *a)
{
	if (a->number && ~a->later->same && a->later->earlier.in_vain >= 0) {
		uint8_t *planes[PLANES] = { 0 };
		for (int k = 0; k < a->planes; k++)
			planes[k] = place_of(a, k);
		keep_earlier(&a->later->earlier, number_of(a), a->number, planes, a->later->strides, a->planes, a->scene.halved);
	}
	for (int k = 0; k < a->planes; k++) {
		const int halved = k ? a->scene.halved : 0, stride = a->later->strides[k];
		uint8_t *const last = a->later->waits ? a->later->waiting[k] + (a->y & SIDE) / (1 + halved) * stride + (a->x >> halved) : place_of(a, k);
		for (int y = 0; y < SIDE >> halved; y++)
			copy_row(last + y * stride, a->scene.pixels[k] + CORNER + y * PITCH, SIDE >> halved);
	}
}

/* Nothing needs the pixels of the last frame any more in the row of superblocks that begins here. */
STEP void
replace_row(Av1 *a, int y)
{
	const Later *const l = a->later;
	const int across = (a->width + SIDE - 1) / SIDE;
	const uint64_t *const same = l->all_same + y / SIDE * across;
	for (int k = 0; k < a->planes; k++) {
		const int side = SIDE >> (k ? a->scene.halved : 0), stride = l->strides[k];
		const size_t bytes = (size_t) stride * side;
		uint8_t *const to = l->planes[k] + y / SIDE * bytes;
		const uint8_t *const from = l->waiting[k] + (y / SIDE & 1) * bytes;
		if (l->moves) {
			memcpy(to, from, bytes);
			continue;
		}
		/* Without a shift, superblocks that stay didn't have to wait. */
		for (int i = 0; i < across; i++)
			for (int row = 0; row < side && ~same[i]; row++)
				copy_row(to + row * stride + i * side, from + row * stride + i * side, side);
	}
}

/* The mean logarithm of the variances of all blocks with 8 x 8 pixels in a superblock */
STEP float
contrast_of(const uint8_t *at, int right, int bottom, uint64_t hidden)
{
	float sum = 0, product = 1;
	int count = 0;
	for (int y = 0; y < bottom; y += 8, at += 8 * PITCH) {
		for (int x = 0; x < right; x += 8) {
			if (hidden >> (y + x / 8) & 1)
				continue;
			vec all = wasm_i16x8_const_splat(0), squares = wasm_i32x4_const_splat(0);
#pragma clang loop unroll(full)
			for (int i = 7; i >= 0; i--) {
				const vec row = load_low16(at + i * PITCH + x);
				all = wasm_i16x8_add(all, row);
				squares = wasm_i32x4_add(squares, wasm_i32x4_dot_i16x8(row, row));
			}
			const int mean = sum16(all);
			product *= (float) (64 * total(squares) - mean * mean) * (1 / 4096.0f) + LEAST_CONTRAST;
			/* So few of them can't leave the range of a float. */
			if (++count % 8 == 0) {
				sum += __builtin_log2f(product);
				product = 1;
			}
		}
	}
	return count ? (sum + __builtin_log2f(product)) / (float) count : CALM;
}

/* Choose the quantizer of a superblock, and calculate it if it's a new one. */
STEP void
choose_quantizer(Av1 *a)
{
	const float more = STEPS_BY_CONTRAST(a->drawn) * (contrast_of(a->scene.pixels[LUMA] + CORNER, a->right, a->bottom, a->seen.hidden) - CALM);
	int change = (int) __builtin_rintf(more);
	change = change < -MOST_LESS ? -MOST_LESS : change > MOST_MORE ? MOST_MORE : change;
	while (a->quantizer + change * STEP_OF_INDEX < 1)
		change++;
	while (a->quantizer + change * STEP_OF_INDEX > 255)
		change--;
	a->change = change;
	Quantizer (*const set)[SIZES] = a->sets[change + MOST_LESS];
	a->scene.quantizers = set;
	if (a->ready[change + MOST_LESS])
		return;
	a->ready[change + MOST_LESS] = 1;
	const int index = a->quantizer + change * STEP_OF_INDEX;
	for (int log = 2; log < 2 + SIZES; log++) {
		prepare_quantizer(&set[OF_LUMA][log - 2], index, index, a->weights.luma, 0, log);
		if (log < 4)
			prepare_quantizer(&set[OF_OTHERS][log - 2], index, index, 0, 0, log);
		if (a->planes > 1)
			prepare_quantizer(&set[OF_COLORS][log - 2], in_range(index + a->weights.first), in_range(index + a->weights.others), a->weights.colors, 1, log);
	}
}

static void
later_free(Later *l)
{
	if (l) {
		for (int k = 0; k < PLANES; k++) {
			free(l->planes[k]);
			free(l->waiting[k]);
		}
		earlier_end(&l->earlier);
		free(l->kinds);
		free(l->all_same);
		if (l->guides) {
			free(l->guides->tracks);
			free(l->guides->known);
			free(l->guides);
		}
		free(l);
	}
}

/* One of the parts of a picture that are coded independently */
STEP void
code_tile(Av1 *a, const Av1Picture *p, int first, int end)
{
	if (a->number) {
		memcpy(a->tables, a->later->tables, sizeof(a->tables));
		start_counters(a->tables);
	}
	else
		fill_tables(a->tables, a->quantizer);
	a->before = 0;
	a->coder = coder_start();
	a->first = first;
	a->scene.plan.misses = a->scene.plan.misses_of_pairs = 0;
	a->others = FIRST_OTHERS;
	a->tried = 0;
	for (a->y = 0; a->y < a->height; a->y += SIDE) {
		for (int i = 0; i < SIDE / 8; i++)
			a->left[i] = (Note) { .side = 6, .rest = 6 };
		memset(a->sums_left, 0, sizeof(a->sums_left));
		if (a->search) {
			for (int i = 0; i < SIDE / 4; i++)
				a->search->left[i] = (Near) { .side = 6 };
		}
		a->bottom = at_most(a->height - a->y, SIDE);
		for (a->x = first; a->x < end; a->x += SIDE) {
			a->right = at_most(a->width - a->x, SIDE);
			if (a->number)
				load_last(a, p);
			/* If nothing changed, all blocks are copies. */
			const int stays = a->number && !~a->later->same;
			if (!stays)
				load_superblock(a, p);
			Plan *const plan = &a->scene.plan;
			for (int k = 0; k < a->planes; k++) {
				plan->above[k] = a->lines + k * a->width + (a->x >> (k ? a->scene.halved : 0));
				plan->corner[k] = a->corner[k];
			}
			plan->across = end - a->x;
			plan->down = a->height - a->y;
			plan->has_above = a->y > 0;
			plan->has_left = a->x > first;
			if (stays)
				a->change = a->before;
			else if (!a->lossless) {
				choose_quantizer(a);
				if (!a->number)
					a->prices.ready = 0;
			}
			if (!stays && a->number && a->later->guides && a->later->guides->used)
				find_vectors(a->later, &a->scene, &a->settings, p, a->x, a->y, a->planes, PRICE_OF_BIT(step_of(ac_steps, a->quantizer)), mask_of(a));
			if (a->search)
				search_superblock(a);
			else
				flush(a, code_area(a, a->words, 0, 0, 6, 0));
			if (a->later && (!stays || a->later->moves))
				keep_superblock(a);
			AFTER_SUPERBLOCK(a);
			for (int k = 0; k < a->planes; k++) {
				const int halved = k ? a->scene.halved : 0;
				a->corner[k] = a->lines[k * a->width + ((a->x + a->right) >> halved) - 1];
				memcpy(a->lines + k * a->width + (a->x >> halved), a->scene.pixels[k] + CORNER + ((SIDE >> halved) - 1) * PITCH, a->right >> halved);
			}
		}
		if (a->number && a->later->waits) {
			if (a->y)
				replace_row(a, a->y - SIDE);
			if (a->y + SIDE >= a->height)
				replace_row(a, a->y);
		}
	}
	if (reserve(a, 0))
		a->at = coder_end(&a->coder, a->at);
	/* The next frame begins with the tables of the first tile. */
	if (a->later && !first)
		memcpy(a->later->next, a->tables, sizeof(a->tables));
}

/* What vectors need */
static Guides *
guides_new(const Av1 *a)
{
	Guides *const g = aligned_alloc(16, sizeof(*g));
	if (!g)
		return NULL;
	memset(g, 0, sizeof(*g));
	g->reach = &reaches[a->settings.effort];
	g->tracks = malloc(a->width / 8 * (a->height / 8) * sizeof(*g->tracks));
	g->known = calloc((a->width + 15) / 16 * ((a->height + 15) / 16), sizeof(*g->known));
	return g;
}

/* What an animation needs. Superblocks are complete. */
static Later *
later_new(const Av1 *a)
{
	Later *const l = aligned_alloc(16, sizeof(*l));
	if (!l)
		return NULL;
	memset(l, 0, sizeof(*l));
	const int guided = a->settings.effort != EFFORT_FAST && !a->lossless;
	l->halved = a->scene.halved;
	l->guides = guided ? guides_new(a) : NULL;
	const size_t across = (a->width + SIDE - 1) & -SIDE, down = (a->height + SIDE - 1) & -SIDE;
	l->columns = a->width / 8 + 1;
	l->kinds = calloc(l->columns, a->height / 8 + 1);
	l->all_same = malloc((across / SIDE) * (down / SIDE) * sizeof(*l->all_same));
	for (int k = 0; k < a->planes; k++) {
		l->strides[k] = across >> (k ? a->scene.halved : 0);
		l->planes[k] = malloc(l->strides[k] * (down >> (k ? a->scene.halved : 0)));
		l->waiting[k] = malloc(l->strides[k] * (2 * SIDE >> (k ? a->scene.halved : 0)));
		if (!l->planes[k] || !l->waiting[k])
			break;
	}
	const int complete = earlier_start(&l->earlier, (across / SIDE) * (down / SIDE), a->planes == 1 ? SIDE * SIDE : SIDE * SIDE + (2 * SIDE * SIDE >> 2 * a->scene.halved));
	if (complete && (!guided || (l->guides && l->guides->tracks && l->guides->known)) && l->kinds && l->all_same && l->planes[a->planes - 1] && l->waiting[a->planes - 1])
		return l;
	later_free(l);
	return NULL;
}

float
av1_step(int quality, int halved, int drawn)
{
	return step_of(ac_steps, quantizer_for(quality, (drawn ? DRAWN_COLORS : ALL_COLORS) + !!halved)) / 8.f;
}

Av1 *
av1_new(const Av1Settings *settings)
{
	/* malloc() only gives multiples of 8, but the vectors need 16: the compiler
	 * calculates addresses with that. */
	Av1 *const a = aligned_alloc(16, sizeof(*a));
	if (!a)
		return NULL;
	prepare_orders();
	prepare_directions();
	memset(a, 0, sizeof(*a));
	a->settings = *settings;
	a->lossless = is_lossless(settings);
	a->planes = settings->alpha ? 1 : 3;
	a->scene.plan.search = &searches[settings->effort];
	a->scene.halved = is_halved(settings);
	a->quantizer = a->lossless ? 0 : quantizer_for(settings->quality, settings->animated ? ANIMATED : a->scene.halved ? SIMPLE_COLORS : ALL_COLORS);
	a->width = (settings->width + 7) & ~7;
	a->height = (settings->height + 7) & ~7;
	/* fill_slanted() reads up to 8 pixels behind the last one */
	a->lines = malloc((size_t) a->width * a->planes + 8);
	if (!a->lossless)
		a->sets = aligned_alloc(16, CHANGES * sizeof(*a->sets));
	if (settings->animated)
		a->later = later_new(a);
	const int searched = SEARCHED(settings);
	if (searched) {
		a->search = aligned_alloc(16, sizeof(*a->search));
		prepare_shapes();
	}
	if (a->lines && (a->sets || a->lossless) && (a->later || !settings->animated) && (a->search || !searched))
		return a;
	av1_free(a);
	return NULL;
}

void
av1_free(Av1 *a)
{
	if (a) {
		free(a->lines);
		free(a->sets);
		free(a->search);
		later_free(a->later);
		free(a);
	}
}

void
av1_set_quality(Av1 *a, int quality)
{
	if (a->lossless || !a->settings.animated)
		return;
	a->settings.quality = quality;
	a->quantizer = quantizer_for(quality, ANIMATED);
	a->weights = weights_for(a->quantizer, a->scene.halved, 1, 0);
	memset(a->ready, 0, sizeof(a->ready));
}

/* Append bytes which aren't symbols. */
static uint8_t *
put_bytes(Av1 *a, const uint8_t *bytes, size_t n)
{
	if (!reserve(a, n))
		return NULL;
	uint8_t *const to = a->at;
	memcpy(to, bytes, n);
	a->at += n;
	return to;
}

/* Which of 16 pixels are the same as the next one, as bits */
INLINE unsigned
equal_pixels(const Av1Picture *p, const uint8_t *at, vec counts)
{
	const vec zero = wasm_i32x4_const_splat(0);
	if (!p->rgba)
		return wasm_i8x16_bitmask(wasm_i8x16_eq(wasm_v128_load(at), wasm_v128_load(at + 1)));
	vec same[4];
#pragma clang loop unroll(full)
	for (int i = 0; i < 4; i++)
		same[i] = wasm_i32x4_eq(wasm_v128_and(wasm_v128_xor(wasm_v128_load(at + 16 * i), wasm_v128_load(at + 16 * i + 4)), counts), zero);
	return wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(same[0], same[1]), wasm_i16x8_narrow_i32x4(same[2], same[3])));
}

int
av1_is_drawn(const Av1Picture *p, int width, int height, int alpha)
{
	const vec counts = wasm_i32x4_splat(alpha ? (int) 0xff000000 : -1);
	/* Pixels, and those that are the same as the next one: all of them, and only where 16 pixels aren't all the same */
	int64_t all = 0, same = 0, busy = 0, between = 0;
	for (int y = 0; y < height; y += 4) {
		const uint8_t *const row = (p->rgba ? p->rgba : p->planes[0]) + (size_t) y * p->stride;
		for (int x = 0; x + 16 < width; x += 16) {
			const int count = __builtin_popcount(equal_pixels(p, row + (p->rgba ? 4 : 1) * x, counts));
			all += 16;
			same += count;
			if (count < 16) {
				busy += 16;
				between += count;
			}
		}
	}
	return 100 * same > LEAST_DRAWN * all && 100 * between >= LEAST_BETWEEN(!p->rgba) * busy;
}

/* All tiles of a picture. Each one but the last starts with its size. */
STEP void
code_tiles(Av1 *a, const Av1Picture *p)
{
	const int side = tile_side(a->width);
	if (side < a->width)
		put_bytes(a, (const uint8_t [1]) { 0 }, 1); /* all tiles follow */
	for (int first = 0; first < a->width; first += side) {
		const int last = first + side >= a->width;
		uint8_t *const size = last ? NULL : put_bytes(a, (const uint8_t [4]) { 0 }, 4);
		const size_t before = a->out->size + (a->at - a->from);
		code_tile(a, p, first, last ? a->width : first + side);
		if (size) {
			const uint32_t n = a->out->size + (a->at - a->from) - before - 1;
			memcpy(size, &n, sizeof(n));
		}
	}
}

/* Compare all squares of 8 x 8 pixels with the last frame. Returns how many changed, and the area around them. */
STEP int
find_changes(Av1 *a, const Av1Picture *p, Area *area)
{
	int count = 0;
	uint64_t *to = a->later->all_same;
	*area = (Area) { a->width, a->height, 0, 0 };
	for (int y = 0; y < a->height; y += SIDE) {
		if (p->bottom <= y || p->top >= y + SIDE) {
			for (int x = 0; x < a->width; x += SIDE)
				*to++ = ~(uint64_t) 0;
			continue;
		}
		for (int x = 0; x < a->width; x += SIDE) {
			const size_t from = y * p->stride + 4 * x;
			const uint64_t same = *to++ = find_same(p->rgba + from, p->before + from, p->stride, at_most(a->settings.width - x, SIDE),
				at_most(a->settings.height - y, SIDE), mask_of(a));
			if (!~same)
				continue;
			const int top = y + (__builtin_ctzll(~same) & ~7), bottom = y + 64 - (__builtin_clzll(~same) & ~7);
			uint64_t columns = ~same;
			for (int i = 32; i >= 8; i /= 2)
				columns |= columns >> i;
			const int left = x + 8 * __builtin_ctz(columns & 255), right = x + 8 * (32 - __builtin_clz(columns & 255));
			count += __builtin_popcountll(~same);
			*area = (Area) { at_most(area->left, left), at_most(area->top, top), area->right > right ? area->right : right, area->bottom > bottom ? area->bottom : bottom };
		}
	}
	area->right = at_most(area->right, a->settings.width);
	area->bottom = at_most(area->bottom, a->settings.height);
	return count;
}

/* Whether parts of the next picture can move on their own */
static int
is_guided(const Av1 *a, Guides *g)
{
	const Reach *const r = g->reach;
	if (g->used && r->worth) {
		g->pause = g->found * r->worth < 4 * (g->searches - g->before) ? at_most(2 * g->pause + 1, r->pause) : 0;
		g->rest = g->pause;
	}
	g->before = g->searches;
	g->found = 0;
	/* The tiles of very wide pictures don't know each other, as below. */
	if (a->later->changed < LEAST_GUIDED || tile_side(a->width) != a->width || g->searches >= r->most)
		return 0;
	if (!g->rest)
		return 1;
	g->rest--;
	return 0;
}

/* What moves in the next picture. The tiles of very wide ones are coded one after another, so they can't use each other's pixels. */
static Moves
find_moves(Av1 *a, const Av1Picture *p, Area area)
{
	Later *const l = a->later;
	const int kinds = l->kinds_used;
	l->shift_before = l->shift;
	l->shift = (Shift) { 0, 0 };
	if (l->changed >= LEAST_CHANGED && tile_side(a->width) == a->width)
		l->shift = SHIFT(find_shift(p->rgba, p->before, p->stride, a->settings.width, a->settings.height, area, a->settings.alpha ? 0xff000000 : 0xffffff, a->lossless));
	/* Only one row of superblocks waits. This one needs pixels before it for the ones between two others. */
	if (l->shift.y < 4 * (4 - SIDE))
		l->shift.y &= ~7;
	l->moves = l->shift.x || l->shift.y;
	l->between = a->scene.halved && (l->shift.x | l->shift.y) & 7;
	l->parts = ((l->shift.x | l->shift.y) & 3) != 0;
	l->waits = l->moves;
	Guides *const g = l->guides;
	if (g) {
		g->used = is_guided(a, g);
		l->waits |= g->used;
		l->parts |= g->used;
		for (int i = 0; i < a->width / 8 * (a->height / 8) && g->used; i++)
			g->tracks[i].from = NOT_CODED;
	}
	const int needed = g ? ALL_KINDS : l->earlier.used >= 0 ? BACK + 1 : l->moves ? MOVED + 1 : SAME + 1;
	l->kinds_used = !a->number ? 0 : kinds > needed ? kinds : needed;
	const Earlier *const e = &l->earlier;
	return (Moves) { .kinds = l->kinds_used, .guided = g != NULL, .parts = l->parts, .new = l->kinds_used != kinds, .shift = l->shift, .before = l->shift_before, .last = e->last,
		.earlier = e->used < 0 ? e->last : e->used, .place = e->place };
}

/* Choose what the next frame has from an earlier one, and which one it replaces. */
static void
find_earlier(Av1 *a, const Av1Picture *p)
{
	Later *const l = a->later;
	Earlier *const e = &l->earlier;
	uint64_t *const same = l->all_same;
	e->used = -1;
	e->place = e->last;
	if (e->in_vain < 0)
		return;
	for (int y = 0, i = 0; y < a->height; y += SIDE) {
		for (int x = 0; x < a->width; x += SIDE, i++) {
			/* Nothing is the same as before the first frame. */
			if (!a->number)
				same[i] = 0;
			if (~same[i])
				mark_squares(e, i, same[i], p->rgba + y * p->stride + 4 * x, p->stride, at_most(a->settings.width - x, SIDE), at_most(a->settings.height - y, SIDE), mask_of(a));
		}
	}
	if (!a->number)
		return;
	find_near(e, same);
	choose_used(e, same, l->changed, l->kinds_used > BACK ? 0 : LEAST_BACK);
	if (e->in_vain >= 0)
		choose_place(e, same, a->number);
}

/* Whether all pixels at the edge of a picture are the same, and nothing shines through them. Of planes, only the brightness matters. */
STEP int
has_frame(const Av1Picture *p, int width, int height)
{
	const int size = p->rgba ? 4 : 1;
	const uint8_t *const at = p->rgba ? p->rgba : p->planes[0], *const last = at + (size_t) (height - 1) * p->stride;
	if (p->rgba && at[3] < 255)
		return 0;
	for (int x = 0; x < width; x++)
		if (memcmp(at + size * x, at, size) || memcmp(last + size * x, at, size))
			return 0;
	for (int y = 0; y < height; y++)
		if (memcmp(at + (size_t) y * p->stride, at, size) || memcmp(at + (size_t) y * p->stride + size * (width - 1), at, size))
			return 0;
	return (*at && *at != 255) || (p->rgba && (at[1] != *at || at[2] != *at)) ? 1 : EXACT;
}

/* Choose the steps, weights and filters by the first picture. */
STEP void
choose_settings(Av1 *a, const Av1Picture *p)
{
	const int animated = a->settings.animated, halved = a->scene.halved, quality = a->settings.quality;
	a->drawn = !animated && !a->lossless && av1_is_drawn(p, a->settings.width, a->settings.height, a->settings.alpha);
	a->framed = a->scene.plan.framed = !animated && !a->lossless && !a->settings.alpha ? has_frame(p, a->settings.width, a->settings.height) : 0;
	a->scene.plan.drawn = a->drawn;
	a->scene.plan.photo = !animated && !a->drawn;
	if (a->drawn)
		a->quantizer = quantizer_for(quality, DRAWN_COLORS + halved);
	if (!animated && a->settings.effort == EFFORT_BALANCED)
		a->scene.plan.search = a->drawn ? &search_of_drawn : &search_of_photo;
	a->filters = animated || !FILTERED ? (Filters) { .damping = 3 } : filters_for(a->quantizer);
	/* A strong filter between blocks takes faint steps for errors. In drawings, they belong to the picture: light gray next to white, for example. For
	 * most of them, more than this brings nothing, and some lose up to 18 points of SSIMULACRA2. */
	if (a->drawn && a->filters.edges > MOST_EDGES)
		a->filters.edges = MOST_EDGES;
	if (!a->lossless)
		a->weights = weights_for(a->quantizer, halved, animated, a->drawn);
}

/* A frame that is the same as the last one, sections 5.9.2 and 7.21: only "show that one again" */
static int
show_again(Av1 *a)
{
	Bits b = { 0 };
	add_bits(&b, 1, 1);
	add_bits(&b, a->later->earlier.last, 3);
	add_bits(&b, 1, 1);          /* This is the end. */
	uint8_t unit[8];
	if (!put_bytes(a, unit, put_unit(unit, 3, &b, 0)))
		return 0;
	output_used(a->out, a->at - a->from);
	a->number++;
	return 1;
}

int
av1_picture(Av1 *a, const Av1Picture *p, Output *out)
{
	for (int i = 0; i < a->width / 8; i++)
		a->above[i] = (Note) { .side = 6, .rest = 6 };
	memset(a->sums_above, 0, sizeof(a->sums_above));
	if (a->search) {
		memset(a->search, 0, offsetof(Finder, words));
		for (int i = 0; i < a->width / 4; i++)
			a->search->above[i] = (Near) { .side = 6 };
	}
	a->out = out;
	a->from = a->at = a->end = NULL;
	a->failed = 0;

	Area area = { 0 };
	if (a->later)
		a->later->changed = a->number ? find_changes(a, p, &area) : 0;
	/* Only frames that need others can be shown again, sections 5.9.2 and 6.8.2. */
	if (a->number > 1 && !a->later->changed)
		return show_again(a);

	uint8_t head[ROOM_FOR_HEADERS];
	if (!a->number)
		choose_settings(a, p);
	if (a->later)
		find_earlier(a, p);
	const Moves moves = a->later ? find_moves(a, p, area) : (Moves) { 0 };
	const Bits sequence = sequence_header(&a->settings), frame = frame_header(&a->settings, a->number, a->quantizer, &a->weights, &a->filters, &moves);
	size_t n = a->number ? 0 : put_unit(head, 1, &sequence, 0);
	n += put_unit(head + n, 6, &frame, SIZE_BYTES);
	uint8_t *const start = put_bytes(a, head, n);
	if (!start)
		return 0;
	uint8_t *const size = start + n - frame.count / 8 - SIZE_BYTES;
	const size_t before = out->size + n - frame.count / 8;
	code_tiles(a, p);
	if (a->later) {
		memcpy(a->later->tables, a->later->next, sizeof(a->tables));
		if (a->later->earlier.in_vain >= 0)
			earlier_next(&a->later->earlier, a->later->all_same, a->number);
	}
	if (a->failed)
		return 0;
	const size_t length = out->size + (a->at - a->from) - before;
	/* The size has fewer bytes if all others can move. */
	if (a->from == start) {
		const int bytes = put_size(size, length, 1);
		memmove(size + bytes, size + SIZE_BYTES, length);
		a->at -= SIZE_BYTES - bytes;
	}
	else
		put_size(size, length, SIZE_BYTES);
	output_used(out, a->at - a->from);
	a->number += a->settings.animated;
	return 1;
}
