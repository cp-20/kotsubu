/* If there are less bytes of levels, making the tables would take longer than it
 * saves. */
#if !defined(FEW_BYTES)
#define FEW_BYTES 3000
#endif

#include "decoder.h"
#include <stdlib.h>
#include <string.h>
#include "../bytes.h"
#include "draw.h"
#include "smooth.h"
#include "tables.h"
#include "tokens.h"
#ifdef VP8_MODES_SAYS
#define VP8_SMALL_BIT(bit) vp8_says_small_bit(&tree, bit)
#define VP8_MODE_BIT(bit) vp8_says_mode_bit(bit)
#define VP8_SEG_ITEM(item) vp8_says_segment(item)
#define VP8_UPDATE(bit) vp8_says_update(bit)
#define VP8_FILTER_ITEM(item) vp8_says_filter(item)
#define VP8_ALLOC(i, p) vp8_says_allocation(i, p)
#else
#define VP8_SMALL_BIT(bit) (bit)
#define VP8_MODE_BIT(bit) (bit)
#define VP8_SEG_ITEM(item) (item)
#define VP8_UPDATE(bit) (bit)
#define VP8_FILTER_ITEM(item) (item)
#define VP8_ALLOC(i, p) (p)
#endif

/* The prediction of a macroblock with one for each small block */
enum { MODE_SMALL = 10 };

/* ---- The header ---- */

static int
clamped(int v, int most)
PROMISE(
	needs(most >= 0) writes() gives(returned >= 0 && returned <= most)
	VP8_WORD_MEANS(gives(returned == VP8_CLAMP(v, most)))
)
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
	VP8_WORD_MEANS(
		needs(VP8_HEADER_AT(d, VP8_SEGMENTS) && VP8_ZERO_MAP(d))
		writes(VP8_HEADER_WRITES, VP8_SEGMENT_WRITES)
		gives(VP8_HEADER_BEHIND(d, VP8_FILTER) && VP8_SEGMENT_VALUES(s) && VP8_SEGMENT_PROBS(d))
	)
)
{
	Bools *const b = &d->modes;
	VP8_WORD_MEANS(vp8_says_segments();)
	*s = (Segments) { .used = VP8_SEG_ITEM(next_bits(b, 1)) };
	if (!s->used)
		return;
	d->has_map = VP8_SEG_ITEM(next_bits(b, 1));
	if (VP8_SEG_ITEM(next_bits(b, 1))) {
		s->absolute = VP8_SEG_ITEM(next_bits(b, 1));
		for (int i = 0; i < 4; i++)
			s->step[i] = VP8_SEG_ITEM(next_signed(b, 7));
		for (int i = 0; i < 4; i++)
			s->level[i] = VP8_SEG_ITEM(next_signed(b, 6));
	}
	for (int i = 0; i < 3; i++)
		d->segment_chances[i] = d->has_map && VP8_SEG_ITEM(next_bits(b, 1)) ? VP8_SEG_ITEM(next_bits(b, 8)) : 255;
}

/* 9.6 and 9.3: how much of its edges is smoothed depends on the segment of a
 * macroblock, and on its prediction.
 * Meaning: no-tables */
static void
read_smoothing(Vp8Reader *d, const Segments *s)
PROMISE(
	needs(HEADER(d) && object(s, sizeof(*s)) && SEGMENTS(s))
	writes(READING(&d->modes), d->simple, bytes(d->smoothing, sizeof(d->smoothing)))
	gives(PARTITION(&d->modes))
	VP8_WORD_MEANS(
		needs(VP8_HEADER_AT(d, VP8_FILTER) && VP8_SEGMENT_VALUES(s))
		writes(VP8_HEADER_WRITES, said_filter)
		gives(VP8_HEADER_BEHIND(d, VP8_PARTITIONS) && VP8_LIMITS(d))
	)
)
{
	Bools *const b = &d->modes;
	VP8_WORD_MEANS(vp8_says_smoothing();)
	d->simple = VP8_FILTER_ITEM(next_bits(b, 1));
	const int level = VP8_FILTER_ITEM(next_bits(b, 6)), sharpness = VP8_FILTER_ITEM(next_bits(b, 3));
	int changes[8] = { 0 };
	if (VP8_FILTER_ITEM(next_bits(b, 1)) && VP8_FILTER_ITEM(next_bits(b, 1)))
		for (int i = 0; i < 8; i++)
			changes[i] = VP8_FILTER_ITEM(next_signed(b, 6));
	VP8_WORD_MEANS(vp8_says_limits();)
	/* Without a level for the picture, those of its segments don't matter. */
	const int most = level ? 63 : 0;
	for (int i = 0; i < 4; i++) {
		const int base = clamped(s->level[i] + (s->used && s->absolute ? 0 : level), 63) + changes[0];
		d->smoothing[i][0] = smoothing_of(clamped(base, most), sharpness, d->simple);
		d->smoothing[i][1] = smoothing_of(clamped(base + changes[4], most), sharpness, d->simple);
	}
}

/* 9.6 and 14.1
 * Meaning: no-tables */
static void
read_steps(Vp8Reader *d, const Segments *s)
PROMISE(
	needs(HEADER(d) && object(s, sizeof(*s)) && SEGMENTS(s))
	writes(READING(&d->modes), bytes(d->steps, sizeof(d->steps)))
	gives(PARTITION(&d->modes))
	VP8_WORD_MEANS(
		needs(VP8_HEADER_AT(d, VP8_QUANTIZER) && VP8_SEGMENT_VALUES(s))
		writes(VP8_HEADER_WRITES, said_quant)
		gives(VP8_HEADER_BEHIND(d, VP8_REFRESH) && VP8_STEPS(d))
	)
)
{
	Bools *const b = &d->modes;
	const int base = next_bits(b, 7);
	VP8_WORD_MEANS(vp8_says_base();)
	int changes[5];
	for (int i = 0; i < 5; i++) {
		changes[i] = next_signed(b, 4);
		VP8_WORD_MEANS(vp8_says_step();)
	}
	VP8_WORD_MEANS(vp8_says_steps();)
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
	VP8_WORD_MEANS(
		needs(VP8_HEADER_AT(d, VP8_PARTITIONS))
		writes(VP8_HEADER_WRITES, said_parts)
		gives(VP8_HEADER_BEHIND(d, returned ? VP8_QUANTIZER : VP8_BAD_PARTS) && (!returned || VP8_SPANS(d)))
	)
)
{
	const uint8_t *const data = d->modes.data;
	const uint32_t sizes = d->modes.end;
	d->last_part = (1 << next_bits(&d->modes, 2)) - 1;
	VP8_WORD_MEANS(vp8_says_parts();)
	if (d->size - sizes <= 3 * (uint32_t) d->last_part)
		return 0;
	uint32_t at = sizes + 3 * d->last_part;
	d->bytes = d->size - at;
	for (int i = 0; i < 8; i++)
	LOOP(
		writes(i, at, bytes(d->parts, sizeof(d->parts)) VP8_WORD_ALSO(said_phase, said_parts.at, said_parts.count,
			bytes(said_parts.first, sizeof(said_parts.first)), bytes(said_parts.stop, sizeof(said_parts.stop))))
		keeps(i >= 0 && i <= 8 && at <= d->size && every(k, 8, k >= i || (PARTITION(&d->parts[k]) && d->parts[k].end <= d->size)))
		VP8_WORD_MEANS(
			keeps(said_phase == VP8_PARTITIONS && VP8_PART_LIST(d, i) && said_parts.at == at)
			keeps(i <= d->last_part || at == d->size)
		)
		lessens(8 - i)
	)
	{
		VP8_WORD_MEANS(vp8_says_part(data);)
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
	VP8_WORD_MEANS(vp8_says_parts_end();)
	return 1;
}

/* 9.1: the size of the first partition, or -1 if this isn't a key frame of this size */
static int
first_part(const uint8_t *data, size_t size, int w, int h)
PROMISE(
	needs(size <= 1 << 28 && object(data, size)) writes() gives(returned >= -1 && (returned < 0 || (size >= 10 && returned <= size - 10)))
	VP8_WORD_MEANS(needs(VP8_FILE(data, size, w, h)) gives(returned == VP8_FIRST_PART(data, size, w, h)))
)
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

/* Most groups keep all eleven probabilities. As long as the range stays at least 128, zeros
 * leave the value alone and only narrow the range. So see if it is in the last (and smallest)
 * of these intervals, and go on behind them then.
 * Meaning: inline checked_bool fill; unwind keep_usual.0:12 vp8_says_usual.0:12 fill.0:4 */
INLINE int
keep_usual(Bools *b, uint8_t chances[16], const uint8_t updates[11], const uint8_t usual[11])
PROMISE(
	needs(BOOLS(b) && object(chances, 16) && object(updates, 11) && object(usual, 11))
	writes(READING(b), bytes(chances, 16))
	gives(PARTITION(b) && (returned == 0 || returned == 1))
	VP8_WORD_MEANS(
		needs(VP8_WORD_NEXT(b) && points(said_updates, updates) && points(said_usual, usual) && said_changes.index == 0)
		writes(said_bools, said_word, said_changes)
		gives(VP8_WORD_NEXT(b) && VP8_ACCEPTS(b, before) && VP8_CHANGES(chances, returned ? 11 : 0))
	)
)
{
	uint32_t last = b->range - 1;
	for (int i = 0; i < 11; i++)
		last = last * updates[i] >> 8;
	VP8_WORD_MEANS(vp8_says_flags(b);)
	fill(b);
	VP8_WORD_MEANS(vp8_says_filled(b); const Bools first = *b;)
	if (last < 127 || b->value >> 56 > last)
		return 0;
	b->missing |= !(b->value << 8);
	b->range = last + 1;
	memcpy(chances, usual, 11);
	VP8_WORD_MEANS(vp8_says_usual(first, b);)
	return 1;
}

/* 13.4: read the chances for a place and a context. Those that don't change have
 * their usual values. */
static void
read_changes(Bools *b, uint8_t chances[16], const uint8_t updates[11], const uint8_t usual[11])
PROMISE(
	needs(BOOLS(b) && object(chances, 16) && object(updates, 11) && object(usual, 11))
	writes(READING(b), bytes(chances, 16))
	gives(PARTITION(b))
	VP8_WORD_MEANS(
		needs(VP8_WORD_NEXT(b) && points(said_updates, updates) && points(said_usual, usual))
		writes(said_bools, said_word, said_changes)
		gives(VP8_WORD_NEXT(b) && VP8_ACCEPTS(b, before) && VP8_CHANGES(chances, 11))
	)
)
{
	VP8_WORD_MEANS(vp8_says_changes();)
	if (keep_usual(b, chances, updates, usual))
		return;
	for (int i = 0; i < 11; i++)
	LOOP(
		writes(i, READING(b), bytes(chances, 16) VP8_WORD_ALSO(said_bools, said_word, said_changes))
		keeps(i >= 0 && i <= 11 && PARTITION(b))
		VP8_WORD_MEANS(keeps(VP8_WORD_NEXT(b) && VP8_ACCEPTS(b, entered) && VP8_CHANGES(chances, i)))
		lessens(11 - i)
	)
	{
		chances[i] = VP8_UPDATE(next_bool(b, updates[i])) ? next_bits(b, 8) : usual[i];
		VP8_WORD_MEANS(vp8_says_change();)
	}
}

/* Meaning: no-tables */
static void
read_chances(Vp8Reader *d)
PROMISE(
	needs(HEADER(d)) writes(READING(&d->modes), bytes(d->chances, sizeof(d->chances))) gives(PARTITION(&d->modes))
	VP8_WORD_MEANS(
		needs(VP8_HEADER_AT(d, VP8_CHANCES_START))
		writes(VP8_HEADER_WRITES, VP8_CHANGES_WRITES)
		gives(VP8_HEADER_BEHIND(d, VP8_SKIPS) && VP8_COEFFICIENTS(d->chances, 96))
	)
)
{
	VP8_WORD_MEANS(vp8_says_chances();)
	for (int i = 0; i < KINDS * 8 * 3; i++)
	LOOP(
		writes(i, READING(&d->modes), bytes(d->chances, sizeof(d->chances)) VP8_WORD_ALSO(said_bools, said_word, VP8_CHANGES_WRITES))
		keeps(i >= 0 && i <= KINDS * 8 * 3 && PARTITION(&d->modes))
		VP8_WORD_MEANS(keeps(VP8_WORD_NEXT(&d->modes) && VP8_ACCEPTS(&d->modes, entered) && VP8_COEFFICIENTS(d->chances, i)))
		lessens(KINDS * 8 * 3 - i)
	)
	{
		const int kind = i / 24, band = i / 3 % 8, context = i % 3;
		VP8_WORD_MEANS(vp8_says_context();)
		read_changes(&d->modes, d->chances[kind][band][context], vp8_update_probs[kind][band][context], vp8_token_probs[kind][band][context]);
		VP8_WORD_MEANS(vp8_says_context_end();)
	}
	VP8_WORD_MEANS(vp8_says_chances_end();)
}

/* 19.2. Returns 0 if something is wrong.
 * Meaning: no-tables */
STEP int
read_header(Vp8Reader *d)
PROMISE(
	needs(HEADER(d))
	writes(READING(&d->modes), d->has_map, bytes(d->segment_chances, 3), d->simple, bytes(d->smoothing, sizeof(d->smoothing)))
	writes(bytes(d->steps, sizeof(d->steps)), d->last_part, d->bytes, bytes(d->parts, sizeof(d->parts)))
	writes(bytes(d->chances, sizeof(d->chances)), d->has_skips, d->skip_chance)
	gives(!returned || VP8_HEADER_DONE(d))
	VP8_WORD_MEANS(
		needs(VP8_WORD_NEXT(&d->modes) && d->size == said_file.size && d->modes.data == said_file.data && VP8_ZERO_MAP(d))
		writes(VP8_SETTINGS_WRITES)
		gives(VP8_HEADER_BEHIND(d, returned ? VP8_HEADER_END : VP8_BAD_PARTS) && (!returned || VP8_SETTINGS(d)))
	)
)
{
	Bools *const b = &d->modes;
	/* Two bits don't matter: the space of the colors, and whether samples can leave their range. */
	next_bits(b, 2);
	VP8_WORD_MEANS(vp8_says_header();)
	Segments segments;
	read_segments(d, &segments);
	read_smoothing(d, &segments);
	if (!open_parts(d))
		return 0;
	read_steps(d, &segments);
	next_bits(b, 1);
	VP8_WORD_MEANS(vp8_says_refresh();)
	read_chances(d);
	/* 13.5 */
	d->has_skips = next_bits(b, 1);
	VP8_WORD_MEANS(vp8_says_skips();)
	d->skip_chance = d->has_skips ? next_bits(b, 8) : 0;
	VP8_WORD_MEANS(vp8_says_header_end();)
	return 1;
}

/* ---- Modes ---- */

/* If this many bytes are left, there are enough for the modes of all small blocks:
 * they are up to 16 * 9 bools, which take up to 7 bits each. */
enum { ENOUGH_FOR_MODES = 140 };

/* 11.2 to 11.4: the prediction of a small block. Its number is the place in the
 * tables. */
static int
next_small_mode(Bools *b, const uint8_t p[9])
PROMISE(
	needs(BOOLS(b) && object(p, 9)) writes(READING(b)) gives(PARTITION(b) && returned >= 0 && returned < MODE_SMALL)
	VP8_WORD_MEANS(
		needs(VP8_WORD_NEXT(b) && points(said_small_row, p))
		writes(said_bools, said_word)
		gives(VP8_RESULT(b, VP8_SQUARE, 0, returned))
	)
)
{
	enum { RIGHT_DOWN = 4, DOWN_RIGHT, LEFT_DOWN, DOWN_LEFT, ACROSS_DOWN, ACROSS_UP };
	VP8_WORD_MEANS(Vp8Small tree = { 0 };)
#define NEXT(i) VP8_SMALL_BIT(next_bool(b, p[i]))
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
static void
read_small_modes(Bools *b, uint8_t up[4], uint8_t side[4], uint8_t small[16])
PROMISE(
	needs(BOOLS(b) && object(up, 4) && object(side, 4) && object(small, 16))
	writes(READING(b), bytes(up, 4), bytes(side, 4), bytes(small, 16))
	gives(PARTITION(b))
	VP8_WORD_MEANS(
		needs(VP8_WORD_NEXT(b) && VP8_SQUARES(up, side, small, 0))
		writes(said_bools, said_word, said_squares, pointer(said_small_row))
		gives(VP8_WORD_NEXT(b) && VP8_ACCEPTS(b, before) && VP8_SQUARES(up, side, small, 16))
	)
)
{
	for (int i = 0; i < 16; i++)
	LOOP(
		writes(i, READING(b), bytes(small, 16), bytes(up, 4), bytes(side, 4) VP8_WORD_ALSO(said_bools, said_word, said_squares, pointer(said_small_row)))
		keeps(i >= 0 && i <= 16 && PARTITION(b))
		VP8_WORD_MEANS(keeps(VP8_WORD_NEXT(b) && VP8_ACCEPTS(b, entered) && VP8_SQUARES(up, side, small, i)))
		lessens(16 - i)
	)
	{
		/* They are always less than 10. */
		const int x = i % 4, y = i / 4;
		VP8_WORD_MEANS(vp8_says_small_row();)
		small[i] = up[x] = side[y] = next_small_mode(b, vp8_mode_probs[up[x] & 15][side[y] & 15]);
		VP8_WORD_MEANS(vp8_says_square(vp8_take_word(VP8_SQUARE, 0));)
	}
}

/* One decision from the word, without a load. */
INLINE int
mode_zero(uint64_t *value, uint32_t *range, int chance)
PROMISE(
	needs(object(value, sizeof(*value)) && object(range, sizeof(*range)) && *range >= 128 && *range <= 255 && CHANCE(chance))
	writes(*value, *range)
	gives(*range >= 128 && *range <= 255 && ZEROS_BEHIND(*value) <= ZEROS_BEHIND(before(*value)) + 8)
	gives(returned == 0 || returned == 1)
	VP8_WORD_MEANS(
		needs(said_bools.value == *value && said_bools.range == *range && said_word.kind == VP8_TAKEN)
		writes(said_bools.value, said_bools.range, said_word)
		gives(said_bools.value == *value && said_bools.range == *range)
		gives(said_word.kind == VP8_DECISION && said_word.count == chance && said_word.value == !returned)
	)
)
{
	VP8_WORD_MEANS(vp8_says_buffered(*value, *range, chance);)
	const uint32_t split = 1 + ((*range - 1) * (uint32_t) chance >> 8);
	const uint64_t least = (uint64_t) split << 56;
	if (*value < least) {
		const int moves = __builtin_clz(split) - 24;
		*range = split << moves;
		*value <<= moves;
		return 1;
	}
	*range -= split;
	const int moves = __builtin_clz(*range) - 24;
	*range <<= moves;
	*value = (*value - least) << moves;
	return 0;
}

/* The same if enough bytes are left. There are 32 bits or more before each mode, and it takes up
 * to 17, see FastSquare in Spec/Vp8ModePlaces.lean. */
INLINE void
small_modes_surely(Bools *b, uint8_t up[4], uint8_t side[4], uint8_t small[16])
PROMISE(
	needs(BOOLS(b) && object(up, 4) && object(side, 4) && object(small, 16) && ENOUGH(b, 16 * 9))
	writes(b->at, b->value, b->range, bytes(up, 4), bytes(side, 4), bytes(small, 16))
	gives(PARTITION(b) && BITS_READ(b) <= BITS_BEFORE(b) + 16 * 9 * 7)
	VP8_WORD_MEANS(
		needs(VP8_WORD_NEXT(b) && VP8_SQUARES(up, side, small, 0) && b->end - b->at >= 140)
		writes(VP8_FAST_WRITES)
		gives(VP8_WORD_NEXT(b) && VP8_ACCEPTS(b, before) && VP8_SQUARES(up, side, small, 16))
	)
)
{
	uint64_t value = b->value;
	uint32_t range = b->range;
#define STILL_ENOUGH(modes) (BITS_UP_TO(b->at, value) <= BITS_UP_TO(entered(b->at), entered(value)) + 9 * 7 * (modes))
	for (int y = 0; y < 4; y++)
	LOOP(
		writes(y, value, range, b->at, b->value, bytes(small, 16), bytes(up, 4), bytes(side, 4) VP8_WORD_ALSO(VP8_FAST_WRITES))
		keeps(y >= 0 && y <= 4 && range >= 128 && range <= 255 && b->at <= b->end && STILL_ENOUGH(4 * y))
		VP8_WORD_MEANS(keeps(VP8_AT(b, value, range) && said_word.kind == VP8_TAKEN && VP8_SQUARES(up, side, small, 4 * y)))
		lessens(4 - y)
	)
	{
		uint32_t mode = side[y] & 15;
		for (int x = 0; x < 4; x++)
		LOOP(
			writes(x, mode, value, range, b->at, b->value, bytes(small, 16), bytes(up, 4) VP8_WORD_ALSO(VP8_FAST_WRITES))
			keeps(x >= 0 && x <= 4 && mode < 16 && range >= 128 && range <= 255 && b->at <= b->end && STILL_ENOUGH(x))
			VP8_WORD_MEANS(keeps(VP8_AT(b, value, range) && said_word.kind == VP8_TAKEN && VP8_MOVING(up, side, small, x, y, mode)))
			lessens(4 - x)
		)
		{
			VP8_WORD_MEANS(Vp8Small tree = { .question = VP8_NEEDS_BITS }; const uint8_t *const expected = vp8_says_next_square();)
			VP8_WORD_MEANS(vp8_says_more(&tree, b, value, range);)
			if (!(uint32_t) value) {
				b->value = value;
				add_bits(b);
				value = b->value;
			}
			const uint8_t *const p = vp8_mode_probs[up[x] & 15][mode];
			uint64_t chances;
			memcpy(&chances, p, 8);
			/* If the next bool is zero, go on with `then`. Otherwise go on behind this. */
#define ZERO(chance, then) { \
				const int zero = mode_zero(&value, &range, chance); \
				VP8_WORD_MEANS(vp8_says_fast_step(&tree, expected);) \
				if (zero) { then; } \
			}
#define CHANCE_OF(i) (chances >> 8 * (i) & 255)
#define DONE(number) { mode = number; goto done; }
			ZERO(CHANCE_OF(0), DONE(0));
			ZERO(CHANCE_OF(1), DONE(1));
			ZERO(CHANCE_OF(2), DONE(2));
			ZERO(CHANCE_OF(3), goto left);
			ZERO(CHANCE_OF(6), DONE(6));
			ZERO(CHANCE_OF(7), DONE(7));
			ZERO(p[8], DONE(8));
			DONE(9);
left:
			ZERO(CHANCE_OF(4), DONE(3));
			ZERO(CHANCE_OF(5), DONE(4));
			mode = 5;
done:
			VP8_WORD_MEANS(
				__CPROVER_assert(tree.question == 9 && VP8_AT(b, value, range), "the last decision of the square");
				vp8_says_square(tree.answer);
			)
			small[4 * y + x] = up[x] = mode;
#undef DONE
#undef CHANCE_OF
#undef ZERO
		}
		side[y] = mode;
	}
#undef STILL_ENOUGH
	b->value = value;
	b->range = range;
}

/* 19.3: the modes of a macroblock, which are kept until its row is read.
 * Meaning: no-tables */
INLINE void
next_modes(const Vp8Reader *d, Bools *b, uint8_t up[4], uint8_t side[4], Modes *m)
PROMISE(
	needs(object(d, sizeof(Vp8Reader)) && BOOLS(b) && object(up, 4) && object(side, 4) && object(m, sizeof(*m)))
	writes(READING(b), bytes(up, 4), bytes(side, 4), *m)
	gives(PARTITION(b))
	VP8_WORD_MEANS(
		needs(VP8_WORD_NEXT(b) && VP8_MODE_PROBS(d) && VP8_SQUARES(up, side, m->small, 0))
		writes(VP8_MODES_WRITES)
		gives(VP8_WORD_NEXT(b) && VP8_ACCEPTS(b, before) && VP8_ONE_MODE(up, side, m))
	)
)
{
#define NEXT(chance) VP8_MODE_BIT(VP8_CHECKED(b, chance))
	VP8_WORD_MEANS(vp8_says_modes();)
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
		if (b->end - b->at >= ENOUGH_FOR_MODES)
			small_modes_surely(b, up, side, m->small);
		else
			read_small_modes(b, up, side, m->small);
	}
	m->color = !NEXT(142) ? MODE_DC : !NEXT(114) ? MODE_V : NEXT(183) ? MODE_TM : MODE_H;
#undef NEXT
}

/* Replace the four modes above this column by the four along its bottom.
 * Keep the contexts from the levels above it for the second pass over the row.
 * Meaning: no-tables */
INLINE void
mode_column(const Vp8Reader *d, Bools *b, int x, uint8_t side[4])
PROMISE(
	needs(object(d, sizeof(*d)) && BOOLS(b) && object(side, 4))
	needs(d->across >= 1 && d->across <= 1024 && x >= 0 && x < d->across && object(d->above, (d->across + 1) * sizeof(Neighbour)))
	writes(READING(b), whole(d->above), bytes(side, 4))
	gives(PARTITION(b))
	VP8_MEANS(needs(VP8_CANVAS(d)) gives(VP8_CANVAS(d)))
	VP8_MEANS(gives(VP8_FULL_ABOVE(d) == before(VP8_FULL_ABOVE(d))))
	VP8_WORD_MEANS(
		needs(VP8_WORD_NEXT(b) && VP8_MODE_PROBS(d) && VP8_ROW_AT(d, x) && every(l, 4, side[l] == said_row.side[l]))
		writes(VP8_ROW_WRITES)
		gives(VP8_WORD_NEXT(b) && VP8_ACCEPTS(b, before) && VP8_ROW_AT(d, x + 1) && every(l, 4, side[l] == said_row.side[l]))
	)
)
{
	Neighbour *const n = &d->above[x];
	VP8_WORD_MEANS(vp8_says_column(n->modes);)
	next_modes(d, b, n->modes, side, &n->next);
	VP8_WORD_MEANS(vp8_says_column_end();)
}

/* The modes of the next row. All of them are read before its levels, because the code
 * for both doesn't fit into the processor's first cache for code.
 * Meaning: no-tables */
STEP void
read_modes(Vp8Reader *d)
PROMISE(
	needs(HEADER(d) && d->across >= 1 && d->across <= 1 << 10 && object(d->above, (d->across + 1) * sizeof(Neighbour)))
	writes(READING(&d->modes), whole(d->above))
	gives(PARTITION(&d->modes))
	VP8_MEANS(needs(VP8_CANVAS(d)) gives(VP8_CANVAS(d)))
	VP8_MEANS(gives(VP8_FULL_ABOVE(d) == before(VP8_FULL_ABOVE(d))))
	VP8_WORD_MEANS(
		needs(VP8_WORD_NEXT(&d->modes) && VP8_MODES_KNOWN(d) && d->next >= 0 && d->next < 1024)
		needs(saved_mode_bools.missing == said_bools.missing)
		writes(VP8_MODES_WRITTEN)
		gives(VP8_WORD_NEXT(&d->modes) && VP8_ACCEPTS(&d->modes, before) && said_row.at == d->across)
		gives(VP8_MODES_STORED(d, 0) && saved_mode_bools.missing == said_bools.missing)
	)
)
{
	Bools b = d->modes;
	/* Outside of the picture, it's this one. */
	uint8_t side[4] = { MODE_DC, MODE_DC, MODE_DC, MODE_DC };
	VP8_WORD_MEANS(vp8_says_row_start();)
	for (int x = 0; x < d->across; x++)
	LOOP(
		writes(x, READING(&b), bytes(side, 4), whole(d->above) VP8_WORD_ALSO(VP8_ROW_WRITES))
		keeps(x >= 0 && x <= d->across && PARTITION(&b))
		VP8_MEANS(keeps(VP8_FULL_ABOVE(d) == entered(VP8_FULL_ABOVE(d)) && VP8_CANVAS(d)))
		VP8_WORD_MEANS(
			keeps(VP8_WORD_NEXT(&b) && VP8_ACCEPTS(&b, entered) && VP8_ROW_AT(d, x))
			keeps(every(k, 4, side[k] == said_row.side[k]))
		)
		lessens(d->across - x)
	)
		mode_column(d, &b, x, side);
	d->modes.at = b.at;
	d->modes.value = b.value;
	d->modes.range = b.range;
	d->modes.missing = b.missing;
	VP8_WORD_MEANS(vp8_says_mode_row_end();)
}

/* ---- Macroblocks ---- */

/* In promises: a macroblock in row d->next, and the partition with its levels */
#define NEXT_MACROBLOCK(d, b, x) (VP8_READER(d) && MACROBLOCK_IN(d, b, x))
#define MACROBLOCK_IN(d, b, x) (VP8_ROW_FITS(d) && (x) >= 0 && (x) < (d)->across && \
	object(b, sizeof(Bools)) && points((b)->data, (d)->modes.data) && PARTITION(b) && (b)->end <= (d)->size)

/* Turn the levels of a macroblock into changes. Returns which parts get some.
 * Meaning: no-tables */
static int
transform(Changes *c, const Steps steps[KINDS], int large, Found found)
PROMISE(
	needs(object(c, sizeof(Changes)) && object(steps, KINDS * sizeof(Steps)) && found >> 2 * BLOCKS == 0)
	writes(bytes(c, sizeof(Changes)))
	gives(returned >= 0 && returned <= 3)
	VP8_MEANS(
		needs(VP8_CHANGED_BLOCKS(VP8_NO_CHANGE(c), found, 0ull) && VP8_UNCHANGED && VP8_ONLY_LEVELS(c) && VP8_BITS_FIT(BLOCKS))
		needs(said_blocks.next == BLOCKS && said_blocks.large == large && said_blocks.found == found && (large || !(found & 3)))
		writes(VP8_SAID_CHANGES, said_part_from)
		gives(VP8_CHANGED_PARTS(VP8_NO_CHANGE(c), returned) && VP8_SECOND_IS(1, before(VP8_SECOND_STEP(steps))) &&
			VP8_CHANGE_IS(VP8_IN_CHANGES(c), before(VP8_ANY_STEP(steps, large))))
	)
)
{
	Found brightness = (uint32_t) (found >> 2 * FIRST_BRIGHTNESS), colors = found >> 2 * FIRST_COLOR, spread = 0;
	/* Without levels in their block, the first ones of all others are zero. */
	if (found & 3)
		spread = second_transform(c->second[0], steps[SECOND], c->y);
	brightness |= spread & ~(brightness / MANY);
	vp8_says_part_from(FIRST_BRIGHTNESS);
	if (brightness)
		transform_blocks(c->y, brightness, steps[large ? WITHOUT_FIRST : COMPLETE]);
	vp8_says_part_from(FIRST_COLOR);
	if (colors)
		transform_blocks(c->color, colors, steps[COLOR]);
	return parts_of(found, spread);
}

/* Each segment has a proof of its own, see "cases" in prove.mjs. The prover can't look up steps if it doesn't know
 * which ones they are. */
#ifdef FOR_SEGMENT
#define KNOWN_SEGMENT(segment) FOR_SEGMENT
#else
#define KNOWN_SEGMENT(segment) (segment)
#endif

/* Read the levels of a macroblock, and turn them into changes. Meaning: cases FOR_SEGMENT:4; no-tables */
static void
read_levels(Vp8Reader *d, int x, int large, int segment, Bools *b, Changes *c)
PROMISE(
	needs(VP8_READER_WITHOUT_CHANGES(d) && MACROBLOCK_IN(d, b, x) && object(c, sizeof(*c)) && (uintptr_t) c % 32 == 0)
	needs(large >= 0 && large <= 1 && segment >= 0 && segment <= 3 && segment == KNOWN_SEGMENT(segment))
	writes(READING(b), VP8_ALL_OF(c), d->left.full, whole(d->above))
	gives(PARTITION(b))
	VP8_MEANS(needs(VP8_CANVAS(d)) gives(VP8_CANVAS(d)))
	VP8_MEANS(
		needs(VP8_BOOLS(b) && VP8_AT_START && VP8_CAN_BEGIN(b) && said_bools.missing == 0 && VP8_OUTSIDE(d->above[x].full + d->left.full))
		needs(VP8_RIGHT_CHANCES(d) && VP8_NO_CHANGE(c) && VP8_UNCHANGED)
		writes(VP8_SAID_BLOCKS, VP8_SAID_CHANGES, said_part_from)
		gives(VP8_SECOND_IS(1, before(VP8_SECOND_STEP(d->steps[segment]))) &&
			VP8_CHANGE_IS(VP8_IN_CHANGES(c), before(VP8_ANY_STEP(d->steps[segment], large))))
		gives(VP8_BOOLS(b) && VP8_LOADED(b, b->value) && (said_bools.missing || said_empty || !b->missing))
		gives(said_blocks.next == BLOCKS && said_blocks.large == large && said_blocks.outside == before(d->above[x].full) + before(d->left.full))
		gives(d->above[x].full == VP8_ABOVE(VP8_KEEP(large, before(d->above[x].full), VP8_FULL)))
		gives(d->left.full == VP8_LEFT(VP8_KEEP(large, before(d->left.full), VP8_FULL)))
		gives((VP8_HAS_COLUMN(d) && x == any_column) || VP8_FULL_ABOVE(d) == before(VP8_FULL_ABOVE(d)) || (!VP8_HAS_COLUMN(d) && x == 0))
		gives(VP8_CHANGED_PARTS(VP8_NO_CHANGE(c), c->parts))
		VP8_FRAME_MEANS(gives(VP8_MODES_STAY(d, before)))
	)
)
{
	int16_t (*const levels)[16] = c->second;
	const Steps *const steps = d->steps[KNOWN_SEGMENT(segment)];
	Neighbour *const above = &d->above[x];
	const uint64_t contexts = above->full + d->left.full;
	const Bools start = *b;
	Found found;
	int parts;
	if (!d->tables || !read_quickly(d->tables, b, steps, large, contexts, levels, &found, &parts)) {
		if (d->tables) {
			/* It came near the end of the data, so read the macroblock again. */
			b->at = start.at;
			b->value = start.value;
			b->range = start.range;
			memset(c, 0, sizeof(*c));
			vp8_says_again(b);
		}
		found = read_slowly(d->chances, b, large, contexts, levels);
		parts = transform(c, steps, large, found);
	}
	c->parts = parts;
	keep_full(&above->full, &d->left.full, found, large);
}

/* Draw a macroblock from its modes and changes between those above and on the left,
 * and keep there what the next ones need of it. Meaning: no-tables; separate */
INLINE void
draw_between(Blocks *to, Changes *c, const Modes *m, Border *above, const uint8_t right[4], Border *left, Corner *corner, int up, int side)
PROMISE(
	needs(object(to, sizeof(Blocks)) && object(c, sizeof(Changes)) && object(m, sizeof(Modes)) && object(above, sizeof(Border)))
	needs(object(right, 4) && object(left, sizeof(Border)) && object(corner, sizeof(Corner)) && up >= 0 && up <= 1 && side >= 0 && side <= 1)
	writes(VP8_ALL_OF(c), *to, *above, *left, *corner)
	VP8_MEANS(
		needs(VP8_CHANGED_PARTS(VP8_NO_CHANGE(c), c->parts))
		writes(VP8_SAID_PARTS)
		gives(m->brightness == MODE_SMALL || VP8_LARGE_IS(said_large, m->brightness, up, side, before(c->parts) & 1, before(above->y[any_place & 15]),
			before(left->y[any_place & 15]), before(corner->y), before(VP8_IN_Y(c)), VP8_LANE_AT(to->y[VP8_SMALL_BLOCK], any_place)))
		gives(m->brightness != MODE_SMALL || !VP8_IN(1, 17) || (said_small.calls == 1 && said_small.mode == (m->small[VP8_SMALL_BLOCK] & 15) &&
			said_small.change == before(VP8_IN_Y(c)) && said_small.sample == VP8_LANE_AT(to->y[VP8_SMALL_BLOCK], any_place)))
		gives(m->brightness != MODE_SMALL || !VP8_IN(1, 17) || said_small.edge == VP8_SMALL_EDGE(before, to, above, right, left, corner))
		gives(VP8_LARGE_IS(said_colors, m->color, up, side, before(c->parts) >> 1 != 0, before(above->color[any_place & 15]), before(left->color[any_place & 15]),
			VP8_PLACE_IN < 8 ? before(corner->u) : before(corner->v), before(VP8_IN_COLOR(c)), VP8_LANE_AT(to->color[VP8_COLOR_BLOCK], any_place)))
		gives(VP8_KEEPS_SIDES(before, to, above, left, corner))
		gives(VP8_NO_CHANGE(c))
	)
)
{
	const int parts = c->parts;
	if (m->brightness != MODE_SMALL)
		draw_large(to, c, parts & 1, m->brightness, above, left, corner, up, side);
	else
		draw_small(to, c, m->small, above, right, left, corner);
	draw_colors(to, c, parts >> 1, m->color, above, left, corner, up, side);
	keep_sides(to, above, left, corner);
}

/* Draw macroblock x of the next row from its modes and changes. Meaning: no-tables; separate; parts 8 */
static void
draw(Vp8Reader *d, int x, const Modes *m, Changes *c)
PROMISE(
	needs(object(d, sizeof(Vp8Reader)) && d->across >= 1 && d->across <= 1 << 10 && object(d->above, (d->across + 1) * sizeof(Neighbour)))
	needs(x >= 0 && x < d->across && object(m, sizeof(*m)) && object(c, sizeof(*c)))
	writes(VP8_ALL_OF(c), bytes(d->blocks, sizeof(d->blocks)), bytes(&d->left, sizeof(d->left)), d->corner, whole(d->above))
	VP8_MEANS(
		needs(VP8_CHANGED_PARTS(VP8_NO_CHANGE(c), c->parts))
		writes(VP8_SAID_PARTS)
		gives(m->brightness == MODE_SMALL || VP8_LARGE_IS(said_large, m->brightness, d->next > 0, x > 0, before(c->parts) & 1, before(d->above[x].samples.y[any_place & 15]),
			before(d->left.samples.y[any_place & 15]), before(d->corner.y), before(VP8_IN_Y(c)), VP8_LANE_AT(VP8_DRAWN_AT(d, x)->y[VP8_SMALL_BLOCK], any_place)))
		gives(m->brightness != MODE_SMALL || !VP8_IN(1, 17) || (said_small.calls == 1 && said_small.mode == (m->small[VP8_SMALL_BLOCK] & 15) &&
			said_small.change == before(VP8_IN_Y(c)) && said_small.sample == VP8_LANE_AT(VP8_DRAWN_AT(d, x)->y[VP8_SMALL_BLOCK], any_place) &&
			said_small.edge == VP8_SMALL_EDGE(before, VP8_DRAWN_AT(d, x), &d->above[x].samples, d->above[x + 1].samples.y, &d->left.samples, &d->corner)))
		gives(VP8_LARGE_IS(said_colors, m->color, d->next > 0, x > 0, before(c->parts) >> 1 != 0, before(d->above[x].samples.color[any_place & 15]), before(d->left.samples.color[any_place & 15]),
			VP8_PLACE_IN < 8 ? before(d->corner.u) : before(d->corner.v), before(VP8_IN_COLOR(c)), VP8_LANE_AT(VP8_DRAWN_AT(d, x)->color[VP8_COLOR_BLOCK], any_place)))
		gives(VP8_KEEPS_SIDES(before, VP8_DRAWN_AT(d, x), &d->above[x].samples, &d->left.samples, &d->corner))
		gives(!VP8_OTHER_COLUMN(d, x) || (VP8_COLUMN_SAMPLES(d, y) == before(VP8_COLUMN_SAMPLES(d, y)) && VP8_COLUMN_SAMPLES(d, color) == before(VP8_COLUMN_SAMPLES(d, color))))
		gives(VP8_NO_CHANGE(c))
		gives(d->left.full == before(d->left.full))
		gives(VP8_FULL_ABOVE(d) == before(VP8_FULL_ABOVE(d)))
		VP8_FRAME_MEANS(gives(VP8_MODES_STAY(d, before)))
	)
)
{
	Neighbour *const above = &d->above[x];
	draw_between(&d->blocks[x % DRAWN_AT_ONCE], c, m, &above->samples, above[1].samples.y, &d->left.samples, &d->corner, d->next > 0, x > 0);
}

/* Draw macroblock x of the next row. Meaning: no-tables; separate */
static void
draw_macroblock(Vp8Reader *d, int x)
PROMISE(
	needs(VP8_READER(d) && VP8_ROW_FITS(d) && x >= 0 && x < d->across)
	writes(VP8_CHANGED_NUMBERS(d), whole(d->above), whole(d->changes))
	VP8_MEANS(
		writes(VP8_SAID_DRAWN)
		needs(VP8_WAITING_FROM(d, x) && VP8_DRAWN(d, x) && VP8_CANVAS(d))
		gives(VP8_WAITING_FROM(d, x + 1) && VP8_DRAWN(d, x + 1) && VP8_CANVAS(d))
		gives(d->left.full == before(d->left.full) && VP8_FULL_ABOVE(d) == before(VP8_FULL_ABOVE(d)))
		VP8_FRAME_MEANS(gives(VP8_MODES_STAY(d, before)))
	)
)
{
	const Modes m = d->above[x].next;
	vp8_says_drawn(d, x);
	draw(d, x, &m, &d->changes[x]);
	vp8_says_canvas(x, &d->blocks[x % DRAWN_AT_ONCE]);
}

/* Put macroblock x into the picture, and smooth its edges. Those between its blocks
 * stay if nothing was added to a single prediction. */
static void
put_macroblock(Vp8Reader *d, int x)
PROMISE(
	needs(VP8_READER(d) && VP8_ROW_FITS(d) && x >= 0 && x < d->across)
	writes(whole(d->planes))
	VP8_MEANS(gives(!VP8_FINISHED(d, d->next) || VP8_SAMPLE_IN(d) == before(VP8_SAMPLE_IN(d))))
)
{
	const Modes *const m = &d->above[x].next;
	const int small = m->brightness == MODE_SMALL, stride = d->rows.stride, y = d->next - d->first;
	const Smoothing *const s = &d->smoothing[m->segment & 3][small];
	const Seams seams = { s->level && x, s->level && d->next, s->level && (small || d->changes[x].parts), !d->simple };
	/* Each plane of a color has a quarter of the samples. */
	const uint32_t plane = product(d->room, stride), row = line_start(y, d->room, stride);
	(void) product(y, stride);
	put_smoothed(&d->blocks[x % DRAWN_AT_ONCE], d->planes, 16 * row + 16 * x, 16 * plane + 4 * row + 8 * x, 4 * plane, stride, s, seams);
}

/* Draw the macroblocks from x on of the next row, then put them into the picture.
 * Meaning: no-tables; separate */
static void
show_macroblocks(Vp8Reader *d, int x, int end)
PROMISE(
	needs(VP8_READER(d) && VP8_ROW_FITS(d) && x >= 0 && x < end && end <= d->across && end - x <= DRAWN_AT_ONCE)
	writes(VP8_CHANGED_MACROBLOCK(d))
	VP8_MEANS(
		writes(VP8_SAID_DRAWN)
		needs(VP8_WAITING_FROM(d, x) && VP8_DRAWN(d, x) && VP8_CANVAS(d))
		gives(VP8_WAITING_FROM(d, end) && VP8_DRAWN(d, end) && VP8_CANVAS(d))
		gives(!VP8_FINISHED(d, d->next) || VP8_SAMPLE_IN(d) == before(VP8_SAMPLE_IN(d)))
		gives(d->left.full == before(d->left.full) && VP8_FULL_ABOVE(d) == before(VP8_FULL_ABOVE(d)))
		VP8_FRAME_MEANS(gives(VP8_MODES_STAY(d, before)))
	)
)
{
	for (int i = x; i < end; i++)
	LOOP(
		writes(i, VP8_CHANGED_NUMBERS(d), whole(d->above), whole(d->changes) VP8_ALSO(VP8_SAID_DRAWN))
		keeps(i >= x && i <= end)
		VP8_MEANS(
			keeps(VP8_WAITING_FROM(d, i) && VP8_DRAWN(d, i) && VP8_CANVAS(d))
			keeps(d->left.full == entered(d->left.full) && VP8_FULL_ABOVE(d) == entered(VP8_FULL_ABOVE(d)))
			VP8_FRAME_MEANS(keeps(VP8_MODES_STAY(d, entered)))
		)
		lessens(end - i)
	)
		draw_macroblock(d, i);
	for (int i = x; i < end; i++)
	LOOP(
		writes(i, whole(d->planes))
		keeps(i >= x && i <= end)
		VP8_MEANS(keeps(!VP8_FINISHED(d, d->next) || VP8_SAMPLE_IN(d) == entered(VP8_SAMPLE_IN(d))))
		lessens(end - i)
	)
		put_macroblock(d, i);
}

/* Read the levels of macroblock x of the next row. Returns 0 if data are missing.
 * Meaning: no-tables; separate */
static int
read_macroblock(Vp8Reader *d, Bools *b, int x)
PROMISE(
	needs(NEXT_MACROBLOCK(d, b, x))
	writes(READING(b), d->left.full, whole(d->above), whole(d->changes))
	gives(PARTITION(b))
	VP8_MEANS(needs(VP8_CANVAS(d)) gives(VP8_CANVAS(d)))
	VP8_MEANS(
		needs(VP8_BOOLS(b) && VP8_CAN_BEGIN(b) && VP8_RIGHT_CHANCES(d) && VP8_WAITING(d, x) && VP8_CLEAN(d, x) && VP8_SIDES(d) && x == said_rows.x)
		writes(VP8_SAID_ROWS)
		gives(!returned || (VP8_BOOLS(b) && VP8_LOADED(b, b->value) && !b->missing && VP8_WAITING(d, x + 1) && VP8_CLEAN(d, x + 1) && VP8_SIDES(d)))
		gives(said_rows.x == x + 1 && said_rows.y == before(said_rows.y) && (returned || said_bools.missing || said_empty))
		gives(said_empty == before(said_empty))
		VP8_FRAME_MEANS(needs(VP8_MODES_STORED(d, x)) gives(VP8_MODES_STAY(d, before)))
	)
)
{
	Neighbour *const above = &d->above[x];
	const int skipped = above->next.skipped, small = above->next.brightness == MODE_SMALL, segment = above->next.segment & 3;
	vp8_says_begins(b);
	vp8_says_any_column(d, x);
	vp8_says_macroblock(x, skipped, !small, above->full, d->left.full);
	vp8_says_modes_used(x, skipped, !small, segment);
	if (!skipped)
		read_levels(d, x, !small, segment, b, &d->changes[x]);
	else {
		d->changes[x].parts = 0;
		/* Without a block for the first levels, the last one still counts. */
		above->full &= small;
		d->left.full &= small;
	}
	vp8_says_macroblock_end(x, !small);
	vp8_says_waiting(d, x, skipped);
	return !b->missing;
}

/* ---- Rows ---- */

/* The samples and blocks outside of the picture: those above are 127, and those on
 * the left 129. The corner is one of the latter, except in the first row. The last
 * macroblock has nobody above it on the right, so the last sample goes on. */
static void
set_outside(Vp8Reader *d)
PROMISE(
	needs(VP8_READER(d)) writes(bytes(&d->left, sizeof(d->left)), d->corner, whole(d->above))
	VP8_MEANS(
		gives(d->left.full == 0 && VP8_FULL_ABOVE(d) == before(VP8_FULL_ABOVE(d)))
		gives(d->left.samples.y[any_place & 15] == 129 && d->left.samples.color[any_place & 15] == 129)
		gives(d->corner.y == (d->next ? 129 : 127) && d->corner.u == d->corner.y && d->corner.v == d->corner.y)
		gives(VP8_COLUMN_SAMPLES(d, color) == before(VP8_COLUMN_SAMPLES(d, color)))
		gives(VP8_COLUMN_SAMPLES(d, y) == (d->next && any_column == d->across && VP8_PLACE_IN < 4 ? before(d->above[d->across - 1].samples.y[15]) : before(VP8_COLUMN_SAMPLES(d, y))))
		VP8_FRAME_MEANS(gives(VP8_MODES_STAY(d, before)))
	)
)
{
	memset(&d->left, 0, sizeof(d->left));
	memset(&d->left.samples, 129, sizeof(d->left.samples));
	memset(&d->corner, d->next ? 129 : 127, sizeof(d->corner));
	if (d->next)
		memset(d->above[d->across].samples.y, d->above[d->across - 1].samples.y[15], 4);
}

/* Move some bytes to the start of a plane, which begins at `first`. Meaning: z3 */
INLINE void
move_plane(uint8_t *planes, uint32_t first, uint32_t from, uint32_t size)
PROMISE(
	needs(first <= 1u << 30 && from <= 1u << 30 && size <= 1u << 30 && object(planes, first + from + size)) writes(bytes(planes + first, size))
	VP8_MEANS(gives(!VP8_IN_PLANE(first, size) || planes[VP8_SAMPLE] == before(planes[VP8_IN_PLANE(first, size) ? VP8_SAMPLE + from : 0])))
)
{
	memmove(planes + first, planes + first + from, size);
}

/* Move rows to the start of each plane. The numbers are those of a color with 4 rows of brightness: `plane` bytes
 * for all rows, and the first `size` of those from `from` on. Meaning: no-tables */
static void
move_planes(uint8_t *planes, uint32_t plane, uint32_t from, uint32_t size)
PROMISE(
	needs(plane <= 1 << 25 && from <= plane && size <= plane - from && object(planes, 24 * plane)) writes(bytes(planes, 24 * plane))
	VP8_MEANS(gives(!VP8_MOVES(plane, size) || planes[VP8_SAMPLE] == before(planes[VP8_MOVES(plane, size) ? VP8_SAMPLE + VP8_MOVE_SIZE(size, from) : 0])))
)
{
	move_plane(planes, 0, 16 * from, 16 * size);
	move_plane(planes, 16 * plane, 4 * from, 4 * size);
	move_plane(planes, 20 * plane, 4 * from, 4 * size);
}

/* Make room for the next row of macroblocks. It changes the last eight rows before
 * it, and the reader can still want to see some. Meaning: no-tables */
static void
move_rows(Vp8Reader *d)
PROMISE(
	needs(VP8_READER(d) && d->next < d->down)
	writes(d->first, d->rows.first, whole(d->planes))
	gives(VP8_READER_STATE(d) && VP8_ROW_FITS(d) && VP8_STILL_THERE(d))
	VP8_MEANS(
		gives(d->first == (d->next - before(d->first) < d->room ? before(d->first) : d->next - d->kept - 1))
		gives(!VP8_IN_ROWS(d, d->next) || VP8_SAMPLE_IN(d) == before(VP8_MOVED_SAMPLE(d)))
	)
)
{
	const int now = d->next - d->first;
	if (now < d->room)
		return;
	const int left = d->kept + 1, gone = now - left, stride = d->rows.stride;
	inside(gone, left, d->room, stride);
	const uint32_t plane = product(d->room, stride), from = product(gone, stride), size = product(left, stride);
	move_planes(d->planes, plane, from, size);
	d->first += gone;
	d->rows.first = 16 * d->first;
}

/* Meaning: no-tables; separate */
int
vp8_more(Vp8Reader *d)
{
	/* All partitions are from the same data. */
	Bools *const part = &d->parts[d->next & d->last_part], b = *part;
	b.data = d->modes.data;
	vp8_says_moved(d);
	move_rows(d);
	set_outside(d);
	vp8_says_mode_row(d);
	read_modes(d);
	vp8_says_new_row(&b, d->next & d->last_part, d->last_part + 1);
	/* The code for the levels and the one for the samples don't fit into the
	 * processor's first cache for code together, so each of them gets a whole row. */
	for (int x = 0; x < d->across; x++)
	LOOP(
		writes(x, READING(&b), d->left.full, whole(d->above), whole(d->changes) VP8_ALSO(VP8_SAID_ROWS))
		keeps(x >= 0 && x <= d->across && PARTITION(&b))
		VP8_MEANS(
			keeps(VP8_BOOLS(&b) && VP8_CAN_BEGIN(&b) && VP8_WAITING(d, x) && VP8_CLEAN(d, x) && VP8_SIDES(d) && VP8_CANVAS(d))
			keeps(said_rows.x == x && said_rows.y == d->next && (x == 0 || !b.missing))
			VP8_FRAME_MEANS(keeps(VP8_MODES_STORED(d, x)))
		)
		lessens(d->across - x)
	)
		if (!read_macroblock(d, &b, x))
			return 0;
	for (int x = 0; x < d->across; x += DRAWN_AT_ONCE)
	LOOP(
		writes(x, VP8_CHANGED_MACROBLOCK(d) VP8_ALSO(VP8_SAID_DRAWN))
		keeps(x >= 0 && x <= d->across + DRAWN_AT_ONCE - 1)
		VP8_MEANS(
			keeps(VP8_WAITING_FROM(d, x) && VP8_DRAWN(d, x) && VP8_SIDES(d) && VP8_CANVAS(d))
			keeps(!VP8_FINISHED(d, d->next) || VP8_SAMPLE_IN(d) == entered(VP8_SAMPLE_IN(d)))
			VP8_FRAME_MEANS(keeps(VP8_AFTER_MODES(d)))
		)
		lessens(d->across + DRAWN_AT_ONCE - x)
	)
		show_macroblocks(d, x, x + DRAWN_AT_ONCE < d->across ? x + DRAWN_AT_ONCE : d->across);
	if (d->modes.missing)
		return 0;
	*part = b;
	vp8_says_row_end(&b, d->next & d->last_part);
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

/* Get the memory for the rows. Returns 0 if there isn't enough.
 * Meaning: no-tables */
static int
get_memory(Vp8Reader *d)
PROMISE(
	needs(object(d, sizeof(Vp8Reader)) && VP8_READER_SIZES(d) && d->rows.stride <= 1 << 15 && d->tables == NULL)
	writes(pointer(d->above), pointer(d->changes), pointer(d->planes), pointer(d->tables), heap)
	gives(returned ? VP8_READER_MEMORY(d) : OWNED(d->above) && OWNED(d->changes) && OWNED(d->planes) && OWNED(d->tables))
	VP8_WORD_MEANS(
		needs(!said_memory.requests && !said_memory.failed)
		writes(said_memory.requests, said_memory.failed)
		gives(VP8_ALLOCATION(d, returned))
	)
)
{
	const int stride = d->rows.stride;
	d->above = VP8_ALLOC(0, calloc(d->across + 1, sizeof(*d->above)));
	d->changes = VP8_ALLOC(1, aligned_alloc(32, d->across * sizeof(*d->changes)));
	d->planes = VP8_ALLOC(2, malloc(planes_size(d->room, stride)));
	if (!d->above || !d->changes || !d->planes)
		return 0;
	if (d->bytes < FEW_BYTES)
		return 1;
	d->tables = VP8_ALLOC(3, aligned_alloc(16, KINDS * sizeof(*d->tables)));
	return d->tables != NULL;
}

/* Starting the samples of one neighbour leaves its modes and the indication
 * of nonzero levels alone.
 * Meaning: no-tables */
INLINE void
start_border(Vp8Reader *d, int x)
PROMISE(
	needs(object(d, sizeof(*d)) && d->across >= 1 && d->across <= 1024 && object(d->above, (d->across + 1) * sizeof(Neighbour)))
	needs(x >= 0 && x <= d->across)
	writes(whole(d->above))
	VP8_MEANS(gives(VP8_STARTED_COLUMN(d, y, x, before) && VP8_STARTED_COLUMN(d, color, x, before)))
	VP8_WORD_MEANS(needs(VP8_NO_MODE_ABOVE(d)) gives(VP8_NO_MODE_ABOVE(d)))
)
{
	memset(&d->above[x].samples, 127, sizeof(d->above[x].samples));
}

/* The samples above the picture, before the first row.
 * Meaning: no-tables */
INLINE void
start_neighbours(Vp8Reader *d)
PROMISE(
	needs(object(d, sizeof(*d)) && d->across >= 1 && d->across <= 1024 && object(d->above, (d->across + 1) * sizeof(Neighbour)))
	writes(whole(d->above))
	VP8_MEANS(gives(VP8_COLUMN_SAMPLES(d, y) == 127 && VP8_COLUMN_SAMPLES(d, color) == 127))
	VP8_WORD_MEANS(needs(VP8_NO_MODE_ABOVE(d)) gives(VP8_NO_MODE_ABOVE(d)))
)
{
	for (int x = 0; x <= d->across; x++)
	LOOP(
		writes(x, whole(d->above))
		keeps(x >= 0 && x <= d->across + 1)
		VP8_MEANS(keeps(x <= VP8_ANY_COLUMN(d) || (VP8_COLUMN_SAMPLES(d, y) == 127 && VP8_COLUMN_SAMPLES(d, color) == 127)))
		VP8_WORD_MEANS(keeps(VP8_NO_MODE_ABOVE(d)))
		lessens(d->across + 1 - x)
	)
		start_border(d, x);
}

/* Everything of vp8_open() but the changes, which would make the proof for its tables too
 * large. Meaning: no-tables */
static int
open_picture(Vp8Reader *d, const uint8_t *data, size_t size, int w, int h, int kept)
PROMISE(VP8_OPENS(d, data, size, w, h, kept))
{
	VP8_WORD_MEANS(vp8_says_file();)
	const int first = first_part(data, size, w, h);
	if (first < 0)
		return 422;
	memset(d, 0, sizeof(*d));
	d->size = size;
	d->modes = start_bools(data, 10, 10 + first);
	VP8_WORD_MEANS(__CPROVER_assert(VP8_STARTED(d->modes, said_file.data, 10, said_source.end), "the first partition starts after the tag");)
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
	VP8_WORD_MEANS(vp8_says_mode_start(d);)
	const uint32_t all = planes_size(d->room, d->rows.stride), plane = (all - d->rows.stride) / 6 * 4;
	d->rows.y = d->planes;
	d->rows.u = plane;
	d->rows.v = plane + plane / 4;
	d->rows.room = 16 * d->room;
	start_neighbours(d);
#define MAKE(t, p, first) { VP8_WORD_MEANS(vp8_says_table_input(d, t, p, first);) level_tables(t, p, first); }
	for (int i = 0; d->tables && i < KINDS; i++)
#ifndef VP8_MODES_SAYS
	LOOP(writes(i; d->tables != NULL: whole(d->tables)) keeps(i >= 0 && i <= KINDS) lessens(KINDS - i))
#endif
		MAKE(&d->tables[i], d->chances[i], i == WITHOUT_FIRST)
#undef MAKE
	VP8_OPEN_LEVELS(d);
	return 0;
}

/* Nothing has changed before the first row. */
static void
clear_changes(Vp8Reader *d)
PROMISE(
	needs(object(d, sizeof(Vp8Reader)) && d->across >= 1 && d->across <= 1 << 10 && object(d->changes, d->across * sizeof(Changes)))
	writes(whole(d->changes))
	VP8_MEANS(gives(VP8_CLEAN(d, 0)))
)
{
	memset(d->changes, 0, d->across * sizeof(*d->changes));
}

/* Meaning: no-tables */
int
vp8_open(Vp8Reader *d, const uint8_t *data, size_t size, int w, int h, int kept)
{
	const int status = open_picture(d, data, size, w, h, kept);
	if (!status)
		clear_changes(d);
	return status;
}

void
vp8_close(Vp8Reader *d)
{
	free(d->tables);
	free(d->changes);
	free(d->above);
	free(d->planes);
}
