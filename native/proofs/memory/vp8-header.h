/* The first partition and the spans behind it, as in Spec/Vp8HeaderPlaces.lean.
 * Keep the input file and the dimensions apart from what the reader stores.
 *
 * vp8_take_word() gives the next number of the file. What this program does with it, and which
 * number it wants next, is in functions of their own: lean.mjs translates them, and
 * Spec/Vp8SameHeader.lean proves that they do the same as the program there. */
#pragma once

static struct {
	const uint8_t *data;
	uint32_t size;
	int width, height, kept;
} said_file;

#define VP8_FILE(p, n, w, h) (points(said_file.data, p) && said_file.size == (n) && said_file.width == (w) && said_file.height == (h))
#define VP8_HEADER_SIZE(p) ((p)[0] / 32 + 8 * (p)[1] + 2048 * (p)[2])
#define VP8_DIMENSION(p, i) ((p)[i] + 256 * ((p)[(i) + 1] % 64))
/* The three flag bits are key frame (0), high bit of version (0), visible (1). */
#define VP8_FIRST_PART(p, n, w, h) ((n) < 10 || ((p)[0] & 25) != 16 || (p)[3] != 157 || (p)[4] != 1 || (p)[5] != 42 || \
	VP8_DIMENSION(p, 6) != (w) || VP8_DIMENSION(p, 8) != (h) || VP8_HEADER_SIZE(p) > (n) - 10 ? -1 : VP8_HEADER_SIZE(p))

static int
vp8_first_part(const uint8_t *p, uint32_t n, int w, int h)
{
	return VP8_FIRST_PART(p, n, w, h);
}

/* The four limits of smoothing for every lane. */
#define VP8_CLAMP(v, most) ((v) <= 0 ? 0 : (v) < (most) ? (v) : (most))
#define VP8_RAW(level, sharp) ((level) / ((sharp) > 4 ? 4 : (sharp) ? 2 : 1))
#define VP8_BOUND(level, sharp) ((sharp) && VP8_RAW(level, sharp) > 9 - (sharp) ? 9 - (sharp) : VP8_RAW(level, sharp))
#define VP8_LIMIT(level, sharp) (VP8_BOUND(level, sharp) ? VP8_BOUND(level, sharp) : 1)
#define VP8_ROUGH(level, simple) ((simple) ? 0 : (level) >= 40 ? 3 : (level) >= 15 ? 2 : 1)
#define VP8_INNER(level, sharp) (2 * (level) + VP8_LIMIT(level, sharp))
#define VP8_OUTER(level, sharp) (VP8_INNER(level, sharp) + 4)
#define VP8_INTERIOR(level, sharp, simple) ((simple) ? 255 : VP8_LIMIT(level, sharp))
#define VP8_LANE(s, l, sharp, simple, k) (wasm_u8x16_extract_lane((s).outer, k) == VP8_OUTER(l, sharp) && \
	wasm_u8x16_extract_lane((s).inner, k) == VP8_INNER(l, sharp) && \
	wasm_u8x16_extract_lane((s).interior, k) == VP8_INTERIOR(l, sharp, simple) && \
	wasm_u8x16_extract_lane((s).rough, k) == VP8_ROUGH(l, simple))

/* readHeader. Every group of numbers is read exactly once, in this order. */
enum {
	VP8_SEGMENTS, VP8_FILTER, VP8_PARTITIONS, VP8_QUANTIZER,
	VP8_REFRESH, VP8_CHANCES_START, VP8_SKIPS, VP8_HEADER_END, VP8_BAD_PARTS
};
static int said_phase;
#define VP8_HEADER_AT(d, stage) (said_phase == (stage) && (d)->size == said_file.size && \
	(d)->modes.data == said_file.data && VP8_WORD_NEXT(&(d)->modes))
#define VP8_HEADER_BEHIND(d, stage) (VP8_HEADER_AT(d, stage) && VP8_ACCEPTS(&(d)->modes, before))
#define VP8_HEADER_WRITES said_phase, said_bools, said_word

/* readSegments. With no segmentation, no map is read. With segmentation and
 * no map, the three unused bytes are set to 255. */
enum { SEG_USED, SEG_MAP, SEG_DATA, SEG_ABSOLUTE, SEG_STEP, SEG_LEVEL, SEG_NEW, SEG_VALUE, SEG_END };
static struct {
	int question, index;
	int used, absolute, step[4], level[4];
} said_segments;

#define VP8_SEGMENT_PROBS(d) (said_probs.map == (d)->has_map && every(g, 3, said_probs.segment[g] == (d)->segment_chances[g]))
#define VP8_SEGMENT_VALUES(s) ((s)->used == said_segments.used && (s)->absolute == said_segments.absolute && \
	(!(s)->absolute || (s)->used) && every(j, 4, (s)->step[j] == said_segments.step[j] && (s)->level[j] == said_segments.level[j]))
#define VP8_ZERO_MAP(d) (!(d)->has_map && every(j, 3, !(d)->segment_chances[j]))
#define VP8_SEGMENT_WRITES said_segments, said_probs.map, bytes(said_probs.segment, 3)

static void
vp8_says_segments(void)
{
	said_segments.question = said_segments.index = said_segments.used = said_segments.absolute = 0;
	said_segments.step[0] = said_segments.step[1] = said_segments.step[2] = said_segments.step[3] = 0;
	said_segments.level[0] = said_segments.level[1] = said_segments.level[2] = said_segments.level[3] = 0;
	said_probs.map = 0;
	said_probs.segment[0] = said_probs.segment[1] = said_probs.segment[2] = 0;
}

static void
vp8_says_map(void)
{
	said_segments.index = 0;
	said_segments.question = said_probs.map ? SEG_NEW : SEG_END;
}

/* The bits of the next number, and whether it has a sign */
static int
vp8_segment_bits(void)
{
	const int q = said_segments.question;
	return q == SEG_STEP ? 7 : q == SEG_LEVEL ? 6 : q == SEG_VALUE ? 8 : 1;
}

static int
vp8_segment_signed(void)
{
	return said_segments.question == SEG_STEP || said_segments.question == SEG_LEVEL;
}

static void
vp8_segment_next(void)
{
	said_segments.index++;
	said_segments.question = said_segments.index == 3 ? SEG_END : SEG_NEW;
}

static void
vp8_segment_answer(int v)
{
	const int i = said_segments.index;
	__CPROVER_assert(said_segments.question >= SEG_USED && said_segments.question <= SEG_VALUE, "another number of the segments is needed");
	switch (said_segments.question) {
	case SEG_USED:
		said_segments.used = v;
		said_segments.question = v ? SEG_MAP : SEG_END;
		if (v)
			said_probs.segment[0] = said_probs.segment[1] = said_probs.segment[2] = 255;
		break;
	case SEG_MAP:
		said_probs.map = v;
		said_segments.question = SEG_DATA;
		break;
	case SEG_DATA:
		if (v)
			said_segments.question = SEG_ABSOLUTE;
		else
			vp8_says_map();
		break;
	case SEG_ABSOLUTE:
		said_segments.absolute = v;
		said_segments.question = SEG_STEP;
		break;
	case SEG_STEP:
		said_segments.step[i] = v;
		said_segments.index = i == 3 ? 0 : i + 1;
		said_segments.question = i == 3 ? SEG_LEVEL : SEG_STEP;
		break;
	case SEG_LEVEL:
		said_segments.level[i] = v;
		said_segments.index++;
		if (said_segments.index == 4)
			vp8_says_map();
		break;
	case SEG_NEW:
		if (v)
			said_segments.question = SEG_VALUE;
		else
			vp8_segment_next();
		break;
	default:
		said_probs.segment[i] = v;
		vp8_segment_next();
	}
}

static int
vp8_says_segment(int value)
{
	vp8_segment_answer(vp8_take_word(vp8_segment_signed() ? VP8_SIGNED : VP8_NUMBER, vp8_segment_bits()));
	if (said_segments.question == SEG_END)
		said_phase = VP8_FILTER;
	return value;
}

/* readChanges. The arguments have to be the rows that readChances selected.
 * The update decision either supplies a new byte or keeps the default. */
static const uint8_t *said_updates, *said_usual;
static struct {
	int index, replace;
	uint8_t values[11];
} said_changes;
static struct {
	int row, value;
} said_chances;
#define VP8_CHANGES(p, n) (said_changes.index == (n) && every(j, 11, j >= (n) || (p)[j] == said_changes.values[j]))

static void
vp8_says_changes(void)
{
	said_changes.index = 0;
}

/* The probabilities of the current row. Vp8SameChances.lean compares them with the definition. */
#define VP8_CHANCES_OF(table) (table)[said_chances.row / 24][said_chances.row / 3 % 8][said_chances.row % 3]

static int
vp8_update_chance(void)
{
	return VP8_CHANCES_OF(vp8_update_probs)[said_changes.index];
}

static int
vp8_usual_chance(void)
{
	return VP8_CHANCES_OF(vp8_token_probs)[said_changes.index];
}

static void
vp8_change_answer(int v)
{
	const int i = said_changes.index;
	said_changes.values[i] = v;
	said_changes.index++;
}

static int
vp8_says_update(int bit)
{
	said_changes.replace = vp8_take_word(VP8_DECISION, said_updates[said_changes.index]);
	return bit;
}

static void
vp8_says_change(void)
{
	vp8_change_answer(said_changes.replace ? vp8_take_word(VP8_NUMBER, 8) : said_usual[said_changes.index]);
}

/* At least one decision comes next. If there are no bits for it, the definition stops here,
 * before the reader looks for more. */
static void
vp8_says_flags(const Bools *b)
{
	vp8_says_filling(b);
	said_bools.missing |= NOTHING_LEFT(b->at, b->value, b->end);
}

/* The next eleven decisions are zeros, and `last` is the reader behind them. If the definition
 * has stopped, they can be anything. */
static void
vp8_says_usual(Bools b, const Bools *last)
{
	for (int i = 0; i < 11; i++) {
		if (said_bools.missing)
			vp8_says_word(VP8_DECISION, said_updates[i], 0);
		else
			__CPROVER_assert(!vp8_checked(&b, said_updates[i]), "this probability stays");
		vp8_says_update(0);
		vp8_says_change();
	}
	__CPROVER_assert(said_bools.missing || (VP8_BOOLS(last) && b.missing == last->missing),
		"the reader is behind all of these decisions");
	vp8_says_filled(last);
	said_bools.range = last->range;
}

/* byContext. Use the position from the proof of the levels. Each group of
 * three contexts has space for four. Each context has space for 16 bytes. */
#define VP8_CHANCE_USED (any_chance >= 0 && any_chance < 4 * 512 && any_chance / 16 % 4 < 3 && any_chance % 16 < 11)
#define VP8_CHANCE_ROW (any_chance / 64 * 3 + any_chance / 16 % 4)
#define VP8_COEFFICIENTS(p, n) (said_chances.row == (n) && (!VP8_CHANCE_USED || VP8_CHANCE_ROW >= (n) || \
	((const uint8_t *) (p))[any_chance] == said_chances.value))
#define VP8_CHANGES_WRITES said_chances, said_changes, pointer(said_updates), pointer(said_usual)

static void
vp8_says_chances(void)
{
	__CPROVER_assert(said_phase == VP8_CHANCES_START, "the coefficient probabilities follow the refresh bit");
	said_chances.row = 0;
}

static void
vp8_says_chances_end(void)
{
	__CPROVER_assert(said_chances.row == 96, "all contexts have been read");
	said_phase = VP8_SKIPS;
}

static void
vp8_says_context(void)
{
	said_updates = VP8_CHANCES_OF(vp8_update_probs);
	said_usual = VP8_CHANCES_OF(vp8_token_probs);
}

static void
vp8_says_context_end(void)
{
	if (VP8_CHANCE_USED && VP8_CHANCE_ROW == said_chances.row)
		said_chances.value = said_changes.values[any_chance % 16];
	said_chances.row++;
}

/* readSmoothing. Remember all of the changes until both levels can be
 * calculated. Check any lane of either filter for any of the four segments. */
anything(any_vp8_limit);
#define VP8_FILTER_INDEX ((unsigned) any_vp8_limit % 8)
#define VP8_FILTER_LANE ((unsigned) any_vp8_limit / 8 % 16)
#define VP8_FILTER_ENTRY(d) (d)->smoothing[VP8_FILTER_INDEX / 2][VP8_FILTER_INDEX % 2]
#define VP8_LIMITS(d) (said_filter.selected >= 0 && said_filter.selected <= 63 && said_filter.sharpness >= 0 && said_filter.sharpness <= 7 && \
	(d)->simple == said_filter.simple && VP8_FILTER_ENTRY(d).level == said_filter.selected && \
	VP8_LANE(VP8_FILTER_ENTRY(d), said_filter.selected, said_filter.sharpness, said_filter.simple, VP8_FILTER_LANE))
static struct {
	int index, simple, level, sharpness, changes[8], selected;
} said_filter;

static void
vp8_says_smoothing(void)
{
	__CPROVER_assert(said_phase == VP8_FILTER, "the filter follows the segments");
	said_filter.index = said_filter.simple = said_filter.level = said_filter.sharpness = said_filter.selected = 0;
	said_filter.changes[0] = said_filter.changes[1] = said_filter.changes[2] = said_filter.changes[3] = 0;
	said_filter.changes[4] = said_filter.changes[5] = said_filter.changes[6] = said_filter.changes[7] = 0;
}

static int
vp8_filter_bits(void)
{
	const int i = said_filter.index;
	return i == 1 ? 6 : i == 2 ? 3 : i < 5 ? 1 : 6;
}

static int
vp8_filter_signed(void)
{
	return said_filter.index >= 5;
}

static void
vp8_filter_answer(int v)
{
	const int i = said_filter.index;
	said_filter.index++;
	if (i == 0)
		said_filter.simple = v;
	else if (i == 1)
		said_filter.level = v;
	else if (i == 2)
		said_filter.sharpness = v;
	else if (i >= 5)
		said_filter.changes[i - 5] = v;
	else if (!v)
		said_filter.index = 13;
}

static int
vp8_says_filter(int value)
{
	vp8_filter_answer(vp8_take_word(vp8_filter_signed() ? VP8_SIGNED : VP8_NUMBER, vp8_filter_bits()));
	return value;
}

static void
vp8_filter_level(void)
{
	const int level = said_filter.level;
	const int index = said_segments.level[VP8_FILTER_INDEX / 2] + (said_segments.absolute ? 0 : level);
	const int base = VP8_CLAMP(index, 63) + said_filter.changes[0];
	const int v = base + (VP8_FILTER_INDEX % 2 ? said_filter.changes[4] : 0);
	said_filter.selected = VP8_CLAMP(v, level ? 63 : 0);
}

/* What VP8_LIMITS() wants to be in every lane, for Lean */
static int vp8_outer(void) { return VP8_OUTER(said_filter.selected, said_filter.sharpness); }
static int vp8_inner(void) { return VP8_INNER(said_filter.selected, said_filter.sharpness); }
static int vp8_interior(void) { return VP8_INTERIOR(said_filter.selected, said_filter.sharpness, said_filter.simple); }
static int vp8_rough(void) { return VP8_ROUGH(said_filter.selected, said_filter.simple); }

static void
vp8_says_limits(void)
{
	__CPROVER_assert(said_filter.index == 13, "all changes of the filter have been read");
	vp8_filter_level();
	said_phase = VP8_PARTITIONS;
}

/* readSteps. A segment, a kind of block and one of the two multipliers. */
anything(any_vp8_step);
#define VP8_STEP_INDEX ((unsigned) any_vp8_step % 32)
#define VP8_STEPS(d) ((d)->steps[VP8_STEP_INDEX / 8][VP8_STEP_INDEX / 2 % 4][VP8_STEP_INDEX % 2] == said_quant.selected)
static struct {
	int base, count, changes[5], selected;
} said_quant;

static void
vp8_quant_base(int v)
{
	said_quant.base = v;
	said_quant.count = 0;
}

static void
vp8_quant_answer(int v)
{
	const int i = said_quant.count;
	said_quant.changes[i] = v;
	said_quant.count++;
}

static void
vp8_says_base(void)
{
	__CPROVER_assert(said_phase == VP8_QUANTIZER, "the steps follow the partitions");
	vp8_quant_base(vp8_take_word(VP8_NUMBER, 7));
}

static void
vp8_says_step(void)
{
	vp8_quant_answer(vp8_take_word(VP8_SIGNED, 4));
}

#define VP8_DC(v, most) (int) vp8_dc_steps[VP8_CLAMP(v, most)]
#define VP8_AC(v) (int) vp8_ac_steps[VP8_CLAMP(v, 127)]

static int
vp8_step_of(int index)
{
	const int second = VP8_AC(index + said_quant.changes[2]) * 155 / 100;
	const int k = VP8_STEP_INDEX % 8;
	return k == 0 ? 1 : k == 2 ? 2 * VP8_DC(index + said_quant.changes[1], 127) : k == 3 ? (second < 8 ? 8 : second) :
		k == 4 ? VP8_DC(index + said_quant.changes[3], 117) : k == 5 ? VP8_AC(index + said_quant.changes[4]) :
		k == 6 ? VP8_DC(index + said_quant.changes[0], 127) : VP8_AC(index);
}

static void
vp8_quant_step(void)
{
	said_quant.selected = vp8_step_of(said_segments.step[VP8_STEP_INDEX / 8] + (said_segments.absolute ? 0 : said_quant.base));
}

static void
vp8_says_steps(void)
{
	__CPROVER_assert(said_quant.count == 5, "all changes of the steps have been read");
	vp8_quant_step();
	said_phase = VP8_REFRESH;
}

/* openParts. All offsets are from the start of the same file. A slot beyond
 * the last partition holds an empty span and starts with missing set. */
static struct {
	uint32_t first[8], stop[8], at, bytes;
	int count, last;
} said_parts;

#define VP8_STARTED(b, p, lo, hi) ((b).data == (p) && (b).at == (lo) && (b).end == (hi) && \
	(b).range == 255 && (b).value == 1ull << 63 && (b).missing == ((lo) == (hi)))
#define VP8_PART_LIST(d, n) (said_parts.count == (n) && (d)->bytes == said_parts.bytes && \
	(d)->last_part == said_parts.last && every(j, 8, j >= (n) || \
	VP8_STARTED((d)->parts[j], said_file.data, said_parts.first[j], said_parts.stop[j])))
#define VP8_SPANS(d) (VP8_PART_LIST(d, 8) && said_parts.at == said_file.size && \
	((d)->last_part == 0 || (d)->last_part == 1 || (d)->last_part == 3 || (d)->last_part == 7))

static void
vp8_parts_answer(int v)
{
	said_parts.last = (1 << v) - 1;
	said_parts.at = said_source.end + 3 * said_parts.last;
	said_parts.count = 0;
	if (said_parts.at >= said_file.size)
		said_phase = VP8_BAD_PARTS;
	else
		said_parts.bytes = said_file.size - said_parts.at;
}

static void
vp8_says_parts(void)
{
	vp8_parts_answer(vp8_take_word(VP8_NUMBER, 2));
}

/* The bytes that the file has for a partition with a size, or those that are left */
static uint32_t
vp8_part_bytes(const uint8_t *data, int i)
{
	const uint32_t at = said_source.end + 3 * i;
	const uint32_t length = data[at] + 256 * data[at + 1] + 65536 * data[at + 2];
	const uint32_t left = said_file.size - said_parts.at;
	return length < left ? length : left;
}

static void
vp8_part_answer(const uint8_t *data)
{
	const int i = said_parts.count;
	const uint32_t n = i < said_parts.last ? vp8_part_bytes(data, i) : said_file.size - said_parts.at;
	if (i == said_parts.last && !n)
		said_phase = VP8_BAD_PARTS;
	else {
		said_parts.first[i] = said_parts.at;
		said_parts.at += n;
		said_parts.stop[i] = said_parts.at;
		said_parts.count++;
	}
}

static void
vp8_says_part(const uint8_t *data)
{
	__CPROVER_assert(data == said_file.data, "the partition sizes are in the same file");
	vp8_part_answer(data);
}

static void
vp8_says_parts_end(void)
{
	__CPROVER_assert(said_phase == VP8_PARTITIONS && said_parts.count == 8, "all partitions have a place");
	said_phase = VP8_QUANTIZER;
}

/* The whole header. The two ignored bits and the refresh bit still have to
 * be read in their places. The skip flag and its probability come last. */
#define VP8_LEVEL_SETTINGS(d) (VP8_LIMITS(d) && VP8_STEPS(d) && VP8_SPANS(d) && VP8_COEFFICIENTS((d)->chances, 96))
#define VP8_SETTINGS(d) (VP8_MODE_PROBS(d) && VP8_LEVEL_SETTINGS(d))
#define VP8_SETTINGS_WRITES VP8_HEADER_WRITES, VP8_SEGMENT_WRITES, said_filter, said_parts, said_quant, \
	VP8_CHANGES_WRITES, said_probs.skips, said_probs.skip

static void
vp8_says_header(void)
{
	vp8_take_word(VP8_NUMBER, 2);
	said_phase = VP8_SEGMENTS;
}

static void
vp8_says_refresh(void)
{
	__CPROVER_assert(said_phase == VP8_REFRESH, "the refresh bit follows the steps");
	vp8_take_word(VP8_NUMBER, 1);
	said_phase = VP8_CHANCES_START;
}

static void
vp8_says_skips(void)
{
	__CPROVER_assert(said_phase == VP8_SKIPS, "the flag for skips follows all coefficient probabilities");
	said_probs.skips = vp8_take_word(VP8_NUMBER, 1);
}

static void
vp8_says_header_end(void)
{
	said_probs.skip = said_probs.skips ? vp8_take_word(VP8_NUMBER, 8) : 0;
	said_phase = VP8_HEADER_END;
}

/* get_memory. Observe the results of the allocations, including failures. */
static struct {
	int requests, failed, tables;
} said_memory;

#define VP8_NO_MODE_ABOVE(d) (VP8_FULL_ABOVE(d) == 0 && \
	whichever(any_column, (d)->across, every(c, 4, (d)->above[any_column].modes[c] == 0)))
#define VP8_TABLE_BYTES_ENOUGH(d) ((d)->bytes >= FEW_BYTES)
#define VP8_ALLOCATION(d, ok) (said_memory.requests >= 2 && said_memory.requests <= 3 && (ok) == !said_memory.failed && \
	(!(ok) || (said_memory.requests == 2 + VP8_TABLE_BYTES_ENOUGH(d) && ((d)->tables != NULL) == VP8_TABLE_BYTES_ENOUGH(d) && \
	VP8_NO_MODE_ABOVE(d))))

static void *
vp8_says_allocation(int i, void *p)
{
	__CPROVER_assert(i == said_memory.requests, "the requests for neighbours, planes and tables are in order");
	said_memory.requests++;
	said_memory.failed |= p == NULL;
	return p;
}

/* vp8Open. Match the first partition to the file and both dimensions that
 * the caller supplied. The decoder starts with a marker and no loaded bits. */
static int said_first;

static void
vp8_begin_file(int first)
{
	said_first = first;
	said_source.end = first < 0 ? 0 : 10 + first;
	said_bools.at = 10;
	said_bools.value = 1ull << 63;
	said_bools.range = 255;
	said_bools.missing = first == 0;
}

static void
vp8_says_file(void)
{
	said_source.data = said_file.data;
	vp8_begin_file(vp8_first_part(said_file.data, said_file.size, said_file.width, said_file.height));
	said_word.kind = VP8_TAKEN;
	said_phase = VP8_SEGMENTS;
	said_memory.requests = said_memory.failed = said_memory.tables = 0;
}

/* The level table promises use any_chance and its value, any_probability.
 * Set the latter to the program's answer. Only padding has no answer. */
static void
vp8_says_mode_start(const Vp8Reader *d)
{
	if (VP8_CHANCE_USED)
		any_probability = said_chances.value;
	else if (any_chance >= 0 && any_chance < 4 * 512)
		any_probability = ((const uint8_t *) d->chances)[any_chance];
	vp8_begin_modes(said_file.width);
}

/* The calls to level_tables, including the destination, row of probabilities
 * and first band. The proof of the rows of each table belongs to levels.c. */
static void
vp8_says_table_input(const Vp8Reader *d, const Tables *t, const Chances *chances, int first)
{
	const int i = said_memory.tables++;
	__CPROVER_assert(i >= 0 && i < KINDS && t == d->tables + i && chances == d->chances[i] &&
		first == (i == 0), "one table for each kind, with its own chances and first band");
	said.kind = i;
}

#define VP8_MADE_TABLES(d) ((d)->tables ? said_memory.tables == KINDS && VP8_ALL_TABLES((d)->tables) : !said_memory.tables)

/* On entry to the first macroblock, the transforms have nothing left over. */
#ifndef VP8_NO_CHANGE
#define VP8_NO_CHANGE(c) (any_block < 0 || any_block >= 25 || any_place < 0 || any_place >= 16 || \
	(any_block == 0 ? (c)->second[0][any_place] == 0 : any_block < 17 ? \
	(!(c)->y[any_block - 1][any_place] && !(c)->y[any_block - 1][0]) : \
	(c)->color[any_block - 17][any_place] == 0))
#endif
#define VP8_OPEN_WRITES said_first, pointer(said_source.data), said_source.end, VP8_SETTINGS_WRITES, said_memory, \
	said_row.y, said_row.across, bytes(said_row.top, 4), saved_mode_bools, any_probability, said.kind, said_tables
#define VP8_OPEN_STATUS(p, n, w, h, code) (said_first == VP8_FIRST_PART(p, n, w, h) && \
	(said_first < 0 || said_phase == VP8_BAD_PARTS ? (code) == 422 : \
	said_phase == VP8_HEADER_END && said_memory.requests >= 2 && (code) == (said_memory.failed ? 413 : 0)))
#define VP8_LAYOUT(d, w, h, keep) ((d)->across == ((w) + 15) / 16 && (d)->down == ((h) + 15) / 16 && \
	(d)->kept == (((keep) < (h) ? (keep) : (h)) + 15) / 16 && \
	(d)->room == ((d)->down < 2 * ((d)->kept + 2) ? (d)->down : 2 * ((d)->kept + 2)) && \
	(d)->rows.stride == ((w) + 63) / 64 * 64 + 64)
#define VP8_OPENED(d, p, n, w, h, keep) (said_first >= 0 && said_source.data == (p) && said_source.end == 10 + said_first && \
	(d)->size == (n) && (d)->h == (h) && VP8_LAYOUT(d, w, h, keep) && VP8_LEVEL_SETTINGS(d) && \
	VP8_NO_MODE_ABOVE(d) && VP8_NO_CHANGE(&(d)->changes) && VP8_ALL_CHANCES((d)->chances) && \
	((d)->tables != NULL) == VP8_TABLE_BYTES_ENOUGH(d) && VP8_MADE_TABLES(d))
