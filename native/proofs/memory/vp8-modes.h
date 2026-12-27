/* The two ways to read a mode have the same tree, that of nextSmall in Spec/Vp8ModePlaces.lean.
 * Only a decision and a load of bits can change the state in said_bools. */
#pragma once

enum { VP8_SQUARE = VP8_SIGNED + 1 };

typedef struct {
	int question;                /* the probability for the next bool, 9 at a leaf, or VP8_NEEDS_BITS */
	int answer;
} Vp8Small;
/* Before a mode, the fast path has to ask for more bits. */
enum { VP8_NEEDS_BITS = -1 };

/* The fourth bool chooses between questions 4 and 6. All other zeros are leaves.
 * A one at the end of either branch is a leaf, too. */
static Vp8Small
vp8_small_answer(int q, int one)
{
	__CPROVER_assert(q >= 0 && q < 9, "the tree needs another decision");
	if (q == 3)
		return (Vp8Small) { .question = one ? 6 : 4 };
	if (one && q != 5 && q != 8)
		return (Vp8Small) { .question = q + 1 };
	return (Vp8Small) { .question = 9, .answer = q - (q == 4 || q == 5) + one };
}

/* The probability row chosen by the neighbours of the current square. */
static const uint8_t *said_small_row;

static int
vp8_says_small_bit(Vp8Small *tree, int bit)
{
	const int one = vp8_take_word(VP8_DECISION, said_small_row[tree->question]);
	*tree = vp8_small_answer(tree->question, one);
	if (tree->question == 9)
		vp8_says_word(VP8_SQUARE, 0, tree->answer);
	return bit;
}

/* readSmall keeps two edges and appends one answer at a time. */
static struct {
	uint8_t up[4], side[4], small[16];
	int count;
} said_squares;

#define VP8_EDGES(top, left) every(k, 4, said_squares.up[k] == (top)[k] && said_squares.side[k] == (left)[k])
#define VP8_ANSWERS(modes, n) (said_squares.count == (n) && \
	every(k, 4, (k >= (n) || said_squares.up[k] == (modes)[k + (((n) - 1 - k) / 4) * 4]) && \
		(4 * k >= (n) || said_squares.side[k] == (modes)[(n) < 4 * k + 4 ? (n) - 1 : 4 * k + 3])) && \
	every(k, 16, k >= (n) || (said_squares.small[k] == (modes)[k] && (modes)[k] < 10)))
#define VP8_SQUARES(top, left, modes, n) (VP8_EDGES(top, left) && VP8_ANSWERS(modes, n))

static unsigned
vp8_square_above(void)
{
	return (unsigned) said_squares.up[said_squares.count % 4] % 16;
}

static unsigned
vp8_square_left(void)
{
	return (unsigned) said_squares.side[said_squares.count / 4] % 16;
}

/* The probabilities for the current square. Vp8SameModes.lean compares them with the definition. */
#define VP8_SMALL_ROW vp8_mode_probs[vp8_square_above()][vp8_square_left()]

static const uint8_t *
vp8_says_next_square(void)
{
	return VP8_SMALL_ROW;
}

static unsigned
vp8_small_chance(unsigned q)
{
	return VP8_SMALL_ROW[q];
}

static void
vp8_says_small_row(void)
{
	said_small_row = vp8_says_next_square();
}

static void
vp8_says_square(int mode)
{
	const int i = said_squares.count;
	said_squares.count++;
	said_squares.up[i % 4] = mode;
	said_squares.side[i / 4] = mode;
	said_squares.small[i] = mode;
}

/* In surely the current mode on the left lives in a variable until the end of the row. */
#define VP8_MOVING(top, left, modes, x, y, mode) (VP8_ANSWERS(modes, 4 * (y) + (x)) && \
	every(k, 4, said_squares.up[k] == (top)[k] && ((k == (y) && (x)) || said_squares.side[k] == (left)[k])) && \
	(mode) == ((x) ? said_squares.side[y] : said_squares.side[y] % 16))
#define VP8_FAST_WRITES said_bools.at, said_bools.range, said_bools.value, said_squares, said_word

/* moreBits. The first byte of the next four comes first in the word. */
static void
vp8_says_more(Vp8Small *tree, const Bools *b, uint64_t value, uint32_t range)
{
	__CPROVER_assert(VP8_SOURCE(b) && VP8_AT(b, value, range), "only bools and loads have changed the decoder");
	__CPROVER_assert(tree->question == VP8_NEEDS_BITS, "one load before the first decision");
	tree->question = 0;
	if (!(uint32_t) value) {
		const uint8_t *const at = b->data + b->at;
		const uint64_t next = (uint32_t) at[0] << 24 | at[1] << 16 | at[2] << 8 | at[3];
		said_bools.value = value + ((2 * next + 1 - (1ull << 32)) << (ZEROS_BEHIND(value) - 32));
		said_bools.at += 4;
	}
}

/* bufferedBool. The arithmetic of any_bool is the one checked by lossy_bool in
 * test/formulas.mjs. */
static void
vp8_says_buffered(uint64_t value, uint32_t range, int chance)
{
	Bools copy = { .value = value, .range = range };
	vp8_says_word(VP8_DECISION, chance, any_bool(&copy, chance));
	said_bools.value = copy.value;
	said_bools.range = copy.range;
}

static void
vp8_says_fast_step(Vp8Small *tree, const uint8_t p[9])
{
	*tree = vp8_small_answer(tree->question, vp8_take_word(VP8_DECISION, p[tree->question]));
}

/* The decisions of nextModes, apart from those of readSmall. The probabilities
 * are inputs of the program, as are the two edges in said_squares. */
static struct {
	int map, skips;
	uint8_t segment[3], skip;
} said_probs;
#define VP8_MODE_PROBS(d) (said_probs.map == (d)->has_map && said_probs.skips == (d)->has_skips && \
	every(g, 3, said_probs.segment[g] == (d)->segment_chances[g]) && said_probs.skip == (d)->skip_chance)

enum {
	VP8_SEGMENT, VP8_LOW, VP8_HIGH, VP8_SKIP, VP8_LARGE, VP8_BRANCH, VP8_DC_OR_V, VP8_H_OR_TM,
	VP8_COLOR, VP8_OTHER, VP8_LAST_COLOR, VP8_ALL_MODES,
};

static struct {
	int question;
	int segment, skipped, brightness, color;
} said_modes;

static void
vp8_says_modes(void)
{
	said_modes.question = said_probs.map ? VP8_SEGMENT : said_probs.skips ? VP8_SKIP : VP8_LARGE;
	said_modes.segment = said_modes.skipped = 0;
	said_modes.brightness = said_modes.color = -1;
}

static int
vp8_mode_chance(void)
{
	const int q = said_modes.question;
	return q <= VP8_HIGH ? said_probs.segment[q] : q == VP8_SKIP ? said_probs.skip :
		q == VP8_LARGE ? 145 : q == VP8_BRANCH ? 156 : q == VP8_DC_OR_V ? 163 : q == VP8_H_OR_TM ? 128 :
		q == VP8_COLOR ? 142 : q == VP8_OTHER ? 114 : 183;
}

static void
vp8_says_segment_number(int number)
{
	said_modes.segment = number;
	said_modes.question = said_probs.skips ? VP8_SKIP : VP8_LARGE;
}

static void
vp8_says_large_mode(int mode)
{
	said_modes.brightness = mode;
	said_squares.up[0] = said_squares.up[1] = said_squares.up[2] = said_squares.up[3] = mode;
	said_squares.side[0] = said_squares.side[1] = said_squares.side[2] = said_squares.side[3] = mode;
	said_modes.question = VP8_COLOR;
}

static void
vp8_mode_answer(int one)
{
	const int q = said_modes.question;
	__CPROVER_assert(said_squares.count == (said_modes.brightness == 10 ? 16 : 0), "the small modes come before the color");
	switch (q) {
	case VP8_SEGMENT:
		said_modes.question = one ? VP8_HIGH : VP8_LOW;
		break;
	case VP8_LOW:
		vp8_says_segment_number(one);
		break;
	case VP8_HIGH:
		vp8_says_segment_number(2 + one);
		break;
	case VP8_SKIP:
		said_modes.skipped = one;
		said_modes.question = VP8_LARGE;
		break;
	case VP8_LARGE:
		if (!one)
			said_modes.brightness = 10;
		said_modes.question = one ? VP8_BRANCH : VP8_COLOR;
		break;
	case VP8_BRANCH:
		said_modes.question = one ? VP8_H_OR_TM : VP8_DC_OR_V;
		break;
	case VP8_DC_OR_V:
		vp8_says_large_mode(2 * one);
		break;
	case VP8_H_OR_TM:
		vp8_says_large_mode(3 - 2 * one);
		break;
	default:
		__CPROVER_assert(q >= VP8_COLOR && q <= VP8_LAST_COLOR, "the tree needs a color decision");
		if (one && q < VP8_LAST_COLOR)
			said_modes.question++;
		else {
			said_modes.color = q == VP8_COLOR ? 0 : q == VP8_OTHER ? 2 : one ? 1 : 3;
			said_modes.question = VP8_ALL_MODES;
		}
	}
}

static int
vp8_says_mode_bit(int bit)
{
	vp8_mode_answer(vp8_take_word(VP8_DECISION, vp8_mode_chance()));
	return bit;
}

anything(any_mode_square);
#define VP8_MODES_WRITES said_bools, said_word, said_squares, pointer(said_small_row), said_modes
#define VP8_MODE_BYTE(m) (m)->small[any_mode_square & 15]
#define VP8_SQUARE_BYTE said_squares.small[any_mode_square & 15]
#define VP8_ONE_MODE(top, left, m) (said_modes.question == VP8_ALL_MODES && said_modes.segment == (m)->segment && \
	said_modes.skipped == (m)->skipped && said_modes.brightness == (m)->brightness && said_modes.color == (m)->color && \
	VP8_EDGES(top, left) && ((m)->brightness != 10 || VP8_SQUARE_BYTE == VP8_MODE_BYTE(m)) && \
	every(i, 4, (top)[i] < 10 && (left)[i] < 10))

/* The same column as for the levels. */
#ifndef VP8_FULL_ABOVE
anything(any_column);
#define VP8_HAS_COLUMN(d) (any_column >= 0 && any_column < (d)->across)
#define VP8_FULL_ABOVE(d) (d)->above[VP8_HAS_COLUMN(d) ? any_column : 0].full
#endif

/* A row, with any column watched from its first four inputs to the modes which
 * the reader leaves there for the levels and for the next row. */
static struct {
	int across, at, y;
	uint8_t top[4], side[4];
	int segment, skipped, brightness, color, small;
} said_row;

#define VP8_ROW_INPUT(d) (said_row.across == (d)->across && \
	whichever(any_column, (d)->across, every(k, 4, (d)->above[any_column].modes[k] == said_row.top[k])))
#define VP8_ROW_RESULT(m) ((m).segment == said_row.segment && (m).skipped == said_row.skipped && \
	(m).brightness == said_row.brightness && (m).color == said_row.color && \
	((m).brightness != 10 || VP8_MODE_BYTE(&(m)) == said_row.small))
#define VP8_ROW_AT(d, n) (said_row.at == (n) && VP8_ROW_INPUT(d) && \
	(!VP8_HAS_COLUMN(d) || any_column >= (n) || VP8_ROW_RESULT((d)->above[any_column].next)))
#define VP8_ROW_WRITES VP8_MODES_WRITES, said_row.at, bytes(said_row.side, 4), bytes(said_row.top, 4), \
	said_row.segment, said_row.skipped, said_row.brightness, said_row.color, said_row.small

/* The same said_bools follows the levels between two calls of read_modes.
 * Keep the state of the first partition, including whether the definition has
 * run out of bits, for the beginning of the next row. */
static struct {
	uint32_t at, range;
	uint64_t value;
	int missing;
} saved_mode_bools;

#define VP8_MODES_ACCEPTED(d) (!(d)->modes.missing || saved_mode_bools.missing)
#define VP8_SAVED(d) (VP8_SOURCE(&(d)->modes) && saved_mode_bools.at == (d)->modes.at && \
	saved_mode_bools.value == (d)->modes.value && saved_mode_bools.range == (d)->modes.range && VP8_MODES_ACCEPTED(d))
#define VP8_AFTER_MODES(d) (VP8_SAVED(d) && VP8_MODE_PROBS(d) && VP8_ROW_INPUT(d))
#define VP8_MODES_KNOWN(d) (VP8_AFTER_MODES(d) && said_row.y == (d)->next)
#define VP8_MODES_STORED(d, x) (VP8_AFTER_MODES(d) && said_row.y == (d)->next + 1 && \
	(!VP8_HAS_COLUMN(d) || any_column < (x) || VP8_ROW_RESULT((d)->above[any_column].next)))
#define VP8_MODES_WRITTEN VP8_ROW_WRITES, saved_mode_bools, said_row.y

/* Reading levels and drawing leave the modes of all columns alone. `first` is before() or entered(). */
#define VP8_COLUMN_OF(d) (d)->above[VP8_HAS_COLUMN(d) ? any_column : 0]
#define VP8_STAYS(x, first) ((x) == first(x))
#define VP8_MODES_STAY(d, first) (VP8_STAYS(VP8_COLUMN_OF(d).modes[0], first) && VP8_STAYS(VP8_COLUMN_OF(d).modes[1], first) && \
	VP8_STAYS(VP8_COLUMN_OF(d).modes[2], first) && VP8_STAYS(VP8_COLUMN_OF(d).modes[3], first) && \
	VP8_STAYS(VP8_COLUMN_OF(d).next.segment, first) && VP8_STAYS(VP8_COLUMN_OF(d).next.skipped, first) && \
	VP8_STAYS(VP8_COLUMN_OF(d).next.brightness, first) && VP8_STAYS(VP8_COLUMN_OF(d).next.color, first) && \
	VP8_STAYS(VP8_COLUMN_OF(d).next.small[any_mode_square & 15], first))

/* The levels are read with the modes that the file has for this macroblock. */
static void
vp8_says_modes_used(int x, int skipped, int large)
{
	__CPROVER_assert(x != any_column || (skipped == said_row.skipped && large == (said_row.brightness != 10)), "these are the modes of this macroblock");
}
#define VP8_LARGE_IN_FILE (said_row.brightness != 10)
#define VP8_SEGMENT_IN_FILE (said_row.segment & 3)
#define VP8_READS_MODES(x, large, segment) ((x) != any_column || (!said_row.skipped && (large) == VP8_LARGE_IN_FILE && (segment) == VP8_SEGMENT_IN_FILE))

/* All levels of macroblock x became changes, with the steps of its segment. */
static void
vp8_says_macroblock_changed(const Vp8Reader *d, int x)
{
	__CPROVER_assert(x != any_column || (said_blocks.large == VP8_LARGE_IN_FILE && (!said_row.skipped || (said_blocks.found == 0 && !said_second.calls && !said_change.calls))),
		"nothing of a skipped macroblock changes");
	__CPROVER_assert(x != any_column || VP8_SECOND_IS(1, VP8_SECOND_STEP(d->steps[VP8_SEGMENT_IN_FILE])), "these are the steps for the first levels");
	__CPROVER_assert(x != any_column || VP8_CHANGE_IS(VP8_FROM_LEVELS, VP8_ANY_STEP(d->steps[VP8_SEGMENT_IN_FILE], said_blocks.large)), "these are the steps for all other levels");
}

static void
vp8_resume_modes(void)
{
	said_bools.at = saved_mode_bools.at;
	said_bools.value = saved_mode_bools.value;
	said_bools.range = saved_mode_bools.range;
	said_bools.missing = saved_mode_bools.missing;
	said_word.kind = VP8_TAKEN;
}

static void
vp8_says_mode_row(const Vp8Reader *d)
{
	__CPROVER_assert(VP8_SAVED(d) && said_row.y == d->next, "the first partition after the preceding row");
	vp8_resume_modes();
}

static void
vp8_save_modes(void)
{
	saved_mode_bools.at = said_bools.at;
	saved_mode_bools.value = said_bools.value;
	saved_mode_bools.range = said_bools.range;
	saved_mode_bools.missing = said_bools.missing;
}

static void
vp8_begin_modes(int width)
{
	said_row.y = 0;
	said_row.across = (width + 15) / 16;
	said_row.top[0] = said_row.top[1] = said_row.top[2] = said_row.top[3] = 0;
	vp8_save_modes();
}

/* Copy just these four entries, even when they are in a long row. */
#define VP8_COPY_EDGE(to, from) { (to)[0] = (from)[0]; (to)[1] = (from)[1]; (to)[2] = (from)[2]; (to)[3] = (from)[3]; }

static void
vp8_says_mode_row_end(void)
{
	vp8_save_modes();
	said_row.y++;
}

static void
vp8_says_row_start(void)
{
	said_row.at = 0;
	said_row.side[0] = said_row.side[1] = said_row.side[2] = said_row.side[3] = 0;
}

static void
vp8_says_column(const uint8_t up[4])
{
	const int x = said_row.at;
	if (x == any_column)
		VP8_COPY_EDGE(said_squares.up, said_row.top)
	else
		VP8_COPY_EDGE(said_squares.up, up)
	VP8_COPY_EDGE(said_squares.side, said_row.side)
	said_squares.count = 0;
}

static void
vp8_says_column_end(void)
{
	VP8_COPY_EDGE(said_row.side, said_squares.side)
	if (said_row.at == any_column) {
		VP8_COPY_EDGE(said_row.top, said_squares.up)
		said_row.segment = said_modes.segment;
		said_row.skipped = said_modes.skipped;
		said_row.brightness = said_modes.brightness;
		said_row.color = said_modes.color;
		if (said_modes.brightness == 10)
			said_row.small = VP8_SQUARE_BYTE;
	}
	said_row.at++;
}
#undef VP8_COPY_EDGE
