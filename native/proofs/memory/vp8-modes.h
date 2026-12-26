/* The two paths through nextSmall in Spec/Vp8ModePlaces.lean use the same tree.
 * Only a decision and a load of bits can change the state in said_bools. */
#pragma once

enum { VP8_SQUARE = VP8_SIGNED + 1 };

typedef struct {
	int question;                /* the probability for the next bool, or 9 at a leaf */
	int answer;
	int loaded;                  /* the fast path has just asked for more bits */
} Vp8Small;

/* The fourth bool chooses between questions 4 and 6. All other zeros are leaves.
 * A one at the end of either branch is a leaf, too. */
static void
vp8_says_small_step(Vp8Small *tree, int one)
{
	const int q = tree->question;
	__CPROVER_assert(q >= 0 && q < 9, "the tree needs another decision");
	if (q == 3)
		tree->question = one ? 6 : 4;
	else if (one && q != 5 && q != 8)
		tree->question++;
	else {
		tree->answer = q - (q == 4 || q == 5) + one;
		tree->question = 9;
	}
}

/* The probability row chosen by the neighbours of the current square. */
static const uint8_t *said_small_row;

static int
vp8_says_small_bit(Vp8Small *tree, int bit)
{
	const int one = vp8_take_word(VP8_DECISION, said_small_row[tree->question]);
	vp8_says_small_step(tree, one);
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

static const uint8_t *
vp8_says_next_square(void)
{
	const int i = said_squares.count;
	return vp8_mode_probs[said_squares.up[i % 4] % 16][said_squares.side[i / 4] % 16];
}

static void
vp8_says_square(int mode)
{
	const int i = said_squares.count++;
	said_squares.up[i % 4] = mode;
	said_squares.side[i / 4] = mode;
	said_squares.small[i] = mode;
}

/* In surely the current mode on the left lives in a variable until the end of the row. */
#define VP8_MOVING(top, left, modes, x, y, mode) (VP8_ANSWERS(modes, 4 * (y) + (x)) && \
	every(k, 4, said_squares.up[k] == (top)[k] && ((k == (y) && (x)) || said_squares.side[k] == (left)[k])) && \
	(mode) == ((x) ? said_squares.side[y] : said_squares.side[y] % 16))
#define VP8_FAST_WRITES said_bools.at, said_bools.range, said_bools.value, said_squares, said_word
#define VP8_LOAD_HERE(q) ((q) == 0 || (q) == 4 || (q) == 6)

/* moreBits. The first byte of the next four comes first in the word. */
static void
vp8_says_more(Vp8Small *tree, const Bools *b, uint64_t value, uint32_t range)
{
	__CPROVER_assert(VP8_SOURCE(b) && VP8_AT(b, value, range), "only bools and loads have changed the decoder");
	__CPROVER_assert(!tree->loaded && VP8_LOAD_HERE(tree->question), "a load before the first or fifth decision");
	tree->loaded = 1;
	if (!(uint32_t) value) {
		const uint8_t *const at = b->data + b->at;
		const uint64_t next = (uint32_t) at[0] << 24 | at[1] << 16 | at[2] << 8 | at[3];
		said_bools.value = value + ((2 * next + 1 - (1ull << 32)) << (ZEROS_BEHIND(value) - 32));
		said_bools.at += 4;
	}
}

/* bufferedBool. The arithmetic of any_bool is the one checked by lossy_bool in
 * test/formulas.mjs. Here both the probability and the time of the last load matter. */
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
	__CPROVER_assert(tree->loaded == VP8_LOAD_HERE(tree->question), "the word has been filled at the right time");
	tree->loaded = 0;
	vp8_says_small_step(tree, vp8_take_word(VP8_DECISION, p[tree->question]));
}
