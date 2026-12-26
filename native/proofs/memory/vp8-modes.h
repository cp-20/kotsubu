/* The two paths through nextSmall in Spec/Vp8ModePlaces.lean use the same tree.
 * Only a decision and a load of bits can change the state in said_bools. */
#pragma once

enum { VP8_SQUARE = VP8_SIGNED + 1 };

typedef struct {
	int question;                /* the probability for the next bool, or 9 at a leaf */
	int answer;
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
#define VP8_SQUARES(top, left, modes, n) (VP8_EDGES(top, left) && said_squares.count == (n) && \
	every(k, 16, k >= (n) || (said_squares.small[k] == (modes)[k] && (modes)[k] < 10)))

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
