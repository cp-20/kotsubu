/* Every syntax element of a macroblock becomes a 32-bit symbol. Its bytes
 * are the number of coded bits, a row of the tables below, zero, and a
 * probability vector. One byte shuffle turns a symbol into up to eight
 * coded bits, so neither the values of the coefficients nor their contexts
 * cause branches. */
#pragma once
#include <string.h>
#include "../contracts.h"
#include "../simd.h"
#include "tables.h"

enum {
	/* Coefficients: 32 * ending + 2 * class + sign. Classes 0 to 6 are
	 * exact magnitudes. Larger ones continue with a symbol for the lower
	 * bits, then one for the sign and the end of the block. */
	CLASS_EXTRA = 7,
	ROW_TAIL = 24,       /* 2 * ending + sign */
	ROW_LAST = 32,       /* last coefficient, followed by "end of block" */
	ROW_START = 64,      /* 4 * context + 2 * nonempty */
	ROW_FULL = 96,       /* last coefficient at position 15 */
	ROW_SUBMODE = 128,   /* 4x4 prediction mode */
	ROW_SKIP = 138,      /* macroblock without coefficients */
	ROW_STEPS = 140,     /* the same with the kind of the steps before it: 2 * kind */
	ROW_I16 = 160,       /* 16x16 prediction mode */
	ROW_I4 = 164,
	ROW_CHROMA = 165,
	ROW_BITS = 169,      /* 2^n - 4 + n bits, for 2 to 5 of them */
	ROWS = ROW_BITS + 60,

	/* Probability vectors of the coefficient partitions. There are 16
	 * positions with 3 contexts for each of the 4 block types. */
	VEC_START = 192,     /* 3 * type */
	VEC_BITS = 204,      /* of large magnitudes */
	VECS = 211,
	/* Vectors of the mode partition: 10 * above + left */
	VEC_FIXED = 100,

	SLOT_NEXT1 = 10, SLOT_NEXT2, SLOT_HALF, SLOT_CAT1, SLOT_ONES = 15,

	/* The bytes of a symbol are indices of tables. With this many rows, any
	 * byte is a valid one. */
	BYTES = 256,
	SUBMODES = 10,
};

/* The vectors for one kind of partition */
typedef uint8_t Vectors[BYTES][16];

INLINE uint32_t
symbol_of(unsigned bits, unsigned row, unsigned vector)
{
	return bits | row << 8 | vector << 24;
}

/* A coded bit is a probability in the low byte with a mask for the bit
 * in the high byte. */
static uint8_t rows[BYTES][16] __attribute__((aligned(16)));
static uint8_t row_bits[ROWS];
static Vectors mode_vecs __attribute__((aligned(16)));
static uint16_t submode_cost[SUBMODES][SUBMODES][SUBMODES];

static void
add_bit(int row, int slot, int bit)
PROMISE(needs(row >= 0 && row < ROWS) writes(whole(rows), whole(row_bits)))
{
	uint8_t *p = rows[row] + 2 * (row_bits[row]++ & 7);
	p[0] = slot;
	p[1] = bit ? SLOT_ONES : 0x80;
}

static void
coefficient_row(int row, int class, int sign, int ending)
PROMISE(needs(row >= 0 && row < ROWS) writes(whole(rows), whole(row_bits)))
{
	enum { P1, P2, P3, P4, P5, P6, P7, P8, P9, P10 };
	add_bit(row, P1, class > 0);
	if (!class)
		return;
	add_bit(row, P2, class > 1);
	if (class > 1) {
		add_bit(row, P3, class > 4);
		if (class <= 4) {
			add_bit(row, P4, class > 2);
			if (class > 2)
				add_bit(row, P5, class == 4);
		}
		else {
			add_bit(row, P6, class > 7);
			if (class <= 7)
				add_bit(row, P7, class == 7);
			else {
				add_bit(row, P8, class > 9);
				add_bit(row, class > 9 ? P10 : P9, class == 9 || class == 11);
			}
			if (class < 7)
				add_bit(row, SLOT_CAT1, class == 6);
		}
	}
	/* The remaining bits of larger magnitudes follow this prefix. */
	if (class >= CLASS_EXTRA)
		return;
	add_bit(row, SLOT_HALF, sign);
	if (ending < 2)
		add_bit(row, class == 1 ? SLOT_NEXT1 : SLOT_NEXT2, !ending);
}

/* Walk the tree of 4x4 modes. Returns the bit at each visited node. */
static int
submode_path(int mode, uint8_t node[7], uint8_t bit[7])
{
	enum { DC, TM, VE, HE, RD, VR, LD, VL, HD };
	int n = 0;
#define NODE(k, b) (node[n] = k, bit[n++] = (b))
	if (NODE(0, mode != DC) && NODE(1, mode != TM) && NODE(2, mode != VE)) {
		if (!NODE(3, mode >= LD)) {
			if (NODE(4, mode != HE))
				NODE(5, mode != RD);
		}
		else if (NODE(6, mode != LD) && NODE(7, mode != VL))
			NODE(8, mode != HD);
	}
#undef NODE
	return n;
}

/* The rows and the costs of a 4x4 mode */
static void
submode_tables(int mode)
PROMISE(needs(mode >= 0 && mode < SUBMODES) writes(whole(rows), whole(row_bits), whole(submode_cost)))
{
	uint8_t node[7], bit[7];
	const int n = submode_path(mode, node, bit);
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(rows), whole(row_bits))
		add_bit(ROW_SUBMODE + mode, node[i], bit[i]);
	for (int above = 0; above < SUBMODES; above++)
	COUNTS(above, SUBMODES, whole(submode_cost))
		for (int left = 0; left < SUBMODES; left++)
		COUNTS(left, SUBMODES, whole(submode_cost))
		{
			unsigned cost = 0;
			for (int i = 0; i < n; i++)
			COUNTS(i, n, cost)
			{
				const int p = vp8_mode_probs[above][left][node[i]];
				cost += vp8_bit_cost[bit[i] ? 255 - p : p];
			}
			submode_cost[above][left][mode] = cost;
		}
}

/* The rows of n more bits of a magnitude */
static void
extra_rows(int n)
PROMISE(needs(n >= 2 && n <= 5) writes(whole(rows), whole(row_bits)))
{
	for (int value = 0; value < 1 << n; value++)
	COUNTS(value, 1 << n, whole(rows), whole(row_bits))
		for (int i = 0; i < n; i++)
		COUNTS(i, n, whole(rows), whole(row_bits))
			add_bit(ROW_BITS + (1 << n) - 4 + value, i, value >> (n - 1 - i) & 1);
}

/* The first row for coefficients before others, at the end, and at position 15 */
static const uint8_t endings[3] = { 0, ROW_LAST, ROW_FULL };

/* The rows of all symbols for coefficients */
static void
coefficient_rows(void)
PROMISE(needs(1) writes(whole(rows), whole(row_bits)))
{
	for (int ending = 0; ending < 3; ending++)
	COUNTS(ending, 3, whole(rows), whole(row_bits))
		for (int class = 0; class < 12; class++)
		COUNTS(class, 12, whole(rows), whole(row_bits))
			for (int sign = 0; sign < 2; sign++)
			COUNTS(sign, 2, whole(rows), whole(row_bits))
				coefficient_row(endings[ending] + 2 * class + sign, class, sign, ending);
	for (int context = 0; context < 3; context++)
	COUNTS(context, 3, whole(rows), whole(row_bits))
		for (int some = 0; some < 2; some++)
		COUNTS(some, 2, whole(rows), whole(row_bits))
			add_bit(ROW_START + 4 * context + 2 * some, context, some);
	for (int ending = 0; ending < 3; ending++)
	COUNTS(ending, 3, whole(rows), whole(row_bits))
		for (int sign = 0; sign < 2; sign++)
		COUNTS(sign, 2, whole(rows), whole(row_bits))
		{
			add_bit(ROW_TAIL + 2 * ending + sign, SLOT_HALF, sign);
			if (ending < 2)
				add_bit(ROW_TAIL + 2 * ending + sign, SLOT_NEXT2, !ending);
		}
	for (int n = 2; n < 6; n++)
	COUNTS(n, 6, whole(rows), whole(row_bits))
		extra_rows(n);
}

/* The rows of all symbols for modes, and the vectors of their partition */
static void
mode_tables(void)
PROMISE(needs(1) writes(whole(rows), whole(row_bits), whole(mode_vecs), whole(submode_cost)))
{
	for (int mode = 0; mode < SUBMODES; mode++)
	COUNTS(mode, SUBMODES, whole(rows), whole(row_bits), whole(submode_cost))
		submode_tables(mode);
	for (int i = 0; i < SUBMODES * SUBMODES; i++)
	COUNTS(i, SUBMODES * SUBMODES, whole(mode_vecs))
	{
		memset(mode_vecs[i], 0, 16);
		memcpy(mode_vecs[i], vp8_mode_probs[i / SUBMODES][i % SUBMODES], 9);
		mode_vecs[i][SLOT_ONES] = 255;
	}

	/* The other elements of a key frame use fixed probabilities. */
	enum { KIND, FAMILY, HALF, VERTICAL, CHROMA, CHROMA_V, CHROMA_H, SKIP, HALVES, FIRST, SECOND };
	static const uint8_t fixed[16] = { 145, 156, 128, 163, 142, 114, 183, 255, 255, 255, 255, [SLOT_ONES] = 255 };
	memcpy(mode_vecs[VEC_FIXED], fixed, 16);
	enum { DC, TM, V, H };
	for (int mode = DC; mode < 4; mode++)
	COUNTS(mode, 4, whole(rows), whole(row_bits))
	{
		int row = ROW_I16 + mode, other = mode == TM || mode == H;
		add_bit(row, KIND, 1);
		add_bit(row, FAMILY, other);
		add_bit(row, other ? HALF : VERTICAL, mode == TM || mode == V);
		row = ROW_CHROMA + mode;
		add_bit(row, CHROMA, mode != DC);
		if (mode != DC)
			add_bit(row, CHROMA_V, mode != V);
		if (other)
			add_bit(row, CHROMA_H, mode != H);
	}
	add_bit(ROW_I4, KIND, 0);
	add_bit(ROW_SKIP, SKIP, 0);
	add_bit(ROW_SKIP + 1, SKIP, 1);
	/* The number of one of four segments, then the same */
	for (int i = 0; i < 8; i++)
	COUNTS(i, 8, whole(rows), whole(row_bits))
	{
		add_bit(ROW_STEPS + i, HALVES, i >> 2);
		add_bit(ROW_STEPS + i, i >> 2 ? SECOND : FIRST, i >> 1 & 1);
		add_bit(ROW_STEPS + i, SKIP, i & 1);
	}
}

static void
symbol_tables(void)
PROMISE(needs(1) writes(whole(rows), whole(row_bits), whole(mode_vecs), whole(submode_cost)))
{
	memset(rows, 0x80, sizeof(rows));
	memset(row_bits, 0, sizeof(row_bits));
	coefficient_rows();
	mode_tables();
}

static const uint8_t bands[17] = { 0, 1, 2, 3, 6, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 0 };

typedef uint8_t TokenProbs[4][8][3][11];

/* Lay out the probabilities so that a symbol can address them. A vector
 * includes the first node of the next position, for both contexts which
 * can follow a nonzero coefficient. */
static void
token_vectors(Vectors out, const TokenProbs probs)
PROMISE(needs(object(out, sizeof(Vectors)) && object(probs, sizeof(TokenProbs))) writes(bytes(out, sizeof(Vectors))))
{
	static const uint8_t bits[VECS - VEC_BITS][16] = {
		{ 165, 145, [SLOT_ONES] = 255 }, { 173, 148, 140, [SLOT_ONES] = 255 },
		{ 176, 155, 140, 135, [SLOT_ONES] = 255 }, { 180, 157, 141, 134, 130, [SLOT_ONES] = 255 },
		{ 254, 254, 243, 230, [SLOT_ONES] = 255 }, { 196, 177, 153, 140, [SLOT_ONES] = 255 },
		{ 133, 130, 129, [SLOT_ONES] = 255 },
	};
	memcpy(out[VEC_BITS], bits, sizeof(bits));
	for (int type = 0; type < 4; type++)
	COUNTS(type, 4, bytes(out, sizeof(Vectors)))
	{
		for (int n = 0; n < 16; n++)
		COUNTS(n, 16, bytes(out, sizeof(Vectors)))
			for (int context = 0; context < 3; context++)
			COUNTS(context, 3, bytes(out, sizeof(Vectors)))
			{
				uint8_t *p = out[(16 * type + n) * 3 + context];
				memcpy(p, probs[type][bands[n]][context] + 1, 10);
				p[SLOT_NEXT1] = probs[type][bands[n + 1]][1][0];
				p[SLOT_NEXT2] = probs[type][bands[n + 1]][2][0];
				p[SLOT_HALF] = 128;
				p[SLOT_CAT1] = 159;
				p[14] = 0;
				p[SLOT_ONES] = 255;
			}
		for (int i = 0; i < 3; i++)
		COUNTS(i, 3, bytes(out, sizeof(Vectors)))
		{
			uint8_t *p = out[VEC_START + 3 * type + i];
			memset(p, 0, 16);
			for (int context = 0; context < 3; context++)
			COUNTS(context, 3, bytes(out, sizeof(Vectors)))
				p[context] = probs[type][type == 0][context][0];
			p[SLOT_ONES] = 255;
		}
	}
}
