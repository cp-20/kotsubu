/* What the calls of append_bits() in alpha-mask.c need: a value without
 * bits above its length, and room for all of them. MASK_BYTES() is the sum
 * of what each part may write. Everything here counts bits. */
#pragma once

#ifdef CBMC
#include "lines.h"

#define MASK_CLEAN(value, n) (!((uint64_t) (value) >> (n)))
#define MASK_POS(b) (8u * (b)->size + (b)->count)
#define MASK_ROOM(b, n) (MASK_POS(b) + (n) <= 8u * (b)->most)
#define MASK_AT(b, old) (8u * old((b)->size) + old((b)->count))
#define MASK_ADDED(b, n) (MASK_POS(b) <= MASK_AT(b, before) + (n))
#define MASK_SPENT(b, n) (MASK_POS(b) <= MASK_AT(b, entered) + (n))

/* ---- Tables ---- */

/* An arbitrary symbol, an arbitrary one from 16 to 239, and an arbitrary run
 * of lengths. The first two are different numbers, because the loop over the
 * lengths needs both facts at once. */
anything(mask_symbol);
anything(mask_gap);
anything(mask_run);

/* Of the bytes, only 00, 0f, f0 and ff occur, so nothing between them. */
#define MASK_GAP(a) whichever(mask_gap, 240, mask_gap < 16 || (a)[mask_gap] == 0)
#define MASK_SMALL(a, n, top) whichever(mask_symbol, n, (a)[mask_symbol] <= (top))
/* A symbol has a code if and only if it occurs. */
#define MASK_CHOSEN(end) (whichever(mask_symbol, end, (length[mask_symbol] != 0) == (uses[mask_symbol] != 0) && \
	length[mask_symbol] <= most) && whichever(mask_gap, end, (length[mask_gap] != 0) == (uses[mask_gap] != 0)))
#define MASK_CODES(code, length, n) whichever(mask_symbol, n, !(length)[mask_symbol] || \
	MASK_CLEAN((code)[mask_symbol], (length)[mask_symbol] % 16))
#define MASK_NO_CODES(code, length, n) whichever(mask_symbol, n, (length)[mask_symbol] || !(code)[mask_symbol])

/* From any place in the gap, a run of zeros reaches its end or takes 138 of
 * them. So there are at most this many runs up to symbol i. */
#define MASK_RUNS(i) ((i) <= 16 ? (i) : (i) < 230 ? 16 + ((i) >= 154) : 18 + ((i) - 230))
#define MASK_KNOWN_RUNS(n) whichever(mask_run, n, symbol[mask_run] <= LONGEST || \
	(symbol[mask_run] == ZEROS && extra[mask_run] < 128))
#define MASK_COUNTED(n, i) whichever(mask_run, n, uses[symbol[mask_run]] <= (i) && \
	(mask_run >= (i) || uses[symbol[mask_run]] > 0))

/* ---- Bits ---- */

/* A copy takes at most ten bits for its code and ten behind it. One that
 * isn't complete can go on in the next row, so its bits count already. */
#define MASK_COPIES(n) (20u * (((unsigned) (n) + MOST_COPY - 1) / MOST_COPY))
/* The bytes of one row of pixels, and what the next one may add to the copy */
#define MASK_LINE(n) (10u * (unsigned) (n) + 10u)
/* Four rows of pixels, and all of them */
#define MASK_GROUP(w) (24u * (((unsigned) (w) + 15) >> 4) + 64u)
#define MASK_LINES(h) (((unsigned) (h) + 15) >> 4)
#define MASK_ALL(w, h) PRODUCT(4 * MASK_LINES(h), MASK_GROUP(w))
#define MASK_MOST (60u + 63u + 14u * MASK_RUNS(CODES) + 16u + 7u)

/* The first visit only counts, and writes nothing. In the proof of add_line(), these are two cases. */
#ifndef COUNTING
#define COUNTING s->counting
#endif
#define MASK_COST(n) (COUNTING ? 0u : (unsigned) (n))
#define MASK_CARRY(n) (MASK_POS(b) + MASK_COST(MASK_COPIES(n)))
#define MASK_BEGIN(n) const unsigned start = MASK_CARRY(n);
#define MASK_STEP(n, cost) (MASK_CARRY(n) <= start + MASK_COST(cost))

#else
#define MASK_BEGIN(n)
#endif
