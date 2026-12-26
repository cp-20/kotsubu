/* A count of bytes for which append_bits had no room. Saturating it
 * permits proofs for arbitrary initial states. Once nonzero it stays
 * nonzero and the output must be full. The bound at mask_write forces
 * this count to stay zero for the entire call. */
#pragma once

#ifdef CBMC
#define MASK_STORAGE uint32_t skipped;
#define MASK_SKIPS(b) , (b)->skipped
#define MASK_LOST(b) else if ((b)->skipped < (1u << 24)) (b)->skipped++;
#define MASK_COUNT(b) ((b)->skipped <= 1u << 24 && (!(b)->skipped || (b)->size == (b)->most))
#define MASK_POS(b) (8u * ((b)->size + (b)->skipped) + (b)->count)
#define MASK_ADDED(b, n) (MASK_POS(b) <= before(MASK_POS(b)) + (n) && (b)->skipped >= before((b)->skipped))
#define MASK_SPENT(b, n) (MASK_POS(b) <= entered(MASK_POS(b)) + (n) && (b)->skipped >= entered((b)->skipped))

/* Only 00, 0f, f0 and ff can be literals. The middle 224 entries are
 * all zero. From i in [16,229] one zero run advances to 240 or by 138.
 * Charge one token for each such run and one per symbol outside. */
#define MASK_GAP(a) every(gap_, 224, (a)[16 + gap_] == 0)
#define MASK_RUNS(i) ((i) <= 16 ? (i) : (i) < 230 ? 16 + ((i) >= 154) : 18 + ((i) - 230))
#define MASK_CHOSEN(end) every(ch_, CODES, ch_ >= (end) || \
	(length[ch_] <= most && (length[ch_] != 0) == (uses[ch_] != 0)))
#define MASK_SMALL(a, n, top) every(len_, CODES, len_ >= (n) || (a)[len_] <= (top))

/* A single copy takes at most ten bits of code and ten of suffix.
 * A partial copy can continue into another row. Charge for it before
 * it is written. Four calls to add_line cover sixteen rows. */
#define MASK_COPIES(n) (20u * (((unsigned) (n) + MOST_COPY - 1) / MOST_COPY))
#define MASK_LINE(n) (10u * (unsigned) (n) + 10u)
#define MASK_GROUP(w) (24u * (((unsigned) (w) + 15) >> 4) + 64u)
#define MASK_BANDS(w, h) (4 * MASK_GROUP(w) * (((unsigned) (h) + 15) >> 4))

#else
#define MASK_STORAGE
#define MASK_SKIPS(b)
#define MASK_LOST(b)
#endif
