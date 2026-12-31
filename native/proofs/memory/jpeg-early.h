/* The group in rough_steps contains one value twice, two nonzero
 * values, or just an end. A second coefficient cannot go in another
 * block, and an end needs one more position after any coefficients. */
#pragma once

#define EARLY_LOW(r) ((int16_t) ((r) >> 32))
#define EARLY_HIGH(r) ((int16_t) ((r) >> 48))
#define EARLY_GROUP(r) (ROUGH_NEEDED(r) ? ROUGH_SECOND(r) < 32 && \
	ROUGH_NEEDED(r) == ROUGH_SECOND(r) + 1 + (ROUGH_ENDS(r) != 0) && \
	(ROUGH_FIRST(r) == ROUGH_SECOND(r) ? EARLY_LOW(r) == EARLY_HIGH(r) : \
	ROUGH_FIRST(r) < ROUGH_SECOND(r) && EARLY_LOW(r) && EARLY_HIGH(r)) : \
	ROUGH_FIRST(r) == 64 && ROUGH_SECOND(r) == 64 && !ROUGH_VALUE(r) && ROUGH_ENDS(r))
#define EARLY_AT (any_level & 63)
#define EARLY_FITS(r, start) ((r) && (int) (((r) >> 20) & 63) + (start) <= s->last + 1)
#define EARLY_STAYS(limit) (!valid || ( \
	(!written || EARLY_AT < (limit)) && !!(set & AC_WATCH) == (written && wanted != 0) && \
	(!AC_SLOT || AC_SAMPLE == (written ? wanted : was))))

/* Record the code which named the watched position for this row.
 * A discarded frequency may share a place with DC, but the mask
 * includes its value all the same. */
typedef struct {
	int16_t value;
	_Bool valid, written;
} Early;
#define EARLY_ON(p) ((p).written && (p).value != 0)
#define EARLY_DONE(p) (!(p).valid || (!!(returned & AC_WATCH) == EARLY_ON(p) && \
	(!AC_SLOT || AC_SAMPLE == ((p).written ? (p).value : before(AC_SAMPLE)))))

#ifdef EARLY_SCALE
#define EARLY_ROW(s) needs((s)->part[0].scale == EARLY_SCALE)
#else
#define EARLY_ROW(s)
#endif
