/* A code in the first scan of a band of AC coefficients. An end
 * counts this block too. A slower lookup starts with an empty count.
 * The other entries give a signed value and a run of up to 15 zeros. */
#pragma once

#define SOLO_LOOK (b->ac[before(in->bits) >> (64 - AC_BITS)])
#define SOLO_SAYS(c, low) AC_SAYS(SAID_SYMBOL(c, before(in->bits)), said.length, before(in->bits), low)
#define SOLO_DROPPED(e) (in->bits == (before(in->bits) << ((e) & 63)) && \
	((before(in->count) - in->count) & 63) == ((e) & 63) && in->at == before(in->at))
#define SOLO_END(e) (!returned && *ends == AC_ENDS(before, e))
#define SOLO_READ(e, n) (returned == (e) && *ends == (n) && SOLO_DROPPED(e))
#define SOLO_SAID(e, n) (STEP_OF(e) == STEP_END ? SOLO_END(e) : SOLO_READ(e, n))
#define SOLO_SLOW(c, low, n) (!SAID(c, before(in->bits)) || SOLO_SAID(SOLO_SAYS(c, low), n))
#define SOLO_COPIED(in, now) ((in)->bits == (now).bits && (in)->count == (now).count && (in)->at == (now).at)
