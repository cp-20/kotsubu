/* A progressive scan can end a run of blocks in one code. Every
 * subsequent block spends one count. In a refinement scan, a block
 * with no earlier level in the band spends no correction bits. */
#pragma once
#include <stdint.h>

#define BAND_WAVE(first, last, i) ((first) <= (i) && (i) <= (last))
#define BAND_SKIP(ends, room) ((ends) < (room) ? (ends) : (room))
#define BAND_LEFT(ends, done) ((ends) - (done))

#ifdef KNOWS_BAND
static unsigned
jpeg_band_wave(unsigned first, unsigned last, unsigned i)
{
	return BAND_WAVE(first, last, i);
}

static unsigned
jpeg_band_skip(unsigned ends, unsigned room)
{
	return BAND_SKIP(ends, room);
}

static unsigned
jpeg_band_left(unsigned ends, unsigned done)
{
	return BAND_LEFT(ends, done);
}
#else
anything(any_band_wave);
anything(any_band_byte);
#define BAND_AT (any_band_wave & 63)
#define BAND_BIT(v) (((v) >> BAND_AT) & 1)
#define BAND_KNOWN(s, mask, set) ((s)->first > (s)->last || \
	BAND_BIT(mask) == (BAND_WAVE((s)->first, (s)->last, BAND_AT) && BAND_BIT(set)))
#define BAND_DONE(s, x) ((unsigned) ((x) - (s)->x))
#define BAND_REST(s, x, ends_) (BAND_DONE(s, x) > (s)->ends || (ends_) == BAND_LEFT((s)->ends, BAND_DONE(s, x)))
#define BAND_CURSOR(s, in) ((in).bits == (s)->bits.bits && (in).count == (s)->bits.count && \
	moved((in).at, (s)->bits.bytes) == (s)->bits.at)
#define BAND_UNTOUCHED(s) (s->bits.at == before(s->bits.at) && s->bits.bits == before(s->bits.bits) && \
	s->bits.count == before(s->bits.count) && whichever(any_band_byte, s->room, \
	s->coefficients[any_band_byte] == before(s->coefficients[any_band_byte])))
#define BAND_RESULT(s) ((unsigned) (s->x - before(s->x)) > before(s->ends) || \
	s->ends == BAND_LEFT(before(s->ends), (unsigned) (s->x - before(s->x))))
#endif
