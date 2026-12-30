/* Later AC scans in a progressive JPEG. The bits of a correction word
 * belong to the already nonzero levels, in increasing file order.
 * An unused wave can share the DC slot, which fine_block restores. */
#pragma once
#include <stdint.h>

#define AC_WATCH (1ull << (any_level & 63))
#define AC_BEFORE(mask) ((mask) & (AC_WATCH - 1))
#define AC_RANK(mask) __builtin_popcountll(AC_BEFORE(mask))
#define AC_LEADING(word, mask) (((word) >> (63 - AC_RANK(mask))) & 1)
#define AC_LESS(mask) ((mask) & ((mask) - 1))
#define AC_MAGNITUDE(bit, value) ((bit) ? (value) : 0)
#define AC_SIGNED(level, bit, one) ((level) + AC_MAGNITUDE(bit, (level) < 0 ? -(one) : (one)))
#define AC_CHANGE(level, bit, one) ((int16_t) AC_SIGNED(level, bit, one))
#define AC_SLOT (b->to[63 - (any_level & 63)])
#define AC_SAMPLE ((const int16_t *) block)[AC_SLOT >> 1]
#define AC_IN(was, rest) ((was(set) & AC_WATCH) && !((rest) & AC_WATCH))
#define AC_VALUE(sign, one) ((sign) ? -(one) : (one))
#define AC_NEGATIVE AC_VALUE(negative & AC_WATCH, one)
#define AC_NEW(was, rest) (!((rest) & ~was(set)) && (!AC_SLOT || \
	AC_SAMPLE == (AC_IN(was, rest) ? AC_NEGATIVE : was(AC_SAMPLE))))
#define AC_DONE(was, rest) (!((rest) & ~was(set)) && (!AC_SLOT || \
	AC_SAMPLE == (AC_IN(was, rest) ? AC_CHANGE(was(AC_SAMPLE), AC_LEADING(was(next), was(set)), one) : was(AC_SAMPLE))))
#define AC_LATER(was) (!(set & AC_WATCH) || AC_LEADING(next, set) == AC_LEADING(was(next), was(set)))

#ifndef KNOWS_CORRECTIONS
/* Clearing the first set bit and discarding the leading correction
 * leaves the bit of every later selected coefficient in place. */
static void
ac_later(uint64_t set, uint64_t word)
PROMISE(
	needs(set & AC_WATCH)
	writes()
	gives(AC_BEFORE(set) ? (AC_LESS(set) & AC_WATCH) && AC_RANK(set) == 1 + AC_RANK(AC_LESS(set)) &&
		AC_LEADING(word, set) == AC_LEADING(word << 1, AC_LESS(set)) :
		!(AC_LESS(set) & AC_WATCH) && AC_LEADING(word, set) == word >> 63)
)
{
	(void) set;
	(void) word;
}
#endif

/* Cursor words run from the high bit down. The next eight bytes
 * enter in little endian order once the first chunk is exhausted. */
#define AC_OCTETS(p) ((uint64_t) (p)[0] | (uint64_t) (p)[1] << 8 | (uint64_t) (p)[2] << 16 | (uint64_t) (p)[3] << 24 | \
	(uint64_t) (p)[4] << 32 | (uint64_t) (p)[5] << 40 | (uint64_t) (p)[6] << 48 | (uint64_t) (p)[7] << 56)
#define AC_FRONT(bits, n) ((n) ? (bits) >> (64 - (n)) : 0)
#define AC_JOIN(known, bits, n) (((known) << (n)) | AC_FRONT(bits, n))
#define AC_REFILL(bits, count, n, bytes) (((bits) << (n)) | (bytes) >> (((count) - (n)) & 63))
#define AC_FROM(was, n) AC_REFILL(was(in->bits), was(in->count), n, AC_OCTETS(was(in->at)))
#define AC_BITS_TAKEN(was) (was(n) <= 32 ? AC_JOIN(was(known), was(in->bits), was(n)) : \
	AC_JOIN(AC_JOIN(was(known), was(in->bits), 32), AC_FROM(was, 32), was(n) - 32))
#define AC_POSITION(was) POSITION(input, was(in->at), was(in->count))
#define AC_PROGRESS(amount) (POSITION(input, in->at, in->count) == AC_POSITION(before) - (int) (amount))
#define AC_LENGTH(code) ((code) & 63)
#define AC_EXTRA(code) (((code) >> 16) & 15)
#define AC_BAND(bits, suffix) ((1u << (bits)) + (suffix))
#define AC_ENDS(was, code) AC_BAND(AC_EXTRA(code), AC_FRONT(AC_FROM(was, AC_LENGTH(code)), AC_EXTRA(code)))

#ifdef KNOWS_CORRECTIONS
static int
jpeg_correct(int level, int bit, int one)
{
	return AC_SIGNED(level, bit, one);
}

static int
jpeg_begin(int negative, int one)
{
	return AC_VALUE(negative, one);
}

static unsigned
jpeg_band(unsigned bits, unsigned suffix)
{
	return AC_BAND(bits, suffix);
}
#endif
