/* Which source entry has a refinement token of this rank?
 * The first loop passes complete words, the second clears their low
 * bits one by one. Removed bits have to precede all remaining ones. */
#pragma once

#define SELECT_MASK(l, w) ((unsigned) (l)->is_own[w])
#define SELECT_COUNT(l, w) __builtin_popcount(SELECT_MASK(l, w))
#define SELECT_SKIPS(l, w, base, rank) ((w) < 4 * CHUNK - 1 && (base) + SELECT_COUNT(l, w) <= (rank))
#define SELECT_REST(bits) (!(bits) || ((original ^ (bits)) < ((bits) & ~((bits) - 1u))))
#define SELECT_SIZE(passed) ((passed) < __builtin_popcount(original) ? __builtin_popcount(original) - (passed) : 0)
#define SELECT_HIT(l, w, rank, k) ((rank) >= SELECT_COUNT(l, w) ? (k) == 0 : \
	((SELECT_MASK(l, w) >> (k)) & 1) && __builtin_popcount(SELECT_MASK(l, w) & ((1u << (k)) - 1)) == (rank))

#ifdef VALUES
#define SELECT_GIVES(...) gives(__VA_ARGS__)
#else
#define SELECT_GIVES(...)
#endif
