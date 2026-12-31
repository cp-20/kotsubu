/* The change of a DC predictor in a sequential scan. The low
 * four bits of its kind are 11. The category just above them
 * can be zero, or extend through eleven amplitude bits. */
#pragma once

#define CHANGE_HAS(t, side, size, value, n) (TOKEN_WIDTH((t)[0], 7) == 11 && \
	TOKEN_KIND((t)[0], 7) >> 8 == (side) && (n) <= 11 && (size) == 1 + ((n) > 7) && \
	TOKEN_LEVEL(t, 7, n, TOKEN_EXTRA(n, 7), value))
#define CHANGE_SAYS(t, side, size, value) ((value) < -2047 || (value) > 2047 || \
	CHANGE_HAS(t, side, size, value, TOKEN_TAIL((t)[0], 7)))

/* Four adjacent squares of brightness occupy two lines of two
 * blocks each. The two color planes follow both lines. */
#define CHANGE_GROUP(w) ((w)->per * (w)->per + 2)
#define CHANGE_BLOCK(w, m, i) ((i) < (w)->per * (w)->per ? \
	((i) / (w)->per * (w)->mcus + (m)) * (w)->per + (i) % (w)->per : (i) * (w)->mcus + (m))
#define CHANGE_COMPONENT(w, i) ((i) < (w)->per * (w)->per ? 0 : 1 + (i) - (w)->per * (w)->per)

#define CHANGE_PAIR(dst_, src_, square_, table_, seen_) ({ \
	__CPROVER_assert((dst_) == t + count && start < count && count <= start + 2 && \
		(src_) == &w->blocks && (square_) == expected && (table_) == (which != 0) * 256, \
		"the AC interval follows the mean of the same square and table"); \
	const int many_ = put_levels(dst_, src_, square_, table_, seen_); \
	emitted = count + many_; \
	visited++; \
	many_; \
})
#define put_levels(...) CHANGE_PAIR(__VA_ARGS__)
