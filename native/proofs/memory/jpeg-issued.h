/* Which coefficient a token belongs to, and which tokens belong to a
 * coefficient. The mask belongs to this block. Bit 0 marks the start,
 * since the mean is in a separate token in front of the AC levels. */
#pragma once

anything(any_written_token);
anything(any_written_level);
#define ISSUE_TOKEN (any_written_token & 255)
#define ISSUE_LEVEL (any_written_level & 63)
#define ISSUE_BY_LEVEL (any_written_level & 64)
#define ISSUE_ALL(b, block) ((b)->masks[0][block] | 1ull)
#define ISSUE_BIT(mask, k) ((mask) >> ((k) & 63) & 1)
#define ISSUE_FROM(k) ((k) == 64 ? 0ull : ~0ull << ((k) & 63))
#define ISSUE_END(all) (!((all) >> 63))
#define ISSUE_RANGE(all, mask, p, n) ((p) > 0 && (p) <= 64 && (mask) == ((all) & ISSUE_FROM(p)) && \
	ISSUE_BIT(all, (p) - 1) && ((n) == 0) == ((p) == 1))

typedef struct {
	int level, previous, first, end, next;
} Issued;

#define ISSUE_HAS(all, p, n) (ISSUE_BY_LEVEL ? ISSUE_LEVEL > 0 && ISSUE_LEVEL < (p) && ISSUE_BIT(all, ISSUE_LEVEL) : ISSUE_TOKEN < (n))
#define ISSUE_MATCH(k, from, to) (ISSUE_BY_LEVEL ? (k) == ISSUE_LEVEL : (from) <= ISSUE_TOKEN && ISSUE_TOKEN < (to))
#define ISSUE_SPAN(all, p, n, v) ((v).previous >= 0 && (v).previous < (v).level && (v).level < (p) && \
	ISSUE_BIT(all, (v).level) && ISSUE_BIT(all, (v).previous) && \
	!((all) & ISSUE_FROM((v).previous + 1) & ~ISSUE_FROM((v).level)) && \
	0 <= (v).first && (v).first < (v).end && (v).end <= (n) && \
	((v).previous == 0) == ((v).first == 0) && ((v).level + 1 == (p)) == ((v).end == (n)) && \
	ISSUE_MATCH((v).level, (v).first, (v).end))
#define ISSUE_ZERO(v) ((v).level - (v).previous - 1)
#define ISSUE_READ(t, b, block, set, v) TOKEN_SAYS((t) + (v).first, 7, set, ISSUE_ZERO(v), (v).end - (v).first, \
	TOKEN_AT(b, 64 * (block) + (v).level))
#define ISSUE_SO_FAR(t, b, block, set, all, p, n, v) (ISSUE_HAS(all, p, n) ? \
	ISSUE_SPAN(all, p, n, v) && ISSUE_READ(t, b, block, set, v) : (v).level == 0)
#define ISSUE_WITHOUT_END(n, all) ((n) - ISSUE_END(all))
#define ISSUE_FINISHED(t, b, block, set, all, n, v) ((n) > 0 && (!ISSUE_END(all) || (t)[(n) - 1] == ((set) << 7)) && \
	ISSUE_RANGE(all, 0, (v).next, ISSUE_WITHOUT_END(n, all)) && \
	ISSUE_SO_FAR(t, b, block, set, all, (v).next, ISSUE_WITHOUT_END(n, all), v))
