/* Which pixels of a picture changed: a bit for each one, in a word for each
 * 16 pixels of a row. The first pixel has the lowest bit. */
#pragma once
#include <stdint.h>
#include "contracts.h"
#include "lanczos.h"
#include "lines.h"
#include "rect.h"
#include "unseen.h"

/* The words of a row of w pixels */
#define MARK_WORDS(w) (((w) + 15) >> 4)

/* Words that follow each other */
typedef struct {
	int start, end;
} Words;

/* The words with these columns of a row */
static inline Words
words_of(int x, int end)
{
	return (Words) { x >> 4, MARK_WORDS(end) };
}

/* The first words from `start` to `end` which are not zero, if there are any */
static inline Words
marked_words(const uint16_t *row, int start, int end)
PROMISE(
	needs(start >= 0 && start <= 1 << 16 && end >= 0 && end <= 1 << 16 && (start >= end || object(row, 2 * end)))
	writes()
	gives(returned.start >= start && returned.start <= returned.end && (returned.end <= end || returned.start == returned.end))
)
{
	while (start < end && !row[start])
	COUNTS(start, end)
		start++;
	int behind = start;
	while (behind < end && row[behind])
	COUNTS(behind, end)
		behind++;
	return (Words) { start, behind };
}

/* Join these words of so many rows, which are `stride` words apart. */
void join_marks(const uint16_t *marks, int stride, int rows, Words words, uint16_t *out)
PROMISE(
	needs(stride >= 0 && stride <= MARK_WORDS(MOST_SAMPLES) && rows >= 1 && rows <= MOST_SAMPLES)
	needs(words.start >= 0 && words.start <= words.end && words.end <= MARK_WORDS(MOST_SAMPLES))
	needs(PRODUCT(rows - 1, stride) <= 1 << 23 && object(marks, 2 * (PRODUCT(rows - 1, stride) + words.end)) && object(out, 2 * words.end))
	writes(bytes(out, 2 * words.end))
);
/* The smallest rectangle with all marks of a picture whose rows have this many
 * words. There are none in the words around r which are not in r. */
Rect marked_rect(const uint16_t *marks, int stride, Rect r)
PROMISE(
	needs(stride >= 1 && stride <= MARK_WORDS(MOST_SAMPLES) && r.x >= 0 && r.y >= 0 && r.w >= 0 && r.h >= 0)
	needs(r.x <= 16 * stride - r.w && r.y <= MOST_SAMPLES - r.h && r.w <= 16 * stride && r.h <= MOST_SAMPLES)
	needs(PRODUCT(r.y + r.h, stride) <= 1 << 23 && object(marks, 2 * PRODUCT(r.y + r.h, stride)))
	writes()
	gives(returned.x >= 0 && returned.y >= 0 && returned.w >= 0 && returned.h >= 0)
	gives(returned.x <= r.x + r.w - returned.w && returned.y <= r.y + r.h - returned.h)
);

/* The samples of a side of `to` which are at least partly above those from
 * start to end of the side `from` */
static inline Window
samples_above(int start, int end, int from, int to)
PROMISE(
	needs(start >= 0 && start < end && end <= from && from <= MOST_SAMPLES && to >= 1 && to <= MOST_SAMPLES)
	writes()
	gives(returned.start >= 0 && returned.start < returned.end && returned.end <= to)
)
{
	/* These limits are never reached either. */
	const int last = between(1, (end * to + from - 1) / from, to);
	return (Window) { between(0, start * to / from, last - 1), last };
}

/* The squares of a frame which can keep the old screen. Only marks in
 * changed count. Without a map, the whole of changed has marks. Each mark
 * reaches this many more rows and columns in every direction. Returns the
 * number of hidden squares of brightness inside the frame. */
#define UNSEEN_OF(unseen, w, h) object(unseen, sizeof(Unseen) * PRODUCT(MARK_WORDS(h), MARK_WORDS(w)))
#define CHANGE_MAP(marks, width, height, changed, reach) (IN_CANVAS(changed, width, height) && (changed).w >= 1 && (changed).h >= 1 && \
	((reach) == 0 || (reach) == 2 || (reach) == 4) && (missing(marks) || (PRODUCT(height, MARK_WORDS(width)) <= 1 << 23 && \
	object(marks, 2 * PRODUCT(height, MARK_WORDS(width)) + 2))))
int unseen_marks(const uint16_t *marks, int w, int h, Rect r, Rect changed, int reach, Unseen *out)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES)
	needs(r.w >= 1 && r.h >= 1 && r.x >= 0 && r.y >= 0 && r.x <= w - r.w && r.y <= h - r.h && r.w <= w && r.h <= h)
	needs(CHANGE_MAP(marks, w, h, changed, reach))
	needs(PRODUCT(MARK_WORDS(r.h), MARK_WORDS(r.w)) <= 1 << 18 && UNSEEN_OF(out, r.w, r.h))
	writes(whole(out))
);
