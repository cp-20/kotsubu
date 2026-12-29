/* Which pixels of a picture changed: a bit for each one, in a word for each
 * 16 pixels of a row. The first pixel has the lowest bit. */
#pragma once
#include <stdint.h>
#include "contracts.h"
#include "lanczos.h"
#include "lines.h"
#include "mark-words.h"
#include "rect.h"
#include "unseen.h"

/* Every pixel that changed needs a mark, since writers can leave out all others. So the proofs of the
 * functions that make marks or look for them follow one pixel. It can be any one, so what is true for it is
 * true for all. Other proofs see nothing of it. */
#if defined(CBMC) && defined(FOLLOWS_MARKS)
anything(any_row);
anything(any_column);
extern const uint32_t last_pixel;    /* what it was before: any color */
#define PIXEL_IN(r) (any_column >= (r).x && any_column < (r).x + (r).w && any_row >= (r).y && any_row < (r).y + (r).h)
#define HAS_MARK(line, column) ((line)[(column) >> 4] >> ((column) & 15) & 1)
#define PIXEL_OF(canvas, w) ((const uint32_t *) (canvas))[PRODUCT(any_row, w) + (uint32_t) any_column]
#define PIXEL_MARKED(marks, w) HAS_MARK((marks) + PRODUCT(any_row, MARK_WORDS(w)), any_column)
/* The canvas has the old pixel, and then it's still the same or it has a mark. */
#define PIXEL_IS_OLD(canvas, w, h) (!PIXEL_IN(((Rect) { 0, 0, w, h })) || PIXEL_OF(canvas, w) == last_pixel)
#define CHANGE_HAS_MARK(canvas, marks, w, h) (!PIXEL_IN(((Rect) { 0, 0, w, h })) || PIXEL_OF(canvas, w) == last_pixel || PIXEL_MARKED(marks, w))
/* The rectangle has the mark, if there is one. */
#define MARK_INSIDE(marks, stride, all, r) (!PIXEL_IN(all) || !HAS_MARK((marks) + PRODUCT(any_row, stride), any_column) || PIXEL_IN(r))
/* The word of the pixel is not among those from `start` to `end`, or it is zero. */
#define NO_MARK(row, start, end) (any_column < 0 || any_column >> 4 < (start) || any_column >> 4 >= (end) || (row)[any_column >> 4] == 0)
/* Each word of the run has at least one mark. */
#define MARK_IN_EACH(row, start, end) (any_column < 0 || any_column >> 4 < (start) || any_column >> 4 >= (end) || (row)[any_column >> 4] != 0)
/* join_marks() keeps the marks of row `joined`, which can be any one. */
static int __attribute__((unused)) joined, word;     /* `word` is that of the pixel behind the pointers of join_eight() */
#define JOINED(marks, stride, rows, start, end, out) (joined < 0 || joined >= (rows) || PRODUCT(joined, stride) > PRODUCT((rows) - 1, stride) || \
	any_column < 0 || any_column >> 4 < (start) || any_column >> 4 >= (end) || \
	((marks)[PRODUCT(joined, stride) + (uint32_t) (any_column >> 4)] & ~(out)[any_column >> 4]) == 0)
#define marks_say(...) __VA_ARGS__
/* The column of that pixel in the row that a function works on, or -1 if it is in another one */
static int __attribute__((unused)) lane;
#define MARK_VARIABLES , lane, joined, word
#define MARKED_VARIABLES joined, word
#define JOIN_VARIABLES , word
/* Rows of a canvas are apart. */
static inline void
other_rows(int y, int other, int all, int size)
PROMISE(
	needs(y >= 0 && y < all && all <= MOST_SAMPLES && size >= 1 && size <= MOST_SAMPLES)
	writes()
	gives(other < 0 || other >= all || PRODUCT(other, size) <= PRODUCT(all, size) - size)
	gives(other < 0 || other >= y || PRODUCT(other, size) + size <= PRODUCT(y, size))
	gives(other <= y || other >= all || PRODUCT(y, size) + size <= PRODUCT(other, size))
)
{
	if (other >= 0 && other < all) {
		(void) line_start(other, all, size);
		lines_apart(other, y, size);
		lines_apart(y, other, size);
	}
}
#else
#define PIXEL_IS_OLD(canvas, w, h) 1
#define CHANGE_HAS_MARK(canvas, marks, w, h) 1
#define MARK_INSIDE(marks, stride, all, r) 1
#define NO_MARK(row, start, end) 1
#define MARK_IN_EACH(row, start, end) 1
#define JOINED(marks, stride, rows, start, end, out) 1
#define marks_say(...)
#define MARK_VARIABLES
#define MARKED_VARIABLES
#define JOIN_VARIABLES
#endif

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
	gives(NO_MARK(row, start, returned.start < returned.end ? returned.start : end))
	gives(MARK_IN_EACH(row, returned.start, returned.end))
	gives(returned.start >= end || (returned.start < returned.end && row[returned.start] && row[returned.end - 1]))
	gives(returned.end >= end || !row[returned.end])
)
{
	while (start < end && !row[start])
	LOOP(writes(start) keeps(start >= entered(start) && start <= end && NO_MARK(row, entered(start), start)) lessens(end - start))
		start++;
	int behind = start;
	while (behind < end && row[behind])
	LOOP(writes(behind)
		keeps(behind >= entered(behind) && behind <= end)
		keeps(behind == start || row[behind - 1])
		keeps(MARK_IN_EACH(row, start, behind))
		lessens(end - behind))
		behind++;
	return (Words) { start, behind };
}

/* Join these words of so many rows, which are `stride` words apart. */
void join_marks(const uint16_t *marks, int stride, int rows, Words words, uint16_t *out)
PROMISE(
	needs(stride >= 0 && stride <= MARK_WORDS(MOST_SAMPLES) && rows >= 1 && rows <= MOST_SAMPLES)
	needs(words.start >= 0 && words.start <= words.end && words.end <= MARK_WORDS(MOST_SAMPLES))
	needs(PRODUCT(rows - 1, stride) <= 1 << 23 && object(marks, 2 * (PRODUCT(rows - 1, stride) + words.end)) && object(out, 2 * words.end))
	writes(bytes(out, 2 * words.end) JOIN_VARIABLES)
	gives(JOINED(marks, stride, rows, words.start, words.end, out))
);
/* The smallest rectangle with all marks of a picture whose rows have this many
 * words. There are none in the words around r which are not in r. */
Rect marked_rect(const uint16_t *marks, int stride, Rect r)
PROMISE(
	needs(stride >= 1 && stride <= MARK_WORDS(MOST_SAMPLES) && r.x >= 0 && r.y >= 0 && r.w >= 0 && r.h >= 0)
	needs(r.x <= 16 * stride - r.w && r.y <= MOST_SAMPLES - r.h && r.w <= 16 * stride && r.h <= MOST_SAMPLES)
	needs(PRODUCT(r.y + r.h, stride) <= 1 << 23 && object(marks, 2 * PRODUCT(r.y + r.h, stride)))
	writes(MARKED_VARIABLES)
	gives(returned.x >= 0 && returned.y >= 0 && returned.w >= 0 && returned.h >= 0)
	gives(returned.x <= r.x + r.w - returned.w && returned.y <= r.y + r.h - returned.h)
	gives(MARK_INSIDE(marks, stride, r, returned))
);

/* The samples of a side of `to` which are at least partly above those from
 * start to end of the side `from`. It's at least one, also if start isn't before end:
 * marks may go up to the end of their last word. */
static inline Window
samples_above(int start, int end, int from, int to)
PROMISE(
	needs(start >= 0 && start < MOST_SAMPLES + 16 && end >= 0 && end <= from && from >= 1 && from <= MOST_SAMPLES && to >= 1 && to <= MOST_SAMPLES)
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
	writes(whole(out) JOIN_VARIABLES)
);
