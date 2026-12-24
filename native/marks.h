/* Which pixels of a picture changed: a bit for each one, in a word for each
 * 16 pixels of a row. The first pixel has the lowest bit. */
#pragma once
#include <stdint.h>
#include "rect.h"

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
{
	while (start < end && !row[start])
		start++;
	Words r = { start, start };
	while (r.end < end && row[r.end])
		r.end++;
	return r;
}

/* Join these words of so many rows, which are `stride` words apart. */
void join_marks(const uint16_t *marks, int stride, int rows, Words words, uint16_t *out);
/* The smallest rectangle with all marks of a picture whose rows have this many
 * words. Only the words around r count. */
Rect marked_rect(const uint16_t *marks, int stride, Rect r);
