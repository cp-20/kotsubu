#include "marks.h"

void
join_marks(const uint16_t *marks, int stride, int rows, Words words, uint16_t *out)
{
	for (int i = words.start; i < words.end; i++)
		out[i] = marks[i];
	for (int y = 1; y < rows; y++)
		for (int i = words.start; i < words.end; i++)
			out[i] |= marks[y * stride + i];
}

static int
is_marked(const uint16_t *row, Words words)
{
	return marked_words(row, words.start, words.end).start < words.end;
}

Rect
marked_rect(const uint16_t *marks, int stride, Rect r)
{
	const Words words = words_of(r.x, r.x + r.w);
	int top = r.y, bottom = r.y + r.h;
	while (top < bottom && !is_marked(marks + top * stride, words))
		top++;
	while (top < bottom && !is_marked(marks + (bottom - 1) * stride, words))
		bottom--;
	if (top >= bottom)
		return (Rect) { 0 };
	int left = 16 * words.end, right = 0;
	for (int y = top; y < bottom; y++) {
		/* The words between the first and the last marks don't matter. */
		const uint16_t *const row = marks + y * stride;
		for (int i = words.start; i < words.end && 16 * i < left; i++)
			if (row[i]) {
				const int x = 16 * i + __builtin_ctz(row[i]);
				left = x < left ? x : left;
			}
		for (int i = words.end - 1; i >= words.start && 16 * (i + 1) > right; i--)
			if (row[i]) {
				const int end = 16 * i + 32 - __builtin_clz(row[i]);
				right = end > right ? end : right;
			}
	}
	return (Rect) { left, top, right - left, bottom - top };
}
