#include "marks.h"
#include "simd.h"

INLINE vec
join_vectors(const uint16_t *marks, int stride, int rows)
{
	vec v = wasm_v128_load(marks);
	for (int y = 1; y < rows; y++)
		v = wasm_v128_or(v, wasm_v128_load(marks + y * stride));
	return v;
}

void
join_marks(const uint16_t *marks, int stride, int rows, Words words, uint16_t *out)
{
	enum { EIGHT = 8 };
	int i = words.start;
	const int last = words.end - EIGHT;
	for (; i < last; i += EIGHT)
		wasm_v128_store(out + i, join_vectors(marks + i, stride, rows));
	if (last >= words.start) {
		/* Some of these can be known already. */
		wasm_v128_store(out + last, join_vectors(marks + last, stride, rows));
		return;
	}
	for (; i < words.end; i++) {
		unsigned all = 0;
		for (int y = 0; y < rows; y++)
			all |= marks[y * stride + i];
		out[i] = all;
	}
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
