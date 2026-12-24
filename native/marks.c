#include "marks.h"
#include "simd.h"

INLINE vec
join_vectors(const uint16_t *marks, int stride, int rows)
PROMISE(
	needs(stride >= 0 && stride <= MARK_WORDS(MOST_SAMPLES) && rows >= 1 && rows <= MOST_SAMPLES)
	needs(PRODUCT(rows - 1, stride) <= 1 << 23 && object(marks, 2 * PRODUCT(rows - 1, stride) + 16))
	writes()
)
{
	vec v = wasm_v128_load(marks);
	for (int y = 1; y < rows; y++)
	COUNTS(y, rows, v)
		v = wasm_v128_or(v, wasm_v128_load(marks + row_offset(y, rows, stride)));
	return v;
}

void
join_marks(const uint16_t *marks, int stride, int rows, Words words, uint16_t *out)
{
	enum { EIGHT = 8 };
	int i = words.start;
	const int last = words.end - EIGHT;
	for (; i < last; i += EIGHT)
	LOOP(writes(i, bytes(out, 2 * words.end)) keeps(i >= words.start && i <= words.end) lessens(words.end - i))
		wasm_v128_store(out + i, join_vectors(marks + i, stride, rows));
	if (last >= words.start) {
		/* Some of these can be known already. */
		wasm_v128_store(out + last, join_vectors(marks + last, stride, rows));
		return;
	}
	for (; i < words.end; i++)
	COUNTS(i, words.end, bytes(out, 2 * words.end))
	{
		unsigned all = 0;
		for (int y = 0; y < rows; y++)
		COUNTS(y, rows, all)
			all |= marks[row_offset(y, rows, stride) + i];
		out[i] = all;
	}
}

static int
is_marked(const uint16_t *row, Words words)
PROMISE(
	needs(words.start >= 0 && words.start <= words.end && words.end <= MARK_WORDS(MOST_SAMPLES))
	needs(words.start == words.end || object(row, 2 * words.end))
	writes()
	gives(!returned || words.start < words.end)
)
{
	return marked_words(row, words.start, words.end).start < words.end;
}

Rect
marked_rect(const uint16_t *marks, int stride, Rect r)
{
	const Words words = words_of(r.x, r.x + r.w);
	const int end = r.y + r.h;
	int top = r.y, bottom = end;
	while (top < bottom && !is_marked(marks + line_start(top, end, stride), words))
	COUNTS(top, bottom)
		top++;
	while (top < bottom && !is_marked(marks + line_start(bottom - 1, end, stride), words))
	LOOP(writes(bottom) keeps(bottom >= top && bottom <= end) lessens(bottom))
		bottom--;
	if (top >= bottom)
		return (Rect) { 0 };
	int left = 16 * words.end, right = 0;
	for (int y = top; y < bottom; y++)
	COUNTS(y, bottom, left, right)
	{
		/* The words between the first and the last marks don't matter. */
		const uint16_t *const row = marks + line_start(y, end, stride);
		for (int i = words.start; i < words.end && 16 * i < left; i++)
		COUNTS(i, words.end, left)
			if (row[i]) {
				const int x = 16 * i + __builtin_ctz(row[i]);
				left = x < left ? x : left;
			}
		for (int i = words.end - 1; i >= words.start && 16 * (i + 1) > right; i--)
		LOOP(writes(i, right) keeps(i >= words.start - 1 && i < words.end) lessens(i - words.start + 1))
			if (row[i]) {
				const int x = 16 * i + 32 - __builtin_clz(row[i]);
				right = x > right ? x : right;
			}
	}
	/* The marks are inside of r. But the proofs don't know what they are. */
	left = between(r.x, left, r.x + r.w);
	return (Rect) { left, top, between(left, right, r.x + r.w) - left, bottom - top };
}
