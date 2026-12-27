#define FOLLOWS_MARKS
#include "marks.h"
#include <string.h>
#include "simd.h"

/* The bit of the pixel in `word`, if it is one of the first `rows` rows */
#define JOINED_WORD(rows, all, value) (joined < 0 || joined >= (rows) || word < 0 || word >= 8 || PRODUCT(joined, stride) > PRODUCT((all) - 1, stride) || \
	(marks[PRODUCT(joined, stride) + (uint32_t) word] & ~(value)) == 0)

/* Join eight words of each row. Proof: values */
INLINE void
join_eight(const uint16_t *marks, int stride, int rows, uint16_t *out)
PROMISE(
	needs(stride >= 0 && stride <= MARK_WORDS(MOST_SAMPLES) && rows >= 1 && rows <= MOST_SAMPLES)
	needs(PRODUCT(rows - 1, stride) <= 1 << 23 && object(marks, 2 * PRODUCT(rows - 1, stride) + 16) && object(out, 16))
	writes(bytes(out, 16))
	gives(JOINED_WORD(rows, rows, out[word]))
)
{
	vec v = wasm_v128_load(marks);
	(void) product(0, stride);
	for (int y = 1; y < rows; y++)
	LOOP(writes(y, v) keeps(y >= 1 && y <= rows && JOINED_WORD(y, rows, v.h[word])) lessens(rows - y))
		v = wasm_v128_or(v, wasm_v128_load(marks + row_offset(y, rows, stride)));
	only_proof(v = EXACT(8, h, v.h[i]);)
	wasm_v128_store(out, v);
}

/* Proof: z3 */
void
join_marks(const uint16_t *marks, int stride, int rows, Words words, uint16_t *out)
{
	enum { EIGHT = 8 };
	int i = words.start;
	const int last = words.end - EIGHT;
	for (; i < last; i += EIGHT)
	LOOP(
		writes(i, bytes(out, 2 * words.end) marks_say(, word))
		keeps(i >= words.start && i <= words.end && JOINED(marks, stride, rows, words.start, i, out))
		lessens(words.end - i)
	) {
		marks_say(word = (any_column >> 4) - i;)
		join_eight(marks + i, stride, rows, out + i);
	}
	if (last >= words.start) {
		/* Some of these can be known already. */
		marks_say(word = (any_column >> 4) - last;)
		join_eight(marks + last, stride, rows, out + last);
		return;
	}
	for (; i < words.end; i++)
	LOOP(
		writes(i, bytes(out, 2 * words.end))
		keeps(i >= words.start && i <= words.end && JOINED(marks, stride, rows, words.start, i, out))
		lessens(words.end - i)
	) {
		unsigned all = 0;
		for (int y = 0; y < rows; y++)
		LOOP(
			writes(y, all)
			keeps(y >= 0 && y <= rows && all <= 0xffff)
			keeps(joined < 0 || joined >= y || PRODUCT(joined, stride) > PRODUCT(rows - 1, stride) || (marks[PRODUCT(joined, stride) + (uint32_t) i] & ~all) == 0)
			lessens(rows - y)
		)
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
	gives(returned || NO_MARK(row, words.start, words.end))
)
{
	return marked_words(row, words.start, words.end).start < words.end;
}

/* The columns from the first mark to the last one in these words of a row. If there are none, they can be any. */
static Words
marked_columns(const uint16_t *row, Words words)
PROMISE(
	needs(words.start >= 0 && words.start < words.end && words.end <= MARK_WORDS(MOST_SAMPLES) && object(row, 2 * words.end))
	writes()
	gives(any_column < 16 * words.start || any_column >= 16 * words.end || !HAS_MARK(row, any_column) || (any_column >= returned.start && any_column < returned.end))
)
{
	int first = words.start, last = words.end - 1;
	while (first < last && !row[first])
	LOOP(writes(first) keeps(first >= words.start && first <= last && NO_MARK(row, words.start, first)) lessens(last - first))
		first++;
	while (last > first && !row[last])
	LOOP(writes(last) keeps(last >= first && last < words.end && NO_MARK(row, last + 1, words.end)) lessens(last))
		last--;
	return (Words) { 16 * first + __builtin_ctz(row[first] | 1 << 16), 16 * last + 32 - __builtin_clz(row[last] | 1) };
}

Rect
marked_rect(const uint16_t *marks, int stride, Rect r)
{
	const Words words = words_of(r.x, r.x + r.w);
	const int end = r.y + r.h;
	int top = r.y, bottom = end;
/* The row of the pixel has no mark among these. */
#define UNMARKED(from, to) (any_row < (from) || any_row >= (to) || PRODUCT(any_row, stride) > PRODUCT(end, stride) - stride || \
		NO_MARK(marks + PRODUCT(any_row, stride), words.start, words.end))
	marks_say(if (any_row >= r.y && any_row < end) (void) line_start(any_row, end, stride);)
	while (top < bottom && !is_marked(marks + line_start(top, end, stride), words))
	LOOP(writes(top) keeps(top >= r.y && top <= bottom && UNMARKED(r.y, top)) lessens(bottom - top))
		top++;
	while (top < bottom && !is_marked(marks + line_start(bottom - 1, end, stride), words))
	LOOP(writes(bottom) keeps(bottom >= top && bottom <= end && UNMARKED(bottom, end)) lessens(bottom))
		bottom--;
	if (top >= bottom || words.start >= words.end)
		return (Rect) { 0 };
	const int rows = bottom - top;
	uint16_t all[MARK_WORDS(MOST_SAMPLES)];
	inside(rows - 1, 1, rows, stride);
	marks_say(
		joined = any_row >= top && any_row < bottom ? any_row - top : -1;
		if (joined >= 0) {
			(void) row_offset(joined, rows, stride);
			adds_up(top, joined, any_row, stride);
		}
	)
	join_marks(marks + lines_start(top, rows, end, stride), stride, rows, words, all);
	const Words columns = marked_columns(all, words);
	/* The marks are inside of r. But the proofs don't know what they are. */
	const int left = between(r.x, columns.start, r.x + r.w);
	return (Rect) { left, top, between(left, columns.end, r.x + r.w) - left, rows };
#undef UNMARKED
}

/* ---- Squares without marks ---- */

enum { WORDS = MARK_WORDS(MOST_SAMPLES) };
/* The squares of a row of macroblocks. There is an entry before the first one, and there are some
 * behind the last one. */
typedef struct {
	uint16_t light[WORDS + 16];
} Squares;
#define SQUARES(s) object(s, sizeof(Squares))

/* No marks count outside the changes. The line has a spare word at each end. */
static void
end_line(uint16_t line[WORDS + 16], int start, int end)
PROMISE(needs(object(line, 2 * (WORDS + 16)) && start >= 0 && start < end && end <= MOST_SAMPLES) writes(bytes(line, 2 * (WORDS + 16))))
{
	const int first = start >> 4, last = MARK_WORDS(end);
	line[first + 1] &= 0xffffu << (start & 15);
	line[last] &= (2u << ((end - 1) & 15)) - 1;
}

/* A row of squares: those without marks in this line, which begins with column x. They are in the
 * bits from `shift` on. */
static void
add_squares(const uint16_t line[WORDS + 16], int x, int columns, int shift, int reach, Squares *out)
PROMISE(
	needs(object(line, 2 * (WORDS + 16)) && x >= 0 && columns >= 1 && columns <= WORDS && (x >> 4) + columns <= WORDS + 1)
	needs(shift >= 0 && shift <= 12 && reach >= 0 && reach <= 4 && SQUARES(out))
	writes(*out)
)
{
	/* The four marks of each square and, for changes of pixels, the
	 * adjacent pairs whose colors can reach the square. */
	const uint16_t *const from = line + ((x + 16 - reach) >> 4);
	const int skipped = (x + 16 - reach) & 15;
	for (int i = 0; i < columns; i += 8)
	LOOP(writes(i, *out) keeps(i >= 0 && i % 8 == 0 && i <= columns + 7) lessens(columns + 8 - i))
	{
		const vec next = wasm_v128_load(from + i + 1);
		vec v = wasm_v128_or(wasm_u16x8_shr(wasm_v128_load(from + i), skipped),
			wasm_i16x8_shl(wasm_i16x8_shl(next, 15 - skipped), 1));
		if (reach) {
			const vec more = wasm_v128_or(wasm_u16x8_shr(next, skipped),
				wasm_i16x8_shl(wasm_i16x8_shl(wasm_v128_load(from + i + 2), 15 - skipped), 1));
			const vec four = wasm_v128_or(wasm_u16x8_shr(v, 4), wasm_i16x8_shl(more, 12));
			if (reach == 4)
				v = wasm_v128_or(v, wasm_v128_or(wasm_u16x8_shr(v, 8), wasm_i16x8_shl(more, 8)));
			v = wasm_v128_or(v, four);
		}
		v = wasm_v128_or(v, wasm_u16x8_shr(v, 1));
		v = wasm_v128_andnot(SPLAT16(0x1111), wasm_v128_or(v, wasm_u16x8_shr(v, 2)));
		/* Now each square has a bit, with three others between them. */
		v = wasm_v128_or(v, wasm_u16x8_shr(v, 3));
		v = wasm_v128_and(wasm_v128_or(v, wasm_u16x8_shr(v, 6)), SPLAT16(15));
		wasm_v128_store(out->light + 1 + i, wasm_v128_or(wasm_v128_load(out->light + 1 + i), wasm_i16x8_shl(v, shift)));
	}
}

/* Four macroblocks from entry i on, in words */
INLINE vec
four_from(const Squares *s, int i)
{
	return wasm_u32x4_extend_low_u16x8(wasm_v128_load64_zero(s->light + i));
}

/* Whether all of these squares are there in four places */
INLINE vec
all_of(vec here, unsigned squares, vec beside, unsigned a, vec line, unsigned b, vec corner, unsigned c)
{
	const vec all = wasm_v128_and(wasm_v128_and(wasm_v128_or(here, wasm_i32x4_splat(~squares)), wasm_v128_or(beside, wasm_i32x4_splat(~a))),
		wasm_v128_and(wasm_v128_or(line, wasm_i32x4_splat(~b)), wasm_v128_or(corner, wasm_i32x4_splat(~c))));
	return wasm_i32x4_eq(all, wasm_i32x4_const_splat(-1));
}

/* Add the squares of colors to a row of macroblocks. Each of them needs four squares of brightness,
 * and the 12 around these. */
static void
add_colors(const Squares *above, const Squares *row, const Squares *below, int columns, Unseen *out)
PROMISE(
	needs(SQUARES(above) && SQUARES(row) && SQUARES(below) && columns >= 1 && columns <= WORDS)
	needs(object(out, sizeof(Unseen) * columns))
	writes(whole(out))
)
{
	for (int i = 0; i < columns; i += 4)
	LOOP(writes(i, whole(out)) keeps(i >= 0 && i % 4 == 0 && i <= columns + 3) lessens(columns + 4 - i))
	{
		const vec u = four_from(above, i + 1), here = four_from(row, i + 1), d = four_from(below, i + 1);
		const vec left = four_from(row, i), right = four_from(row, i + 2);
		vec all = here;
		all = wasm_v128_or(all, wasm_v128_and(all_of(here, 0x0777, left, 0x0888, u, 0x7000, four_from(above, i), 0x8000), wasm_i32x4_const_splat(UNSEEN_COLOR)));
		all = wasm_v128_or(all, wasm_v128_and(all_of(here, 0x0eee, right, 0x0111, u, 0xe000, four_from(above, i + 2), 0x1000), wasm_i32x4_const_splat(UNSEEN_COLOR << 1)));
		all = wasm_v128_or(all, wasm_v128_and(all_of(here, 0x7770, left, 0x8880, d, 0x0007, four_from(below, i), 0x0008), wasm_i32x4_const_splat(UNSEEN_COLOR << 2)));
		all = wasm_v128_or(all, wasm_v128_and(all_of(here, 0xeee0, right, 0x1110, d, 0x000e, four_from(below, i + 2), 0x0001), wasm_i32x4_const_splat(UNSEEN_COLOR << 3)));
		if (i + 4 <= columns)
			wasm_v128_store(out + i, all);
		else {
			Unseen four[4];
			wasm_v128_store(four, all);
			memcpy(out + i, four, sizeof(Unseen) * (columns & 3));
		}
	}
}

/* The number of squares of brightness in a row of macroblocks */
static int
count_squares(const Unseen *row, int columns)
PROMISE(
	needs(columns >= 1 && columns <= WORDS && object(row, sizeof(Unseen) * columns))
	writes()
	gives(returned >= 0 && returned <= 16 * WORDS)
)
{
	int number = 0;
	for (int i = 0; i < columns; i++)
	LOOP(writes(i, number) keeps(i >= 0 && i <= columns && number >= 0 && number <= 16 * i) lessens(columns - i))
		number += __builtin_popcount(row[i] & UNSEEN_LIGHT);
	return number;
}

/* The squares of brightness of a row of macroblocks. Around the rectangle, there is nothing to see. */
static void
find_squares(const uint16_t *marks, int w, int h, Rect r, Rect changed, int reach, int row, Squares *out)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES)
	needs(r.w >= 1 && r.h >= 1 && r.x >= 0 && r.y >= 0 && r.x <= w - r.w && r.y <= h - r.h && r.w <= w && r.h <= h)
	needs(CHANGE_MAP(marks, w, h, changed, reach))
	needs(row >= 0 && row < MARK_WORDS(r.h) && SQUARES(out))
	writes(*out JOIN_VARIABLES)
)
{
	const int stride = MARK_WORDS(w), columns = MARK_WORDS(r.w);
	const Words words = words_of(changed.x, changed.x + changed.w);
	uint16_t line[WORDS + 16] = { 0 };
	memset(out->light + 1, 0, 2 * columns);
	for (int k = 0; k < 4; k++)
	COUNTS(k, 4, whole(line), *out JOIN_VARIABLES)
	{
		const int y = r.y + 16 * row + 4 * k;
		const int top = y - reach > changed.y ? y - reach : changed.y;
		const int end = between(0, y + 4 + reach, changed.y + changed.h);
		if (y >= r.y + r.h || end <= top)
			memset(line + 1 + words.start, 0, 2 * (words.end - words.start));
		else if (!marks)
			memset(line + 1 + words.start, 0xff, 2 * (words.end - words.start));
		else {
			const uint32_t first = lines_start(top, end - top, h, stride);
			adds_up(end - top - 1, 1, end - top, stride);
			(void) product(1, stride);
			join_marks(marks + first, stride, end - top, words, line + 1);
		}
		end_line(line, changed.x, changed.x + changed.w);
		add_squares(line, r.x, columns, 4 * k, reach, out);
	}
	out->light[0] = out->light[columns + 1] = 0xffff;
	out->light[columns] |= unseen_outside(r.w - 16 * (columns - 1), r.h - 16 * row);
}

int
unseen_marks(const uint16_t *marks, int w, int h, Rect r, Rect changed, int reach, Unseen *out)
{
	const int columns = MARK_WORDS(r.w), rows = MARK_WORDS(r.h);
	Squares three[3];
	int number = 0;
	memset(&three[0], 0xff, sizeof(Squares));
	find_squares(marks, w, h, r, changed, reach, 0, &three[1]);
	for (int row = 0; row < rows; row++)
	LOOP(writes(row, number, whole(three), whole(out) JOIN_VARIABLES) keeps(row >= 0 && row <= rows && number >= 0 && number <= row << 13) lessens(rows - row))
	{
		Squares *const above = &three[row % 3], *const here = &three[(row + 1) % 3], *const below = &three[(row + 2) % 3];
		if (row + 1 < rows)
			find_squares(marks, w, h, r, changed, reach, row + 1, below);
		else
			memset(below, 0xff, sizeof(Squares));
		Unseen *const line = out + line_start(row, rows, columns);
		add_colors(above, here, below, columns, line);
		number += count_squares(line, columns);
		line[columns - 1] |= unseen_outside(r.w - 16 * (columns - 1), r.h - 16 * row);
	}
	Unseen *const last = out + line_start(rows - 1, rows, columns);
	const Unseen below = unseen_outside(16, r.h - 16 * (rows - 1));
	for (int i = 0; i < columns; i++)
	COUNTS(i, columns, whole(out))
		last[i] |= below;
	/* Those behind the edges are always there. */
	return number - (16 * (int) product(rows, columns) - (int) product((r.h + 3) >> 2, (r.w + 3) >> 2));
}
