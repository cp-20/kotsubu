#include "alpha-reader.h"
#include <stdlib.h>
#include <string.h>
#include "planned.h"
#include "simd.h"

/* Room for so many rows. The first one is above the picture, and has zeros. */
static uint8_t *
reserve_levels(int room, int w)
PROMISE(
	needs(room >= 1 && room <= VP8L_MOST_ROWS + ALPHA_MOST_ROWS && w >= 1 && w <= VP8L_MOST_SIDE)
	writes(heap)
	gives(PRODUCT(room, w) <= 1 << 30 && PRODUCT(room, w) >= (uint32_t) w)
	gives(returned == NULL || object(returned, PRODUCT(room, w)))
)
{
	uint8_t *const levels = malloc(planned(product(room, w), PLAN_ALPHA_LEVELS(room, w)));
	inside(0, 1, room, w);
	(void) product(1, w);
	if (levels)
		for (int i = 0; i < w; i++)
		COUNTS(i, w, whole(levels))
			levels[i] = 0;
	return levels;
}

AlphaReader *
alpha_open(const uint8_t *data, size_t size, int w, int h, int most_rows, uint32_t *again, int *status)
{
	*status = 422;
	/* The method, the filter, and four bits that don't matter */
	const int method = size ? *data & 3 : 2;
	if (method > 1 || (method == 0 && size - 1 < product(h, w)))
		return NULL;
	AlphaReader *const a = calloc(1, planned_constant(sizeof(*a), PLAN_ALPHA));
	const int room = most_rows + VP8L_MOST_ROWS;
	uint8_t *const levels = reserve_levels(room, w);
	*status = 413;
	if (a && levels) {
		a->w = w;
		a->h = a->left = h;
		a->filter = *data >> 2 & 3;
		a->room = room;
		a->levels = levels;
		if (method == 0) {
			a->raw = data + 1;
			*status = 0;
			return a;
		}
		a->packed = vp8l_open(data + 1, size - 1, w, h, VP8L_GREEN, again, status);
		if (!*status)
			return a;
	}
	free(levels);
	free(a);
	return NULL;
}

void
alpha_close(AlphaReader *a)
{
	if (!a)
		return;
	vp8l_close(a->packed);
	free(a->levels);
	free(a);
}

/* ---- Filters ---- */

/* All of them change rows with differences into rows with levels, and begin at the row
 * above them. */

/* The first level of a row is a difference to the one above, the others to the one on
 * their left. */
static void
add_left(uint8_t *above, size_t w)
PROMISE(needs(w >= 1 && w <= VP8L_MOST_SIDE && object(above, 2 * w)) writes(whole(above)))
{
	uint8_t *const row = above + w;
	uint8_t last = *above;
	size_t x = 0;
	for (; x + 16 <= w; x += 16)
	LOOP(writes(x, last, whole(row)) keeps(x <= w) lessens(w - x))
	{
		vec v = wasm_v128_load(row + x);
		v = wasm_i8x16_add(v, wasm_i64x2_shl(v, 8));
		v = wasm_i8x16_add(v, wasm_i64x2_shl(v, 16));
		v = wasm_i8x16_add(v, wasm_i64x2_shl(v, 32));
		v = wasm_i8x16_add(v, pick8(v, -1, -1, -1, -1, -1, -1, -1, -1, 7, 7, 7, 7, 7, 7, 7, 7));
		v = wasm_i8x16_add(v, wasm_i8x16_splat(last));
		wasm_v128_store(row + x, v);
		last = wasm_u8x16_extract_lane(v, 15);
	}
	for (; x < w; x++)
	COUNTS(x, w, last, whole(row))
		last = row[x] += last;
}

static void
add_above(uint8_t *above, size_t w)
PROMISE(needs(w >= 1 && w <= VP8L_MOST_SIDE && object(above, 2 * w)) writes(whole(above)))
{
	uint8_t *const row = above + w;
	size_t x = 0;
	for (; x + 16 <= w; x += 16)
	LOOP(writes(x, whole(row)) keeps(x <= w) lessens(w - x))
		wasm_v128_store(row + x, wasm_i8x16_add(wasm_v128_load(row + x), wasm_v128_load(above + x)));
	WIDE_LOOP
	for (; x < w; x++)
	COUNTS(x, w, whole(row))
		row[x] += above[x];
}

/* The differences to left + above - corner, but at least 0 and at most 255. This is for the
 * part of a row from x on, and x isn't 0. */
static void
add_gradient(uint8_t *above, size_t w, size_t x, size_t end)
PROMISE(
	needs(w >= 1 && w <= VP8L_MOST_SIDE && object(above, 2 * w) && x >= 1 && x <= w && end <= w)
	writes(whole(above))
)
{
	uint8_t *const row = above + w;
	int left = row[x - 1], corner = above[x - 1];
	for (; x < end; x++)
	LOOP(writes(x, left, corner, whole(row)) keeps(x >= 1 && x <= w && left >= 0 && left <= 255 && corner >= 0 && corner <= 255) lessens(w - x))
	{
		const int level = left + above[x] - corner;
		corner = above[x];
		left = row[x] = (uint8_t) (row[x] + (level < 0 ? 0 : level > 255 ? 255 : level));
	}
}

/* Rows become columns. Each turn moves the halves of everything into each other, like
 * cards. */
INLINE void
transpose(vec v[16])
PROMISE(needs(object(v, 256)) writes(bytes(v, 256)))
{
	for (int k = 0; k < 4; k++) {
		vec next[16];
		for (int i = 0; i < 8; i++) {
			next[2 * i] = zip_low8(v[i], v[i + 8]);
			next[2 * i + 1] = zip_high8(v[i], v[i + 8]);
		}
		for (int i = 0; i < 16; i++)
			v[i] = next[i];
	}
}

_Static_assert((int) VP8L_MOST_ROWS == 16, "add_gradients changes 16 rows");
/* The same for 16 rows. Each one is a column behind the one above, so that a vector has
 * a level of every row, and the last two vectors have everything that the next one
 * needs. The first column is ready. */
static void
add_gradients(uint8_t *above, size_t w)
PROMISE(
	needs(w >= 32 && w <= VP8L_MOST_SIDE && object(above, 17 * w))
	writes(whole(above))
)
{
	uint8_t *const rows = above + w;
	uint8_t last[16], corners[16];
	for (int i = 0; i < 16; i++)
	COUNTS(i, 16, whole(above), whole(last), whole(corners))
	{
		uint8_t *const before_ = above + start_of_row(i, w);
		if (i < 15)
			add_gradient(before_, w, 1, 16 - i);
		last[i] = before_[w + 15 - i];
		corners[i] = before_[15 - i];
	}
	vec left = wasm_v128_load(last), corner = wasm_v128_load(corners);
	size_t x = 16;               /* where the first row is */
	for (; x + 16 <= w; x += 16)
	LOOP(writes(x, left, corner, whole(rows)) keeps(x >= 16 && x <= w) lessens(w - x))
	{
		vec v[16];
		for (int i = 0; i < 16; i++)
		COUNTS(i, 16, whole(v))
			v[i] = wasm_v128_load(rows + start_of_row(i, w) + x - i);
		transpose(v);
		for (int i = 0; i < 16; i++)
		COUNTS(i, 16, left, corner, whole(v))
		{
			const vec up = wasm_i8x16_shuffle(wasm_v128_load(above + x - 15 + i), left, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30);
			const vec less = wasm_u8x16_sub_sat(left, wasm_u8x16_sub_sat(corner, up));
			v[i] = left = wasm_i8x16_add(v[i], wasm_u8x16_add_sat(less, wasm_u8x16_sub_sat(up, corner)));
			corner = up;
		}
		transpose(v);
		for (int i = 0; i < 16; i++)
		COUNTS(i, 16, whole(rows))
			wasm_v128_store(rows + start_of_row(i, w) + x - i, v[i]);
	}
	for (int i = 0; i < 16; i++)
	COUNTS(i, 16, whole(above))
		add_gradient(above + start_of_row(i, w), w, x - i, w);
}

/* `first`: there is no row above the first one. */
static void
undo_filter(int filter, uint8_t *above, size_t w, int count, int first)
PROMISE(
	needs(w >= 1 && w <= VP8L_MOST_SIDE && count >= 1 && count <= VP8L_MOST_ROWS && object(above, (1 + VP8L_MOST_ROWS) * w))
	writes(whole(above))
)
{
	if (filter == GRADIENT) {
		for (int i = 0; i < count; i++)
		COUNTS(i, count, whole(above))
		{
			uint8_t *const last = above + start_of_row(i, w);
			last[w] += *last;
		}
		/* Rows behind the last one don't matter, but there is room for them. */
		if (w >= 32 && count > 4)
			add_gradients(above, w);
		else
			for (int i = 0; i < count; i++)
			COUNTS(i, count, whole(above))
				add_gradient(above + start_of_row(i, w), w, 1, w);
		return;
	}
	for (int i = 0; i < count && filter != NOTHING; i++)
	COUNTS(i, count, whole(above))
		if (filter == LEFT || (first && !i))
			add_left(above + start_of_row(i, w), w);
		else
			add_above(above + start_of_row(i, w), w);
}

/* ---- Rows ---- */

/* Read the next rows. Returns how many, or 0 if the data is damaged.
 * Proof: cases FOR_RAW; separate */
static int
next_levels(AlphaReader *a, uint32_t to)
PROMISE(
	needs(object(a, sizeof(AlphaReader)))
	ALPHA_READER(needs, a, 1, ALPHA_RAW(a), VP8L_DATA(a->packed))
	needs(VP8L_MOST_ROWS * a->w <= PRODUCT(a->room, a->w) && to <= PRODUCT(a->room, a->w) - VP8L_MOST_ROWS * a->w)
	writes(a->left, whole(a->levels); VP8L_CHANGES(a->packed, !HAS_RAW(a)))
	gives(returned == 0 || returned == (before(a->left) < VP8L_MOST_ROWS ? before(a->left) : VP8L_MOST_ROWS))
	gives(a->left == before(a->left) - returned)
	gives(returned == 0 || HAS_RAW(a) || (VP8L_STATE(a->packed) && a->packed->y == a->h - a->left))
)
{
	const uint32_t w = a->w;
	int count = a->left < VP8L_MOST_ROWS ? a->left : VP8L_MOST_ROWS;
	if (!count)
		return 0;
	uint8_t *const levels = a->levels + to;
	size_t stride = w;
	const uint8_t *rows = a->raw;
	if (rows)
		rows += lines_start(a->h - a->left, count, a->h, w);
	else if (!(rows = vp8l_rows(a->packed, &count, &stride)))
		return 0;
	all_rows(w);
	inside(0, count, VP8L_MOST_ROWS, w);
	if (stride == w)
		memcpy(levels, rows, product(count, w));
	else
		for (int i = 0; i < count; i++)
		COUNTS(i, count, whole(a->levels))
			memcpy(levels + start_of_row(i, w), rows + start_of_row(i, stride), w);
	a->left -= count;
	return count;
}

/* Move the rows that the caller hasn't used to the start, and the last used one in front of them. */
static void
forget_given(AlphaReader *a)
PROMISE(
	needs(object(a, sizeof(AlphaReader)) && ALPHA_NUMBERS(a) && ALPHA_PLACE(a) && object(a->levels, PRODUCT(a->room, a->w)))
	writes(a->ready, a->given, whole(a->levels))
	gives(a->ready == before(a->ready) - before(a->given) && a->given == 0)
)
{
	a->ready -= a->given;
	memmove(a->levels, a->levels + lines_start(a->given, a->ready + 1, a->room, a->w), product(a->ready + 1, a->w));
	a->given = 0;
}

/* Read rows behind the last one that is ready. Returns 0 if the data is damaged.
 * Proof: cases FOR_RAW; separate */
static int
more_ready(AlphaReader *a)
PROMISE(
	needs(object(a, sizeof(AlphaReader)))
	ALPHA_READER(needs, a, 1, ALPHA_RAW(a), VP8L_DATA(a->packed))
	needs(a->given == 0 && a->ready < a->room - VP8L_MOST_ROWS)
	writes(a->ready, a->left, whole(a->levels); VP8L_CHANGES(a->packed, !HAS_RAW(a)))
	gives(!returned || (ALPHA_STATE(a) && a->left == (before(a->left) < VP8L_MOST_ROWS ? 0 : before(a->left) - VP8L_MOST_ROWS)))
	gives(!returned || a->ready == before(a->ready) + (before(a->left) - a->left))
	gives(!returned || a->left < before(a->left))
)
{
	const uint32_t w = a->w;
	const int first = a->left == a->h, ready = a->ready;
	all_rows(w);
	const uint32_t above = lines_start(ready, 1 + VP8L_MOST_ROWS, a->room, w);
	const int more = next_levels(a, above + w);
	if (!more)
		return 0;
	undo_filter(a->filter, a->levels + above, w, more, first);
	a->ready = ready + more;
	return 1;
}

const uint8_t *
alpha_rows(AlphaReader *a, int count)
{
	forget_given(a);
	_Static_assert(ALPHA_MOST_ROWS <= 2 * VP8L_MOST_ROWS, "reading twice is enough");
	for (int i = 0; i < 2 && a->ready < count; i++)
		if (!more_ready(a))
			return NULL;
	if (a->ready < count)
		return NULL;
	a->given = count;
	inside(1, count, a->room, a->w);
	return a->levels + a->w;
}
