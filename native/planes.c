#include "planes.h"
#include <stdlib.h>
#include <string.h>
#include "lanczos.h"
#include "simd.h"

/* In planes, rows are cheaper to add up than columns, as in resize.c. Here
 * they also come first because the results are smaller then: source rows need
 * no copy, and only four new rows at a time are kept.
 *
 * Two new samples next to each other need nearly the same source samples. So both
 * sums run side by side, and each source sample is loaded only once for them.
 * Columns also take four new rows at once: a vector has two samples of each
 * row, so all sums of a new column are in one vector in the end. */

/* The sums of the weights. WebP files have 219 / 255 of the range of JPEG files
 * for brightness, above 16, and 224 / 255 for colors, around 128. */
enum { ONE = 1 << 14, LUMA_ONE = 14071, COLOR_ONE = 14392, FROM_LUMA_ONE = 19077, FROM_COLOR_ONE = 18651 };

/* ---- Kernels ---- */

#define SPLAT_LANE(v, i) wasm_i32x4_shuffle(v, v, i, i, i, i)

/* Samples of two source rows for the sums of four columns, a and b with a
 * number. Their weights for both new rows are in two lanes of a vector. */
#define ADD_FOUR(i, samples, weights, lane) { \
	const vec v_ = samples; \
	a##i = wasm_i32x4_add(a##i, wasm_i32x4_dot_i16x8(v_, SPLAT_LANE(weights, lane))); \
	b##i = wasm_i32x4_add(b##i, wasm_i32x4_dot_i16x8(v_, SPLAT_LANE(weights, lane + 1))); \
}
#define ADD_ROWS(s, t, weights, lane) { \
	const vec s_ = wasm_v128_load(s), t_ = wasm_v128_load(t), low_ = zip_low8(s_, t_), high_ = zip_high8(s_, t_); \
	ADD_FOUR(0, wasm_u16x8_extend_low_u8x16(low_), weights, lane) \
	ADD_FOUR(1, wasm_u16x8_extend_high_u8x16(low_), weights, lane) \
	ADD_FOUR(2, wasm_u16x8_extend_low_u8x16(high_), weights, lane) \
	ADD_FOUR(3, wasm_u16x8_extend_high_u8x16(high_), weights, lane) \
}

/* The sums of rows with weights, for two new rows. They have six more bits than
 * samples. A vector gets two columns of four rows, and this fills one half of it. */
/* Proof: any-loads */
STEP void
sum_rows(const uint8_t *rows, size_t stride, const Two *weights, int pairs, int16_t *out, int n)
PROMISE(
	needs(n >= 1 && n <= MOST_SAMPLES && pairs >= 1 && pairs <= MOST_PAIRS && stride >= n + 15 && stride <= 1 << 16)
	needs(PRODUCT(2 * pairs, stride) <= 1 << 30 && object(rows, PRODUCT(2 * pairs, stride)))
	needs(object(weights, sizeof(Two) * pairs) && object(out, 8 * ROUND_UP(n, 16)))
	writes(whole(out))
)
{
	const vec half = SPLAT32(1 << 7);
	(void) product(0, stride);
	(void) product(2 * pairs, stride);
	WALKS(rows);
	WALKS(out);
	for (int x = 0; x < n; x += 16, rows += 16, out += 64)
	LOOP(
		writes(x, rows, out, whole(out))
		keeps(x >= 0 && x % 16 == 0 && x <= ROUND_UP(n, 16) && WALKED(rows, x) && WALKED(out, 8 * x))
		lessens(ROUND_UP(n, 16) - x)
	)
	{
		AGAIN(rows);
		AGAIN(out);
		vec a0 = half, a1 = half, a2 = half, a3 = half, b0 = half, b1 = half, b2 = half, b3 = half;
		const Two *p = weights;
		uint32_t at = 0;
		int left = pairs;
		WALKS(p);
		for (; left >= 2; left -= 2, p += 2)
		LOOP(
			writes(left, p, at, a0, a1, a2, a3, b0, b1, b2, b3)
			keeps(left >= 0 && left <= pairs && WALKED(p, sizeof(Two) * (pairs - left)) && at == PRODUCT(2 * (pairs - left), stride))
			lessens(left)
		)
		{
			inside(2 * (pairs - left), 4, 2 * pairs, stride);
			AGAIN(p);
			const vec four = wasm_v128_load(p);
			const uint8_t *const row = rows + at, *const second = row + stride, *const third = second + stride, *const last = third + stride;
			ADD_ROWS(row, second, four, 0)
			ADD_ROWS(third, last, four, 2)
			at += 4 * stride;
		}
		if (left) {
			inside(2 * (pairs - left), 2, 2 * pairs, stride);
			AGAIN(p);
			const vec two = wasm_v128_load64_zero(p);
			const uint8_t *const row = rows + at;
			ADD_ROWS(row, row + stride, two, 0)
		}
#define NARROW(p, q) wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(p, 8), wasm_i32x4_shr(q, 8))
		const vec c = NARROW(a0, a1), d = NARROW(b0, b1), e = NARROW(a2, a3), f = NARROW(b2, b3);
#undef NARROW
#define STORE(i, v) wasm_v128_store64_lane(out + 16 * (i), v, 0); wasm_v128_store64_lane(out + 16 * (i) + 8, v, 1)
		STORE(0, zip_low32(c, d));
		STORE(1, zip_high32(c, d));
		STORE(2, zip_low32(e, f));
		STORE(3, zip_high32(e, f));
#undef STORE
	}
}

/* A new column of four rows, and the next one */
typedef struct {
	vec one, two;
} Columns;

/* The table for the columns of a plane with so many new ones, from here on */
#define NEXT_COLUMNS(at, windows, w, from) (object(windows, sizeof(Window) * COLUMN_TWOS(w)) && \
	STARTS_INSIDE(windows, COLUMN_TWOS(w), from) && NEXT_ENTRIES(at, 1, windows, COLUMN_TWOS(w)))

/* Add up two new columns whose source samples start at `at`, an entry of the table. */
INLINE Columns
sum_columns(const int16_t *sums, int from, const Window *windows, int w, const Window *at, const Two *weights, int pairs, vec start)
PROMISE(
	needs(from >= 1 && from <= MOST_SAMPLES && w >= 1 && w <= MOST_SAMPLES && pairs >= 1 && pairs <= MOST_PAIRS)
	needs(object(sums, 8 * from + 16 * pairs) && object(weights, sizeof(Two) * pairs))
	needs(NEXT_COLUMNS(at, windows, w, from))
	writes()
)
{
	const char *const bytes_of_sums = (const char *) sums;
	vec one = start, two = start;
	int k = 0;
	(void) from, (void) windows, (void) w; /* only for the promise */
#define ADD(k, weights, lane) { \
	const vec v = any_of(at, wasm_v128_load(bytes_of_sums + 8 * at->start + 16 * (k))); \
	one = wasm_i32x4_add(one, wasm_i32x4_dot_i16x8(v, SPLAT_LANE(weights, lane))); \
	two = wasm_i32x4_add(two, wasm_i32x4_dot_i16x8(v, SPLAT_LANE(weights, lane + 1))); \
}
	for (; k + 2 <= pairs; k += 2)
	LOOP(writes(k, one, two) keeps(k >= 0 && k <= pairs) lessens(pairs - k))
	{
		const vec four = wasm_v128_load(weights + k);
		ADD(k, four, 0)
		ADD(k + 1, four, 2)
	}
	if (k < pairs) {
		const vec last = wasm_v128_load64_zero(weights + k);
		ADD(k, last, 0)
	}
#undef ADD
	/* Sums have 20 more bits than samples. */
	return (Columns) { wasm_i32x4_shr(one, 20), wasm_i32x4_shr(two, 20) };
}

/* Eight new samples of four rows */
#define FOUR_ROWS(out, stride, w) object(out, 3 * (stride) + ROUND_UP(w, 8))
#define FOUR_COLUMNS(out, stride, w) (PRODUCT(ROUND_UP(w, 8), stride) <= 1 << 27 && \
	object(out, PRODUCT(ROUND_UP(w, 8), stride) - (stride) + 4))

/* What the weights for a new column add up to */
static int
range_one(enum Range range)
{
	return range == WEBP_BRIGHTNESS ? LUMA_ONE : range == WEBP_COLORS ? COLOR_ONE : range == FROM_BRIGHTNESS ? FROM_LUMA_ONE : range == FROM_COLORS ? FROM_COLOR_ONE : ONE;
}

/* What is added to a new sample, in parts of 1 << 20: half of one to round it, and what keeps
 * black and gray where they belong. */
static int
range_start(enum Range range)
{
	const int half = 1 << 19;
	switch (range) {
	case WEBP_BRIGHTNESS:
		return (16 << 20) + half;
	case FROM_BRIGHTNESS:
		return half - 16 * 64 * FROM_LUMA_ONE;
	case WEBP_COLORS:
	case FROM_COLORS:
		return (128 << 20) - 128 * 64 * range_one(range) + half;
	default:
		return half;
	}
}

INLINE void
add_columns(const Plane *p, int pairs, uint8_t *out)
{
	const int16_t *const sums = p->sums;
	const Window *const windows = p->across.windows, *at = windows;
	const Two *weights = p->across.weights;
	const int n = p->w, from = p->from;
	const uint32_t stride = p->stride;
	const enum Range range = p->range;
	int turn = p->turn;
	const vec start = wasm_i32x4_splat(range_start(range));
	/* The lobes of the kernel can leave the range. Without that, flat white
	 * and black areas stay flat. */
	const vec least = range == WEBP_BRIGHTNESS ? SPLAT8(16) : SPLAT8(0), most = range == WEBP_BRIGHTNESS ? SPLAT8((int8_t) 235) : SPLAT8(-1);
	(void) product(0, pairs);
	(void) product(0, stride);
	uint32_t place = 0;
	WALKS(at);
	WALKS(weights);
	for (int i = 0; 2 * i < n; i += 4, at += 4, weights += 4 * pairs)
	LOOP(
		writes(i, at, weights, turn, place, whole(out))
		keeps(i >= 0 && i % 4 == 0 && i <= COLUMN_TWOS(n) && turn == entered(turn) && WALKED(at, sizeof(Window) * i))
		keeps(i >= 0 && i <= COLUMN_TWOS(n) && WALKED(weights, sizeof(Two) * PRODUCT(i, pairs)))
		keeps(i >= 0 && i <= COLUMN_TWOS(n) && place == (turn ? PRODUCT(2 * i, stride) : 2 * i))
		lessens(COLUMN_TWOS(n) - i)
	)
	{
		inside(i, 4, COLUMN_TWOS(n), pairs);
		AGAIN(at);
		AGAIN(weights);
#define COLUMNS(k) sum_columns(sums, from, windows, n, at + (k), weights + (k) * pairs, pairs, start)
		const Columns a = COLUMNS(0), b = COLUMNS(1), c = COLUMNS(2), d = COLUMNS(3);
#undef COLUMNS
#define COLUMN_BYTES(a, b) wasm_u8x16_min(wasm_u8x16_max(wasm_u8x16_narrow_i16x8( \
	wasm_i16x8_narrow_i32x4(a.one, a.two), wasm_i16x8_narrow_i32x4(b.one, b.two)), least), most)
		const vec low = COLUMN_BYTES(a, b), high = COLUMN_BYTES(c, d);
#undef COLUMN_BYTES
		/* The compiler would make two loops. */
		IN_ORDER(turn);
		if (turn) {
			inside(2 * i, 8, ROUND_UP(n, 8), stride);
			uint8_t *const first = out + place, *const half = first + 4 * stride;
			wasm_v128_store32_lane(first, low, 0);
			wasm_v128_store32_lane(first + stride, low, 1);
			wasm_v128_store32_lane(first + 2 * stride, low, 2);
			wasm_v128_store32_lane(first + 3 * stride, low, 3);
			wasm_v128_store32_lane(half, high, 0);
			wasm_v128_store32_lane(half + stride, high, 1);
			wasm_v128_store32_lane(half + 2 * stride, high, 2);
			wasm_v128_store32_lane(half + 3 * stride, high, 3);
			place += 8 * stride;
		}
		else {
#define BY_ROWS(v) pick8(v, 0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15)
			const vec left = BY_ROWS(low), right = BY_ROWS(high);
#undef BY_ROWS
			const vec upper = zip_low32(left, right), lower = zip_high32(left, right);
			uint8_t *const first = out + place;
			wasm_v128_store64_lane(first, upper, 0);
			wasm_v128_store64_lane(first + stride, upper, 1);
			wasm_v128_store64_lane(first + 2 * stride, lower, 0);
			wasm_v128_store64_lane(first + 3 * stride, lower, 1);
			place += 8;
		}
	}
}

/* What a function needs which makes four rows from the sums. They become columns if the picture turns. */
#define FROM_SUMS(p, count, out) PROMISE( \
	needs(object(p, sizeof(Plane)) && PLANE_SIZES(p) && !(p)->copy && (count) && TWOS_TABLES((p)->across, COLUMN_TWOS((p)->w)) && \
		STARTS_INSIDE((p)->across.windows, COLUMN_TWOS((p)->w), (p)->from)) \
	needs(object((p)->sums, SUMS_BYTES(p))) \
	needs((p)->turn ? FOUR_COLUMNS(out, (p)->stride, (p)->w) : FOUR_ROWS(out, (p)->stride, (p)->w)) \
	writes(whole(out)) \
)

/* Photos usually become smaller by up to 1.2, 1.5, 2 or 3, and then need 5, 6, 8 or 11
 * pairs. With the short kernel, 4 and 7 are for up to 1.5 and 3. A loop with a constant number is faster than the one for any. */
#define COLUMNS_WITH(count) STEP void \
add_columns_##count(const Plane *p, uint8_t *out) \
FROM_SUMS(p, p->across.pairs == count, out) \
{ \
	add_columns(p, count, out); \
}
COLUMNS_WITH(4)
COLUMNS_WITH(5)
COLUMNS_WITH(6)
COLUMNS_WITH(7)
COLUMNS_WITH(8)
COLUMNS_WITH(11)

STEP void
add_any_columns(const Plane *p, uint8_t *out)
FROM_SUMS(p, 1, out)
{
	add_columns(p, p->across.pairs, out);
}

/* Only change the range to that of WebP files. */
STEP void
convert_row(const uint8_t *row, uint8_t *out, int n, int color)
PROMISE(
	needs(n >= 1 && n <= MOST_SAMPLES && object(row, ROUND_UP(n, 8)) && object(out, ROUND_UP(n, 8)))
	writes(whole(out))
)
{
	const vec factor = color ? SPLAT16(2 * COLOR_ONE) : SPLAT16(2 * LUMA_ONE);
	const vec start = color ? SPLAT16(128 * 128 - COLOR_ONE + 64) : SPLAT16(16 * 128 + 64);
	WALKS(row);
	WALKS(out);
	for (int x = 0; x < n; x += 8, row += 8, out += 8)
	LOOP(
		writes(x, row, out, whole(out))
		keeps(x >= 0 && x % 8 == 0 && x <= ROUND_UP(n, 8) && WALKED(row, x) && WALKED(out, x))
		lessens(ROUND_UP(n, 8) - x)
	)
	{
		AGAIN(row);
		AGAIN(out);
		const vec v = wasm_i16x8_shl(wasm_u16x8_load8x8(row), 7);
		const vec sum = wasm_u16x8_shr(wasm_i16x8_add(times(v, factor), start), 7);
		wasm_v128_store64_lane(out, wasm_u8x16_narrow_i16x8(sum, sum), 0);
	}
}

#ifdef CBMC
#include "proofs/memory/strip-place.h"

/* The row of the destination can be in the eight rows about to be
 * written, or strictly outside them. Only the first eight bytes of
 * each row belong to this group. The last row needs no padding. */
anything(turn_x);
/* n is a multiple of eight. Each case watches one byte of any
 * eight-byte group, including the last one in the plane. */
#ifdef TURN_COLUMN
#define TURN_WATCH(n) (((unsigned) turn_x < (unsigned) (n) ? turn_x & ~7 : 0) + TURN_COLUMN)
#else
#define TURN_WATCH(n) ((unsigned) turn_x < (unsigned) (n) ? turn_x : 0)
#endif
anything(turn_y);
#define TURNED_UNTIL(stop) (out_began[where] == (watch < (stop) && lane < 8 ? source : prior))

static void
turn_distance(int watch, int start, int n, int stride)
PROMISE(
	needs(n >= 8 && n <= MOST_SAMPLES && stride >= 8 && stride <= 1 << 14)
	needs(watch >= 0 && watch < n && start >= 0 && start <= n - 8)
	writes()
	gives(watch >= start || PRODUCT(watch, stride) + stride <= PRODUCT(start, stride))
	gives(watch < start + 8 || PRODUCT(watch, stride) >= PRODUCT(start, stride) + 8 * stride)
	gives(watch < start || watch >= start + 8 || PRODUCT(watch, stride) == PRODUCT(start, stride) + (watch - start) * stride)
)
{
	if (watch < start) {
		lines_apart(watch, start, stride);
	} else if (watch >= start + 8) {
		inside(start, 8, n, stride);
		lines_apart(start + 8, watch, stride);
		(void) product(start + 8, stride);
	} else {
		inside(start, watch - start, n, stride);
		is_offset(watch - start, stride, (watch - start) * stride);
	}
}

/* A check for one byte of the real eight-byte load and store. The
 * addresses of the group and of the byte can differ on every call. */
#define TURN_OFFSET(start, p, watch) ((watch) - moved(p, start))
#define TURN_IN(start, p, watch) ((uint64_t) TURN_OFFSET(start, p, watch) < 8)
#define TURN_ACCESS(start, room, p, watch) \
	needs((room) >= 8 && (room) <= 1 << 27 && object(start, room) && (watch) >= 0 && (watch) < (room)) \
	needs(within(start, p, (start) + (room) - 8))

/* Proof: values */
static vec
turn_get(const uint8_t *start, int room, const uint8_t *p, int watch)
PROMISE(
	TURN_ACCESS(start, room, p, watch)
	writes()
	gives(!TURN_IN(start, p, watch) || returned.b[TURN_OFFSET(start, p, watch)] == start[watch])
)
{
	(void) start, (void) room, (void) watch;
	return wasm_v128_load64_zero(p);
}

/* Proof: values */
static void
turn_put(uint8_t *start, int room, uint8_t *p, vec v, int high, int watch)
PROMISE(
	TURN_ACCESS(start, room, p, watch)
	needs(high == 0 || high == 1)
	writes(bytes(p, 8))
	gives(start[watch] == (TURN_IN(start, p, watch) ? v.b[8 * high + TURN_OFFSET(start, p, watch)] : before(start[watch])))
)
{
	(void) start, (void) room, (void) watch;
	wasm_v128_store64_lane(p, v, high);
}
#define wasm_v128_load64_zero(p) turn_get(lines_began, 8 * n, p, (lane < 8 ? lane : 0) * n + watch)
#define wasm_v128_store64_lane(p, v, high) turn_put(out_began, PRODUCT(n, stride) - stride + 8, p, v, high, where)

/* This byte goes through each of the three shuffles. Only its
 * position is needed. The inputs are arbitrary vectors. */
/* Proof: values */
static vec
turn_zip(vec a, vec b, int high, int slot)
PROMISE(
	needs((high == 0 || high == 1) && slot >= 0 && slot < 16)
	writes()
	gives(returned.b[slot] == (slot & 1 ? b.b[8 * high + slot / 2] : a.b[8 * high + slot / 2]))
)
{
	(void) slot;
	return high ? zip_high8(a, b) : zip_low8(a, b);
}
#undef zip_low8
#undef zip_high8
#define zip_low8(a, b) turn_zip(a, b, 0, slot)
#define zip_high8(a, b) turn_zip(a, b, 1, slot)
#endif

/* Eight rows of n samples become columns of out, where n is a multiple of
 * eight. Proof: values; separate; cases TURN_COLUMN:8; no-tables; parts 3; batch 10 */
STEP void
turn_rows(const uint8_t *lines, uint8_t *out, int stride, int n)
PROMISE(
	needs(n >= 8 && n <= MOST_SAMPLES && n % 8 == 0 && stride >= 8 && stride <= 1 << 14 && object(lines, 8 * n))
	needs(PRODUCT(n, stride) <= 1 << 27 && object(out, PRODUCT(n, stride) - stride + 8))
	writes(whole(out))
)
{
	int left = n;
	(void) product(0, stride);
	WALKS(lines);
	WALKS(out);
	only_proof(
		const int watch = TURN_WATCH(n);
		const int lane = (unsigned) turn_y < (unsigned) (watch == n - 1 ? 8 : stride) ? turn_y : 0;
		if (watch < n - 1)
			inside(watch, 2, n, stride);
		const uint32_t where = line_start(watch, n, stride) + lane;
		const uint8_t prior = out[where], source = lane < 8 ? lines[lane * n + watch] : 0;
	)
	for (;;)
	LOOP(
		writes(left, lines, out, whole(out))
		keeps(left >= 8 && left % 8 == 0 && left <= n && WALKED(lines, n - left) && WALKED(out, PRODUCT(n - left, stride)))
		keeps(TURNED_UNTIL(n - left))
		lessens(left)
	)
	{
		inside(n - left, 8, n, stride);
		only_proof(turn_distance(watch, n - left, n, stride);)
		AGAIN(lines);
		AGAIN(out);
#define LINE(i) wasm_v128_load64_zero(lines + (i) * n)
		const vec r0 = LINE(0), r1 = LINE(1), r2 = LINE(2), r3 = LINE(3), r4 = LINE(4), r5 = LINE(5), r6 = LINE(6), r7 = LINE(7);
		/* Each shuffle moves one more bit of the row number into the byte position. */
		only_proof(int slot = 2 * (watch & 7) + ((lane >> 2) & 1);)
		const vec a0 = zip_low8(r0, r4), a1 = zip_low8(r1, r5), a2 = zip_low8(r2, r6), a3 = zip_low8(r3, r7);
		only_proof(slot = 4 * (watch & 3) + ((lane >> 1) & 3);)
		const vec b0 = zip_low8(a0, a2), b1 = zip_low8(a1, a3), b2 = zip_high8(a0, a2), b3 = zip_high8(a1, a3);
		only_proof(slot = 8 * (watch & 1) + (lane & 7);)
		const vec c0 = zip_low8(b0, b1), c1 = zip_high8(b0, b1), c2 = zip_low8(b2, b3), c3 = zip_high8(b2, b3);
#undef LINE
		uint8_t *const half = out + 4 * stride;
		wasm_v128_store64_lane(out, c0, 0);
		wasm_v128_store64_lane(out + stride, c0, 1);
		wasm_v128_store64_lane(out + 2 * stride, c1, 0);
		wasm_v128_store64_lane(out + 3 * stride, c1, 1);
		wasm_v128_store64_lane(half, c2, 0);
		wasm_v128_store64_lane(half + stride, c2, 1);
		wasm_v128_store64_lane(half + 2 * stride, c3, 0);
		wasm_v128_store64_lane(half + 3 * stride, c3, 1);
		if (!(left -= 8))
			break;
		lines += 8;
		out = half + 4 * stride;
	}
	only_proof(__CPROVER_assert(TURNED_UNTIL(n), "all eight rows become columns and the other bytes stay untouched");)
}

#ifdef CBMC
#undef zip_low8
#undef zip_high8
#undef wasm_v128_load64_zero
#undef wasm_v128_store64_lane
#endif

/* ---- Planes ---- */

/* With half the size, a new sample is for two pixels. If their number is odd, the
 * last one has a half behind the picture. Opposite to the source, that is the
 * first. */
static Lanczos
side_axis(Side s, int half, int flip, int one)
{
	return lanczos_axis(s.from, NEW_SAMPLES(s, half), (1 + half) * s.before * s.samples, s.per * s.after,
		half && flip && s.after & 1 ? .5 : 0, one);
}

/* How many new samples belong together: two which are next to each other in the
 * result, from an even one on. If they come in the opposite order, the first
 * one can be alone. */
static inline int
side_by_side(int i, int n, int flip)
{
	return i + 1 < n && !(flip && n - i & 1) ? 2 : 1;
}

/* Put the weights of a new sample into a table for two, where these begin
 * with sample `first` of theirs. */
static void
place_weights(const Pair *from, int pairs, int first, int which, Two *out, int room)
PROMISE(
	needs(pairs >= 1 && pairs <= MOST_PAIRS && room >= 1 && room <= MOST_PAIRS && first >= 0 && first < 2 * room && (which & ~1) == 0)
	needs(object(from, sizeof(Pair) * pairs) && object(out, sizeof(Two) * room))
	writes(whole(out))
)
{
	const int odd = first & 1;
	uint32_t before = 0;
	int k = 0;
	for (first /= 2; k < pairs && first + k < room; k++)
	LOOP(writes(k, before, whole(out)) keeps(k >= 0 && k <= pairs && first + k <= room) lessens(pairs - k))
	{
		uint32_t both;
		memcpy(&both, from[k].weight, sizeof(both));
		/* From an odd one on, each pair is for two of the table. */
		const uint32_t moved = before | both << 16;
		memcpy(out[first + k].weight[which], odd ? &moved : &both, sizeof(both));
		before = both >> 16;
	}
	if (odd && first + k < room)
		memcpy(out[first + k].weight[which], &before, sizeof(before));
}

/* The source samples for new sample i, and for the next one if there are two. None is in front of `first`. */
static Window
window_of(const Lanczos *a, int i, int count, int pairs, int first)
PROMISE(
	needs(object(a, sizeof(*a)) && AXIS(*a) && i >= 0 && count >= 1 && count <= 2 && i <= a->to - count && pairs >= 1 && pairs <= MOST_PAIRS)
	needs(first >= 0 && first < a->from)
	writes()
	gives(returned.start >= first && returned.start < returned.end && returned.end <= a->from)
)
{
	const Window one = next_window(a, i, pairs, first), two = count == 2 ? next_window(a, i + 1, pairs, one.start) : one;
	const int start = one.start < a->from ? one.start : a->from - 1, end = two.end > one.end ? two.end : one.end;
	return (Window) { start, between(start + 1, end, a->from) };
}

/* Make a table for two new samples at a time, with so many windows. All of them
 * start with an even source sample if `even` is 1. */
static int
make_twos(Twos *t, const Lanczos *a, int all, int flip, int even)
PROMISE(
	needs(object(t, sizeof(*t)) && object(a, sizeof(*a)) && AXIS(*a) && NO_TWOS(*t) && (even & ~1) == 0)
	needs(all >= ROW_TWOS(a->to) && all <= COLUMN_TWOS(a->to))
	writes(t->pairs, t->single, pointer(t->windows), pointer(t->weights), heap)
	gives(returned ? TWOS_TABLES(*t, all) && STARTS_INSIDE(t->windows, all, a->from) : OWNED(t->windows) && OWNED(t->weights))
	gives(!returned || (heap_grew(TWOS_BYTES(*t, all)) && heap_peak(TWOS_BYTES(*t, all) + ALONE_BYTES(*t, a->to))))
	gives(!returned || 2 * t->pairs <= a->from + 1)
)
{
	Pair *table;
	const int pairs = t->single = lanczos_table(a, &table), n = a->to;
	if (!table)
		return 0;
	Window *const windows = t->windows = calloc(planned_each(all, sizeof(*windows), PLAN_WINDOWS(all)));
	int most = 1, first = 0;
	if (windows)
		for (int i = 0; i < n;)
		LOOP(
			writes(i, most, first, whole(windows))
			keeps(i >= 0 && i <= n && first >= 0 && first < a->from && most >= 1 && most <= a->from && STARTS_INSIDE(windows, all, a->from))
			lessens(n - i)
		)
		{
			const int count = side_by_side(i, n, flip);
			const Window both = window_of(a, i, count, pairs, first);
			first = both.start;
			const int start = first & ~even, length = both.end - start;
			windows[(flip ? n - 1 - i : i) / 2] = (Window) { start, both.end };
			most = length > most ? length : most;
			i += count;
		}
	/* There are never more than the limit: see Weights in proofs/Claims.lean. Memory relies on this line. */
	const int found = (most + 1) / 2, limit = PLAN_TWOS_EACH(a->whole), room = t->pairs = found < limit ? found : limit;
	grows(all, room, all, limit);
	Two *const weights = t->weights = calloc(planned_each(product(all, room), sizeof(*weights), PLAN_TWOS(all, limit)));
	if (windows && weights)
		for (int i = 0; i < n; i++)
		COUNTS(i, n, whole(weights))
		{
			const int to = flip ? n - 1 - i : i;
			const Pair *const from = table + line_start(i, PADDED(n), pairs);
			/* This is always inside of the window. */
			const uint32_t place = (uint32_t) from->offset - (uint32_t) windows[to / 2].start;
			place_weights(from, pairs, place < 2u * room ? place : 0, to & 1, weights + line_start(to / 2, all, room), room);
		}
	free(table);
	return windows && weights;
}

/* Copy a table with so many windows. */
static int
copy_twos(Twos *t, const Twos *from, int all)
PROMISE(
	needs(object(t, sizeof(*t)) && NO_TWOS(*t) && all >= 1 && all <= MOST_SAMPLES / 2 && object(from, sizeof(*from)) && TWOS_TABLES(*from, all))
	writes(t->pairs, t->single, pointer(t->windows), pointer(t->weights), heap)
	gives(returned ? TWOS_TABLES(*t, all) && t->single == 0 : OWNED(t->windows) && OWNED(t->weights))
	gives(!returned || (t->pairs == from->pairs && (any_entry >= all || t->windows[any_entry].start == from->windows[any_entry].start)))
	gives(!returned || (heap_grew(TWOS_BYTES(*t, all)) && heap_peak(TWOS_BYTES(*t, all))))
)
{
	const uint32_t weights = sizeof(Two) * product(all, from->pairs);
	t->pairs = from->pairs;
	t->single = 0;
	Window *const windows = t->windows = malloc(planned(sizeof(Window) * all, PLAN_WINDOWS(all)));
	t->weights = malloc(planned(weights, PLAN_TWOS(all, from->pairs)));
	if (!windows || !t->weights)
		return 0;
	for (int i = 0; i < all; i++)
	LOOP(
		writes(i, whole(windows))
		keeps(i >= 0 && i <= all && (any_entry >= i || windows[any_entry].start == from->windows[any_entry].start))
		lessens(all - i)
	)
		windows[i] = from->windows[i];
	memcpy(t->weights, from->weights, weights);
	return 1;
}

/* The source rows below the next new ones */
static Window
rows_below(const Plane *p)
{
	if (p->copy)
		return (Window) { p->done, p->done + 1 };
	const int from = p->y.from, first = p->window.start;
	if (p->done == p->h)
		return (Window) { from, from + 1 };
	/* All of these limits hold anyway. This is what makes sure of it. */
	const Window w = p->down.windows[NEXT_ROW(p) / 2];
	const int start = between(first, w.start, from), most = 2 * p->down.pairs;
	return (Window) { start, between(start + 1, w.end < from ? w.end : from, start + most) };
}

static int
same_side(Side a, Side b)
{
	return a.before == b.before && a.after == b.after && a.samples == b.samples && a.per == b.per && a.from == b.from;
}

/* Prepare the weights. Another plane that is reduced in the same way already has them. */
static int
prepare_tables(Plane *p, const Lanczos *across, const Lanczos *down, int mirror, const Plane *like)
{
	const int rows = ROW_TWOS(p->h), columns = COLUMN_TWOS(p->w);
	if (like && !like->copy && like->w == p->w && like->h == p->h && like->from == p->from && like->half == p->half && like->range == p->range && like->lobes == p->lobes &&
		like->mirror == mirror && like->flip == p->flip && same_side(like->x, p->x) && same_side(like->y, p->y))
		return copy_twos(&p->down, &like->down, rows) && copy_twos(&p->across, &like->across, columns);
	return make_twos(&p->down, down, rows, p->flip, 0) && make_twos(&p->across, across, columns, mirror, 1);
}

Plane *
plane_new(Side x, Side y, int orientation, int half, enum Range range, int lobes, const Plane *like, uint8_t *out, int stride)
{
	Plane *const p = calloc(1, planned_constant(sizeof(*p), PLAN_PLANE));
	if (!p)
		return NULL;
	/* Orientations 2, 3, 7 and 8 mirror rows, and 3, 4, 6 and 7 columns. */
	const int mirror = 0x18c >> orientation & 1, flip = 0xd8 >> orientation & 1;
	half = !!half;
	const Lanczos across = with_lobes(side_axis(x, half, mirror, range_one(range)), lobes);
	const Lanczos down = with_lobes(side_axis(y, half, flip, ONE), lobes);
	*p = (Plane) { .x = x, .y = y, .from = x.from, .w = across.to, .h = down.to, .lobes = lobes, .half = half, .mirror = mirror, .flip = flip,
		.turn = orientation >= 5, .range = range, .out = out, .stride = stride };
	p->copy = range < FROM_BRIGHTNESS && !mirror && across.step == 1 && down.step == 1 && !down.first && x.from == p->w && y.from == p->h;
	const int ready = p->copy ? !p->turn || (p->lines = calloc(planned_each(8, ROUND_UP(p->w, 8), PLAN_PLANE_LINES(p->w)))) :
		prepare_tables(p, &across, &down, mirror, like) && (p->sums = calloc(planned_each(SUMS_BYTES(p), 1, PLAN_PLANE_SUMS(p->from))));
	if (!ready) {
		plane_free(p);
		return NULL;
	}
	p->window = rows_below(p);
	only_proof(
		const int w = NEW_SAMPLES(x, half), h = NEW_SAMPLES(y, half);
		__CPROVER_assert(p->mirror == STRIP_MIRROR(orientation) && p->flip == STRIP_FLIP(orientation),
			"the plane mirrors the same axes as a finished strip");
		__CPROVER_assert(p->turn == (orientation >= 5) && PLANE_W(p) == STRIP_WIDTH(w, h, orientation) &&
			PLANE_H(p) == STRIP_HEIGHT(w, h, orientation), "the oriented plane has the displayed dimensions");
		__CPROVER_assert(NEXT_ROW(p) == STRIP_LINE(0, h, orientation), "the first plane row starts at the correct edge");
	)
	return p;
}

void
plane_free(Plane *p)
{
	if (!p)
		return;
	free(p->down.windows);
	free(p->down.weights);
	free(p->across.windows);
	free(p->across.weights);
	free(p->sums);
	free(p->lines);
	free(p);
}

int
plane_window(const Plane *p)
{
	return p->copy ? 1 : 2 * p->down.pairs;
}

int
plane_next(const Plane *p)
{
	return p->window.start;
}

static void
repeat_edges(const Plane *p)
PROMISE(
	needs(object(p, sizeof(Plane)) && PLANE_SIZES(p) && PLANE_OUT(p))
	writes(whole(p->out))
)
{
	const int block = PLANE_BLOCK(p), w = PLANE_W(p), h = PLANE_H(p), all_w = ROUND_UP(w, block), all_h = ROUND_UP(h, block);
	const uint32_t stride = p->stride;
	uint8_t *const out = p->out;
	if (w < all_w)
		for (int y = 0; y < h; y++)
		COUNTS(y, h, whole(out))
		{
			uint8_t *const row = out + line_start(y, all_h, stride);
			memset(row + w, row[w - 1], all_w - w);
		}
	const uint8_t *const last = out + line_start(h - 1, all_h, stride);
	for (int y = h; y < all_h; y++)
	COUNTS(y, all_h, whole(out))
	{
		/* This row is behind the last one. */
		adds_up(h - 1, y - (h - 1), y, stride);
		(void) product(y - (h - 1), stride);
		memcpy(out + line_start(y, all_h, stride), last, all_w);
	}
}

/* Eight lines of a plane that turns, but isn't reduced, become columns. */
static void
turn_lines(const Plane *p, int to)
PROMISE(
	needs(object(p, sizeof(Plane)) && PLANE_SIZES(p) && p->turn && PLANE_LINES(p) && PLANE_OUT(p) && to >= 0 && to < p->h)
	writes(whole(p->out))
)
{
	const int padded = ROUND_UP(p->w, 8);
	(void) lines_start(0, padded, ROUND_UP(PLANE_H(p), PLANE_BLOCK(p)), p->stride);
	turn_rows(p->lines, p->out + (to & ~7), p->stride, padded);
}

/* Without a reduction, each row is a new one. */
static void
copy_row(const Plane *p, const uint8_t *row)
PROMISE(
	needs(object(p, sizeof(Plane)) && PLANE_SIZES(p) && p->copy && PLANE_OUT(p) && p->done >= 0 && p->done < p->h)
	needs((p->turn ? PLANE_LINES(p) : p->lines == NULL) && object(row, p->from + 15))
	writes(whole(p->out); IF_ANY(p->lines))
)
{
	const int to = NEXT_ROW(p);
	uint8_t *const out = p->turn ? p->lines + (to & 7) * ROUND_UP(p->w, 8) : p->out + line_start(to, ROUND_UP(PLANE_H(p), PLANE_BLOCK(p)), p->stride);
	if (p->range == JPEG_RANGE)
		memcpy(out, row, p->w);
	else
		convert_row(row, out, p->w, p->range == WEBP_COLORS);
	if (p->turn && ((to & 7) == (p->flip ? 0 : 7) || p->done == p->h - 1))
		turn_lines(p, to);
}

/* Turn the sums into the four new rows that start with row `first` of the result. */
static void
finish_rows(const Plane *p, int first)
PROMISE(
	needs(object(p, sizeof(Plane)) && PLANE_SIZES(p) && !p->copy && PLANE_OUT(p) && first >= 0 && first < p->h && first % 4 == 0)
	needs(TWOS_TABLES(p->across, COLUMN_TWOS(p->w)) && STARTS_INSIDE(p->across.windows, COLUMN_TWOS(p->w), p->from) && object(p->sums, SUMS_BYTES(p)))
	writes(whole(p->out))
)
{
	const int all_h = ROUND_UP(PLANE_H(p), PLANE_BLOCK(p));
	if (p->turn)
		(void) lines_start(0, ROUND_UP(p->w, 8), all_h, p->stride);
	uint8_t *const out = p->out + (p->turn ? first : lines_start(first, 4, all_h, p->stride));
	switch (p->across.pairs) {
#define CASE(count) case count: add_columns_##count(p, out); break
	CASE(4);
	CASE(5);
	CASE(6);
	CASE(7);
	CASE(8);
	CASE(11);
#undef CASE
	default: add_any_columns(p, out);
	}
}

/* Make the next one or two new rows from the first row of their window on, and
 * return how many. */
static int
new_plane_rows(const Plane *p, const uint8_t *rows, size_t stride, int pairs)
PROMISE(
	needs(object(p, sizeof(Plane)) && PLANE_SIZES(p) && !p->copy && PLANE_BUFFERS(p) && PLANE_OUT(p) && p->done >= 0 && p->done < p->h)
	needs(pairs >= 1 && pairs <= p->down.pairs && stride >= p->from + 15 && stride <= 1 << 16)
	needs(PRODUCT(2 * pairs, stride) <= 1 << 30 && object(rows, PRODUCT(2 * pairs, stride)))
	writes(whole(p->out), whole(p->sums))
	gives(returned >= 1 && returned <= p->h - p->done)
)
{
	/* The rows of the result next to each other that this makes: the lower one, or both */
	const int to = NEXT_ROW(p), count = side_by_side(p->done, p->h, p->flip), last = p->flip ? to - count + 1 : to + count - 1;
	sum_rows(rows, stride, p->down.weights + line_start(to / 2, ROW_TWOS(p->h), p->down.pairs), pairs, p->sums + 2 * (to & 2), p->from);
	if (last % 4 == (p->flip ? 0 : 3) || p->done + count == p->h)
		finish_rows(p, to & ~3);
	return count;
}

void
plane_rows(Plane *p, const uint8_t *rows, size_t stride, int first, int end)
{
	if (p->window.end > end)
		return;
	const int count = end - first + 1;
	while (p->window.end <= end)
	LOOP(
		writes(p->done, p->window, whole(p->out); IF_ANY(p->sums); IF_ANY(p->lines))
		keeps(PLANE_STATE(p) && p->window.start >= first)
		lessens(p->h - p->done)
	)
	{
		const int pairs = (p->window.end - p->window.start + 1) / 2;
		const uint8_t *const from = rows + lines_start(p->window.start - first, 2 * pairs, count, stride);
		if (p->copy) {
			(void) product(2, stride);
			copy_row(p, from);
			p->done++;
		}
		else
			p->done += new_plane_rows(p, from, stride, pairs);
		p->window = rows_below(p);
	}
	if (p->done == p->h)
		repeat_edges(p);
}
