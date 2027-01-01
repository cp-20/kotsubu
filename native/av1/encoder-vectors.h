/* Frames of an animation in which parts move on their own
 *
 * A block can tell which place of the last frame it comes from. Decoders make a list of likely vectors from the blocks around it,
 * section 7.10.2 of the specification. It has one of these, or a new one, which is a difference from one of them. */
#pragma once
#include "encoder-later.h"

/* Tests can choose other vectors, also where none was found. */
#ifndef VECTOR
#define VECTOR(found, square, number) (found)
#define IS_FOUND(any) (any)
#endif

enum {
	/* In the list of likely vectors, those of blocks next to a block have at least this weight. */
	NEXT_TO_IT = 640,
	MOST_LIKELY = 8,
	/* How far a vector goes along each axis, in pixels: only one row of superblocks waits, and filters need some pixels around. */
	MOST_VECTOR = SIDE - 8,
	/* Steps of the search in eighths of a pixel */
	PIXEL = 8, QUARTER = 2,
	MOST_OTHERS_AROUND = 7,      /* vectors that the quarters of a square can have */
};

INLINE int
is_equal(Vector a, Vector b)
{
	return a.x == b.x && a.y == b.y;
}

/* ---- In the file ---- */

typedef struct {
	Vector list[MOST_LIKELY];
	int weights[MOST_LIKELY], count;
	int near_new, near_any;      /* contexts: how close blocks are that have a new vector, or any one */
} Likely;

/* The blocks of a picture that are already coded. The sizes are in units of 4 pixels, but each entry has 2 x 2 of them. */
typedef struct {
	const Track *tracks;
	int width, height;
} Field;

INLINE int
is_in_field(const Field *f, int x, int y)
{
	return x >= 0 && x < f->width && y >= 0 && y < f->height;
}

INLINE const Track *
track_at(const Field *f, int x, int y)
{
	return f->tracks + (y >> 1) * (f->width >> 1) + (x >> 1);
}

INLINE int
place_in_list(const Likely *c, Vector v)
{
	int i = 0;
	while (i < c->count && !is_equal(c->list[i], v))
		i++;
	return i;
}

STEP void
add_likely(Likely *c, Vector v, int weight)
{
	const int i = place_in_list(c, v);
	if (i == MOST_LIKELY)
		return;
	if (i == c->count) {
		c->list[i] = v;
		c->weights[i] = 0;
		c->count++;
	}
	c->weights[i] += weight;
}

/* What a row or column has: a block that comes from the last frame, and also one with a new vector */
enum { FOUND = 1, FOUND_NEW = 2 };

STEP int
add_track(Likely *c, const Track *t, int weight)
{
	if (t->from != FROM_LAST)
		return 0;
	add_likely(c, t->vector, weight);
	return t->is_new ? FOUND | FOUND_NEW : FOUND;
}

/* A row above a block with n units on each side, or a column before it: `away` is 1, 3 or 5 units. */
STEP int
scan_side(const Field *f, Likely *c, int x, int y, int n, int down, int away)
{
	const int end = at_most(at_most(n, down ? f->height - y : f->width - x), 16), least = n >= 16 ? 4 : away > 1 ? 2 : 1;
	int found = 0;
	if (down)
		x -= away, y += away > 1;
	else
		y -= away, x += away > 1;
	for (int i = 0; i < end && is_in_field(f, down ? x : x + i, down ? y + i : y);) {
		const Track *const t = track_at(f, down ? x : x + i, down ? y + i : y);
		const int size = at_most(n, 1 << (t->log - 2)), units = size < least ? least : size;
		found |= add_track(c, t, 2 * units);
		i += units;
	}
	return found;
}

/* The largest weights come first, and equal ones stay in their order. */
STEP void
sort_likely(Likely *c, int first, int end)
{
	for (int i = first + 1; i < end; i++) {
		for (int j = i; j > first && c->weights[j - 1] < c->weights[j]; j--) {
			const Vector v = c->list[j];
			const int weight = c->weights[j];
			c->list[j] = c->list[j - 1];
			c->weights[j] = c->weights[j - 1];
			c->list[j - 1] = v;
			c->weights[j - 1] = weight;
		}
	}
}

/* If the list is too short, vectors to other frames also count. */
STEP void
add_others(const Field *f, Likely *c, int x, int y, int n)
{
	const int most = at_most(at_most(n, at_most(f->width - x, f->height - y)), 16);
	for (int down = 0; down < 2; down++) {
		for (int i = 0; i < most && c->count < 2 && is_in_field(f, down ? x - 1 : x + i, down ? y + i : y - 1);) {
			const Track *const t = track_at(f, down ? x - 1 : x + i, down ? y + i : y - 1);
			if (t->from != FROM_ITSELF && place_in_list(c, t->vector) == c->count)
				add_likely(c, t->vector, 2);
			i += 1 << (t->log - 2);
		}
	}
}

/* The likely vectors of a block at x, y with n units on each side */
STEP void
find_likely(const Field *f, Likely *c, int x, int y, int n)
{
	*c = (Likely) { 0 };
	int above = scan_side(f, c, x, y, n, 0, 1), left = scan_side(f, c, x, y, n, 1, 1);
	/* The next block above can be one that comes later. */
	if (is_in_field(f, x + n, y - 1))
		above |= add_track(c, track_at(f, x + n, y - 1), 4);
	const int near = (above & FOUND) + (left & FOUND), new = (above | left) / FOUND_NEW, count = c->count;
	for (int i = 0; i < count; i++)
		c->weights[i] += NEXT_TO_IT;
	if (is_in_field(f, x - 1, y - 1))
		above |= add_track(c, track_at(f, x - 1, y - 1), 4);
	for (int away = 3; away <= 5; away += 2) {
		above |= scan_side(f, c, x, y, n, 0, away);
		left |= scan_side(f, c, x, y, n, 1, away);
	}
	const int all = (above & FOUND) + (left & FOUND);
	sort_likely(c, 0, count);
	sort_likely(c, count, c->count);
	add_others(f, c, x, y, n);
	/* Not too far outside of the picture */
	for (int i = 0; i < c->count; i++) {
		Vector *const v = c->list + i;
		const int least_x = -32 * (x + n) - 128, least_y = -32 * (y + n) - 128;
		v->x = at_most(v->x < least_x ? least_x : v->x, 32 * (f->width - x) + 128);
		v->y = at_most(v->y < least_y ? least_y : v->y, 32 * (f->height - y) + 128);
	}
	c->near_new = !near ? all > 0 : near == 1 ? 3 - new : 5 - new;
	c->near_any = !near ? all : near == 1 ? 2 + all : 5;
}

/* About how many bits the difference of a vector takes along one axis */
INLINE int
bits_of_distance(int d)
{
	return abs(d) < PIXEL ? 0 : 2 + 2 * (32 - __builtin_clz(abs(d) / PIXEL));
}

/* One axis of the difference, section 5.11.32: down (0) or across (1). Frames that only have whole pixels leave out the parts of one. */
STEP uint32_t *
put_distance(uint32_t *to, int axis, int d, int parts)
{
	/* The first class has the distances of 1 and 2 pixels, and each other one twice as many as the one before. */
	const int size = abs(d) - 1, whole = size / PIXEL, class = whole < 2 ? 0 : 31 - __builtin_clz(whole);
	to = put(to, AT_DISTANCE_SIGN + axis, d < 0, 2);
	to = put(to, AT_DISTANCE + 2 * axis, class, 11);
	if (!class)
		to = put(to, AT_DISTANCE_FIRST + axis, whole, 2);
	for (int i = 0; i < class; i++)
		to = put(to, AT_DISTANCE_BIT + 10 * axis + i, whole >> i & 1, 2);
	return !parts ? to : put(to, class ? AT_DISTANCE_PART + axis : AT_DISTANCE_PART_FIRST + 2 * axis + whole, size / QUARTER % 4, 4);
}

/* The vector of a block at x, y with a side of 2^log. `is_new` becomes whether it isn't one of the likely ones. Sections 5.11.23 to 26 */
STEP uint32_t *
put_vector(uint32_t *to, const Field *f, Vector v, int x, int y, int log, int parts, uint8_t *is_new)
{
	Likely c;
	find_likely(f, &c, x / 4, y / 4, 1 << (log - 2));
	int place = place_in_list(&c, v);
	const int new = *is_new = place >= at_most(c.count, 4);
	to = put(to, AT_NEW + c.near_new, !new, 2);
	if (!new) {
		to = put(to, AT_STILL, 1, 2);
		to = put(to, AT_NEAR + c.near_any, place > 0, 2);
		if (!place)
			return to;
	}
	else {
		/* The one of the first three that is closest. It's zero if there is none. */
		int least = INT32_MAX;
		place = 0;
		for (int i = 0; i < 3 && i < c.count; i++) {
			const int bits = i + bits_of_distance(v.x - c.list[i].x) + bits_of_distance(v.y - c.list[i].y);
			if (bits < least) {
				least = bits;
				place = i;
			}
		}
	}
	for (int i = !new; i < 2 + !new && i + 1 < c.count; i++) {
		to = put(to, AT_FURTHER + (c.weights[i] < NEXT_TO_IT ? 2 : c.weights[i + 1] < NEXT_TO_IT), i < place, 2);
		if (i == place)
			break;
	}
	if (!new)
		return to;
	const int across = v.x - c.list[place].x, down = v.y - c.list[place].y;
	to = put(to, AT_AXES, 2 * !!down + !!across, 4);
	if (down)
		to = put_distance(to, 0, down, parts);
	return across ? put_distance(to, 1, across, parts) : to;
}

/* ---- Pixels ---- */

/* A place between two pixels in quarters of the way: where the nearer and the other one are, and all bits if it's in the middle */
typedef struct {
	ptrdiff_t near, far;
	vec middle;
} Between;

INLINE Between
between(int quarters, ptrdiff_t next)
{
	return (Between) { quarters == 3 ? next : 0, quarters == 1 || quarters == 2 ? next : 0, wasm_i8x16_splat(-(quarters == 2)) };
}

INLINE vec
load_side(const uint8_t *at, int side)
{
	return side == 16 ? wasm_v128_load(at) : wasm_v128_load64_zero(at);
}

/* About the pixels that decoders have there */
INLINE vec
mix(vec near, vec far, const Between *b)
{
	const vec mean = wasm_u8x16_avgr(near, far);
	return wasm_u8x16_avgr(mean, wasm_v128_bitselect(mean, near, b->middle));
}

INLINE vec
load_mixed(const uint8_t *at, const Between *b, int side)
{
	return b ? mix(load_side(at + b->near, side), load_side(at + b->far, side), b) : load_side(at, side);
}

/* How different every second row of a square is */
INLINE int
distance_of_rows(const uint8_t *now, const uint8_t *there, size_t stride, const Between *first, const Between *second, int side)
{
	vec sum = wasm_i16x8_const_splat(0);
	for (int y = 0; y < side; y += 2) {
		const uint8_t *const at = there + y * stride;
		const vec x = load_side(now + y * PITCH, side);
		const vec z = second ? mix(load_mixed(at + second->near, first, side), load_mixed(at + second->far, first, side), second) : load_mixed(at, first, side);
		sum = wasm_i16x8_add(sum, wasm_u16x8_extadd_pairwise_u8x16(wasm_v128_or(wasm_u8x16_sub_sat(x, z), wasm_u8x16_sub_sat(z, x))));
	}
	return total(wasm_u32x4_extadd_pairwise_u16x8(sum));
}

/* How different a square of a superblock is from the end of a vector in the last frame. `there` is its own place, and a square has
 * 16 x 16 pixels, or 8 x 8. If the first half of the rows is so bad that `most` is out of reach, the result is LOST. */
enum { LOST = INT32_MAX / 8 };

INLINE int
distance_between(const uint8_t *now, const uint8_t *there, size_t stride, const Between *first, const Between *second, int most, int side)
{
	const int half = distance_of_rows(now, there, stride, first, second, side);
	return half > most / 3 * 2 ? LOST : half + distance_of_rows(now + PITCH, there + stride, stride, first, second, side);
}

INLINE int
distance_of_square(const uint8_t *now, const uint8_t *there, size_t stride, Vector v, int most, int side)
{
	const Between across = between(v.x / QUARTER & 3, 1), down = between(v.y / QUARTER & 3, stride);
	there += (v.y >> 3) * (ptrdiff_t) stride + (v.x >> 3);
	if (!((v.x | v.y) % PIXEL))
		return distance_between(now, there, stride, NULL, NULL, most, side);
	if (v.x % PIXEL && v.y % PIXEL)
		return distance_between(now, there, stride, &across, &down, most, side);
	return distance_between(now, there, stride, v.x % PIXEL ? &across : &down, NULL, most, side);
}

STEP int
distance_of_16(const uint8_t *now, const uint8_t *there, size_t stride, Vector v, int most)
{
	return distance_of_square(now, there, stride, v, most, 16);
}

STEP int
distance_of_8(const uint8_t *now, const uint8_t *there, size_t stride, Vector v, int most)
{
	return distance_of_square(now, there, stride, v, most, 8);
}

/* A square of a plane from a place that is `across` and `down` eighths of a pixel behind x, y. Blocks with sides of 4 pixels have
 * another filter: theirs goes to `small`, unless it's NULL. */
STEP void
load_moving(uint8_t *small, uint8_t *large, const uint8_t *plane, size_t stride, int width, int height, int x, int y, int across, int down, int side)
{
	if (!across && !down) {
		const int inside = x >= 0 && y >= 0 && x + side <= width && y + side <= height;
		for (int i = 0; i < 1 + !!small; i++) {
			if (inside)
				copy_square(i ? small : large, PITCH, plane + y * stride + x, stride, side);
			else
				load_square(i ? small : large, plane, stride, width, height, x, y, side);
		}
		return;
	}
	/* The filters begin two pixels before the place, and end three behind it. They load 8 pixels at once. */
	uint8_t around[(16 + 5) * PITCH];
	const uint8_t *from = around;
	if (x >= 2 && y >= 2 && x + side + 7 <= width && y + side + 3 <= height)
		from = plane + (y - 2) * stride + x - 2;
	else {
		load_square(around, plane, stride, width, height, x - 2, y - 2, side + 5);
		stride = PITCH;
	}
	if (side > 4 && !(across && down)) {
		load_between(small, large, from + 2 * stride + 2, stride, across ? 1 : stride, across | down, side);
		return;
	}
	for (int kind = side == 4; kind < 1 + !!small; kind++) {
		const int8_t *const f = filters[kind][across], *const g = filters[kind][down];
		uint8_t *const out = kind ? small : large;
		vec rows[16 + 5][2];
		/* As decoders do, with a part of the bits after the first direction */
		for (int i = 0; i < side + 5; i++) {
			for (int j = 0; j < side; j += 8) {
				vec sum = SPLAT16(2);
#pragma clang loop unroll(full)
				for (int k = 0; k < 6; k++)
					sum = wasm_i16x8_add(sum, wasm_i16x8_mul(load_low16(from + i * stride + j + k), wasm_i16x8_splat(f[k])));
				rows[i][j / 8] = wasm_i16x8_shr(sum, 2);
			}
		}
		for (int i = 0; i < side; i++) {
			for (int j = 0; j < side; j += 8) {
				vec low = wasm_i32x4_const_splat(512), high = low;
#pragma clang loop unroll(full)
				for (int k = 0; k < 6; k += 2) {
					const vec a = rows[i + k][j / 8], b = rows[i + k + 1][j / 8], factors = wasm_i32x4_splat((uint16_t) g[k] | (int32_t) g[k + 1] * 65536);
					low = wasm_i32x4_add(low, wasm_i32x4_dot_i16x8(wasm_i16x8_shuffle(a, b, 0, 8, 1, 9, 2, 10, 3, 11), factors));
					high = wasm_i32x4_add(high, wasm_i32x4_dot_i16x8(wasm_i16x8_shuffle(a, b, 4, 12, 5, 13, 6, 14, 7, 15), factors));
				}
				const vec sum = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(low, 10), wasm_i32x4_shr(high, 10)), bytes = wasm_u8x16_narrow_i16x8(sum, sum);
				/* What is behind a small square can be there already. */
				if (side == 4)
					wasm_v128_store32_lane(out + i * PITCH, bytes, 0);
				else
					store_low(out + i * PITCH + j, bytes);
			}
		}
	}
}

/* ---- The search ---- */

/* A square of 16 x 16 pixels, and the best vector so far: how different the pixels are, and about how many bits it takes. In the
 * cost, `lambda` is what a bit is worth. */
typedef struct {
	const uint8_t *now, *there;
	size_t stride;
	int x, y;                    /* the place in the picture */
	Vector first, last;          /* All from the first to the last one lead to 16 x 16 pixels of the picture, along both axes. */
	float lambda;
	Vector near, best;           /* one of the blocks around, and the best one */
	int least, bits;             /* its cost, and the bits in it */
} Hunt;

INLINE int
is_possible_vector(const Hunt *h, Vector v)
{
	return v.x >= h->first.x && v.x <= h->last.x && v.y >= h->first.y && v.y <= h->last.y;
}

/* How far a square can come from. If it isn't completely in the picture, no vector is possible. */
STEP void
find_limits(Hunt *h, int width, int height)
{
	const int right = width - 16 - h->x, bottom = height - 16 - h->y;
	h->first = (Vector) { -PIXEL * at_most(h->x, MOST_VECTOR), -PIXEL * at_most(h->y, MOST_VECTOR) };
	h->last = (Vector) { PIXEL * at_most(right, MOST_VECTOR), PIXEL * at_most(bottom, MOST_VECTOR) };
	if (right < 0 || bottom < 0)
		h->last.x = h->first.x - 1;
}

INLINE void
try_vector(Hunt *h, Vector v)
{
	if (!moves_by(v) || !is_possible_vector(h, v))
		return;
	const int bits = 2 + bits_of_distance(v.x - h->near.x) + bits_of_distance(v.y - h->near.y), more = (int) (h->lambda * (float) bits);
	const int cost = distance_of_16(h->now, h->there, h->stride, v, h->least - more) + more;
	if (cost < h->least) {
		h->least = cost;
		h->best = v;
		h->bits = bits;
	}
}

/* Go to better places close to the best one, with smaller and smaller steps. */
STEP void
go_down(Hunt *h, int first, int last)
{
	static const Vector ways[4] = { { -1, 0 }, { 1, 0 }, { 0, -1 }, { 0, 1 } };
	int back = -1;               /* the way to where it was before */
	for (int step = first; step >= last;) {
		const Vector center = h->best;
		int way = -1;
		for (int i = 0; i < 4; i++) {
			const int least = h->least;
			if (i != back)
				try_vector(h, (Vector) { center.x + step * ways[i].x, center.y + step * ways[i].y });
			if (h->least < least)
				way = i;
		}
		back = way < 0 ? -1 : way ^ 1;
		if (way < 0)
			step /= 2;
	}
}

/* How many quarters of a pixel the least distance is from a center, if it grows as quickly on both sides: two at most */
INLINE int
quarters_between(int before, int center, int after)
{
	const int most = before > after ? before : after, more = before - after;
	if (most <= center)
		return 0;
	if (abs(more) >= most - center)
		return more > 0 ? 2 : -2;
	return (int) __builtin_rintf(2 * (float) more / (float) (most - center));
}

/* Guess the best vector between pixels from the distances one pixel away, and try it. */
STEP void
try_between(Hunt *h)
{
	const Vector v = h->best;
	const Vector around[4] = { { v.x - PIXEL, v.y }, { v.x + PIXEL, v.y }, { v.x, v.y - PIXEL }, { v.x, v.y + PIXEL } };
	const int center = distance_of_16(h->now, h->there, h->stride, v, LOST);
	int distances[4];
	for (int i = 0; i < 4; i++)
		distances[i] = is_possible_vector(h, around[i]) ? distance_of_16(h->now, h->there, h->stride, around[i], LOST) : center;
	try_vector(h, (Vector) { v.x + QUARTER * quarters_between(distances[0], center, distances[1]), v.y + QUARTER * quarters_between(distances[2], center, distances[3]) });
}

/* Find the vector of a square: from likely ones, and if nothing there is good, from a grid of others. */
STEP void
find_vector(Hunt *h, const Reach *r, const Vector *likely, int count)
{
	for (int k = 0; k < count; k++) {
		int before = 0;
		while (!is_equal(likely[before], likely[k]))
			before++;
		if (before == k)
			try_vector(h, likely[k]);
	}
	go_down(h, 4 * PIXEL, PIXEL);
	if (h->least >= r->for_grid) {
		const int least = h->least;
		for (int down = -MOST_OF_GRID; down <= MOST_OF_GRID; down += STEP_OF_GRID)
			for (int across = -MOST_OF_GRID; across <= MOST_OF_GRID; across += STEP_OF_GRID)
				try_vector(h, (Vector) { PIXEL * across, PIXEL * down });
		if (h->least < least)
			go_down(h, PIXEL * STEP_OF_GRID / 2, PIXEL);
	}
	if (h->least >= r->for_parts)
		try_between(h);
	if (h->least >= r->for_parts)
		go_down(h, QUARTER, QUARTER);
}

/* Use the vector of one square for all four of 32 x 32 pixels if that is nearly as good. */
STEP void
join_squares(Hunt hunts[16], int first)
{
	const int all[4] = { first, first + 1, first + 4, first + 5 };
	int sum = 0, least = INT32_MAX, best = 0;
	for (int k = 0; k < 4; k++)
		sum += hunts[all[k]].least;
	for (int k = 0; k < 4; k++) {
		const Hunt *const one = &hunts[all[k]];
		int cost = moves_by(one->best) ? (int) (one->lambda * (float) one->bits) : LOST;
		for (int i = 0; i < 4 && cost < LOST; i++) {
			const Hunt *const h = &hunts[all[i]];
			cost = is_possible_vector(h, one->best) ? cost + distance_of_16(h->now, h->there, h->stride, one->best, LOST) : LOST;
		}
		if (cost < least) {
			least = cost;
			best = all[k];
		}
	}
	if (least >= LOST || least > sum + (int) (hunts[best].lambda * 8))
		return;
	const Vector v = hunts[best].best;
	const int bits = hunts[best].bits;
	for (int k = 0; k < 4; k++) {
		hunts[all[k]].best = v;
		hunts[all[k]].bits = bits;
	}
}

/* Quarters of a square can have other vectors: those of the squares around it, or none. */
STEP void
split_square(Guides *g, const Hunt *h, const Vector others[MOST_OTHERS_AROUND], int number)
{
	const int own = (int) (h->lambda * BITS_OF_QUARTER);
	int sum = own, all = 0;
	Vector vectors[4] = { { 0 } };
	for (int k = 0; k < 4; k++) {
		const int x = 8 * (k & 1), y = 8 * (k >> 1);
		const uint8_t *const now = h->now + y * PITCH + x, *const there = h->there + y * h->stride + x;
		int least = INT32_MAX;
		/* The first one is that of the whole square. */
		for (int i = 0; i < MOST_OTHERS_AROUND; i++) {
			int before = 0;
			while (!is_equal(others[before], others[i]))
				before++;
			if (before < i || (moves_by(others[i]) && !is_possible_vector(h, others[i])))
				continue;
			const int distance = distance_of_8(now, there, h->stride, others[i], LOST), cost = distance + (i ? own : 0);
			all += i ? 0 : distance;
			if (cost < least) {
				least = cost;
				vectors[k] = others[i];
			}
		}
		sum += least;
	}
	if (sum >= all)
		return;
	for (int k = 0; k < 4; k++) {
		const int i = number + 8 * (k >> 1) + (k & 1);
		g->costs[i] = COST_OF_VECTOR + 8 * (is_equal(vectors[k], g->vectors[i]) ? 1 : 3);
		g->vectors[i] = vectors[k];
	}
}

/* Find where the blocks of a superblock at x, y come from. */
STEP void
find_vectors(Later *l, const Scene *s, const Av1Settings *settings, const Av1Picture *p, int x, int y, int planes, float lambda, uint32_t mask)
{
	const int width = settings->width, height = settings->height;
	Guides *const g = l->guides;
	const int columns = (width + 15) / 16;
	Vector *const known = g->known + y / 16 * columns + x / 16;
	const ptrdiff_t stride = p->stride;
	Hunt hunts[16];
	memset(g->vectors, 0, sizeof(g->vectors));
	for (int i = 0; i < 16; i++) {
		const int left = 16 * (i % 4), top = 16 * (i / 4), across = x + left, down = y + top;
		Hunt *const h = &hunts[i];
		*h = (Hunt) { .now = s->pixels[LUMA] + CORNER + top * PITCH + left, .there = l->planes[LUMA] + down * l->strides[LUMA] + across,
			.stride = l->strides[LUMA], .x = across, .y = down, .lambda = lambda };
		find_limits(h, width, height);
		if (across >= width || down >= height)
			continue;
		Vector *const here = known + i / 4 * columns + i % 4;
		const uint64_t squares = squares_of(left, top, 4);
		const Vector none = { 0, 0 }, before = *here;
		*here = none;
		if (across + 16 > width || down + 16 > height || (l->same & squares) == squares)
			continue;
		h->least = distance_of_16(h->now, h->there, h->stride, none, LOST);
		if (h->least < g->reach->least)
			continue;
		const Vector beside = across ? here[-1] : none, above = down ? here[-columns] : none;
		const Vector likely[] = { beside, above, down && across + 16 < width ? here[1 - columns] : none, before, { 2 * l->shift.x, 2 * l->shift.y } };
		h->near = moves_by(beside) ? beside : above;
		g->searches++;
		find_vector(h, g->reach, likely, sizeof(likely) / sizeof(*likely));
		*here = h->best;
	}
	int found = 0;
	for (int i = 0; i < 16; i++)
		found |= moves_by(hunts[i].best);
	if (!IS_FOUND(found))
		return;
	for (int i = 0; i < 4; i++)
		join_squares(hunts, 8 * (i >> 1) + 2 * (i & 1));
	for (int i = 0; i < 64; i++) {
		const Hunt *const h = &hunts[i / 16 * 4 + i % 8 / 2];
		g->vectors[i] = h->best;
		g->costs[i] = COST_OF_VECTOR + 8 * h->bits;
	}
	for (int i = 0; i < 16; i++) {
		const Hunt *const h = &hunts[i];
		const Vector *const here = known + i / 4 * columns + i % 4;
		if (h->x < width && h->y < height)
			known[i / 4 * columns + i % 4] = h->best;
		if (h->least < g->reach->for_quarters)
			continue;
		const Vector others[MOST_OTHERS_AROUND] = { h->best, { 0, 0 }, h->x ? here[-1] : h->best, h->y ? here[-columns] : h->best, h->x && h->y ? here[-columns - 1] : h->best,
			i % 4 < 3 ? hunts[i + 1].best : h->best, i < 12 ? hunts[i + 4].best : h->best };
		split_square(g, h, others, i / 4 * 16 + i % 4 * 2);
	}
	for (int i = 0; i < 64; i++)
		g->vectors[i] = VECTOR(g->vectors[i], &hunts[i / 16 * 4 + i % 8 / 2], i);
	/* What the last frame has there, and which squares are exactly the same */
	for (int i = 0; i < 64; i++) {
		const int left = 8 * (i % 8), top = i & 56, across = x + left, down = y + top;
		if (across >= width || down >= height)
			continue;
		const Vector v = g->vectors[i];
		if (!moves_by(v))
			continue;
		g->any = 1;
		/* The filter of a block depends on its size, so squares of 16 x 16 are loaded at once. */
		const int whole = has_one_vector(g, left & ~15, top & ~15, 4);
		for (int k = 0; k < planes && !(whole && (left | top) & 8); k++) {
			const int half = k ? s->halved : 0, to = CORNER + (top >> half) * PITCH + (left >> half);
			load_moving(half ? g->pixels[k + 2] + to : NULL, g->pixels[k] + to, l->planes[k], l->strides[k], (width + half) >> half, (height + half) >> half,
				(across >> half) + (v.x >> (3 + half)), (down >> half) + (v.y >> (3 + half)), v.x >> half & 7, v.y >> half & 7, (whole ? 16 : 8) >> half);
		}
		/* Halved colors are only the same after an even number of pixels. */
		if ((v.x | v.y) % (PIXEL << s->halved) == 0)
			g->same |= (find_same(p->rgba + down * stride + 4 * across, p->before + (down + v.y / PIXEL) * stride + 4 * (across + v.x / PIXEL), stride, 8, 8, mask) & 1) << i;
	}
}
