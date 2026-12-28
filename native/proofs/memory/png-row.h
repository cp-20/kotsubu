/* What a row of a PNG file becomes, for the proofs of ../../png-reader.c.
 *
 * Promises can't call functions, so the formulas are macros. The functions have the same ones, and lean.mjs
 * translates them to ../Spec/PngRowFollowed.lean. ../Spec/PngRowSame.lean proves that they are those of the
 * definition. The proofs look at any byte of a row. */
#pragma once

/* ---- Filters ---- */

#define PNG_APART(a, b) ((int) (a) < (int) (b) ? (int) (b) - (int) (a) : (int) (a) - (int) (b))
/* The one of three bytes that is nearest to left + up - corner */
#define PNG_NEAREST(left, up, corner) ( \
	PNG_APART(up, corner) <= PNG_APART(left, corner) && PNG_APART(up, corner) <= PNG_APART((left) + (up), 2 * (corner)) ? (int) (left) : \
	PNG_APART(left, corner) <= PNG_APART((left) + (up), 2 * (corner)) ? (int) (up) : (int) (corner))
/* What a filter has taken away from a byte. Those with a number above 4 are wrong. */
#define PNG_TAKEN(filter, left, up, corner) ((filter) == 0 ? 0 : (filter) == 1 ? (int) (left) : (filter) == 2 ? (int) (up) : \
	(filter) == 3 ? ((int) (left) + (int) (up)) / 2 : PNG_NEAREST(left, up, corner))
/* The byte at this place is right if those that it comes from are. In front of the first pixel, all bytes are 0. */
#define PNG_LEFT(row, step, k) ((k) < (step) ? 0 : (row)[(k) - (step)])
#define PNG_RESTORES(filter, step, raw, above, row, k) ((row)[k] == \
	(uint8_t) ((raw)[k] + PNG_TAKEN(filter, PNG_LEFT(row, step, k), (above)[k], PNG_LEFT(above, step, k))))

/* One lane of a vector. CBMC doesn't know that the bytes and the halves of a vector are the same bits if it is an
 * argument and the place isn't constant. */
#define PNG_H4(v, i, n) ((n) == 0 ? (v).h[i] : (n) == 1 ? (v).h[(i) + 1] : (n) == 2 ? (v).h[(i) + 2] : (v).h[(i) + 3])
#define PNG_H(v, n) ((n) < 4 ? PNG_H4(v, 0, n) : PNG_H4(v, 4, (n) - 4))
#define PNG_B4(v, i, n) ((n) == 0 ? (v).b[i] : (n) == 1 ? (v).b[(i) + 1] : (n) == 2 ? (v).b[(i) + 2] : (v).b[(i) + 3])
#define PNG_B(v, n) ((n) < 4 ? PNG_B4(v, 0, n) : (n) < 8 ? PNG_B4(v, 4, (n) - 4) : (n) < 12 ? PNG_B4(v, 8, (n) - 8) : PNG_B4(v, 12, (n) - 12))

/* A proof about a loop is much smaller with numbers than with places in memory: the byte that it looks at, and those
 * that this one comes from. The loop notes the two that it makes. */
typedef struct {
	int k, step;
	uint8_t raw, up, corner, left, made;
	_Bool full;                    /* the alpha of a pixel that has none in the file: always 255 */
} PngWatch;
#define PNG_WATCH(place, last, step_, raw_, above_) ({ \
	const int k_ = (place); \
	const _Bool in_ = k_ >= 0 && k_ < (last); \
	(PngWatch) { .k = in_ ? k_ : -1, .step = (step_), .raw = in_ ? (raw_)[k_] : 0, .up = in_ ? (above_)[k_] : 0, \
		.corner = in_ && k_ >= (step_) ? (above_)[k_ - (step_)] : 0, .left = 0, .made = 0, .full = 0 }; \
})
/* The same for a row of RGB or RGBA, which becomes BGRA. There, k is png_component, and rows have to stand apart, or
 * the new one replaces the one above. The kernels need the lanes from describe_rows(). Otherwise nothing is promised. */
#define PNG_SOURCE(step, k) (((step) == 3 ? 3 * ((k) / 4) : 4 * ((k) / 4)) + ((k) % 4 == 3 ? 3 : 2 - (k) % 4))
#define PNG_LANES(r) (PNG_READY_LANE(r, PNG_COLUMN) && PNG_READY_LANE(r, 4 + PNG_COLUMN) && PNG_READY_LANE(r, 8 + PNG_COLUMN) && PNG_READY_LANE(r, 12 + PNG_COLUMN))
#define PNG_PLACE_OF(p) ((uint32_t) __CPROVER_POINTER_OFFSET(p))
#define PNG_STAND_APART(r, p, q) (!together(p, q) || PNG_PLACE_OF(p) + 4u * (r)->w <= PNG_PLACE_OF(q) || PNG_PLACE_OF(q) + 4u * (r)->w + SLACK <= PNG_PLACE_OF(p))
#define PNG_OVER(r, above, out) ((above) == (out) || PNG_STAND_APART(r, above, out))
#define PNG_WATCH_PIXEL(r, when, raw_, above_) ({ \
	const int k_ = png_component; \
	const _Bool in_ = k_ >= 0 && k_ < 4 * (r)->w && (when) && PNG_LANES(r), full_ = (r)->step == 3 && k_ % 4 == 3; \
	(PngWatch) { .k = in_ ? k_ : -1, .step = 4, .raw = in_ && !full_ ? (raw_)[PNG_SOURCE((r)->step, k_)] : 0, .up = in_ ? (above_)[k_] : 0, \
		.corner = in_ && k_ >= 4 ? (above_)[k_ - 4] : 0, .left = 0, .made = 0, .full = full_ }; \
})
/* The same for a function that a loop calls: this is still such a watch. */
#define PNG_LOOKS_AT(r, seen, raw_) ((seen).step == 4 && ((seen).k == -1 || ((seen).k == png_component && (seen).k >= 0 && (seen).k < 4 * (r)->w && PNG_LANES(r) && \
	(seen).full == ((r)->step == 3 && (seen).k % 4 == 3) && ((seen).full || (seen).raw == (raw_)[PNG_SOURCE((r)->step, (seen).k)]))))
/* The byte that a promise is about: from the file, and from the row above as it was before */
#define PNG_RESTORES_PIXEL(filter, step_, raw_, up, corner, row, k) ((row)[k] == ((step_) == 3 && (k) % 4 == 3 ? 255 : \
	(uint8_t) ((raw_)[PNG_SOURCE(step_, k)] + PNG_TAKEN(filter, PNG_LEFT(row, 4, k), up, (k) < 4 ? 0 : (corner)))))
#define PNG_BEHIND(k) ((k) < 4 ? 0 : (k) - 4)
/* What a loop has in its vectors for the pixel at byte x, and that the row above is still there from x on */
#define PNG_HAS_PIXEL(w, x, left_, corner_) (PNG_IS_BYTE(PNG_LOW(left_)) && PNG_IS_BYTE(PNG_LOW(corner_)) && ((w).full || (w).k < (x) || (w).k >= (x) + 4 || \
	(PNG_LOW(left_) == (w).left && PNG_LOW(corner_) == (w).corner)))
#define PNG_STILL_ABOVE(w, above_, x) (((w).k < (x) || (above_)[(w).k] == (w).up) && ((w).k - 4 < (x) || (above_)[(w).k - 4] == (w).corner))
/* The same for the second of two rows, when the first one is complete there */
#define PNG_NOTE_BELOW(w, first, row, x, n) ({ \
	PNG_NOTE_BYTES(w, row, x, n); \
	if ((w).k >= (x) && (w).k < (x) + (n)) (w).up = (first).made, (w).corner = (first).left; \
})
/* The first of two rows is a pixel ahead: the low lanes have its byte that comes next, and what is above that. The
 * high lanes have the last byte of the second row, and that of the first one. */
#define PNG_TWO_AHEAD(first, other, x, left_, corner_, filter) (PNG_IS_BYTE(PNG_LOW(left_)) && PNG_IS_BYTE(PNG_HIGH(left_)) && \
	PNG_IS_BYTE(PNG_LOW(corner_)) && PNG_IS_BYTE(PNG_HIGH(corner_)) && ((first).k < 0 || (first).full || ( \
	((first).k < (x) || (first).k >= (x) + 4 || (PNG_LOW(corner_) == (first).up && \
		PNG_LOW(left_) == (uint8_t) ((first).raw + PNG_TAKEN(filter, (first).left, (first).up, (first).corner)) && \
		PNG_HIGH(left_) == (other).left && PNG_HIGH(corner_) == (first).left)) && \
	((first).k - 4 < (x) || (first).k - 4 >= (x) + 4 || PNG_LOW(corner_) == (first).corner))))

/* Two rows, with how much of the row above is read, and what is stored of both (png-rows.h) */
typedef struct {
	int ahead, stored, second_out, copied;
	PngWatch first, other;
} PngPair;
#define PNG_PAIR_CHANGES(p) (p)->ahead, (p)->stored, (p)->second_out, (p)->copied, (p)->first.left, (p)->first.made, \
	(p)->other.left, (p)->other.made, (p)->other.up, (p)->other.corner
#define PNG_PAIR_LOOKS(r, p, row, apart) (PNG_LOOKS_AT(r, (p)->first, row) && PNG_LOOKS_AT(r, (p)->other, (row) + (r)->stride) && \
	(p)->first.k == (p)->other.k && ((p)->first.k < 0 || (apart)))
#define PNG_PAIR_IS(p, filter, above, a, b, x, left_, corner_) (PNG_WATCHED((p)->first, filter, a, x) && PNG_WATCHED((p)->other, filter, b, x) && \
	PNG_STILL_ABOVE((p)->first, above, x) && ((p)->first.k < 0 || (p)->first.k >= (x) || ((p)->other.up == (p)->first.made && (p)->other.corner == (p)->first.left)) && \
	PNG_TWO_AHEAD((p)->first, (p)->other, x, left_, corner_, filter) && (p)->stored == (x) && (p)->ahead == (x) + 4 && !(p)->second_out)
/* With four rows, everything in the vectors that this byte needs is in two lanes. `above` is below row number k - 1. */
#define PNG_COLUMN (png_component & 3)
#define PNG_LOW(v) PNG_H4(v, 0, PNG_COLUMN)
#define PNG_HIGH(v) PNG_H4(v, 4, PNG_COLUMN)
#define PNG_IS_BYTE(v) ((v) >= 0 && (v) < 256)
#define PNG_STEPPED(kind, left_, corner_, half, raw_, old_left, old_corner, up) ( \
	(corner_).h[(half) + PNG_COLUMN] == (up) && (!PNG_IS_BYTE((raw_).h[(half) + PNG_COLUMN]) || !PNG_IS_BYTE(up) || \
		!PNG_IS_BYTE((old_left).h[(half) + PNG_COLUMN]) || !PNG_IS_BYTE((old_corner).h[(half) + PNG_COLUMN]) || \
		(left_).h[(half) + PNG_COLUMN] == (uint8_t) ((raw_).h[(half) + PNG_COLUMN] + \
			PNG_TAKEN(kind, (old_left).h[(half) + PNG_COLUMN], up, (old_corner).h[(half) + PNG_COLUMN]))))
/* The filter of row number n of four. If they don't all have the same, its lanes in one of two vectors tell which one it is. */
#define PNG_KIND_IN(filter, lanes, n) ((filter) != 5 ? (filter) : PNG_H4((lanes)[(n) / 2], 4 * ((n) % 2), PNG_COLUMN) ? 4 : 3)
#define PNG_FILTER_OF(n) PNG_KIND_IN(filter, fixed->paeth, n)
#define PNG_KIND_LANE(v, i, n) (PNG_H4(v, i, n) == 0 || PNG_H4(v, i, n) == -1)
#define PNG_KIND_LANES(lanes) (PNG_KIND_LANE((lanes)[0], 0, PNG_COLUMN) && PNG_KIND_LANE((lanes)[0], 4, PNG_COLUMN) && \
	PNG_KIND_LANE((lanes)[1], 0, PNG_COLUMN) && PNG_KIND_LANE((lanes)[1], 4, PNG_COLUMN))
/* The vector has the pixel in front of byte x in each lane. */
#define PNG_FOUR_TIMES(w, v, x) (PNG_SAME_FOURS(v) && ((w).full || (w).k < (x) || (w).k >= (x) + 4 || PNG_B4(v, 0, PNG_COLUMN) == (w).left))
/* Four pixels of row number n. The vectors have the last one of these, and what is above it. If all alpha is set, only the others are sums. */
#define PNG_CLIMBED(n, j) out[n].b[4 * (j) + PNG_COLUMN]
#define PNG_CLIMBS_TO(n, j, from, up_, corner_) (PNG_CLIMBED(n, j) == (uint8_t) (in[n].b[4 * (j) + PNG_COLUMN] + PNG_TAKEN(PNG_FILTER_OF(n), from, up_, corner_)))
#define PNG_OPAQUE_LANES(v) ((uint16_t) fixed->opaque.h[PNG_COLUMN / 2] == (v) && (uint16_t) fixed->opaque.h[2 + PNG_COLUMN / 2] == (v) && \
	(uint16_t) fixed->opaque.h[4 + PNG_COLUMN / 2] == (v) && (uint16_t) fixed->opaque.h[6 + PNG_COLUMN / 2] == (v))
#define PNG_CLIMBS(n, half, left_, corner_, old_left, old_corner, one, two, three, four) (PNG_IS_BYTE(half(s->left_)) && PNG_IS_BYTE(half(s->corner_)) && 	(PNG_COLUMN != 3 || !PNG_OPAQUE_LANES(0xff00) || (PNG_CLIMBED(n, 0) == 255 && PNG_CLIMBED(n, 1) == 255 && PNG_CLIMBED(n, 2) == 255 && PNG_CLIMBED(n, 3) == 255)) && 	(!(PNG_OPAQUE_LANES(0) || (PNG_COLUMN == 2 && PNG_OPAQUE_LANES(0xff00))) || (PNG_CLIMBS_TO(n, 0, old_left, one, old_corner) && 		PNG_CLIMBS_TO(n, 1, PNG_CLIMBED(n, 0), two, one) && PNG_CLIMBS_TO(n, 2, PNG_CLIMBED(n, 1), three, two) && PNG_CLIMBS_TO(n, 3, PNG_CLIMBED(n, 2), four, three) && 		half(s->left_) == PNG_CLIMBED(n, 3) && half(s->corner_) == (four))))
/* The next pixel of this row is at byte x: the vectors have the one in front of it, and what is above that. */
#define PNG_ON_STAIR(w, filter, row, x, left_, corner_) (PNG_WATCHED(w, filter, row, x) && PNG_IS_BYTE(left_) && PNG_IS_BYTE(corner_) && \
	((w).k < 0 || (w).full || ( \
		((w).k < (x) || (w).k >= (x) + 4 || ((left_) == (w).left && (corner_) == (w).corner)) && \
		((w).k < (x) - 4 || (w).k >= (x) || (left_) == (w).made))))
/* In front of its first pixel, a row has zeros in the vectors. */
#define PNG_BEFORE_ROWS(s, x) (((x) > 0 || (!PNG_LOW((s).left) && !PNG_LOW((s).corner))) && PNG_BEFORE_OTHERS(s, x))
#define PNG_BEFORE_OTHERS(s, x) (((x) > 4 || (!PNG_HIGH((s).left) && !PNG_HIGH((s).corner))) && \
	((x) > 8 || (!PNG_LOW((s).lower_left) && !PNG_LOW((s).lower_corner))) && ((x) > 12 || (!PNG_HIGH((s).lower_left) && !PNG_HIGH((s).lower_corner))))
#define PNG_STAIR_BELOW(w, below, x) ((w).k < 0 || (w).k >= (x) || ((below).up == (w).made && (below).corner == (w).left))
/* `next` is the row whose turn it is, if several stores follow each other (png-rows.h). */
typedef struct {
	int seen, stored[4], next;
	PngWatch steps[4];
} PngStairs;
/* Only these four rows change. With four of them in writes(), CBMC would have to look through all their stores whenever it reads a byte. */
#define PNG_IN_FOUR(r) (PNG_IN_RANGE(png_held, PNG_PLACE_OF(a), 4u * (r)->w) || PNG_IN_RANGE(png_held, PNG_PLACE_OF(b), 4u * (r)->w) || \
	PNG_IN_RANGE(png_held, PNG_PLACE_OF(c), 4u * (r)->w) || PNG_IN_RANGE(png_held, PNG_PLACE_OF(d), 4u * (r)->w))
#define PNG_FOUR_CHANGE(r, old) PNG_KEEPS_BYTE((r)->pixels, (r)->last + 4 * (r)->full_w + SLACK, PNG_IN_FOUR(r), old)
#define PNG_STAIRS_CHANGE(p) (p)->seen, (p)->next, (p)->stored[0], (p)->stored[1], (p)->stored[2], (p)->stored[3], (p)->steps[0].left, (p)->steps[0].made, \
	(p)->steps[1].left, (p)->steps[1].made, (p)->steps[1].up, (p)->steps[1].corner, (p)->steps[2].left, (p)->steps[2].made, \
	(p)->steps[2].up, (p)->steps[2].corner, (p)->steps[3].left, (p)->steps[3].made, (p)->steps[3].up, (p)->steps[3].corner
/* The numbers of the reader that the loops have in front of them, as far as this byte needs them */
#define PNG_FIXED(r, f) ((f)->step == (r)->step && (f)->bytes == 4 * (r)->w && (f)->down == (size_t) (r)->stride - (r)->step && \
	PNG_SAME_LANE(r, f, 0) && PNG_SAME_LANE(r, f, 1) && PNG_SAME_LANE(r, f, 2) && PNG_SAME_LANE(r, f, 3))
#define PNG_SAME_LANE(r, f, j) ((f)->order.b[4 * (j) + PNG_COLUMN] == (r)->order.b[4 * (j) + PNG_COLUMN] && \
	(f)->opaque.h[2 * (j) + PNG_COLUMN / 2] == (r)->opaque.h[2 * (j) + PNG_COLUMN / 2])
#define PNG_STAIRS_LOOK(r, p, row, apart) (PNG_LOOKS_AT(r, (p)->steps[0], row) && PNG_LOOKS_AT(r, (p)->steps[1], (row) + (r)->stride) && \
	PNG_LOOKS_AT(r, (p)->steps[2], (row) + 2 * (r)->stride) && PNG_LOOKS_AT(r, (p)->steps[3], (row) + 3 * (r)->stride) && \
	(p)->steps[0].k == (p)->steps[1].k && (p)->steps[0].k == (p)->steps[2].k && (p)->steps[0].k == (p)->steps[3].k && ((p)->steps[0].k < 0 || (apart)))
#define PNG_ON_STAIRS(p, s, above, x, bytes) (PNG_STAIRS(x, bytes) && PNG_STILL_ABOVE((p)->steps[0], above, x) && \
	PNG_ON_STAIR((p)->steps[0], PNG_FILTER_OF(0), a, x, PNG_LOW((s).left), PNG_LOW((s).corner)) && PNG_STAIR_BELOW((p)->steps[0], (p)->steps[1], x) && \
	PNG_ON_STAIR((p)->steps[1], PNG_FILTER_OF(1), b, (x) - 4, PNG_HIGH((s).left), PNG_HIGH((s).corner)) && PNG_STAIR_BELOW((p)->steps[1], (p)->steps[2], (x) - 4) && \
	PNG_ON_STAIR((p)->steps[2], PNG_FILTER_OF(2), c, (x) - 8, PNG_LOW((s).lower_left), PNG_LOW((s).lower_corner)) && PNG_STAIR_BELOW((p)->steps[2], (p)->steps[3], (x) - 8) && \
	PNG_ON_STAIR((p)->steps[3], PNG_FILTER_OF(3), d, (x) - 12, PNG_HIGH((s).lower_left), PNG_HIGH((s).lower_corner)))
#define PNG_NOTE_STAIR(w, below, row, x, n) ({ \
	PNG_NOTE_BYTES(w, row, x, n); \
	if ((w).k >= 0 && (w).k >= (x) && (w).k < (x) + (n)) (below).up = (w).made, (below).corner = (w).left; \
})
#define PNG_NOTE_STAIRS(s, x, n) ({ \
	PNG_NOTE_STAIR((s)[0], (s)[1], a, x, n); \
	PNG_NOTE_STAIR((s)[1], (s)[2], b, (x) - 4, n); \
	PNG_NOTE_STAIR((s)[2], (s)[3], c, (x) - 8, n); \
	PNG_NOTE_BYTES((s)[3], d, (x) - 12, n); \
})
/* A caller can ask what a function has seen at one place: these have one more argument in the proofs. */
#define PNG_PROBE , int probe
#define PNG_LANE_OF , int lane
#define PNG_SIZE_OF , int size
#define PNG_PUTS , int lane, int size
#define PNG_PUT_AT(place, size) , (place), png_size(size)
#define PNG_B_OF_4(a, b, c, d, n) ((n) < 16 ? PNG_B(a, n) : (n) < 32 ? PNG_B(b, (n) - 16) : (n) < 48 ? PNG_B(c, (n) - 32) : PNG_B(d, (n) - 48))
#define PNG_WATCHING , PngWatch *watch
#define PNG_PAIRING , PngPair *pair
#define PNG_STAIRCASE , PngStairs *stairs
/* If all lanes have bytes, so has the result. */
#define PNG_BYTES_IN(v) (PNG_IS_BYTE((v).h[0]) && PNG_IS_BYTE((v).h[1]) && PNG_IS_BYTE((v).h[2]) && PNG_IS_BYTE((v).h[3]) && \
	PNG_IS_BYTE((v).h[4]) && PNG_IS_BYTE((v).h[5]) && PNG_IS_BYTE((v).h[6]) && PNG_IS_BYTE((v).h[7]))
/* This filter takes that from this lane. */
#define PNG_GUESSED(n) PNG_GUESSED_AS(filter, n)
#define PNG_GUESSED_AS(kind, n) (!PNG_IS_BYTE(PNG_H(left, n)) || !PNG_IS_BYTE(PNG_H(up, n)) || !PNG_IS_BYTE(PNG_H(corner, n)) || \
	PNG_H(returned, n) == PNG_TAKEN(kind, PNG_H(left, n), PNG_H(up, n), PNG_H(corner, n)))
/* These four pixels have the order of describe_rows(). */
/* Each of four pixels is the sum of its bytes and the pixel before. The last one is in all lanes of the result. */
#define PNG_SUM_AT(step, j) (PNG_ORDER_AT(j, step) ? in[(j) * (step) + (PNG_COLUMN == 3 ? (step) - 1 : 2 - PNG_COLUMN)] : 0)
#define PNG_ORDER_AT(j, step) (order->b[4 * (j) + PNG_COLUMN] == (j) * (step) + (PNG_COLUMN == 3 ? (step) - 1 : 2 - PNG_COLUMN))
#define PNG_SUMS(step, one, two, three, four) (!(PNG_ORDER_AT(0, step) && PNG_ORDER_AT(1, step) && PNG_ORDER_AT(2, step) && PNG_ORDER_AT(3, step)) || \
	(uint16_t) opaque->h[PNG_COLUMN / 2] != (PNG_COLUMN >= 2 && (step) == 3 ? 0xff00 : 0) || (uint16_t) opaque->h[2 + PNG_COLUMN / 2] != (PNG_COLUMN >= 2 && (step) == 3 ? 0xff00 : 0) || \
	(uint16_t) opaque->h[4 + PNG_COLUMN / 2] != (PNG_COLUMN >= 2 && (step) == 3 ? 0xff00 : 0) || (uint16_t) opaque->h[6 + PNG_COLUMN / 2] != (PNG_COLUMN >= 2 && (step) == 3 ? 0xff00 : 0) || \
	!PNG_SAME_FOURS(left) || \
	((step) == 3 && PNG_COLUMN == 3 ? out[3] == 255 && out[7] == 255 && out[11] == 255 && out[15] == 255 && PNG_SAME_FOURS(returned) : \
	out[PNG_COLUMN] == (uint8_t) (PNG_B4(left, 0, PNG_COLUMN) + (one)) && out[4 + PNG_COLUMN] == (uint8_t) (out[PNG_COLUMN] + (two)) && \
	out[8 + PNG_COLUMN] == (uint8_t) (out[4 + PNG_COLUMN] + (three)) && out[12 + PNG_COLUMN] == (uint8_t) (out[8 + PNG_COLUMN] + (four)) && \
	PNG_B4(returned, 0, PNG_COLUMN) == out[12 + PNG_COLUMN] && PNG_SAME_FOURS(returned)))
#define PNG_SAME_FOURS(v) (PNG_B4(v, 4, PNG_COLUMN) == PNG_B4(v, 0, PNG_COLUMN) && PNG_B4(v, 8, PNG_COLUMN) == PNG_B4(v, 0, PNG_COLUMN) && PNG_B4(v, 12, PNG_COLUMN) == PNG_B4(v, 0, PNG_COLUMN))
#define PNG_ORDERED(j) (order->b[4 * (j) + PNG_COLUMN] != (j) * step + (PNG_COLUMN == 3 ? step - 1 : 2 - PNG_COLUMN) || \
	returned.b[4 * (j) + PNG_COLUMN] == in[(j) * step + (PNG_COLUMN == 3 ? step - 1 : 2 - PNG_COLUMN)])
#define PNG_SAME_THERE(at) ((at) < 0 || (at) >= 64 || ((at) & 3) != PNG_COLUMN || above[at] == PNG_LOW(*left))
#define PNG_AT(p) , (p)
#define PNG_RAW_FROM(w, step_, at) ((w).k < 0 || (w).full ? -1 : PNG_SOURCE(step_, (w).k) - (int) (at))
/* The loop is at byte x: what it has made stays there. */
#define PNG_WATCHED(w, filter, row, x) ((w).k < 0 || ( \
	((w).k < (w).step ? !(w).left : (x) <= (w).k - (w).step || (row)[(w).k - (w).step] == (w).left) && \
	((x) <= (w).k || ((row)[(w).k] == (w).made && (w).made == ((w).full ? 255 : (uint8_t) ((w).raw + PNG_TAKEN(filter, (w).left, (w).up, (w).corner)))))))
/* The same for a loop that makes n bytes at a time: it notes them behind each store. */
#define PNG_NOTE_BYTES(w, row, x, n) ({ \
	if ((w).k >= 0 && (w).k >= (x) && (w).k < (x) + (n)) (w).made = (row)[(w).k]; \
	if ((w).k >= (w).step && (w).k - (w).step >= (x) && (w).k - (w).step < (x) + (n)) (w).left = (row)[(w).k - (w).step]; \
})
/* The loop makes this byte. */
#define PNG_NOTE_BYTE(w, x, value) do { \
	if ((x) == (w).k) (w).made = (value); \
	if ((x) == (w).k - (w).step) (w).left = (value); \
} while (0)

/* ---- Pixels ---- */

/* Which color of a BGRA pixel a proof looks at, and where its pixel is in the row and among the next 16 */
#define PNG_CHANNEL (png_component & 3)
#define PNG_NEXT ((uint32_t) png_component / 4 % 16)
#define PNG_PART_OF_COLOR(channel, color) ((uint8_t) ((uint32_t) (color) >> 8 * (channel)))
#define PNG_FEW(colors, i) ((uint8_t) (PNG_CHANNEL == 0 ? (colors)->blue.b[i] : PNG_CHANNEL == 1 ? (colors)->green.b[i] : \
	PNG_CHANNEL == 2 ? (colors)->red.b[i] : ~(colors)->clear.b[i]))
/* Pixels with less than a byte begin with the upper bits. */
#define PNG_INDEX_AT(depth, x) ((depth) == 8 ? (x) : (depth) == 4 ? (x) / 2 : (depth) == 2 ? (x) / 4 : (x) / 8)
#define PNG_INDEX_IN(depth, byte, x) ((depth) == 8 ? (byte) : (depth) == 4 ? (byte) >> (4 - (x) % 2 * 4) & 15 : \
	(depth) == 2 ? (byte) >> (6 - (x) % 4 * 2) & 3 : (byte) >> (7 - (x) % 8) & 1)
#define PNG_INDEX(depth, row, x) PNG_INDEX_IN(depth, (row)[PNG_INDEX_AT(depth, x)], x)
#define PNG_FOUND(r, i) ((r)->depth == 8 && (r)->entries <= 16 && (i) >= 16 ? 0xff000000 : (r)->table[i])
#define PNG_LOOKED_UP(r, row) PNG_PART_OF_COLOR(PNG_CHANNEL, PNG_FOUND(r, (uint8_t) PNG_INDEX((r)->depth, row, (uint32_t) png_component / 4)))

/* Which sample of a pixel each color comes from. Gray pixels have the same for all, and alpha is the last one. */
#define PNG_SAMPLES_OF(type) ((type) == 2 ? 3 : (type) == 4 ? 2 : (type) == 6 ? 4 : 1)
#define PNG_WHICH(type, channel) ((channel) == 3 ? PNG_SAMPLES_OF(type) - 1 : (type) & 2 ? 2 - (channel) : 0)
#define PNG_WIDE(r) ((r)->depth == 16 ? 2 : 1)
#define PNG_NO_ALPHA(r) (PNG_CHANNEL == 3 && (r)->type != 4 && (r)->type != 6)
#define PNG_SAMPLE_AT(r, k) (PNG_STEPS(r, (k) / 4) + PNG_WIDE(r) * PNG_WHICH((r)->type, (k) & 3))
/* describe_rows() has made these lanes. Samples with two bytes begin with the upper one, but numbers in vectors don't. */
#define PNG_SAMPLE_LANE(r, i) ((r)->order.b[i] == (i) / PNG_WIDE(r) / 4 * (r)->step + PNG_WIDE(r) * PNG_WHICH((r)->type, (i) / PNG_WIDE(r) % 4) + \
		(PNG_WIDE(r) == 2 && (i) % 2 == 0))
#define PNG_SAMPLE_LANES(r) ((r)->step == PNG_WIDE(r) * PNG_SAMPLES_OF((r)->type) && \
	(uint16_t) (r)->opaque.h[(png_component & 15) / 2] == ((r)->type != 4 && (r)->type != 6 && PNG_CHANNEL >= 2 ? 0xff00 : 0) && \
	(uint16_t) (r)->opaque.h[(png_component & 7) / 2] == ((r)->type != 4 && (r)->type != 6 && PNG_CHANNEL >= 2 ? 0xff00 : 0) && \
	PNG_SAMPLE_LANE(r, PNG_WIDE(r) * (png_component & 7)) && PNG_SAMPLE_LANE(r, PNG_WIDE(r) * (png_component & 7) + PNG_WIDE(r) - 1))
#define PNG_DEEP(row, at) (256 * (row)[at] + (row)[(at) + 1])
/* The nearest of 256 levels for 16 bits. It is never in the middle of two. */
#define PNG_NEAREST_LEVEL(v) (((v) + 128) / 257)
#define PNG_CORRECTED(levels, p) (((p) & 0xff000000) | (uint32_t) (levels)[(p) >> 16 & 255] << 16 | (uint32_t) (levels)[(p) >> 8 & 255] << 8 | (levels)[(p) & 255])
/* This pixel has all samples of the transparent one. */
#define PNG_HAS_BYTE(r, p, i) ((r)->step <= (i) || (p)[i] == (r)->key[i])
#define PNG_HAS_SAMPLES(r, p) (PNG_HAS_BYTE(r, p, 0) && PNG_HAS_BYTE(r, p, 1) && PNG_HAS_BYTE(r, p, 2) && \
	PNG_HAS_BYTE(r, p, 3) && PNG_HAS_BYTE(r, p, 4) && PNG_HAS_BYTE(r, p, 5))

/* Direct rows of RGB have the key in their pixels, and the new alpha of a pixel depends on its colors. Those stay, also
 * the ones in front of them, which a promise about the filters needs. The store of the last pixels can reach some of
 * the next row, but it only does there what the next call does as well, if anything. */
#define PNG_PIXEL_OF(k) ((k) & ~3)
#define PNG_IS_KEY(r, blue, green, red) ((blue) == (r)->key[2] && (green) == (r)->key[1] && (red) == (r)->key[0])
#define PNG_HIDES(gives, r, row, n, at, surely, old) \
	gives(!(r)->direct || whichever(png_component, n, PNG_CHANNEL == 3 ? \
		(!(surely) && (row)[(at) + png_component] == old((row)[(at) + png_component])) || (row)[(at) + png_component] == (PNG_IS_KEY(r, old((row)[(at) + PNG_PIXEL_OF(png_component)]), old((row)[(at) + PNG_PIXEL_OF(png_component) + 1]), \
			old((row)[(at) + PNG_PIXEL_OF(png_component) + 2])) ? 0 : old((row)[(at) + png_component])) : \
		(row)[(at) + png_component] == old((row)[(at) + png_component]) && (row)[(at) + PNG_BEHIND(png_component)] == old((row)[(at) + PNG_BEHIND(png_component)]))) \
	gives(!(r)->direct || whichever(png_component, n, (row)[(at) + PNG_PIXEL_OF(png_component)] == old((row)[(at) + PNG_PIXEL_OF(png_component)]) && \
		(row)[(at) + PNG_PIXEL_OF(png_component) + 1] == old((row)[(at) + PNG_PIXEL_OF(png_component) + 1]) && \
		(row)[(at) + PNG_PIXEL_OF(png_component) + 2] == old((row)[(at) + PNG_PIXEL_OF(png_component) + 2])))
/* The same for byte n of four pixels at p, the colors of its pixel, and the byte to its left */
#define PNG_FOUR_HIDDEN(gives, n, old) \
	gives((n) < 0 || (n) >= 16 || (((n) & 3) == 3 && old(p[(n) & 12]) == key->b[1] && old(p[((n) & 12) + 1]) == key->b[2] && \
		old(p[((n) & 12) + 2]) == key->b[3] ? !p[n] : p[n] == old(p[n]))) \
	gives((n) < 0 || (n) >= 16 || (p[(n) & 12] == old(p[(n) & 12]) && p[((n) & 12) + 1] == old(p[((n) & 12) + 1]) && p[((n) & 12) + 2] == old(p[((n) & 12) + 2]))) \
	gives((n) < 4 || (n) >= 20 || ((n) & 3) == 3 || p[(n) - 4] == old(p[(n) - 4]))
/* What a loop keeps of that */
typedef struct {
	int k;
	uint8_t blue, green, red, own, behind;
} PngHidden;
#define PNG_HIDDEN(row, n, at) ({ \
	const int k_ = png_component >= 0 && png_component < (n) ? (at) + png_component : -1; \
	const uint8_t *const p_ = (row) + (k_ < 0 ? 0 : PNG_PIXEL_OF(k_)); \
	(PngHidden) { k_, p_[0], p_[1], p_[2], (row)[k_ < 0 ? 0 : k_], (row)[png_component < 4 || k_ < 0 ? 0 : k_ - 4] }; \
})
#define PNG_HIDING(r, h, row, x) ((h).k < 0 || ((row)[PNG_PIXEL_OF((h).k)] == (h).blue && (row)[PNG_PIXEL_OF((h).k) + 1] == (h).green && \
	(row)[PNG_PIXEL_OF((h).k) + 2] == (h).red && (PNG_CHANNEL == 3 ? \
		(row)[(h).k] == ((h).k < (x) && PNG_IS_KEY(r, (h).blue, (h).green, (h).red) ? 0 : (h).own) : \
		png_component < 4 || (row)[(h).k - 4] == (h).behind)))

/* ---- Whole rows ---- */

/* The next places, and the row above the first of them. Each but the first can take the place of that. Otherwise
 * they are at different places, or directly behind each other. */
#define PNG_NEXT_ROW(r, i) PNG_PIXEL_AT(r, NEXT_PLACE(r) + (i))
#define PNG_ABOVE(r) (PNG_HAS_ABOVE ? PNG_PIXEL_AT(r, (r)->newest) : (r)->zeros)
#define PNG_FOLLOWS(r, p, q) ((q) == (p) + 4 * (r)->w || PNG_PLACE_OF(p) + 4u * (r)->w + SLACK <= PNG_PLACE_OF(q) || PNG_PLACE_OF(q) + 4u * (r)->w + SLACK <= PNG_PLACE_OF(p))
#define PNG_NEXT_APART(r, first, last) (PNG_STAND_APART(r, PNG_ABOVE(r), first) && PNG_FOLLOWS(r, first, last) && \
	(PNG_ABOVE(r) == (last) || PNG_STAND_APART(r, PNG_ABOVE(r), last)))
#define PNG_FOUR_FOLLOW(r, a, b, c, d) (PNG_FOLLOWS(r, a, b) && PNG_FOLLOWS(r, a, c) && PNG_FOLLOWS(r, a, d) && PNG_FOLLOWS(r, b, c) && PNG_FOLLOWS(r, b, d) && PNG_FOLLOWS(r, c, d))
#define PNG_IN_DEST(r, p) PNG_IN_RANGE(png_held, PNG_PLACE_OF(p), 4u * (r)->w + SLACK)
/* A row of four with the key: its colors stay, and alpha is 0 where they are those of the key. */
#define PNG_HIDDEN_ROW(r, p, old) \
	gives(!PNG_FOUR_FOLLOW(r, a, b, c, d) || whichever(png_component, 4 * (r)->w, (p)[png_component] == ( \
		PNG_CHANNEL == 3 && PNG_IS_KEY(r, old((p)[PNG_PIXEL_OF(png_component)]), old((p)[PNG_PIXEL_OF(png_component) + 1]), old((p)[PNG_PIXEL_OF(png_component) + 2])) ? 0 : old((p)[png_component])))) \
	gives(!PNG_FOUR_FOLLOW(r, a, b, c, d) || PNG_CHANNEL != 3 || whichever(png_component, 4 * (r)->w, (p)[PNG_PIXEL_OF(png_component)] == old((p)[PNG_PIXEL_OF(png_component)]) && \
		(p)[PNG_PIXEL_OF(png_component) + 1] == old((p)[PNG_PIXEL_OF(png_component) + 1]) && (p)[PNG_PIXEL_OF(png_component) + 2] == old((p)[PNG_PIXEL_OF(png_component) + 2]))) \
	gives(!PNG_FOUR_FOLLOW(r, a, b, c, d) || PNG_CHANNEL == 3 || whichever(png_component, 4 * (r)->w, (p)[PNG_BEHIND(png_component)] == old((p)[PNG_BEHIND(png_component)])))
#define PNG_FOUR_NEXT_APART(r) (PNG_NEXT_APART(r, PNG_NEXT_ROW(r, 0), PNG_NEXT_ROW(r, 1)) && PNG_NEXT_APART(r, PNG_NEXT_ROW(r, 0), PNG_NEXT_ROW(r, 2)) && \
	PNG_NEXT_APART(r, PNG_NEXT_ROW(r, 0), PNG_NEXT_ROW(r, 3)) && PNG_FOLLOWS(r, PNG_NEXT_ROW(r, 1), PNG_NEXT_ROW(r, 2)) && \
	PNG_FOLLOWS(r, PNG_NEXT_ROW(r, 1), PNG_NEXT_ROW(r, 3)) && PNG_FOLLOWS(r, PNG_NEXT_ROW(r, 2), PNG_NEXT_ROW(r, 3)))
/* The next n rows have places. A ring begins again only if nothing waits, and a canvas has all rows, one behind the other. */
#define PNG_HAVE_PLACE(r, n) ((r)->ring ? (r)->newest < PNG_ROWS - ((r)->waiting ? (n) : 0) : \
	(r)->w == (r)->full_w && ((r)->waiting || !(r)->y) && (r)->newest < (r)->full_h && NEXT_PLACE(r) + (n) <= (r)->full_h)
/* What a proof notes in front of a call: the byte that it looks at, and what is above that and the one a pixel to its left */
#define PNG_NOTE_PLACE(above) const int k = png_component >= 0 && png_component < 4 * r->w ? png_component : -1; \
	const uint8_t up = k < 0 ? 0 : (above)[k], corner = k < 4 ? 0 : (above)[k - 4]
/* Then row number i of those that are decoded together, at p, has the right byte there. The key of a direct row only changes alpha.
 * This stands at the end of the functions, and not in their promises: the callers don't need it, and it is long. */
#define PNG_CHECK_ROW(i, p, up, corner) do { \
	const uint8_t *const p_ = (p), *const raw_ = r->window + r->row + 1 + (i) * r->stride; \
	const int up_ = (up), corner_ = (corner); \
	/* There are no filters behind these five. A file with one is damaged, and then any row will do. */ \
	if (raw_[-1] > 4) \
		; \
	else if (r->keyed && PNG_CHANNEL == 3) \
		__CPROVER_assert(r->step != 3 || p_[k] == (PNG_IS_KEY(r, p_[k - 3], p_[k - 2], p_[k - 1]) ? 0 : 255), "only the transparent color is transparent"); \
	else \
		__CPROVER_assert(PNG_RESTORES_PIXEL(raw_[-1], r->step, raw_, up_, corner_, p_, k), "a byte comes from the file, and from those to its left and above"); \
} while (0)
/* The same for the row below q */
#define PNG_CHECK_BELOW(i, p, q) PNG_CHECK_ROW(i, p, (q)[k], (q)[PNG_BEHIND(k)])
/* A color of a pixel from a row of samples */
#define PNG_PAINTED(r, line) ((r)->entries ? PNG_LOOKED_UP(r, line) : \
	PNG_NO_ALPHA(r) ? ((r)->keyed && PNG_HAS_SAMPLES(r, (line) + PNG_STEPS(r, png_component / 4)) ? 0 : 255) : \
	(r)->levels && PNG_CHANNEL != 3 ? (r)->levels[(r)->depth == 16 ? PNG_DEEP(line, PNG_SAMPLE_AT(r, png_component)) : (line)[PNG_SAMPLE_AT(r, png_component)]] : \
	(r)->depth == 16 ? PNG_NEAREST_LEVEL(PNG_DEEP(line, PNG_SAMPLE_AT(r, png_component))) : (line)[PNG_SAMPLE_AT(r, png_component)])

/* ---- The same for Lean ---- */

static uint32_t
png_row_restored(int filter, uint32_t raw, int left, int up, int corner)
{
	return (raw + (uint32_t) PNG_TAKEN(filter, left, up, corner)) % 256;
}

/* Which byte has the index of pixel x, and the index in it */
static uint32_t
png_row_place(uint32_t depth, uint32_t x)
{
	return PNG_INDEX_AT(depth, x);
}
static uint32_t
png_row_index(uint32_t depth, uint32_t byte, uint32_t x)
{
	return PNG_INDEX_IN(depth, byte, x);
}

static uint32_t
png_row_which(uint32_t type, uint32_t channel)
{
	return PNG_WHICH(type, channel);
}

static uint32_t
png_row_level(uint32_t depth, uint32_t v)
{
	return depth == 16 ? PNG_NEAREST_LEVEL(v) : v;
}
