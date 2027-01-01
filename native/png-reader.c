#include <stdint.h>
/* The levels of all samples for the last gamma, and which one that was */
static uint8_t shared_levels[65536];
static int shared_gamma, shared_largest;
/* Tests can include the header before. */
#undef PNG_SHARED
#define PNG_SHARED whole(shared_levels), shared_gamma, shared_largest
#ifdef CBMC
#undef PROFILE_SAYS
#undef PROFILE_TOLD
#include "proofs/memory/png-profile.h"
static PngProfileSays profile_says;
/* The answer of the last step that read_png() has made */
static int png_ended;
/* Any byte of the picture that the passes fill, and whether a row since the start of take_rows() has its pixel */
extern int any_canvas_byte;
static _Bool drawn;
#define PNG_WRITES , PNG_SHARED PROFILE_SAYS, png_ended, drawn
#define PNG_ENDS_AS(gives, status) gives((status) == png_ended)
#endif
#include "png-reader.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include "bytes.h"
#include "geometry.h"
#include "planned.h"
#include "png-chunks.h"

enum {
	/* Pictures of up to this size are kept to choose the best kernel.
	 * Larger ones go to the resizer row by row. */
	CANVAS = 512,
	SLACK = PNG_SLACK,
	CHUNK_LIMIT = MOST_INPUT,
	/* No status: the resizer has to take the rows in the ring. */
	RING_FULL = 200,
};

enum { GRAY = 0, RGB = 2, PALETTE = 3, GRAY_ALPHA = 4, RGBA = 6 };
enum { NONE, SUB, UP, AVERAGE, PAETH, MIXED };

/* The seven passes of an interlaced picture: the first column and row, and how far it is to
 * the next ones. The last pass has all odd rows. For other pictures, all rows belong to it. */
enum { LAST_PASS = 6 };
static const uint8_t passes[LAST_PASS + 1][4] = {
	{ 0, 0, 8, 8 }, { 4, 0, 8, 8 }, { 0, 4, 4, 8 }, { 2, 0, 4, 4 }, { 0, 2, 2, 4 }, { 1, 0, 2, 2 }, { 0, 1, 1, 2 },
};

#ifdef CBMC
/* The status at the last chunk that read_image_data() looks at, if it doesn't stop because a ring is full. Behind a
 * complete part of the image data, or another chunk without a mistake, it goes on. */
#define PNG_DATA_STATUS(r, src, len) ((r)->pos + 12 > (len) ? 422 : PNG_STATUS_AT(r, (src) + (r)->pos, (len) - (r)->pos - 8))
#define PNG_STATUS_AT(r, chunk, have) (PNG_NUMBER(chunk, 0) > CHUNK_LIMIT || (PNG_NUMBER(chunk, 4) == IDAT && (r)->broken) || PNG_NUMBER(chunk, 0) > (have) - 4 ? 422 : \
	PNG_NUMBER(chunk, 4) == IDAT ? -1 : (r)->left >= (r)->stride ? 422 : PNG_NUMBER(chunk, 4) == IEND ? 0 : -1)
/* Without a mistake in the file, only a lack of memory or a limit leads to an error, in front of the image data and there. */
#define PNG_START_STATUS(r, img, status) ((status) == (r)->answer || (!(r)->answer && (status) == 413 && (heap_can_fail || PNG_TOO_LARGE(r, img))))
#define PNG_READ_STATUS(r, img, status) ((status) == PNG_DATA_STATUS(r, (img)->src, (img)->len) || ((status) == 413 && heap_can_fail))
#include "proofs/memory/png-rows.h"

void
png_adam7(int i)
PROMISE(needs(i >= 0 && i < 7) writes())
{
	const PngPass p = png_says_pass(i);
	__CPROVER_assert(LAST_PASS == 6 && passes[i][0] == p.column && passes[i][1] == p.row &&
		passes[i][2] == p.right && passes[i][3] == p.down, "the geometry of every Adam7 pass");
}
#endif

/* A reader for a new file */
static PngReader *
reader_new(void)
PROMISE(
	writes(heap)
	gives(returned == NULL || (object(returned, sizeof(PngReader)) && PNG_NEW(returned)))
	gives(returned != NULL || heap_can_fail)
)
{
	PngReader *const r = calloc(1, planned_constant(sizeof(PngReader), PLAN_PNG_READER));
	if (r)
		r->pos = 8;            /* behind the signature */
#ifdef CBMC
	__CPROVER_assert(!r || (!r->y && !r->fed && r->pos == 8), "start before the first row and first chunk");
#endif
	return r;
}

/* Everything that start_rows() has allocated */
static void
free_rows(PngReader *r)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_OWNED(r))
	writes(pointer(r->levels), pointer(r->z), pointer(r->window), pointer(r->zeros), pointer(r->lines), pointer(r->pixels), pointer(r->canvas), heap)
	frees(r->window, r->zeros, r->lines, r->pixels, r->canvas; r->z != NULL: r->z, r->z->kept)
	gives(NO_ROWS(r))
)
{
	if (r->z)
		zlib_free(r->z);
	free(r->window);
	free(r->zeros);
	free(r->lines);
	free(r->pixels);
	free(r->canvas);
	r->z = NULL;
	r->levels = NULL;
	r->window = r->zeros = r->lines = r->pixels = r->canvas = NULL;
}


/* ---- Filters ---- */

/* In promises: a row in the canvas or in the ring, and the one above the next
 * row, which is zero at first */
#define A_ROW(r, p) within((r)->pixels, p, (r)->pixels + (r)->last)
#ifndef PNG_HAS_ABOVE
#define PNG_HAS_ABOVE (r->y)
#define ROW_ABOVE(r, p) ((r)->y ? A_ROW(r, p) : object(p, 4 * (r)->w + SLACK))
#elif PNG_HAS_ABOVE
#define ROW_ABOVE(r, p) ((r)->y && A_ROW(r, p))
#else
#define ROW_ABOVE(r, p) (!(r)->y && object(p, 4 * (r)->w + SLACK))
#endif
/* What the functions for rows of RGB or RGBA need, with the size of these rows.
 * The kernels read some bytes behind them, too. */
#define DIRECT(r, rows, size, above) (object(r, sizeof(PngReader)) && PNG_ROW(r) && (r)->direct && \
	PNG_PIXELS(r) && ROW_ABOVE(r, above) && object(rows, (size) + SLACK))

/* The stores of one row may reach a vector's tail past its last pixel.
 * A complete ring slot and all earlier canvas rows remain separate. */
#define PNG_DEST(r, p) bytes(p, 4 * (r)->w + SLACK)
#define PNG_DEST_SAMPLES(r) bytes(PNG_LINE(r, (r)->newest + 1), (r)->stride + SLACK)

#ifndef CBMC
#define PNG_LANE_OF
#define PNG_PUTS
#define PNG_SIZE_OF
#define PNG_PUT_AT(place, size)
#define PNG_WATCHING
#define PNG_PAIRING
#define PNG_STAIRCASE
#define PNG_AT(p)
#define PNG_PROBE
#endif
/* A proof only has to know two of the bytes that a vector gets: this one, and the one a pixel to its left. */
#ifdef CBMC
/* Proof: values; bytewise */
static vec
png_load(const uint8_t *p, int lane)
PROMISE(
	needs(object(p, 16))
	writes()
	gives(lane < 0 || lane >= 16 || PNG_B(returned, lane) == p[lane])
	gives(lane < 4 || lane >= 20 || PNG_B(returned, lane - 4) == p[lane - 4])
)
{
	return wasm_v128_load(p);
}
#define LOAD_WITH(p, lane) png_load(p, lane)
#define PNG_ABOVE_WITH(p, lane) PNG_SEE_WITH(p, lane)
#else
#define LOAD_WITH(p, lane) wasm_v128_load(p)
#define PNG_ABOVE_WITH(p, lane) wasm_v128_load(p)
#endif

/* Store four or 16 pixels. In a proof, a store with a constant size is one of single bytes, and that takes
 * far too much memory in the loops. png_size() gives the same size, but CBMC doesn't see a constant. It would see
 * one in `returned == n`. */
#ifdef CBMC
static int
png_size(int n)
PROMISE(needs(1) writes() gives(returned >= n && returned <= n))
{
	return n;
}
#endif

/* Proof: values; bytewise */
INLINE void
put_4(uint8_t *out, vec pixels PNG_PUTS)
PROMISE(
	needs(size == 16 && object(out, 16))
	writes(bytes(out, size))
	gives(lane < 0 || lane >= 16 || out[lane] == PNG_B(pixels, lane))
	gives(lane < 4 || lane >= 20 || out[lane - 4] == PNG_B(pixels, lane - 4))
)
{
	wasm_v128_store(out, pixels);
}

/* Proof: values; bytewise */
INLINE void
put_16(uint8_t *out, vec a, vec b, vec c, vec d PNG_PUTS)
PROMISE(
	needs(size == 64 && object(out, 64))
	writes(bytes(out, size))
	gives(lane < 0 || lane >= 64 || out[lane] == PNG_B_OF_4(a, b, c, d, lane))
	gives(lane < 4 || lane >= 68 || out[lane - 4] == PNG_B_OF_4(a, b, c, d, lane - 4))
)
{
	wasm_v128_store(out, a);
	wasm_v128_store(out + 16, b);
	wasm_v128_store(out + 32, c);
	wasm_v128_store(out + 48, d);
}

INLINE vec
load_pixel(const uint8_t *p)
{
	return wasm_v128_load32_zero(p);
}
#ifdef CBMC
/* Proof: values; bytewise */
static vec
png_load_pixel(const uint8_t *p)
PROMISE(
	needs(object(p, 4))
	writes()
	gives(returned.b[0] == p[0] && returned.b[1] == p[1] && returned.b[2] == p[2] && returned.b[3] == p[3])
)
{
	return load_pixel(p);
}

/* Proof: values; bytewise */
static void
png_put_pixel(uint8_t *out, vec pixels, int lane, int size)
PROMISE(
	needs(size == 4 && object(out, 4) && lane >= 0 && lane < 4)
	writes(bytes(out, size))
	gives(out[PNG_COLUMN] == PNG_B(pixels, 4 * lane + PNG_COLUMN))
)
{
	if (lane == 0)
		wasm_v128_store32_lane(out, pixels, 0);
	else if (lane == 1)
		wasm_v128_store32_lane(out, pixels, 1);
	else if (lane == 2)
		wasm_v128_store32_lane(out, pixels, 2);
	else
		wasm_v128_store32_lane(out, pixels, 3);
}
#endif

/* The predictor is what is nearest to left + up - corner. That is the corner
 * if it lies in the middle third of the range between the other two. If not,
 * it is the one at the opposite end, also for ties. If both are equal, they can
 * be at both ends at once. The next pixel waits for this, so as few steps as
 * possible follow each other from `left` on. */
INLINE vec
paeth(vec left, vec up, vec corner)
{
	const vec low = wasm_i16x8_min(left, up), high = wasm_i16x8_max(left, up);
	const vec t = wasm_i16x8_sub(wasm_i16x8_sub(wasm_i16x8_add(corner, wasm_i16x8_add(corner, corner)), up), left);
	const vec above = wasm_i16x8_gt(t, low), below = wasm_i16x8_gt(high, t);
	const vec end = wasm_v128_or(wasm_v128_andnot(low, below), wasm_v128_andnot(high, above));
	return wasm_v128_or(end, wasm_v128_and(corner, wasm_v128_and(above, below)));
}

/* What these filters add to a pixel. Proof: values */
INLINE vec
guess_from(const int filter, vec left, vec up, vec corner PNG_LANE_OF)
PROMISE(
	needs(filter == SUB || filter == AVERAGE || filter == PAETH)
	writes()
	gives(PNG_GUESSED(lane & 7) && PNG_GUESSED((lane & 7) ^ 4))
	gives(!PNG_BYTES_IN(left) || !PNG_BYTES_IN(up) || !PNG_BYTES_IN(corner) || PNG_BYTES_IN(returned))
)
{
	return filter == PAETH ? paeth(left, up, corner) : filter == AVERAGE ? wasm_u16x8_shr(wasm_i16x8_add(left, up), 1) : left;
}

/* From two RGB or RGBA pixels at bytes 0 and 4 to 16-bit BGRA. For RGB, the
 * alpha is garbage until the end. */
INLINE vec
wide_order(void)
{
	return KEPT8(2, -1, 1, -1, 0, -1, 3, -1, 6, -1, 5, -1, 4, -1, 7, -1);
}

/* Which bits occur in the next 16 differences of RGB or RGBA pixels? Proof: values; bytewise */
INLINE vec
any_raw(const uint8_t *p, const int step PNG_PROBE)
PROMISE(
	needs((step == 3 || step == 4) && object(p, 16 * step))
	writes()
	gives(probe < 0 || probe >= 16 * step || !(p[probe] & ~PNG_B(returned, probe % 16)))
)
{
	const vec a = wasm_v128_or(wasm_v128_load(p), wasm_v128_load(p + 16)), b = wasm_v128_load(p + 32);
	return wasm_v128_or(a, step == 4 ? wasm_v128_or(b, wasm_v128_load(p + 48)) : b);
}

/* Once left equals corner, Paeth predicts the pixel above, so a run of
 * zeros copies that row. Average does too when the color stays the same
 * in the upper row and at the start of both rows. Proof: values; bytewise */
INLINE int
predicts_above(const vec *left, const vec *corner, const uint8_t *above, int filter, int both PNG_PROBE)
PROMISE(
	needs(object(left, sizeof(vec)) && object(corner, sizeof(vec)) && object(above, 64) && probe >= -(1 << 20))
	writes()
	gives(!returned || (PNG_LOW(*left) == PNG_LOW(*corner) && PNG_HIGH(*left) == PNG_HIGH(*corner)))
	/* Without Paeth, all pixels above are the same as these: here that is about the first one, this one and the one in front of it. */
	gives(!returned || filter == PAETH || !PNG_IS_BYTE(PNG_LOW(*left)) || (above[PNG_COLUMN] == PNG_LOW(*left) && PNG_SAME_THERE(probe) && PNG_SAME_THERE(probe - 4)))
	gives(!returned || filter == PAETH || !both || !PNG_IS_BYTE(PNG_LOW(*left)) || !PNG_IS_BYTE(PNG_HIGH(*left)) || PNG_LOW(*left) == PNG_HIGH(*left))
)
{
	if (wasm_v128_any_true(wasm_v128_xor(*left, *corner)))
		return 0;
	if (filter == PAETH)
		return 1;
	const vec p = wasm_u8x16_narrow_i16x8(*left, *left);
	const vec pixel = wasm_i32x4_shuffle(p, p, 0, 0, 0, 0);
	if (both && wasm_v128_any_true(wasm_v128_xor(p, pixel)))
		return 0;
	const vec a = wasm_v128_xor(wasm_v128_load(above), pixel);
	const vec b = wasm_v128_xor(wasm_v128_load(above + 16), pixel);
	const vec c = wasm_v128_xor(wasm_v128_load(above + 32), pixel);
	const vec d = wasm_v128_xor(wasm_v128_load(above + 48), pixel);
	return !wasm_v128_any_true(wasm_v128_or(wasm_v128_or(a, b), wasm_v128_or(c, d)));
}

/* Copy 16 pixels, also to the same place. */
INLINE void
copy_pixels(uint8_t *out, const uint8_t *from PNG_LANE_OF)
{
	const vec a = LOAD_WITH(from, lane), b = LOAD_WITH(from + 16, lane - 16);
	const vec c = LOAD_WITH(from + 32, lane - 32), d = LOAD_WITH(from + 48, lane - 48);
	put_16(out, a, b, c, d PNG_PUT_AT(lane, 64));
}

/* The row is right if the lanes for its pixels are, and if the rows stand apart as they have to. */
#define RESTORED_ROW(r, apart, filter, row, up, corner, out) gives(!PNG_LANES(r) || !(apart) || whichever(png_component, 4 * (r)->w, \
	PNG_RESTORES_PIXEL(filter, (r)->step, row, up, corner, out, png_component)))
/* The new rows can't overlap. Only the last one can take the place of the row above. */
#define TWO_APART(r, above, a, b) (PNG_STAND_APART(r, above, a) && PNG_STAND_APART(r, a, b) && ((above) == (b) || PNG_STAND_APART(r, above, b)))
#define TWO_ROWS(r, row, above, a, b, filter) PROMISE( \
	needs(DIRECT(r, row, 2 * r->stride, above) && A_ROW(r, a) && A_ROW(r, b) && ((filter) == PAETH || (filter) == AVERAGE)) \
	writes(bytes(a, 4 * r->w), bytes(b, 4 * r->w)) \
	RESTORED_ROW(r, TWO_APART(r, above, a, b), filter, row, before((above)[png_component]), before((above)[PNG_BEHIND(png_component)]), a) \
	RESTORED_ROW(r, TWO_APART(r, above, a, b), filter, row + r->stride, a[png_component], a[PNG_BEHIND(png_component)], b) \
)

/* Four pixels of RGB or RGBA in another order */
#define NEXT_FOUR(in, order) pick(wasm_v128_load(in), order)
#ifdef CBMC
/* Proof: values; bytewise */
static vec
png_next_four(const uint8_t *in, const vec *order, int step)
PROMISE(
	needs(object(in, 16) && object(order, sizeof(vec)) && (step == 3 || step == 4))
	writes()
	gives(PNG_ORDERED(0) && PNG_ORDERED(1) && PNG_ORDERED(2) && PNG_ORDERED(3))
)
{
	return NEXT_FOUR(in, *order);
}
#undef NEXT_FOUR
#define NEXT_FOUR(in, order) png_next_four(in, &(order), r->step)
#endif

/* Undo Paeth or the average in two rows at the same time. The first one is a pixel
 * ahead, so its last result is already above the next pixel of the second one. This is for the pixels from byte x
 * up to `end`. `left` has the last pixel of each row, and `corner` what is above them, with those of the first row in
 * the low half. Proof: cases PNG_HAS_ABOVE; values; separate; no-tables */
#ifdef CBMC
#define load_pixel(...) PNG_LOOK(__VA_ARGS__)
#define wasm_v128_store32_lane(...) PNG_STORE_PAIR(__VA_ARGS__)
#define wasm_v128_load32_lane(...) PNG_LOOK_BACK(__VA_ARGS__)
#define predicts_above(...) PNG_LOOK_AHEAD(__VA_ARGS__)
#define copy_pixels(...) PNG_COPY_PAIR(__VA_ARGS__)
#endif
INLINE void
pair_up(const PngReader *r, const uint8_t *row, const uint8_t *above, uint8_t *a, uint8_t *b, const int filter, vec *left, vec *corner, int x, const int end PNG_PAIRING)
PROMISE(
	needs(DIRECT(r, row, 2 * r->stride, above) && A_ROW(r, a) && A_ROW(r, b) && (filter == PAETH || filter == AVERAGE))
	needs(object(left, sizeof(vec)) && object(corner, sizeof(vec)) && object(pair, sizeof(PngPair)))
	needs(x >= 0 && x < end && x % 4 == 0 && end <= 4 * r->w && end % 4 == 0)
	needs(PNG_PAIR_LOOKS(r, pair, row, TWO_APART(r, above, a, b)) && PNG_PAIR_IS(pair, filter, above, a, b, x, *left, *corner))
	writes(whole(left), whole(corner), PNG_PAIR_CHANGES(pair), bytes(a + x, end - x), bytes(b + x, end - x))
	gives(PNG_PAIR_IS(pair, filter, above, a, b, end, *left, *corner))
)
{
	const int step = r->step;
	only_proof(const int bytes = 4 * r->w;)
	const uint8_t *in = row + step * (x / 4), *second = in + r->stride;
	const vec wide = wide_order(), opaque = r->opaque;
	only_proof(const int start = x;)
	for (; x < end; x += 4)
	LOOP(
		writes(x, in, second, whole(left), whole(corner), PNG_PAIR_CHANGES(pair), bytes(a + start, end - start), bytes(b + start, end - start))
		keeps(x >= start && x <= end && x % 4 == 0 && together(in, row) && moved(in, row) == PNG_STEPS(r, x / 4))
		keeps(PNG_PAIR_IS(pair, filter, above, a, b, x, *left, *corner))
		keeps(together(second, row) && moved(second, row) == r->stride + moved(in, row))
		lessens(end - x)
	)
	{
		remember(in, row);
		remember(second, row);
		in += step;
		const vec raw = pick(wasm_v128_load32_lane(second, load_pixel(in), 1), wide);
		second += step;
		const vec up = low_halves(wasm_u16x8_extend_low_u8x16(load_pixel(above + x + 4)), *left);
		const vec next = wasm_i8x16_add(raw, guess_from(filter, *left, up, *corner PNG_AT(PNG_COLUMN)));
		const vec done = wasm_v128_or(wasm_u8x16_narrow_i16x8(*left, next), opaque);
		wasm_v128_store32_lane(a + x, done, 0);
		only_proof(PNG_NOTE_BYTES(pair->first, a, x, 4);)
		wasm_v128_store32_lane(b + x, done, 3);
		only_proof(PNG_NOTE_BELOW(pair->other, pair->first, b, x, 4);)
		*corner = up;
		*left = next;
	}
}

/* Are the next 16 pixels of both rows the same as those above? Then copy them. Proof: cases PNG_HAS_ABOVE; values; separate; no-tables */
INLINE int
copy_pair(const PngReader *r, const uint8_t *row, const uint8_t *above, uint8_t *a, uint8_t *b, const int filter, vec *left, vec *corner, const int x PNG_PAIRING)
PROMISE(
	needs(DIRECT(r, row, 2 * r->stride, above) && A_ROW(r, a) && A_ROW(r, b) && (filter == PAETH || filter == AVERAGE))
	needs(object(left, sizeof(vec)) && object(corner, sizeof(vec)) && object(pair, sizeof(PngPair)))
	needs(r->step == 4 && x >= 0 && x % 4 == 0 && x < 4 * r->w - 64)
	needs(PNG_PAIR_LOOKS(r, pair, row, TWO_APART(r, above, a, b)) && PNG_PAIR_IS(pair, filter, above, a, b, x, *left, *corner))
	writes(whole(left), whole(corner), PNG_PAIR_CHANGES(pair), bytes(a, 4 * r->w), bytes(b, 4 * r->w))
	gives(PNG_PAIR_IS(pair, filter, above, a, b, returned ? x + 64 : x, *left, *corner))
)
{
	only_proof(const int bytes = 4 * r->w;)
	const uint8_t *const in = row + x, *const second = in + r->stride;
	if (!predicts_above(left, corner, above + x + 4, filter, 1 PNG_AT(pair->first.k - x - 4)) ||
		wasm_v128_any_true(wasm_v128_or(any_raw(in + 4, 4 PNG_AT(PNG_RAW_FROM(pair->first, 4, x + 4))), any_raw(second, 4 PNG_AT(PNG_RAW_FROM(pair->first, 4, x))))))
		return 0;
	/* The ring can reuse the upper row for b. */
	copy_pixels(a + x, above + x PNG_AT(pair->first.k - x));
	only_proof(PNG_NOTE_BYTES(pair->first, a, x, 64);)
	copy_pixels(b + x, above + x PNG_AT(pair->first.k - x));
	only_proof(PNG_NOTE_BELOW(pair->other, pair->first, b, x, 64);)
	const uint8_t *const next = above + x + 64;
	*left = *corner = wasm_u16x8_extend_low_u8x16(wasm_v128_load32_lane(next - 4, load_pixel(next), 1));
	return 1;
}

/* All pixels of two rows. Proof: cases PNG_HAS_ABOVE; values; separate; no-tables */
INLINE void
undo_two_rows(const PngReader *r, const uint8_t *row, const uint8_t *above, uint8_t *a, uint8_t *b, const int filter)
TWO_ROWS(r, row, above, a, b, filter)
{
	const int bytes = 4 * r->w;
	const vec wide = wide_order();
#ifdef CBMC
	PngPair both = { .first = PNG_WATCH_PIXEL(r, TWO_APART(r, above, a, b), row, above) }, *const pair = &both;
	both.other = PNG_WATCH_PIXEL(r, both.first.k >= 0, row + r->stride, above);
#endif
	vec corner = wasm_u16x8_extend_low_u8x16(load_pixel(above));
	vec left = wasm_i8x16_add(filter == PAETH ? corner : wasm_u16x8_shr(corner, 1), pick(load_pixel(row), wide));
	for (int x = 0; x < bytes;)
	LOOP(
		writes(x, corner, left, PNG_PAIR_CHANGES(pair), bytes(a, bytes), bytes(b, bytes))
		keeps(x >= 0 && x <= bytes && x % 4 == 0)
		keeps(PNG_PAIR_IS(pair, filter, above, a, b, x, left, corner))
		lessens(bytes - x)
	)
	{
		if (r->step == 4 && x + 64 < bytes && copy_pair(r, row, above, a, b, filter, &left, &corner, x PNG_AT(pair)))
			x += 64;
		else {
			const int next = r->step == 4 && x + 64 < bytes ? x + 64 : bytes;
			pair_up(r, row, above, a, b, filter, &left, &corner, x, next PNG_AT(pair));
			x = next;
		}
	}
#ifdef CBMC
	__CPROVER_assert(pair->stored == bytes && !pair->second_out, "both direct rows were written");
#endif
}
#ifdef CBMC
#undef load_pixel
#undef wasm_v128_store32_lane
#undef wasm_v128_load32_lane
#undef predicts_above
#undef copy_pixels
#endif

#ifdef CBMC
#define undo_two_rows(...) PNG_UNDO(4, __VA_ARGS__)
#endif
/* Proof: cases PNG_HAS_ABOVE; separate; no-tables */
STEP void
paeth_rows(const PngReader *r, const uint8_t *row, const uint8_t *above, uint8_t *a, uint8_t *b)
TWO_ROWS(r, row, above, a, b, PAETH)
{
	undo_two_rows(r, row, above, a, b, PAETH);
}

#ifdef CBMC
#undef undo_two_rows
#define undo_two_rows(...) PNG_UNDO(3, __VA_ARGS__)
#endif
/* Proof: cases PNG_HAS_ABOVE; separate; no-tables */
STEP void
average_rows(const PngReader *r, const uint8_t *row, const uint8_t *above, uint8_t *a, uint8_t *b)
TWO_ROWS(r, row, above, a, b, AVERAGE)
{
	undo_two_rows(r, row, above, a, b, AVERAGE);
}
#ifdef CBMC
#undef undo_two_rows
#endif

/* The last pixels of four rows, and what is above them. The first and the third row are in
 * the low halves. Each row is a pixel ahead of the next one, so every pixel above is ready. */
typedef struct { vec left, corner, lower_left, lower_corner; } Stairs;

/* What the loops for four rows need of the reader. They would read it again for each step otherwise: the compiler
 * doesn't know that no pixel is a part of the reader. If some rows have Paeth and others the average, the lanes of
 * the former are set in `paeth`, for the first two rows and for the others. */
typedef struct { int step, bytes; size_t down; vec order, opaque, paeth[2]; } Fixed;

/* In promises: the rows have Paeth or the average, or each has one of these. */
#define PNG_FOUR_FILTER (filter == PAETH || filter == AVERAGE || (filter == MIXED && PNG_KIND_LANES(fixed->paeth)))

/* What the filters of two rows add to a pixel. Proof: values */
INLINE vec
guess_rows(const int filter, vec left, vec up, vec corner, vec has_paeth PNG_LANE_OF)
PROMISE(
	needs((filter == AVERAGE || filter == PAETH || filter == MIXED) && lane >= 0 && lane < 4 && (filter != MIXED || (PNG_KIND_LANE(has_paeth, 0, lane) && PNG_KIND_LANE(has_paeth, 4, lane))))
	writes()
	gives(PNG_GUESSED_AS(filter != MIXED ? filter : PNG_H4(has_paeth, 0, lane) ? PAETH : AVERAGE, lane))
	gives(PNG_GUESSED_AS(filter != MIXED ? filter : PNG_H4(has_paeth, 4, lane) ? PAETH : AVERAGE, lane + 4))
)
{
	if (filter != MIXED)
		return guess_from(filter, left, up, corner PNG_AT(lane));
	return choose16(paeth(left, up, corner), wasm_u16x8_shr(wasm_i16x8_add(left, up), 1), has_paeth);
}

/* The next pixel of each row. That of the first one is below the low or the high half of `above`. Proof: values */
INLINE void
step_down(Stairs *s, vec raw, vec lower_raw, vec above, const int high, const int filter, const Fixed *fixed)
PROMISE(
	needs(object(s, sizeof(Stairs)) && object(fixed, sizeof(Fixed)) && PNG_FOUR_FILTER)
	writes(whole(s))
	gives(PNG_STEPPED(PNG_FILTER_OF(0), s->left, s->corner, 0, raw, before(s->left), before(s->corner), above.h[(high ? 4 : 0) + PNG_COLUMN]))
	gives(PNG_STEPPED(PNG_FILTER_OF(1), s->left, s->corner, 4, raw, before(s->left), before(s->corner), before(s->left).h[PNG_COLUMN]))
	gives(PNG_STEPPED(PNG_FILTER_OF(2), s->lower_left, s->lower_corner, 0, lower_raw, before(s->lower_left), before(s->lower_corner), before(s->left).h[4 + PNG_COLUMN]))
	gives(PNG_STEPPED(PNG_FILTER_OF(3), s->lower_left, s->lower_corner, 4, lower_raw, before(s->lower_left), before(s->lower_corner), before(s->lower_left).h[PNG_COLUMN]))
)
{
	const vec up = high ? wasm_i64x2_shuffle(above, s->left, 1, 2) : low_halves(above, s->left);
	const vec lower_up = wasm_i64x2_shuffle(s->left, s->lower_left, 1, 2);
	s->left = wasm_i8x16_add(raw, guess_rows(filter, s->left, up, s->corner, fixed->paeth[0] PNG_AT(PNG_COLUMN)));
	s->lower_left = wasm_i8x16_add(lower_raw, guess_rows(filter, s->lower_left, lower_up, s->lower_corner, fixed->paeth[1] PNG_AT(PNG_COLUMN)));
	s->corner = up;
	s->lower_corner = lower_up;
}

/* The new rows can't overlap. Each but the first can take the place of the row above. */
#define FOUR_APART(r, above, a, b, c, d) (TWO_APART(r, above, a, b) && TWO_APART(r, above, a, c) && TWO_APART(r, above, a, d) && \
	PNG_STAND_APART(r, b, c) && PNG_STAND_APART(r, b, d) && PNG_STAND_APART(r, c, d))
#define FOUR_ROWS(r, row, above, a, b, c, d, kinds) PROMISE( \
	needs(DIRECT(r, row, 4 * r->stride, above) && A_ROW(r, a) && A_ROW(r, b) && A_ROW(r, c) && A_ROW(r, d)) \
	FOUR_RESTORED(r, row, above, a, b, c, d, kinds) \
)
#define FOUR_RESTORED(r, row, above, a, b, c, d, kinds) \
	writes(whole(r->pixels)) \
	gives(PNG_FOUR_CHANGE(r, before)) \
	RESTORED_ROW(r, FOUR_APART(r, above, a, b, c, d), kinds(0), row, before((above)[png_component]), before((above)[PNG_BEHIND(png_component)]), a) \
	RESTORED_ROW(r, FOUR_APART(r, above, a, b, c, d), kinds(1), row + r->stride, a[png_component], a[PNG_BEHIND(png_component)], b) \
	RESTORED_ROW(r, FOUR_APART(r, above, a, b, c, d), kinds(2), row + 2 * r->stride, b[png_component], b[PNG_BEHIND(png_component)], c) \
	RESTORED_ROW(r, FOUR_APART(r, above, a, b, c, d), kinds(3), row + 3 * r->stride, c[png_component], c[PNG_BEHIND(png_component)], d)
/* The filter of row n: the one of all rows, or what is in front of the row */
#define GIVEN_KIND(n) PNG_KIND_IN(filter, has_paeth, n)
#define ALL_PAETH(n) PAETH
#define ALL_AVERAGE(n) AVERAGE
#define KIND_IN_FRONT(n) (rows[(n) * r->stride] == PAETH ? PAETH : AVERAGE)

#ifdef CBMC
#define load_pixel(...) PNG_SEE(png_load_pixel, __VA_ARGS__, 4)
#define wasm_v128_load(...) PNG_SEE(wasm_v128_load, __VA_ARGS__, 16)
#define put_4(...) PNG_PUT_FOURS(put_4, 16, __VA_ARGS__)
#define put_16(...) PNG_PUT_FOURS(put_16, 64, __VA_ARGS__)
#define wasm_v128_store32_lane(...) PNG_PUT_PIXEL(__VA_ARGS__)
#define predicts_above(...) PNG_SEE_AHEAD(__VA_ARGS__)
#endif
/* Undo Paeth or the average in four rows at the same time. Here, x is the place in the first
 * row, and the others are a pixel behind the one above them. The next functions are the ways to
 * go on from there. */
#define ON_THE_STAIRS(more) \
	needs(DIRECT(r, row, 4 * r->stride, above) && A_ROW(r, a) && A_ROW(r, b) && A_ROW(r, c) && A_ROW(r, d)) \
	needs(object(s, sizeof(Stairs)) && object(stairs, sizeof(PngStairs))) \
	needs(object(fixed, sizeof(Fixed)) && PNG_FIXED(r, fixed) && PNG_FOUR_FILTER) \
	needs(x >= 0 && x % 4 == 0 && (more)) \
	needs(PNG_STAIRS_LOOK(r, stairs, row, FOUR_APART(r, above, a, b, c, d)) && PNG_ON_STAIRS(stairs, *s, above, x, 4 * r->w)) \
	writes(whole(s), PNG_STAIRS_CHANGE(stairs), whole(r->pixels)) \
	gives(PNG_FOUR_CHANGE(r, before))

/* One pixel of each row that has one. That is for the start and the end. Proof: cases PNG_HAS_ABOVE; values; separate; no-tables */
INLINE void
next_pixels(const PngReader *r, const Fixed *fixed, const uint8_t *row, const uint8_t *above, uint8_t *a, uint8_t *b, uint8_t *c, uint8_t *d, const int filter, Stairs *s, const int x PNG_STAIRCASE)
PROMISE(
	ON_THE_STAIRS(x < 4 * r->w + 12)
	needs(PNG_BEFORE_ROWS(*s, x))
	gives(PNG_BEFORE_ROWS(*s, x + 4))
	gives(PNG_ON_STAIRS(stairs, *s, above, x + 4, 4 * r->w))
)
{
	(void) r;
	const int step = fixed->step, bytes = fixed->bytes;
	/* From a pixel to the one that is next in the row below it */
	const size_t down = fixed->down;
	const uint8_t *const in = row + step * (x / 4);
	const vec none = wasm_i32x4_splat(0), wide = wide_order(), opaque = fixed->opaque;
#define PIXEL(k) (x >= 4 * (k) && x < bytes + 4 * (k) ? load_pixel(in + (k) * down) : none)
	const vec raw = zip_low32(PIXEL(0), PIXEL(1)), lower_raw = zip_low32(PIXEL(2), PIXEL(3));
#undef PIXEL
	const vec up = x < bytes ? load_pixel(above + x) : none;
	step_down(s, pick(raw, wide), pick(lower_raw, wide), wasm_u16x8_extend_low_u8x16(up), 0, filter, fixed);
	const vec done = wasm_v128_or(wasm_u8x16_narrow_i16x8(s->left, s->lower_left), opaque);
	if (x < bytes)
		wasm_v128_store32_lane(a + x, done, 0);
	if (x >= 4 && x < bytes + 4)
		wasm_v128_store32_lane(b + x - 4, done, 1);
	if (x >= 8 && x < bytes + 8)
		wasm_v128_store32_lane(c + x - 8, done, 2);
	if (x >= 12)
		wasm_v128_store32_lane(d + x - 12, done, 3);
	only_proof(PNG_NOTE_STAIRS(stairs->steps, x, 4);)
}

/* Are the next 16 pixels of each row the same as those above? Then copy them. Returns the next place. Proof: cases PNG_HAS_ABOVE; values; separate; no-tables */
INLINE int
copy_below(const PngReader *r, const Fixed *fixed, const uint8_t *row, const uint8_t *above, uint8_t *a, uint8_t *b, uint8_t *c, uint8_t *d, const int filter, Stairs *s, const int x PNG_STAIRCASE)
PROMISE(
	ON_THE_STAIRS(x >= 12 && x <= 4 * r->w - 64)
	gives(returned >= x && returned <= 4 * r->w && returned % 4 == 0)
	gives(PNG_ON_STAIRS(stairs, *s, above, returned, 4 * r->w))
)
{
	(void) r;
	const int step = fixed->step;
	only_proof(const int bytes = 4 * r->w;)
	const size_t down = fixed->down;
	const uint8_t *const in = row + step * (x / 4);
	const vec opaque = fixed->opaque, left = s->left, corner = s->corner, lower_left = s->lower_left, lower_corner = s->lower_corner;
	if (!predicts_above(&left, &corner, above + x, filter, 1 PNG_AT(stairs->steps[0].k - x)) ||
		!predicts_above(&lower_left, &lower_corner, above + x, filter, 1 PNG_AT(stairs->steps[0].k - x)) ||
		wasm_v128_any_true(wasm_v128_or(
			wasm_v128_or(any_raw(in, step PNG_AT(PNG_RAW_FROM(stairs->steps[0], step, moved(in, row)))),
				any_raw(in + down, step PNG_AT(PNG_RAW_FROM(stairs->steps[0], step, moved(in, row) - step)))),
			wasm_v128_or(any_raw(in + 2 * down, step PNG_AT(PNG_RAW_FROM(stairs->steps[0], step, moved(in, row) - 2 * step))),
				any_raw(in + 3 * down, step PNG_AT(PNG_RAW_FROM(stairs->steps[0], step, moved(in, row) - 3 * step)))))))
		return x;
	/* The last pixel of each row, and that of the first row at the end. The first three
	 * are the same as above them, so they are also the next ones of the rows below. */
	const vec last = wasm_v128_or(wasm_u8x16_narrow_i16x8(left, lower_left), opaque);
	const vec before = wasm_i32x4_shuffle(last, last, 3, 2, 1, 0);
#define ABOVE(i) wasm_v128_or(PNG_ABOVE_WITH(above + x + 16 * (i), stairs->steps[0].k - x - 16 * (i)), opaque)
	const vec first = ABOVE(0), second = ABOVE(1), third = ABOVE(2), end = ABOVE(3);
#undef ABOVE
	put_16(a + x, first, second, third, end PNG_PUT_AT(stairs->steps[0].k - x, 64));
#define PUT_LATER(row, n, one, two, three, four) \
	put_16(row + x - 4 * (n), wasm_i32x4_shuffle(before, first, one, two, three, four), wasm_i32x4_shuffle(first, second, one, two, three, four), \
		wasm_i32x4_shuffle(second, third, one, two, three, four), wasm_i32x4_shuffle(third, end, one, two, three, four) \
		PNG_PUT_AT(stairs->steps[0].k - x + 4 * (n), 64))
	PUT_LATER(b, 1, 3, 4, 5, 6);
	PUT_LATER(c, 2, 2, 3, 4, 5);
	PUT_LATER(d, 3, 1, 2, 3, 4);
#undef PUT_LATER
	only_proof(PNG_NOTE_STAIRS(stairs->steps, x, 64);)
	s->left = s->corner = wasm_u16x8_extend_low_u8x16(wasm_i32x4_shuffle(end, end, 3, 2, 3, 2));
	s->lower_left = s->lower_corner = wasm_u16x8_extend_low_u8x16(wasm_i32x4_shuffle(end, end, 1, 0, 1, 0));
	return x + 64;
}

/* The next four pixels of four rows, only in vectors. From what each row has in the file, and what is above the first one.
 * Proof: values */
INLINE void
climb(Stairs *s, const vec *in, const vec up, const int filter, const Fixed *fixed, vec *out)
PROMISE(
	needs(object(s, sizeof(Stairs)) && object(in, 4 * sizeof(vec)) && object(out, 4 * sizeof(vec)) && object(fixed, sizeof(Fixed)) && PNG_FOUR_FILTER)
	needs(PNG_IS_BYTE(PNG_LOW(s->left)) && PNG_IS_BYTE(PNG_HIGH(s->left)) && PNG_IS_BYTE(PNG_LOW(s->lower_left)) && PNG_IS_BYTE(PNG_HIGH(s->lower_left)))
	needs(PNG_IS_BYTE(PNG_LOW(s->corner)) && PNG_IS_BYTE(PNG_HIGH(s->corner)) && PNG_IS_BYTE(PNG_LOW(s->lower_corner)) && PNG_IS_BYTE(PNG_HIGH(s->lower_corner)))
	writes(whole(s), bytes(out, 4 * sizeof(vec)))
	gives(PNG_CLIMBS(0, PNG_LOW, left, corner, PNG_LOW(before(s->left)), PNG_LOW(before(s->corner)), PNG_B4(up, 0, PNG_COLUMN), PNG_B4(up, 4, PNG_COLUMN), PNG_B4(up, 8, PNG_COLUMN), PNG_B4(up, 12, PNG_COLUMN)))
	gives(PNG_CLIMBS(1, PNG_HIGH, left, corner, PNG_HIGH(before(s->left)), PNG_HIGH(before(s->corner)), PNG_LOW(before(s->left)), PNG_CLIMBED(0, 0), PNG_CLIMBED(0, 1), PNG_CLIMBED(0, 2)))
	gives(PNG_CLIMBS(2, PNG_LOW, lower_left, lower_corner, PNG_LOW(before(s->lower_left)), PNG_LOW(before(s->lower_corner)), PNG_HIGH(before(s->left)), PNG_CLIMBED(1, 0), PNG_CLIMBED(1, 1), PNG_CLIMBED(1, 2)))
	gives(PNG_CLIMBS(3, PNG_HIGH, lower_left, lower_corner, PNG_HIGH(before(s->lower_left)), PNG_HIGH(before(s->lower_corner)), PNG_LOW(before(s->lower_left)), PNG_CLIMBED(2, 0), PNG_CLIMBED(2, 1), PNG_CLIMBED(2, 2)))
)
{
	const vec raw = zip_low32(in[0], in[1]), more = zip_high32(in[0], in[1]);
	const vec lower_raw = zip_low32(in[2], in[3]), lower_more = zip_high32(in[2], in[3]);
	const vec up_low = wasm_u16x8_extend_low_u8x16(up), up_high = wasm_u16x8_extend_high_u8x16(up);
	step_down(s, wasm_u16x8_extend_low_u8x16(raw), wasm_u16x8_extend_low_u8x16(lower_raw), up_low, 0, filter, fixed);
	const Stairs one = *s;
	step_down(s, wasm_u16x8_extend_high_u8x16(raw), wasm_u16x8_extend_high_u8x16(lower_raw), up_low, 1, filter, fixed);
	const Stairs two = *s;
	step_down(s, wasm_u16x8_extend_low_u8x16(more), wasm_u16x8_extend_low_u8x16(lower_more), up_high, 0, filter, fixed);
	const Stairs three = *s;
	step_down(s, wasm_u16x8_extend_high_u8x16(more), wasm_u16x8_extend_high_u8x16(lower_more), up_high, 1, filter, fixed);
	const vec a_low = wasm_u8x16_narrow_i16x8(one.left, two.left), a_high = wasm_u8x16_narrow_i16x8(three.left, s->left);
	const vec c_low = wasm_u8x16_narrow_i16x8(one.lower_left, two.lower_left), c_high = wasm_u8x16_narrow_i16x8(three.lower_left, s->lower_left);
	out[0] = wasm_v128_or(wasm_i32x4_shuffle(a_low, a_high, 0, 2, 4, 6), fixed->opaque);
	out[1] = wasm_v128_or(wasm_i32x4_shuffle(a_low, a_high, 1, 3, 5, 7), fixed->opaque);
	out[2] = wasm_v128_or(wasm_i32x4_shuffle(c_low, c_high, 0, 2, 4, 6), fixed->opaque);
	out[3] = wasm_v128_or(wasm_i32x4_shuffle(c_low, c_high, 1, 3, 5, 7), fixed->opaque);
}

/* Four pixels of each row. Proof: cases PNG_HAS_ABOVE; values; separate; no-tables */
INLINE void
four_steps(const PngReader *r, const Fixed *fixed, const uint8_t *in, const uint8_t *row, const uint8_t *above, uint8_t *a, uint8_t *b, uint8_t *c, uint8_t *d, const int filter, Stairs *s, const int x PNG_STAIRCASE)
PROMISE(
	ON_THE_STAIRS(x >= 12 && x <= 4 * r->w - 16)
	needs(together(in, row) && moved(in, row) == PNG_STEPS(r, x / 4))
	gives(PNG_ON_STAIRS(stairs, *s, above, x + 16, 4 * r->w))
)
{
	only_proof(const int bytes = 4 * r->w;)
	(void) r, (void) row;
	remember(in, row);
	const size_t down = fixed->down;
	const vec raw[4] = { NEXT_FOUR(in, fixed->order), NEXT_FOUR(in + down, fixed->order), NEXT_FOUR(in + 2 * down, fixed->order), NEXT_FOUR(in + 3 * down, fixed->order) };
	vec out[4];
	climb(s, raw, PNG_ABOVE_WITH(above + x, stairs->steps[0].k - x), filter, fixed, out);
	put_4(a + x, out[0] PNG_PUT_AT(stairs->steps[0].k - x, 16));
	put_4(b + x - 4, out[1] PNG_PUT_AT(stairs->steps[0].k - x + 4, 16));
	put_4(c + x - 8, out[2] PNG_PUT_AT(stairs->steps[0].k - x + 8, 16));
	put_4(d + x - 12, out[3] PNG_PUT_AT(stairs->steps[0].k - x + 12, 16));
	only_proof(PNG_NOTE_STAIRS(stairs->steps, x, 16);)
}

/* As many pixels of each row as possible, up to `end`. Returns the next place. Proof: cases PNG_HAS_ABOVE; values; separate; no-tables */
INLINE int
next_fours(const PngReader *r, const Fixed *fixed, const uint8_t *row, const uint8_t *above, uint8_t *a, uint8_t *b, uint8_t *c, uint8_t *d, const int filter, Stairs *s, int x, const int end PNG_STAIRCASE)
PROMISE(
	ON_THE_STAIRS(x >= 12 && end >= 16 && end <= 4 * r->w && x <= end - 16)
	gives(returned > x && returned <= end && returned % 4 == 0 && returned + 16 > end)
	gives(PNG_ON_STAIRS(stairs, *s, above, returned, 4 * r->w))
)
{
	only_proof(const int start = x, bytes = 4 * r->w;)
	const int step = fixed->step;
	const uint8_t *in = row + step * (x / 4);
	for (; x + 16 <= end; x += 16, in += 4 * step)
	LOOP(
		writes(x, in, whole(s), PNG_STAIRS_CHANGE(stairs), whole(r->pixels))
		keeps(PNG_FOUR_CHANGE(r, entered))
		keeps(x >= start && x <= end && x % 4 == 0 && together(in, row) && moved(in, row) == PNG_STEPS(r, x / 4))
		keeps(PNG_ON_STAIRS(stairs, *s, above, x, bytes))
		lessens(end - x)
	)
	{
		remember(in, row);
		four_steps(r, fixed, in, row, above, a, b, c, d, filter, s, x PNG_AT(stairs));
	}
	return x;
}

/* The next pixels of four rows: one, four or more. Returns the next place. Proof: cases PNG_HAS_ABOVE; values; separate; no-tables */
INLINE int
go_down(const PngReader *r, const Fixed *fixed, const uint8_t *row, const uint8_t *above, uint8_t *a, uint8_t *b, uint8_t *c, uint8_t *d, const int filter, Stairs *s, const int x PNG_STAIRCASE)
PROMISE(
	ON_THE_STAIRS(x < 4 * r->w + 12)
	needs(PNG_BEFORE_ROWS(*s, x))
	gives(returned > x && returned <= 4 * r->w + 12 && returned % 4 == 0)
	gives(PNG_BEFORE_OTHERS(*s, returned))
	gives(PNG_ON_STAIRS(stairs, *s, above, returned, 4 * r->w))
)
{
	const int bytes = fixed->bytes;
	if (x < 12 || x + 16 > bytes) {
		next_pixels(r, fixed, row, above, a, b, c, d, filter, s, x PNG_AT(stairs));
		return x + 4;
	}
	if (x + 64 <= bytes) {
		const int next = copy_below(r, fixed, row, above, a, b, c, d, filter, s, x PNG_AT(stairs));
		if (next > x)
			return next;
	}
	return next_fours(r, fixed, row, above, a, b, c, d, filter, s, x, x + 64 < bytes ? x + 64 : bytes PNG_AT(stairs));
}

/* All pixels of four rows. Proof: cases PNG_HAS_ABOVE; values; separate; no-tables */
INLINE void
undo_four_rows(const PngReader *r, const uint8_t *row, const uint8_t *above,
	uint8_t *a, uint8_t *b, uint8_t *c, uint8_t *d, const int filter, const vec *has_paeth)
PROMISE(
	needs(DIRECT(r, row, 4 * r->stride, above) && A_ROW(r, a) && A_ROW(r, b) && A_ROW(r, c) && A_ROW(r, d))
	needs(filter == PAETH || filter == AVERAGE || filter == MIXED)
	needs(filter == MIXED ? object(has_paeth, 2 * sizeof(vec)) : missing(has_paeth))
	needs(filter != MIXED || PNG_KIND_LANES(has_paeth))
	FOUR_RESTORED(r, row, above, a, b, c, d, GIVEN_KIND)
)
{
	const int bytes = 4 * r->w;
	Fixed numbers = { .step = r->step, .bytes = bytes, .down = r->stride - r->step, .order = r->order, .opaque = r->opaque };
	if (filter == MIXED) {
		numbers.paeth[0] = has_paeth[0];
		numbers.paeth[1] = has_paeth[1];
	}
	const Fixed *const fixed = &numbers;
	const vec none = wasm_i32x4_splat(0);
	Stairs s = { none, none, none, none };
#ifdef CBMC
	PngStairs all = { 0 }, *const stairs = &all;
	all.steps[0] = PNG_WATCH_PIXEL(r, FOUR_APART(r, above, a, b, c, d), row, above);
	all.steps[1] = PNG_WATCH_PIXEL(r, all.steps[0].k >= 0, row + r->stride, above);
	all.steps[2] = PNG_WATCH_PIXEL(r, all.steps[0].k >= 0, row + 2 * r->stride, above);
	all.steps[3] = PNG_WATCH_PIXEL(r, all.steps[0].k >= 0, row + 3 * r->stride, above);
#endif
	for (int x = 0; x < bytes + 12;)
	LOOP(
		writes(x, whole(&s), PNG_STAIRS_CHANGE(stairs), whole(r->pixels))
		keeps(PNG_FOUR_CHANGE(r, entered))
		keeps(x >= 0 && x <= bytes + 12 && x % 4 == 0 && PNG_BEFORE_ROWS(s, x))
		keeps(PNG_ON_STAIRS(stairs, s, above, x, bytes))
		lessens(bytes + 12 - x)
	)
	{
		x = go_down(r, fixed, row, above, a, b, c, d, filter, &s, x PNG_AT(stairs));
	}
#ifdef CBMC
	__CPROVER_assert(PNG_STAIRS(bytes + 12, bytes), "all four rows were written");
#endif
}
#ifdef CBMC
#undef load_pixel
#undef wasm_v128_load
#undef put_4
#undef put_16
#undef wasm_v128_store32_lane
#undef predicts_above
#define undo_four_rows(...) PNG_UNDO_FOUR(4, __VA_ARGS__)
#endif

/* Proof: cases PNG_HAS_ABOVE; separate; no-tables */
STEP void
four_paeth_rows(const PngReader *r, const uint8_t *row, const uint8_t *above, uint8_t *a, uint8_t *b, uint8_t *c, uint8_t *d)
FOUR_ROWS(r, row, above, a, b, c, d, ALL_PAETH)
{
	undo_four_rows(r, row, above, a, b, c, d, PAETH, NULL);
}

#ifdef CBMC
#undef undo_four_rows
#define undo_four_rows(...) PNG_UNDO_FOUR(3, __VA_ARGS__)
#endif
/* Proof: cases PNG_HAS_ABOVE; separate; no-tables */
STEP void
four_average_rows(const PngReader *r, const uint8_t *row, const uint8_t *above, uint8_t *a, uint8_t *b, uint8_t *c, uint8_t *d)
FOUR_ROWS(r, row, above, a, b, c, d, ALL_AVERAGE)
{
	undo_four_rows(r, row, above, a, b, c, d, AVERAGE, NULL);
}
#ifdef CBMC
#undef undo_four_rows
#endif

/* The same if some rows have Paeth, and the others the average. Each one begins with the number of its filter.
 * Proof: cases PNG_HAS_ABOVE; separate; no-tables */
STEP void
four_mixed_rows(const PngReader *r, const uint8_t *rows, const uint8_t *above, uint8_t *a, uint8_t *b, uint8_t *c, uint8_t *d)
PROMISE(
	needs(DIRECT(r, rows, 4 * r->stride + 1, above) && A_ROW(r, a) && A_ROW(r, b) && A_ROW(r, c) && A_ROW(r, d))
	FOUR_RESTORED(r, rows + 1, above, a, b, c, d, KIND_IN_FRONT)
)
{
#define PAETH_LANES(k) wasm_i16x8_splat(-(rows[(k) * r->stride] == PAETH))
	const vec has_paeth[2] = { low_halves(PAETH_LANES(0), PAETH_LANES(1)), low_halves(PAETH_LANES(2), PAETH_LANES(3)) };
#undef PAETH_LANES
	undo_four_rows(r, rows + 1, above, a, b, c, d, MIXED, has_paeth);
}

/* Undo Paeth or the average from byte x up to `end`. `left` is the pixel in front of that, and `corner` the one above it.
 * Proof: cases PNG_HAS_ABOVE; values; separate; no-tables */
INLINE void
chain_up(const PngReader *r, const uint8_t *row, const uint8_t *above, uint8_t *out, const int filter, vec *left, vec *corner, int x, const int end PNG_WATCHING)
PROMISE(
	needs(DIRECT(r, row, r->stride, above) && A_ROW(r, out) && (filter == PAETH || filter == AVERAGE))
	needs(object(left, sizeof(vec)) && object(corner, sizeof(vec)) && object(watch, sizeof(PngWatch)) && PNG_LOOKS_AT(r, *watch, row))
	needs(x >= 0 && x < end && x % 4 == 0 && end <= 4 * r->w && end % 4 == 0 && (watch->k < 0 || PNG_OVER(r, above, out)))
	needs(PNG_WATCHED(*watch, filter, out, x) && PNG_HAS_PIXEL(*watch, x, *left, *corner) && PNG_STILL_ABOVE(*watch, above, x))
	writes(whole(left), whole(corner), watch->left, watch->made, bytes(out + x, end - x))
	gives(PNG_WATCHED(*watch, filter, out, end) && PNG_HAS_PIXEL(*watch, end, *left, *corner) && PNG_STILL_ABOVE(*watch, above, end))
)
{
	const int step = r->step;
	const uint8_t *in = row + step * (x / 4);
	const vec wide = wide_order(), opaque = r->opaque;
	only_proof(const int start = x;)
	for (; x < end; x += 4, in += step)
	LOOP(
		writes(x, in, whole(left), whole(corner), watch->left, watch->made, bytes(out + start, end - start))
		keeps(PNG_WATCHED(*watch, filter, out, x) && PNG_HAS_PIXEL(*watch, x, *left, *corner) && PNG_STILL_ABOVE(*watch, above, x))
		keeps(x >= start && x <= end && x % 4 == 0 && together(in, row) && moved(in, row) == PNG_STEPS(r, x / 4))
		lessens(end - x)
	)
	{
		remember(in, row);
		const vec up = wasm_u16x8_extend_low_u8x16(load_pixel(above + x));
		*left = wasm_i8x16_add(pick(load_pixel(in), wide), guess_from(filter, *left, up, *corner PNG_AT(PNG_COLUMN)));
		*corner = up;
		wasm_v128_store32_lane(out + x, wasm_v128_or(wasm_u8x16_narrow_i16x8(*left, *left), opaque), 0);
		only_proof(PNG_NOTE_BYTES(*watch, out, x, 4);)
	}
}

/* Undo Paeth or the average in one row. Proof: cases PNG_HAS_ABOVE; values; separate; no-tables */
STEP void
chained_row(const PngReader *r, const uint8_t *row, const uint8_t *above, uint8_t *out, int filter)
PROMISE(
	needs(DIRECT(r, row, r->stride, above) && A_ROW(r, out) && (filter == PAETH || filter == AVERAGE))
	writes(bytes(out, 4 * r->w))
	RESTORED_ROW(r, PNG_OVER(r, above, out), filter, row, before(above[png_component]), before(above[PNG_BEHIND(png_component)]), out)
)
{
	const int bytes = 4 * r->w;
	vec left = wasm_i32x4_splat(0), corner = left;
	only_proof(PngWatch watch = PNG_WATCH_PIXEL(r, PNG_OVER(r, above, out), row, above);)
	for (int x = 0; x < bytes;)
	LOOP(
		writes(x, left, corner, watch.left, watch.made, bytes(out, bytes))
		keeps(PNG_WATCHED(watch, filter, out, x) && PNG_HAS_PIXEL(watch, x, left, corner) && PNG_STILL_ABOVE(watch, above, x))
		keeps(x >= 0 && x <= bytes && x % 4 == 0)
		lessens(bytes - x)
	)
	{
		const int next = r->step == 4 && x + 64 <= bytes ? x + 64 : bytes;
		if (r->step == 4 && x + 64 <= bytes && predicts_above(&left, &corner, above + x, filter, 0 PNG_AT(watch.k - x)) &&
			!wasm_v128_any_true(any_raw(row + x, 4 PNG_AT(PNG_RAW_FROM(watch, 4, x))))) {
			copy_pixels(out + x, above + x PNG_AT(watch.k - x));
			only_proof(PNG_NOTE_BYTES(watch, out, x, 64);)
			left = corner = wasm_u16x8_extend_low_u8x16(load_pixel(above + next - 4));
		}
		else
			chain_up(r, row, above, out, filter, &left, &corner, x, next PNG_AT(&watch));
		x = next;
	}
}

/* The four pixels of an unfiltered row. */
#define PLAIN_FOUR(in, out, order, opaque) wasm_v128_store(out, wasm_v128_or(opaque, pick(wasm_v128_load(in), order)))
#ifdef CBMC
/* Check the vector operation on its own. Use addresses here so CBMC
 * reads the same union members in the contract and in the operation.
 * Proof: values; bytewise */
static void
png_plain_four(const uint8_t *in, uint8_t *out, const vec *order, const vec *opaque, int step)
PROMISE(
	needs(object(order, sizeof(vec)) && object(opaque, sizeof(vec)))
	needs(object(in, 16) && object(out, 16) && (step == 3 || step == 4))
	writes(bytes(out, 16))
	gives(every(i, 16, !PNG_LANE(*order, *opaque, step, i) || PNG_PLAIN_VALUE(step, in, out, i)))
)
{
	PLAIN_FOUR(in, out, *order, *opaque);
}
#define plain_four(p, d, ord, mask) png_plain_four(p, d, &(ord), &(mask), r->step)
#else
#define plain_four PLAIN_FOUR
#endif

/* A row without prediction. */
INLINE void
unfiltered_row(const PngReader *r, const uint8_t *row, uint8_t *out)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && r->direct && object(row, r->stride + SLACK) && object(out, 4 * r->w + SLACK))
	writes(PNG_DEST(r, out))
	gives(PNG_PLAIN(r, row, out, 4 * r->w))
)
{
	const int step = 4 * r->step, bytes = 4 * r->w;
	const vec order = r->order, opaque = r->opaque;
	const uint8_t *in = row;
	for (int x = 0; x < bytes; x += 16, in += step)
	LOOP(
		writes(x, in, PNG_DEST(r, out))
		keeps(x >= 0 && x <= bytes + 12 && x % 16 == 0 && together(in, row) && moved(in, row) == PNG_STEPS(r, x / 4))
		keeps(PNG_PLAIN(r, row, out, x))
		lessens(bytes + 12 - x)
	)
	{
		remember(in, row);
		plain_four(in, out + x, order, opaque);
	}
}
#undef plain_four
#undef PLAIN_FOUR

/* A row that was predicted from the one above. Proof: cases PNG_HAS_ABOVE; values; separate; no-tables */
INLINE void
row_below(const PngReader *r, const uint8_t *row, const uint8_t *above, uint8_t *out)
PROMISE(
	needs(DIRECT(r, row, r->stride, above) && A_ROW(r, out))
	writes(PNG_DEST(r, out))
	RESTORED_ROW(r, PNG_OVER(r, above, out), UP, row, before(above[png_component]), before(above[PNG_BEHIND(png_component)]), out)
)
{
	const int step = 4 * r->step, bytes = 4 * r->w;
	const vec order = r->order, opaque = r->opaque;
	const uint8_t *in = row;
#ifdef CBMC
	PngWatch watch = PNG_WATCH_PIXEL(r, PNG_OVER(r, above, out), row, above);
#endif
	for (int x = 0; x < bytes; x += 16, in += step)
	LOOP(
		writes(x, in, watch.left, watch.made, PNG_DEST(r, out))
		keeps(PNG_WATCHED(watch, UP, out, x) && PNG_STILL_ABOVE(watch, above, x))
		keeps(x >= 0 && x <= bytes + 12 && x % 16 == 0 && together(in, row) && moved(in, row) == PNG_STEPS(r, x / 4))
		lessens(bytes + 12 - x)
	)
	{
		remember(in, row);
		put_4(out + x, wasm_v128_or(opaque, wasm_i8x16_add(LOAD_WITH(above + x, watch.k - x), NEXT_FOUR(in, order))) PNG_PUT_AT(watch.k - x, 16));
		only_proof(PNG_NOTE_BYTES(watch, out, x, 16);)
	}
}

/* Four pixels, each of which is the difference to the one before. `left` has the last one of the previous four, in
 * all lanes. Returns the same for these. Proof: values; bytewise */
INLINE vec
put_sums(uint8_t *out, const uint8_t *in, vec left, const vec *order, const vec *opaque PNG_PUTS)
PROMISE(
	needs(size == 16 && object(out, 16) && object(in, 16) && object(order, sizeof(vec)) && object(opaque, sizeof(vec)) && (lane == 3 || lane == 4))
	writes(bytes(out, size))
	gives(PNG_SAME_FOURS(returned))
	gives(PNG_SUMS(lane, PNG_SUM_AT(lane, 0), PNG_SUM_AT(lane, 1), PNG_SUM_AT(lane, 2), PNG_SUM_AT(lane, 3)))
)
{
	const vec zero = wasm_i32x4_splat(0);
	vec v = pick(wasm_v128_load(in), *order);
	v = wasm_i8x16_add(v, wasm_i32x4_shuffle(zero, v, 0, 4, 5, 6));
	v = wasm_i8x16_add(v, wasm_i32x4_shuffle(zero, v, 0, 1, 4, 5));
	v = wasm_i8x16_add(v, left);
	wasm_v128_store(out, wasm_v128_or(v, *opaque));
	return wasm_i32x4_shuffle(v, v, 3, 3, 3, 3);
}

/* The pixels of such a row from byte x on, up to the vector that reaches `end`. Returns where the next one begins.
 * Proof: values; separate; no-tables */
INLINE int
sum_up(const PngReader *r, const uint8_t *row, uint8_t *out, vec *left, int x, const int end PNG_WATCHING)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && r->direct && object(row, r->stride + SLACK) && object(out, 4 * r->w + SLACK))
	needs(object(left, sizeof(vec)) && object(watch, sizeof(PngWatch)) && PNG_LOOKS_AT(r, *watch, row))
	needs(x >= 0 && x < end && x % 16 == 0 && end <= 4 * r->w && (end == 4 * r->w || end % 16 == 0))
	needs(PNG_WATCHED(*watch, SUB, out, x) && PNG_FOUR_TIMES(*watch, *left, x))
	writes(whole(left), watch->left, watch->made, bytes(out + x, 4 * r->w + SLACK - x))
	gives(returned > x && returned >= end && returned < end + 16 && returned % 16 == 0)
	gives(PNG_WATCHED(*watch, SUB, out, returned) && PNG_FOUR_TIMES(*watch, *left, returned))
)
{
	const int step = 4 * r->step;
	const vec order = r->order, opaque = r->opaque;
	const uint8_t *in = row + r->step * (x / 4);
	only_proof(const int start = x;)
	for (; x < end; x += 16, in += step)
	LOOP(
		writes(x, in, whole(left), watch->left, watch->made, bytes(out + start, 4 * r->w + SLACK - start))
		keeps(x >= start && x < end + 16 && x % 16 == 0 && together(in, row) && moved(in, row) == PNG_STEPS(r, x / 4))
		keeps(PNG_WATCHED(*watch, SUB, out, x) && PNG_FOUR_TIMES(*watch, *left, x))
		lessens(end + 16 - x)
	)
	{
		remember(in, row);
		*left = put_sums(out + x, in, *left, &order, &opaque PNG_PUT_AT(r->step, 16));
		only_proof(PNG_NOTE_BYTES(*watch, out, x, 16);)
	}
	return x;
}

/* A row whose pixels were predicted from those to the left. Proof: values; separate; no-tables */
INLINE void
row_behind(const PngReader *r, const uint8_t *row, uint8_t *out)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && r->direct && object(row, r->stride + SLACK) && object(out, 4 * r->w + SLACK))
	writes(PNG_DEST(r, out))
	RESTORED_ROW(r, 1, SUB, row, 0, 0, out)
)
{
	const int bytes = 4 * r->w;
	only_proof(PngWatch watch = PNG_WATCH_PIXEL(r, 1, row, out);)
	/* The last pixel, four times */
	vec left = wasm_i32x4_splat(0);
	for (int x = 0; x < bytes;)
	LOOP(
		writes(x, left, watch.left, watch.made, PNG_DEST(r, out))
		keeps(PNG_WATCHED(watch, SUB, out, x) && PNG_FOUR_TIMES(watch, left, x))
		keeps(x >= 0 && x <= bytes + 12 && x % 16 == 0)
		lessens(bytes + 12 - x)
	)
	{
		const int next = r->step == 4 && x + 64 <= bytes ? x + 64 : bytes;
		if (r->step == 4 && x + 64 <= bytes && !wasm_v128_any_true(any_raw(row + x, 4 PNG_AT(PNG_RAW_FROM(watch, 4, x))))) {
			put_16(out + x, left, left, left, left PNG_PUT_AT(watch.k - x, 64));
			only_proof(PNG_NOTE_BYTES(watch, out, x, 64);)
			x = next;
		}
		else
			x = sum_up(r, row, out, &left, x, next PNG_AT(&watch));
	}
}

#ifdef CBMC
#define chained_row(...) PNG_CHAIN(__VA_ARGS__)
#endif
/* Undo the filter of a row of 8-bit RGB or RGBA, straight to BGRA. Proof: cases PNG_HAS_ABOVE; separate; no-tables */
STEP void
direct_row(const PngReader *r, const uint8_t *row, const uint8_t *above, uint8_t *out, int filter)
PROMISE(
	needs(DIRECT(r, row, r->stride, above) && A_ROW(r, out))
	writes(PNG_DEST(r, out))
	gives(filter != NONE || PNG_PLAIN(r, row, out, 4 * r->w))
	RESTORED_ROW(r, filter >= 0 && filter <= PAETH && PNG_OVER(r, above, out), filter, row, before(above[png_component]),
		before(above[PNG_BEHIND(png_component)]), out)
)
{
	if (filter == UP)
		row_below(r, row, above, out);
	else if (filter == NONE)
		unfiltered_row(r, row, out);
	else if (filter == SUB)
		row_behind(r, row, out);
	else if (filter == PAETH)
		chained_row(r, row, above, out, PAETH);
	else
		chained_row(r, row, above, out, AVERAGE);
}
#ifdef CBMC
#undef chained_row
#endif

/* The samples of the row at this place, or for the next one. There is only room for this
 * one and the one above, and one of their places is always even. */
INLINE uint8_t *
samples(const PngReader *r, unsigned place)
{
	return r->lines + (place & 1 ? r->stride + SLACK : 0);
}

/* What the functions for other samples need. The kernels read some bytes
 * behind them, too. */
#define SAMPLED(r) (object(r, sizeof(PngReader)) && PNG_ROW(r) && !(r)->direct && object((r)->lines, 2 * ((r)->stride + SLACK)))

/* The first n bytes of the restored row are right. */
#define RESTORED(r, filter, in, n) whichever(any_png_place, (int) (n), \
	PNG_RESTORES(filter, (r)->step, in, PNG_LINE(r, (r)->newest), PNG_LINE(r, (r)->newest + 1), any_png_place))
/* The same for any byte of the whole row, with its values in w. A caller needs far less memory for that than for RESTORED. */
#define SEEN_RESTORED(r, filter, in, w) ((w).step == (r)->step && !(w).full && (any_png_place < 0 || any_png_place >= (int) (r)->stride - 1 ? (w).k == -1 : \
	(w).k == any_png_place && (w).raw == (in)[any_png_place] && (w).up == PNG_LINE(r, (r)->newest)[any_png_place] && \
	(w).corner == PNG_LEFT(PNG_LINE(r, (r)->newest), (r)->step, any_png_place)) && \
	PNG_WATCHED(w, filter, PNG_LINE(r, (r)->newest + 1), (int) (r)->stride - 1))

/* Proof: separate */
INLINE void
predict(const PngReader *r, const uint8_t *in, int filter)
PROMISE(
	needs(SAMPLED(r) && r->step == 1 && (filter == SUB || filter == AVERAGE || filter == PAETH) && object(in, r->stride + SLACK))
	writes(PNG_DEST_SAMPLES(r))
	gives(RESTORED(r, filter, in, r->stride - 1))
)
{
	const uint8_t *const above = samples(r, r->newest);
	uint8_t *const out = samples(r, r->newest + 1);
#ifdef CBMC
	PNG_SAMPLED_LINES();
#endif
	const int n = r->stride - 1;
	only_proof(PngWatch watch = PNG_WATCH(any_png_place, n, 1, in, above);)
	int a = 0, c = 0;
	for (int x = 0; x < n; x++)
	LOOP(
		writes(x, a, c, watch.left, watch.made, PNG_DEST_SAMPLES(r))
		keeps(x >= 0 && x <= n && a >= 0 && a < 256 && c >= 0 && c < 256)
		keeps(PNG_WATCHED(watch, filter, out, x) && (x != watch.k || (a == watch.left && c == watch.corner)))
		lessens(n - x)
	)
	{
		const int b = above[x];
		only_proof(const uint32_t next = png_row_restored(filter, in[x], a, b, c);)
		int guess = a;
		if (filter == AVERAGE)
			guess = (a + b) >> 1;
		else if (filter == PAETH) {
			const int low = a < b ? a : b, high = a < b ? b : a, t = 3 * c - a - b;
			guess = t <= low ? high : c;
			guess = t >= high ? low : guess;
		}
		out[x] = a = (in[x] + guess) & 255;
		only_proof(__CPROVER_assert((uint32_t) a == next, "the byte of the definition");)
		only_proof(PNG_NOTE_BYTE(watch, x, a);)
		c = b;
	}
}

/* The same for pixels with 2 to 8 bytes, all of which are done together. Proof: values; separate; no-tables */
INLINE void
predict_pixels(const PngReader *r, const uint8_t *in, int filter)
PROMISE(
	needs(SAMPLED(r) && r->step >= 2 && (filter == SUB || filter == AVERAGE || filter == PAETH) && object(in, r->stride + SLACK))
	writes(PNG_DEST_SAMPLES(r))
	gives(RESTORED(r, filter, in, r->stride - 1))
)
{
	const uint8_t *const above = samples(r, r->newest);
	uint8_t *const out = samples(r, r->newest + 1);
#ifdef CBMC
	PNG_SAMPLED_LINES();
#endif
	const int step = r->step, n = r->stride - 1;
	vec left = wasm_i32x4_splat(0), corner = left;
	only_proof(PngWatch watch = PNG_WATCH(any_png_place, n, step, in, above);)
	for (int x = 0; x < n; x += step)
	LOOP(
		writes(x, left, corner, watch.left, watch.made, PNG_DEST_SAMPLES(r))
		keeps(x >= 0 && x < n + step && PNG_WATCHED(watch, filter, out, x))
		keeps(watch.k < x || watch.k >= x + step || (PNG_H(left, watch.k - x) == watch.left && PNG_H(corner, watch.k - x) == watch.corner))
		keeps(PNG_BYTES_IN(left) && PNG_BYTES_IN(corner))
		lessens(n + step - x)
	)
	{
		const vec up = wasm_u16x8_load8x8(above + x);
		left = wasm_i8x16_add(wasm_u16x8_load8x8(in + x), guess_from(filter, left, up, corner PNG_AT(watch.k - x)));
		corner = up;
		wasm_v128_store64_lane(out + x, wasm_u8x16_narrow_i16x8(left, left), 0);
		only_proof(PNG_NOTE_BYTES(watch, out, x, step);)
	}
}

#ifdef CBMC
#define predict(...) PNG_PREDICT(predict, 0, __VA_ARGS__)
#define predict_pixels(...) PNG_PREDICT(predict_pixels, 1, __VA_ARGS__)
#endif
/* Samples that were predicted from those above. Proof: values; separate; no-tables */
INLINE void
samples_below(const PngReader *r, const uint8_t *in)
PROMISE(
	needs(SAMPLED(r) && object(in, r->stride + SLACK))
	writes(PNG_DEST_SAMPLES(r))
	gives(RESTORED(r, UP, in, r->stride - 1))
)
{
	const uint8_t *const above = samples(r, r->newest);
	uint8_t *const out = samples(r, r->newest + 1);
#ifdef CBMC
	PNG_SAMPLED_LINES();
#endif
	const int n = r->stride - 1;
	only_proof(PngWatch watch = PNG_WATCH(any_png_place, n, r->step, in, above);)
	for (int x = 0; x < n; x += 16)
	LOOP(
		writes(x, watch.left, watch.made, PNG_DEST_SAMPLES(r))
		keeps(x >= 0 && x < n + 16 && PNG_WATCHED(watch, UP, out, x))
		lessens(n + 16 - x)
	)
	{
		put_4(out + x, wasm_i8x16_add(LOAD_WITH(in + x, watch.k - x), LOAD_WITH(above + x, watch.k - x)) PNG_PUT_AT(watch.k - x, 16));
		only_proof(PNG_NOTE_BYTES(watch, out, x, 16);)
	}
}

#ifdef CBMC
#define predict(...) PNG_PREDICT(predict, 0, __VA_ARGS__)
#define predict_pixels(...) PNG_PREDICT(predict_pixels, 1, __VA_ARGS__)
#endif
/* Undo the filter of a row of any samples. Proof: separate */
STEP void
sample_row(const PngReader *r, const uint8_t *in, int filter PNG_WATCHING)
PROMISE(
	needs(SAMPLED(r) && object(in, r->stride + SLACK) && object(watch, sizeof(PngWatch)))
	writes(PNG_DEST_SAMPLES(r), *watch)
	gives(filter < 0 || filter > PAETH || SEEN_RESTORED(r, filter, in, *watch))
)
{
	if (filter == NONE)
		memcpy(samples(r, r->newest + 1), in, r->stride - 1);
	else if (filter == UP)
		samples_below(r, in);
	else if (r->step > 1) {
		if (filter == SUB)
			predict_pixels(r, in, SUB);
		else if (filter == AVERAGE)
			predict_pixels(r, in, AVERAGE);
		else
			predict_pixels(r, in, PAETH);
	}
	else if (filter == SUB)
		predict(r, in, SUB);
	else if (filter == AVERAGE)
		predict(r, in, AVERAGE);
	else
		predict(r, in, PAETH);
#ifdef CBMC
	*watch = PNG_WATCH(any_png_place, (int) r->stride - 1, r->step, in, PNG_LINE(r, r->newest));
	if (watch->k >= 0) {
		watch->made = PNG_LINE(r, r->newest + 1)[watch->k];
		watch->left = PNG_LEFT(PNG_LINE(r, r->newest + 1), r->step, watch->k);
	}
#endif
}
#ifdef CBMC
#undef predict_pixels
#undef predict
#define samples(...) PNG_COLOR_LINE(__VA_ARGS__)
#endif

/* ---- Pixels ---- */

/* In promises: how many pixels are in n bytes */
#define PIXELS_IN(depth, n) ((depth) == 1 ? 8 * (n) : (depth) == 2 ? 4 * (n) : (depth) == 4 ? 2 * (n) : (n))

/* 16 indices with this depth, the first of which are in the upper bits of a byte. Proof: values */
INLINE vec
next_indices(const uint8_t *p, const int depth)
PROMISE(
	needs((depth == 1 || depth == 2 || depth == 4 || depth == 8) && object(p, depth == 8 ? 16 : 8))
	writes()
	gives(PNG_B(returned, PNG_NEXT) == PNG_INDEX(depth, p, PNG_NEXT))
)
{
	if (depth == 8)
		return wasm_v128_load(p);
	vec v = wasm_v128_load64_zero(p);
	v = zip_low8(wasm_u16x8_shr(v, 4), v);
	if (depth < 4)
		v = zip_low8(wasm_u16x8_shr(v, 2), v);
	if (depth < 2)
		v = zip_low8(wasm_u16x8_shr(v, 1), v);
	return wasm_v128_and(v, wasm_i8x16_splat((1 << depth) - 1));
}

/* A table with up to 16 colors: the same byte of all of them in each vector */
typedef struct {
	vec blue, green, red, clear;
} FewColors;

/* Indices without a color are opaque and black. put_few_colors() picks 0 for them, so the
 * last vector has the opposite of alpha. Proof: values */
INLINE void
few_colors(FewColors *k, const uint32_t *table)
PROMISE(
	needs(object(k, sizeof(FewColors)) && object(table, 64))
	writes(whole(k))
	gives(every(i, 16, PNG_FEW(k, i) == PNG_PART_OF_COLOR(PNG_CHANNEL, table[i])))
)
{
	const vec order = wasm_i8x16_const(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
	const vec a = pick(wasm_v128_load(table), order), b = pick(wasm_v128_load(table + 4), order);
	const vec c = pick(wasm_v128_load(table + 8), order), d = pick(wasm_v128_load(table + 12), order);
	const vec low = zip_low32(a, b), high = zip_high32(a, b), low2 = zip_low32(c, d), high2 = zip_high32(c, d);
	*k = (FewColors) { low_halves(low, low2), high_halves(low, low2), low_halves(high, high2), wasm_v128_not(high_halves(high, high2)) };
}

/* Proof: values */
INLINE void
put_few_colors(uint8_t *out, vec indices, const FewColors *k)
PROMISE(
	needs(object(out, 64) && object(k, sizeof(FewColors)))
	writes(bytes(out, 64))
	gives(PNG_B(indices, PNG_NEXT) < 16 ? out[4 * PNG_NEXT + PNG_CHANNEL] == PNG_FEW(k, PNG_B(indices, PNG_NEXT) & 15) :
		PNG_B(indices, PNG_NEXT) < 128 || out[4 * PNG_NEXT + PNG_CHANNEL] == PNG_PART_OF_COLOR(PNG_CHANNEL, 0xff000000))
)
{
	const vec blue = pick(k->blue, indices), green = pick(k->green, indices);
	const vec red = pick(k->red, indices), alpha = wasm_v128_not(pick(k->clear, indices));
	const vec low = zip_low8(blue, green), low2 = zip_low8(red, alpha), high = zip_high8(blue, green), high2 = zip_high8(red, alpha);
	wasm_v128_store(out, zip_low16(low, low2));
	wasm_v128_store(out + 16, zip_high16(low, low2));
	wasm_v128_store(out + 32, zip_low16(high, high2));
	wasm_v128_store(out + 48, zip_high16(high, high2));
}

/* The colors of four of these bytes, from this one on */
INLINE vec
four_colors(uint64_t indices, const int i, const uint32_t *table)
{
#define COLOR(j) (table + (indices >> 8 * (i + j) & 255))
	vec v = wasm_v128_load32_zero(COLOR(0));
	v = wasm_v128_load32_lane(COLOR(1), v, 1);
	v = wasm_v128_load32_lane(COLOR(2), v, 2);
	return wasm_v128_load32_lane(COLOR(3), v, 3);
#undef COLOR
}

/* The colors of 16 bytes, one after the other. Proof: values */
INLINE void
put_colors(uint8_t *out, const vec *indices, const uint32_t *table)
PROMISE(
	needs(object(out, 64) && object(indices, sizeof(vec)) && object(table, 1024))
	writes(bytes(out, 64))
	gives(out[4 * PNG_NEXT + PNG_CHANNEL] == PNG_PART_OF_COLOR(PNG_CHANNEL, table[indices->b[PNG_NEXT]]))
)
{
	const uint64_t first = wasm_i64x2_extract_lane(*indices, 0), second = wasm_i64x2_extract_lane(*indices, 1);
	wasm_v128_store(out, four_colors(first, 0, table));
	wasm_v128_store(out + 16, four_colors(first, 4, table));
	wasm_v128_store(out + 32, four_colors(second, 0, table));
	wasm_v128_store(out + 48, four_colors(second, 4, table));
}

/* The colors of the next 16 indices. If `skip` is set, all of them can be the same one, which is often there many times.
 * Proof: values; separate; no-tables */
INLINE void
look_up_16(const PngReader *r, uint8_t *out, const uint8_t *in, const int depth, const int few, const FewColors *colors, const int skip PNG_SIZE_OF)
PROMISE(
	needs(size == 64 && object(r, sizeof(PngReader)) && object(out, 64) && object(in, depth == 8 ? 16 : 8) && object(colors, sizeof(FewColors)))
	needs((depth == 1 || depth == 2 || depth == 4 || depth == 8) && depth == r->depth && few == (depth < 8 || r->entries <= 16))
	needs(every(i, 16, PNG_FEW(colors, i) == PNG_PART_OF_COLOR(PNG_CHANNEL, r->table[i])))
	writes(bytes(out, size))
	gives(out[4 * PNG_NEXT + PNG_CHANNEL] == PNG_PART_OF_COLOR(PNG_CHANNEL, PNG_FOUND(r, PNG_INDEX(depth, in, PNG_NEXT))))
)
{
	const vec indices = next_indices(in, depth);
	if (few)
		/* Indices behind these tables become negative. */
		put_few_colors(out, depth == 8 ? wasm_v128_or(indices, wasm_i8x16_gt(indices, wasm_i8x16_const_splat(15))) : indices, colors);
	else if (skip && wasm_i8x16_all_true(wasm_i8x16_eq(indices, wasm_i8x16_splat(in[0])))) {
		const vec color = wasm_v128_load32_splat(r->table + in[0]);
		wasm_v128_store(out, color);
		wasm_v128_store(out + 16, color);
		wasm_v128_store(out + 32, color);
		wasm_v128_store(out + 48, color);
	}
	else
		put_colors(out, &indices, r->table);
}

/* What table_row() needs, and what it gives. A small table for 8 bits has no colors for some bytes. */
#define LOOKED_UP(r, out) \
	needs(SAMPLED(r) && r->entries && PNG_PIXELS(r) && A_ROW(r, out)) \
	writes(bytes(out, 4 * (r)->w)) \
	gives(whichever(png_component, 4 * (r)->w, (out)[png_component] == PNG_LOOKED_UP(r, PNG_LINE(r, (r)->newest + 1))))

#ifndef PNG_WHOLE_16
#define PNG_WHOLE_16 (x + 16 <= r->w)
#endif
/* The 16 pixels from x on. If not all of them are in the row, they go to `rest`. Proof: cases PNG_WHOLE_16; separate; no-tables */
INLINE void
look_up_at(const PngReader *r, uint8_t *out, uint8_t *rest, const uint8_t *in, const int depth, const int few, const FewColors *colors, const int x, const int w PNG_SIZE_OF)
PROMISE(
	needs(size == 64 && object(r, sizeof(PngReader)) && PNG_ROW(r) && object(rest, 64) && object(in, depth == 8 ? 16 : 8) && object(colors, sizeof(FewColors)))
	needs(w == r->w && x >= 0 && x < r->w && x % 16 == 0 && (x + 16 <= r->w) == !!PNG_WHOLE_16 && object(out, 4 * r->w))
	needs((depth == 1 || depth == 2 || depth == 4 || depth == 8) && depth == r->depth && few == (depth < 8 || r->entries <= 16))
	needs(every(i, 16, PNG_FEW(colors, i) == PNG_PART_OF_COLOR(PNG_CHANNEL, r->table[i])))
	writes(PNG_WHOLE_16: bytes(out + 4 * x, size); !PNG_WHOLE_16: whole(rest))
	gives((PNG_WHOLE_16 ? out + 4 * x : rest)[4 * PNG_NEXT + PNG_CHANNEL] == PNG_PART_OF_COLOR(PNG_CHANNEL, PNG_FOUND(r, PNG_INDEX(depth, in, PNG_NEXT))))
)
{
	const int all = x + 16 <= w;
	look_up_16(r, all ? out + 4 * x : rest, in, depth, few, colors, all PNG_AT(size));
}

/* The last pixels of a row, less than 16 */
INLINE void
put_rest(uint8_t *out, const uint8_t *rest, int n PNG_LANE_OF)
PROMISE(
	needs(n >= 0 && n <= 60 && object(rest, 64) && object(out, n) && lane >= 0 && lane < 64)
	writes(bytes(out, n))
	gives(lane >= n || out[lane] == rest[lane])
)
{
	memcpy(out, rest, n);
}

/* 16 pixels at a time. Nothing may follow the last ones. Proof: values; separate; no-tables */
INLINE void
look_up_row(const PngReader *r, uint8_t *out, const int depth, const int few)
PROMISE(
	LOOKED_UP(r, out)
	needs(depth == r->depth && few == (depth < 8 || r->entries <= 16))
)
{
	const uint8_t *const in = samples(r, r->newest + 1);
	FewColors colors;
	few_colors(&colors, r->table);
	const int w = r->w, most = w & ~15;
	uint8_t rest[64];
#ifdef CBMC
	const int pixel = png_component >= 0 && png_component < 4 * w ? png_component / 4 : -1;
	const uint32_t index = pixel < 0 ? 0 : png_row_index(depth, in[png_row_place(depth, pixel)], pixel);
	const uint8_t right = PNG_PART_OF_COLOR(PNG_CHANNEL, PNG_FOUND(r, index));
#endif
	for (int x = 0, at = 0; x < w; x += 16, at += 2 * depth)
	LOOP(
		writes(x, at, whole(rest), bytes(out, 4 * r->w))
		keeps(pixel < 0 || pixel >= x || (pixel < most ? out[png_component] : rest[png_component & 63]) == right)
		keeps(x >= 0 && x <= w + 15 && x % 16 == 0 && at == (depth == 8 ? x : depth == 4 ? x / 2 : depth == 2 ? x / 4 : x / 8))
		lessens(w + 15 - x)
	)
		look_up_at(r, out, rest, in + at, depth, few, &colors, x, w PNG_AT(png_size(64)));
	put_rest(out + 4 * most, rest, 4 * (w - most) PNG_AT(png_component & 63));
}

#ifdef CBMC
#define look_up_row(...) PNG_LOOK_UP(__VA_ARGS__)
#endif
STEP void
table_row(const PngReader *r, uint8_t *out)
PROMISE(LOOKED_UP(r, out))
{
	if (r->depth == 1)
		look_up_row(r, out, 1, 1);
	else if (r->depth == 2)
		look_up_row(r, out, 2, 1);
	else if (r->depth == 4)
		look_up_row(r, out, 4, 1);
	else if (r->entries <= 16)
		look_up_row(r, out, 8, 1);
	else
		look_up_row(r, out, 8, 0);
}
#ifdef CBMC
#undef look_up_row
#endif

/* Proof: values; separate; no-tables */
STEP void
sample_pixels(const PngReader *r, uint8_t *out)
PROMISE(
	needs(SAMPLED(r) && !r->entries && r->depth == 8 && PNG_PIXELS(r) && A_ROW(r, out))
	writes(PNG_DEST(r, out))
	gives(!PNG_SAMPLE_LANES(r) || whichever(png_component, 4 * r->w, out[png_component] ==
		(PNG_NO_ALPHA(r) ? 255 : PNG_LINE(r, r->newest + 1)[PNG_SAMPLE_AT(r, png_component)])))
)
{
	const uint8_t *const line = samples(r, r->newest + 1), *in = line;
	const int step = 2 * r->step, bytes = 4 * r->w;
	const vec order = r->order, opaque = r->opaque;
#ifdef CBMC
	const int k = png_component < bytes && PNG_SAMPLE_LANES(r) ? png_component : -1;
	const uint8_t right = k < 0 ? 0 : PNG_NO_ALPHA(r) ? 255 : line[PNG_STEPS(r, k / 4) + png_row_which(r->type, k & 3)];
#endif
	for (int x = 0; x < bytes; x += 8, in += step)
	LOOP(
		writes(x, in, PNG_DEST(r, out))
		keeps(k < 0 || k >= x || out[k] == right)
		keeps(x >= 0 && x <= bytes + 4 && x % 8 == 0 && together(in, line) && moved(in, line) == PNG_STEPS(r, x / 4))
		lessens(bytes + 4 - x)
	)
	{
		remember(in, line);
		wasm_v128_store64_lane(out + x, wasm_v128_or(pick(wasm_v128_load(in), order), opaque), 0);
	}
}

/* The nearest levels for 16-bit samples: v / 257 rounded. With v = 257 * a + b, where
 * a is the upper byte, this is one more than a if b > 128, and one less if b < -128.
 * The upper half of all samples never has the former, and the other half never the latter. Proof: values */
INLINE vec
nearest_levels(vec v)
PROMISE(
	writes()
	gives(PNG_H(returned, png_component & 7) == PNG_NEAREST_LEVEL((uint16_t) PNG_H(v, png_component & 7)))
)
{
	const vec rest = wasm_i16x8_sub(v, wasm_u16x8_shr(v, 8));
	return wasm_u16x8_shr(wasm_i16x8_add(rest, wasm_i16x8_sub(wasm_i16x8_splat(127), wasm_i16x8_shr(v, 15))), 8);
}

/* Samples with 16 bits. Proof: values; separate; no-tables */
STEP void
deep_pixels(const PngReader *r, uint8_t *out)
PROMISE(
	needs(SAMPLED(r) && !r->entries && r->depth == 16 && PNG_PIXELS(r) && A_ROW(r, out))
	writes(PNG_DEST(r, out))
	gives(!PNG_SAMPLE_LANES(r) || whichever(png_component, 4 * r->w, out[png_component] ==
		(PNG_NO_ALPHA(r) ? 255 : PNG_NEAREST_LEVEL(PNG_DEEP(PNG_LINE(r, r->newest + 1), PNG_SAMPLE_AT(r, png_component))))))
)
{
	const uint8_t *const line = samples(r, r->newest + 1);
	const int step = 2 * r->step, bytes = 4 * r->w;
	const vec order = r->order, opaque = r->opaque;
#ifdef CBMC
	const int k = png_component < bytes && PNG_SAMPLE_LANES(r) ? png_component : -1;
	const uint8_t right = k < 0 ? 0 : PNG_NO_ALPHA(r) ? 255 : png_row_level(16, PNG_DEEP(line, PNG_STEPS(r, k / 4) + 2 * png_row_which(r->type, k & 3)));
#endif
	/* Four pixels at a time. The last two can be too far behind the row to read them. Then they
	 * are the first two again. */
	for (int x = 0, at = 0; x < bytes; x += 16, at += 2 * step)
	LOOP(
		writes(x, at, PNG_DEST(r, out))
		keeps(k < 0 || k >= x || out[k] == right)
		keeps(x >= 0 && x <= bytes + 12 && x % 16 == 0 && at == PNG_STEPS(r, x / 4))
		lessens(bytes + 12 - x)
	)
	{
		const uint8_t *const in = line + at, *const next = x + 8 < bytes ? in + step : in;
		const vec a = nearest_levels(pick(wasm_v128_load(in), order));
		const vec b = nearest_levels(pick(wasm_v128_load(next), order));
		put_4(out + x, wasm_v128_or(wasm_u8x16_narrow_i16x8(a, b), opaque) PNG_PUT_AT(k < 0 ? -1 : k - x, 16));
	}
}

/* ---- Gamma values ---- */

/* The level of each sample, if colors between 0 and 1 have to get this power. Level k
 * begins at the sample whose power is in the middle between k - 1 and k. */
static void
gamma_levels(uint8_t *levels, int largest, double power)
PROMISE(
	needs((largest == 255 || largest == 65535) && object(levels, largest + 1))
	writes(whole(levels))
)
{
	int v = 1;
	levels[0] = 0;
	for (int k = 1; k <= 256; k++)
	LOOP(
		writes(k, v, whole(levels))
		keeps(k >= 1 && k <= 257 && v >= 1 && v <= largest + 1)
		lessens(257 - k)
	)
	{
		const double end = k <= 255 ? largest * pow((k - 0.5) / 255, 1 / power) : largest + 1;
		/* A 16-bit table can have long runs, even for a tiny frame.
		 * The first integer outside this level is the ceiling of end. */
		if (v <= largest && v < end) {
			const int next = end > largest ? largest + 1 : (int) ceil(end);
			memset(levels + v, k - 1, next - v);
			v = next;
		}
	}
}

/* The colors of a pixel with 8 bits for each sample */
INLINE uint32_t
corrected(const uint8_t *levels, uint32_t p)
{
	return (p & 0xff000000) | levels[p >> 16 & 255] << 16 | levels[p >> 8 & 255] << 8 | levels[p & 255];
}

/* Correct a row of pixels. Proof: separate */
STEP void
correct_row(const PngReader *r, uint8_t *row)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && r->depth <= 8 && PNG_LEVELS(r) && r->levels != NULL && PNG_PIXELS(r) && A_ROW(r, row))
	writes(bytes(row, 4 * r->w))
	gives(whichever(png_component, 4 * r->w, row[png_component] == (PNG_CHANNEL == 3 ? before(row[png_component]) : r->levels[before(row[png_component])])))
)
{
	const uint8_t *const levels = r->levels;
	const int bytes = 4 * r->w;
#ifdef CBMC
	const int k = png_component < bytes ? png_component : -1;
	const uint8_t old = k < 0 ? 0 : row[k], right = PNG_CHANNEL == 3 ? old : levels[old];
#endif
	for (int x = 0; x < bytes; x += 4)
	LOOP(
		writes(x, bytes(row, bytes))
		keeps(k < 0 || row[k] == (k < x ? right : old))
		keeps(x >= 0 && x <= bytes && x % 4 == 0)
		lessens(bytes - x)
	)
	{
		uint32_t p;
		memcpy(&p, row + x, 4);
		p = corrected(levels, p);
		memcpy(row + x, &p, 4);
	}
}

/* Samples with 16 bits. deep_pixels() has made the pixels, whose alpha is right. Proof: separate */
STEP void
correct_deep_row(const PngReader *r, uint8_t *out)
PROMISE(
	needs(SAMPLED(r) && !r->entries && r->depth == 16)
	needs(PNG_LEVELS(r) && r->levels != NULL && PNG_PIXELS(r) && A_ROW(r, out))
	writes(bytes(out, 4 * r->w))
	gives(whichever(png_component, 4 * r->w, out[png_component] == (PNG_CHANNEL == 3 ? before(out[png_component]) :
		r->levels[PNG_DEEP(PNG_LINE(r, r->newest + 1), PNG_SAMPLE_AT(r, png_component))])))
)
{
	const uint8_t *const levels = r->levels, *const in = samples(r, r->newest + 1);
	const int step = r->step, bytes = 4 * r->w, next = r->type & RGB ? 2 : 0;
#ifdef CBMC
	const int k = png_component < bytes ? png_component : -1;
	const uint8_t old = k < 0 ? 0 : out[k], right = k < 0 ? 0 : PNG_CHANNEL == 3 ? old : levels[PNG_DEEP(in, PNG_SAMPLE_AT(r, k))];
#endif
	for (int x = 0, at = 0; x < bytes; x += 4, at += step)
	LOOP(
		writes(x, at, bytes(out, bytes))
		keeps(k < 0 || out[k] == (k < x ? right : old))
		keeps(x >= 0 && x <= bytes && x % 4 == 0 && at == PNG_STEPS(r, x / 4))
		lessens(bytes - x)
	)
	{
		out[x] = levels[big16(in + at + 2 * next)];
		out[x + 1] = levels[big16(in + at + next)];
		out[x + 2] = levels[big16(in + at)];
	}
}

/* Make the shared levels right for this picture. All frames of an animation need the same
 * ones, but another reader can have changed them since the last part of a file. */
static void
own_levels(const PngReader *r)
PROMISE(
	needs(object(r, sizeof(PngReader)))
	writes(PNG_SHARED)
	gives(shared_gamma == r->gamma && shared_largest == (r->depth == 16 ? 65535 : 255))
)
{
	const int largest = r->depth == 16 ? 65535 : 255;
	if (shared_gamma == r->gamma && shared_largest == largest)
		return;
	shared_gamma = r->gamma;
	shared_largest = largest;
	/* Usual screens show samples with the power 2.2. */
	gamma_levels(shared_levels, largest, 100000 / (r->gamma * 2.2));
}

/* Correct the colors of the pixels in the table. Proof: tables */
static void
correct_table(uint32_t *table, int entries)
PROMISE(
	needs(object(table, 256 * sizeof(uint32_t)) && entries >= 0 && entries <= 256)
	writes(bytes(table, 256 * sizeof(uint32_t)))
	gives(table[PNG_COLOR] == (PNG_COLOR < (uint32_t) entries ? PNG_CORRECTED(shared_levels, before(table[PNG_COLOR])) : before(table[PNG_COLOR])))
)
{
	only_proof(const uint32_t old = table[PNG_COLOR], right = PNG_CORRECTED(shared_levels, old);)
	for (int i = 0; i < entries; i++)
	LOOP(
		writes(i, whole(table))
		keeps(i >= 0 && i <= entries && table[PNG_COLOR] == (PNG_COLOR < (uint32_t) i ? right : old))
		lessens(entries - i)
	)
		table[i] = corrected(shared_levels, table[i]);
}

/* ---- Rows ---- */

/* n of the 8 bytes at p */
INLINE uint64_t
first_bytes(const uint8_t *p, int n)
{
	uint64_t v;
	memcpy(&v, p, 8);
	return v << (64 - 8 * n);
}

/* Hide those of four BGRA pixels that have these colors. The key has them behind a zero. Proof: values; bytewise */
INLINE void
hide_four(uint8_t *p, const vec *key PNG_PROBE PNG_PUTS)
PROMISE(
	needs(object(p, 16) && object(key, sizeof(vec)) && lane >= -(1 << 20) && probe >= -(1 << 20))
	needs(key->w[0] == key->w[1] && key->w[0] == key->w[2] && key->w[0] == key->w[3] && !key->b[0])
	needs(size == 16)
	writes(bytes(p, size))
	PNG_FOUR_HIDDEN(gives, lane, before)
	PNG_FOUR_HIDDEN(gives, probe, before)
)
{
	const vec v = wasm_v128_load(p), same = wasm_i32x4_eq(wasm_i32x4_shl(v, 8), *key);
	wasm_v128_store(p, wasm_v128_andnot(v, wasm_i32x4_shl(same, 24)));
}

/* Pixels with the samples of the key are transparent. This is for a direct row. Some behind the row can belong to the next one, where this happens again.
 * Proof: values; separate; no-tables */
STEP void
hide_colors(const PngReader *r, uint8_t *row)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && r->direct && PNG_PIXELS(r) && A_ROW(r, row))
	writes(PNG_DEST(r, row))
	PNG_HIDES(gives, r, row, 4 * r->w, 0, 1, before)
	PNG_HIDES(gives, r, row, SLACK, 4u * r->w, 0, before)
	/* The last one of those is to the left of a byte that stays. */
	gives(png_component < SLACK || png_component >= SLACK + 4 || PNG_CHANNEL == 3 ||
		row[4u * r->w + png_component - 4] == before(row[4u * r->w + png_component - 4]))
)
{
	const int bytes = 4 * r->w;
	const vec key = wasm_i32x4_splat((uint32_t) r->key[0] << 24 | r->key[1] << 16 | r->key[2] << 8);
#ifdef CBMC
	PngHidden mine = PNG_HIDDEN(row, bytes, 0), next = PNG_HIDDEN(row, SLACK, bytes);
	const int last = png_component >= SLACK && png_component < SLACK + 4 && PNG_CHANNEL != 3 ? bytes + png_component - 4 : -1;
	const uint8_t old = last < 0 ? 0 : row[last];
#endif
	for (int x = 0; x < bytes; x += 16)
	LOOP(
		writes(x, PNG_DEST(r, row))
		keeps(PNG_HIDING(r, mine, row, x) && PNG_HIDING(r, next, row, x) && (last < 0 || row[last] == old))
		keeps(x >= 0 && x <= bytes + 12 && x % 16 == 0)
		lessens(bytes + 12 - x)
	)
		hide_four(row + x, &key PNG_AT((last < 0 ? next.k : last + 4) - x) PNG_PUT_AT(mine.k - x, 16));
}

/* The same for pixels that come from samples. Proof: values; separate; no-tables */
STEP void
hide_samples(const PngReader *r, uint8_t *row)
PROMISE(
	needs(SAMPLED(r) && !r->entries && r->step <= 6 && PNG_PIXELS(r) && A_ROW(r, row))
	writes(bytes(row, 4 * r->w))
	gives(whichever(png_component, 4 * r->w, row[png_component] == (PNG_CHANNEL == 3 &&
		PNG_HAS_SAMPLES(r, PNG_LINE(r, r->newest + 1) + PNG_STEPS(r, png_component / 4)) ? 0 : before(row[png_component]))))
)
{
	const uint8_t *const line = samples(r, r->newest + 1);
	const int step = r->step, bytes = 4 * r->w;
	const uint64_t key = first_bytes(r->key, step);
#ifdef CBMC
	const int k = png_component < bytes ? png_component : -1;
	const uint8_t old = k < 0 ? 0 : row[k], right = PNG_CHANNEL == 3 && k >= 0 && PNG_HAS_SAMPLES(r, line + PNG_STEPS(r, k / 4)) ? 0 : old;
#endif
	WIDE_LOOP
	for (int x = 0, at = 0; x < bytes; x += 4, at += step)
	LOOP(
		writes(x, at, bytes(row, bytes))
		keeps(k < 0 || row[k] == (k < x ? right : old))
		keeps(x >= 0 && x <= bytes && x % 4 == 0 && at == PNG_STEPS(r, x / 4))
		lessens(bytes - x)
	)
		if (first_bytes(line + at, step) == key)
			row[x + 3] = 0;
}

#ifdef CBMC
#undef samples
#endif
/* A row of the canvas or the ring. None begins behind the last one. Proof: products */
INLINE uint8_t *
pixel_row(const PngReader *r, unsigned i)
PROMISE(
	needs(object(r, sizeof(PngReader)) && r->full_w >= 1 && r->full_w <= MOST_SOURCE && PNG_PIXELS(r))
	writes()
	gives(points(returned, PNG_PIXEL_AT(r, i)))
)
{
	const size_t at = i * r->pixel_stride;
	return r->pixels + (at < r->last ? at : r->last);
}

#define NEXT_PLACE(r) ((r)->waiting ? (r)->newest + 1 : (r)->direct ? !(r)->newest : ~(r)->newest & 1)
#ifdef CBMC
/* Facts for the next proof: a later row begins at least one row behind. */
static void
png_in_order(uint32_t a, uint32_t b, uint32_t size)
PROMISE(
	needs(a <= 1 << 14 && b <= 1 << 14 && (size <= 1 << 16 || (b <= 2 * PNG_ROWS && size <= MOST_ROW_STRIDE)))
	writes()
	gives(a > b || (PRODUCT(a, size) <= PRODUCT(b, size) && PRODUCT(b, size) <= 1u << 30))
	gives(a >= b || PRODUCT(a, size) + size <= PRODUCT(b, size))
	gives(a + 1 != b || PRODUCT(a, size) + size == PRODUCT(b, size))
)
{
	if (a > b)
		return;
	(void) rows_product(a, size);
	(void) rows_product(b, size);
	(void) rows_product(b - a, size);
	adds_up(a, b - a, b, size);
}

/* The next places are apart as the filters need it, if they are in the ring, or if the picture still has so many rows:
 * PngStore.lean says that. This function does nothing. */
static void
png_places_apart(const PngReader *r)
PROMISE(
	needs(object(r, sizeof(PngReader)) && r->w >= 1 && r->w <= r->full_w && PNG_PLACES(r) && PNG_PIXELS(r) && object(r->zeros, 4 * r->full_w + SLACK))
	writes()
	gives(!PNG_HAVE_PLACE(r, 1) || PNG_STAND_APART(r, PNG_ABOVE(r), PNG_NEXT_ROW(r, 0)))
	gives(!PNG_HAVE_PLACE(r, 2) || PNG_NEXT_APART(r, PNG_NEXT_ROW(r, 0), PNG_NEXT_ROW(r, 1)))
	gives(r->w < 4 || !PNG_HAVE_PLACE(r, 4) || PNG_FOUR_NEXT_APART(r))
)
{
	if (!PNG_HAVE_PLACE(r, 1))
		return;
	const uint32_t size = r->pixel_stride, last = r->ring ? PNG_ROWS - 1 : r->full_h - 1, above = r->newest, next = NEXT_PLACE(r);
	png_in_order(above, last, size);
	for (uint32_t i = 0; i < 4; i++) {
		if (next + i > last)
			return;
		png_in_order(next + i, last, size);
		png_in_order(next + i, above, size);
		png_in_order(above, next + i, size);
		if (next + i < last)
			png_in_order(next + i, next + i + 1, size);
	}
}
#endif

/* The place of the next row. The ring can begin again if nothing waits. But the last row has
 * to stay, and the next one gets the other place for samples. */
INLINE unsigned
next_place(const PngReader *r)
{
	return NEXT_PLACE(r);
}

/* Can the next two rows be decoded together, once their data is there? */
INLINE int
in_pairs(const PngReader *r)
{
	return r->direct && r->window[r->row] >= AVERAGE && r->left >= 2 * r->stride;
}

#ifdef CBMC
#define sample_row(...) PNG_SAMPLE(__VA_ARGS__)
#define table_row(...) PNG_COLORS(table_row, PNG_HAS_TABLE, __VA_ARGS__)
#define deep_pixels(...) PNG_COLORS(deep_pixels, !PNG_HAS_TABLE && r->depth == 16, __VA_ARGS__)
#define sample_pixels(...) PNG_COLORS(sample_pixels, !PNG_HAS_TABLE && r->depth != 16, __VA_ARGS__)
#define correct_row(...) PNG_CORRECT(correct_row, 0, __VA_ARGS__)
#define correct_deep_row(...) PNG_CORRECT(correct_deep_row, 1, __VA_ARGS__)
#define hide_samples(...) PNG_HIDE_SAMPLES(__VA_ARGS__)
#ifndef PNG_HAS_TABLE
#define PNG_HAS_TABLE (r->entries)
#endif
#endif
/* The next row of samples, and its pixels. Proof: cases PNG_HAS_TABLE; values; separate */
INLINE void
paint_row(const PngReader *r, const uint8_t *in, uint8_t *out, const int filter)
PROMISE(
	needs(SAMPLED(r) && PNG_KEY(r) && PNG_LEVELS(r) && PNG_PIXELS(r) && A_ROW(r, out) && object(in, r->stride + SLACK))
	needs(!r->entries == !PNG_HAS_TABLE)
	writes(PNG_DEST(r, out), PNG_DEST_SAMPLES(r))
)
{
#ifdef CBMC
	int sampled = 0, painted = 0, adjusted = 0, hidden = 0;
	PngWatch sample = { 0 };
	const int k = png_component >= 0 && png_component < 4 * r->w ? png_component : -1;
#endif
	sample_row(r, in, filter);
	if (r->entries)
		table_row(r, out);
	else if (r->depth == 16) {
		deep_pixels(r, out);
		if (r->levels)
			correct_deep_row(r, out);
	}
	else {
		sample_pixels(r, out);
		if (r->levels)
			correct_row(r, out);
	}
	if (r->keyed)
		hide_samples(r, out);
#ifdef CBMC
	__CPROVER_assert(sampled && painted && adjusted == (!r->entries && r->levels) && hidden == !!r->keyed, "one row of samples became pixels, with any color correction and key");
	if (filter >= 0 && filter <= PAETH)
		__CPROVER_assert(SEEN_RESTORED(r, filter, in, sample), "the samples come from the file, and from those to their left and above");
	if (k >= 0 && (r->entries || PNG_SAMPLE_LANES(r)))
		__CPROVER_assert(out[k] == PNG_PAINTED(r, PNG_LINE(r, r->newest + 1)), "a color comes from its sample, or from the palette");
#endif
}
#ifdef CBMC
#undef hide_samples
#undef correct_deep_row
#undef correct_row
#undef sample_pixels
#undef deep_pixels
#undef table_row
#undef sample_row
#endif

#ifdef CBMC
#define direct_row(...) PNG_ONE(__VA_ARGS__)
#define average_rows(...) PNG_TWO(average_rows, 0, __VA_ARGS__)
#define paeth_rows(...) PNG_TWO(paeth_rows, 1, __VA_ARGS__)
#define hide_colors(...) PNG_HIDE(__VA_ARGS__)
#define paint_row(...) PNG_PAINT(__VA_ARGS__)
/* Only direct rows can come in pairs. So a proof about others has nothing to say about pairs. */
#ifndef PNG_IS_DIRECT
#define PNG_IS_DIRECT (r->direct)
#define PNG_DECODED (r->direct ? returned : 1)
#elif PNG_IS_DIRECT && PNG_OTHER_WAY
#define PNG_DECODED 2
#else
#define PNG_DECODED 1
#endif
/* The other way is a pair of direct rows, or a palette for a row of samples. */
#define PNG_IS_PAIR(r) ((r)->window[(r)->row] >= AVERAGE && (r)->left >= 2 * (r)->stride && (r)->out - (r)->row >= 2 * (r)->stride && \
	!((r)->ring && NEXT_PLACE(r) == PNG_ROWS - 1) && (r)->window[(r)->row + (r)->stride] == (r)->window[(r)->row])
#ifndef PNG_OTHER_WAY
#define PNG_OTHER_WAY (r->direct ? PNG_IS_PAIR(r) : r->entries != 0)
#endif
#else
#define PNG_OBSERVER
#endif
/* Decode the next row, or two of them at the same time. Returns how many. Unknown
 * filters are the same as one of the others. Proof: cases PNG_IS_DIRECT PNG_OTHER_WAY PNG_HAS_ABOVE; values; separate; no-tables */
STEP int
decode_rows(const PngReader *r PNG_OBSERVER)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && PNG_KEY(r) && PNG_LEVELS(r) && PNG_WINDOW(r) && PNG_LINES(r) && PNG_PIXELS(r))
	needs(r->left >= r->stride && r->out - r->row >= r->stride)
	needs(PNG_PLACES(r) && PNG_ROOM_FOR(r, PNG_BATCH_SIZE(r)))
	needs(!PNG_PARTIAL(r))
	needs(!r->direct == !PNG_IS_DIRECT && !r->y == !PNG_HAS_ABOVE)
	needs(PNG_IS_DIRECT ? PNG_IS_PAIR(r) == !!PNG_OTHER_WAY : !r->entries == !PNG_OTHER_WAY)
	needs(object(restored, sizeof(PngRestored)))
	writes(*restored, whole(r->pixels); r->lines != NULL: PNG_DEST_SAMPLES(r))
	gives(returned == PNG_DECODED)
	gives(PNG_ROOM_FOR(r, PNG_DECODED))
	gives(PNG_RESTORED(r, restored, PNG_DECODED, before))
	gives(PNG_PRESERVES(r, returned, before))
	gives(!r->direct || r->keyed || r->window[r->row] != NONE ||
		PNG_PLAIN(r, r->window + r->row + 1, PNG_PIXEL_AT(r, NEXT_PLACE(r)), 4 * r->w))
	gives(PNG_DECODED < 2 || (r->direct && r->window[r->row] >= 3 && r->left >= 2 * r->stride &&
		r->out - r->row >= 2 * r->stride && !(r->ring && NEXT_PLACE(r) == PNG_ROWS - 1)))
)
{
#ifdef CBMC
	const uint8_t *const raw = r->window + r->row;
	const unsigned slot = png_next_slot(r);
	uint8_t *const target = PNG_PIXEL_AT(r, slot);
	PngRestored made = { .calls = restored->calls };
	png_places_apart(r);
	PNG_NOTE_PLACE(PNG_ABOVE(r));
#endif
	const uint8_t *const row = r->window + r->row, *const in = row + 1;
	const int filter = row[0];
	const unsigned place = next_place(r);
	uint8_t *const out = pixel_row(r, place);
	int rows = 1;
	if (r->direct) {
		const uint8_t *const above = r->y ? pixel_row(r, r->newest) : r->zeros;
		if (filter >= AVERAGE && r->left >= 2 * r->stride && r->out - r->row >= 2 * r->stride &&
			!(r->ring && place == PNG_ROWS - 1) && row[r->stride] == filter) {
			if (filter == PAETH)
				paeth_rows(r, in, above, out, pixel_row(r, place + 1));
			else
				average_rows(r, in, above, out, pixel_row(r, place + 1));
			rows = 2;
		}
		else
			direct_row(r, in, above, out, filter);
		if (r->keyed) {
			hide_colors(r, out);
			if (rows > 1)
				hide_colors(r, pixel_row(r, place + 1));
		}
	}
	else
		paint_row(r, in, out, filter);
#ifdef CBMC
	__CPROVER_assert(made.rows == rows &&
		made.corrected == (!r->direct && !r->entries && r->levels) && made.keyed == (r->keyed ? rows : 0),
		"each decoded slot received its pixels and any color correction and key");
	*restored = made;
	/* A row comes from its bytes and the one above. */
	if (PNG_IS_DIRECT && k >= 0 && filter <= PAETH && PNG_LANES(r) && PNG_HAVE_PLACE(r, rows)) {
		PNG_CHECK_ROW(0, out, up, corner);
		if (rows > 1)
			PNG_CHECK_BELOW(1, PNG_PIXEL_AT(r, place + 1), out);
	}
#endif
	return rows;
}
#undef PNG_OBSERVER
#ifdef CBMC
#undef paint_row
#undef hide_colors
#undef paeth_rows
#undef average_rows
#undef direct_row
#endif

/* The same key for four rows. What hide_colors() does behind a row happens again in the next one. Proof: values; separate; no-tables */
INLINE void
hide_rows(const PngReader *r, uint8_t *a, uint8_t *b, uint8_t *c, uint8_t *d)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && r->direct && PNG_PIXELS(r) && A_ROW(r, a) && A_ROW(r, b) && A_ROW(r, c) && A_ROW(r, d))
	writes(whole(r->pixels))
	gives(PNG_KEEPS_BYTE(r->pixels, r->last + 4 * r->full_w, PNG_IN_DEST(r, a) || PNG_IN_DEST(r, b) || PNG_IN_DEST(r, c) || PNG_IN_DEST(r, d), before))
	PNG_HIDDEN_ROW(r, a, before)
	PNG_HIDDEN_ROW(r, b, before)
	PNG_HIDDEN_ROW(r, c, before)
	PNG_HIDDEN_ROW(r, d, before)
)
{
	hide_colors(r, a);
	hide_colors(r, b);
	hide_colors(r, c);
	hide_colors(r, d);
}

#ifdef CBMC
#define four_average_rows(...) PNG_FOUR(four_average_rows, 0, __VA_ARGS__)
#define four_paeth_rows(...) PNG_FOUR(four_paeth_rows, 1, __VA_ARGS__)
#define four_mixed_rows(...) PNG_FOUR_MIXED(four_mixed_rows, __VA_ARGS__)
#define hide_rows(...) PNG_HIDE_FOUR(__VA_ARGS__)
#ifndef PNG_IS_PAETH
#define PNG_IS_PAETH (r->window[r->row] == PAETH)
#endif
#ifndef PNG_HAS_KEY
#define PNG_HAS_KEY (r->keyed)
#endif
#else
#define PNG_BATCH
#endif
/* Decode the next four rows at the same time, if all of them are there and have Paeth or the average.
 * They need places next to each other. Three pixels or less are too few to
 * start with, and hide_colors() would change more than one of the next rows.
 * Proof: cases PNG_IS_PAETH PNG_HAS_KEY PNG_HAS_ABOVE; no-tables; values; separate */
STEP int
decode_four(const PngReader *r PNG_BATCH)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && PNG_KEY(r) && PNG_WINDOW(r) && PNG_PIXELS(r) && PNG_PLACES(r))
	needs(object(r->zeros, 4 * r->full_w + SLACK))
	needs(r->direct && r->left >= r->stride && r->out - r->row >= r->stride && r->window[r->row] >= AVERAGE)
	needs(!r->again && object(batch, sizeof(PngBatch)))
	needs((r->window[r->row] == PAETH) == !!PNG_IS_PAETH && !r->keyed == !PNG_HAS_KEY && !r->y == !PNG_HAS_ABOVE)
	writes(*batch, whole(r->pixels))
	gives(!returned || (r->left >= 4 * r->stride && r->out - r->row >= 4 * r->stride && PNG_ROOM_FOR_FOUR(r) && r->window[r->row] >= AVERAGE))
	gives(PNG_FOUR_STORED(r, batch, returned, before))
)
{
	const uint8_t *const row = r->window + r->row, *const in = row + 1;
	const size_t stride = r->stride;
	const unsigned place = next_place(r);
	if (r->w < 4 || r->left < 4 * stride || r->out - r->row < 4 * stride || (r->ring && place > PNG_ROWS - 4) ||
		row[stride] < AVERAGE || row[2 * stride] < AVERAGE || row[3 * stride] < AVERAGE)
		return 0;
	const uint8_t *const above = r->y ? pixel_row(r, r->newest) : r->zeros;
	uint8_t *const a = pixel_row(r, place), *const b = pixel_row(r, place + 1);
	uint8_t *const c = pixel_row(r, place + 2), *const d = pixel_row(r, place + 3);
#ifdef CBMC
	const unsigned slot = png_next_slot(r);
	int restored = 0, hidden = 0;
	png_places_apart(r);
	const int filter = row[0];
	PNG_NOTE_PLACE(above);
#endif
	if (row[stride] != row[0] || row[2 * stride] != row[0] || row[3 * stride] != row[0])
		four_mixed_rows(r, row, above, a, b, c, d);
	else if (row[0] == PAETH)
		four_paeth_rows(r, in, above, a, b, c, d);
	else
		four_average_rows(r, in, above, a, b, c, d);
	if (r->keyed)
		hide_rows(r, a, b, c, d);
#ifdef CBMC
	__CPROVER_assert(restored == 4 && hidden == (r->keyed ? 4 : 0), "each of the four rows received its pixels and the key");
	if (k >= 0 && filter <= PAETH && PNG_LANES(r) && PNG_HAVE_PLACE(r, 4)) {
		PNG_CHECK_ROW(0, a, up, corner);
		PNG_CHECK_BELOW(1, b, a);
		PNG_CHECK_BELOW(2, c, b);
		PNG_CHECK_BELOW(3, d, c);
	}
#endif
	return 1;
}
#ifdef CBMC
#undef four_average_rows
#undef four_paeth_rows
#undef four_mixed_rows
#undef hide_rows
#endif

/* Are these 64 bytes different? Proof: values; bytewise */
INLINE int
differ(const uint8_t *a, const uint8_t *b)
PROMISE(
	needs(object(a, 64) && object(b, 64))
	writes()
	gives(returned || every(i, 64, a[i] == b[i]))
)
{
	const vec first = wasm_v128_xor(wasm_v128_load(a), wasm_v128_load(b));
	const vec second = wasm_v128_xor(wasm_v128_load(a + 16), wasm_v128_load(b + 16));
	const vec third = wasm_v128_xor(wasm_v128_load(a + 32), wasm_v128_load(b + 32));
	const vec last = wasm_v128_xor(wasm_v128_load(a + 48), wasm_v128_load(b + 48));
	return wasm_v128_any_true(wasm_v128_or(wasm_v128_or(first, second), wasm_v128_or(third, last)));
}

/* Equal at an arbitrary byte, including in a final overlapping block.
 * Proof: z3 */
INLINE int
same_bytes(const uint8_t *a, const uint8_t *b, size_t n)
PROMISE(
	needs(n >= 1 && n <= 131073 && object(a, n) && object(b, n))
	writes()
	gives(!returned || PNG_SAME(a, b, n))
)
{
	size_t i = 0;
	for (; i + 64 <= n; i += 64)
	LOOP(writes(i) keeps(i <= n && i % 64 == 0 && PNG_SAME(a, b, i)) lessens(n - i))
		if (differ(a + i, b + i))
			return 0;
	if (n >= 64)
		return !differ(a + n - 64, b + n - 64);
	int all = 0;
	for (; i < n; i++)
	LOOP(writes(i, all) keeps(i <= n && (all || PNG_SAME(a, b, i))) lessens(n - i))
		all |= any_at(a + i) ^ any_at(b + i);
	return !all;
}

/* Is it certain that the next row is the same as the one above it? Its filter can add nothing
 * to that, or it has the same data and a filter that doesn't look at it. */
STEP int
repeats(const PngReader *r)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && PNG_WINDOW(r) && object(r->zeros, 4 * r->full_w + SLACK))
	needs(r->left >= r->stride && r->out - r->row >= r->stride)
	writes()
	gives(!returned || PNG_REPEAT(r, r->window + r->row))
)
{
	const uint8_t *const row = r->window + r->row;
	if (!r->y || r->depth == 16 || r->again == PNG_AGAIN)
		return 0;
	if (row[0] == UP)
		return same_bytes(row + 1, r->zeros, r->stride - 1);
	return row[0] <= SUB && r->row >= r->stride && same_bytes(row, row - r->stride, r->stride);
}

/* Should the next row wait for the three behind it, because one of four takes far less time than a single one?
 * There is room for them: the window isn't full, or what stays in it when it moves is only the history. Proof: any-loads */
INLINE int
waits_for_four(const PngReader *r)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && PNG_WINDOW(r))
	needs(r->direct && r->window[r->row] >= AVERAGE)
	writes()
	gives(!returned || PNG_FOUR_WAIT(r))
)
{
	const uint8_t *const row = r->window + r->row;
	const size_t stride = r->stride, have = r->out - r->row;
	if (have >= 4 * stride || r->left < 4 * stride || (r->out >= r->end && 4 * stride > ZLIB_HISTORY))
		return 0;
	/* Those that are already there have the average or Paeth, too. */
	return (have <= stride || any_at(row + stride) >= AVERAGE) && (have <= 2 * stride || any_at(row + 2 * stride) >= AVERAGE) &&
		(have <= 3 * stride || any_at(row + 3 * stride) >= AVERAGE);
}

#ifdef CBMC
/* Appending up to four rows to a batch consumes exactly that many
 * strides. For a large stride, even the batch just before crossing
 * 16384 rows would be larger than a window. As in lines.h, do the
 * multiplication in this proof only.
 * Proof: products */
static void
png_strides(size_t stride)
PROMISE(
	needs(stride <= 131073)
	writes()
	gives(!PRODUCT(0, stride) && PRODUCT(1, stride) == stride && PRODUCT(2, stride) == 2 * stride && PRODUCT(4, stride) == 4 * stride)
	gives(stride < 8192 || (PRODUCT(16381, stride) > 1 << 19 && PRODUCT(16382, stride) > 1 << 19 &&
		PRODUCT(16383, stride) > 1 << 19 && PRODUCT(16384, stride) > 1 << 19))
)
{
	(void) stride;
}

#define repeats(...) PNG_REPEATS(__VA_ARGS__)
#define decode_rows(...) PNG_DECODE(__VA_ARGS__)
#define decode_four(...) PNG_DECODE_FOUR(__VA_ARGS__)
#ifndef PNG_IN_RING
#define PNG_IN_RING (r->ring)
#endif
#endif
/* Finish the rows which are decompressed, until the ring is full. The resizer gets a row only
 * once if others follow that are the same. Proof: cases PNG_IN_RING; no-tables; separate */
static int
complete_rows(PngReader *r PNG_BATCH)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && PNG_KEY(r) && PNG_LEVELS(r) && PNG_WINDOW(r) && PNG_LINES(r) && PNG_PIXELS(r))
	needs(PNG_PLACES(r) && PNG_STREAM(r) && PNG_BLANK(r))
	needs(object(batch, sizeof(PngBatch)) && !r->ring == !PNG_IN_RING)
	writes(*batch, r->row, r->left, r->y, r->newest, r->waiting, r->again, r->said, whole(r->pixels); IF_ANY(r->lines))
	gives(PNG_FILLED(r) && r->row + r->left == before(r->row) + before(r->left) && PNG_GOES_ON(r, before))
	gives(PNG_STAYS(r, before))
	gives(PNG_PROCESSED(r, before))
	gives(PNG_APPENDED(r, before))
	gives(PNG_COPIES(r, before))
	gives(PNG_IDLE(r, before))
	gives(PNG_LAST_STORE(r, batch, before))
	gives(!r->ring || returned || before(r->left) < r->stride || r->left >= r->stride)
	gives(!r->ring || returned != RING_FULL || before(r->left) >= r->stride)
	gives((returned == RING_FULL && PNG_FULL(r) && PNG_NEEDS_DRAIN(r)) || (!returned && PNG_AWAIT(r)))
)
{
#ifdef CBMC
	const unsigned initial_y = r->y;
	batch->wrote = 0;
#endif
	while (r->left >= r->stride && r->out - r->row >= r->stride)
	LOOP(
		writes(*batch, r->row, r->left, r->y, r->newest, r->waiting, r->again, r->said, whole(r->pixels); IF_ANY(r->lines))
		keeps(PNG_FILLED(r) && r->row + r->left == entered(r->row) + entered(r->left) && PNG_GOES_ON(r, entered))
		keeps(!r->ring || entered(r->left) < r->stride || r->left >= r->stride)
		keeps(PNG_STAYS(r, entered))
		keeps(PNG_PROCESSED(r, entered))
		keeps(PNG_APPENDED(r, entered))
		keeps(PNG_COPIES(r, entered))
		keeps(PNG_IDLE(r, entered))
		keeps(PNG_LAST_STORE(r, batch, entered))
		lessens(r->left)
	)
	{
		int rows = 1;
		if (r->ring && !r->interlaced && repeats(r))
			r->again++;
		else {
			const int pairs = in_pairs(r);
			const int more = !pairs ? 0 : r->w >= 4 && r->left >= 4 * r->stride ? 3 : 1;
			if (r->again || (r->ring && r->waiting && r->newest + more >= PNG_ROWS - 1))
				return RING_FULL;
			if (pairs && (r->out - r->row < 2 * r->stride || waits_for_four(r)))
				return 0;
			rows = pairs && decode_four(r) ? 4 : decode_rows(r);
			r->newest = next_place(r) + rows - 1;
			r->waiting += rows;
		}
		const size_t bytes = rows == 4 ? 4 * r->stride : rows == 2 ? 2 * r->stride : r->stride;
#ifdef CBMC
		png_strides(r->stride);
		adds_up(r->y - initial_y, rows, r->y - initial_y + rows, r->stride);
#endif
		r->row += bytes;
		r->left -= bytes;
		r->y += rows;
#ifdef CBMC
		__CPROVER_assert(PNG_SAYS(r), "only the rows just decoded or copied were consumed");
#endif
		if (r->ring && r->left < r->stride)
			return RING_FULL;
	}
	return 0;
}
#undef PNG_BATCH
#ifdef CBMC
#undef decode_rows
#undef decode_four
#undef repeats
#endif

#ifdef CBMC
#define memmove(...) PNG_MOVE(__VA_ARGS__)
#endif
/* Make room in the window. The history and the incomplete row stay.
 * Proof: z3 */
static void
keep_history(PngReader *r)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_WINDOW(r))
	writes(r->row, r->out, r->said, whole(r->window))
	gives(PNG_FILLED(r) && r->out - r->row == before(r->out) - before(r->row))
	gives(PNG_RETAINED(r->window, (uint32_t) any_png_byte - before(r->said.gone), before(r->out), r->out, before(r->window[PNG_SOUGHT(r)])))
	gives(r->said.gone == before(r->said.gone) + (before(r->out) - r->out))
	gives(r->out == (before(r->out) - before(r->row) > ZLIB_HISTORY ? before(r->out) - before(r->row) :
		before(r->out) > ZLIB_HISTORY ? ZLIB_HISTORY : before(r->out)))
)
{
#ifdef CBMC
	const size_t skip = PNG_FROM(r), position = r->row, end = r->out;
	int moved_window = 0;
#endif
	const size_t from = r->out - r->row > ZLIB_HISTORY ? r->row : r->out > ZLIB_HISTORY ? r->out - ZLIB_HISTORY : 0;
	memmove(r->window, r->window + from, r->out - from);
	r->row -= from;
	r->out -= from;
#ifdef CBMC
	r->said = png_says_slide(r->said);
	__CPROVER_assert(moved_window && PNG_SAYS(r) && r->row + skip == position && r->out + skip == end, "move both positions with the window");
#endif
}
#ifdef CBMC
#undef memmove
#define complete_rows(...) PNG_COMPLETE(__VA_ARGS__)
#define keep_history(...) PNG_HISTORY(__VA_ARGS__)
#define zlib_read(...) PNG_INFLATE(__VA_ARGS__)
#endif

/* Read image data, whose first r->fed bytes are done. Returns 0 if it needs more
 * of it, or has all rows. Proof: no-tables */
static int
read_pixels(PngReader *r, const uint8_t *data, size_t size)
PROMISE(
	needs(object(r, sizeof(PngReader)) && r->pixels != NULL)
	PNG_STARTED(needs, r, 1)
	needs(PNG_PLACES(r))
	needs(r->fed <= size && size <= ZLIB_MOST && object(data, size))
	needs(r->left < r->stride || PNG_IN_PART(r, size))
	needs(!r->broken)
	writes(r->fed, r->broken, PNG_CHANGES(r); IF_ANY(r->lines))
	gives((returned == 422) == (r->broken != 0))
	gives(PNG_FILLED(r) && PNG_GOES_ON(r, before))
	gives(PNG_STREAM(r) && PNG_SHOWN(r) && PNG_IDLE(r, before))
	gives(returned || PNG_AWAIT(r))
	gives(ZLIB_STATE(r->z) && PNG_WRITTEN(r))
	gives(returned == 422 || before(r->left) < r->stride || PNG_IN_PART(r, size))
	gives(returned != RING_FULL || before(r->left) >= r->stride)
	gives((r->fed == before(r->fed) || r->fed == size) && (returned || r->fed == size || r->left < r->stride))
	gives(!r->ring || returned == RING_FULL || before(r->left) < r->stride || r->left >= r->stride)
	gives(!returned || returned == 422 || (returned == RING_FULL && PNG_FULL(r)))
)
{
	for (;;)
	LOOP(
		writes(r->fed, r->broken, PNG_CHANGES(r); IF_ANY(r->lines))
		keeps(!r->broken && PNG_FILLED(r) && r->fed <= size && PNG_GOES_ON(r, entered))
		keeps(PNG_STREAM(r) && PNG_SHOWN(r) && PNG_IDLE(r, entered))
		keeps(r->fed == entered(r->fed) || r->fed == size)
		keeps(!r->ring || entered(r->left) < r->stride || r->left >= r->stride)
		keeps(ZLIB_STATE(r->z) && PNG_WRITTEN(r))
		keeps(entered(r->left) < r->stride || PNG_IN_PART(r, size))
		lessens(size - r->fed, r->left, r->left + ZLIB_OVER - (r->out - r->row))
	)
	{
#ifdef CBMC
		const size_t first_fed = r->fed;
		int checked = 0, offered = 0;
#endif
		const int status = complete_rows(r);
#ifdef CBMC
		__CPROVER_assert(checked && first_fed == r->fed, "completing rows consumes no compressed input");
#endif
		/* Like other programs, ignore more data than the rows need. There are
		 * some which cut a picture by changing only its height. */
		if (status || r->left < r->stride || r->fed == size)
			return status;
		if (r->out >= r->end)
			keep_history(r);
		const size_t last = r->row + r->left;
		const int result = zlib_read(r->z, data + r->fed, size - r->fed, r->window, &r->out, last < r->end ? last : r->end);
		if (result == ZLIB_ERROR || (result == ZLIB_END && r->out < last))
			return 422;
		if (result == ZLIB_MORE)
			r->fed = size;
#ifdef CBMC
		__CPROVER_assert(offered && r->fed == (result == ZLIB_MORE ? size : first_fed), "advance only on MORE");
#endif
	}
}
#ifdef CBMC
#undef zlib_read
#undef keep_history
#undef complete_rows
#endif

/* ---- Chunks in front of the image data ---- */

/* In promises: a reader in front of the first one, and behind it */
#define NO_COLORS(r) (!(r)->entries && !(r)->keyed && !(r)->gamma)
#define INFO(r) (object(r, sizeof(PngReader)) && (r)->pos > 8 && PNG_HEADER(r))
/* The status for a header with n bytes, for another chunk, and at the first image data */
#define HEADER_STATUS(data, n) ((n) != 13 || !PNG_TYPE((data)[9]) || !PNG_FITS((data)[9], (data)[8]) ? 422 : \
	PNG_NUMBER(data, 0) > MOST_SOURCE || PNG_NUMBER(data, 4) > MOST_SOURCE ? 413 : !PNG_NUMBER(data, 0) || !PNG_NUMBER(data, 4) ? 422 : 0)
#define CHUNK_STATUS(chunk, n) (PNG_NUMBER(chunk, 4) == PNG_NAMED_ACTL && ((n) != 8 || PNG_NUMBER(chunk, 8) != 1) ? 416 : 0)
#define IMAGE_STATUS(r) ((r)->type == PALETTE && !(r)->entries ? 422 : (r)->moving && !(r)->framed ? 416 : 0)
/* What read_info() says at a chunk: more of it has to come, it's in the wrong place, or it has a status. */
#define INFO_STATUS(r, chunk, there) (PNG_LENGTH(chunk) > CHUNK_LIMIT || (PNG_NUMBER(chunk, 4) == IHDR) != ((r)->pos == 8) ? 422 : \
	PNG_IS_DATA(chunk) ? IMAGE_STATUS(r) : PNG_LENGTH(chunk) > (there) - EMPTY_CHUNK ? 422 : \
	(r)->pos == 8 ? HEADER_STATUS((chunk) + 8, PNG_LENGTH(chunk)) : CHUNK_STATUS(chunk, PNG_LENGTH(chunk)))

/* The gray with the number that a proof looks at */
#define GRAY_COLOR(depth) (0xff000000 + 0x010101 * PNG_COLOR * (depth == 1 ? 255 : depth == 2 ? 85 : 17))
static int
read_image_header(PngReader *r, const uint8_t *data, uint32_t n)
PROMISE(
	needs(object(r, sizeof(PngReader)) && NO_COLORS(r) && n <= CHUNK_LIMIT && object(data, n))
	needs(PNG_BARE(r))
	writes(r->w, r->h, r->depth, r->type, r->interlaced, r->alpha, r->entries, bytes(r->table, sizeof(r->table)), r->knows)
	gives(returned ? NO_COLORS(r) : PNG_HEADER(r))
	gives(returned || ((uint32_t) r->w == PNG_NUMBER(data, 0) && (uint32_t) r->h == PNG_NUMBER(data, 4)))
	gives(returned == HEADER_STATUS(data, n) && (returned || (PNG_KNOWN(r) && r->knows.at == 33)))
)
{
	/* The sum of all depths for a type */
	static const uint8_t depths[7] = { 31, 0, 24, 15, 24, 0, 24 };
	if (n != 13)
		return 422;
	const uint32_t w = big32(data), h = big32(data + 4);
	const int depth = data[8], type = data[9];
	if (type > RGBA || !(depth & depths[type]) || depth & (depth - 1))
		return 422;
	if (w > MOST_SOURCE || h > MOST_SOURCE)
		return 413;
	if (!w || !h)
		return 422;
	r->w = w;
	r->h = h;
	r->depth = depth;
	r->type = type;
	r->interlaced = data[12] & 1;
	r->alpha = type == GRAY_ALPHA || type == RGBA;
	if (type == GRAY && depth < 8) {
		r->entries = 1 << depth;
		for (int i = 0; i < r->entries; i++)
		LOOP(
			writes(i, bytes(r->table, sizeof(r->table)))
			keeps(i >= 0 && i <= r->entries && ((int) PNG_COLOR >= i || r->table[PNG_COLOR] == GRAY_COLOR(depth)))
			lessens(r->entries - i)
		)
			r->table[i] = 0xff000000 | i * (255 / (r->entries - 1)) * 0x010101;
	}
#ifdef CBMC
	r->knows = png_info_begin(data);
#endif
	return 0;
}

/* How many colors there are for indices, and the one that a proof looks at */
#define COLORS(r, n) ((n) / 3 < 1u << (r)->depth ? (n) / 3 : 1u << (r)->depth)
#define COLOR_FROM(data) (0xff000000 + 65536u * (data)[3 * PNG_COLOR] + 256u * (data)[3 * PNG_COLOR + 1] + (data)[3 * PNG_COLOR + 2])
static int
read_palette(PngReader *r, const uint8_t *data, uint32_t n)
PROMISE(
	needs(INFO(r) && n <= CHUNK_LIMIT && object(data, n))
	writes(r->entries, bytes(r->table, sizeof(r->table)))
	gives(PNG_HEADER(r) && returned == 0)
	gives(r->type == PALETTE || (r->entries == before(r->entries) && r->table[PNG_COLOR] == before(r->table[PNG_COLOR])))
	gives(r->type != PALETTE || ((uint32_t) r->entries == COLORS(r, n) &&
		r->table[PNG_COLOR] == (PNG_COLOR < COLORS(r, n) ? COLOR_FROM(data) : 0xff000000)))
)
{
	/* For other types, this is only a suggestion. */
	if (r->type != PALETTE)
		return 0;
	const int count = n / 3 < 1u << r->depth ? n / 3 : 1u << r->depth;
	/* All other indices are black, like in libpng. */
	for (int i = 0; i < 256; i++)
	LOOP(
		writes(i, bytes(r->table, sizeof(r->table)))
		keeps(i >= 0 && i <= 256 && ((int) PNG_COLOR >= i || r->table[PNG_COLOR] == 0xff000000))
		lessens(256 - i)
	)
		r->table[i] = 0xff000000;
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, bytes(r->table, sizeof(r->table)))
		keeps(i >= 0 && i <= count && r->table[PNG_COLOR] == ((int) PNG_COLOR >= i ? 0xff000000 : COLOR_FROM(data)))
		lessens(count - i)
	)
		r->table[i] = 0xff000000 | data[3 * i] << 16 | data[3 * i + 1] << 8 | data[3 * i + 2];
	r->entries = count;
	return 0;
}

/* Whether such a chunk counts, the color that a proof looks at with its new alpha, and a sample of the transparent pixel */
#define HIDES(r, had_alpha, n) (!(had_alpha) && ((r)->type == PALETTE ? (n) != 0 : (n) == ((r)->type == RGB ? 6 : 2)))
#define HIDDEN_COLOR(r, data, n, old) ( \
	(r)->type == PALETTE ? PNG_COLOR < (n) && PNG_COLOR < (uint32_t) (r)->entries ? ((old) & 0xffffff) + 16777216u * (data)[PNG_COLOR] : (old) : \
	(r)->entries && PNG_COLOR == ((data)[1] & (uint32_t) ((r)->entries - 1)) ? (old) & 0xffffff : (old))
#define KEY_FROM(r, data) ((uint32_t) ((r)->depth == 16 ? 256u * (data)[2 * PNG_KEY_PLACE] : 0) + (data)[2 * PNG_KEY_PLACE + 1])

/* Like other programs, ignore this chunk if it has another size, or if the
 * pixels have their own alpha. */
static void
read_transparency(PngReader *r, const uint8_t *data, uint32_t n)
PROMISE(
	needs(INFO(r) && n <= CHUNK_LIMIT && object(data, n))
	writes(r->alpha, r->keyed, bytes(r->key, sizeof(r->key)), bytes(r->table, sizeof(r->table)))
	gives(PNG_HEADER(r))
	gives(r->alpha == (HIDES(r, before(r->alpha), n) ? 1 : before(r->alpha)))
	gives(r->table[PNG_COLOR] == (HIDES(r, before(r->alpha), n) ? HIDDEN_COLOR(r, data, n, before(r->table[PNG_COLOR])) : before(r->table[PNG_COLOR])))
	gives(HIDES(r, before(r->alpha), n) && r->type != PALETTE && !r->entries ?
		r->keyed == 1 && (PNG_KEY_PLACE >= n / 2 || PNG_KEYED(r) == KEY_FROM(r, data)) :
		r->keyed == before(r->keyed) && r->key[PNG_KEY_PLACE] == before(r->key[PNG_KEY_PLACE]) &&
			r->key[2 * PNG_KEY_PLACE] == before(r->key[2 * PNG_KEY_PLACE]) && r->key[2 * PNG_KEY_PLACE + 1] == before(r->key[2 * PNG_KEY_PLACE + 1]))
)
{
	if (r->alpha || (r->type == PALETTE ? !n : n != (r->type == RGB ? 6 : 2)))
		return;
	if (r->type == PALETTE)
		/* There can be more colors than indices, also here. */
		for (uint32_t i = 0; i < n && i < (uint32_t) r->entries; i++)
		LOOP(
			writes(i, bytes(r->table, sizeof(r->table)))
			keeps(i <= n && i <= (uint32_t) r->entries && r->table[PNG_COLOR] == (PNG_COLOR >= i ? entered(r->table[PNG_COLOR]) :
				(entered(r->table[PNG_COLOR]) & 0xffffff) + 16777216u * data[PNG_COLOR]))
			lessens(n - i)
		)
			r->table[i] = (r->table[i] & 0xffffff) | (uint32_t) data[i] << 24;
	else if (r->entries)
		r->table[data[1] & (r->entries - 1)] &= 0xffffff;
	else {
		/* The samples of the color, which has 16 bits for each */
		r->keyed = 1;
		if (r->depth == 16)
			memcpy(r->key, data, n);
		else
			for (uint32_t i = 0; i < n / 2; i++)
			LOOP(
				writes(i, bytes(r->key, sizeof(r->key)))
				keeps(i <= n / 2 && (PNG_KEY_PLACE >= i || r->key[PNG_KEY_PLACE] == data[2 * PNG_KEY_PLACE + 1]))
				lessens(n / 2 - i)
			)
				r->key[i] = data[2 * i + 1];
	}
	r->alpha = 1;
}

/* Zero, or a gamma that changes the colors. Like libpng, ignore those which differ
 * by up to 5% from 1 / 2.2, and absurd ones. */
static int
useful_gamma(uint32_t gamma)
{
	return (gamma >= 1000 && gamma < 43182) || (gamma > 47847 && gamma <= 10000000) ? gamma : 0;
}

/* Where the compressed data of an iCCP chunk begins: behind the name of the profile, and how it
 * is compressed. Returns 0 if one of them is wrong. */
static size_t
profile_data(const uint8_t *data, size_t n)
PROMISE(
	needs(n <= ZLIB_MOST && object(data, n))
	writes(profile_says.name)
	gives(profile_says.name <= 80 && profile_says.name <= n && (PNG_PLACE >= profile_says.name || data[PNG_PLACE]))
	gives(profile_says.name == 80 || profile_says.name == n || !data[profile_says.name])
	gives(returned == (profile_says.name && profile_says.name < 80 && profile_says.name + 2 < n && !data[profile_says.name + 1] ? profile_says.name + 2 : 0))
)
{
	size_t at = 0;
	while (at < n && at < 80 && data[at])
	LOOP(
		writes(at)
		keeps(at <= 80 && at <= n && (PNG_PLACE >= at || data[PNG_PLACE]))
		lessens(80 - at)
	)
		at++;
	only_proof(profile_says.name = at;)
	return at == 0 || at == 80 || at + 2 >= n || data[at + 1] ? 0 : at + 2;
}

/* Is this the start of a profile for such samples? Its header says how large it is and which
 * samples it is for. A table follows, with 12 bytes for each part of the profile. */
static int
is_profile(int type, const uint8_t *start, size_t had)
PROMISE(
	needs(object(start, 132 + ZLIB_SLACK) && had <= 132 + ZLIB_OVER)
	writes()
	gives(!returned == !PROFILE_COUNTS(type & RGB, start, had))
)
{
	const size_t size = big32(start);
	return had >= 132 && had <= size && big32(start + 16) == (type & RGB ? TYPE('R', 'G', 'B', ' ') : TYPE('G', 'R', 'A', 'Y')) &&
		big32(start + 36) == TYPE('a', 'c', 's', 'p') && big32(start + 128) <= (size - 132) / 12;
}

#ifdef CBMC
#define zlib_read(...) PNG_READ_PROFILE(__VA_ARGS__)
#define is_profile(...) PNG_IS_PROFILE(__VA_ARGS__)
#define save_profile(...) PNG_SAVE_PROFILE(__VA_ARGS__)
#endif
int
png_read_profile(Image *img, int type, const uint8_t *data, size_t n, int *gamma)
{
#ifdef CBMC
	profile_says = (PngProfileSays) { 0 };
#endif
	const size_t at = profile_data(data, n);
	only_proof(profile_says.begins = at; __CPROVER_assert(at == png_info_compressed(data, n, profile_says.name), "the stream begins where the definition says");)
	if (!at || (!(type & RGB) && !*gamma))
		return 0;
	const uint8_t *const part = data + at;
	n -= at;
	uint8_t start[132 + ZLIB_SLACK], *profile = NULL;
	ZlibReader *const z = zlib_new();
	if (!z)
		return 413;
	int status = 0;
	size_t had = 0;
	const int result = zlib_read(z, part, n, start, &had, 132);
	if ((result == ZLIB_FULL || result == ZLIB_END) && is_profile(type, start, had)) {
		const size_t size = big32(start);
		/* Even a profile we can't keep overrides gAMA. Its header is enough. */
		if (!(type & RGB) || size > MOST_PROFILE)
			*gamma = 0;
		else if (!(profile = malloc(size + 1 + ZLIB_SLACK)))
			status = 413;
		else {
			memcpy(profile, start, had);
			if (zlib_read(z, part, n, profile, &had, size + 1) == ZLIB_END && had == size) {
				*gamma = 0;
				if (save_profile(img, profile, size))
					status = 413;
			}
		}
	}
	free(profile);
	zlib_free(z);
	return status;
}
#ifdef CBMC
#undef zlib_read
#undef is_profile
#undef save_profile
#endif

static int
read_info_chunk(PngReader *r, const uint8_t *chunk, uint32_t n)
PROMISE(
	needs(INFO(r) && PNG_INFO(r) && PNG_TOLD(r) && n <= CHUNK_LIMIT && object(chunk, n + EMPTY_CHUNK))
	writes(PNG_INFO_CHANGES(r))
	gives(PNG_HEADER(r) && PNG_PROFILE(r, returned ? r->pos : r->pos + 8 + n))
	gives(r->w == before(r->w) && r->h == before(r->h))
	gives(returned == CHUNK_STATUS(chunk, n) && PNG_KNOWN(r) && r->knows.at == (returned ? r->pos : r->pos + EMPTY_CHUNK + n))
)
{
	const uint8_t *const data = chunk + 8;
	const uint32_t type = chunk_type(chunk);
#ifdef CBMC
	if (!png_info_refuses(PNG_NUMBER(chunk, 4), data, n))
		r->knows = png_info_chunk(r->knows, PNG_NUMBER(chunk, 4), data, n);
#endif
	if (type == PLTE)
		return read_palette(r, data, n);
	if (type == TRNS)
		read_transparency(r, data, n);
	else if (type == ICCP && !r->profile_size) {
		r->profile = r->pos + 8;
		r->profile_size = n;
	}
	else if (type == SRGB)
		r->known |= n == 1 && data[0] <= 3;
	else if (type == GAMA && n == 4)
		r->gamma = useful_gamma(big32(data));
	else if (type == ACTL) {
		/* The only frame can be this picture. */
		if (n != 8 || big32(data) != 1)
			return 416;
		r->moving = 1;
	}
	else if (type == FCTL)
		r->framed = 1;
	/* Other chunks don't matter. */
	return 0;
}

/* In promises: the reader has the sides from the first chunk of the file. */
#define HAS_SIDES(r, src, len) ((len) >= 24 && (uint32_t) (r)->w == PNG_SIDE(src, 16) && (uint32_t) (r)->h == PNG_SIDE(src, 20))
/* Returns 0 once image data follows which this can read. */
static int
read_info(PngReader *r, const uint8_t *src, size_t len)
PROMISE(
	needs(object(r, sizeof(PngReader)) && len <= 1 << 28 && object(src, len))
	needs(PNG_NEW(r))
	writes(r->pos, PNG_INFO_CHANGES(r), r->answer)
	gives(PNG_INFO(r) && (returned || (r->pos > 8 && r->pos < len && (r->type != PALETTE || r->entries))))
	gives(returned || (r->pos + 12 <= len && PNG_IS_DATA(src + r->pos)))
	gives(returned == r->answer)
	gives(r->pos == 8 || HAS_SIDES(r, src, len))
	gives(returned != 413 || (len >= 24 && (PNG_SIDE(src, 16) > MOST_SOURCE || PNG_SIDE(src, 20) > MOST_SOURCE)))
)
{
	while (r->pos + EMPTY_CHUNK <= len)
	LOOP(
		writes(r->pos, PNG_INFO_CHANGES(r), r->answer)
		keeps(PNG_INFO(r) && PNG_TOLD(r))
		keeps(r->pos == 8 || HAS_SIDES(r, src, len))
		lessens(len - r->pos)
	)
	{
		const uint8_t *const chunk = src + r->pos;
		const uint32_t n = big32(chunk), type = chunk_type(chunk);
#ifdef CBMC
		PNG_CHUNK();
#endif
#ifdef CBMC
		r->answer = INFO_STATUS(r, start_, len - at_chunk);
		__CPROVER_assert(type != IDAT || n > CHUNK_LIMIT || at_chunk == 8 || r->answer == png_info_ends(r->knows), "begin with image data only if the chunks allow it");
#endif
		if (n > CHUNK_LIMIT || (type == IHDR) != (r->pos == 8))
			return 422;
		if (type == IDAT)
			return r->type == PALETTE && !r->entries ? 422 : r->moving && !r->framed ? 416 : 0;
		if (n > len - r->pos - EMPTY_CHUNK)
			break;
		const int status = type == IHDR ? read_image_header(r, chunk + 8, n) : read_info_chunk(r, chunk, n);
#ifdef CBMC
		__CPROVER_assert(status == (at_chunk == 8 ? png_info_refuses_header(chunk + 8, n) :
			png_info_refuses(PNG_NUMBER(chunk, 4), chunk + 8, n)), "refuse what the chunk says");
#endif
		if (status)
			return status;
		r->pos += n + EMPTY_CHUNK;
#ifdef CBMC
		__CPROVER_assert(!PNG_IS_DATA(start_) && r->pos == at_chunk + 12 + PNG_LENGTH(start_),
			"advance only past complete chunks before the first IDAT");
#endif
	}
#ifdef CBMC
	__CPROVER_assert(r->pos + EMPTY_CHUNK > len || r->answer == 422, "stop only at a chunk that isn't complete");
	r->answer = 422;
#endif
	return 422;
}

/* ---- The image data ---- */

/* The bytes of all rows, of which each has up to 64 bits for a pixel. Proof: products */
static inline uint32_t
rows_bytes(uint32_t h, uint32_t row, uint32_t w)
PROMISE(
	needs(h >= 1 && h <= MOST_SOURCE && w >= 1 && w <= MOST_SOURCE && row <= 8 * w && PRODUCT(w, h) <= 1 << 26)
	writes()
	gives(returned == PRODUCT(h, row) && returned >= row && returned <= 1 << 29)
)
{
	(void) w;
	return h * row;
}

/* Begin with rows of this size, the first of which has zeros above it. */
static void
begin_rows(PngReader *r, int w, int h)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && w >= 1 && w <= r->full_w && h >= 1 && h <= MOST_SOURCE && PRODUCT(w, h) <= 1 << 26)
	needs(r->direct ? r->lines == NULL : object(r->lines, 2 * (r->full_stride + SLACK)))
	writes(r->w, r->h, r->stride, r->left, r->y; IF_ANY(r->lines))
	gives(PNG_ROW(r) && r->w == w && r->h == h && r->left <= 1 << 30)
	gives(!r->y && r->left == PRODUCT(h, r->stride - 1) + h && r->left >= r->stride)
)
{
	r->w = w;
	r->h = h;
	r->stride = 1 + (r->depth < 8 ? (w * r->depth + 7) / 8 : w * r->step);
	r->left = rows_bytes(h, r->stride - 1, w) + h;
	r->y = 0;
	if (r->lines)
		memset(samples(r, r->newest), 0, r->stride);
#ifdef CBMC
	__CPROVER_assert(PNG_CLEAR(r), "zeros above the first row of every sampled pass");
#endif
}

#ifdef CBMC
#define begin_rows(...) PNG_BEGIN(__VA_ARGS__)
#endif

/* Go on to the next pass that has pixels. Returns 0 if there is none. */
static int
next_pass(PngReader *r)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && r->pass >= 0 && r->pass <= LAST_PASS && r->full_h >= 1 && r->full_h <= MOST_SOURCE && PNG_AREA(r))
	needs(r->direct ? r->lines == NULL : object(r->lines, 2 * (r->full_stride + SLACK)))
	needs(r->interlaced && !r->left && !r->waiting && !r->again && PNG_SAYS(r))
	writes(PNG_PASS_CHANGES(r), r->left, r->y; IF_ANY(r->lines))
	gives(PNG_ROW(r) && r->pass <= LAST_PASS)
	gives(returned ? r->pass > before(r->pass) && r->left <= 1 << 30 : r->pass >= before(r->pass) && r->left == before(r->left))
	gives(returned ? r->left >= r->stride && !r->y : r->pass == LAST_PASS)
	gives(PNG_SAYS(r) && PNG_STAYS(r, before))
)
{
#ifdef CBMC
	int next = r->pass + 1, begun = 0;
#endif
	while (r->pass < LAST_PASS)
	LOOP(
		writes(PNG_PASS_CHANGES(r), r->left, r->y, next, begun; IF_ANY(r->lines))
		keeps(PNG_ROW(r) && r->pass >= entered(r->pass) && r->pass <= LAST_PASS && r->left == entered(r->left))
		keeps(next == r->pass + 1 && !begun && PNG_SAYS(r) && PNG_STAYS(r, entered))
		lessens(LAST_PASS - r->pass)
	)
	{
		const uint8_t *const p = passes[++r->pass];
		const int w = (r->full_w - p[0] + p[2] - 1) / p[2], h = (r->full_h - p[1] + p[3] - 1) / p[3];
#ifdef CBMC
		const PngPass shape = png_says_pass(next);
		__CPROVER_assert(r->pass == next && PNG_PASS_FITS(r, shape, w, h), "consider the very next pass");
		__CPROVER_assert(png_says_may_next(r->said, r->interlaced), "the pass before it is complete");
		r->said = png_says_next(r->said, r->full_w, r->full_h, r->depth, r->step);
		next++;
#endif
		if (w > 0 && h > 0) {
			grows(w, h, r->full_w, r->full_h);
			begin_rows(r, w, h);
#ifdef CBMC
			__CPROVER_assert(begun == 1, "begin the first nonempty pass exactly once");
#endif
			return 1;
		}
#ifdef CBMC
		__CPROVER_assert(!PNG_ACROSS(r, shape) || !PNG_DOWN(r, shape), "only empty passes are skipped");
#endif
	}
#ifdef CBMC
	__CPROVER_assert(next == 7 && !begun, "no pass left");
#endif
	return 0;
}

/* How the samples of a row become pixels */
static void
describe_rows(PngReader *r)
PROMISE(
	needs(INFO(r) && (r->type != PALETTE || r->entries) && r->full_w == r->w)
	writes(r->direct, r->step, r->stride, r->full_stride, r->order, r->opaque)
	gives(PNG_ROW(r) && PNG_KEY(r))
	gives(PNG_READY(r))
)
{
	static const uint8_t channels[7] = { 1, 0, 3, 1, 2, 0, 4 };
	const int bits = channels[r->type] * r->depth;
	/* These rows become the ones above others, so their colors can't change. */
	r->direct = r->depth == 8 && r->type & RGB && r->type != PALETTE && !r->gamma;
	r->step = (bits + 7) / 8;
	r->stride = r->full_stride = 1 + (r->w * bits + 7) / 8;
#ifdef CBMC
	const int samples_ = r->type == 6 ? 4 : r->type == 2 ? 3 : r->type == 4 ? 2 : 1;
	__CPROVER_assert(bits == samples_ * r->depth && r->step == (samples_ * r->depth + 7) / 8 &&
		r->full_stride == 1 + (r->full_w * samples_ * r->depth + 7) / 8,
		"ceil the bits per pixel for the predictor and the whole row for the stride");
	__CPROVER_assert(r->direct == (r->depth == 8 && (r->type == 2 || r->type == 6) && !r->gamma),
		"only unchanged eight-bit color channels can stand in for samples above");
#endif
	/* The channels of each pixel for blue, green, red and alpha. Samples with
	 * two bytes begin with the upper one, but not the numbers here. */
	const int color = r->type & RGB ? 1 : 0, bytes = r->depth == 16 ? 2 : 1;
	int8_t order[16];
	for (int i = 0; i < 16; i++) {
		const int at = i / bytes, channel = at % 4 == 3 ? channels[r->type] - 1 : color * (2 - at % 4);
		order[i] = at / 4 * r->step + channel * bytes + (bytes > 1 && !(i & 1));
	}
	r->order = wasm_v128_load(order);
	r->opaque = wasm_i32x4_splat(r->type == GRAY_ALPHA || r->type == RGBA ? 0 : 0xff000000);
}

/* Get the memory for decompressed rows and for pixels. */
static int
start_rows(PngReader *r)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && PNG_KEY(r) && r->full_w == r->w)
	needs(r->h >= 1 && r->h <= MOST_SOURCE && PNG_AREA(r) && r->full_h == r->h && r->row == 0 && r->out == 0 && r->y == 0 && r->ring == (r->resizing || r->interlaced))
	needs(NO_ROWS(r) && !r->broken && (!r->gamma || r->gamma >= 1000))
	writes(r->w, r->h, r->stride, PNG_BEGINS(r), PNG_SHARED, heap)
	gives(r->row == 0 && r->out == 0 && r->y == 0 && !r->broken && (!returned || NO_ROWS(r)))
	gives(returned == 0 || (returned == 413 && heap_can_fail))
	gives(returned || r->left >= r->stride)
	gives(r->w >= 1 && r->w <= MOST_SOURCE && r->h >= 1 && r->h <= MOST_SOURCE)
	gives(returned || (r->pixels != NULL && PNG_PLACES(r)))
	PNG_STARTED(gives, r, !returned)
	gives(returned || r->fed != 0 || PNG_FRESH(r))
)
{
#ifdef CBMC
	int begun = 0;
	const uint32_t color_ = r->table[PNG_COLOR];
#endif
	/* One more byte, because two rows of 16384 pixels have to fit as well: each has 65537 bytes, and complete_rows() waits for both. */
	const size_t most = (r->stride > ZLIB_HISTORY ? r->stride + 1 : ZLIB_HISTORY) + PNG_PART;
	/* Each row has a byte for the filter, too. */
	r->left = rows_bytes(r->h, r->stride - 1, r->w) + r->h;
	r->end = r->left < most && !r->interlaced ? r->left : most;
	size_t size;
	if (r->ring) {
		r->pixel_stride = 4 * r->w + SLACK;
		size = rows_product(PNG_ROWS, r->pixel_stride);
		r->last = row_offset(PNG_ROWS - 1, PNG_ROWS, r->pixel_stride);
		only_proof(adds_up(PNG_ROWS - 1, 1, PNG_ROWS, r->pixel_stride); (void) rows_product(PNG_ROWS - 1, r->pixel_stride); (void) rows_product(1, r->pixel_stride);)
	}
	else {
		r->pixel_stride = 4 * r->w;
		size = known_size(r->w, r->h) + SLACK;
		r->last = size - SLACK - r->pixel_stride;
	}
	if (r->gamma) {
		own_levels(r);
		correct_table(r->table, r->entries);
		r->levels = shared_levels;
	}
	r->z = zlib_new();
	r->window = malloc(r->end + ZLIB_SLACK);
	r->zeros = calloc(1, 4 * r->w + SLACK);
	r->lines = r->direct ? NULL : calloc(2, r->stride + SLACK);
	r->pixels = malloc(size);
	r->pass = LAST_PASS;
	r->waiting = r->again = 0;
	r->newest = PNG_ROWS - 1;
#ifdef CBMC
	r->stream = 0;
	if (r->pixels && png_held >= 0 && png_held < (int) r->last + 4 * r->w)
		r->shown = r->pixels[png_held];
	r->said = png_says_start(r->full_w, r->full_h, r->depth, r->step, r->interlaced);
#endif
	if (r->interlaced) {
		/* The last pass has all odd rows in their order, so the resizer can take
		 * them as they arrive, and only the others have to wait. */
		const int rows = r->resizing ? (r->h + 1) / 2 : r->h;
		grows(r->w, rows, r->w, r->h);
		r->canvas = malloc(known_size(r->w, rows) + SLACK);
		r->canvas_last = known_size(r->w, rows) - 4 * r->w;
	}
	if (!r->z || !r->window || !r->zeros || !(r->direct || r->lines) || !r->pixels || (r->interlaced && !r->canvas)) {
		free_rows(r);
		return 413;
	}
	if (r->interlaced) {
		r->pass = 0;
		grows((r->w + 7) / 8, (r->h + 7) / 8, r->w, r->h);
		begin_rows(r, (r->w + 7) / 8, (r->h + 7) / 8);
	}
#ifdef CBMC
	__CPROVER_assert(r->levels == (r->gamma ? shared_levels : NULL), "the samples get levels only for a gamma");
	__CPROVER_assert(r->table[PNG_COLOR] == (r->gamma && PNG_COLOR < (uint32_t) r->entries ? PNG_CORRECTED(shared_levels, color_) : color_),
		"each color of the table gets its levels once");
	__CPROVER_assert(r->newest == 7 && !r->waiting && !r->again &&
		(r->interlaced ? begun == 1 && !r->pass && !r->y : !begun && r->pass == 6 && !r->y),
		"begin with an empty ring and the first nonempty pass");
	__CPROVER_assert(r->left == PRODUCT(r->h, r->stride - 1) + r->h, "the pass includes one filter byte per row");
	__CPROVER_assert(r->ring || r->pixel_stride == 4 * r->full_w, "consecutive rows in a plain canvas");
	const uint32_t row_ = png_says_stride(r->depth, r->step, r->full_w), most_ = (row_ > 32768 ? row_ + 1 : 32768) + 65536;
	__CPROVER_assert(r->end == (r->interlaced || r->said.left >= most_ ? most_ : r->said.left),
		"the window has all rows, or one of them or the history, and room for more");
	__CPROVER_assert(!r->interlaced || r->canvas_last ==
		PRODUCT((r->resizing ? (r->full_h + 1) / 2 : r->full_h) - 1, 4 * r->full_w),
		"an interlaced canvas has every row, or precisely the even ones");
	__CPROVER_assert(PNG_BLANK(r), "the first direct row has zeros above it");
	__CPROVER_assert(r->interlaced || PNG_CLEAR(r), "the first sampled row has zeros above it");
#endif
	return 0;
}
#undef begin_rows

#ifdef CBMC
#define describe_rows(...) PNG_READER_STEP(describe_rows, __VA_ARGS__)
#define png_orientation(...) PNG_TURN(__VA_ARGS__)
#endif

/* Whether this picture can be read, the size of the result, and whether its rows
 * go to a canvas or through a ring to the resizer */
static int
plan_image(PngReader *r, Image *img)
PROMISE(
	needs(INFO(r) && (r->type != PALETTE || r->entries))
	needs(object(img, sizeof(Image)) && img->len <= 1 << 28 && object(img->src, img->len) && !img->pad_x && !img->pad_y)
	writes(PNG_PLAN(r, img))
	gives(returned == 0 || (returned == 413 && PNG_TOO_LARGE(r, img) && (r->w > MOST_SAMPLES || r->h > MOST_SAMPLES || (uint32_t) r->w * (uint32_t) r->h > MOST_RARE_PIXELS)))
	/* With an sRGB chunk, the gamma chunk does not count. */
	gives(returned || r->gamma == (before(r->known) ? 0 : before(r->gamma)))
	gives(returned || (PNG_ROW(r) && PNG_KEY(r) && SIDES(img) &&
		(!r->resizing || img->width != r->w || img->height != r->h || r->orientation > 1)))
	gives(r->full_w == r->w && r->full_h == r->h)
	gives(returned || (PNG_SIZES(r, img) && PNG_AREA(r)))
	gives(returned || img->resized || (img->part.w == img->width && img->part.h == img->height))
	gives(returned || (r->ring == (r->resizing || r->interlaced)))
	gives(returned || !r->resizing == !((r->full_w > 512 || r->full_h > 512) && (img->resized || r->orientation > 1)))
	gives(returned || PNG_READY(r))
	gives(!r->gamma || r->gamma >= 1000)
)
{
	if (r->known)
		r->gamma = 0;
	r->full_w = r->w;
	r->full_h = r->h;
	r->orientation = png_orientation(img->src, img->len);
	const int orientation = r->orientation ? r->orientation : 1;
	img->transpose = orientation >= 5;
	img->orientation = orientation;
	if (dimensions_limit(img, r->w, r->h, MOST_STILL_PIXELS) || PNG_TOO_LONG(img))
		return 413;
	describe_rows(r);
	r->resizing = (r->w > CANVAS || r->h > CANVAS) && (img->resized || orientation != 1);
	r->cut = img->cut;
	r->resizing |= r->cut;
	r->ring = r->resizing || r->interlaced;
	return 0;
}
#ifdef CBMC
#undef describe_rows
#undef png_orientation
#define prepare(...) PNG_HANDOFF(prepare, r->alpha, __VA_ARGS__)
#endif

/* Get a canvas for the part of the picture that stays, and something that fills it. Proof: separate */
static int
start_part(const PngReader *r, Image *img)
PROMISE(
	needs(object(r, sizeof(PngReader)) && object(img, sizeof(Image)) && IMAGE_EMPTY(img) && STAYS_IN(img, r->full_w, r->full_h))
	needs(r->full_w <= MOST_SOURCE && r->full_h <= MOST_SOURCE && img->part.w <= MOST_SAMPLES && img->part.h <= MOST_SAMPLES)
	writes(pointer(img->frame), pointer(img->filter), heap)
	gives(returned ? missing(img->frame) && missing(img->filter) : FILTER(img->filter) && PRODUCT(img->part.w, img->part.h) <= 1 << 26 && object(img->frame, 4 * PRODUCT(img->part.w, img->part.h)) &&
		img->filter->out_w == img->part.w && img->filter->out_h == img->part.h && FILTER_ACROSS(img->filter) <= r->full_w)
	gives(returned == 0 || (returned == 413 && heap_can_fail))
)
{
	const Rect part = img->part;
	img->filter = resize_new(part.w, part.h, part.w, part.h, 1, r->alpha, 0, 0, KERNEL_AREA);
	img->frame = malloc(picture_size(part.w, part.h));
	if (!img->filter || !img->frame) {
		resize_free(img->filter);
		free(img->frame);
		img->filter = NULL;
		img->frame = NULL;
		return 413;
	}
	resize_part(img->filter, part.x, part.y);
	return 0;
}

/* Get the frame, and the resizer which fills it. */
static int
start_filter(PngReader *r, Image *img)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && r->full_h >= 1 && r->full_h <= MOST_SOURCE)
	needs(object(img, sizeof(Image)) && IMAGE_EMPTY(img) && SIDES(img))
	needs(img->cut || img->width != r->full_w || img->height != r->full_h || r->orientation > 1)
	needs(PNG_SIZES(r, img) && STAYS_IN(img, r->full_w, r->full_h))
	needs(img->resized || (img->part.w == img->width && img->part.h == img->height))
	writes(r->kept, img->kernel, img->width, img->height, pointer(img->frame), pointer(img->filter), heap)
	/* A part that is kept isn't the result yet, see finish_part(). */
	gives(returned ? points(img->frame, NULL) : r->kept ? img->cut && object(img->frame, 4 * PRODUCT(img->part.w, img->part.h)) : FRAME(img))
	gives(!returned || points(img->filter, NULL))
	gives(returned == 0 || (returned == 413 && heap_can_fail))
	PNG_FILTER(gives, img->filter, !returned)
	gives(returned || (FILTER_ACROSS(img->filter) <= r->full_w && PRODUCT(img->filter->out_w, img->filter->out_h) == (r->kept ? PRODUCT(img->part.w, img->part.h) : RESULT_PIXELS(img))))
)
{
	/* A small part goes to a canvas of its own, as a file with nothing else would do. */
	r->kept = img->cut && ((!img->resized && r->orientation <= 1) || (img->part.w <= CANVAS && img->part.h <= CANVAS));
	if (r->kept)
		return start_part(r, img);
	img->kernel = KERNEL_AREA;
	const int status = prepare(img, r->full_w, r->full_h, r->orientation ? r->orientation : 1, r->alpha);
	if (status) {
		resize_free(img->filter);
		img->filter = NULL;
	}
	return status;
}

#ifdef CBMC
#undef prepare
#define read_info(...) PNG_READ_INFO(__VA_ARGS__)
#define png_read_profile(...) PNG_ASK_PROFILE(__VA_ARGS__)
#define plan_image(...) PNG_IMAGE_STEP(plan_image, __VA_ARGS__)
#define start_rows(...) PNG_READER_STEP(start_rows, __VA_ARGS__)
#define start_filter(...) PNG_IMAGE_STEP(start_filter, __VA_ARGS__)
#endif
/* Read what is in front of the image data, and get everything ready for that. */
static int
start(PngReader *r, Image *img)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_NEW(r))
	needs(object(img, sizeof(Image)) && IMAGE_EMPTY(img) && img->len <= 1 << 28 && object(img->src, img->len))
	needs(PROFILE(img->profile) && !img->pad_x && !img->pad_y)
	writes(r->pos, r->answer, PNG_INFO_CHANGES(r), img->profile, PNG_PLAN(r, img), PNG_BEGINS(r), PNG_SHARED, img->kernel, pointer(img->frame), pointer(img->filter), heap PROFILE_SAYS)
	gives(r->pos <= 1 << 28 && (returned ? NO_ROWS(r) && points(img->frame, NULL) && points(img->filter, NULL) : r->pixels != NULL))
	gives(returned || (r->y == 0 && r->pos + 12 <= img->len && PNG_IS_DATA(img->src + r->pos)))
	gives(PROFILE_THEN(img->profile))
	PNG_STARTED(gives, r, !returned)
	PNG_RESULT(gives, r, img, !returned)
	gives(returned || PNG_FRESH(r))
	gives(PNG_START_STATUS(r, img, returned))
	gives(returned != 413 || heap_can_fail || PNG_TOO_MANY(img))
)
{
#ifdef CBMC
	int asked = 0;
#endif
	/* Each part returns 0 if the next one can follow. */
	int status = read_info(r, img->src, img->len);
	if (!status && r->profile_size)
		status = png_read_profile(img, r->type, img->src + r->profile, r->profile_size, &r->gamma);
	only_proof(__CPROVER_assert(asked == (!r->answer && r->profile_size), "no profile is skipped");)
	if (!status)
		status = plan_image(r, img);
	if (!status)
		status = start_rows(r);
	if (status || !r->resizing)
		return status;
	status = start_filter(r, img);
	if (status)
		free_rows(r);
	return status;
}

#ifdef CBMC
#undef start_filter
#undef start_rows
#undef plan_image
#undef png_read_profile
#undef read_info
#define read_pixels(...) PNG_DATA(__VA_ARGS__)
#endif
/* Read the image data, and the chunks behind it. Returns 0 at the end of the file, or RING_FULL. Then the next call
 * goes on in the same chunk. Proof: no-tables; separate */
static int
read_image_data(PngReader *r, const uint8_t *src, size_t len)
PROMISE(
	needs(object(r, sizeof(PngReader)) && r->pixels != NULL)
	PNG_STARTED(needs, r, 1)
	needs(PNG_PLACES(r))
	needs(r->pos <= 1 << 28 && len <= 1 << 28 && object(src, len))
	needs(r->left < r->stride || PNG_OFFERED(r, src, len))
	needs(!r->broken && PNG_WITHIN(r, src, len))
	writes(r->pos, r->fed, r->broken, r->z->follows, PNG_CHANGES(r); IF_ANY(r->lines))
	gives(returned == RING_FULL || returned == PNG_DATA_STATUS(r, src, len))
	gives(returned == 422 || !r->broken)
	gives(returned != RING_FULL || PNG_WITHIN(r, src, len))
	gives(PNG_FILLED(r))
	gives(PNG_STREAM(r) && PNG_SHOWN(r) && PNG_IDLE(r, before))
	gives(ZLIB_STATE(r->z) && PNG_WRITTEN(r))
	gives(returned != RING_FULL || (before(r->left) >= r->stride && PNG_OFFERED(r, src, len)))
	gives(r->pos <= 1 << 28 && PNG_GOES_ON(r, before) && (returned != RING_FULL || PNG_FULL(r)))
	gives(returned || (r->left < r->stride && (!r->ring || before(r->left) < r->stride)))
	gives(returned == RING_FULL || !r->ring || before(r->left) < r->stride || r->left >= r->stride)
)
{
	while (r->pos + EMPTY_CHUNK <= len)
	LOOP(
		writes(r->pos, r->fed, r->broken, r->z->follows, PNG_CHANGES(r); IF_ANY(r->lines))
		keeps(!r->broken && (!r->fed || (r->pos == entered(r->pos) && r->fed == entered(r->fed) && r->length == entered(r->length))))
		keeps(r->pos <= 1 << 28 && PNG_GOES_ON(r, entered))
		keeps(!r->ring || entered(r->left) < r->stride || r->left >= r->stride)
		keeps(PNG_FILLED(r))
		keeps(PNG_STREAM(r) && PNG_SHOWN(r) && PNG_IDLE(r, entered))
		keeps(ZLIB_STATE(r->z) && PNG_WRITTEN(r))
		/* Only the first chunk can be one that was read in part. */
		keeps(r->left < r->stride || PNG_FED_UP_TO(r) || (r->pos == entered(r->pos) && r->fed == entered(r->fed) && r->length == entered(r->length) &&
			r->stream == entered(r->stream) && r->z->told.arrived == entered(r->z->told.arrived) && !entered(r->z->waits) && PNG_IN_PART(r, PNG_THERE(r, len))))
		lessens(len - r->pos)
	)
	{
		const uint8_t *const chunk = src + r->pos;
		const uint32_t n = big32(chunk), type = chunk_type(chunk);
		const size_t have = len - r->pos - 8, size = n < have ? n : have;
#ifdef CBMC
		PNG_CHUNK();
		const size_t already = r->fed;
		int provided = 0;
#endif
		if (n > CHUNK_LIMIT)
			return 422;
		if (type == IDAT) {
			/* An empty chunk doesn't count: it wouldn't make the reader go on with the bytes that wait. */
			const size_t next = n + EMPTY_CHUNK;
			r->z->follows = next < have && chunk_type(chunk + next) == IDAT && big32(chunk + next);
			const int status = read_pixels(r, chunk + 8, size);
			if (status)
				return status;
		}
#ifdef CBMC
		__CPROVER_assert(r->pos == at_chunk && provided == PNG_IS_DATA(start_) &&
			(!provided || r->left < r->stride || r->fed == PNG_CLAMP(n, len - at_chunk - 8)),
			"finish this prefix or all the rows before asking for another");
#endif
		if (n + 4 > have)
			break;
		if (type != IDAT && r->left >= r->stride)
			return 422;
		if (type == IEND)
			return 0;
#ifdef CBMC
		__CPROVER_assert(png_info_answer(start_, len - at_chunk, r->left < r->stride, r->broken) == -1, "the next chunk follows");
		r->stream = png_says_stream(r->stream, n, type == IDAT, r->fed);
#endif
		r->pos += n + EMPTY_CHUNK;
		r->fed = 0;
#ifdef CBMC
		__CPROVER_assert(!r->fed && r->pos == at_chunk + 12 + PNG_LENGTH(start_) && r->pos <= len,
			"start at byte zero of the following chunk only after a complete chunk");
#endif
	}
	return 422;
}
#ifdef CBMC
#undef read_pixels
#endif

/* A row in the canvas of an interlaced picture. If there is a resizer, the canvas only has
 * the even ones. Proof: products */
INLINE uint8_t *
canvas_row(const PngReader *r, unsigned y)
PROMISE(
	needs(object(r, sizeof(PngReader)) && r->full_w >= 1 && r->full_w <= MOST_SOURCE && PNG_ON_CANVAS(r))
	writes()
	gives(points(returned, PNG_CANVAS_AT(r, y)))
)
{
	const size_t at = (r->resizing ? y / 2 : y) * 4 * r->full_w;
	return r->canvas + (at < r->canvas_last ? at : r->canvas_last);
}

#ifdef CBMC
#define memcpy(...) PNG_PUT(__VA_ARGS__)
#endif
/* Put a row of the current pass where it belongs. */
static void
add_pass_row(const PngReader *r, const uint8_t *in, unsigned y)
PROMISE(
	needs(object(r, sizeof(PngReader)) && r->full_w >= 1 && r->full_w <= MOST_SOURCE && r->pass >= 0 && r->pass <= LAST_PASS)
	needs(PNG_ON_CANVAS(r) && object(in, 4 * r->full_w))
	writes(whole(r->canvas), drawn)
	gives(PNG_UNDRAWN(r, before(r->canvas[any_canvas_byte])))
	gives(!before(drawn) || drawn)
)
{
	const uint8_t *const p = passes[r->pass];
	uint8_t *const out = canvas_row(r, p[1] + y * p[3]);
	const int step = 4 * p[2], bytes = 4 * r->full_w;
#ifdef CBMC
	const PngPass shape = png_says_pass(r->pass);
	unsigned copied = 0;
	__CPROVER_assert(out == PNG_CANVAS_AT(r, shape.row + y * shape.down), "the canvas row of this pass");
	const uint8_t was = PNG_CANVAS_BYTE(r);
	const uint32_t place = (uint32_t) any_canvas_byte - (uint32_t) (out - r->canvas);
	png_draws(shape, place, 4u * r->full_w);
#endif
	WIDE_LOOP
	for (int x = 4 * p[0], at = 0; x < bytes; x += step, at += 4)
	LOOP(
		writes(x, at, whole(out), copied)
		keeps(PNG_UNDRAWN(r, was))
		keeps(x >= at && x <= bytes + 32 && x % 4 == 0 && at >= 0 && at % 4 == 0)
		keeps(copied <= MOST_SOURCE && copied <= PNG_ACROSS(r, shape) &&
			at == 4 * copied && x == 4 * (shape.column + copied * shape.right))
		lessens(bytes + 32 - x)
	)
		memcpy(out + x, in + at, 4);
#ifdef CBMC
	__CPROVER_assert(copied == PNG_ACROSS(r, shape), "every column of this pass was written");
#endif
}

#ifdef CBMC
#undef memcpy
#define add_pass_row(...) PNG_ADD(__VA_ARGS__)
#endif

/* The rows in the ring are the next ones of a pass: put them on the canvas, */
static void
add_pass_rows(const PngReader *r, int place, unsigned first, int count)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_RING(r) && place >= 0 && count >= 0 && count <= PNG_ROWS && place <= PNG_ROWS - count)
	needs(PNG_PIXELS(r) && PNG_ON_CANVAS(r))
	writes(whole(r->canvas), drawn)
	gives(PNG_UNDRAWN(r, before(r->canvas[any_canvas_byte])))
	gives(!before(drawn) || drawn)
)
{
#ifdef CBMC
	int sent = 0;
	const uint8_t was = PNG_CANVAS_BYTE(r);
#endif
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, sent, whole(r->canvas), drawn)
		keeps(i >= 0 && i <= count && sent == i && PNG_UNDRAWN(r, was) && (!entered(drawn) || drawn))
		lessens(count - i)
	)
		add_pass_row(r, r->pixels + row_offset(place + i, PNG_ROWS, r->pixel_stride), first + i);
#ifdef CBMC
	__CPROVER_assert(sent == count, "all pending rows went to the canvas");
#endif
}

#ifdef CBMC
#undef add_pass_row
#define resize_rows(...) PNG_PAIR(__VA_ARGS__)
#endif

/* or, for the last pass, give them to the resizer, each behind the even one above it. */
static void
resize_last_pass(const PngReader *r, Filter *f, uint8_t *frame, int place, unsigned first, int count)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_RING(r) && place >= 0 && count >= 0 && count <= PNG_ROWS && place <= PNG_ROWS - count)
	needs(PNG_PIXELS(r) && PNG_ON_CANVAS(r))
	needs(FILTER(f) && FILTER_ACROSS(f) <= r->full_w && FILTER_RESULT(f, frame))
	writes(whole(frame), FILTER_CHANGES(f))
	gives(FILTER_STATE(f))
)
{
#ifdef CBMC
	int sent = 0;
#endif
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, sent, whole(frame), FILTER_CHANGES(f))
		keeps(i >= 0 && i <= count && sent == i * 2)
		keeps(FILTER_STATE(f))
		lessens(count - i)
	)
	{
		resize_rows(f, canvas_row(r, 2 * (first + i)), 0, 1, frame);
		resize_rows(f, r->pixels + row_offset(place + i, PNG_ROWS, r->pixel_stride), 0, 1, frame);
	}
#ifdef CBMC
	__CPROVER_assert(sent == 2 * count, "one pair for each incoming odd row");
#endif
}
#ifdef CBMC
#undef resize_rows
#endif

/* A fact for a proof, like those in lines.h. It is about a row that follows many times.
 *
 * Proof: products */
static inline void
stays(uint32_t rows)
PROMISE(needs(1) writes() gives(PRODUCT(rows, 0) == 0))
{
	(void) rows;
}

#ifdef CBMC
#define resize_rows(...) PNG_DRAIN(__VA_ARGS__)
#define add_pass_rows(...) PNG_SAVE(__VA_ARGS__)
#define resize_last_pass(...) PNG_ALTERNATE(__VA_ARGS__)
#define next_pass(...) PNG_ADVANCE(__VA_ARGS__)
#endif

/* Take the rows out of the ring. If they complete a pass, the next one follows. */
static void
take_rows(PngReader *r, Filter *f, uint8_t *frame)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && r->ring && PNG_RING(r) && PNG_FILLED(r) && PNG_PIXELS(r))
	needs(r->direct ? r->lines == NULL : object(r->lines, 2 * (r->full_stride + SLACK)))
	needs(r->resizing || (r->interlaced && f == NULL && frame == NULL))
	PNG_FILTER(needs, f, r->resizing)
	needs(!r->resizing || (FILTER_ACROSS(f) <= r->full_w && FILTER_RESULT(f, frame)))
	needs(!r->interlaced || (PNG_LARGE(r) && PNG_ON_CANVAS(r)))
	writes(PNG_PASS_CHANGES(r), drawn, r->left, r->y, r->waiting, r->again; IF_ANY(r->lines); r->interlaced: whole(r->canvas); IF_ANY(frame); FILTER_PARTS(1, f))
	gives(PNG_FILLED(r) && PNG_STAYS(r, before))
	gives(PNG_ROW(r) && r->pass >= before(r->pass) && r->pass <= LAST_PASS)
	gives(r->pass > before(r->pass) || r->left == before(r->left))
	gives(!r->waiting && !r->again)
	gives(!r->interlaced || r->left || r->pass == LAST_PASS)
	gives(!r->resizing || FILTER_STATE(f))
)
{
	const int count = r->waiting, again = r->again, place = r->newest + 1 - count;
	const uint8_t *const newest = r->pixels + row_offset(r->newest, PNG_ROWS, r->pixel_stride);
	const unsigned first = r->y - count;
#ifdef CBMC
	const int finished = !r->left;
	int emitted = 0, batches = 0, advanced = 0, last = 0;
	const uint8_t was = r->interlaced ? PNG_CANVAS_BYTE(r) : 0;
	png_draws_nothing();
	__CPROVER_assert(count == r->waiting && again == r->again && place + count == r->newest + 1 &&
		first == r->y - r->waiting, "the ring holds the consecutive pending slots");
#endif
	r->waiting = r->again = 0;
#ifdef CBMC
	r->said = png_says_take(r->said);
#endif
	if (!r->interlaced) {
		if (count) {
			adds_up(place, count - 1, r->newest, r->pixel_stride);
			(void) rows_product(count - 1, r->pixel_stride);
			resize_rows(f, r->pixels + row_offset(place, PNG_ROWS, r->pixel_stride), r->pixel_stride, count, frame);
		}
		if (again) {
			stays(again - 1);
			resize_rows(f, newest, 0, again, frame);
		}
#ifdef CBMC
		__CPROVER_assert(emitted == count + again, "all pending rows and their copies were delivered");
#endif
		return;
	}
	if (r->pass == LAST_PASS && r->resizing)
		resize_last_pass(r, f, frame, place, first, count);
	else
		add_pass_rows(r, place, first, count);
	if (!r->left && !next_pass(r) && r->resizing && r->full_h % 2)
		resize_rows(f, canvas_row(r, r->full_h - 1), 0, 1, frame);
#ifdef CBMC
	__CPROVER_assert(batches == 1 && advanced == finished && emitted == (last && r->resizing && r->full_h % 2),
		"consume the batch, advance at pass end, and supply an unpaired row exactly once");
	__CPROVER_assert(PNG_UNDRAWN(r, was), "the other pixels of the canvas stay");
#endif
}
#ifdef CBMC
#undef next_pass
#undef resize_last_pass
#undef add_pass_rows
#undef resize_rows
#endif

/* What the functions for the rows in the ring need, and what they change */
#define PNG_FEEDS(r, f, frame, src, len) \
	needs(object(r, sizeof(PngReader)) && r->pixels != NULL && !r->broken) \
	PNG_STARTED(needs, r, 1) \
	needs(r->pos <= 1 << 28 && len <= 1 << 28 && object(src, len)) \
	needs(r->ring && PNG_PLACES(r)) \
	needs(PNG_WITHIN(r, src, len) && (r->left < r->stride || PNG_OFFERED(r, src, len))) \
	needs(r->resizing || (f == NULL && frame == NULL)) \
	PNG_FILTER(needs, f, r->resizing) \
	needs(!r->resizing || (FILTER_ACROSS(f) <= r->full_w && FILTER_RESULT(f, frame)))
#define PNG_FED(r) r->pos, r->fed, r->broken, r->z->follows, PNG_CHANGES(r), PNG_PASS_CHANGES(r), drawn; IF_ANY(r->lines); IF_ANY(r->canvas)

#ifdef CBMC
#define read_image_data(...) PNG_READ_DATA(1, src, len, __VA_ARGS__)
#define take_rows(...) PNG_TAKE(__VA_ARGS__)
#endif
/* Fill the ring, and empty it again. Proof: closed-tables */
static int
feed_ring(PngReader *r, Filter *f, uint8_t *frame, const uint8_t *src, size_t len)
PROMISE(
	PNG_FEEDS(r, f, frame, src, len)
	writes(PNG_FED(r); IF_ANY(frame); FILTER_PARTS(1, f))
	gives(r->pos <= 1 << 28)
	PNG_STATE(gives, r, 1)
	gives(!r->resizing || FILTER_STATE(f))
	gives(returned != RING_FULL || r->pass > before(r->pass) || (r->pass == before(r->pass) && PNG_FULL(r)))
	gives(returned != RING_FULL || (!r->waiting && !r->again && PNG_OFFERED(r, src, len)))
	gives(returned || r->left < r->stride)
	gives(returned == RING_FULL ? !r->broken && PNG_WITHIN(r, src, len) : returned == PNG_DATA_STATUS(r, src, len))
)
{
#ifdef CBMC
	int taken = 0;
#endif
	const int status = read_image_data(r, src, len);
	if (status == RING_FULL)
		take_rows(r, f, frame);
#ifdef CBMC
	__CPROVER_assert(taken == (status == RING_FULL), "drain once, only on a full ring");
#endif
	return status;
}
#ifdef CBMC
#undef take_rows
#undef read_image_data
#define feed_ring(...) PNG_READ_RING(feed_ring, f, frame, src, len, __VA_ARGS__)
#endif

/* A list of what a loop writes can't ask whether there is a resizer. So the proof looks at
 * both cases one after the other. */
#if !defined(RESIZES) || RESIZES
#define RESIZER_CHANGES(f, frame) whole(frame), FIELDS(f, fed, changed); \
	IF_ANY((f)->line); IF_ANY((f)->held); IF_ANY((f)->sums); (f)->strips != NULL: STRIPS_NUMBERS((f)->strips)
#else
#define RESIZER_CHANGES(f, frame)
#endif
#ifndef RESIZES
#define RESIZES (r->resizing)
#endif

/* The same as read_image_data(), but there is only room for some rows.
 *
 * Proof: closed-tables; cases RESIZES */
static int
read_ring(PngReader *r, Filter *f, uint8_t *frame, const uint8_t *src, size_t len)
PROMISE(
	PNG_FEEDS(r, f, frame, src, len)
	needs(!r->resizing == !RESIZES)
	writes(PNG_FED(r); IF_ANY(frame); FILTER_PARTS(1, f))
	gives(r->pos <= 1 << 28 && returned != RING_FULL)
	gives(returned == PNG_DATA_STATUS(r, src, len))
	gives(returned || r->left < r->stride)
	PNG_STATE(gives, r, 1)
	gives(!r->resizing || FILTER_STATE(f))
)
{
	int status = RING_FULL;
	while (status == RING_FULL)
	LOOP(
		writes(status, PNG_FED(r); RESIZER_CHANGES(f, frame))
		keeps(r->pos <= 1 << 28)
		keeps(status == RING_FULL ? !r->broken && PNG_WITHIN(r, src, len) : status == PNG_DATA_STATUS(r, src, len))
		keeps(status || r->left < r->stride)
		keeps(status != RING_FULL || r->left < r->stride || PNG_OFFERED(r, src, len))
		PNG_STATE(keeps, r, 1)
		keeps(!r->resizing || FILTER_STATE(f))
		lessens(status == RING_FULL, LAST_PASS - r->pass, r->left, r->waiting || r->again)
	)
	{
		status = feed_ring(r, f, frame, src, len);
		/* Nobody needs the rows below the part. */
		if (r->cut && f->fed == f->h)
			return 0;
	}
	return status;
}
#ifdef CBMC
#undef feed_ring
#endif

/* ---- The result ---- */

/* Are all pixels of the canvas opaque? */
static int
canvas_opaque(const uint8_t *pixels, size_t size)
PROMISE(
	needs(size % 4 == 0 && size <= 1 << 28 && object(pixels, size))
	writes()
	gives(!returned || whichever(any_canvas_byte, (int) size, any_canvas_byte % 4 != 3 || pixels[any_canvas_byte] == 255))
)
{
	vec all = wasm_i32x4_splat(-1);
	size_t i = 0;
	for (; i + 16 <= size; i += 16)
	LOOP(
		writes(i, all)
		keeps(i <= size && i % 16 == 0)
		keeps(whichever(any_canvas_byte, (int) i, PNG_ONLY_BITS_OF(((const uint8_t *) &all)[any_canvas_byte % 16], pixels[any_canvas_byte])))
		lessens(size - i)
	)
		all = wasm_v128_and(all, wasm_v128_load(pixels + i));
	int alpha = 255;
	only_proof(const int from = (int) i;)
	WIDE_LOOP
	for (; i < size; i += 4)
	LOOP(
		writes(i, alpha)
		keeps(i <= size && i % 4 == 0 && i >= (size_t) from && alpha >= 0 && alpha <= 255)
		keeps(whichever(any_canvas_byte, (int) i, any_canvas_byte < from || any_canvas_byte % 4 != 3 || PNG_ONLY_BITS_OF(alpha, pixels[any_canvas_byte])))
		lessens(size - i)
	)
		alpha &= pixels[i + 3];
	return alpha == 255 && wasm_i32x4_all_true(wasm_i32x4_eq(wasm_v128_or(all, wasm_i32x4_splat(0xffffff)), wasm_i32x4_splat(-1)));
}

/* Make the frame from a canvas that has only the part that stays. */
static int
finish_part(const PngReader *r, Image *img)
PROMISE(
	needs(object(r, sizeof(PngReader)) && object(img, sizeof(Image)) && SIDES(img) && missing(img->scratch) && ANY_FILTER(img->filter) && STAYS_IN(img, r->full_w, r->full_h))
	needs(r->full_w <= MOST_SOURCE && r->full_h <= MOST_SOURCE && img->part.w <= MOST_SAMPLES && img->part.h <= MOST_SAMPLES && PRODUCT(img->part.w, img->part.h) >= 1 && PRODUCT(img->part.w, img->part.h) <= 1 << 26 && object(img->frame, 4 * PRODUCT(img->part.w, img->part.h)))
	writes(img->width, img->height, img->kernel, img->cut, pointer(img->frame), pointer(img->filter), pointer(img->scratch), heap)
	frees(FILTER_MEMORY(img->filter))
	gives(ANY_FILTER(img->filter) && ANY_BLOCK(img->scratch) && (returned ? img->frame == NULL : FRAME(img)))
)
{
	const Rect part = img->part;
	resize_free(img->filter);
	img->filter = NULL;
	img->scratch = img->frame;
	img->frame = NULL;
	img->cut = 0;
	return from_pixels(img, part.w, part.h, r->orientation ? r->orientation : 1, r->alpha && !canvas_opaque(img->scratch, picture_size(part.w, part.h)));
}

#ifdef CBMC
#define from_pixels(...) PNG_HANDOFF(from_pixels, alpha, __VA_ARGS__)
#endif
/* Make the frame from the canvas. */
static int
finish_canvas(PngReader *r, Image *img)
PROMISE(
	needs(object(r, sizeof(PngReader)) && object(img, sizeof(Image)) && r->full_w >= 1 && r->full_w <= MOST_SOURCE && PNG_PIXELS(r))
	needs(r->full_h >= 1 && r->full_h <= MOST_SOURCE && PNG_AREA(r) && PNG_ALL_ROWS(r, r->last) && SIDES(img) && IMAGE_EMPTY(img))
	needs(PNG_SIZES(r, img))
	writes(pointer(r->pixels), pointer(img->scratch), pointer(img->frame), pointer(img->filter), img->width, img->height, img->kernel, heap)
	gives(returned == 0 || (returned == 413 && heap_can_fail))
	gives(points(r->pixels, NULL))
	PNG_FINISHED(gives, r, img, returned, 1)
	gives(img->scratch == NULL || points(img->scratch, before(r->pixels)))
	gives(img->scratch != NULL || points(img->frame, before(r->pixels)))
)
{
	const size_t size = known_size(r->full_w, r->full_h);
	/* Opaque pictures often have an alpha channel. */
	const int alpha = r->alpha && !canvas_opaque(r->pixels, size);
#ifdef CBMC
	__CPROVER_assert(alpha || !r->alpha || whichever(any_canvas_byte, (int) size, any_canvas_byte % 4 != 3 || r->pixels[any_canvas_byte] == 255),
		"only pictures without a transparent pixel are opaque");
#endif
	img->scratch = r->pixels;
	r->pixels = NULL;
	return from_pixels(img, r->full_w, r->full_h, r->orientation ? r->orientation : 1, alpha) ? 413 : 0;
}

#ifdef CBMC
#undef from_pixels
#define read_ring(...) PNG_READ_RING(read_ring, img->filter, img->frame, img->src, img->len, __VA_ARGS__)
#define read_image_data(...) PNG_READ_DATA(0, img->src, img->len, __VA_ARGS__)
#define finish_canvas(...) PNG_IMAGE_STEP(finish_canvas, __VA_ARGS__)
#endif
/* Read the image data, which goes to the resizer or to the canvas. Proof: closed-tables */
static int
read_rows(PngReader *r, Image *img)
PROMISE(
	needs(object(r, sizeof(PngReader)) && r->pos <= 1 << 28 && r->pixels != NULL)
	needs(object(img, sizeof(Image)) && img->len <= 1 << 28 && object(img->src, img->len))
	PNG_STARTED(needs, r, 1)
	PNG_RESULT(needs, r, img, 1)
	needs(PNG_FRESH(r))
	writes(r->pos, r->fed, r->broken, r->z->follows, PNG_CHANGES(r), PNG_PASS_CHANGES(r), drawn, heap; IF_ANY(r->lines); IF_ANY(r->canvas); IF_ANY(img->frame);
		FILTER_PARTS(1, img->filter); !r->resizing: PNG_ENDS(r, img))
	gives(!r->resizing || FILTER_STATE(img->filter))
	PNG_KEPT(gives, r, img, !r->resizing)
	gives(r->pixels == NULL || returned || r->resizing)
	gives(PNG_READ_STATUS(r, img, returned))
	gives(returned || r->left < r->stride)
	PNG_FINISHED(gives, r, img, returned, r->pixels == NULL)
	PNG_GIVEN(gives, r, img, r->pixels == NULL)
)
{
	const int status = r->ring ? read_ring(r, img->filter, img->frame, img->src, img->len) :
		read_image_data(r, img->src, img->len);
#ifdef CBMC
	__CPROVER_assert(status == (r->pos > img->len ? 422 : png_info_answer(img->src + r->pos, img->len - r->pos, r->left < r->stride, r->broken)),
		"the answer at the last chunk");
	__CPROVER_assert(status || png_says_done(r->said, r->ring, r->interlaced), "all rows are where they belong");
#endif
	if (!status && r->kept)
		return finish_part(r, img);
	if (status || r->resizing)
		return status;
	if (r->interlaced) {
		/* The ring has no use any more, but is free with everything else. */
		uint8_t *const ring = r->pixels;
		r->pixels = r->canvas;
		r->last = r->canvas_last;
		r->canvas = ring;
	}
	return finish_canvas(r, img);
}
#ifdef CBMC
#undef finish_canvas
#undef read_image_data
#undef read_ring
#define read_rows(...) (png_ended = PNG_IMAGE_STEP(read_rows, __VA_ARGS__))
#define start(...) (png_ended = PNG_IMAGE_STEP(start, __VA_ARGS__))
#endif

int
read_png(Image *img)
{
	only_proof(png_ended = 413;)
	PngReader *const r = reader_new();
	if (!r)
		return 413;
	int status = start(r, img);
	if (!status)
		status = read_rows(r, img);
	free_rows(r);
	free(r);
	return status;
}
#ifdef CBMC
#undef start
#undef read_rows
#endif
