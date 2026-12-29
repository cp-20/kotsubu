/* Checks on the calls made by png-reader.c. The macros take their actual
 * arguments once and pass the checked values to the original function.
 * png-says.h has the steps of the reader. PngRing and PngRepeat in Spec/
 * describe the lifetime of a slot. PngPut and PngStore give its eventual
 * place. */
#pragma once
#include "png-progress.h"
#include "png-row.h"

/* The first and last passes need not both have pixels. */
#define PNG_COUNT(total, first, step) (((total) + (step) - 1 - (first)) / (step))
#define PNG_ACROSS(r, p) PNG_COUNT((r)->full_w, (p).column, (p).right)
#define PNG_DOWN(r, p) PNG_COUNT((r)->full_h, (p).row, (p).down)
#define PNG_PASS_FITS(r, p, w_, h_) ((w_) == PNG_ACROSS(r, p) && (h_) == PNG_DOWN(r, p))
#define PNG_BEGIN(reader, width, height) do { \
	PngReader *const r_ = (reader); \
	const PngPass p_ = png_says_pass(r->pass); \
	const int w_ = (width), h_ = (height); \
	__CPROVER_assert(r_ == r && PNG_PASS_FITS(r, p_, w_, h_), "the new pass has the right width and height"); \
	begin_rows(r_, w_, h_); \
	begun++; \
} while (0)

/* The two lines of samples use the current stride. It can change between
 * passes, so the reader clears the line at its new address. */
#define PNG_LINE(r, n) ((r)->lines + ((n) % 2) * ((r)->stride + SLACK))
#define PNG_CLEAR(r) (!(r)->lines || whichever(any_png_place, (int) (r)->stride - 1, PNG_LINE(r, (r)->newest)[any_png_place] == 0))
#define PNG_SAME(a, b, n) whichever(any_png_place, (int) (n), (a)[any_png_place] == (b)[any_png_place])
#define PNG_REPEAT(r, p) ((r)->y && (r)->depth != 16 && (r)->again < PNG_AGAIN && \
	((p)[0] == 2 ? PNG_SAME((p) + 1, (r)->zeros, (r)->stride - 1) : \
	(p)[0] <= 1 && (r)->row >= (r)->stride && PNG_SAME(p, (p) - (r)->stride, (r)->stride)))

#define PNG_SAMPLED_LINES() __CPROVER_assert(above == PNG_LINE(r, r->newest) && \
	out == PNG_LINE(r, r->newest + 1), "the saved samples and their other line")
#define PNG_COLOR_LINE(reader, which) ({ \
	const PngReader *const r_ = (reader); \
	const uint8_t *const p_ = samples(r_, (which)); \
	__CPROVER_assert(r_ == r && p_ == PNG_LINE(r, r->newest + 1), "colors come from the line just restored"); \
	p_; \
})
#define PNG_PREDICT(call, wide, reader, data, kind) do { \
	const PngReader *const r_ = (reader); \
	const uint8_t *const p_ = (data); \
	const int k_ = (kind); \
	__CPROVER_assert(r_ == r && p_ == in && (wide) == (r->step > 1) && \
		k_ == (filter == 1 || filter == 3 ? filter : 4), "the predictor for this filter and these samples"); \
	call(r_, p_, k_); \
} while (0)
#define PNG_LOOK_UP(reader, dst, bits, small) do { \
	const PngReader *const r_ = (reader); \
	uint8_t *const dst_ = (dst); \
	const int bits_ = (bits), few_ = (small); \
	__CPROVER_assert(r_ == r && dst_ == out && bits_ == r->depth && few_ == (bits_ < 8 || r->entries <= 16), \
		"the lookup for this palette and this row"); \
	look_up_row(r_, dst_, bits_, few_); \
} while (0)

/* With two direct rows, the second output can be the previous input.
 * Ring.overlap proves that this is the only reuse. Check all loads from
 * that row and both stores in order, including the read ahead. */
#define PNG_UNDO(expected_, reader, data, up, first, other, k) do { \
	const PngReader *const r_ = (reader); \
	const uint8_t *const p_ = (data), *const up_ = (up); \
	uint8_t *const a_ = (first), *const b_ = (other); \
	const int kind_ = (k); \
	__CPROVER_assert(r_ == r && p_ == row && up_ == above && a_ == a && b_ == b && kind_ == (expected_), \
		"keep the two outputs, predictor input, payload and filter in their roles"); \
	undo_two_rows(r_, p_, up_, a_, b_, kind_); \
} while (0)
#define PNG_CHAIN(reader, data, up, dest, k) do { \
	const PngReader *const r_ = (reader); \
	const uint8_t *const p_ = (data), *const up_ = (up); \
	uint8_t *const dst_ = (dest); \
	const int kind_ = (k); \
	__CPROVER_assert(r_ == r && p_ == row && up_ == above && dst_ == out && \
		kind_ == (filter == 4 ? 4 : 3), "keep the inputs of the chained predictor"); \
	chained_row(r_, p_, up_, dst_, kind_); \
} while (0)
#define PNG_LOOK(p) ({ \
	const uint8_t *const p_ = (p); \
	if (together(p_, above)) { \
		__CPROVER_assert(pair->ahead <= bytes && p_ == above + pair->ahead && pair->ahead >= pair->stored, "the next unread pixel above"); \
		pair->ahead += 4; \
	} \
	load_pixel(p_); \
})
#define PNG_STORE_PAIR(dst, v, lane) do { \
	uint8_t *const dest_ = (dst); \
	const int part_ = (lane); \
	__CPROVER_assert(pair->ahead == pair->stored + 8 && (pair->second_out ? dest_ == b + pair->stored && part_ == 3 : \
		dest_ == a + pair->stored && part_ == 0), "read ahead before the two stores"); \
	wasm_v128_store32_lane(dest_, (v), part_); \
	if (pair->second_out) pair->stored += 4; \
	pair->second_out = !pair->second_out; \
} while (0)
/* 16 pixels that are the same as those above. The second output can be the row
 * above itself. Then its copy changes nothing, so the last pixel that both rows
 * have now can still be read there. */
#define PNG_LOOK_AHEAD(l, c, up, k, two, probe_) ({ \
	const uint8_t *const up_ = (up); \
	__CPROVER_assert(up_ == above + pair->ahead && pair->ahead + 64 <= bytes, "the next unread pixels above"); \
	predicts_above((l), (c), up_, (k), (two), (probe_)); \
})
#define PNG_COPY_PAIR(dst, src, at) do { \
	uint8_t *const dest_ = (dst); \
	const uint8_t *const from_ = (src); \
	__CPROVER_assert(pair->ahead == pair->stored + 4 && from_ == above + pair->stored && dest_ == (pair->second_out ? b : a) + pair->stored, \
		"copy the next pixels above to both rows"); \
	copy_pixels(dest_, from_, (at)); \
	if (pair->second_out) { \
		pair->stored += 64; \
		pair->copied = pair->ahead = pair->stored; \
	} \
	pair->second_out = !pair->second_out; \
} while (0)
#define PNG_LOOK_BACK(p, v, lane) ({ \
	const uint8_t *const last_ = (p); \
	__CPROVER_assert(!together(last_, above) || (pair->copied == pair->stored && last_ == above + pair->stored - 4), "the last pixel of a copy"); \
	wasm_v128_load32_lane(last_, (v), (lane)); \
})

/* The same for four rows, of which each one but the first can be the row above. So its pixels
 * have to be read before anything is stored at their places, and each row gets all of its
 * pixels in order. */
#define PNG_CLAMPED(n, most) ((n) < 0 ? 0 : (n) > (most) ? (most) : (n))
#define PNG_STAIRS(x, bytes) (stairs->seen == PNG_CLAMPED(x, bytes) && stairs->stored[0] == PNG_CLAMPED(x, bytes) && \
	stairs->stored[1] == PNG_CLAMPED((x) - 4, bytes) && stairs->stored[2] == PNG_CLAMPED((x) - 8, bytes) && \
	stairs->stored[3] == PNG_CLAMPED((x) - 12, bytes) && !stairs->next)
#define PNG_STAIR(k) ((k) == 0 ? a : (k) == 1 ? b : (k) == 2 ? c : d)
#define PNG_SEE(load, p, n) ({ \
	const uint8_t *const p_ = (p); \
	if (together(p_, above)) { \
		__CPROVER_assert(p_ == above + stairs->seen && stairs->seen + (n) <= bytes, "the next unread pixels above"); \
		stairs->seen += (n); \
	} \
	load(p_); \
})
#define PNG_SEE_WITH(p, lane) ({ \
	const uint8_t *const p_ = (p); \
	__CPROVER_assert(p_ == above + stairs->seen && stairs->seen + 16 <= bytes, "the next unread pixels above"); \
	stairs->seen += 16; \
	png_load(p_, (lane)); \
})
#define PNG_SEE_AHEAD(l, corner_, up, k, two, probe_) ({ \
	const uint8_t *const up_ = (up); \
	__CPROVER_assert(up_ == above + stairs->seen && stairs->seen + 64 <= bytes, "the next unread pixels above"); \
	predicts_above((l), (corner_), up_, (k), (two), (probe_)); \
})
#define PNG_PUT_NEXT(k, dest, n) do { \
	__CPROVER_assert((dest) == PNG_STAIR(k) + stairs->stored[k] && stairs->stored[k] + (n) <= stairs->seen, \
		"the next pixels of this row, and nothing above is still needed there"); \
	stairs->stored[k] += (n); \
} while (0)
#define PNG_PUT_PIXEL(dest, v, lane) do { \
	uint8_t *const dest_ = (dest); \
	PNG_PUT_NEXT(lane, dest_, 4); \
	png_put_pixel(dest_, (v), (lane), png_size(4)); \
} while (0)
/* Four or 16 pixels for each row, one row after the other */
#define PNG_PUT_FOURS(call, n, dest, ...) do { \
	uint8_t *const dest_ = (dest); \
	PNG_PUT_NEXT(stairs->next, dest_, n); \
	stairs->next = (stairs->next + 1) % 4; \
	call(dest_, __VA_ARGS__); \
} while (0)
#define PNG_UNDO_FOUR(expected_, reader, data, up, p, q, s, t, k, lanes_) do { \
	const PngReader *const r_ = (reader); \
	const uint8_t *const p_ = (data), *const up_ = (up); \
	uint8_t *const a_ = (p), *const b_ = (q), *const c_ = (s), *const d_ = (t); \
	const int kind_ = (k); \
	__CPROVER_assert(r_ == r && p_ == row && up_ == above && a_ == a && b_ == b && c_ == c && d_ == d && kind_ == (expected_), \
		"keep the four outputs, predictor input, payload and filter in their roles"); \
	undo_four_rows(r_, p_, up_, a_, b_, c_, d_, kind_, lanes_); \
} while (0)

/* Arguments at the boundary of the row proofs. The value of each actual
 * argument is checked once and then passed on. The filter and payload
 * come from the same position as in Places.emit, once or twice. */
#define png_next_slot(r) png_says_slot((r)->said, (r)->direct)

#define PNG_CLAMP(i, last) ((i) > (last) ? (last) : (i))
#define PNG_OFFSET(r, n) PNG_CLAMP(PRODUCT(n, (r)->pixel_stride), (r)->last)
#define PNG_PIXEL_AT(r, n) ((r)->pixels + PNG_OFFSET(r, n))
/* Reserve both places before looking for the second filter. */
#define PNG_BATCH_SIZE(r) ((r)->direct && (r)->window[(r)->row] >= 3 && (r)->left >= 2 * (r)->stride ? 2 : 1)
#define PNG_PARTIAL(r) ((r)->out - (r)->row < (r)->stride || \
	(PNG_BATCH_SIZE(r) == 2 && (r)->out - (r)->row < 2 * (r)->stride))
/* Only a row that could go with another one can wait for four. The window has room for them, or it has it once it has moved. */
#define PNG_FOUR_WAIT(r) ((r)->direct && (r)->window[(r)->row] >= 3 && (r)->left >= 4 * (r)->stride && (r)->out - (r)->row < 4 * (r)->stride && \
	((r)->out < (r)->end || 4 * (r)->stride <= ZLIB_HISTORY))
#define PNG_AWAIT(r) ((r)->left < (r)->stride || PNG_PARTIAL(r) || PNG_FOUR_WAIT(r))
#define PNG_DUE(r) ((r)->waiting || (r)->again)
#define PNG_NEEDS_DRAIN(r) (PNG_DUE(r) && ((r)->left < (r)->stride || \
	((r)->out - (r)->row >= (r)->stride && (!PNG_ROOM_FOR(r, PNG_BATCH_SIZE(r)) || (PNG_COULD_BE_FOUR(r) && !PNG_ROOM_FOR_FOUR(r))))))
/* Four rows need places next to each other, so the ring is full earlier for them. */
#define PNG_COULD_BE_FOUR(r) ((r)->direct && (r)->window[(r)->row] >= 3 && (r)->w >= 4 && (r)->left >= 4 * (r)->stride)

/* Any byte outside the two write ranges keeps its value. PNG slots
 * include their vector padding. On a plain canvas the next row is
 * still unreconstructed. PngStore.separate covers all live slots. */
#define PNG_HITS(r, place, at) PNG_IN_RANGE(at, PNG_OFFSET(r, place), 4 * (r)->w + SLACK)
#define PNG_TOUCHES(r, place) PNG_HITS(r, place, png_held)
#define PNG_PRESERVES(r, n, old) PNG_KEEPS_BYTE((r)->pixels, (r)->last + 4 * (r)->full_w, \
	PNG_TOUCHES(r, NEXT_PLACE(r)) || ((n) == 2 && PNG_TOUCHES(r, NEXT_PLACE(r) + 1)), old)

/* describe_rows installs these lanes. The CBMC model of a bitwise OR
 * looks at the 16-bit lanes of the opaque mask (wasm_simd128.h). */
#define PNG_LANE(order_, opaque_, step_, k) ((order_).b[(k) % 16] == \
	((k) % 16 / 4 * (step_) + ((k) % 4 == 3 ? (step_) - 1 : 2 - (k) % 4)) && \
	(uint16_t) (opaque_).h[(k) % 16 / 2] == ((step_) == 3 && (k) % 4 >= 2 ? 0xff00 : 0))
#define PNG_READY_LANE(r, k) PNG_LANE((r)->order, (r)->opaque, (r)->step, k)
#define PNG_READY(r) ((!(r)->direct || PNG_LANES(r)) && ((r)->entries || PNG_SAMPLE_LANES(r)))
#define PNG_PLAIN(r, in_, out_, n) whichever(png_component, 4 * (r)->w, png_component >= (n) || \
	!PNG_READY_LANE(r, png_component) || PNG_PLAIN_VALUE((r)->step, in_, out_, png_component))

/* Track one component of each of the one or two pixels at an arbitrary
 * column. The formula proofs for png_rows check what the kernels return.
 * Here we sample their result at the call, before the decoder can make
 * another call or return. The counter excludes an early return that
 * never called a kernel, even if the destination already had that color. */
typedef struct {
	unsigned calls, rows, row, y, slot, keyed;
	int corrected;
	uint8_t first, second;
} PngRestored;
#define PNG_OBSERVER , PngRestored *restored
#define PNG_GET(r, p) ((uint32_t) png_component < 4 * (r)->w ? (p)[png_component] : 0)
#define PNG_MADE(n, first_, second_) do { \
	made.calls++; \
	made.rows = (n); \
	made.row = r->row; \
	made.y = r->y; \
	made.slot = slot; \
	made.first = PNG_GET(r, first_); \
	if ((n) == 2) made.second = PNG_GET(r, second_); \
} while (0)
/* Even on malformed layouts the first value can only change if
 * correcting the second slot actually reaches that byte. */
#define PNG_ALIASED(r, i) PNG_HITS(r, (i) + 1, PNG_OFFSET(r, i) + png_component)
#define PNG_RESTORED(r, result_, n, old) ( \
	(result_)->calls == old((result_)->calls) + 1 && (result_)->rows == (n) && \
	(result_)->row == (r)->row && (result_)->y == (r)->y && (result_)->slot == NEXT_PLACE(r) && \
	(result_)->corrected == (!(r)->direct && !(r)->entries && (r)->levels) && \
	(result_)->keyed == ((r)->keyed ? (n) : 0) && \
	((n) == 2 && (r)->keyed && PNG_ALIASED(r, NEXT_PLACE(r)) || \
		(result_)->first == PNG_GET(r, PNG_PIXEL_AT(r, NEXT_PLACE(r)))) && \
	((n) == 1 || (result_)->second == PNG_GET(r, PNG_PIXEL_AT(r, NEXT_PLACE(r) + 1))))

/* The cases of a proof leave out the calls that they can't reach. */
#define PNG_ONLY(c) do { __CPROVER_assert(c, "the case for this call"); __CPROVER_assume(c); } while (0)
#define PNG_DIRECT_ARGS(reader, data, up, dest) \
	const PngReader *const r_ = (reader); \
	const uint8_t *const p_ = (data), *const up_ = (up); \
	uint8_t *const dst_ = (dest); \
	__CPROVER_assert(r_ == r && r->direct && !made.rows && p_ == raw + 1 && dst_ == target && \
		up_ == (r->y ? PNG_PIXEL_AT(r, r->newest) : r->zeros), "the next payload, its row above and its slot")
#define PNG_ONE(reader, data, up, dest, kind) do { \
	PNG_DIRECT_ARGS(reader, data, up, dest); \
	const int k_ = (kind); \
	__CPROVER_assert(k_ == raw[0], "the filter just before this payload"); \
	PNG_ONLY(PNG_IS_DIRECT && !PNG_OTHER_WAY); \
	direct_row(r_, p_, up_, dst_, k_); \
	PNG_MADE(1, dst_, dst_); \
} while (0)
#define PNG_TWO(call, paeth_, reader, data, up, dest, other) do { \
	PNG_DIRECT_ARGS(reader, data, up, dest); \
	uint8_t *const b_ = (other); \
	__CPROVER_assert(b_ == PNG_PIXEL_AT(r, slot + 1) && raw[0] >= 3 && raw[r->stride] == raw[0] && \
		(raw[0] == 4) == (paeth_), "two successive rows with the same filter"); \
	PNG_ONLY(PNG_IS_DIRECT && PNG_OTHER_WAY); \
	call(r_, p_, up_, dst_, b_); \
	PNG_MADE(2, dst_, b_); \
} while (0)
#define PNG_PAINT(reader, data, dest, kind) do { \
	const PngReader *const r_ = (reader); \
	const uint8_t *const p_ = (data); \
	uint8_t *const dst_ = (dest); \
	const int k_ = (kind); \
	__CPROVER_assert(r_ == r && !r->direct && !made.rows && p_ == raw + 1 && k_ == raw[0] && dst_ == target, \
		"one filter and the payload just behind it, for the chosen slot"); \
	PNG_ONLY(!PNG_IS_DIRECT); \
	paint_row(r_, p_, dst_, k_); \
	PNG_MADE(1, dst_, dst_); \
	/* It has proven that. */ \
	made.corrected = !r->entries && r->levels; \
	made.keyed = !!r->keyed; \
} while (0)
#define PNG_HIDE(reader, dest) do { \
	PNG_ONLY(PNG_IS_DIRECT); \
	const PngReader *const r_ = (reader); \
	uint8_t *const dst_ = (dest); \
	__CPROVER_assert(r_ == r && made.keyed < made.rows && dst_ == PNG_PIXEL_AT(r, slot + made.keyed), \
		"apply the key once in each decoded slot"); \
	hide_colors(r_, dst_); \
	if (made.keyed) made.second = PNG_GET(r, dst_); \
	else made.first = PNG_GET(r, dst_); \
	made.keyed++; \
} while (0)
/* The steps of paint_row(), each once and in this order */
#define PNG_SAMPLE(reader, data, kind) do { \
	const PngReader *const r_ = (reader); \
	const uint8_t *const p_ = (data); \
	const int k_ = (kind); \
	__CPROVER_assert(r_ == r && !sampled && p_ == in && k_ == filter, "restore this row with its filter"); \
	sample_row(r_, p_, k_, &sample); \
	sampled = 1; \
} while (0)
#define PNG_PIXELS_STEP(ready, reader, dest, text) \
	const PngReader *const r_ = (reader); \
	uint8_t *const dst_ = (dest); \
	__CPROVER_assert(r_ == r && dst_ == out && (ready), text)
#define PNG_COLORS(call, which, reader, dest) do { \
	PNG_ONLY(which); \
	PNG_PIXELS_STEP(sampled && !painted, reader, dest, "convert this reader's samples to pixels in the chosen slot"); \
	call(r_, dst_); \
	painted = 1; \
} while (0)
#define PNG_CORRECT(call, deep_, reader, dest) do { \
	PNG_ONLY(!PNG_HAS_TABLE); \
	PNG_PIXELS_STEP(painted && !adjusted && !hidden && (deep_) == (r->depth == 16), reader, dest, "adjust the colors of that slot before testing the key"); \
	call(r_, dst_); \
	adjusted = 1; \
} while (0)
#define PNG_HIDE_SAMPLES(reader, dest) do { \
	PNG_PIXELS_STEP(painted && !hidden, reader, dest, "apply the key once"); \
	hide_samples(r_, dst_); \
	hidden = 1; \
} while (0)

/* The last kernel whose destination includes png_held. At the end
 * of a batch any change is accounted for by one of the new slots.
 * When this is our pixel component we also have its exact value,
 * even if other rows and copies have followed. Only a malformed
 * non-ring reader could overflow the waiting counter. */
typedef struct {
	unsigned wrote, slot;
	uint8_t value;
} PngBatch;
#define PNG_BATCH , PngBatch *batch
#define PNG_FIRST_SLOT(r, old) (old((r)->waiting) ? old((r)->newest) + 1 : \
	 (r)->direct ? old((r)->newest) == 0 : 1 - old((r)->newest) % 2)
#define PNG_APPENDED(r, old) ((r)->waiting < old((r)->waiting) || \
	((r)->waiting == old((r)->waiting) ? (r)->newest == old((r)->newest) : \
	 (r)->newest + 1 == PNG_FIRST_SLOT(r, old) + PNG_CHANGE(r, waiting, old)))
#define PNG_COPIES(r, old) ((r)->again >= old((r)->again) && \
	((r)->again == old((r)->again) || ((r)->ring && !(r)->interlaced && (r)->depth != 16)) && \
	(!old((r)->again) || (r)->waiting == old((r)->waiting)))
#define PNG_LAST_STORE(r, b, old) whichever(png_held, (int) (r)->last + 4 * (r)->full_w, (b)->wrote ? \
		((!(r)->ring || (b)->slot <= (r)->newest) && \
		 ((r)->waiting < old((r)->waiting) || (r)->newest - (b)->slot < PNG_CHANGE(r, waiting, old)) && \
		 PNG_TOUCHES(r, (b)->slot) && \
		 ((uint32_t) png_component >= 4 * (r)->w || PNG_OFFSET(r, (b)->slot) + png_component != png_held || \
			(r)->pixels[png_held] == (b)->value)) : (r)->pixels[png_held] == old((r)->pixels[png_held]))
#define PNG_REMEMBER(place, component) do { \
	batch->wrote = 1; \
	batch->slot = (place); \
	batch->value = (component); \
} while (0)

/* Four rows at the same time. For the arbitrary byte png_held, only the last one that includes it
 * counts, like for the others. Its value is taken as soon as this row is complete. If it isn't
 * component png_component there, PNG_LAST_STORE says nothing about the value. */
#define PNG_NOTE(k) do { if (PNG_TOUCHES(r, slot + (k))) PNG_REMEMBER(slot + (k), \
	png_held < (int) (r)->last + 4 * (r)->full_w ? (r)->pixels[png_held] : 0); } while (0)
#define PNG_NOTE_LAST() do { \
	if (PNG_TOUCHES(r, slot + 3)) PNG_NOTE(3); \
	else if (PNG_TOUCHES(r, slot + 2)) PNG_NOTE(2); \
	else if (PNG_TOUCHES(r, slot + 1)) PNG_NOTE(1); \
	else PNG_NOTE(0); \
} while (0)
/* The cases of the proof leave out the calls that they can't reach. */
/* The same if they have several filters */
#define PNG_FOUR_MIXED(call, reader, data, up, first_, second_, third_, last_) do { \
	const PngReader *const r_ = (reader); \
	const uint8_t *const p_ = (data), *const up_ = (up); \
	uint8_t *const a_ = (first_), *const b_ = (second_), *const c_ = (third_), *const d_ = (last_); \
	__CPROVER_assert(r_ == r && r->direct && !restored && p_ == r->window + r->row && \
		up_ == (r->y ? PNG_PIXEL_AT(r, r->newest) : r->zeros), "the next rows and the one above them"); \
	__CPROVER_assert(a_ == PNG_PIXEL_AT(r, slot) && b_ == PNG_PIXEL_AT(r, slot + 1) && c_ == PNG_PIXEL_AT(r, slot + 2) && \
		d_ == PNG_PIXEL_AT(r, slot + 3), "the next four slots"); \
	call(r_, p_, up_, a_, b_, c_, d_); \
	PNG_NOTE_LAST(); \
	restored = 4; \
} while (0)
#define PNG_FOUR(call, paeth_, reader, data, up, first_, second_, third_, last_) do { \
	const PngReader *const r_ = (reader); \
	const uint8_t *const p_ = (data), *const up_ = (up); \
	uint8_t *const a_ = (first_), *const b_ = (second_), *const c_ = (third_), *const d_ = (last_); \
	__CPROVER_assert(r_ == r && r->direct && !restored && p_ == r->window + r->row + 1 && \
		up_ == (r->y ? PNG_PIXEL_AT(r, r->newest) : r->zeros), "the next payload and its row above"); \
	__CPROVER_assert(a_ == PNG_PIXEL_AT(r, slot) && b_ == PNG_PIXEL_AT(r, slot + 1) && c_ == PNG_PIXEL_AT(r, slot + 2) && \
		d_ == PNG_PIXEL_AT(r, slot + 3), "the next four slots"); \
	__CPROVER_assert(p_[-1] >= 3 && p_[r->stride - 1] == p_[-1] && p_[2 * r->stride - 1] == p_[-1] && p_[3 * r->stride - 1] == p_[-1] && \
		(p_[-1] == 4) == (paeth_), "four successive rows with the same filter"); \
	__CPROVER_assert(!!PNG_IS_PAETH == (paeth_), "the case for this filter"); \
	if (!!PNG_IS_PAETH == (paeth_)) { \
		call(r_, p_, up_, a_, b_, c_, d_); \
		PNG_NOTE_LAST(); \
		restored = 4; \
	} \
} while (0)
#define PNG_HIDE_FOUR(reader, first_, second_, third_, last_) do { \
	const PngReader *const r_ = (reader); \
	uint8_t *const a_ = (first_), *const b_ = (second_), *const c_ = (third_), *const d_ = (last_); \
	__CPROVER_assert(r_ == r && restored == 4 && !hidden && a_ == a && b_ == b && c_ == c && d_ == d, "apply the key once in each slot"); \
	__CPROVER_assert(PNG_HAS_KEY, "the case with a key"); \
	if (PNG_HAS_KEY) { \
		hide_rows(r_, a_, b_, c_, d_); \
		PNG_NOTE_LAST(); \
		hidden = 4; \
	} \
} while (0)
#define PNG_FOUR_STORED(r, b, done, old) ( \
	((done) && (b)->wrote && (b)->slot - NEXT_PLACE(r) < 4 && PNG_TOUCHES(r, (b)->slot) && \
		whichever(png_held, (int) (r)->last + 4 * (r)->full_w, (uint32_t) png_component >= 4 * (r)->w || \
			PNG_OFFSET(r, (b)->slot) + png_component != png_held || (r)->pixels[png_held] == (b)->value)) || \
	((b)->wrote == old((b)->wrote) && (b)->slot == old((b)->slot) && (b)->value == old((b)->value) && \
		PNG_KEEPS_BYTE((r)->pixels, (r)->last + 4 * (r)->full_w, 0, old)))

/* A row consists of the bytes behind those of the last one, and the window has them. */
#define PNG_READS(r) __CPROVER_assert(png_says_holds(r->said, r->window, r->value), "the next bytes of the stream")
/* A copy consumes a filter and payload but takes no new slot. A pair consumes
 * two of each, and cannot wrap around in the ring. Four rows are two pairs. */
#define PNG_REPEATS(reader) ({ \
	const PngReader *const r_ = (reader); \
	__CPROVER_assert(r_ == r && PNG_SAYS(r), "compare the next row"); \
	const int same_ = repeats(r_); \
	if (same_) { \
		__CPROVER_assert(r->ring && !r->interlaced && r->y, "copies only in a plain ring after its first row"); \
		__CPROVER_assert(png_says_may_copy(r->said, r->ring) && png_says_same(r->said, r->window), "this row is the same"); \
		PNG_READS(r); \
		r->said = png_says_copy(r->said); \
	} \
	same_; \
})
#define PNG_DECODE(reader) ({ \
	const PngReader *const r_ = (reader); \
	__CPROVER_assert(r_ == r && PNG_SAYS(r) && !r->again, "no new slot after a pending copy"); \
	PngRestored record_ = { 0 }; \
	const int n_ = decode_rows(r_, &record_); \
	__CPROVER_assert(png_says_may_decode(r->said, n_, r->direct, r->ring), "the bytes and the room for the whole batch"); \
	if (n_ == 2 && PNG_TOUCHES(r, record_.slot + 1)) \
		PNG_REMEMBER(record_.slot + 1, record_.second); \
	else if (PNG_TOUCHES(r, record_.slot)) \
		PNG_REMEMBER(record_.slot, record_.first); \
	PNG_READS(r); \
	r->said = png_says_decode(r->said, n_, r->direct); \
	n_; \
})

#define PNG_DECODE_FOUR(reader) ({ \
	const PngReader *const r_ = (reader); \
	__CPROVER_assert(r_ == r && PNG_SAYS(r) && !r->again, "no new slot after a pending copy"); \
	__CPROVER_assert(!r->ring || r->w < 4 || r->left < 4 * r->stride || r->out - r->row < 4 * r->stride || NEXT_PLACE(r) <= PNG_ROWS - 4, \
		"room for four rows when the reader tries them together"); \
	const int done_ = decode_four(r_, batch); \
	if (done_) { \
		__CPROVER_assert(png_says_may_decode(r->said, 2, r->direct, r->ring), "the bytes and the room for the first pair"); \
		PNG_READS(r); \
		r->said = png_says_decode(r->said, 2, r->direct); \
		__CPROVER_assert(png_says_may_decode(r->said, 2, r->direct, r->ring), "the bytes and the room for the second pair"); \
		PNG_READS(r); \
		r->said = png_says_decode(r->said, 2, r->direct); \
	} \
	done_; \
})

/* Keep the entire pending payload as well as the history. The coordinates
 * of every surviving byte move to the left by the same amount. */
#define PNG_FROM(r) PNG_CLAMP((r)->out < 32768 ? 0 : (r)->out - 32768, (r)->row)
#define PNG_MOVE(dest, src, amount) do { \
	uint8_t *const to_ = (dest); \
	const uint8_t *const from_ = (src); \
	const size_t n_ = (amount); \
	__CPROVER_assert(!moved_window && to_ == r->window && from_ == r->window + skip && n_ == r->out - skip, \
		"retain all unconsumed bytes and the last 32768 history bytes"); \
	memmove(to_, from_, n_); \
	moved_window = 1; \
} while (0)

/* read_pixels offers the same part again after ZLIB_FULL. Only MORE
 * advances the input. END may fall in a suffix of unneeded bytes. */
#define PNG_COMPLETE(reader) ({ \
	PngReader *const r_ = (reader); \
	__CPROVER_assert(r_ == r && !checked, "first process the rows already received"); \
	checked = 1; \
	PngBatch batch_ = { 0 }; \
	const int done_ = complete_rows(r_, &batch_); \
	if (batch_.wrote && png_held >= 0 && png_held < (int) r->last + 4 * r->full_w) \
		r->shown = r->pixels[png_held]; \
	done_; \
})
#define PNG_HISTORY(reader) do { \
	PngReader *const r_ = (reader); \
	__CPROVER_assert(r_ == r && r->out >= r->end, "only slide a full window"); \
	keep_history(r_); \
} while (0)
#define PNG_INFLATE(decompressor, part, length, output, done, stop) ({ \
	ZlibReader *const z_ = (decompressor); \
	const uint8_t *const in_ = (part); \
	uint8_t *const win_ = (output); \
	size_t *const pos_ = (done); \
	const size_t n_ = (length), end_ = (stop); \
	__CPROVER_assert(!offered && z_ == r->z && in_ == data + first_fed && n_ == size - first_fed && \
		first_fed < size && win_ == r->window && pos_ == &r->out && end_ == PNG_CLAMP(r->row + r->left, r->end), \
		"offer precisely the unread part and append at the end of this window"); \
	offered = 1; \
	__CPROVER_assert(ZLIB_DUTY(z_, n_, *pos_), "the same part again, or the next one, behind the last bytes of the output"); \
	__CPROVER_assert(z_->told.arrived == r->stream + first_fed + (z_->waits ? 0 : n_), "the part begins where the stream goes on"); \
	__CPROVER_assert((uint32_t) z_->told.written == r->said.gone + r->out, "the window ends where the output goes on"); \
	const size_t had_ = r->out; \
	const int result_ = zlib_read(z_, in_, n_, win_, pos_, end_); \
	/* These are the next bytes of the stream. The promise of zlib_read says that the others stay. */ \
	if (PNG_SOUGHT(r) >= had_ && PNG_SOUGHT(r) < r->out) \
		r->value = r->window[PNG_SOUGHT(r)]; \
	__CPROVER_assert(png_says_may_receive(r->said, r->out - had_), "no more than the rows need, and a few bytes"); \
	r->said = png_says_receive(r->said, r->out - had_); \
	r->broken = result_ == ZLIB_ERROR || (result_ == ZLIB_END && r->out < r->row + r->left); \
	result_; \
})

#define PNG_LENGTH(c) (((uint32_t) (c)[0] << 24) | ((uint32_t) (c)[1] << 16) | ((c)[2] << 8) | (c)[3])
#define PNG_IS_DATA(c) ((c)[4] == 'I' && (c)[5] == 'D' && (c)[6] == 'A' && (c)[7] == 'T')
#define PNG_CHUNK() \
	const size_t at_chunk = r->pos; \
	const uint8_t *const start_ = src + at_chunk; \
	__CPROVER_assert(EMPTY_CHUNK == 12 && chunk == start_ && n == PNG_LENGTH(start_) && \
		(type == IDAT) == PNG_IS_DATA(start_), "the length and name of the next chunk")
#define PNG_DATA(reader, bytes_, n_) ({ \
	PngReader *const r_ = (reader); \
	const uint8_t *const p_ = (bytes_); \
	const size_t size_ = (n_); \
	__CPROVER_assert(r_ == r && !provided && PNG_IS_DATA(start_) && p_ == start_ + 8 && \
		size_ == PNG_CLAMP(PNG_LENGTH(start_), len - at_chunk - 8) && r->fed == already, \
		"offer the available prefix of this IDAT with its original cursor"); \
	/* If the decompressor may keep bytes back, the next chunk has others. So nobody forgets what it has kept. */ \
	__CPROVER_assert(!r->z->follows || (at_chunk + 12 + PNG_LENGTH(start_) + 8 < len && PNG_IS_DATA(start_ + 12 + PNG_LENGTH(start_)) && \
		PNG_LENGTH(start_ + 12 + PNG_LENGTH(start_))), "only wait for the data of a next chunk that has some"); \
	provided = 1; \
	const int read_ = read_pixels(r_, p_, size_); \
	r->length = PNG_LENGTH(start_); \
	read_; \
})

/* The outer loops, including a suspension to empty the ring, must keep
 * the reader, the file, filter and output frame together. */
#define PNG_PART_ARGS(from_, size_, reader, data, length) \
	PngReader *const r_ = (reader); \
	const uint8_t *const data_ = (data); \
	const size_t len_ = (length); \
	__CPROVER_assert(r_ == r && data_ == (from_) && len_ == (size_), "the same reader and file")
#define PNG_READ_INFO(...) ({ \
	PNG_PART_ARGS(img->src, img->len, __VA_ARGS__); \
	read_info(r_, data_, len_); \
})
#define PNG_TURN(from_, size_) ({ \
	const uint8_t *const data_ = (from_); \
	const size_t len_ = (size_); \
	__CPROVER_assert(data_ == img->src && len_ == img->len, "look for the orientation in the whole file"); \
	png_orientation(data_, len_); \
})
#define PNG_READER_STEP(call, reader) ({ \
	PngReader *const r_ = (reader); \
	__CPROVER_assert(r_ == r, "initialize this reader"); \
	call(r_); \
})
#define PNG_IMAGE_STEP(call, reader, image) ({ \
	PngReader *const r_ = (reader); \
	Image *const img_ = (image); \
	__CPROVER_assert(r_ == r && img_ == img, "this reader and this image"); \
	call(r_, img_); \
})
#define PNG_HANDOFF(call, alpha_, image, width, height, turn, transparent) ({ \
	Image *const img_ = (image); \
	const int w_ = (width), h_ = (height), orientation_ = (turn), a_ = (transparent); \
	__CPROVER_assert(img_ == img && w_ == r->full_w && h_ == r->full_h && a_ == (alpha_) && \
		orientation_ == (r->orientation ? r->orientation : 1), "hand off the full image with its original orientation"); \
	call(img_, w_, h_, orientation_, a_); \
})
#define PNG_READ_DATA(ring_, from_, size_, ...) ({ \
	PNG_PART_ARGS(from_, size_, __VA_ARGS__); \
	__CPROVER_assert(!!r->ring == (ring_), "use the selected delivery method"); \
	read_image_data(r_, data_, len_); \
})
#define PNG_FILTER_ARGS(filter_, result_, state, dst) \
	Filter *const f_ = (state); \
	uint8_t *const frame_ = (dst); \
	__CPROVER_assert(r->ring && f_ == (filter_) && frame_ == (result_), "the same ring, filter and frame")
#define PNG_READ_RING(call, filter_, result_, from_, size_, reader, state, dest, data, length) ({ \
	PNG_PART_ARGS(from_, size_, reader, data, length); \
	PNG_FILTER_ARGS(filter_, result_, state, dest); \
	call(r_, f_, frame_, data_, len_); \
})
#define PNG_TAKE(reader, state, dest) do { \
	PngReader *const r_ = (reader); \
	PNG_FILTER_ARGS(f, frame, state, dest); \
	__CPROVER_assert(!taken && status == RING_FULL && r_ == r, "drain the reader that signaled a full ring"); \
	take_rows(r_, f_, frame_); \
	taken = 1; \
} while (0)

/* Places in a canvas, including the clamp used outside a valid image.
 * On the rows of put and take the offset never exceeds canvas_last. */
#define PNG_CANVAS_AT(r, y_) ((r)->canvas + PNG_CLAMP(PRODUCT((r)->resizing ? (y_) / 2 : (y_), \
	4 * (r)->full_w), (r)->canvas_last))

/* Every bit of a is one of b. */
#define PNG_ONLY_BITS_OF(a, b) (!((a) & ~(b)))
/* Only the pixels of a row that arrives change. */
#define PNG_CANVAS_SIZE(r) ((int) ((r)->canvas_last + 4 * (r)->full_w))
#define PNG_CANVAS_BYTE(r) (any_canvas_byte >= 0 && any_canvas_byte < PNG_CANVAS_SIZE(r) ? (r)->canvas[any_canvas_byte] : 0)
#define PNG_UNDRAWN(r, was) whichever(any_canvas_byte, PNG_CANVAS_SIZE(r), drawn || (r)->canvas[any_canvas_byte] == (was))
static void
png_draws_nothing(void)
{
	drawn = 0;
}

/* The byte with this place in the row, if it's there */
static void
png_draws(PngPass shape, uint32_t place, uint32_t bytes)
{
	drawn |= place < bytes && place / 4 >= shape.column && !((place / 4 - shape.column) & (shape.right - 1));
}

#define PNG_PUT(to, from, size) do { \
	uint8_t *const to_ = (to); \
	const uint8_t *const from_ = (from); \
	const size_t n_ = (size); \
	__CPROVER_assert(n_ == 4 && from_ == in + 4 * copied && \
		to_ == out + 4 * (shape.column + copied * shape.right), "the next pass pixel goes to its column"); \
	memcpy(to_, from_, n_); \
	copied++; \
} while (0)

#define PNG_SLOT(r, k) ((r)->pixels + PRODUCT(k, (r)->pixel_stride))
#define PNG_ADD(reader, src, y_) do { \
	const PngReader *const r_ = (reader); \
	const uint8_t *const in_ = (src); \
	const unsigned row_ = (y_); \
	__CPROVER_assert(r_ == r && row_ == first + sent && in_ == PNG_SLOT(r, place + sent), \
		"the next pending row goes to the canvas"); \
	add_pass_row(r_, in_, row_); \
	sent++; \
} while (0)

/* The resizer's calls receive the same filter state and frame each time.
 * The last pass, if any, alternates saved even rows and incoming odd rows. */
#define PNG_RESIZE_ARGS(filter_, src_, bytes_, rows_, output_) \
	Filter *const f_ = (filter_); \
	const uint8_t *const in_ = (src_); \
	const size_t stride_ = (bytes_); \
	const int count_ = (rows_); \
	uint8_t *const frame_ = (output_); \
	__CPROVER_assert(f_ == f && frame_ == frame, "the same filter and frame")
#define PNG_PAIR(...) do { \
	PNG_RESIZE_ARGS(__VA_ARGS__); \
	__CPROVER_assert(stride_ == 0 && count_ == 1 && in_ == (sent % 2 == 0 ? \
		PNG_CANVAS_AT(r, 2 * (first + sent / 2)) : PNG_SLOT(r, place + sent / 2)), \
		"one even row and then one odd row"); \
	resize_rows(f_, in_, stride_, count_, frame_); \
	sent++; \
} while (0)

/* take_rows drains the entire batch. Copies, if any, follow the last new
 * row. Only a finished interlaced pass can advance or emit an odd tail. */
#define PNG_DRAIN(...) do { \
	PNG_RESIZE_ARGS(__VA_ARGS__); \
	if (r->interlaced) { \
		__CPROVER_assert(last && r->resizing && r->full_h % 2 && !emitted && \
			in_ == PNG_CANVAS_AT(r, r->full_h - 1) && !stride_ && count_ == 1, "only the unpaired final even row"); \
	} else if (count && !emitted) { \
		__CPROVER_assert(in_ == PNG_SLOT(r, place) && stride_ == r->pixel_stride && count_ == count, \
			"deliver the pending slots in order"); \
	} else { \
		__CPROVER_assert(emitted == count && again && in_ == PNG_SLOT(r, r->newest) && !stride_ && count_ == again, \
			"deliver all copies from the newest slot"); \
	} \
	resize_rows(f_, in_, stride_, count_, frame_); \
	emitted += count_; \
} while (0)

#define PNG_BATCH_ARGS(reader, start_, j_, n_, pair_) \
	const PngReader *const r_ = (reader); \
	const int place_ = (start_), rows_ = (n_); \
	const unsigned first_ = (j_); \
	__CPROVER_assert(r_ == r && r->interlaced && !batches && (r->pass == 6 && r->resizing) == (pair_) && \
		first_ == first && rows_ == count && place_ == place, "transfer exactly the pending pass rows"); \
	batches++
#define PNG_SAVE(reader, start_, j_, n_) do { \
	PNG_BATCH_ARGS(reader, start_, j_, n_, 0); \
	add_pass_rows(r_, place_, first_, rows_); \
} while (0)
#define PNG_ALTERNATE(reader, filter_, dst_, start_, j_, n_) do { \
	PNG_BATCH_ARGS(reader, start_, j_, n_, 1); \
	Filter *const f_ = (filter_); \
	uint8_t *const frame_ = (dst_); \
	__CPROVER_assert(f_ == f && frame_ == frame, "the same filter and frame for all pairs"); \
	resize_last_pass(r_, f_, frame_, place_, first_, rows_); \
} while (0)
#define PNG_ADVANCE(reader) ({ \
	PngReader *const r_ = (reader); \
	__CPROVER_assert(r_ == r && !r->left && !advanced && batches == 1, "advance after delivery of the whole pass"); \
	advanced = 1; \
	const int more_ = next_pass(r_); \
	last = !more_; \
	more_; \
})
