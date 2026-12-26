/* The steps of the PNG reader, for the proofs of ../../png-reader.c.
 *
 * Each of these functions makes the numbers behind a step from those in front of it, and changes
 * nothing. The macros in png-rows.h take a step where the reader does, and prove that this is
 * allowed (may_) and that both have the same numbers then (PNG_SAYS). The compiler doesn't see
 * that. lean.mjs translates this file to ../Spec/PngFollowed.lean, and ../Spec/PngSame.lean proves
 * with it that a reader which only takes these steps gives each pixel once, with the right value. */
#pragma once
#include "lines.h"
#include "png-info.h"

typedef struct {
	/* The pass, the bytes that its other rows still have, and the size of a row with its filter */
	uint32_t pass, left, stride;
	/* In the window: the next row, and the end. And the bytes that have left it in front of these */
	uint32_t row, out, gone;
	/* The rows of this pass so far, and those in the ring as in PngReader */
	uint32_t y, newest, waiting, again;
} PngSteps;

/* The first row and column of a pass, and how far it is to the next ones */
typedef struct {
	uint32_t row, column, down, right;
} PngPass;

/* Any byte of the decompressed data, and any one of a row. They have no anything(): with that,
 * prove.mjs would choose the way for large tables. It is slower here, and CBMC fails with it in
 * png_reader_push(). */
extern int any_png_byte, any_png_place;
/* Whether the reader knows the chunk where it is, see CLOSED in contracts.h */
static _Bool chunk_say;

static PngPass
png_says_pass(uint32_t pass)
{
	return (PngPass) {
		.row = pass == 2 ? 4u : pass == 4 ? 2u : pass == 6 ? 1u : 0u,
		.column = pass == 1 ? 4u : pass == 3 ? 2u : pass == 5 ? 1u : 0u,
		.down = pass < 3 ? 8u : pass < 5 ? 4u : 2u,
		.right = pass < 2 ? 8u : pass < 4 ? 4u : pass < 6 ? 2u : 1u,
	};
}

static uint32_t
png_says_count(uint32_t total, uint32_t first, uint32_t step)
{
	return (total + step - 1 - first) / step;
}

/* The bytes of a row of n pixels, with the filter in front */
static uint32_t
png_says_stride(int depth, int step, uint32_t n)
{
	if (depth < 8)
		return 1 + ((depth == 1 ? n : depth == 2 ? 2 * n : 4 * n) + 7) / 8;
	return 1 + (step == 1 ? n : step == 2 ? 2 * n : step == 3 ? 3 * n : step == 4 ? 4 * n : step == 6 ? 6 * n : 8 * n);
}

/* Before the first byte. Other pictures only have the last pass, with all rows. */
static PngSteps
png_says_start(uint32_t w, uint32_t h, int depth, int step, int interlaced)
{
	const uint32_t columns = interlaced ? png_says_count(w, 0, 8) : w, lines = interlaced ? png_says_count(h, 0, 8) : h;
	const uint32_t stride = png_says_stride(depth, step, columns);
	return (PngSteps) { .pass = interlaced ? 0u : 6u, .left = PRODUCT(lines, stride - 1) + lines, .stride = stride,
		.row = 0, .out = 0, .gone = 0, .y = 0, .newest = 7, .waiting = 0, .again = 0 };
}

/* More bytes, of which the last step of the decompressor can give a few too many */
static int
png_says_may_receive(PngSteps now, uint32_t n)
{
	return now.out - now.row <= now.left + 305 && n <= now.left + 305 - (now.out - now.row);
}

static PngSteps
png_says_receive(PngSteps now, uint32_t n)
{
	return (PngSteps) { .pass = now.pass, .left = now.left, .stride = now.stride, .row = now.row, .out = now.out + n,
		.gone = now.gone, .y = now.y, .newest = now.newest, .waiting = now.waiting, .again = now.again };
}

/* The number that the first byte of the next chunk's data has in the stream, which consists of all
 * chunks with image data. The decompressor has `fed` bytes of this one: none, if it has no image data. */
static uint64_t
png_says_stream(uint64_t stream, uint32_t length, int data, uint32_t fed)
{
	return stream + (data ? length : fed);
}

/* The window has this value at the place of any_png_byte, or doesn't have that. */
static int
png_says_holds(PngSteps now, const uint8_t *window, uint8_t value)
{
	const uint32_t at = (uint32_t) any_png_byte - now.gone;
	return at >= now.out || window[at] == value;
}

/* Only what is in front of the next row and of the last 32768 bytes leaves the window. */
static PngSteps
png_says_slide(PngSteps now)
{
	const uint32_t old = now.out < 32768 ? 0u : now.out - 32768, n = old < now.row ? old : now.row;
	return (PngSteps) { .pass = now.pass, .left = now.left, .stride = now.stride, .row = now.row - n, .out = now.out - n,
		.gone = now.gone + n, .y = now.y, .newest = now.newest, .waiting = now.waiting, .again = now.again };
}

/* The place of the next row in the ring or on the canvas */
static uint32_t
png_says_slot(PngSteps now, int direct)
{
	return now.waiting ? now.newest + 1 : direct ? (now.newest == 0 ? 1u : 0u) : 1 - now.newest % 2;
}

static uint32_t
png_says_bytes(PngSteps now, uint32_t n)
{
	return n == 2 ? 2 * now.stride : now.stride;
}

/* One row, or two at once */
static int
png_says_may_decode(PngSteps now, uint32_t n, int direct, int ring)
{
	return !now.again && (n == 1 || (n == 2 && direct)) && (!ring || !now.waiting || now.newest + n < 8) &&
		png_says_bytes(now, n) <= now.out - now.row && png_says_bytes(now, n) <= now.left;
}

static PngSteps
png_says_decode(PngSteps now, uint32_t n, int direct)
{
	return (PngSteps) { .pass = now.pass, .left = now.left - png_says_bytes(now, n), .stride = now.stride,
		.row = now.row + png_says_bytes(now, n), .out = now.out, .gone = now.gone, .y = now.y + n,
		.newest = png_says_slot(now, direct) + n - 1, .waiting = now.waiting + n, .again = now.again };
}

/* The same row once more: filter 2 with zeros, or the same bytes as before with filter 0 or 1 */
static int
png_says_same(PngSteps now, const uint8_t *window)
{
	const uint32_t at = (uint32_t) any_png_place, filter = window[now.row];
	if (!now.y)
		return 0;
	if (filter == 2)
		return at >= now.stride - 1 || window[now.row + 1 + at] == 0;
	return filter <= 1 && now.row >= now.stride && (at >= now.stride || window[now.row + at] == window[now.row - now.stride + at]);
}

static int
png_says_may_copy(PngSteps now, int ring)
{
	return ring && now.stride <= now.out - now.row && now.stride <= now.left;
}

static PngSteps
png_says_copy(PngSteps now)
{
	return (PngSteps) { .pass = now.pass, .left = now.left - now.stride, .stride = now.stride, .row = now.row + now.stride,
		.out = now.out, .gone = now.gone, .y = now.y + 1, .newest = now.newest, .waiting = now.waiting, .again = now.again + 1 };
}

/* The rows leave the ring in their order, and then the last one as often as it was repeated. */
static PngSteps
png_says_take(PngSteps now)
{
	return (PngSteps) { .pass = now.pass, .left = now.left, .stride = now.stride, .row = now.row, .out = now.out,
		.gone = now.gone, .y = now.y, .newest = now.newest, .waiting = 0, .again = 0 };
}

/* The next pass, which can have no pixels */
static int
png_says_may_next(PngSteps now, int interlaced)
{
	return interlaced && !now.left && !now.waiting && !now.again && now.pass < 6;
}

static PngSteps
png_says_next(PngSteps now, uint32_t w, uint32_t h, int depth, int step)
{
	const PngPass shape = png_says_pass(now.pass + 1);
	const uint32_t columns = png_says_count(w, shape.column, shape.right), lines = png_says_count(h, shape.row, shape.down);
	if (!columns || !lines)
		return (PngSteps) { .pass = now.pass + 1, .left = now.left, .stride = now.stride, .row = now.row, .out = now.out,
			.gone = now.gone, .y = now.y, .newest = now.newest, .waiting = now.waiting, .again = now.again };
	const uint32_t stride = png_says_stride(depth, step, columns);
	return (PngSteps) { .pass = now.pass + 1, .left = PRODUCT(lines, stride - 1) + lines, .stride = stride, .row = now.row,
		.out = now.out, .gone = now.gone, .y = 0, .newest = now.newest, .waiting = now.waiting, .again = now.again };
}

/* No row is left, and all are where they belong. */
static int
png_says_done(PngSteps now, int ring, int interlaced)
{
	return now.left < now.stride && (!ring || now.left || (!now.waiting && !now.again && (!interlaced || now.pass == 6)));
}
