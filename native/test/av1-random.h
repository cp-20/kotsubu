/* What the tests of the AV1 decoder share: random streams, and libaom */
#pragma once
#include <aom/aom_decoder.h>
#include <aom/aomdx.h>
#define smaller smaller_
#include "check.h"
#undef smaller
#include "../av1/frame.h"

/* The status that kotsubu has for damaged data */
static int
usual_status(aom_codec_err_t error)
{
	return error == AOM_CODEC_OK ? 0 : error == AOM_CODEC_UNSUP_BITSTREAM || error == AOM_CODEC_UNSUP_FEATURE ? 415 : 422;
}

static int
sample(const uint8_t *row, int x, int wide)
{
	return wide ? ((const uint16_t *) row)[x] : row[x];
}

/* Random frames can have coefficients that no encoder may write: sums in their transforms need more bits than a decoder has to
 * have. Then decoders can have different results, but they seldom do. */
static long wild, wild_differences;

static int
is_wild(const Decoder *d)
{
	/* This is for columns. Rows can have two more bits in pictures with more than 8. */
	return d->largest_sum >= 1 << (limit(d->sequence->bits + 6, 16, 18) - 1);
}

/* libaom wants the size of each unit. The specification needs none for the last one. It also says that units of unknown
 * types have to be ignored, but libaom refuses those that only have zeros, and delimiters that have anything at all. */
static int
has_odd_unit(const uint8_t *data, uint32_t size)
{
	Unit u;
	for (uint32_t at = 0; at < size;) {
		if (!(data[at] & 2))
			return 1;
		at = next_unit(data, size, at, &u);
		if (!at)
			return 0;
		if (!u.type || (u.type > TILE_LIST && u.type < 15) || (u.type == DELIMITER && u.size))
			return 1;
	}
	return 0;
}

/* Numbers of a few bits each */
typedef struct {
	uint8_t *data;
	uint32_t at;
} Writer;

static void
put(Writer *w, uint32_t value, int bits)
{
	while (bits--) {
		uint8_t *const p = w->data + (w->at >> 3), bit = 128 >> (w->at & 7);
		*p = value >> bits & 1 ? *p | bit : *p & ~bit;
		w->at++;
	}
}

/* A sequence with all kinds of tools, for one frame or for several (`moves`). The size of
 * frames is up to 128. */
static uint32_t
random_sequence(uint8_t *out, int moves)
{
	Writer bits = { out + 2, 0 }, *const b = &bits;
	const int profile = some(3), short_header = !moves && some(2);
	put(b, profile, 3);
	put(b, !moves && (short_header || some(2)), 1);
	put(b, short_header, 1);
	/* One layer of this level, with a size but no times */
	const int level = some(2) ? 31 : 4 * some(4) + some(2);
	put(b, 0, short_header ? 0 : 19);
	put(b, level, 5);
	put(b, 0, !short_header && level > 7);
	const int most = some(4) ? 128 : 16;
	put(b, 7, 4);
	put(b, 7, 4);
	put(b, some(most), 8);
	put(b, some(most), 8);
	put(b, 0, !short_header);
	put(b, some(8), 3);
	if (!short_header) {
		put(b, some(16), 4);
		const int orders = moves ? some(8) > 0 : some(2);
		put(b, orders, 1);
		put(b, some(4), orders ? 2 : 0);
		const int choose = some(2), screen = choose ? 2 : some(2);
		put(b, choose, 1);
		put(b, screen, !choose);
		put(b, 1, screen > 0);
		put(b, some(8), orders ? 3 : 0);
	}
	put(b, some(8), 3);
	const int high = some(2), twelve = profile == 2 && high && some(2), gray = profile != 1 && !some(4);
	put(b, high, 1);
	put(b, twelve, profile == 2 && high);
	put(b, gray, profile != 1);
	const int described = some(2);
	put(b, described, 1);
	/* Matrix 0 needs 4:4:4. */
	const int matrix = some(4) ? 1 + some(9) : 0;
	put(b, 1 << 16 | 1 << 8 | matrix, described ? 24 : 0);
	put(b, some(2), 1);
	if (!gray) {
		const int half_w = profile == 0 || (profile == 2 && (!twelve || some(2))), half_h = profile == 0 || (twelve && half_w && some(2));
		put(b, half_w, twelve);
		put(b, half_h, twelve && half_w);
		put(b, some(3), half_w && half_h ? 2 : 0);
		put(b, some(2), 1);
	}
	put(b, some(2), 1);
	/* The end of a unit */
	put(b, 1, 1);
	while (b->at & 7)
		put(b, 0, 1);
	out[0] = SEQUENCE << 3 | 2;
	out[1] = b->at >> 3;
	return 2 + (b->at >> 3);
}

/* Bits that are 1 with a chance of `ones` / 16 */
static void
random_bits(uint8_t *out, int count, int ones)
{
	for (int i = 0; i < count; i++) {
		out[i] = 0;
		for (int j = 0; j < 8; j++)
			out[i] = out[i] << 1 | (some(16) < (unsigned) ones);
	}
}

/* With 12 bits and large steps, calculations of random coefficients need more
 * than 32 bits, and decoders have different results. Encoders make sure that
 * this doesn't happen. */
static int
is_too_large(const Sequence *q, const Frame *f)
{
	int most = f->step;
	for (int i = 0; i < SEGMENTS; i++)
		if (f->carried.features[i] >> SEGMENT_STEP & 1 && f->step + f->carried.values[i][SEGMENT_STEP] > most)
			most = f->step + f->carried.values[i][SEGMENT_STEP];
	return q->bits == 12 && (f->delta_step || most > 100);
}

static void
damage(uint8_t *data, uint32_t size)
{
	for (int i = some(3); i >= 0; i--)
		data[some(some(2) ? size : 40)] ^= 1 << some(8);
}

/* Random data for all tiles after a header. Returns its end. */
static uint32_t
random_tiles(const Frame *f, uint8_t *header, Writer *w)
{
	const int count = f->tile_columns * f->tile_rows;
	while (w->at & 7)
		put(w, 0, 1);
	put(w, 0, count > 1 ? 8 : 0);
	uint32_t at = w->at >> 3;
	for (int i = 0; i < count; i++) {
		const int columns = f->column_starts[i % f->tile_columns + 1] - f->column_starts[i % f->tile_columns];
		const int rows = f->row_starts[i / f->tile_columns + 1] - f->row_starts[i / f->tile_columns];
		uint32_t size = 200 + columns * rows * 48;
		if (f->tile_size_bytes == 1 && size > 256)
			size = 256;
		if (i < count - 1)
			for (int j = 0; j < f->tile_size_bytes; j++)
				header[at++] = (size - 1) >> 8 * j;
		random_bits(header + at, size, 8);
		at += size;
	}
	return at;
}

/* The tiles of the current row end where their last symbol does, with a bit that is 1 and then zeros. Returns if one of
 * them wasn't like that. */
static int
end_row(const Decoder *d, uint8_t *data)
{
	int changed = 0;
	for (int j = 0; !changed && j < d->frame->tile_columns; j++) {
		const Tile *const t = d->tiles + j;
		const Part *const part = d->parts + d->tile_row * d->frame->tile_columns + j;
		const uint32_t used = end_of_symbols(&t->symbols), last = (used - 1) >> 3, bit = 128 >> ((used - 1) & 7);
		uint8_t *const p = data + part->at;
		if (d->top + d->square < t->bottom || last >= part->size)
			continue;
		changed = (p[last] & (2 * bit - 1)) != bit;
		for (uint32_t k = last + 1; k < part->size; k++)
			changed |= p[k];
		p[last] = (p[last] & -(2 * bit)) | bit;
		memset(p + last + 1, 0, part->size - last - 1);
	}
	return changed;
}
