#include "jpeg-reader.h"
#include <stdlib.h>
#include "geometry.h"
#include "jpeg-bits.h"
#include "jpeg-coefficients.h"
#include "jpeg-pixels.h"
#include "planes.h"
#include "vp8/encoder.h"

enum {
	/* Rows to pass to the resizer at a time */
	RING = 8,
	/* Kernels read and write this much behind a row. */
	SLACK = 32,
	MOST_PARTS = 10, MOST_SCANS = 128,
	MOST_COEFFICIENTS = 4 << 20,   /* bytes in memory */
};

enum Space { YCC, RGB, CMYK, YCCK };

typedef struct {
	int id, h, v, table;           /* sampling factors, and which quantization */
	int size;                      /* of a block in samples */
	int scale;                     /* the binary logarithm of that */
	int across, down;              /* blocks with a part of the picture */
	int width, height;             /* samples with a part of the picture */
	int stride;                    /* blocks from a row to the next */
	size_t row_bytes;              /* of coefficients */
	/* The coefficients of the rows of MCUs from `base` on. For progressive
	 * files, also which ones are not zero, except for the first. */
	int16_t *coefficients;
	uint64_t *found;
	int16_t quant[64];
	int8_t precision[64];          /* bits that are still missing, or -1 for all */
	int seen;
	uint32_t last_dc;              /* the sum of all differences, which can overflow */
	uint8_t *samples;              /* behind a row from those above */
	size_t sample_stride;
	/* For lossy files: the samples are a window of `room` rows from the
	 * whole plane, starting with row `kept`. */
	Plane *plane;
	int kept, room;
} Component;

/* The tables that lane_rows() has for a pair of codes */
typedef union {
	struct {
		uint64_t steps[4 * TABLE];
		Few few;
	};
	uint64_t wide_steps[8 * TABLE];
} LaneCodes;

/* A block of an MCU in the current scan */
typedef struct {
	Component *c;
	const uint16_t *dc, *skip;
	const uint32_t *ac;
	const uint8_t *to;             /* the places of coefficients */
	unsigned last;                 /* the last index of those that matter */
	int step;                      /* blocks from an MCU to the next */
	int x, y;
	int blocks;                    /* from this one to the next component */
	uint8_t *row;                  /* the coefficients of the current row */
	int slot_dc, slot_ac;          /* in the file */
	int slot;                      /* of the tables */
} Part;

struct JpegReader {
	size_t pos;                    /* the next segment, or data of a scan */
	int w, h, components, progressive;
	Component component[4];
	enum Space space;
	int most_h, most_v;
	uint16_t quant[4][64];
	int quant_known;
	Codes dc[4], ac[4];
	int interval;                  /* MCUs between restart markers, or 0 */
	int jfif, adobe, orientation;
	/* The segments of a color profile */
	int profile_parts, profile_seen;
	size_t profile[256], profile_size[256];

	int exact;                     /* no bits can be left out */
	int started;                   /* the first scan */
	int buffered;                  /* there are several scans */
	/* The coefficients of large files with several scans don't fit in memory.
	 * Then all scans are read side by side, for some rows at a time. Each has a
	 * copy of the reader. */
	size_t memory;                 /* for coefficients */
	int band, base;                /* rows of MCUs in memory, and the first one */
	JpegReader *copies, *next;
	int across, down;              /* MCUs of the picture */
	int out_w, out_h;
	int behind;                    /* a row needs samples from the next MCU */
	int unused[MOST_SCANS], scans; /* progressive scans that change nothing */
	size_t ends_at[MOST_SCANS];    /* the markers behind the scans, if they are known */

	/* The current scan */
	int scanning, skipping;
	int averages;                  /* only these are needed: use average_row() */
	int lanes;                     /* use lane_rows() */
	uint8_t *lane_memory;
	int lane_loss;                 /* how much longer that took, see lanes_loss() */
	int mixed;                     /* it needs mixed_first_row() */
	Part part[MOST_PARTS];
	int parts;
	int first, last, high, low;    /* its coefficients and their bits */
	int scan_across, scan_down;    /* its MCUs */
	int x, y;                      /* the next one */
	int left;                      /* MCUs until the next restart marker */
	int restarts;
	unsigned ends;                 /* blocks without further coefficients */
	unsigned tables;               /* which are the shared ones */
	Bits bits;
	int row;                       /* the next row of MCUs to become pixels */
	int rows;
	uint8_t *pixels;
	size_t pixel_stride;
	uint8_t *wide[3];              /* a row of each color at full width */
	int16_t *sums;
};

/* All readers share the tables, which are large but quick to build. */
static Tables shared[4];
static unsigned shared_by, lanes_by, table_sets;
/* For the index behind a coefficient, where it is in its block, in bytes.
 * Others go to the place of the first coefficient, which is written last. */
static uint8_t places[4][256];
/* The bits that are set in a byte */
static uint8_t bit_list[256][8];

static const uint8_t zigzag[64] = {
	0, 1, 8, 16, 9, 2, 3, 10, 17, 24, 32, 25, 18, 11, 4, 5,
	12, 19, 26, 33, 40, 48, 41, 34, 27, 20, 13, 6, 7, 14, 21, 28,
	35, 42, 49, 56, 57, 50, 43, 36, 29, 22, 15, 23, 30, 37, 44, 51,
	58, 59, 52, 45, 38, 31, 39, 46, 53, 60, 61, 54, 47, 55, 62, 63,
};
/* The last index that matters for each size */
static const uint8_t last_index[4] = { 0, 4, 24, 63 };

/* Columns and rows are exchanged, see jpeg-pixels.h. */
INLINE int
place(int index)
{
	return (zigzag[index] & 7) << 3 | zigzag[index] >> 3;
}

JpegReader *
jpeg_reader_new(void)
{
	if (!places[3][64]) {
		for (int i = 0; i < 256; i++)
			for (int j = 0, n = 0; j < 8; j++)
				if (i >> j & 1)
					bit_list[i][n++] = j;
		for (int scale = 1; scale < 4; scale++)
			for (int i = 1; i < 64; i++) {
				const int at = place(i);
				if ((at & 7) >> scale == 0 && at >> 3 >> scale == 0)
					places[scale][i + 1] = 2 * (at >> 3 << scale | (at & 7));
			}
	}
	JpegReader *const r = calloc(1, sizeof(*r));
	if (r)
		r->memory = MOST_COEFFICIENTS;
	return r;
}

void
jpeg_reader_free(JpegReader *r)
{
	if (!r)
		return;
	for (JpegReader *copy = r->copies; copy;) {
		JpegReader *const next = copy->next;
		free(copy);
		copy = next;
	}
	for (int i = 0; i < 4; i++) {
		free(r->component[i].coefficients);
		free(r->component[i].found);
		free(r->component[i].samples);
		plane_free(r->component[i].plane);
	}
	free(r->lane_memory);
	free(r->pixels);
	free(r->wide[0]);
	free(r->sums);
	free(r);
}

int
jpeg_reader_rows(const JpegReader *r)
{
	return r->rows;
}

int
jpeg_scale(int w, int h, int out_w, int out_h)
{
	const int least = least_samples(w, h, out_w, out_h);
	/* The last samples of odd sizes are mixed with what is behind the
	 * picture. That matters most for small ones. */
	if (least >= 4 && w * h <= 512 * 512 && (w | h) & 1)
		return 8;
	return next_samples(least);
}

/* ---- Blocks ---- */

/* Whether there is no room for all coefficients */
INLINE int
reads_bands(const JpegReader *r)
{
	return r->buffered && r->band < r->down;
}

/* The rows of blocks in memory which precede those of the next MCUs */
INLINE int
rows_before(const JpegReader *r, const Component *c)
{
	return r->buffered ? r->y * (r->parts > 1 ? c->v : 1) - r->base * c->v : 0;
}

INLINE int16_t *
block_in(uint8_t *row, int scale, int x)
{
	return (int16_t *) row + (x << (2 * scale));
}

INLINE int16_t *
block_at(const Part *p, int x)
{
	return block_in(p->row, p->c->scale, x);
}

/* Continue at a position from READ_POSITION. */
#define READ_POSITION() (((uint64_t) (uintptr_t) at << 3) + (count & 63))
#define READ_AT(position) (at = (const uint8_t *) (uintptr_t) ((position) >> 3), count = (position) & 7, \
	bits = (uint64_t) at[8] << 56 << (8 - count))

/* Take a code from the AC table and store the coefficient. */
#define TAKE(e) (DROP(e), k += STEP_OF(e), *(int16_t *) ((uint8_t *) block + to[k]) = (int16_t) VALUE_OF(e))
#define NEXT(table, n) (table)[bits >> (64 - (n))]

FITS(DC_BITS + MOST_DC + 3 * AC_BITS, REFILLED);
FITS(2 * (SKIP_BITS + MOST_AC), REFILLED);

/* The next MCUs of a row in a sequential scan */
STEP int
sequential_row(JpegReader *r, int stop)
{
	Bits *const b = &r->bits;
	LOAD_BITS(b);
	const Part *const end = r->part + r->parts;
	int x = r->x;
	for (; x < stop && at >= b->floor; x++)
		for (const Part *p = r->part; p < end; p++) {
			int16_t *const block = block_at(p, x * p->step + p->x);
			REFILL();
			uint32_t e = NEXT(p->dc, DC_BITS);
			if (__builtin_expect(!e, 0)) {
				if (!(e = slow_dc(&r->dc[p->slot_dc], bits)))
					return 415;
				/* The next codes may not fit behind such a long one. */
				p->c->last_dc += difference(e, bits);
				DROP(e);
				REFILL();
				e = 0;
			}
			p->c->last_dc += difference(e, bits);
			DROP(e);

			const uint32_t *const ac = p->ac;
			const uint8_t *const to = p->to;
			const unsigned last = p->last;
			unsigned k = 1;
			while (k <= last) {
				/* Three codes from the table also fit behind a difference. */
				if (k > 1)
					REFILL();
				e = NEXT(ac, AC_BITS);
				TAKE(e);
				if (k <= last) {
					e = NEXT(ac, AC_BITS);
					TAKE(e);
				}
				if (k <= last) {
					e = NEXT(ac, AC_BITS);
					TAKE(e);
				}
				if (!(e & 63)) {
					k -= STEP_SLOW;
					REFILL();
					if (!(e = slow_code(&r->ac[p->slot_ac], bits, 0)))
						return 415;
					TAKE(e);
				}
			}
			if (k > 64 && k < STEP_END)
				return 415;

			while (k < 64) {
				/* The other coefficients aren't needed. */
				const uint64_t start = READ_POSITION();
				const unsigned before = k;
				const uint16_t *const skip = p->skip;
				for (;;) {
					REFILL();
					e = NEXT(skip, SKIP_BITS);
					DROP(e);
					k += STEP_OF(e);
					if (k >= 64)
						break;
					e = NEXT(skip, SKIP_BITS);
					DROP(e);
					k += STEP_OF(e);
					if (k >= 64)
						break;
				}
				if (k == 64 || (k > STEP_END && k < STEP_END + 64))
					break;
				/* It's a long code, or a lookup went beyond the block. */
				const int once = !(e & 63);
				if (once)
					k -= STEP_SLOW;
				else {
					READ_AT(start);
					k = before;
				}
				do {
					REFILL();
					if (!(e = slow_code(&r->ac[p->slot_ac], bits, 0)))
						return 415;
					DROP(e);
					k += STEP_OF(e);
				} while (k < 64 && !once);
				if (k > 64 && k < STEP_END)
					return 415;
			}
			block[0] = p->c->last_dc;
		}
	SAVE_BITS(b);
	r->x = x;
	return 0;
}

/* The difference of the next average, or FAILED. The rest of the block is
 * skipped. */
enum { FAILED = 1 << 16 };
FITS(MOST_CODE + MOST_DC + SKIP_BITS + MOST_AC, REFILLED);

INLINE int
average(uint64_t *bits_, uint32_t *count_, const uint8_t **at_, const Tables *t, const Codes *dc, const Codes *ac)
{
	uint64_t bits = *bits_;
	uint32_t count = *count_;
	const uint8_t *at = *at_;
	REFILL();
	unsigned e = NEXT(t->dc, DC_BITS), k = 1, next;
	if (__builtin_expect(!e, 0) && !(e = long_dc(dc, bits)))
		return FAILED;
	const int change = difference(e, bits);
	DROP(e);
	for (;;) {
		/* One lookup fits behind the longest difference, and two into a refill. */
		for (;;) {
			e = NEXT(t->skip, SKIP_BITS);
			if ((next = k + (e >> 6)) >= 64)
				break;
			DROP(e);
			k = next;
			REFILL();
			e = NEXT(t->skip, SKIP_BITS);
			if ((next = k + (e >> 6)) >= 64)
				break;
			DROP(e);
			k = next;
		}
		if (__builtin_expect(next >> 6 == STEP_END >> 6 || next == 64, 1))
			break;
		/* It's a long code, or there are some of the next block. */
		REFILL();
		e = single_step(ac, bits);
		next = k + (e >> 6);
		if (!e || (next > 64 && next < STEP_END))
			return FAILED;
		if (next >= 64)
			break;
		DROP(e);
		k = next;
		REFILL();
	}
	DROP(e);
	*bits_ = bits;
	*count_ = count;
	*at_ = at;
	return change;
}

/* MCUs whose first coefficients are decoded before they are stored */
enum { GROUP = 64 };

/* Add up the differences of n MCUs from x on. The sums are the first
 * coefficients. */
INLINE void
store_firsts(JpegReader *r, int16_t *changes, int x, int n)
{
	const int parts = r->parts;
	for (int i = 0, blocks; i < parts; i += blocks) {
		Component *const c = r->part[i].c;
		blocks = r->part[i].blocks;
		uint32_t sum = c->last_dc;
		for (int16_t *change = changes + i, *const end = change + n * parts; change < end; change += parts)
			for (int j = 0; j < blocks; j++)
				change[j] = sum += change[j];
		c->last_dc = sum;
	}
	for (int i = 0; i < parts; i++) {
		const Part *const p = &r->part[i];
		const int step = p->step, first = x * step + p->x, scale = p->c->scale;
		const int16_t *from = changes + i;
		uint8_t *const row = p->row;
		if (!scale)
			for (int16_t *to = (int16_t *) row + first, *const end = to + n * step; to < end; to += step, from += parts)
				*to = *from;
		else
			for (int to = first, end = to + n * step; to < end; to += step, from += parts)
				*block_in(row, scale, to) = *from;
	}
}

/* The same as sequential_row() for the usual kinds of files if only averages
 * are needed. That is most of the work for large photos. */
STEP int
average_row(JpegReader *r, int stop)
{
	int16_t changes[GROUP * 6];
	Bits *const b = &r->bits;
	LOAD_BITS(b);
	const uint8_t *const floor = b->floor;
	const Part *const luma = r->part, *const color = luma + r->parts - 1;
	const int colors = r->components - 1, lumas = r->parts - colors;
	const Codes *const luma_dc = &r->dc[luma->slot_dc], *const luma_ac = &r->ac[luma->slot_ac];
	const Codes *const color_dc = &r->dc[color->slot_dc], *const color_ac = &r->ac[color->slot_ac];
	int x = r->x;
	while (x < stop && at >= floor) {
		int16_t *out = changes, *const most = changes + (stop - x < GROUP ? stop - x : GROUP) * r->parts;
		do {
			for (int i = 0; i < lumas; i++) {
				const int change = average(&bits, &count, &at, &shared[0], luma_dc, luma_ac);
				if (change == FAILED)
					return 415;
				*out++ = change;
			}
			for (int i = 0; i < colors; i++) {
				const int change = average(&bits, &count, &at, &shared[1], color_dc, color_ac);
				if (change == FAILED)
					return 415;
				*out++ = change;
			}
		} while (out < most && at >= floor);
		const int n = (out - changes) / r->parts;
		store_firsts(r, changes, x, n);
		x += n;
	}
	SAVE_BITS(b);
	r->x = x;
	return 0;
}

/* The next first coefficient. Large ones are not in the table with values. */
#define FIRST(t, codes) \
	do { \
		uint32_t e = NEXT((t)->ac, AC_BITS); \
		int change = VALUE_OF(e); \
		if (__builtin_expect(STEP_OF(e) == STEP_SLOW, 0)) { \
			REFILL(); \
			if (!(e = NEXT((t)->dc, DC_BITS)) && !(e = slow_dc(codes, bits))) \
				return 415; \
			change = difference(e, bits) * (1 << low); \
			bits <<= e & 63; \
			count -= e; \
			REFILL(); \
			e = 0; \
		} \
		DROP(e); \
		*out++ = change; \
	} while (0)

FITS(5 * AC_BITS, REFILLED);

/* The first coefficients of a progressive scan, without their lowest bits.
 * The input for a group of them is always there. */
STEP int
first_row(JpegReader *r, int stop)
{
	int16_t changes[GROUP * MOST_PARTS];
	Bits *const b = &r->bits;
	LOAD_BITS(b);
	const int parts = r->parts, lumas = r->part->blocks, colors = parts - lumas, low = r->low;
	const Tables *const color = &shared[r->part[parts - 1].slot];
	const Codes *const luma_dc = &r->dc[r->part->slot_dc], *const color_dc = &r->dc[r->part[parts - 1].slot_dc];
	int x = r->x;
	while (x < stop && at >= b->floor) {
		const int n = stop - x < GROUP ? stop - x : GROUP;
		int16_t *out = changes, *const most = changes + n * parts;
		do {
			/* This is enough for five codes from the tables. */
			REFILL();
			int left = lumas;
			do
				FIRST(&shared[0], luma_dc);
			while (--left);
			if (parts > 5)
				REFILL();
			for (left = colors; left; left--)
				FIRST(color, color_dc);
		} while (out < most);
		store_firsts(r, changes, x, n);
		x += n;
	}
	SAVE_BITS(b);
	r->x = x;
	return 0;
}

/* The same for components with any tables */
STEP int
mixed_first_row(JpegReader *r, int stop)
{
	int16_t changes[GROUP * MOST_PARTS];
	Bits *const b = &r->bits;
	LOAD_BITS(b);
	const int parts = r->parts, low = r->low;
	int x = r->x;
	while (x < stop && at >= b->floor) {
		const int n = stop - x < GROUP ? stop - x : GROUP;
		int16_t *out = changes, *const most = changes + n * parts;
		do
			for (int i = 0; i < parts; i++) {
				const Part *const p = &r->part[i];
				REFILL();
				FIRST(&shared[p->slot], &r->dc[p->slot_dc]);
			}
		while (out < most);
		store_firsts(r, changes, x, n);
		x += n;
	}
	SAVE_BITS(b);
	r->x = x;
	return 0;
}

/* Their next bit */
STEP int
first_bit_row(JpegReader *r, int stop)
{
	Bits *const b = &r->bits;
	LOAD_BITS(b);
	const int parts = r->parts, low = r->low, group = REFILLED / parts;
	int x = r->x;
	while (x < stop && at >= b->floor) {
		REFILL();
		const int n = stop - x < group ? stop - x : group;
		for (int i = 0; i < parts; i++) {
			const Part *const p = &r->part[i];
			const int step = p->step, scale = p->c->scale;
			uint8_t *const row = p->row;
			uint64_t next = bits << i;
			for (int to = x * step + p->x, end = to + n * step; to < end; to += step, next <<= parts)
				*block_in(row, scale, to) |= (int) (next >> 63) << low;
		}
		DROP(n * parts);
		x += n;
	}
	SAVE_BITS(b);
	r->x = x;
	return 0;
}

/* How many blocks end with this one. The value of the code tells how many
 * bits follow for that. */
#define BLOCK_ENDS(e) \
	({ \
		const int more = VALUE_OF(e); \
		DROP(e); \
		REFILL(); \
		const unsigned n = (1u << more) + (unsigned) (bits >> 1 >> (63 - more)); \
		DROP(more); \
		n; \
	})

/* The other coefficients of a progressive scan, without their lowest bits */
STEP int
rough_row(JpegReader *r, int stop)
{
	Bits *const b = &r->bits;
	LOAD_BITS(b);
	const Part *const p = r->part;
	const Codes *const codes = &r->ac[p->slot_ac];
	const uint32_t *const table = p->ac;
	const uint8_t *const to = p->to, *const floor = b->floor;
	const unsigned first = r->first, last = r->last;
	uint64_t *const found = p->c->found + rows_before(r, p->c) * p->c->stride;
	int x = r->x;
	for (; x < stop; x++) {
		if (r->ends) {
			const int n = r->ends < (unsigned) (stop - x) ? (int) r->ends : stop - x;
			r->ends -= n;
			x += n - 1;
			continue;
		}
		if (at < floor)
			break;
		int16_t *const block = block_at(p, x), dc = *block;
		uint64_t set = 0;
		unsigned k = first;
		do {
			REFILL();
			uint32_t e = NEXT(table, AC_BITS);
			if (STEP_OF(e) >= STEP_SLOW) {
				if (STEP_OF(e) == STEP_SLOW && !(e = slow_code(codes, bits, r->low)))
					return 415;
				if (STEP_OF(e) == STEP_END) {
					r->ends = BLOCK_ENDS(e) - 1;
					break;
				}
			}
			TAKE(e);
			set |= (uint64_t) (VALUE_OF(e) != 0) << ((k - 1) & 63);
		} while (k <= last);
		if (k > last + 1)
			return 415;
		*block = dc;
		found[x] |= set;
	}
	SAVE_BITS(b);
	r->x = x;
	return 0;
}

/* Another bit for each coefficient in `set`, from the top of `next`. to: the
 * places in the block. */
INLINE void
refine(int16_t *block, const uint8_t *to, uint64_t set, uint64_t next, int one)
{
	for (; set; set &= set - 1, next <<= 1) {
		int16_t *const p = (int16_t *) ((uint8_t *) block + to[__builtin_ctzll(set) + 1]);
		const int v = *p;
		*p = v + (((v >> 31 | 1) * one) & -(int) (next >> 63));
	}
}

/* List the bits that are set. This writes up to eight bytes more. */
INLINE int
list_bits(uint8_t *out, uint64_t set)
{
	const uint8_t *const start = out;
	for (int i = 0; set; i += 8, set >>= 8) {
		const uint64_t some = load64(bit_list[set & 255]) + i * 0x0101010101010101;
		memcpy(out, &some, 8);
		out += __builtin_popcount(set & 255);
	}
	return out - start;
}

/* Move n of the next bits to the end of `known_bits`. At least 32 of them
 * must be there, also behind a new coefficient of one bit. */
FITS(MOST_CODE + 1 + 32, REFILLED);
#define TAKE_BITS(n) \
	do { \
		int rest = (n); \
		if (__builtin_expect(rest > 32, 0)) { \
			known_bits = known_bits << 32 | bits >> 32; \
			DROP(32); \
			REFILL(); \
			rest -= 32; \
		} \
		known_bits = known_bits << rest | bits >> 1 >> (63 - rest); \
		DROP(rest); \
	} while (0)

/* The next bit of all coefficients of a progressive scan. A code tells how
 * many zeros stay so before the next new coefficient. Behind it is a bit for
 * each one in between that is known. */
STEP int
fine_row(JpegReader *r, int stop)
{
	Bits *const b = &r->bits;
	LOAD_BITS(b);
	const Part *const p = r->part;
	const Codes *const codes = &r->ac[p->slot_ac];
	const uint32_t *const table = p->ac;
	const uint8_t *const to = p->to, *const floor = b->floor;
	const int first = r->first, last = r->last, one = 1 << r->low;
	const uint64_t scan = ((uint64_t) 2 << last) - ((uint64_t) 1 << first);
	const uint64_t used = ((uint64_t) 2 << last_index[p->c->scale]) - 1;
	uint64_t *const found = p->c->found + rows_before(r, p->c) * p->c->stride;
	unsigned ends = r->ends;
	int x = r->x;
	for (; x < stop && at >= floor; x++) {
		const uint64_t known = found[x] & scan;
		if (ends && !known) {
			ends--;
			continue;
		}
		int16_t *const block = block_at(p, x), dc = *block;
		const int all = __builtin_popcountll(known);
		uint64_t known_bits = 0, new = 0;
		int taken = 0;
		if (!ends) {
			uint8_t zeros[64 + 8];
			int listed = 0, passed = 0, k;
			do {
				REFILL();
				uint32_t e = NEXT(table, AC_BITS);
				if (STEP_OF(e) >= STEP_SLOW) {
					if (STEP_OF(e) == STEP_SLOW && !(e = slow_code(codes, bits, r->low)))
						return 415;
					if (STEP_OF(e) == STEP_END) {
						ends = BLOCK_ENDS(e);
						break;
					}
					/* New coefficients have only one bit. */
					if (VALUE_OF(e) && VALUE_OF(e) != one && VALUE_OF(e) != -one)
						return 415;
				}
				DROP(e);
				if (!listed)
					listed = list_bits(zeros, ~known & scan);
				passed += STEP_OF(e);
				if (passed > listed)
					return 415;
				k = zeros[passed - 1];
				const int between = k - first - (passed - 1) - taken;
				TAKE_BITS(between);
				taken += between;
				*(int16_t *) ((uint8_t *) block + to[k + 1]) = VALUE_OF(e);
				new |= (uint64_t) (VALUE_OF(e) != 0) << k;
			} while (k < last);
			found[x] |= new;
		}
		if (all) {
			REFILL();
			TAKE_BITS(all - taken);
			refine(block, to, known & used, known_bits << (64 - all), one);
		}
		ends -= ends > 0;
		*block = dc;
	}
	SAVE_BITS(b);
	r->ends = ends;
	r->x = x;
	return 0;
}

/* ---- Pixels ---- */

INLINE uint8_t *
sample_row(const Component *c, int y)
{
	return c->samples + (y + 1) * c->sample_stride;
}

STEP void
inverse_row(const Component *c, const uint8_t *row, uint8_t *out)
{
	const int16_t *const in = (const int16_t *) row;
	switch (c->size) {
	case 1:
		inverse_1(in, c->quant, c->across, out);
		break;
	case 2:
		inverse_2(in, c->quant, c->across, out, c->sample_stride);
		break;
	case 4:
		inverse_4(in, c->quant, c->across, out, c->sample_stride);
		break;
	default:
		for (int x = 0; x < c->across; x++)
			inverse_8(in + 64 * x, c->quant, out + 8 * x, c->sample_stride);
	}
}

/* A color for row y of the picture, which is in the current row of MCUs */
STEP const uint8_t *
color_samples(JpegReader *r, const Component *c, int y, uint8_t *wide)
{
	const Component *const luma = &r->component[0];
	const int doubled = c->h * c->size < luma->h * luma->size, tall = c->v * c->size < luma->v * luma->size;
	const int above = r->row * c->v * c->size, at = (tall ? y >> 1 : y) - above;
	const uint8_t *const near = sample_row(c, at), *far = NULL;
	if (!doubled && !tall)
		return near;
	if (tall) {
		const int next = at + (y & 1 ? 1 : -1), most = c->height - 1 - above;
		far = sample_row(c, next < most ? next : most);
	}
	enlarge(wide, near, far, c->width, doubled, y & 1, r->sums);
	return wide;
}

/* Transform a row of blocks of a component, which is in the current MCUs. */
static void
inverse_blocks(const JpegReader *r, const Component *c, int y, uint8_t *out)
{
	const int first = r->buffered ? (r->row - r->base) * c->v : 0;
	if (r->row * c->v + y < c->down)
		inverse_row(c, (const uint8_t *) c->coefficients + (first + y) * c->row_bytes, out + y * c->size * c->sample_stride);
}

/* Reduce the samples of a row of MCUs. */
static void
finish_planes(JpegReader *r)
{
	for (int i = 0; i < r->components; i++) {
		Component *const c = &r->component[i];
		const int lines = c->v * c->size, from = r->row * lines, to = from + lines < c->height ? from + lines : c->height;
		if (from + lines > c->kept + c->room) {
			/* Move the rows which are still necessary to the start. */
			const int next = plane_next(c->plane), start = next < from ? next : from;
			memmove(c->samples, c->samples + (start - c->kept) * c->sample_stride, (from - start) * c->sample_stride);
			c->kept = start;
		}
		for (int y = 0; y < c->v; y++)
			inverse_blocks(r, c, y, c->samples + (from - c->kept) * c->sample_stride);
		plane_rows(c->plane, c->samples, c->sample_stride, c->kept, to);
		if (!i)
			r->rows = to;
	}
}

/* Turn a row of MCUs into pixels. If colors are interpolated between rows,
 * the last one has to wait for the next MCUs. */
static void
finish_pixels(JpegReader *r, Image *img)
{
	const Component *const luma = &r->component[0];
	for (int i = 0; i < r->components; i++) {
		const Component *const c = &r->component[i];
		const int lines = c->v * c->size;
		if (r->row && r->behind)
			memcpy(sample_row(c, -1), sample_row(c, lines - 1), c->sample_stride);
		for (int y = 0; y < c->v; y++)
			inverse_blocks(r, c, y, sample_row(c, 0));
		if (!r->row)
			memcpy(sample_row(c, -1), sample_row(c, 0), c->sample_stride);
	}

	const int lines = luma->v * luma->size, above = r->row * lines;
	const int stop = r->row + 1 < r->down ? above + lines - r->behind : r->out_h;
	int kept = 0;
	while (r->rows < stop) {
		const int y = r->rows++;
		const uint8_t *more[3] = { NULL };
		for (int i = 1; i < r->components; i++)
			more[i - 1] = color_samples(r, &r->component[i], y, r->wide[i - 1]);
		uint8_t *const out = r->pixels ? r->pixels + kept++ * r->pixel_stride : img->frame + y * r->pixel_stride;
		if (r->space == YCC || r->space == YCCK)
			color_row(out, sample_row(luma, y - above), more[0], more[1], r->out_w);
		else
			interleave_row(out, sample_row(luma, y - above), more[0], more[1], r->out_w);
		/* Adobe's programs write how much light remains. */
		if (more[2])
			ink_row(out, more[2], r->out_w, r->space == YCCK || !r->adobe ? 255 : 0, r->adobe ? 0 : 255);
		if (kept == RING || (kept && r->rows == stop)) {
			resize_rows(img->filter, r->pixels, r->pixel_stride, kept, img->frame);
			kept = 0;
		}
	}
}

STEP void
finish_row(JpegReader *r, Image *img)
{
	if (img->planes)
		finish_planes(r);
	else
		finish_pixels(r, img);
	r->row++;
}

/* ---- Scans ---- */

STEP void
build_tables(JpegReader *r)
{
	int done = 0;
	for (int i = 0; i < r->parts; i++) {
		const Part *const p = &r->part[i];
		Tables *const t = &shared[p->slot];
		const int most = 1 << p->slot, values = 16 << p->slot, skipping = 256 << p->slot, scale = p->c->scale;
		if (!r->first && !r->high && !(done & most)) {
			dc_table(t->dc, &r->dc[p->slot_dc]);
			/* A scan with nothing else has room for a table with values. */
			if (r->progressive)
				ac_table(t->ac, &r->dc[p->slot_dc], r->low, 0, 0);
			done |= most;
		}
		if (!r->last)
			continue;
		if ((scale || r->progressive) && !(done & values)) {
			ac_table(t->ac, &r->ac[p->slot_ac], r->low, r->progressive, r->high);
			done |= values;
		}
		if (scale < 3 && !r->progressive && !(done & skipping)) {
			skip_table(t->skip, &r->ac[p->slot_ac]);
			done |= skipping;
		}
	}
	shared_by = r->tables;
}

/* Prepare the next row of MCUs. */
static void
start_row(JpegReader *r)
{
	for (int i = 0; i < r->parts; i++) {
		Part *const p = &r->part[i];
		const Component *const c = p->c;
		const int y = rows_before(r, c) + p->y;
		p->row = (uint8_t *) c->coefficients + y * c->row_bytes;
		/* Only coefficients other than zero are stored. */
		if (!p->x && c->seen == r->scans) {
			if (c->scale || r->progressive)
				memset(p->row, 0, c->row_bytes);
			if (c->found)
				memset(c->found + y * c->stride, 0, c->stride * sizeof(*c->found));
		}
	}
}

/* Check that the data ends here, so that a marker is next. */
static int
at_marker(JpegReader *r, const Image *img)
{
	Bits *const b = &r->bits;
	if (!b->over)
		bits_fetch(b, img->src, &r->pos, img->len);
	if (!b->over)
		return b->at >= b->floor ? 415 : JPEG_MORE;
	const int left = bits_left(b);
	return left < 0 || left > 7 ? 415 : 0;
}

/* The place in the file that is n bytes of a scan's data in front of pos.
 * marker: whether to go in front of a restart marker that is there. */
static size_t
place_before(const uint8_t *data, size_t pos, uint32_t n, int marker)
{
	while (n) {
		pos--;
		/* 0xff is data only with a zero behind it. */
		n -= data[pos] == 0xff ? !data[pos + 1] : data[pos - 1] != 0xff;
	}
	return marker && data[pos - 2] == 0xff && data[pos - 1] ? pos - 2 : pos;
}

/* How much longer the lanes took for some blocks than the usual way would have,
 * in eighths of a nanosecond. The numbers are from measurements of many files. */
static int
lanes_loss(int scale, int blocks, int bits)
{
	static const struct { int round, repeated, odd, bit, block; } time[4] = {
		{ 192, 672, 0, 3, 64 }, { 264, 600, 0, 5, 40 }, { 276, 664, 61, 7, -11 }, { 304, 728, 26, 7, -128 },
	};
	return time[scale].round * lanes.rounds + time[scale].repeated * lanes.repeated + time[scale].odd * lanes.odd -
		time[scale].bit * bits - time[scale].block * blocks;
}

/* Read many rows at several places at once, see jpeg-lanes.h. The usual way goes
 * on where this stops: near the end of the input, and at everything that is
 * wrong. */
static void
lane_rows(JpegReader *r, Image *img, int end)
{
	Bits *const b = &r->bits;
	const int left = bits_left(b), bytes = (left + 7) >> 3;
	if (img->careful || left < 0 || b->over || img->len - r->pos < (size_t) lane_limits.bytes || (r->interval && r->interval * r->parts < lane_limits.interval))
		return;
	int scale = 0;
	for (int i = 0; i < r->parts; i++)
		scale = larger(scale, r->part[i].c->scale);
	/* Values take more time for all blocks. Without them, small blocks are read
	 * once more, but only at their start. */
	lanes.values = scale < 2 ? 0 : scale == 2 ? 32 : 64;
	lanes.last = last_index[scale];
	lanes.parts = r->parts;
	const size_t found = lanes_size();
	if (!r->lane_memory && !(r->lane_memory = malloc(found + 2 * sizeof(LaneCodes) + SLOT))) {
		r->lanes = 0;
		return;
	}
	uint8_t *const memory = r->lane_memory + (-(uintptr_t) r->lane_memory & (SLOT - 1));
	LaneCodes *const codes = (LaneCodes *) (memory + found);
	lanes_place(memory);
	for (int i = 0; i < r->parts; i++) {
		const Part *const p = &r->part[i];
		lanes.dc[i] = &r->dc[p->slot_dc];
		lanes.ac[i] = &r->ac[p->slot_ac];
		lanes.steps[i] = codes[p->slot].steps;
		if (lanes_by == r->tables || (i && p[-1].slot == p->slot))
			continue;
		if (lanes.values)
			wide_steps(codes[p->slot].wide_steps, lanes.dc[i], lanes.ac[i]);
		else
			narrow_steps(codes[p->slot].steps, lanes.dc[i], lanes.ac[i]);
		if (scale == 1)
			few_table(&codes[p->slot].few, lanes.dc[i], lanes.ac[i]);
	}
	lanes_by = r->tables;
	lanes_ready();

	lanes_start(place_before(img->src, r->pos, bytes, 0), bytes * 8 - left, r->interval, r->restarts, img->len,
		(r->scan_across * (r->scan_down - r->y) - r->x) * r->parts);
	/* Whether there is nothing between the last restart marker and `place` */
	int behind = r->interval && r->left == r->interval;
	uint32_t place = bytes * 8 - left;
	Span *span = lanes.span;
	int spans = 0;
	while (r->y < end) {
		if (!spans) {
			/* Data like noise takes longer this way. */
			r->lanes = r->lane_loss < lane_limits.loss;
			const int all = r->lanes ? lanes_next(img->src, img->len) : 0;
			if (!all) {
				place = lanes.start;
				break;
			}
			span = lanes.span;
			spans = lanes.spans;
			place = bit_of(*span->list);
			r->lane_loss = larger(0, r->lane_loss + lanes_loss(scale, all * r->parts, lanes.start - place));
		}
		if (r->interval) {
			if (span->restart != !r->left)
				break;
			if (span->restart) {
				r->left = r->interval;
				r->restarts++;
				for (int i = 0; i < r->components; i++)
					r->component[i].last_dc = 0;
				span->restart = 0;
				behind = 1;
			}
		}
		if (!r->x)
			start_row(r);
		int16_t changes[GROUP * MCU_BLOCKS + 8];
		int n = span->left < GROUP ? span->left : GROUP;
		if (n > r->scan_across - r->x)
			n = r->scan_across - r->x;
		if (r->interval && n > r->left)
			n = r->left;
		for (int i = 0; i < r->parts; i++) {
			const Part *const p = &r->part[i];
			int16_t *const out = block_at(p, r->x * p->step + p->x);
			if (p->c->scale && lanes.values)
				slots_to_row(span, i, n, p->c->scale, p->to, out, p->step);
			else if (p->c->scale)
				read_few(span->list + i, r->parts, n, &codes[p->slot].few, lanes.dc[i], lanes.ac[i], (uint64_t *) out, p->step);
		}
		lanes_changes(span->list, n * r->parts, changes);
		store_firsts(r, changes, r->x, n);
		span->list += n * r->parts;
		span->slots += n * r->parts * SLOT;
		place = bit_of(*span->list);
		behind = 0;
		r->left -= n;
		r->x += n;
		if (r->x == r->scan_across) {
			r->x = 0;
			r->y++;
			finish_row(r, img);
		}
		if (!(span->left -= n)) {
			span++;
			spans--;
		}
	}
	r->pos = place_before(img->src, lanes.pos - lanes.over, lanes.filled - (place >> 3), r->interval && !behind && !(place & 7));
	bits_start(b);
	bits_fetch(b, img->src, &r->pos, img->len);
	/* Only a part of the first byte is left. There may be no other one yet. */
	if (place & 7) {
		b->bits = (uint64_t) b->at[7] << 56 << (place & 7);
		b->count = 8 - (place & 7);
		b->at--;
	}
}

/* Read a scan up to a row of its MCUs. */
static int
read_scan(JpegReader *r, Image *img, int end)
{
	Bits *const b = &r->bits;
	int status;
	/* All rows can already be there when more of the input arrives. */
	if (r->lanes && r->y < end)
		lane_rows(r, img, end);
	if (shared_by != r->tables)
		build_tables(r);
	while (r->y < end) {
		if (r->interval && !r->left) {
			if ((status = at_marker(r, img)))
				return status;
			if (img->src[r->pos] != 0xd0 + (r->restarts++ & 7))
				return 415;
			r->pos++;
			bits_start(b);
			r->left = r->interval;
			r->ends = 0;
			for (int i = 0; i < r->components; i++)
				r->component[i].last_dc = 0;
		}
		if (!r->x)
			start_row(r);
		const int x = r->x, row_left = r->scan_across - x;
		const int stop = x + (r->interval && r->left < row_left ? r->left : row_left);
		status = r->averages ? average_row(r, stop) : !r->progressive ? sequential_row(r, stop) :
			r->first ? (r->high ? fine_row : rough_row)(r, stop) :
			(r->high ? first_bit_row : r->mixed ? mixed_first_row : first_row)(r, stop);
		if (status)
			return status;
		r->left -= r->x - x;
		if (r->x == r->scan_across) {
			r->x = 0;
			r->y++;
			if (!r->buffered)
				finish_row(r, img);
		}
		else if (r->x < stop) {
			if (b->over)
				return 415;
			bits_fetch(b, img->src, &r->pos, img->len);
			if (b->at < b->floor)
				return JPEG_MORE;
		}
	}
	if (end < r->scan_down)
		return 0;
	if ((status = at_marker(r, img)))
		return status;
	/* A marker for a restart isn't the end. */
	return r->ends || (img->src[r->pos--] & 0xf8) == 0xd0 ? 415 : 0;
}

/* The last blocks can be behind the picture and in no scan. */
static void
clear_last(const JpegReader *r)
{
	for (int i = 0; i < r->components; i++) {
		const Component *const c = &r->component[i];
		const int y = (r->down - 1 - r->base) * c->v;
		memset((uint8_t *) c->coefficients + y * c->row_bytes, 0, c->v * c->row_bytes);
		if (c->found)
			memset(c->found + y * c->stride, 0, c->v * c->stride * sizeof(*c->found));
	}
}

/* Keep the current scan, which was just started, for later. */
static int
copy_reader(JpegReader *r)
{
	JpegReader *const copy = malloc(sizeof(*copy)), **end = &r->copies;
	if (!copy)
		return 413;
	*copy = *r;
	copy->next = NULL;
	for (int i = 0; i < r->parts; i++)
		copy->part[i].c = copy->component + (r->part[i].c - r->component);
	bits_start(&copy->bits);
	while (*end)
		end = &(*end)->next;
	*end = copy;
	return 0;
}

/* Read all scans that were kept, and turn their rows into pixels. */
static int
read_bands(JpegReader *r, Image *img)
{
	while (r->base < r->down) {
		const int stop = r->base + r->band < r->down ? r->base + r->band : r->down;
		if (stop == r->down)
			clear_last(r);
		for (JpegReader *copy = r->copies; copy; copy = copy->next) {
			const int rows = stop * (copy->parts > 1 ? 1 : copy->part->c->v);
			copy->base = r->base;
			const int status = read_scan(copy, img, stop < r->down && rows < copy->scan_down ? rows : copy->scan_down);
			if (status)
				return status == JPEG_MORE ? 415 : status;
		}
		while (r->row < stop)
			finish_row(r, img);
		r->base = stop;
	}
	return 0;
}

/* The next marker behind the data of a scan, or the end if there is none. */
STEP size_t
skip_scan(const uint8_t *data, size_t pos, size_t size)
{
	while (pos < size) {
		const vec ones = SPLAT8(-1);
		while (size - pos > 64) {
			const vec a = wasm_i8x16_eq(wasm_v128_load(data + pos), ones), b = wasm_i8x16_eq(wasm_v128_load(data + pos + 16), ones);
			const vec c = wasm_i8x16_eq(wasm_v128_load(data + pos + 32), ones), d = wasm_i8x16_eq(wasm_v128_load(data + pos + 48), ones);
			if (wasm_v128_any_true(wasm_v128_or(wasm_v128_or(a, b), wasm_v128_or(c, d)))) {
				const uint64_t found = wasm_i8x16_bitmask(a) | wasm_i8x16_bitmask(b) << 16 |
					(uint64_t) (wasm_i8x16_bitmask(c) | wasm_i8x16_bitmask(d) << 16) << 32;
				pos += __builtin_ctzll(found);
				break;
			}
			pos += 64;
		}
		if (data[pos] != 0xff)
			pos++;
		else if (pos + 1 == size)
			break;
		else if (data[pos + 1] && (data[pos + 1] & 0xf8) != 0xd0 && data[pos + 1] != 0xff)
			return pos;
		else
			pos += data[pos + 1] == 0xff ? 1 : 2;
	}
	return pos < size ? pos : size;
}

/* ---- Segments ---- */

INLINE int
read16(const uint8_t *p)
{
	return p[0] << 8 | p[1];
}

static int
read_quantization(JpegReader *r, const uint8_t *p, int n)
{
	while (n > 0) {
		const int slot = *p & 15, wide = *p >> 4, size = wide ? 129 : 65;
		if (slot > 3 || wide > 1 || n < size)
			return 415;
		for (int i = 0; i < 64; i++)
			r->quant[slot][i] = wide ? read16(p + 1 + 2 * i) : p[1 + i];
		r->quant_known |= 1 << slot;
		p += size;
		n -= size;
	}
	return 0;
}

static int
read_codes(JpegReader *r, const uint8_t *p, int n)
{
	while (n > 0) {
		if (n < 17 || *p > 0x1f || (*p & 15) > 3)
			return 415;
		Codes *const c = &(*p >> 4 ? r->ac : r->dc)[*p & 3];
		int count = 0;
		for (int i = 1; i <= 16; i++)
			count += c->counts[i] = p[i];
		if (count > 256 || n < 17 + count)
			return 415;
		memcpy(c->symbols, p + 17, count);
		if (!codes_ready(c))
			return 415;
		for (int i = 0; i < count; i++)
			if (*p < 16 && c->symbols[i] > 15)
				return 415;
		p += 17 + count;
		n -= 17 + count;
	}
	return 0;
}

static int
read_frame(JpegReader *r, int marker, const uint8_t *p, int n)
{
	if (r->components || n < 6 || p[0] != 8)
		return 415;
	r->progressive = marker == 0xc2;
	r->h = read16(p + 1);
	r->w = read16(p + 3);
	r->components = p[5];
	if (!r->w || !r->h || r->components < 1 || r->components == 2 || r->components > 4 || n != 6 + 3 * r->components)
		return 415;
	for (int i = 0; i < r->components; i++, p += 3) {
		Component *const c = &r->component[i];
		c->id = p[6];
		c->h = p[7] >> 4;
		c->v = p[7] & 15;
		c->table = p[8];
		if (r->components == 1 && c->h && c->h <= 4 && c->v && c->v <= 4)
			c->h = c->v = 1;
		if (!i) {
			r->most_h = c->h;
			r->most_v = c->v;
		}
		/* The first one, brightness, has all samples. */
		if (c->h < 1 || c->v < 1 || r->most_h > 2 || r->most_v > 2 || c->h > r->most_h || c->v > r->most_v || c->table > 3)
			return 415;
		memset(c->precision, -1, 64);
	}
	return 0;
}

/* Whether a component needs the last bits of its coefficients. Without them,
 * each one is wrong by a quantization step at most. The transform keeps the
 * sum of all squares, so the squared errors of samples have a mean of up to
 * this sum of squared steps / 64, which is 2, in every block. The scans with
 * these bits are often the longest. A component keeps its quantization table
 * from its first scan on, but it's not known before. */
static int
last_bits_matter(const JpegReader *r, const Component *c)
{
	enum { LIMIT = 128 };
	uint32_t squares = 0;
	for (int i = 1; i < 64 && squares <= LIMIT; i++) {
		const uint16_t step = c->quant[place(i) & 63];
		if (places[c->scale][i + 1])
			squares += (uint32_t) step * step;
	}
	return r->exact || !c->seen || squares > LIMIT;
}

/* Find the scans of a complete progressive file that aren't needed. This is
 * the first one. */
static void
plan_scans(JpegReader *r, const uint8_t *data, size_t pos, size_t size)
{
	struct { int c, first, last, high; } scan[MOST_SCANS];
	int n = 0;
	while (pos + 12 < size && data[pos] == 0xff && data[pos + 1] != 0xd9 && n < MOST_SCANS) {
		if (data[pos + 1] == 0xff) {
			pos++;
			continue;
		}
		const uint8_t *const p = data + pos + 4;
		const int found = data[pos + 1] == 0xda;
		pos += 2 + read16(data + pos + 2);
		if (!found)
			continue;
		scan[n].c = -1;
		if (p[0] == 1 && p[3])
			for (int i = 0; i < r->components; i++)
				if (r->component[i].id == p[1])
					scan[n].c = i;
		scan[n].first = p[3];
		scan[n].last = p[4] & 63;
		scan[n].high = p[5] >> 4;
		r->ends_at[n++] = pos = skip_scan(data, pos, size);
	}
	uint64_t needed[4];
	int all_bits[4];
	for (int i = 0; i < r->components; i++) {
		needed[i] = ((uint64_t) 2 << last_index[r->component[i].scale]) - 2;
		all_bits[i] = last_bits_matter(r, &r->component[i]);
	}
	while (n-- > 0) {
		const int c = scan[n].c;
		if (c < 0 || scan[n].last < scan[n].first)
			continue;
		const uint64_t set = ((uint64_t) 2 << scan[n].last) - ((uint64_t) 1 << scan[n].first);
		if (!(set & needed[c]) || (scan[n].high == 1 && !all_bits[c]))
			r->unused[n] = 1;
		/* Reading a refinement takes all that is known before. */
		else if (scan[n].high)
			needed[c] |= set;
	}
}

static int
divide_up(int a, int b)
{
	return (a + b - 1) / b;
}

static int
read_profile(JpegReader *r, Image *img)
{
	/* Ignore one that is not complete, or too large for save_profile(). */
	size_t size = 0;
	for (int i = 1; i <= r->profile_parts; i++) {
		if (!r->profile[i])
			return 0;
		size += r->profile_size[i];
	}
	if (!size || size > MOST_PROFILE)
		return 0;
	uint8_t *const profile = malloc(size), *out = profile;
	if (!profile)
		return 413;
	for (int i = 1; i <= r->profile_parts; i++) {
		memcpy(out, img->src + r->profile[i], r->profile_size[i]);
		out += r->profile_size[i];
	}
	const int status = save_profile(img, profile, size);
	free(profile);
	return status;
}

/* What the components mean. Other values from Adobe's marker are unknown. */
static int
choose_space(JpegReader *r)
{
	const Component *const c = r->component;
	r->space = YCC;
	if (r->components == 4) {
		if (r->adobe && r->adobe != 1 && r->adobe != 3)
			return 415;
		r->space = r->adobe == 3 ? YCCK : CMYK;
	}
	else if (r->components == 3 && !r->jfif) {
		if (r->adobe > 2)
			return 415;
		if (r->adobe ? r->adobe == 1 : c[0].id == 'R' && c[1].id == 'G' && c[2].id == 'B')
			r->space = RGB;
	}
	return 0;
}

/* Choose the size of the blocks of each component. */
static void
choose_sizes(JpegReader *r, const Image *img, int size, int planes)
{
	const int across = 8 * r->most_h, down = 8 * r->most_v, half = !img->whole_colors;
	for (int i = 0; i < r->components; i++) {
		Component *const c = &r->component[i];
		c->size = size;
		if (i && planes) {
			/* At least one sample for each color of the result */
			c->size = 1;
			while (c->size < 8 && (divide_up(r->w * c->h * c->size, across) < (img->width + half) >> half ||
				divide_up(r->h * c->v * c->size, down) < (img->height + half) >> half))
				c->size *= 2;
		}
		/* Decoding more frequencies of the colors is better than
		 * interpolating them. */
		else if (size < 8 && 2 * c->h == r->most_h && 2 * c->v == r->most_v)
			c->size = 2 * size;
		c->scale = __builtin_ctz(c->size);
		c->across = divide_up(r->w * c->h, across);
		c->down = divide_up(r->h * c->v, down);
		c->width = divide_up(r->w * c->h * c->size, across);
		c->height = divide_up(r->h * c->v * c->size, down);
		c->stride = (r->across * c->h + 7) & ~7;
		c->row_bytes = (size_t) c->stride * c->size * c->size * sizeof(int16_t);
		if (c->v * c->size < r->most_v * size)
			r->behind = 1;
	}
}

/* Reduce brightness and colors as they are. */
static int
start_planes(JpegReader *r, Image *img, int orientation)
{
	const int w = img->width, h = img->height;
	int status = prepare_planes(img, orientation);
	if (status)
		return status;
	const int stride = vp8_stride(img->width), rows = vp8_rows(img->height), webp = img->target == WEBP_OUT;
	uint8_t *out = img->planes;
	for (int i = 0; i < r->components; i++) {
		Component *const c = &r->component[i];
		const Side x = { r->w, w, c->h * c->size, 8 * r->most_h, c->width }, y = { r->h, h, c->v * c->size, 8 * r->most_v, c->height };
		const int half = i && !img->whole_colors;
		c->plane = plane_new(x, y, orientation, half, !webp ? JPEG_RANGE : i ? WEBP_COLORS : WEBP_BRIGHTNESS, out, stride >> half);
		out += (stride >> half) * (rows >> half);
		if (!c->plane)
			return 413;
		/* With some more room than necessary, moving the rows is rare. */
		c->room = 2 * (plane_window(c->plane) + c->v * c->size);
	}
	if (r->components == 1)
		memset(out, 128, img->whole_colors ? 2 * stride * rows : stride * rows / 2);
	return 0;
}

/* Interpolate reduced colors, and turn the rows into pixels. */
static int
start_pixels(JpegReader *r, Image *img, int orientation)
{
	if (r->components > 1) {
		const size_t room = 2 * r->out_w + 2 * SLACK;
		r->wide[0] = malloc((r->components - 1) * room);
		r->sums = malloc(room * sizeof(*r->sums));
		if (!r->wide[0] || !r->sums)
			return 413;
		for (int i = 1; i < 3; i++)
			r->wide[i] = r->wide[0] + i * room;
	}
	const int status = prepare(img, r->out_w, r->out_h, orientation, 0);
	if (status)
		return status;
	for (int i = 0; i < r->components; i++)
		r->component[i].room = r->component[i].v * r->component[i].size;
	r->pixel_stride = 4 * r->out_w;
	return img->filter && !(r->pixels = malloc(RING * r->pixel_stride)) ? 413 : 0;
}

/* Allocate what the first scan needs. */
static int
start(JpegReader *r, Image *img, int whole)
{
	int status = choose_space(r);
	if (status || (status = read_profile(r, img)))
		return status;
	const int orientation = r->orientation ? r->orientation : 1;
	img->transpose = orientation >= 5;
	if ((status = dimensions_limit(img, r->w, r->h, MOST_JPEG_PIXELS)))
		return status;
	const int size = jpeg_scale(r->w, r->h, img->width, img->height);
	/* Does a photo stay one? */
	const int planes = r->space == YCC && (img->target == WEBP_OUT ? !img->lossless : img->target == JPEG_OUT || img->target == BASELINE_OUT);
	r->out_w = reduced(r->w, size);
	r->out_h = reduced(r->h, size);
	img->pad_x = padding(r->w, size);
	img->pad_y = padding(r->h, size);
	r->across = divide_up(r->w, 8 * r->most_h);
	r->down = divide_up(r->h, 8 * r->most_v);
	r->exact = img->target == WEBP_OUT ? img->lossless : img->target != JPEG_OUT && img->target != BASELINE_OUT;
	choose_sizes(r, img, size, planes);

	/* Bound the memory for the coefficients. */
	size_t row = 0;
	for (int i = 0; i < r->components; i++) {
		const Component *const c = &r->component[i];
		row += c->v * (c->row_bytes + (r->progressive ? c->stride * sizeof(*c->found) : 0));
	}
	r->band = r->buffered ? r->down : 1;
	if (r->buffered && r->down * row > r->memory) {
		if (!whole)
			return 415;
		r->band = row < r->memory ? r->memory / row : 1;
	}
	if ((status = planes ? start_planes(r, img, orientation) : start_pixels(r, img, orientation)))
		return status;
	for (int i = 0; i < r->components; i++) {
		Component *const c = &r->component[i];
		const size_t rows = r->band * c->v;
		c->coefficients = malloc(rows * c->row_bytes);
		c->sample_stride = c->stride * c->size + SLACK;
		c->samples = malloc((c->room + 1) * c->sample_stride);
		if (r->progressive)
			c->found = malloc(rows * c->stride * sizeof(*c->found));
		if (!c->coefficients || !c->samples || (r->progressive && !c->found))
			return 413;
	}
	if (r->band == r->down)
		clear_last(r);
	return 0;
}

static int
read_scan_header(JpegReader *r, Image *img, const uint8_t *p, int n, int whole)
{
	const int count = n ? p[0] : 0;
	if (!r->components || count < 1 || count > r->components || n != 4 + 2 * count)
		return 415;
	const uint8_t *const rest = p + 1 + 2 * count;
	r->first = rest[0];
	r->last = rest[1];
	r->high = rest[2] >> 4;
	r->low = rest[2] & 15;
	if (!r->progressive) {
		if (r->first || r->last != 63 || r->high || r->low)
			return 415;
	}
	else if (r->first ? count > 1 || r->last < r->first || r->last > 63 : r->last)
		return 415;
	if (r->low > 13 || (r->high && r->high != r->low + 1))
		return 415;

	if (!r->started) {
		r->buffered = r->progressive || count < r->components;
		const int status = start(r, img, whole);
		if (status)
			return status;
		r->started = 1;
	}
	else if (!r->buffered)
		return 415;

	r->scans++;
	r->parts = 0;
	for (int i = 0; i < count; i++) {
		int k = 0;
		while (k < r->components && r->component[k].id != p[1 + 2 * i])
			k++;
		if (k == r->components)
			return 415;
		Component *const c = &r->component[k];
		const int dc = p[2 + 2 * i] >> 4, ac = p[2 + 2 * i] & 15;
		/* The same one twice, or again in a sequential file */
		if (c->seen == r->scans || (c->seen && !r->progressive) || dc > 3 || ac > 3)
			return 415;
		if ((!r->first && !r->high && !r->dc[dc].known) || (r->last && !r->ac[ac].known))
			return 415;
		if (r->first && c->precision[0] < 0)
			return 415;
		for (int j = r->first; j <= r->last; j++) {
			if (r->high != (c->precision[j] < 0 ? 0 : c->precision[j]) || (!r->high && c->precision[j] >= 0))
				return 415;
			c->precision[j] = r->low;
		}
		if (!c->seen) {
			if (!(r->quant_known >> c->table & 1))
				return 415;
			for (int j = 0; j < 64; j++)
				c->quant[place(j) & 63] = r->quant[c->table][j];
			c->seen = r->scans;
		}
		c->last_dc = 0;
		/* Use the same tables as another component with the same codes. */
		int slot = 0;
		while (p[2 + 2 * slot] != p[2 + 2 * i])
			slot++;
		const int h = count > 1 ? c->h : 1, v = count > 1 ? c->v : 1;
		if (r->parts + h * v > MOST_PARTS)
			return 415;
		for (int y = 0; y < v; y++)
			for (int x = 0; x < h; x++)
				r->part[r->parts++] = (Part) { .c = c, .step = h, .x = x, .y = y, .blocks = (v - y) * h - x, .slot_dc = dc, .slot_ac = ac,
					.slot = slot, .dc = shared[slot].dc, .ac = shared[slot].ac, .skip = shared[slot].skip,
					.to = places[c->scale], .last = last_index[c->scale] };
	}
	if (r->scans == 1 && r->progressive && whole)
		plan_scans(r, img->src, r->pos, img->len);
	/* first_row() knows only one more table for up to five other blocks. */
	const int others = r->part->blocks;
	r->mixed = others < r->parts && r->parts - others > 5;
	for (int i = others; i < r->parts; i++)
		r->mixed |= r->part[i].slot != r->part[others].slot;
	const Component *const c = r->part->c;
	r->averages = !r->progressive && !c->scale && !r->component[r->components - 1].scale &&
		count == r->components && (count == 1 ||
		(r->part[r->parts - 3].c == c && r->part[r->parts - 2].slot == 1 && r->part[r->parts - 1].slot == 1));
	r->scan_across = count > 1 ? r->across : c->across;
	r->scan_down = count > 1 ? r->down : c->down;
	/* Lanes need large tables. They are no help if the blocks are so short that
	 * it's easy to predict where they end. */
	const int blocks = r->scan_across * r->scan_down * r->parts;
	r->lanes = !r->progressive && count == r->components && blocks >= lane_limits.blocks && (!whole || 2 * (img->len - r->pos) >= lane_limits.short_blocks * (size_t) blocks);
	for (int i = 0; i < r->parts; i++)
		r->lanes &= r->part[i].slot < 2;
	r->lane_loss = 0;
	r->x = r->y = r->restarts = r->ends = 0;
	r->left = r->interval;
	r->tables = ++table_sets;
	bits_start(&r->bits);
	r->skipping = r->first && (!c->scale || (r->high == 1 && !last_bits_matter(r, c)) ||
		(r->scans <= MOST_SCANS && r->unused[r->scans - 1]));
	r->scanning = 1;
	return 0;
}

/* Everything up to the next marker, or a whole segment. Returns -1 at the
 * end of the picture. */
static int
read_segment(JpegReader *r, Image *img, int whole)
{
	while (r->pos + 1 < img->len && img->src[r->pos] == 0xff && img->src[r->pos + 1] == 0xff)
		r->pos++;
	const uint8_t *const p = img->src + r->pos;
	const size_t left = img->len - r->pos;
	if (left < 2)
		return JPEG_MORE;
	const int marker = p[1];
	if (p[0] != 0xff)
		return 415;
	/* The first marker, and only that, is for the start. */
	if ((marker == 0xd8) != !r->pos)
		return 415;
	if (!r->pos) {
		r->pos = 2;
		return 0;
	}
	if (marker == 0xd9)
		return -1;
	if (left < 4)
		return JPEG_MORE;
	const int n = read16(p + 2) - 2;
	if (n < 0)
		return 415;
	if (left < (size_t) n + 4)
		return JPEG_MORE;
	const uint8_t *const data = p + 4;
	int status = 0;
	switch (marker) {
	case 0xc0:
	case 0xc1:
	case 0xc2:
		status = read_frame(r, marker, data, n);
		break;
	case 0xc4:
		status = read_codes(r, data, n);
		break;
	case 0xda:
		status = read_scan_header(r, img, data, n, whole);
		break;
	case 0xdb:
		status = read_quantization(r, data, n);
		break;
	case 0xdd:
		if (n != 2)
			return 415;
		r->interval = read16(data);
		break;
	case 0xe0:
		if (n >= 14 && !memcmp(data, "JFIF", 5)) {
			r->jfif = 1;
			if (data[5] != 1)
				return 415;
		}
		break;
	case 0xe1:
		if (!r->started && !r->orientation && n >= 6 && !memcmp(data, "Exif\0", 6))
			r->orientation = exif_orientation(data, n);
		break;
	case 0xe2:
		if (!r->started && n >= 14 && !memcmp(data, "ICC_PROFILE", 12)) {
			const int part = data[12], parts = data[13];
			/* The picture is still good if they don't fit together. */
			if (!part || part > parts || (r->profile_parts && r->profile_parts != parts) || r->profile[part])
				r->profile_parts = -1;
			else {
				r->profile_parts = parts;
				r->profile[part] = data + 14 - img->src;
				r->profile_size[part] = n - 14;
			}
		}
		break;
	case 0xee:
		if (n >= 12 && !memcmp(data, "Adobe", 5))
			r->adobe = data[11] + 1;
		break;
	default:
		/* Other application data and comments */
		if (marker < 0xe3 || (marker > 0xef && marker != 0xfe))
			return 415;
	}
	r->pos += n + 4;
	return status;
}

static int
read_all(JpegReader *r, Image *img, int whole)
{
	for (;;) {
		int status;
		if (r->scanning) {
			const int later = reads_bands(r);
			if (later && !r->skipping && (status = r->scans > MOST_SCANS ? 415 : copy_reader(r)))
				return status;
			if (later || r->skipping) {
				const size_t end = r->scans <= MOST_SCANS ? r->ends_at[r->scans - 1] : 0;
				r->pos = end ? end : skip_scan(img->src, r->pos, img->len);
				status = r->pos + 1 >= img->len ? JPEG_MORE : 0;
			}
			else
				status = read_scan(r, img, r->scan_down);
			if (!status)
				r->scanning = 0;
		}
		else
			status = read_segment(r, img, whole);
		if (status < 0)
			break;
		if (status)
			return status == JPEG_MORE && whole ? 415 : status;
	}
	if (!r->started)
		return 415;
	if (reads_bands(r))
		return read_bands(r, img);
	if (r->buffered) {
		/* libjpeg smooths what is still inaccurate, but not for large ones. */
		for (int i = 0; i < r->components && r->w * r->h <= MOST_RARE_PIXELS; i++)
			for (int j = 0; j < 10; j++)
				if (r->component[i].precision[j])
					return 415;
		while (r->row < r->down)
			finish_row(r, img);
	}
	return 0;
}

int
jpeg_reader_push(JpegReader *r, Image *img, int whole)
{
	const int status = read_all(r, img, whole);
	/* Everything else that is unusual comes before the first scan. This is
	 * damage, and libjpeg would need a lot of memory to find it. */
	return status == 415 && whole && reads_bands(r) && r->scans <= MOST_SCANS ? 422 : status;
}
