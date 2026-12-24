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
	MOST_STRIDE = 1 << 14,         /* blocks in a row */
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
	/* The coefficients of the rows of MCUs from `base` on: where the first row
	 * of blocks is, and the size of each one. In progressive files, they are
	 * followed by which ones are not zero, except for the first of a block. */
	size_t begin, row_bytes;
	int16_t quant[64];
	int8_t precision[64];          /* bits that are still missing, or -1 for all */
	int seen;
	/* Where the first row of its samples is, and the bytes from each to the
	 * next. For pixels, that row is the one above the current MCUs. */
	size_t sample_begin, sample_stride;
	/* For lossy files: the samples are a window of `room` rows from the
	 * whole plane, starting with row `kept`. */
	Plane *plane;
	int kept, room;
} Component;

/* A block of an MCU in the current scan */
typedef struct {
	uint8_t component, scale;
	uint8_t step;                  /* blocks from an MCU to the next */
	uint8_t x, y;                  /* its place in an MCU */
	uint8_t blocks;                /* from this one to the next component */
	uint8_t dc, ac;                /* which of the codes it has, */
	uint8_t slot;                  /* and which of the shared tables */
	int stride;                    /* see Component */
	size_t row, row_bytes;         /* the current row of blocks */
} Part;

/* The bytes of the coefficients in a row of blocks */
#define ROW_BYTES(stride, scale) ((size_t) (stride) << (2 * (scale) + 1))

/* A scan, and how far it has been read */
typedef struct {
	int number;                    /* in the file, from 1 on */
	Part part[MOST_PARTS];
	int parts;
	int first, last, high, low;    /* its coefficients and their bits */
	uint32_t last_dc[4];           /* the sums of differences for each component */
	int averages;                  /* only these are needed: use average_row() */
	int mixed;                     /* it needs mixed_first_row() */
	int lanes;                     /* use lane_rows() */
	int lane_loss;                 /* how much longer that took, see lanes_loss() */
	int across, down;              /* its MCUs */
	int x, y;                      /* the next one */
	int interval, left;            /* MCUs between restart markers or 0, and up to the next one */
	int restarts;
	unsigned ends;                 /* blocks without further coefficients */
	unsigned tables;               /* which are the shared ones */
	Bits bits;
	const Codes *codes;            /* MOST_CODES */
	uint8_t *coefficients;         /* of all components */
	size_t room;                   /* so many bytes */
} Scan;

/* What is always true about it: each block of its MCUs is in the current row of
 * a component, which is in the memory for coefficients. The conditions are joined
 * with &, because the prover would look at all those in front of an && again for
 * each access behind it. */
#define PART(p, across, room, sets) ( \
	((p).component < 4) & ((p).scale < 4) & ((p).step >= 1) & ((p).step <= 2) & ((p).x < (p).step) & \
	((p).dc < AC) & ((p).ac >= AC) & ((p).ac < MOST_CODES) & ((p).slot < 4) & \
	((p).stride >= 1) & ((p).stride <= MOST_STRIDE) & ((uint32_t) (across) << ((p).step > 1) <= (uint32_t) (p).stride) & \
	(ROW_BYTES((p).stride, (p).scale & 3) + (size_t) !!(sets) * 8 * (size_t) (p).stride <= (p).row_bytes) & \
	((p).row_bytes <= (room)) & ((p).row <= (room) - (p).row_bytes))
#define PART_FITS(s, k) (((k) >= (s)->parts) | \
	(PART((s)->part[k], (s)->across, (s)->room, (s)->first) & ((s)->part[k].blocks >= 1) & ((s)->part[k].blocks + (k) <= (s)->parts)))
#define SCAN_FITS(s) (((s)->parts >= 1) & ((s)->parts <= MOST_PARTS) & ((s)->across >= 1) & ((s)->across <= MOST_STRIDE) & \
	((s)->first >= 0) & ((s)->first <= 63) & ((s)->last >= 0) & ((s)->last <= 63) & ((s)->low >= 0) & ((s)->low <= 13))
#define SCAN(s) \
	needs(object(s, sizeof(*(s)))) needs(SCAN_FITS(s)) needs(PART_FITS(s, 0)) needs(PART_FITS(s, 1)) needs(PART_FITS(s, 2)) \
	needs(PART_FITS(s, 3)) needs(PART_FITS(s, 4)) needs(PART_FITS(s, 5)) needs(PART_FITS(s, 6)) needs(PART_FITS(s, 7)) \
	needs(PART_FITS(s, 8)) needs(PART_FITS(s, 9))
/* The memory that it uses */
#define SCAN_INPUT(s) needs(object((s)->bits.bytes, INPUT_ROOM) && object((s)->codes, MOST_CODES * sizeof(Codes)))
#define SCAN_OUTPUT(s) needs(object((s)->coefficients, (s)->room))
/* The sums of the first coefficients are apart from it while a row is read. */
#define SUMS (4 * sizeof(uint32_t))

/* The coefficients of large files with several scans don't fit in memory. Then
 * all scans are read side by side, for some rows at a time. */
typedef struct {
	Scan scan;
	Codes codes[MOST_CODES];
	size_t pos;
	uint8_t bytes[INPUT_ROOM];
} KeptScan;

struct JpegReader {
	size_t pos;                    /* the next segment, or data of a scan */
	int w, h, components, progressive;
	Component component[4];
	enum Space space;
	int most_h, most_v;
	uint16_t quant[4][64];
	int quant_known;
	Codes codes[MOST_CODES];
	int interval;                  /* MCUs between restart markers, or 0 */
	int jfif, adobe, orientation;
	/* The segments of a color profile */
	int profile_parts, profile_seen;
	size_t profile[256], profile_size[256];

	int exact;                     /* no bits can be left out */
	int started;                   /* the first scan */
	int buffered;                  /* there are several scans */
	size_t memory;                 /* for coefficients */
	int band, base;                /* rows of MCUs in memory, and the first one */
	KeptScan *kept;
	int keeping, most_kept;        /* so many, and room for so many */
	int across, down;              /* MCUs of the picture */
	int out_w, out_h;
	int behind;                    /* a row needs samples from the next MCU */
	int scans;
	uint8_t unused[MOST_SCANS];    /* progressive scans that change nothing */
	size_t ends_at[MOST_SCANS];    /* the markers behind the scans, if they are known */

	int scanning, skipping;        /* the current scan */
	Scan scan;
	uint8_t *input;                /* its bytes */
	uint8_t *lane_memory;          /* see lanes_place() */
	size_t lane_room;              /* so many bytes */
	int row;                       /* the next row of MCUs to become pixels */
	int rows;
	uint8_t *samples;              /* of all components */
	size_t sample_room;            /* so many bytes */
	uint8_t *pixels;
	size_t pixel_stride, frame_size;
	uint8_t *wide;                 /* a row of each color at full width */
	size_t wide_stride;
	int16_t *sums;
};

/* All readers share the tables, which are large but quick to build. */
static Tables shared[4];
static unsigned shared_by, lanes_by, table_sets;
/* Two more tables for the lanes, in their memory. They are only there without
 * values. */
static Few *lane_few;
/* The bits that are set in a byte */
static uint8_t bit_list[256][8];

static const uint8_t zigzag[64] = {
	0, 1, 8, 16, 9, 2, 3, 10, 17, 24, 32, 25, 18, 11, 4, 5,
	12, 19, 26, 33, 40, 48, 41, 34, 27, 20, 13, 6, 7, 14, 21, 28,
	35, 42, 49, 56, 57, 50, 43, 36, 29, 22, 15, 23, 30, 37, 44, 51,
	58, 59, 52, 45, 38, 31, 39, 46, 53, 60, 61, 54, 47, 55, 62, 63,
};
/* Columns and rows are exchanged, see jpeg-pixels.h. */
INLINE int
place(int index)
{
	return (zigzag[index] & 7) << 3 | zigzag[index] >> 3;
}

JpegReader *
jpeg_reader_new(void)
{
	if (!bit_list[2][0])
		for (int i = 0; i < 256; i++)
			for (int j = 0, n = 0; j < 8; j++)
				if (i >> j & 1)
					bit_list[i][n++] = j;
	JpegReader *const r = calloc(1, sizeof(*r));
	if (!r)
		return NULL;
	r->memory = MOST_COEFFICIENTS;
	r->input = malloc(INPUT_ROOM);
	if (!r->input) {
		free(r);
		return NULL;
	}
	return r;
}

void
jpeg_reader_free(JpegReader *r)
{
	if (!r)
		return;
	for (int i = 0; i < 4; i++)
		plane_free(r->component[i].plane);
	free(r->scan.coefficients);
	free(r->input);
	free(r->kept);
	free(r->lane_memory);
	free(r->samples);
	free(r->pixels);
	free(r->wide);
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

/* Where a row of blocks is in the memory for coefficients. That is always one
 * which exists. */
INLINE size_t
row_at(const JpegReader *r, const Component *c, int y)
{
	const size_t at = c->begin + y * c->row_bytes;
	return at <= r->scan.room - c->row_bytes ? at : 0;
}

INLINE int16_t *
block_in(uint8_t *row, int scale, int x)
{
	return (int16_t *) row + (x << (2 * scale));
}

INLINE uint8_t *
row_of(const Scan *s, const Part *p)
{
	return s->coefficients + p->row;
}

/* Which coefficients in a row are not zero */
INLINE uint64_t *
found_in(const Scan *s, const Part *p)
{
	return (uint64_t *) (row_of(s, p) + ROW_BYTES(p->stride, p->scale));
}

/* Take a code from the AC table and store the coefficient. Returns how many
 * are left behind it. */
INLINE int
take(Cursor *in, uint32_t e, int left, int16_t *block, int scale, const uint8_t *to)
{
	drop(in, e);
	left += STEP_OF(e);
	store(block, scale, to, left, VALUE_OF(e));
	return left;
}

FITS(DC_BITS + MOST_DC + 3 * AC_BITS, REFILLED);
FITS(2 * (SKIP_BITS + MOST_AC), REFILLED);

/* Instead of how much a first coefficient changes: something is wrong */
enum { FAILED = 1 << 16 };

/* In promises about blocks: how far a reader may have come since a loop began,
 * after so many lookups. Each of them passes at least one coefficient. */
#define LOOKED(input, in, lookups) (within_loop(input, (in)->at, entered((in)->at)) && \
	POSITION(input, (in)->at, (in)->count) >= POSITION(input, entered((in)->at), entered((in)->count)) - MOST_DROPPED * (lookups))
#define PASSED_SINCE(left) (entered(left) - ((left) > 0 ? (left) : 0))
/* and in a block */
#define BLOCK_INPUT (MOST_LOOKUPS * MOST_DROPPED / 8 + 16)
#define IN_BLOCK(input, in) \
	needs(object(in, sizeof(*(in))) && within((input) + BLOCK_INPUT, (in)->at, (input) + INPUT_TOP)) \
	gives(within(input, (in)->at, before((in)->at))) \
	gives(POSITION(input, (in)->at, (in)->count) >= POSITION(input, before((in)->at), before((in)->count)) - MOST_LOOKUPS * MOST_DROPPED)

/* Pass the other coefficients of a block, which aren't needed. left: how many
 * there are. Returns 0 if something is wrong. */
INLINE int
skip_rest(const uint8_t *input, Cursor *in, const uint16_t *skip, const Codes *ac, int left)
PROMISE(
	needs(object(input, INPUT_ROOM) && object(in, sizeof(*in)) && left >= 1 && left <= 63)
	needs(within(input + left * MOST_DROPPED / 8 + 8, in->at, input + INPUT_TOP))
	needs(object(skip, sizeof(*skip) << SKIP_BITS) && object(ac, sizeof(*ac)))
	writes(*in)
	gives(within(input, in->at, before(in->at)))
	gives(POSITION(input, in->at, in->count) >= POSITION(input, before(in->at), before(in->count)) - left * MOST_DROPPED)
)
{
	for (;;)
	LOOP(writes(left, *in) keeps(left >= 1 && left <= entered(left) && LOOKED(input, in, entered(left) - left)) lessens(left))
	{
		refill(in);
		uint32_t e = look16(skip, SKIP_BITS, in);
		drop(in, e);
		left -= PASSED(e);
		if (left > 0) {
			e = look16(skip, SKIP_BITS, in);
			drop(in, e);
			left -= PASSED(e);
			if (left > 0)
				continue;
		}
		if (!left || (left < STEP_SLOW && left > STEP_END))
			return 1;
		/* It's a long code, or there are some of the next block. Go back, and take
		 * only the first one. */
		go_to(input, in, POSITION(input, in->at, in->count + e));
		left += PASSED(e);
		if (!(e = slow_code(ac, in->bits, 0)))
			return 0;
		drop(in, e);
		left += STEP_OF(e);
		if (left <= 0)
			return !left || left < STEP_SLOW;
	}
}

/* Read the next block of a sequential scan, except for its first coefficient.
 * Returns how much that changes, or FAILED. */
INLINE int
sequential_block(const uint8_t *input, Cursor *in, const Tables *t, const Codes *dc, const Codes *ac, int scale, int16_t *block)
PROMISE(
	needs(object(input, INPUT_ROOM))
	IN_BLOCK(input, in)
	needs(object(t, sizeof(*t)) && object(dc, sizeof(*dc)) && object(ac, sizeof(*ac)))
	needs(scale >= 0 && scale <= 3 && object(block, BLOCK_BYTES(scale)))
	writes(*in, bytes(block, BLOCK_BYTES(scale)))
)
{
	refill(in);
	uint32_t e = look16(t->dc, DC_BITS, in);
	int change = 0;
	if (__builtin_expect(!e, 0)) {
		if (!(e = slow_dc(dc, in->bits)))
			return FAILED;
		/* The next codes may not fit behind such a long one. */
		change = difference(e, in->bits);
		drop(in, e);
		refill(in);
		e = 0;
	}
	change += difference(e, in->bits);
	drop(in, e);

	const uint8_t *const to = PLACES_OF(scale);
	const int unused = FOLLOWING(last_index[scale]);
	int left = 63;
	while (left > unused)
	LOOP(
		writes(left, e, *in, bytes(block, BLOCK_BYTES(scale)))
		keeps(left > -BEYOND && left <= 63 && LOOKED(input, in, PASSED_SINCE(left)))
		lessens(left)
	)
	{
		/* Three codes from the table also fit behind a difference. */
		if (left < 63)
			refill(in);
		e = look32(t->ac, AC_BITS, in);
		left = take(in, e, left, block, scale, to);
		if (left > unused) {
			e = look32(t->ac, AC_BITS, in);
			left = take(in, e, left, block, scale, to);
		}
		if (left > unused) {
			e = look32(t->ac, AC_BITS, in);
			left = take(in, e, left, block, scale, to);
		}
		if (!(e & 63)) {
			left -= STEP_OF(e);
			refill(in);
			if (!(e = slow_code(ac, in->bits, 0)))
				return FAILED;
			left = take(in, e, left, block, scale, to);
		}
	}
	if (left < 0 && left > STEP_SLOW)
		return FAILED;
	return left <= 0 || skip_rest(input, in, t->skip, ac, left) ? change : FAILED;
}

/* In promises about MCUs */
#define IN_MCU(s, in) \
	SCAN(s) SCAN_INPUT(s) \
	needs(object(in, sizeof(*(in)))) \
	needs(within((s)->bits.bytes + MCU_BYTES - 16, (in)->at, (s)->bits.bytes + INPUT_TOP)) \
	gives(within(before((in)->at) - (MCU_BYTES - 16), (in)->at, before((in)->at)))
/* and about loops over them. All that was read has to be in front of the end,
 * if there is more input. */
#define IN_ROW(s, in) within_loop((s)->bits.bytes + ((s)->bits.over ? 0 : (s)->bits.end - 16), (in).at, (s)->bits.bytes + INPUT_TOP)
#define ROW(s, stop) \
	SCAN(s) SCAN_INPUT(s) SCAN_OUTPUT(s) \
	needs(BITS(&(s)->bits)) \
	needs((s)->x >= 0 && (s)->x <= (stop) && (stop) <= (s)->across) \
	gives(BITS(&(s)->bits) && (s)->x >= before((s)->x) && (s)->x <= (stop))

/* Block k of MCU x in the row. Returns 0 if something is wrong. */
INLINE int
sequential_part(const Scan *s, Cursor *in, uint32_t *sums, int x, int k)
PROMISE(
	needs(object(s, sizeof(*s)))
	needs((s->parts <= MOST_PARTS) & (k >= 0) & (k < s->parts) & (s->across <= MOST_STRIDE) & (x >= 0) & (x < s->across))
	needs(PART_FITS(s, k))
	SCAN_INPUT(s) SCAN_OUTPUT(s)
	needs(object(sums, SUMS))
	IN_BLOCK(s->bits.bytes, in)
	writes(*in, whole(sums), whole(s->coefficients))
)
{
	const Part *const p = &s->part[k];
	int16_t *const block = block_in(row_of(s, p), p->scale, x * p->step + p->x);
	const int change = sequential_block(s->bits.bytes, in, &shared[p->slot], &s->codes[p->dc], &s->codes[p->ac], p->scale, block);
	if (change == FAILED)
		return 0;
	block[0] = sums[p->component] += change;
	return 1;
}

INLINE int
sequential_mcu(const Scan *s, Cursor *in, uint32_t *sums, int x)
PROMISE(
	IN_MCU(s, in)
	SCAN_OUTPUT(s)
	needs(object(sums, SUMS) && x >= 0 && x < s->across)
	writes(*in, whole(sums), whole(s->coefficients))
)
{
	for (int k = 0; k < s->parts; k++)
	LOOP(
		writes(k, *in, whole(sums), whole(s->coefficients))
		keeps(k >= 0 && k <= s->parts && LOOKED(s->bits.bytes, in, k * MOST_LOOKUPS))
		lessens(s->parts - k)
	)
		if (!sequential_part(s, in, sums, x, k))
			return 0;
	return 1;
}

/* What the rows of a scan with first coefficients write */
#define FIRSTS(s) s->x, s->bits.bits, s->bits.count, s->bits.at, bytes(s->last_dc, sizeof(s->last_dc)), whole(s->coefficients)

/* The next MCUs of a row in a sequential scan */
STEP int
sequential_row(Scan *s, int stop)
PROMISE(ROW(s, stop) writes(FIRSTS(s)))
{
	uint32_t sums[4];
	memcpy(sums, s->last_dc, sizeof(sums));
	Cursor in = cursor_of(&s->bits);
	const uint8_t *const floor = s->bits.bytes + s->bits.floor;
	int x = s->x;
	for (; x < stop && in.at >= floor; x++)
	LOOP(
		writes(x, in, whole(sums), whole(s->coefficients))
		keeps(x >= entered(x) && x <= stop && IN_ROW(s, in))
		lessens(stop - x)
	)
		if (!sequential_mcu(s, &in, sums, x))
			return 415;
	keep_cursor(&s->bits, &in);
	memcpy(s->last_dc, sums, sizeof(sums));
	s->x = x;
	return 0;
}

FITS(MOST_CODE + MOST_DC + SKIP_BITS + MOST_AC, REFILLED);

/* The same as sequential_block() if only the first coefficient matters. Above
 * its lowest six bits, in->count has how many others are left. */
INLINE int
average(const uint8_t *input, Cursor *in, const Tables *t, const Codes *dc, const Codes *ac)
PROMISE(
	needs(object(input, INPUT_ROOM))
	IN_BLOCK(input, in)
	needs(object(t, sizeof(*t)) && object(dc, sizeof(*dc)) && object(ac, sizeof(*ac)))
	writes(*in)
)
{
	(void) input;
	refill(in);
	uint32_t e = look16(t->dc, DC_BITS, in);
	if (__builtin_expect(!e, 0) && !(e = long_dc(dc, in->bits)))
		return FAILED;
	const int change = difference(e, in->bits);
	drop(in, e);
	uint32_t next;
	in->count = (in->count & 63) | 63 * PASSED_ONE;
	for (;;)
	LOOP(
		writes(e, next, *in)
		keeps(in->count >= PASSED_ONE && in->count <= entered(in->count))
		keeps(LOOKED(input, in, (entered(in->count) >> 6) - (in->count >> 6)))
		lessens(in->count)
	)
	{
		/* One lookup fits behind the longest difference, and two into a refill. */
		e = look16(t->skip, SKIP_BITS, in);
		next = in->count - PASSED_ONE - e;
		if ((int) next >= PASSED_ONE) {
			in->bits <<= e & 63;
			in->count = next;
			refill(in);
			e = look16(t->skip, SKIP_BITS, in);
			next = in->count - PASSED_ONE - e;
			if ((int) next >= PASSED_ONE) {
				in->bits <<= e & 63;
				in->count = next;
				continue;
			}
		}
		if (__builtin_expect((int) next >= 0 || (int) next < (STEP_SLOW + 1) * PASSED_ONE, 1))
			break;
		/* It's a long code, or there are some of the next block. */
		refill(in);
		e = single_step(ac, in->bits);
		next = in->count - PASSED_ONE - e;
		if (!e || ((int) next < 0 && (int) next >= (STEP_SLOW + 1) * PASSED_ONE))
			return FAILED;
		if ((int) next < PASSED_ONE)
			break;
		in->bits <<= e & 63;
		in->count = next;
		refill(in);
	}
	drop(in, e);
	return change;
}

/* The compiler would make a lot of code for a loop that is short enough. */
#ifdef CBMC
#define PLAIN_LOOP
#else
#define PLAIN_LOOP _Pragma("clang loop vectorize(disable) interleave(disable) unroll(disable)")
#endif

/* The differences of a component become sums. There are n groups of blocks,
 * `parts` apart. */
INLINE uint32_t
add_up(int16_t *changes, int parts, int blocks, int n, uint32_t sum)
PROMISE(
	needs(n >= 1 && n <= GROUP && parts >= 1 && parts <= MOST_PARTS && blocks >= 1 && blocks <= parts)
	needs(object(changes, sizeof(*changes) * ((n - 1) * parts + blocks)))
	writes(whole(changes))
)
{
	const int last = (n - 1) * parts;
	for (int at = 0; at <= last; at += parts)
	LOOP(writes(at, sum, whole(changes)) keeps(at >= 0 && at <= last + parts) lessens(last - at))
		for (int i = 0; i < blocks; i++)
		COUNTS(i, blocks, sum, whole(changes))
			changes[at + i] = sum += changes[at + i];
	return sum;
}

/* Store the first coefficients of n blocks in a row, from block x on. They are
 * `parts` apart in the list, and `step` in the row, which has `stride` blocks. */
INLINE void
store_part(uint8_t *row, int stride, int scale, int x, int step, const int16_t *from, int parts, int n)
PROMISE(
	needs(n >= 1 && n <= GROUP && parts >= 1 && parts <= MOST_PARTS && step >= 1 && step <= 2 && scale >= 0 && scale <= 3)
	needs(stride >= 1 && stride <= MOST_STRIDE && x >= 0 && x < MOST_STRIDE && x + (n - 1) * step < stride)
	needs(object(from, sizeof(*from) * ((n - 1) * parts + 1)) && object(row, ROW_BYTES(stride, scale)))
	writes(whole(row))
)
{
	(void) stride;
	if (!scale)
		PLAIN_LOOP for (int i = 0; i < n; i++)
		COUNTS(i, n, whole(row))
			((int16_t *) row)[x + i * step] = from[i * parts];
	else
		PLAIN_LOOP for (int i = 0; i < n; i++)
		COUNTS(i, n, whole(row))
			*block_in(row, scale, x + i * step) = from[i * parts];
}

/* Add up the differences of n MCUs from x on. The sums are the first
 * coefficients. */
INLINE void
store_firsts(const Scan *s, uint32_t *sums, int16_t *changes, int x, int n)
PROMISE(
	SCAN(s) SCAN_OUTPUT(s)
	needs(object(sums, SUMS) && object(changes, sizeof(*changes) * GROUP * MOST_PARTS))
	needs(n >= 1 && n <= GROUP && x >= 0 && x < s->across && n <= s->across - x)
	writes(whole(sums), whole(changes), whole(s->coefficients))
)
{
	const int parts = s->parts;
	for (int i = 0, blocks; i < parts; i += blocks)
	LOOP(
		writes(i, blocks, whole(sums), whole(changes))
		keeps(i >= 0 && i <= parts)
		lessens(parts - i)
	)
	{
		uint32_t *const sum = &sums[s->part[i].component];
		blocks = s->part[i].blocks;
		*sum = add_up(changes + i, parts, blocks, n, *sum);
	}
	for (int i = 0; i < parts; i++)
	COUNTS(i, parts, whole(s->coefficients))
	{
		const Part *const p = &s->part[i];
		store_part(row_of(s, p), p->stride, p->scale, x * p->step + p->x, p->step, changes + i, parts, n);
	}
}

/* In promises: blocks from `from` to `to` have been read since a loop began. */
#define PARTS_READ(i, from, to, input, in, lookups, ...) LOOP( \
	writes(i, *(in), __VA_ARGS__) \
	keeps(i >= (from) && i <= (to) && LOOKED(input, in, (i - (from)) * (lookups))) \
	lessens((to) - i) \
)

/* The differences in an MCU: some blocks of brightness, then the colors, which
 * share their tables. Returns 0 if something is wrong. */
INLINE int
average_mcu(const Scan *s, Cursor *in, int16_t *out)
PROMISE(
	IN_MCU(s, in)
	needs(object(out, sizeof(*out) * s->parts))
	writes(*in, whole(out))
)
{
	const uint8_t *const input = s->bits.bytes;
	const int parts = s->parts, lumas = s->part->blocks;
	const Part *const luma = s->part, *const color = &s->part[parts - 1];
	for (int i = 0; i < lumas; i++)
	PARTS_READ(i, 0, lumas, input, in, MOST_LOOKUPS, whole(out))
	{
		const int change = average(input, in, &shared[0], &s->codes[luma->dc], &s->codes[luma->ac]);
		if (change == FAILED)
			return 0;
		out[i] = change;
	}
	for (int i = lumas; i < parts; i++)
	PARTS_READ(i, lumas, parts, input, in, MOST_LOOKUPS, whole(out))
	{
		const int change = average(input, in, &shared[1], &s->codes[color->dc], &s->codes[color->ac]);
		if (change == FAILED)
			return 0;
		out[i] = change;
	}
	return 1;
}

/* The same as sequential_row() for the usual kinds of files if only averages
 * are needed. That is most of the work for large photos. */
STEP int
average_row(Scan *s, int stop)
PROMISE(ROW(s, stop) writes(FIRSTS(s)))
{
	int16_t changes[GROUP * MOST_PARTS];
	uint32_t sums[4];
	memcpy(sums, s->last_dc, sizeof(sums));
	Cursor in = cursor_of(&s->bits);
	const uint8_t *const floor = s->bits.bytes + s->bits.floor;
	const int parts = s->parts;
	int x = s->x;
	while (x < stop && in.at >= floor)
	LOOP(
		writes(x, in, whole(changes), whole(sums), whole(s->coefficients))
		keeps(x >= entered(x) && x <= stop && IN_ROW(s, in))
		lessens(stop - x)
	)
	{
		const int most = stop - x < GROUP ? stop - x : GROUP;
		int n = 0;
		while (n < most && in.at >= floor)
		LOOP(
			writes(n, in, whole(changes))
			keeps(n >= 0 && n <= most && IN_ROW(s, in) && (n || in.at >= floor))
			lessens(most - n)
		)
			if (!average_mcu(s, &in, changes + n++ * parts))
				return 415;
		store_firsts(s, sums, changes, x, n);
		x += n;
	}
	keep_cursor(&s->bits, &in);
	memcpy(s->last_dc, sums, sizeof(sums));
	s->x = x;
	return 0;
}

/* The next first coefficient of a progressive scan, or FAILED. Large ones
 * are not in the table with values. */
INLINE int
first(const uint8_t *input, Cursor *in, const Tables *t, const Codes *codes, int low)
PROMISE(
	needs(object(input, INPUT_ROOM) && object(in, sizeof(*in)) && within(input + 16, in->at, input + INPUT_TOP))
	needs(object(t, sizeof(*t)) && object(codes, sizeof(*codes)) && low >= 0 && low <= 13)
	writes(*in)
	gives(within(input, in->at, before(in->at)))
	gives(POSITION(input, in->at, in->count) >= POSITION(input, before(in->at), before(in->count)) - MOST_DROPPED)
)
{
	(void) input;
	uint32_t e = look32(t->ac, AC_BITS, in);
	int change = VALUE_OF(e);
	if (__builtin_expect(STEP_OF(e) == STEP_SLOW, 0)) {
		refill(in);
		if (!(e = look16(t->dc, DC_BITS, in)) && !(e = slow_dc(codes, in->bits)))
			return FAILED;
		change = (int16_t) (difference(e, in->bits) * (1 << low));
		drop(in, e);
		refill(in);
		e = 0;
	}
	drop(in, e);
	return change;
}

/* In promises: an MCU of first coefficients. There is enough input for many. */
#define IN_FIRSTS(s, in, out) \
	SCAN(s) SCAN_INPUT(s) \
	needs(object(in, sizeof(*(in)))) \
	needs(within((s)->bits.bytes + MOST_PARTS * MOST_DROPPED / 8 + 17, (in)->at, (s)->bits.bytes + INPUT_TOP)) \
	needs(object(out, sizeof(*(out)) * (s)->parts)) \
	writes(*(in), whole(out)) \
	gives(within((s)->bits.bytes, (in)->at, before((in)->at))) \
	gives(POSITION((s)->bits.bytes, (in)->at, (in)->count) >= POSITION((s)->bits.bytes, before((in)->at), before((in)->count)) - (s)->parts * MOST_DROPPED)

FITS(5 * AC_BITS, REFILLED);

/* The differences in an MCU: some blocks of the first component, then up to
 * five which share their tables. Returns 0 if something is wrong. */
INLINE int
first_mcu(const Scan *s, Cursor *in, int16_t *out)
PROMISE(IN_FIRSTS(s, in, out))
{
	const uint8_t *const input = s->bits.bytes;
	const int parts = s->parts, lumas = s->part->blocks;
	const Part *const luma = s->part, *const color = &s->part[parts - 1];
	/* This is enough for five codes from the tables. */
	refill(in);
	for (int i = 0; i < lumas; i++)
	PARTS_READ(i, 0, lumas, input, in, 1, whole(out))
	{
		const int change = first(input, in, &shared[0], &s->codes[luma->dc], s->low);
		if (change == FAILED)
			return 0;
		out[i] = change;
	}
	if (parts > 5)
		refill(in);
	for (int i = lumas; i < parts; i++)
	PARTS_READ(i, lumas, parts, input, in, 1, whole(out))
	{
		const int change = first(input, in, &shared[color->slot], &s->codes[color->dc], s->low);
		if (change == FAILED)
			return 0;
		out[i] = change;
	}
	return 1;
}

/* The same for components with any tables */
INLINE int
mixed_first_mcu(const Scan *s, Cursor *in, int16_t *out)
PROMISE(IN_FIRSTS(s, in, out))
{
	for (int i = 0; i < s->parts; i++)
	PARTS_READ(i, 0, s->parts, s->bits.bytes, in, 1, whole(out))
	{
		const Part *const p = &s->part[i];
		refill(in);
		const int change = first(s->bits.bytes, in, &shared[p->slot], &s->codes[p->dc], s->low);
		if (change == FAILED)
			return 0;
		out[i] = change;
	}
	return 1;
}

FITS(GROUP * MOST_PARTS * MOST_DROPPED + 63, (MCU_BYTES - 16) * 8);

/* The first coefficients of a progressive scan, without their lowest bits.
 * The input for a group of MCUs is always there. */
INLINE int
first_rows(Scan *s, int stop, int mixed)
{
	int16_t changes[GROUP * MOST_PARTS];
	uint32_t sums[4];
	memcpy(sums, s->last_dc, sizeof(sums));
	Cursor in = cursor_of(&s->bits);
	const uint8_t *const floor = s->bits.bytes + s->bits.floor;
	const int parts = s->parts;
	int x = s->x;
	while (x < stop && in.at >= floor)
	LOOP(
		writes(x, in, whole(changes), whole(sums), whole(s->coefficients))
		keeps(x >= entered(x) && x <= stop && IN_ROW(s, in))
		lessens(stop - x)
	)
	{
		const int n = stop - x < GROUP ? stop - x : GROUP;
		for (int i = 0; i < n; i++)
		LOOP(
			writes(i, in, whole(changes))
			keeps(i >= 0 && i <= n && LOOKED(s->bits.bytes, &in, i * parts))
			lessens(n - i)
		)
			if (!(mixed ? mixed_first_mcu(s, &in, changes + i * parts) : first_mcu(s, &in, changes + i * parts)))
				return 415;
		store_firsts(s, sums, changes, x, n);
		x += n;
	}
	keep_cursor(&s->bits, &in);
	memcpy(s->last_dc, sums, sizeof(sums));
	s->x = x;
	return 0;
}

STEP int
first_row(Scan *s, int stop)
PROMISE(ROW(s, stop) writes(FIRSTS(s)))
{
	return first_rows(s, stop, 0);
}

STEP int
mixed_first_row(Scan *s, int stop)
PROMISE(ROW(s, stop) writes(FIRSTS(s)))
{
	return first_rows(s, stop, 1);
}

/* Add bits to the first coefficients of n blocks in a row, from block x on.
 * They are `parts` apart, and `step` in the row, which has `stride` blocks. */
INLINE void
add_bits(uint8_t *row, int stride, int scale, int x, int step, uint64_t bits, int parts, int low, int n)
PROMISE(
	needs(n >= 1 && n <= REFILLED && parts >= 1 && parts <= MOST_PARTS && step >= 1 && step <= 2 && scale >= 0 && scale <= 3 && low >= 0 && low <= 13)
	needs(stride >= 1 && stride <= MOST_STRIDE && x >= 0 && x < MOST_STRIDE && x + (n - 1) * step < stride)
	needs(object(row, ROW_BYTES(stride, scale)))
	writes(whole(row))
)
{
	(void) stride;
	PLAIN_LOOP for (int i = 0; i < n; i++, bits <<= parts)
	COUNTS(i, n, bits, whole(row))
		*block_in(row, scale, x + i * step) |= (int) (bits >> 63) << low;
}

/* Their next bit */
INLINE void
first_bits(const Scan *s, uint64_t bits, int x, int n)
PROMISE(
	SCAN(s) SCAN_OUTPUT(s)
	needs(n >= 1 && n <= REFILLED && x >= 0 && x < s->across && n <= s->across - x)
	writes(whole(s->coefficients))
)
{
	for (int i = 0; i < s->parts; i++)
	COUNTS(i, s->parts, whole(s->coefficients))
	{
		const Part *const p = &s->part[i];
		add_bits(row_of(s, p), p->stride, p->scale, x * p->step + p->x, p->step, bits << i, s->parts, s->low, n);
	}
}

STEP int
first_bit_row(Scan *s, int stop)
PROMISE(ROW(s, stop) writes(FIRSTS(s)))
{
	Cursor in = cursor_of(&s->bits);
	const uint8_t *const floor = s->bits.bytes + s->bits.floor;
	const int parts = s->parts, group = REFILLED / parts;
	int x = s->x;
	while (x < stop && in.at >= floor)
	LOOP(
		writes(x, in, whole(s->coefficients))
		keeps(x >= entered(x) && x <= stop && IN_ROW(s, in))
		lessens(stop - x)
	)
	{
		refill(&in);
		const int n = stop - x < group ? stop - x : group;
		first_bits(s, in.bits, x, n);
		drop(&in, n * parts);
		x += n;
	}
	keep_cursor(&s->bits, &in);
	s->x = x;
	return 0;
}

/* How many blocks end with this one. The value of the code tells how many
 * bits follow for that. */
INLINE unsigned
block_ends(Cursor *in, uint32_t e)
{
	const int more = VALUE_OF(e) & 15;
	drop(in, e);
	refill(in);
	const unsigned n = (1u << more) + (unsigned) (in->bits >> 1 >> (63 - more));
	drop(in, more);
	return n;
}

/* In promises: block x of a progressive scan of other coefficients. It is the
 * only one in its MCU, so there is more input than for the other blocks. */
#define IN_PROGRESSIVE(s, in, x) \
	SCAN(s) SCAN_INPUT(s) SCAN_OUTPUT(s) \
	needs((s)->first && object(in, sizeof(*(in)))) \
	needs((x) >= 0 && (x) < (s)->across && within((s)->bits.bytes + MCU_BYTES - 16, (in)->at, (s)->bits.bytes + INPUT_TOP)) \
	gives(within(before((in)->at) - (MCU_BYTES - 16), (in)->at, before((in)->at)))

/* Read block x of a scan with the other coefficients, without their lowest
 * bits. ends: how many blocks behind it have none. Returns 0 if something is
 * wrong. */
INLINE int
rough_block(const Scan *s, Cursor *in, unsigned *ends, int x)
PROMISE(
	IN_PROGRESSIVE(s, in, x)
	needs(object(ends, sizeof(*ends)))
	writes(*in, *ends, whole(s->coefficients))
)
{
	const Part *const p = s->part;
	const uint32_t *const table = shared[p->slot].ac;
	const uint8_t *const to = PLACES_OF(p->scale);
	const int unused = FOLLOWING(s->last);
	int16_t *const block = block_in(row_of(s, p), p->scale, x), dc = *block;
	uint64_t set = 0;
	int left = FOLLOWING(s->first) + 1;
	for (;;)
	LOOP(
		writes(left, set, *in, *ends, bytes(block, BLOCK_BYTES(p->scale)))
		keeps(left >= 0 && left <= entered(left) && LOOKED(s->bits.bytes, in, PASSED_SINCE(left)))
		lessens(left)
	)
	{
		refill(in);
		uint32_t e = look32(table, AC_BITS, in);
		if (STEP_OF(e) <= STEP_SLOW) {
			if (STEP_OF(e) == STEP_SLOW && !(e = slow_code(&s->codes[p->ac], in->bits, s->low)))
				return 0;
			if (STEP_OF(e) == STEP_END) {
				*ends = block_ends(in, e) - 1;
				break;
			}
		}
		left = take(in, e, left, block, p->scale, to);
		set |= (uint64_t) (VALUE_OF(e) != 0) << (FOLLOWING(left) & 63);
		if (left < unused)
			return 0;
		if (left == unused)
			break;
	}
	*block = dc;
	found_in(s, p)[x] |= set;
	return 1;
}

/* What the rows of the other coefficients write */
#define OTHERS(s) s->x, s->ends, s->bits.bits, s->bits.count, s->bits.at, whole(s->coefficients)

STEP int
rough_row(Scan *s, int stop)
PROMISE(ROW(s, stop) needs(s->first) writes(OTHERS(s)))
{
	Cursor in = cursor_of(&s->bits);
	const uint8_t *const floor = s->bits.bytes + s->bits.floor;
	unsigned ends = s->ends;
	int x = s->x;
	for (; x < stop; x++)
	LOOP(
		writes(x, in, ends, whole(s->coefficients))
		keeps(x >= entered(x) && x <= stop && IN_ROW(s, in))
		lessens(stop - x)
	)
	{
		if (ends) {
			const int n = ends < (unsigned) (stop - x) ? (int) ends : stop - x;
			ends -= n;
			x += n - 1;
			continue;
		}
		if (in.at < floor)
			break;
		if (!rough_block(s, &in, &ends, x))
			return 415;
	}
	keep_cursor(&s->bits, &in);
	s->ends = ends;
	s->x = x;
	return 0;
}

/* Another bit for each coefficient in `set`, from the top of `next` */
INLINE void
refine(int16_t *block, int scale, uint64_t set, uint64_t next, int one)
PROMISE(
	needs(scale >= 0 && scale <= 3 && object(block, BLOCK_BYTES(scale)) && one >= 1 && one <= 1 << 13)
	writes(bytes(block, BLOCK_BYTES(scale)))
)
{
	const uint8_t *const to = PLACES_OF(scale);
	for (; set; set &= set - 1, next <<= 1)
	LOOP(writes(set, next, bytes(block, BLOCK_BYTES(scale))) keeps(1) lessens(set))
	{
		int16_t *const p = (int16_t *) ((uint8_t *) block + to[FOLLOWING(__builtin_ctzll(set))]);
		const int v = *p;
		*p = v + (((v >> 31 | 1) * one) & -(int) (next >> 63));
	}
}

/* List the bits that are set. This writes up to eight bytes more. Returns how
 * many there are. */
INLINE int
list_bits(uint8_t *out, uint64_t set)
PROMISE(needs(object(out, 64 + 8)) writes(whole(out)) gives(returned >= 0 && returned <= 64))
{
	int n = 0;
	for (int i = 0; set; i += 8, set >>= 8)
	LOOP(
		writes(i, set, n, whole(out))
		keeps(i >= 0 && i <= 64 && !(i & 7) && n >= 0 && n <= i && (i == 64 ? !set : set <= ~0ull >> i))
		lessens(set)
	)
	{
		const uint64_t some = load64(bit_list[set & 255]) + i * 0x0101010101010101;
		memcpy(out + n, &some, 8);
		n += __builtin_popcount(set & 255);
	}
	return n;
}

/* Move n of the next bits to the end of `known`. At least 32 of them must be
 * there, also behind a new coefficient of one bit. */
FITS(MOST_CODE + 1 + 32, REFILLED);
INLINE uint64_t
take_bits(const uint8_t *input, Cursor *in, uint64_t known, int n)
PROMISE(
	needs(object(input, INPUT_ROOM) && object(in, sizeof(*in)) && within(input + 32, in->at, input + INPUT_TOP))
	writes(*in)
	gives(within(input, in->at, before(in->at)))
	gives(POSITION(input, in->at, in->count) >= POSITION(input, before(in->at), before(in->count)) - 2 * MOST_DROPPED)
)
{
	(void) input;
	if (__builtin_expect(n > 32, 0)) {
		known = known << 32 | in->bits >> 32;
		drop(in, 32);
		refill(in);
		n -= 32;
	}
	known = known << (n & 63) | in->bits >> 1 >> (~n & 63);
	drop(in, n);
	return known;
}

/* The new coefficients of a block in a scan of next bits, whose places are in
 * `zeros`. A code tells how many zeros stay so before the next new one. Behind
 * it is a bit for each coefficient in between that is known. These come out in
 * *bits, and their number in *taken. Returns the set of the new ones, or 1 if
 * something is wrong. */
INLINE uint64_t
fine_codes(const Scan *s, Cursor *in, unsigned *ends, uint64_t known, int16_t *block, uint64_t *bits, int *taken)
PROMISE(
	SCAN(s) SCAN_INPUT(s)
	needs(s->first && object(in, sizeof(*in)))
	needs(within(s->bits.bytes + 200 * MOST_DROPPED / 8, in->at, s->bits.bytes + INPUT_TOP))
	needs(object(ends, sizeof(*ends)) && object(bits, sizeof(*bits)) && object(taken, sizeof(*taken)) && *taken == 0)
	needs(object(block, BLOCK_BYTES(s->part->scale)))
	writes(*in, *ends, *bits, *taken, bytes(block, BLOCK_BYTES(s->part->scale)))
	gives(within(s->bits.bytes, in->at, before(in->at)) && *taken >= -128 && *taken <= 256)
	gives(POSITION(s->bits.bytes, in->at, in->count) >= POSITION(s->bits.bytes, before(in->at), before(in->count)) - 194 * MOST_DROPPED)
)
{
	const Part *const p = s->part;
	const uint32_t *const table = shared[p->slot].ac;
	const uint8_t *const input = s->bits.bytes, *const to = PLACES_OF(p->scale);
	const int first = s->first, last = s->last, one = 1 << s->low;
	const uint64_t scan = ((uint64_t) 2 << last) - ((uint64_t) 1 << first);
	uint8_t zeros[64 + 8];
	uint64_t new = 0;
	int listed = 0, passed = 0;
	for (;;)
	LOOP(
		writes(new, listed, passed, *in, *ends, *bits, *taken, whole(zeros), bytes(block, BLOCK_BYTES(p->scale)))
		keeps(listed >= 0 && listed <= 64 && passed >= 0 && passed <= listed && LOOKED(input, in, 3 * passed))
		keeps(*taken >= -128 && *taken <= 256)
		lessens(64 - passed)
	)
	{
		refill(in);
		uint32_t e = look32(table, AC_BITS, in);
		if (STEP_OF(e) <= STEP_SLOW) {
			if (STEP_OF(e) == STEP_SLOW && !(e = slow_code(&s->codes[p->ac], in->bits, s->low)))
				return 1;
			if (STEP_OF(e) == STEP_END) {
				*ends = block_ends(in, e);
				break;
			}
			/* New coefficients have only one bit. */
			if (VALUE_OF(e) && VALUE_OF(e) != one && VALUE_OF(e) != -one)
				return 1;
		}
		drop(in, e);
		if (!listed)
			listed = list_bits(zeros, ~known & scan);
		passed -= STEP_OF(e);
		if (passed > listed)
			return 1;
		const int k = zeros[passed - 1], between = k - first - (passed - 1) - *taken;
		*bits = take_bits(input, in, *bits, between);
		*taken += between;
		store(block, p->scale, to, FOLLOWING(k), VALUE_OF(e));
		new |= (uint64_t) (VALUE_OF(e) != 0) << (k & 63);
		if (k >= last)
			break;
	}
	return new;
}

/* The next bit of the coefficients in block x. known: which of them are not
 * zero yet. ends: blocks without new ones, from this one on. Returns 0 if
 * something is wrong. */
INLINE int
fine_block(const Scan *s, Cursor *in, unsigned *ends, uint64_t known, int x)
PROMISE(
	IN_PROGRESSIVE(s, in, x)
	needs(object(ends, sizeof(*ends)))
	writes(*in, *ends, whole(s->coefficients))
)
{
	const Part *const p = s->part;
	const uint64_t used = ((uint64_t) 2 << last_index[p->scale]) - 1;
	int16_t *const block = block_in(row_of(s, p), p->scale, x), dc = *block;
	const int all = __builtin_popcountll(known);
	uint64_t bits = 0;
	int taken = 0;
	if (!*ends) {
		const uint64_t new = fine_codes(s, in, ends, known, block, &bits, &taken);
		if (new == 1)
			return 0;
		found_in(s, p)[x] |= new;
	}
	if (all) {
		refill(in);
		bits = take_bits(s->bits.bytes, in, bits, all - taken);
		refine(block, p->scale, known & used, bits << (64 - all), 1 << s->low);
	}
	*ends -= *ends > 0;
	*block = dc;
	return 1;
}

/* The next bit of all coefficients of a progressive scan */
STEP int
fine_row(Scan *s, int stop)
PROMISE(ROW(s, stop) needs(s->first) writes(OTHERS(s)))
{
	Cursor in = cursor_of(&s->bits);
	const uint8_t *const floor = s->bits.bytes + s->bits.floor;
	const uint64_t scan = ((uint64_t) 2 << s->last) - ((uint64_t) 1 << s->first);
	uint64_t *const found = found_in(s, s->part);
	unsigned ends = s->ends;
	int x = s->x;
	for (; x < stop && in.at >= floor; x++)
	LOOP(
		writes(x, in, ends, whole(s->coefficients))
		keeps(x >= entered(x) && x <= stop && IN_ROW(s, in))
		lessens(stop - x)
	)
	{
		const uint64_t known = found[x] & scan;
		if (ends && !known)
			ends--;
		else if (!fine_block(s, &in, &ends, known, x))
			return 415;
	}
	keep_cursor(&s->bits, &in);
	s->ends = ends;
	s->x = x;
	return 0;
}

/* ---- Pixels ---- */

/* Where some rows of samples are in memory, from row y of a component on. These
 * are always ones which exist. */
INLINE uint8_t *
sample_rows(const JpegReader *r, const Component *c, int y, int rows)
{
	const size_t at = c->sample_begin + y * c->sample_stride;
	return r->samples + (at <= r->sample_room - rows * c->sample_stride ? at : 0);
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

/* Transform the current row of MCUs of a component. first: where its samples
 * belong */
static void
inverse_mcus(JpegReader *r, const Component *c, int first)
{
	const int above = r->buffered ? (r->row - r->base) * c->v : 0;
	for (int y = 0; y < c->v && r->row * c->v + y < c->down; y++)
		inverse_row(c, r->scan.coefficients + row_at(r, c, above + y), sample_rows(r, c, first + y * c->size, c->size));
}

/* Component i for row y of the picture, which is in the current row of MCUs */
STEP const uint8_t *
color_samples(JpegReader *r, int i, int y)
{
	const Component *const luma = &r->component[0], *const c = &r->component[i];
	const int doubled = c->h * c->size < luma->h * luma->size, tall = c->v * c->size < luma->v * luma->size;
	const int above = r->row * c->v * c->size, at = (tall ? y >> 1 : y) - above;
	const uint8_t *const near = sample_rows(r, c, at + 1, 1), *far = NULL;
	if (!doubled && !tall)
		return near;
	if (tall) {
		const int next = at + (y & 1 ? 1 : -1), most = c->height - 1 - above;
		far = sample_rows(r, c, (next < most ? next : most) + 1, 1);
	}
	uint8_t *const wide = r->wide + (i - 1) * r->wide_stride;
	enlarge(wide, near, far, c->width, doubled, y & 1, r->sums);
	return wide;
}

/* Turn the samples for row y of the picture into pixels. */
static void
finish_pixels(JpegReader *r, int y, uint8_t *out)
{
	const Component *const luma = &r->component[0];
	const uint8_t *const first = sample_rows(r, luma, y - r->row * luma->v * luma->size + 1, 1), *more[3] = { NULL };
	for (int i = 1; i < r->components; i++)
		more[i - 1] = color_samples(r, i, y);
	if (r->space == YCC || r->space == YCCK)
		color_row(out, first, more[0], more[1], r->out_w);
	else
		interleave_row(out, first, more[0], more[1], r->out_w);
	/* Adobe's programs write how much light remains. */
	if (more[2])
		ink_row(out, more[2], r->out_w, r->space == YCCK || !r->adobe ? 255 : 0, r->adobe ? 0 : 255);
}

/* Turn a row of MCUs into pixels. If colors are interpolated between rows,
 * the last one has to wait for the next MCUs. */
static void
finish_picture(JpegReader *r, Image *img)
{
	for (int i = 0; i < r->components; i++) {
		const Component *const c = &r->component[i];
		uint8_t *const above = sample_rows(r, c, 0, 1);
		if (r->row && r->behind)
			memmove(above, sample_rows(r, c, c->v * c->size, 1), c->sample_stride);
		inverse_mcus(r, c, 1);
		if (!r->row)
			memmove(above, sample_rows(r, c, 1, 1), c->sample_stride);
	}

	const int lines = r->component[0].v * r->component[0].size;
	const int stop = r->row + 1 < r->down ? (r->row + 1) * lines - r->behind : r->out_h;
	int kept = 0;
	while (r->rows < stop) {
		const int y = r->rows++;
		const size_t at = y * r->pixel_stride;
		if (!r->pixels) {
			finish_pixels(r, y, img->frame + (at <= r->frame_size - r->pixel_stride ? at : 0));
			continue;
		}
		finish_pixels(r, y, r->pixels + kept++ * r->pixel_stride);
		if (kept == RING || r->rows == stop) {
			resize_rows(img->filter, r->pixels, r->pixel_stride, kept, img->frame);
			kept = 0;
		}
	}
}

/* Move the rows of samples which are still necessary to the start of the window. */
static void
move_samples(JpegReader *r, Component *c, int from)
{
	const int next = plane_next(c->plane), start = next < from ? next : from;
	uint8_t *const first = sample_rows(r, c, 0, 0);
	const size_t skip = (start - c->kept) * c->sample_stride, bytes = (from - start) * c->sample_stride;
	const size_t room = r->samples + r->sample_room - first;
	if (skip <= room && bytes <= room - skip)
		memmove(first, first + skip, bytes);
	c->kept = start;
}

/* Reduce the samples of a row of MCUs. */
static void
finish_planes(JpegReader *r)
{
	for (int i = 0; i < r->components; i++) {
		Component *const c = &r->component[i];
		const int lines = c->v * c->size, from = r->row * lines, to = from + lines < c->height ? from + lines : c->height;
		if (from + lines > c->kept + c->room)
			move_samples(r, c, from);
		inverse_mcus(r, c, from - c->kept);
		plane_rows(c->plane, sample_rows(r, c, 0, 0), c->sample_stride, c->kept, to);
		if (!i)
			r->rows = to;
	}
}

STEP void
finish_row(JpegReader *r, Image *img)
{
	if (img->planes)
		finish_planes(r);
	else
		finish_picture(r, img);
	r->row++;
}

/* ---- Scans ---- */

STEP void
build_tables(const Scan *s, int progressive)
{
	int done = 0;
	for (int i = 0; i < s->parts; i++) {
		const Part *const p = &s->part[i];
		Tables *const t = &shared[p->slot];
		const int most = 1 << p->slot, values = 16 << p->slot, skipping = 256 << p->slot, scale = p->scale;
		if (!s->first && !s->high && !(done & most)) {
			dc_table(t->dc, &s->codes[p->dc]);
			/* A scan with nothing else has room for a table with values. */
			if (progressive)
				ac_table(t->ac, &s->codes[p->dc], s->low, 0, 0);
			done |= most;
		}
		if (!s->last)
			continue;
		if ((scale || progressive) && !(done & values)) {
			ac_table(t->ac, &s->codes[p->ac], s->low, progressive, s->high);
			done |= values;
		}
		if (scale < 3 && !progressive && !(done & skipping)) {
			skip_table(t->skip, &s->codes[p->ac]);
			done |= skipping;
		}
	}
	shared_by = s->tables;
}

/* Prepare the next row of MCUs. */
static void
start_row(JpegReader *r)
{
	Scan *const s = &r->scan;
	for (int i = 0; i < s->parts; i++) {
		Part *const p = &s->part[i];
		const Component *const c = &r->component[p->component];
		/* The rows of blocks in memory which precede those of these MCUs */
		const int above = r->buffered ? s->y * (s->parts > 1 ? c->v : 1) - r->base * c->v : 0;
		p->row = row_at(r, c, above + p->y);
		/* Only coefficients other than zero are stored. */
		if (!p->x && c->seen == s->number && (c->scale || r->progressive))
			memset(row_of(s, p), 0, c->row_bytes);
	}
}

/* Check that the data ends here, so that a marker is next. */
static int
at_marker(JpegReader *r, const Image *img)
{
	Bits *const b = &r->scan.bits;
	if (!b->over)
		bits_fetch(b, img->src, &r->pos, img->len);
	if (!b->over)
		return b->at >= b->floor ? 415 : JPEG_MORE;
	const int left = bits_left(b);
	return left < 0 || left > 7 ? 415 : 0;
}

/* The place in the file that is n bytes of a scan's data in front of `end`.
 * marker: whether to go in front of a restart marker that is there. */
static size_t
place_before(const uint8_t *data, size_t end, uint32_t n, int marker)
PROMISE(needs(object(data, end)) writes() gives(returned <= end))
{
	size_t pos = end;
	while (n && pos > 1)
	LOOP(writes(n, pos) keeps(pos >= 1 && pos <= end) lessens(pos))
	{
		pos--;
		/* 0xff is data only with a zero behind it. */
		n -= data[pos] == 0xff ? pos + 1 < end && !data[pos + 1] : data[pos - 1] != 0xff;
	}
	return marker && pos > 1 && data[pos - 2] == 0xff && data[pos - 1] ? pos - 2 : pos;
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

/* Get the memory and the tables for the lanes ready. scale: of the largest
 * blocks in the scan. Returns 0 if there is not enough memory. */
static int
lanes_prepare(JpegReader *r, int scale)
{
	const Scan *const s = &r->scan;
	/* Values take more time for all blocks. Without them, small blocks are read
	 * once more, but only at their start. */
	lanes.values = scale < 2 ? 0 : scale == 2 ? 32 : 64;
	lanes.last = last_index[scale];
	lanes.parts = s->parts;
	lane_codes = s->codes;
	const size_t found = lanes_size(), room = found + (lanes.values ? 0 : 2 * sizeof(Few)) + SLOT;
	if (r->lane_room < room) {
		free(r->lane_memory);
		r->lane_memory = malloc(room);
		r->lane_room = r->lane_memory ? room : 0;
		lanes_by = 0;
		if (!r->lane_memory)
			return 0;
	}
	lanes_place(r->lane_memory + (-(uintptr_t) r->lane_memory & (SLOT - 1)));
	lane_few = (Few *) ((uint8_t *) lane_lists + found);
	for (int i = 0; i < s->parts; i++) {
		const Part *const p = &s->part[i];
		lanes.dc[i] = p->dc;
		lanes.ac[i] = p->ac;
		lanes.tables[i] = p->slot;
		if (lanes_by == s->tables || (i && p[-1].slot == p->slot))
			continue;
		if (lanes.values)
			wide_steps(steps_of(i, 0), dc_of(i), ac_of(i));
		else
			narrow_steps(steps_of(i, 0), dc_of(i), ac_of(i));
		if (scale == 1)
			few_table(&lane_few[p->slot & 1], dc_of(i), ac_of(i), lane_lists);
	}
	lanes_by = s->tables;
	lanes_ready();
	return 1;
}

/* Store the next n MCUs of a row. from: where their numbers are in the lists */
INLINE void
mcus_to_row(Scan *s, uint32_t from, int n)
{
	int16_t changes[GROUP * MCU_BLOCKS + 7];
	for (int i = 0; i < s->parts; i++) {
		const Part *const p = &s->part[i];
		int16_t *const out = block_in(row_of(s, p), p->scale, s->x * p->step + p->x);
		if (p->scale && lanes.values)
			slots_to_row(from + i, i, n, p->scale, out, p->step);
		else if (p->scale)
			read_few(from + i, n, &lane_few[p->slot & 1], dc_of(i), ac_of(i), (uint64_t *) out, p->step);
	}
	lanes_changes(from, n * s->parts, changes);
	uint32_t sums[4];
	memcpy(sums, s->last_dc, sizeof(sums));
	store_firsts(s, sums, changes, s->x, n);
	memcpy(s->last_dc, sums, sizeof(sums));
}

/* Go on in the usual way behind the MCUs that the lanes have found. place: the
 * bit of their data where they end. marker: whether a restart marker which is
 * there was not read yet. */
static void
lanes_end(JpegReader *r, const Image *img, uint32_t place, int marker)
{
	Bits *const b = &r->scan.bits;
	r->pos = place_before(img->src, lanes.pos - lanes.over, lanes.filled - (place >> 3), marker && !(place & 7));
	bits_start(b);
	bits_fetch(b, img->src, &r->pos, img->len);
	/* Only a part of the first byte is left. There may be no other one yet. */
	if (place & 7) {
		b->bits = (uint64_t) b->bytes[b->at + 7] << 56 << (place & 7);
		b->count = 8 - (place & 7);
		b->at--;
	}
}

/* Read many rows at several places at once, see jpeg-lanes.h. The usual way goes
 * on where this stops: near the end of the input, and at everything that is
 * wrong. */
static void
lane_rows(JpegReader *r, Image *img, int end)
{
	Scan *const s = &r->scan;
	Bits *const b = &s->bits;
	const int left = bits_left(b), bytes = (left + 7) >> 3;
	if (img->careful || left < 0 || b->over || img->len - r->pos < (size_t) lane_limits.bytes || (s->interval && s->interval * s->parts < lane_limits.interval))
		return;
	int scale = 0;
	for (int i = 0; i < s->parts; i++)
		scale = larger(scale, s->part[i].scale);
	if (!lanes_prepare(r, scale)) {
		s->lanes = 0;
		return;
	}
	lanes_start(place_before(img->src, r->pos, bytes, 0), bytes * 8 - left, s->interval, s->restarts, img->len,
		(s->across * (s->down - s->y) - s->x) * s->parts);
	/* Whether there is nothing between the last restart marker and `place` */
	int behind = s->interval && s->left == s->interval, at = 0;
	uint32_t place = bytes * 8 - left;
	while (s->y < end) {
		if (at == lanes.spans) {
			/* Data like noise takes longer this way. */
			s->lanes = s->lane_loss < lane_limits.loss;
			const int all = s->lanes ? lanes_next(img->src, img->len) : 0;
			if (!all) {
				place = lanes.start;
				break;
			}
			at = 0;
			place = bit_of(*number_at(lanes.span[0].list));
			s->lane_loss = larger(0, s->lane_loss + lanes_loss(scale, all * s->parts, lanes.start - place));
		}
		Span *const span = &lanes.span[at];
		if (s->interval) {
			if (span->restart != !s->left)
				break;
			if (span->restart) {
				s->left = s->interval;
				s->restarts++;
				memset(s->last_dc, 0, sizeof(s->last_dc));
				span->restart = 0;
				behind = 1;
			}
		}
		if (!s->x)
			start_row(r);
		int n = span->left < GROUP ? span->left : GROUP;
		if (n > s->across - s->x)
			n = s->across - s->x;
		if (s->interval && n > s->left)
			n = s->left;
		if (n < 1 || span->list > lanes.room - n * s->parts - 16)
			break;
		mcus_to_row(s, span->list, n);
		span->list += n * s->parts;
		place = bit_of(*number_at(span->list));
		behind = 0;
		s->left -= n;
		s->x += n;
		if (s->x == s->across) {
			s->x = 0;
			s->y++;
			finish_row(r, img);
		}
		if (!(span->left -= n))
			at++;
	}
	lanes_end(r, img, place, s->interval && !behind);
}

/* Read a scan up to a row of its MCUs. */
static int
read_scan(JpegReader *r, Image *img, int end)
{
	Scan *const s = &r->scan;
	Bits *const b = &s->bits;
	int status;
	/* All rows can already be there when more of the input arrives. */
	if (s->lanes && s->y < end)
		lane_rows(r, img, end);
	if (shared_by != s->tables)
		build_tables(s, r->progressive);
	while (s->y < end) {
		if (s->interval && !s->left) {
			if ((status = at_marker(r, img)))
				return status;
			if (img->src[r->pos] != 0xd0 + (s->restarts++ & 7))
				return 415;
			r->pos++;
			bits_start(b);
			s->left = s->interval;
			s->ends = 0;
			memset(s->last_dc, 0, sizeof(s->last_dc));
		}
		if (!s->x)
			start_row(r);
		const int x = s->x, row_left = s->across - x;
		const int stop = x + (s->interval && s->left < row_left ? s->left : row_left);
		status = s->averages ? average_row(s, stop) : !r->progressive ? sequential_row(s, stop) :
			s->first ? s->high ? fine_row(s, stop) : rough_row(s, stop) :
			s->high ? first_bit_row(s, stop) : s->mixed ? mixed_first_row(s, stop) : first_row(s, stop);
		if (status)
			return status;
		s->left -= s->x - x;
		if (s->x == s->across) {
			s->x = 0;
			s->y++;
			if (!r->buffered)
				finish_row(r, img);
		}
		else if (s->x < stop) {
			if (b->over)
				return 415;
			bits_fetch(b, img->src, &r->pos, img->len);
			if (b->at < b->floor)
				return JPEG_MORE;
		}
	}
	if (end < s->down)
		return 0;
	if ((status = at_marker(r, img)))
		return status;
	/* A marker for a restart isn't the end. */
	return s->ends || (img->src[r->pos--] & 0xf8) == 0xd0 ? 415 : 0;
}

/* The last blocks can be behind the picture and in no scan. */
static void
clear_last(const JpegReader *r)
{
	for (int i = 0; i < r->components; i++) {
		const Component *const c = &r->component[i];
		for (int y = 0; y < c->v; y++)
			memset(r->scan.coefficients + row_at(r, c, (r->down - 1 - r->base) * c->v + y), 0, c->row_bytes);
	}
}

/* Keep the current scan, which was just started, for later. */
static int
keep_scan(JpegReader *r)
{
	if (!r->kept && !(r->kept = malloc(r->most_kept * sizeof(*r->kept))))
		return 413;
	if (r->keeping == r->most_kept)
		return 415;
	KeptScan *const k = &r->kept[r->keeping++];
	k->scan = r->scan;
	memcpy(k->codes, r->codes, sizeof(k->codes));
	k->pos = r->pos;
	return 0;
}

/* Read all scans that were kept, and turn their rows into pixels. */
static int
read_bands(JpegReader *r, Image *img)
{
	uint8_t *const coefficients = r->scan.coefficients;
	while (r->base < r->down) {
		const int stop = r->base + r->band < r->down ? r->base + r->band : r->down;
		if (stop == r->down)
			clear_last(r);
		for (int i = 0; i < r->keeping; i++) {
			KeptScan *const k = &r->kept[i];
			Scan *const s = &r->scan;
			*s = k->scan;
			s->bits.bytes = k->bytes;
			s->codes = k->codes;
			s->coefficients = coefficients;
			r->pos = k->pos;
			const int rows = stop * (s->parts > 1 ? 1 : r->component[s->part->component].v);
			const int status = read_scan(r, img, stop < r->down && rows < s->down ? rows : s->down);
			if (status)
				return status == JPEG_MORE ? 415 : status;
			k->scan = *s;
			k->pos = r->pos;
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
		Codes *const c = &r->codes[(*p >> 4) * AC + (*p & 3)];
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
		if (PLACES_OF(c->scale)[FOLLOWING(i)])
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
	r->most_kept = n;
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
		c->row_bytes = ROW_BYTES(c->stride, c->scale) + (r->progressive ? c->stride * sizeof(uint64_t) : 0);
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
		r->wide_stride = 2 * r->out_w + 2 * SLACK;
		r->wide = malloc((r->components - 1) * r->wide_stride);
		r->sums = malloc(r->wide_stride * sizeof(*r->sums));
		if (!r->wide || !r->sums)
			return 413;
	}
	const int status = prepare(img, r->out_w, r->out_h, orientation, 0);
	if (status)
		return status;
	for (int i = 0; i < r->components; i++)
		r->component[i].room = r->component[i].v * r->component[i].size;
	r->pixel_stride = 4 * r->out_w;
	r->frame_size = r->out_h * r->pixel_stride;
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
	for (int i = 0; i < r->components; i++)
		row += r->component[i].v * r->component[i].row_bytes;
	r->band = r->buffered ? r->down : 1;
	if (r->buffered && r->down * row > r->memory) {
		if (!whole)
			return 415;
		r->band = row < r->memory ? r->memory / row : 1;
	}
	if ((status = planes ? start_planes(r, img, orientation) : start_pixels(r, img, orientation)))
		return status;
	Scan *const s = &r->scan;
	s->room = r->sample_room = 0;
	for (int i = 0; i < r->components; i++) {
		Component *const c = &r->component[i];
		c->begin = s->room;
		s->room += r->band * c->v * c->row_bytes;
		c->sample_begin = r->sample_room;
		c->sample_stride = c->stride * c->size + SLACK;
		r->sample_room += (c->room + 1) * c->sample_stride;
	}
	s->coefficients = malloc(s->room);
	r->samples = malloc(r->sample_room);
	if (!s->coefficients || !r->samples)
		return 413;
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
	Scan *const s = &r->scan;
	const uint8_t *const rest = p + 1 + 2 * count;
	s->first = rest[0];
	s->last = rest[1];
	s->high = rest[2] >> 4;
	s->low = rest[2] & 15;
	if (!r->progressive) {
		if (s->first || s->last != 63 || s->high || s->low)
			return 415;
	}
	else if (s->first ? count > 1 || s->last < s->first || s->last > 63 : s->last)
		return 415;
	if (s->low > 13 || (s->high && s->high != s->low + 1))
		return 415;

	if (!r->started) {
		r->buffered = r->progressive || count < r->components;
		r->most_kept = r->components;
		const int status = start(r, img, whole);
		if (status)
			return status;
		r->started = 1;
	}
	else if (!r->buffered)
		return 415;

	s->number = ++r->scans;
	s->parts = 0;
	for (int i = 0; i < count; i++) {
		int k = 0;
		while (k < r->components && r->component[k].id != p[1 + 2 * i])
			k++;
		if (k == r->components)
			return 415;
		Component *const c = &r->component[k];
		const int dc = p[2 + 2 * i] >> 4, ac = p[2 + 2 * i] & 15;
		/* The same one twice, or again in a sequential file */
		if (c->seen == s->number || (c->seen && !r->progressive) || dc > 3 || ac > 3)
			return 415;
		if ((!s->first && !s->high && !r->codes[dc].known) || (s->last && !r->codes[AC + ac].known))
			return 415;
		if (s->first && c->precision[0] < 0)
			return 415;
		for (int j = s->first; j <= s->last; j++) {
			if (s->high != (c->precision[j] < 0 ? 0 : c->precision[j]) || (!s->high && c->precision[j] >= 0))
				return 415;
			c->precision[j] = s->low;
		}
		if (!c->seen) {
			if (!(r->quant_known >> c->table & 1))
				return 415;
			for (int j = 0; j < 64; j++)
				c->quant[place(j) & 63] = r->quant[c->table][j];
			c->seen = s->number;
		}
		s->last_dc[k] = 0;
		/* Use the same tables as another component with the same codes. */
		int slot = 0;
		while (p[2 + 2 * slot] != p[2 + 2 * i])
			slot++;
		const int h = count > 1 ? c->h : 1, v = count > 1 ? c->v : 1;
		if (s->parts + h * v > MOST_PARTS)
			return 415;
		for (int y = 0; y < v; y++)
			for (int x = 0; x < h; x++)
				s->part[s->parts++] = (Part) { .component = k, .scale = c->scale, .step = h, .x = x, .y = y, .blocks = (v - y) * h - x,
					.dc = dc, .ac = AC + ac, .slot = slot, .stride = c->stride, .row_bytes = c->row_bytes };
	}
	if (r->scans == 1 && r->progressive && whole)
		plan_scans(r, img->src, r->pos, img->len);
	/* first_row() knows only one more table for up to five other blocks. */
	const int others = s->part->blocks;
	s->mixed = others < s->parts && s->parts - others > 5;
	for (int i = others; i < s->parts; i++)
		s->mixed |= s->part[i].slot != s->part[others].slot;
	const Component *const c = &r->component[s->part->component];
	s->averages = !r->progressive && !c->scale && !r->component[r->components - 1].scale &&
		count == r->components && (count == 1 ||
		(s->part[s->parts - 3].component == s->part->component && s->part[s->parts - 2].slot == 1 && s->part[s->parts - 1].slot == 1));
	s->across = count > 1 ? r->across : c->across;
	s->down = count > 1 ? r->down : c->down;
	/* Lanes need large tables. They are no help if the blocks are so short that
	 * it's easy to predict where they end. */
	const int blocks = s->across * s->down * s->parts;
	s->lanes = !r->progressive && count == r->components && blocks >= lane_limits.blocks && (!whole || 2 * (img->len - r->pos) >= lane_limits.short_blocks * (size_t) blocks);
	for (int i = 0; i < s->parts; i++)
		s->lanes &= s->part[i].slot < 2;
	s->lane_loss = 0;
	s->x = s->y = s->restarts = s->ends = 0;
	s->left = s->interval = r->interval;
	s->codes = r->codes;
	s->tables = ++table_sets;
	s->bits.bytes = r->input;
	bits_start(&s->bits);
	r->skipping = s->first && (!c->scale || (s->high == 1 && !last_bits_matter(r, c)) ||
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
			if (later && !r->skipping && (status = r->scans > MOST_SCANS ? 415 : keep_scan(r)))
				return status;
			if (later || r->skipping) {
				const size_t end = r->scans <= MOST_SCANS ? r->ends_at[r->scans - 1] : 0;
				r->pos = end ? end : skip_scan(img->src, r->pos, img->len);
				status = r->pos + 1 >= img->len ? JPEG_MORE : 0;
			}
			else
				status = read_scan(r, img, r->scan.down);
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
