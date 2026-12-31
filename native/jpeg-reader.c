#include "jpeg-bits.h"
#include "jpeg-coefficients.h"
#include "jpeg-scans.h"
#include "jpeg-pixels.h"

/* All readers share the tables, which are large but quick to build. */
static Tables shared[4];
/* The codes of each scan have a number: the last one, and those that these tables were made for */
static struct { unsigned last, shared; } numbers;
/* Two more tables for the lanes. They are only there without values, in the
 * memory for slots. */
static Few *lane_few;
/* The bits that are set in a byte */
static uint8_t bit_list[256][8];
#ifdef CBMC
#include "proofs/memory/jpeg-zeros.h"
#endif

/* In promises: what changes with the tables and what they are used for. All of these, for the header */
#define TABLES_WRITTEN numbers.shared, whole(shared), whole(short_skips), whole(scan_steps), SAID_VARIABLES, TABLES_SAID
#define TABLE_CHANGES TABLES_WRITTEN, said_checked, said_walk
#define SCAN_TABLES LANE_STATICS, pointer(lane_few), TABLE_CHANGES, numbers, whole(bit_list)
#define JPEG_TABLES SCAN_TABLES, TABLES_SAY
#define JPEG_STEPS(r) gives(returned || FILE_SAID(r))
#if defined(CBMC) || defined(JPEG_SAYS)
#include "proofs/memory/jpeg-squares.h"
#include "proofs/memory/jpeg-tables.h"
#define SAID_VARIABLES said
/* The same for the rows of a scan */
#define SAID_IN_ROWS said, said_walk
/* What the program in scan-tables.h knows about shared[]: the first part with each slot, or -1, and its codes; which
 * tables are there. */
static struct said_table { int part, dc, ac; } said_table[4];
static int said_there[4];
/* Whether the codes of the scan are known to be those that its header says. Scans that were kept for later don't prove that. */
static int said_checked;
/* The tables that are filled now, their codes, which of them are there, and whether the scan has all coefficients */
static struct { const Tables *t; const Codes *dc, *ac; int had, usual; } said_fill;
#ifdef CLOSED_TABLES
static _Bool shared_say[4], shared_codes_say[4], fill_codes_say, dc_says, ac_says, skip_says;
#define FILL_SAYS fill_codes_say, dc_says, ac_says, skip_says
#endif
#define TABLES_SAID whole(said_table), whole(said_there), said_fill ALSO(whole(shared_say)) ALSO(whole(shared_codes_say)) ALSO(FILL_SAYS)
#else
#define SAYS_BLOCK_BEGINS(bytes, clear) ((void) 0)
#define SAYS_BLOCK_ENDS(s) ((void) 0)
#define SAYS_NO_WALK() ((void) 0)
#define SAYS_BROKEN(s, holds) ((void) 0)
#define SAYS_LOST(s) ((void) 0)
#define SAYS_ROW(s) ((void) 0)
#define SAYS_ROW_END(s) ((void) 0)
#define SAYS_REGISTER(s) ((void) 0)
#define SAYS_RESTART(s, img) ((void) 0)
#define jpeg_says_tables() ((void) 0)
#define jpeg_says_table(data, n) ((void) 0)
#define jpeg_says_frame() ((void) 0)
#define jpeg_says_component(component, table, first, last, high, low) ((void) 0)
#define jpeg_says_file() ((void) 0)
#define jpeg_says_again(...) ((void) 0)
#define jpeg_says_shared(r) ((void) 0)
#define jpeg_says_refused(component, table, level) ((void) 0)
#define jpeg_says_again_codes(r) ((void) 0)
#define jpeg_says_segment_codes() ((void) 0)
#define jpeg_says_codes_read(data, at, n, size) ((void) 0)
#define jpeg_says_typical(data) ((void) 0)
#define jpeg_says_reads(data, n) ((void) 0)
#define jpeg_says_table_read(data, n) ((void) 0)
#define jpeg_says_bad_codes(data) ((void) 0)
#define jpeg_says_typical_read(data, n, size) ((void) (size))
#define jpeg_says_large(i) ((void) 0)
#define SAYS_NOTHING() ((void) 0)
#define SAYS_REFILL(bytes, in) ((void) 0)
#define SAYS_DC(bytes, table, codes, before_it) ((void) 0)
#define SAYS_AC(bytes, table, codes) ((void) 0)
#define SAYS_SKIP(bytes, table, codes) ((void) 0)
#define SAYS_SINGLE(bytes, codes) ((void) 0)
#define SAYS_CODE(codes) ((void) 0)
#define SAYS_STEP(bytes) ((void) 0)
#endif
#define KNOWS_JPEG_READER
/* The promises of the reader already use the order defined below. */
only_proof(static const uint8_t zigzag[64];)
#include "jpeg-reader.h"
#include <stdlib.h>
#include "geometry.h"
#include "jpeg-wide.h"
#include "vp8/encoder.h"

enum {
	/* Kernels read and write this much behind a row. */
	SLACK = 32,
	MOST_STRIDE = 1 << 14,         /* blocks in a row */
	MOST_COEFFICIENTS = 4 << 20,   /* bytes in memory */
	/* If there are more than MOST_SCANS, this is enough for MOST_RARE_PIXELS, whatever
	 * the sampling factors are. */
	FOR_MANY_SCANS = 22400000,
};

/* The bytes of the coefficients in a row of blocks */
#define ROW_BYTES(stride, scale) ((size_t) (stride) << (2 * (scale) + 1))

/* n * step without a multiplication, which would be hard for the solver */
#define TIMES(n, step) (((n) << ((step) > 1)) + ((step) < 3 ? 0 : (step) == 3 ? (n) : 2 * (n)))

/* What is always true about a scan: each block of its MCUs is in the current row
 * of a component, which is in the memory for coefficients. scan_fits() also looks
 * at this. The conditions are joined with &, because all of them are always
 * true. */
#define PART(p, most_step, across, room, sets) ( \
	((p).component < 4) & ((p).scale < 4) & ((p).step >= 1) & ((p).step <= (most_step)) & ((p).x < (p).step) & \
	((p).dc < AC) & ((p).ac >= AC) & ((p).ac < MOST_CODES) & ((p).slot < 4) & \
	((p).stride >= 1) & ((p).stride <= MOST_STRIDE) & (TIMES((uint32_t) (across), (p).step) <= (uint32_t) (p).stride) & \
	(ROW_BYTES((p).stride, (p).scale & 3) + (size_t) !!(sets) * 8 * (size_t) (p).stride <= (p).row_bytes) & \
	((p).row_bytes <= (room)) & ((p).row <= (room) - (p).row_bytes))
#define PART_FITS(s, k) (((k) >= (s)->parts) | \
	(PART((s)->part[k], (s)->coding ? 4 : 2, (s)->across, (s)->room, (s)->first) & ((s)->part[k].blocks >= 1) & ((s)->part[k].blocks + (k) <= (s)->parts)))
#define SCAN_FITS(s) (((s)->coding >= USUAL_CODES) & ((s)->coding <= LOSSLESS_CODES) & ((s)->parts >= 1) & ((s)->parts <= MOST_PARTS) & ((s)->across >= 1) & ((s)->across <= MOST_STRIDE) & \
	((s)->first >= 0) & ((s)->first <= 63) & ((s)->last >= 0) & ((s)->last <= 63) & ((s)->low >= 0) & ((s)->low <= 13))
#define PARTS_FIT(s, clause) clause(PART_FITS(s, 0)) clause(PART_FITS(s, 1)) clause(PART_FITS(s, 2)) clause(PART_FITS(s, 3)) clause(PART_FITS(s, 4)) \
	clause(PART_FITS(s, 5)) clause(PART_FITS(s, 6)) clause(PART_FITS(s, 7)) clause(PART_FITS(s, 8)) clause(PART_FITS(s, 9))
#define SCAN(s) needs(object(s, sizeof(*(s)))) needs(SCAN_FITS(s)) PARTS_FIT(s, needs)
/* The memory that it uses */
#define SCAN_INPUT(s) needs(object((s)->bits.bytes, INPUT_ROOM) && object((s)->codes, MOST_CODES * sizeof(Codes)))
#define SCAN_OUTPUT(s) needs(object((s)->coefficients, (s)->room))
/* The sums of the first coefficients are apart from it while a row is read. */
#define SUMS (4 * sizeof(uint32_t))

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

#ifdef CBMC
/* The order of the coefficients is the one of T.81, see jpeg-waves.h, and this is about each of them. */
void
jpeg_order(int wave)
PROMISE(needs(wave >= 0 && wave < 64) writes())
{
	__CPROVER_assert(zigzag[jpeg_waves[wave]] == wave, "each wave has its place in the file");
	__CPROVER_assert(2 * place(jpeg_waves[wave]) == WAVE_AT(8, wave), "columns follow each other in memory");
}

/* The places in blocks of all sizes, too */
static void
says_place(const uint8_t *to, int scale)
PROMISE(
	needs(scale >= 0 && scale <= 3 && within(PLACES_OF(scale), to, PLACES_OF(scale)))
	writes()
	gives(!THE_WAVE || ANY_PLACE(to) == WAVE_AT(1 << scale, any_wave))
)
{
	(void) to;
	(void) scale;
}

/* Behind bits_start(), the reader is at the first bit that it gets, and has none before that. That's what
 * SAME_BITS() says, which each block needs. */
void
jpeg_first_bit(Bits *b)
PROMISE(needs(object(b, sizeof(*b)) && object(b->bytes, INPUT_ROOM)) writes(b->bits, b->count, b->at, b->floor, b->end, b->over, SAID_VARIABLES))
{
	bits_start(b);
	const Cursor in = cursor_of(b);
	says_square_at(b->bytes, 8 * (b->end - 8));
	__CPROVER_assert(SAID_INSIDE(b->bytes) && SAME_PLACE(b->bytes, &in), "the next bit is the first one that is fetched");
	__CPROVER_assert(SAME_FIRST_BITS(&in) && SAME_LAST_BITS(&in), "no other bits are left");
}
#define SAYS_PLACE(to, scale) says_place(to, scale)
#else
#define SAYS_PLACE(to, scale) ((void) 0)
#endif

/* ---- Blocks ---- */

/* Whether there is no room for all coefficients */
INLINE int
reads_bands(const JpegReader *r)
{
	return r->buffered && r->band < r->down;
}

/* Where row y of the blocks of a component is in the memory for coefficients,
 * which has so many bytes. That is always one which exists. */
INLINE size_t
row_at(size_t room, size_t begin, size_t row_bytes, size_t y)
{
	const size_t at = begin + y * row_bytes;
	return at <= room - row_bytes ? at : 0;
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

/* The addresses of the tables. If the number of a table isn't constant, a lookup
 * is faster with an address from here: V8 can't take that apart, and add up its
 * parts again each time. */
static const struct { const uint16_t *dc, *skip; const uint32_t *ac; } table_of[4] = {
	{ shared[0].dc, shared[0].skip, shared[0].ac }, { shared[1].dc, shared[1].skip, shared[1].ac },
	{ shared[2].dc, shared[2].skip, shared[2].ac }, { shared[3].dc, shared[3].skip, shared[3].ac },
};

/* One part of all MCUs in a row: where its blocks are, and how to read them.
 * Many blocks have only a few codes, so all of this is ready before the loop over
 * them. With 32 bytes, an index of a list is only a shift. */
typedef struct {
	const uint16_t *dc, *skip;     /* see Tables */
	const uint32_t *ac;
	const uint8_t *to;             /* see places */
	uint8_t unused;                /* coefficients at the end which don't matter */
	uint8_t component, scale;
	uint8_t dc_codes, ac_codes;    /* see Part */
	uint32_t at;                   /* the first block in the memory for coefficients */
	int shift;                     /* the next one is 1 << shift bytes behind it */
} Blocks;
_Static_assert(sizeof(Blocks) == 4 * sizeof(void *) + 16, "it takes longer to find one in a list");

/* In promises: what is always true about it */
#define IN_TABLES(p, kind) within(&shared[0].kind[0], p, &shared[3].kind[0])
#define BLOCKS_FIT(s, b) ((b)->scale <= 3 && (b)->unused <= 63 && (b)->component < 4 && (b)->dc_codes < MOST_CODES && (b)->ac_codes < MOST_CODES && \
	(b)->shift >= 0 && (b)->shift <= 8 && (b)->at <= (s)->room && \
	BLOCK_BYTES((b)->scale) + ((uint32_t) ((s)->across - 1) << (b)->shift) <= (s)->room - (b)->at)
#define BLOCKS(s, b) (BLOCKS_FIT(s, b) && within(PLACES_OF((b)->scale), (b)->to, PLACES_OF((b)->scale)) && \
	IN_TABLES((b)->dc, dc) && IN_TABLES((b)->skip, skip) && IN_TABLES((b)->ac, ac))

/* These are the blocks of part k. */
#define BLOCKS_OF(s, k, b) ((b)->dc == shared[(s)->part[k].slot].dc && (b)->skip == shared[(s)->part[k].slot].skip && (b)->ac == shared[(s)->part[k].slot].ac && \
	(b)->at == (s)->part[k].row + ((s)->part[k].x << (2 * (s)->part[k].scale + 1)) && (b)->shift == 2 * (s)->part[k].scale + (s)->part[k].step && \
	(b)->scale == (s)->part[k].scale && (b)->unused == FOLLOWING(last_index[(b)->scale]) && (b)->component == (s)->part[k].component && \
	(b)->dc_codes == (s)->part[k].dc && (b)->ac_codes == (s)->part[k].ac)

/* for part k of a scan */
INLINE void
blocks_in(const Scan *s, int k, Blocks *b)
PROMISE(
	needs(object(s, sizeof(*s)) && SCAN_FITS(s) && !s->coding && k >= 0 && k < s->parts) needs(PART_FITS(s, k))
	needs(object(b, sizeof(*b)))
	writes(bytes(b, sizeof(*b)))
	gives(BLOCKS(s, b))
	gives(BLOCKS_OF(s, k, b))
)
{
	const Part *const p = &s->part[k];
	*b = (Blocks) {
		.dc = table_of[p->slot].dc, .skip = table_of[p->slot].skip, .ac = table_of[p->slot].ac, .to = PLACES_OF(p->scale),
		.at = p->row + (p->x << (2 * p->scale + 1)), .shift = 2 * p->scale + p->step,
		.scale = p->scale, .unused = FOLLOWING(last_index[p->scale]), .component = p->component, .dc_codes = p->dc, .ac_codes = p->ac,
	};
}

/* In promises: the block in MCU x */
#define SQUARE_OF(s, b, x) ((int16_t *) ((s)->coefficients + (b)->at + ((x) << (b)->shift)))

INLINE int16_t *
scan_block(const Scan *s, const Blocks *b, int x)
PROMISE(
	needs(object(s, sizeof(*s)) && s->across >= 1 && s->across <= MOST_STRIDE && x >= 0 && x < s->across) SCAN_OUTPUT(s)
	needs(object(b, sizeof(*b)) && BLOCKS_FIT(s, b))
	writes()
	gives(within(s->coefficients, (uint8_t *) returned, s->coefficients + (s->room - BLOCK_BYTES(b->scale))))
	gives(returned == SQUARE_OF(s, b, x))
)
{
	return (int16_t *) (s->coefficients + b->at + (x << b->shift));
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

/* In promises about blocks: how far a reader may have come since a loop began,
 * after so many lookups. Each of them passes at least one coefficient. */
#define LOOKED(input, in, lookups) (within_loop(input, (in)->at, entered((in)->at)) && \
	POSITION(input, (in)->at, (in)->count) >= POSITION(input, entered((in)->at), entered((in)->count)) - MOST_DROPPED * (lookups))
#define PASSED_SINCE(left) (entered(left) - ((left) > 0 ? (left) : 0))
/* and in a function */
#define LOOKS(input, in, lookups) \
	needs(object(in, sizeof(*(in))) && within((input) + (lookups) * MOST_DROPPED / 8 + 8, (in)->at, (input) + INPUT_TOP)) \
	writes(*(in)) \
	gives(within(input, (in)->at, before((in)->at))) \
	gives(POSITION(input, (in)->at, (in)->count) >= POSITION(input, before((in)->at), before((in)->count)) - (lookups) * MOST_DROPPED)
/* What it needs to know about a block */
#define FOR_BLOCK(b) \
	needs(object(b, sizeof(*(b))) && (b)->scale <= 3 && (b)->unused <= 63 && within(PLACES_OF((b)->scale), (b)->to, PLACES_OF((b)->scale))) \
	needs(object((b)->ac, sizeof(*(b)->ac) << AC_BITS))

/* The next functions are refill() and look-ups for sequential scans. Their promises
 * compare them with the program for a square. */

/* Proof: values; tables */
INLINE void
refill_next(const uint8_t *input, Cursor *in)
PROMISE(
	needs(object(input, INPUT_ROOM) && object(in, sizeof(*in)) && within(input + 7, in->at, input + INPUT_TOP))
	needs(SAID_STATUS && said.status != SQUARE_COMPLETE) EACH_SAME(needs, input, in)
	writes(*in)
	gives(within(input, in->at, before(in->at)) && in->count == (before(in->count) | REFILLED))
	gives(POSITION(input, in->at, in->count) == POSITION(input, before(in->at), before(in->count)))
	gives(KNOWN(in->bits == said.window))
)
{
	(void) input;
	SAYS_REFILL(input, in);
	refill(in);
}

/* go_to(), for the place where the program is. Proof: values; known-bytes; tables */
INLINE void
go_back(const uint8_t *input, Cursor *in, int position)
PROMISE(
	needs(object(input, INPUT_ROOM) && object(in, sizeof(*in)) && position >= REFILLED && position <= 8 * INPUT_TOP + 63)
	needs(SAID_STATUS && KNOWN(SAID_INSIDE(input) && said.at == position))
	writes(*in)
	gives(within(input, in->at, input + INPUT_TOP) && in->count >= REFILLED && in->count < 64 && POSITION(input, in->at, in->count) == position)
	gives(KNOWN(in->bits == said.window))
)
{
	go_to(input, in, position);
}

/* The entry in the AC table. Proof: values */
INLINE uint32_t
look_ac(const uint8_t *input, const Cursor *in, const uint32_t *table, const Codes *c)
PROMISE(
	needs(object(input, INPUT_ROOM) && object(table, sizeof(*table) << AC_BITS) && object(c, sizeof(*c)))
	needs(object(in, sizeof(*in)) && within(input, in->at, input + INPUT_TOP))
	SAID_NEXT(needs, input, in, AC_BITS) needs(KNOWN(CODES_READY(c) && AC_RIGHT(table, c, 0, 0, 0)))
	writes(SAID_STEPS)
	gives(WRONG_STAYS(before))
	gives(SAID_STATUS && KNOWN((returned & 63) <= AC_BITS && (any_level < said.k || !said.level)))
	gives(KNOWN(returned & 63 ? SAID_COUNTS(returned) && SAID_PUTS(returned) : SAID_SAME && STEP_OF(returned) == STEP_SLOW && HINT_RIGHT(c, said.window, returned)))
	SAME_AFTER(gives, 1, input, in, returned)
)
{
	(void) input;
	(void) c;
	SAYS_AC(input, table, c);
	return look32(table, AC_BITS, in);
}

/* The entry in the table without values. Proof: values */
INLINE unsigned
look_skip(const uint8_t *input, const Cursor *in, const uint16_t *table, const Codes *c)
PROMISE(
	needs(object(input, INPUT_ROOM) && object(table, sizeof(*table) << SKIP_BITS) && object(c, sizeof(*c)))
	needs(object(in, sizeof(*in)) && within(input, in->at, input + INPUT_TOP))
	SAID_NEXT(needs, input, in, SKIP_BITS + MOST_AC) needs(KNOWN(CODES_READY(c) && SKIP_RIGHT(table, c)))
	writes(SAID_SKIPS)
	gives(WRONG_STAYS(before))
	gives(returned < 1 << 16 && SAID_STATUS && KNOWN(returned < 1 << 14 && (returned & 63) <= SKIP_BITS + MOST_AC && SAID_LEFT(returned) != STEP_SLOW))
	gives(KNOWN(SAID_FITS(returned) ? SAID_REACHES(returned) : SAID_SAME))
	gives(SAID_LEVEL_STAYS && KNOWN(any_level < said.k || !said.level))
	SAME_AFTER(gives, SAID_FITS(returned), input, in, returned)
)
{
	(void) input;
	(void) c;
	SAYS_SKIP(input, table, c);
	return look16(table, SKIP_BITS, in);
}

/* The same for one code of any length, after a refill. Proof: values */
INLINE unsigned
look_single(const uint8_t *input, const Cursor *in, const Codes *c)
PROMISE(
	needs(object(input, INPUT_ROOM) && object(c, sizeof(*c)))
	needs(object(in, sizeof(*in)) && within(input, in->at, input + INPUT_TOP))
	SAID_NEXT(needs, input, in, REFILLED) needs(KNOWN(in->bits == said.window && CODES_READY(c)))
	writes(SAID_STEPS)
	gives(WRONG_STAYS(before))
	gives(returned < 1 << 16 && SAID_STATUS && KNOWN((returned & 63) <= MOST_CODE + MOST_AC && SAID_FITS(returned) && SAID_LEFT(returned) != STEP_SLOW && SAID_REACHES(returned)))
	gives(SAID_LEVEL_STAYS && KNOWN(any_level < said.k || !said.level))
	SAME_AFTER(gives, 1, input, in, returned)
)
{
	(void) input;
	SAYS_SINGLE(input, c);
	return single_step(c, in->bits);
}

/* Damaged data can give anything here and below. Even bits that are no code end a
 * block, and nothing is read or written outside of its memory. */

/* Read the first coefficient of the next block, and add it to the sum for this
 * component. Proof: values */
INLINE void
first_coefficient(const uint8_t *input, Cursor *in, const Blocks *b, const Codes *c, uint32_t *sums)
PROMISE(
	needs(object(input, INPUT_ROOM) && object(c, sizeof(*c)))
	LOOKS(input, in, 1)
	needs(object(b, sizeof(*b)) && object(b->dc, sizeof(*b->dc) << DC_BITS) && b->component < 4)
	needs(object(sums, SUMS))
	needs(SAID_STATUS && (said.status == SQUARE_WRONG || (SAID_RUNNING && CODES_READY(c) && DC_RIGHT(b->dc, c) && SAME_BITS(input, in))))
	writes(sums[b->component], SAID_VARIABLES)
	gives(said.placed == before(said.placed))
	gives(WRONG_STAYS(before))
	gives(SAID_STATUS && KNOWN(SAID_RUNNING && said.k == 1 && !said.level))
	gives(KNOWN((in->count & 63) >= REFILLED - DC_BITS - MOST_DC))
	gives(KNOWN(sums[b->component] == (uint32_t) said.first && (uint32_t) said.first == before(sums[b->component]) + said.change))
	EACH_SAME(gives, input, in)
)
{
	refill_next(input, in);
	SAYS_DC(input, b->dc, c, sums[b->component]);
	uint32_t e = look16(b->dc, DC_BITS, in);
	int change = 0;
	if (__builtin_expect(!e, 0)) {
		e = slow_dc(c, in->bits);
		/* The next codes may not fit behind such a long one. */
		change = difference(e, in->bits);
		drop(in, e);
		refill_next(input, in);
		e = 0;
	}
	sums[b->component] += change + difference(e, in->bits);
	drop(in, e);
}

/* The entry for the next code of a sequential scan, if the one in the table drops
 * nothing. If there is no code, it's zero, which leads beyond the block. Proof: values */
INLINE uint32_t
behind_table(const uint8_t *input, const Cursor *in, const Codes *c, uint32_t e)
PROMISE(
	needs(object(input, INPUT_ROOM) && object(c, sizeof(*c)))
	needs(object(in, sizeof(*in)) && within(input, in->at, input + INPUT_TOP))
	SAID_NEXT(needs, input, in, REFILLED) needs(KNOWN(in->bits == said.window && CODES_READY(c) && HINT_RIGHT(c, said.window, e)))
	writes(SAID_STEPS)
	gives(WRONG_STAYS(before))
	gives(SAID_STATUS && KNOWN((returned & 63) <= MOST_CODE + MOST_AC && (any_level < said.k || !said.level)))
	gives(KNOWN(SAID_COUNTS(returned))) gives(KNOWN(SAID_PUTS(returned)))
	SAME_AFTER(gives, 1, input, in, returned)
)
{
	(void) input;
	SAYS_CODE(c);
	SAYS_STEP(input);
	const int n = e >> 16 & 15;
	return n ? symbol_entry(e >> 24, n, in->bits, 0) : slow_code(c, in->bits, 0);
}

/* Pass the last coefficients of a block one by one. If it has all of them, there
 * is no code for its end, so a lookup of several codes goes on in the next block.
 * left: how many there are. Proof: values */
INLINE void
skip_singles(const uint8_t *input, Cursor *in, const Blocks *b, const Codes *c, int left)
PROMISE(
	needs(object(input, INPUT_ROOM) && object(c, sizeof(*c)) && left >= 1 && left <= 63)
	LOOKS(input, in, left)
	FOR_BLOCK(b)
	needs(KNOWN(SAID_RUNNING && CODES_READY(c) && (!b->scale || AC_RIGHT(b->ac, c, 0, 0, 0))))
	SAME_REST(needs, input, in, left)
	writes(SAID_STEPS)
	gives(WRONG_STAYS(before))
	gives(said.status == SQUARE_COMPLETE || said.status == SQUARE_WRONG)
	gives(KNOWN(said.level == before(said.level) || any_level >= before(said.k)))
	EACH_SAME(gives, input, in)
)
{
	while (left > 0)
	LOOP(
		writes(left, *in, SAID_STEPS)
		keeps(WRONG_STAYS(entered))
		keeps(left > -BEYOND && left <= entered(left) && LOOKED(input, in, PASSED_SINCE(left)))
		keeps(KNOWN(said.level == entered(said.level) || any_level >= entered(said.k)))
		SAME_REST(keeps, input, in, left)
		lessens(left + BEYOND)
	)
	{
		refill_next(input, in);
		/* The table with values is only there if some are needed. */
		uint32_t e = b->scale ? look_ac(input, in, b->ac, c) : 0;
		if (!(e & 63))
			e = behind_table(input, in, c, e);
		drop(in, e);
		left += STEP_OF(e);
	}
}

/* Pass the other coefficients of a block, which aren't needed. left: how many
 * there are. Returns how many of them are left for skip_singles().
 * Proof: values; no-tables */
INLINE int
skip_rest(const uint8_t *input, Cursor *in, const uint16_t *skip, const Codes *c, int left)
PROMISE(
	needs(object(input, INPUT_ROOM) && object(c, sizeof(*c)) && object(skip, sizeof(*skip) << SKIP_BITS) && left >= 1 && left <= 63)
	LOOKS(input, in, left)
	needs(KNOWN(SAID_RUNNING && CODES_READY(c) && SKIP_RIGHT(skip, c)))
	SAME_REST(needs, input, in, left)
	writes(SAID_SKIPS)
	gives(WRONG_STAYS(before))
	gives(returned >= 0 && returned <= left)
	gives(KNOWN(said.level == before(said.level) || any_level >= before(said.k)))
	SAME_REST(gives, input, in, returned)
	gives(POSITION(input, in->at, in->count) >= POSITION(input, before(in->at), before(in->count)) - (left - returned) * MOST_DROPPED)
)
{
	for (;;)
	LOOP(
		writes(left, *in, SAID_SKIPS)
		keeps(WRONG_STAYS(entered))
		keeps(left >= 1 && left <= entered(left) && LOOKED(input, in, entered(left) - left))
		keeps(KNOWN(said.level == entered(said.level) || any_level >= entered(said.k)))
		SAME_REST(keeps, input, in, left)
		lessens(left)
	)
	{
		refill_next(input, in);
		uint32_t e = look_skip(input, in, skip, c);
		drop(in, e);
		left -= PASSED(e);
		if (left > 0) {
			e = look_skip(input, in, skip, c);
			drop(in, e);
			left -= PASSED(e);
			if (left > 0)
				continue;
		}
		if (!left || (left < STEP_SLOW && left > STEP_END))
			return 0;
		/* It's a long code, or there are some of the next block. Go back. */
		go_back(input, in, POSITION(input, in->at, in->count + e));
		left += PASSED(e);
		if (e & 63)
			return left;
		e = behind_table(input, in, c, 0);
		drop(in, e);
		left += STEP_OF(e);
		if (left <= 0)
			return 0;
	}
}

/* The coefficients of a block behind the first one. Returns how many are left
 * for skip_rest(). Proof: values */
INLINE int
other_coefficients(const uint8_t *input, Cursor *in, const Blocks *b, const Codes *c, int16_t *block)
PROMISE(
	needs(object(input, INPUT_ROOM) && object(c, sizeof(*c)))
	LOOKS(input, in, 63)
	FOR_BLOCK(b)
	needs(object(block, BLOCK_BYTES(b->scale)))
	needs(KNOWN(SAID_RUNNING && CODES_READY(c) && (b->unused == 63 || AC_RIGHT(b->ac, c, 0, 0, 0))))
	needs(KNOWN((in->count & 63) >= REFILLED - DC_BITS - MOST_DC && SAME_LEVEL(block, b->to)))
	SAME_REST(needs, input, in, 63)
	writes(bytes(block, BLOCK_BYTES(b->scale)), SAID_STEPS)
	gives(WRONG_STAYS(before))
	gives(returned >= 0 && returned <= b->unused)
	gives(KNOWN(SAME_LEVEL(block, b->to)))
	SAME_REST(gives, input, in, returned)
	gives(POSITION(input, in->at, in->count) >= POSITION(input, before(in->at), before(in->count)) - (63 - returned) * MOST_DROPPED)
)
{
	const uint32_t *const table = b->ac;
	const uint8_t *const to = b->to;
	const int unused = b->unused;
	uint32_t e;
	int left = 63;
	while (left > unused)
	LOOP(
		writes(left, e, *in, bytes(block, BLOCK_BYTES(b->scale)), SAID_STEPS)
		keeps(left > -BEYOND && left <= 63 && LOOKED(input, in, PASSED_SINCE(left)))
		keeps(WRONG_STAYS(entered))
		SAME_REST(keeps, input, in, left)
		keeps(KNOWN(SAME_LEVEL(block, to)))
		keeps(KNOWN(left < 63 || (in->count & 63) >= REFILLED - DC_BITS - MOST_DC))
		lessens(left + BEYOND)
	)
	{
		/* Three codes from the table also fit behind a first coefficient. */
		if (left < 63)
			refill_next(input, in);
		e = look_ac(input, in, table, c);
		left = take(in, e, left, block, b->scale, to);
		if (left > unused) {
			e = look_ac(input, in, table, c);
			left = take(in, e, left, block, b->scale, to);
		}
		if (left > unused) {
			e = look_ac(input, in, table, c);
			left = take(in, e, left, block, b->scale, to);
		}
		if (!(e & 63)) {
			left -= STEP_OF(e);
			refill_next(input, in);
			e = behind_table(input, in, c, e);
			left = take(in, e, left, block, b->scale, to);
		}
	}
	return left > 0 ? left : 0;
}

/* In promises about MCUs */
#define BLOCK_INPUT (MOST_LOOKUPS * MOST_DROPPED / 8 + 16)
#define IN_MCU(s, in) \
	SCAN(s) SCAN_INPUT(s) \
	needs(object(in, sizeof(*(in)))) \
	needs(within((s)->bits.bytes + MCU_BYTES - 16, (in)->at, (s)->bits.bytes + INPUT_TOP)) \
	gives(within(before((in)->at) - (MCU_BYTES - 16), (in)->at, before((in)->at)))
/* and about loops over them. All that was read has to be in front of the end,
 * if there is more input. */
#define ROW_INPUT(s, in) within_loop((s)->bits.bytes + ((s)->bits.over ? 0 : (s)->bits.end - 16), (in).at, (s)->bits.bytes + INPUT_TOP)
#define IN_ROW(s, x, stop, in) ((x) >= entered(x) && (x) <= (stop) && ROW_INPUT(s, in) && ((x) > entered(x) || moved((in).at, entered((in).at)) == 0))
#define ROW(s, stop) \
	SCAN(s) SCAN_INPUT(s) SCAN_OUTPUT(s) \
	needs(!(s)->coding && BITS(&(s)->bits)) \
	needs((s)->x >= 0 && (s)->x <= (stop) && (stop) <= (s)->across) \
	gives(BITS(&(s)->bits) && (s)->x >= before((s)->x) && (s)->x <= (stop)) \
	gives((s)->x > before((s)->x) || (s)->x == (stop) || before((s)->bits.at) < (s)->bits.floor)

/* What the program for a square needs to know at its start: the tables are right, and the place
 * for the level is empty. A status that is wrong tells that it doesn't. */
#define KNOWS_SQUARE(s, b, in, x) (SAID_RUNNING && CODES_READY(&(s)->codes[(b)->dc_codes]) && CODES_READY(&(s)->codes[(b)->ac_codes]) && \
	DC_RIGHT((b)->dc, &(s)->codes[(b)->dc_codes]) && ((b)->scale == 3 || SKIP_RIGHT((b)->skip, &(s)->codes[(b)->ac_codes])) && \
	(!(b)->scale || AC_RIGHT((b)->ac, &(s)->codes[(b)->ac_codes], 0, 0, 0)) && (b)->unused == FOLLOWING(last_index[(b)->scale]) && \
	SAME_BITS((s)->bits.bytes, in) && (!said.placed || !ANY_PLACE((b)->to) || !*(const int16_t *) ((const uint8_t *) SQUARE_OF(s, b, x) + ANY_PLACE((b)->to))))

/* The next block of a sequential scan, which is in MCU x of the row. Proof: values; any-tables */
INLINE void
sequential_block(const Scan *s, const Blocks *b, Cursor *in, uint32_t *sums, int x)
PROMISE(
	needs(object(s, sizeof(*s)) && s->across >= 1 && s->across <= MOST_STRIDE && x >= 0 && x < s->across) SCAN_INPUT(s) SCAN_OUTPUT(s)
	needs(object(b, sizeof(*b)) && BLOCKS(s, b)) needs(object(sums, SUMS))
	needs(object(in, sizeof(*in)) && within(s->bits.bytes + BLOCK_INPUT, in->at, s->bits.bytes + INPUT_TOP))
	needs(SAID_STATUS && (said.status == SQUARE_WRONG || KNOWS_SQUARE(s, b, in, x)))
	writes(*in, sums[b->component], bytes(SQUARE_OF(s, b, x), BLOCK_BYTES(b->scale)), SAID_VARIABLES)
	gives(within(s->bits.bytes, in->at, before(in->at)))
	gives(WRONG_STAYS(before) && said.placed == before(said.placed))
	gives(said.status == SQUARE_COMPLETE || said.status == SQUARE_WRONG)
	gives(KNOWN(sums[b->component] == (uint32_t) said.first && (uint32_t) said.first == before(sums[b->component]) + said.change))
	gives(KNOWN(SQUARE_OF(s, b, x)[0] == (int16_t) said.first && LEVEL_PLACED(SQUARE_OF(s, b, x), b->scale)))
	EACH_SAME(gives, s->bits.bytes, in)
	gives(POSITION(s->bits.bytes, in->at, in->count) >= POSITION(s->bits.bytes, before(in->at), before(in->count)) - MOST_LOOKUPS * MOST_DROPPED)
)
{
	const uint8_t *const input = s->bits.bytes;
	const Codes *const others = &s->codes[b->ac_codes];
	first_coefficient(input, in, b, &s->codes[b->dc_codes], sums);
	int16_t *const block = scan_block(s, b, x);
	int left = other_coefficients(input, in, b, others, block);
	if (left)
		left = skip_rest(input, in, b->skip, others, left);
	if (left)
		skip_singles(input, in, b, others, left);
	block[0] = sums[b->component];
	SAYS_PLACE(b->to, b->scale);
}

/* Between two blocks, the reader is where the program for a scan is. */
#define WALK_SUMS(sums) ((sums)[0] == said_walk.sum[0] && (sums)[1] == said_walk.sum[1] && (sums)[2] == said_walk.sum[2] && (sums)[3] == said_walk.sum[3])
#define WALK_SAME(s, in, sums, clause) clause(WALK_STATUS) clause(WALK_KNOWN(WALK_THERE((s)->bits.bytes) && SAME_PLACE((s)->bits.bytes, in))) \
	clause(WALK_KNOWN(SAME_FIRST_BITS(in) && SAME_LAST_BITS(in))) clause(WALK_KNOWN(WALK_SUMS(sums)))
/* The same for the bits and sums that a scan keeps between two calls */
#define WALK_REST(s, clause) clause(WALK_STATUS) clause(WALK_KNOWN(WALK_THERE((s)->bits.bytes) && said.at == 8 * (s)->bits.at + (int) ((s)->bits.count & 63))) \
	clause(WALK_KNOWN(SAME_FIRST_BITS(&(s)->bits) && SAME_LAST_BITS(&(s)->bits))) clause(WALK_KNOWN(WALK_SUMS((s)->last_dc))) \
	clause(WALK_KNOWN(!said_walk.part && said_walk.x == (s)->x))
/* The codes and tables of each part are ready. */
#define PART_READY(s, k) ((k) >= (s)->parts || (CODES_READY(&(s)->codes[(s)->part[k].dc]) && CODES_READY(&(s)->codes[(s)->part[k].ac]) && \
	DC_RIGHT(shared[(s)->part[k].slot].dc, &(s)->codes[(s)->part[k].dc]) && ((s)->part[k].scale == 3 || SKIP_RIGHT(shared[(s)->part[k].slot].skip, &(s)->codes[(s)->part[k].ac])) && \
	(!(s)->part[k].scale || AC_RIGHT(shared[(s)->part[k].slot].ac, &(s)->codes[(s)->part[k].ac], 0, 0, 0))))
#define PARTS_READY(s, clause) clause(WALK_KNOWN(PART_READY(s, 0))) clause(WALK_KNOWN(PART_READY(s, 1))) clause(WALK_KNOWN(PART_READY(s, 2))) \
	clause(WALK_KNOWN(PART_READY(s, 3))) clause(WALK_KNOWN(PART_READY(s, 4))) clause(WALK_KNOWN(PART_READY(s, 5))) clause(WALK_KNOWN(PART_READY(s, 6))) \
	clause(WALK_KNOWN(PART_READY(s, 7))) clause(WALK_KNOWN(PART_READY(s, 8))) clause(WALK_KNOWN(PART_READY(s, 9)))
/* The tables for a slot: those of the first coefficients, of the others with
 * their values, and without them */
enum { NEEDS_DC = 1, NEEDS_AC = 2, NEEDS_SKIP = 4 };
#if defined(CBMC) || defined(JPEG_SAYS)
#include "proofs/memory/scan-tables.h"
#else
#define SAYS_KNOWN(codes, k) ((void) 0)
#define SAYS_NO_PARTS(s, codes) ((void) 0)
#define SAYS_CHECKED(is) ((void) 0)
#define SAYS_NO_TABLES(s) ((void) 0)
#define SAYS_SLOT(s, i, usual) ((void) 0)
#define SAYS_FILL(s, i, usual) ((void) 0)
#define SAYS_FULL(s, i) ((void) 0)
#define SAYS_FILLED(needed) ((void) 0)
#define SAYS_READY(s) ((void) 0)
#endif
/* Once it's wrong, it stays so. For a scan that the proofs follow, only a broken rule can do that. */
#define WALK_STAYS(was, followed) ((was(said_walk.status) != WALK_WRONG || said_walk.status == WALK_WRONG) && (!(followed) || said_walk.lost == was(said_walk.lost)))
/* Do they follow this scan? */
#define SCAN_FOLLOWS(s, progressive) (USUAL_SCAN(s, progressive) && !(s)->averages)
/* While MCUs of a row are read */
#define WALK_IN_ROW(s, stop, followed) \
	WALK_REST(s, needs) needs(WALK_KNOWN(said_walk.done >= 0 && said_walk.done <= 1 << 30)) \
	WALK_REST(s, gives) gives(WALK_STAYS(before, followed)) gives(WALK_KNOWN((s)->x == (stop) || (s)->bits.at < (s)->bits.floor)) \
	gives(WALK_KNOWN(said_walk.done == before(said_walk.done) + (s->x - before(s->x)) && said_walk.y == before(said_walk.y))) \
	gives(WALK_KNOWN(s->x == before(s->x) ? s->bits.at == before(s->bits.at) && s->bits.count == before(s->bits.count) && s->bits.bits == before(s->bits.bits) : \
		s->bits.over || s->bits.at >= s->bits.end))

/* What the rows of a scan with first coefficients write */
#define FIRSTS(s) SAID_IN_ROWS, s->x, s->bits.bits, s->bits.count, s->bits.at, bytes(s->last_dc, sizeof(s->last_dc)), whole(s->coefficients)

/* The next MCUs of a row in a sequential scan
 * Proof: unwind sequential_row.0:11; any-tables */
STEP void
sequential_row(Scan *s, int stop)
PROMISE(
	ROW(s, stop)
	PARTS_READY(s, needs) WALK_IN_ROW(s, stop, 1)
	writes(FIRSTS(s))
)
{
	uint32_t sums[4];
	memcpy(sums, s->last_dc, sizeof(sums));
	Cursor in = cursor_of(&s->bits);
	const uint8_t *const floor = s->bits.bytes + s->bits.floor;
	Blocks blocks[MOST_PARTS];
	const int parts = s->parts;
	for (int k = 0; k < parts; k++)
		blocks_in(s, k, &blocks[k]);
	int x = s->x;
	for (; x < stop && in.at >= floor; x++)
	LOOP(
		writes(x, in, whole(sums), whole(s->coefficients), SAID_IN_ROWS)
		keeps(IN_ROW(s, x, stop, in))
		WALK_SAME(s, &in, sums, keeps) keeps(WALK_STAYS(entered, 1))
		keeps(x > entered(x) ? s->bits.over || moved(in.at, s->bits.bytes) >= s->bits.end : in.count == entered(in.count) && in.bits == entered(in.bits))
		keeps(WALK_KNOWN(!said_walk.part && said_walk.x == x && said_walk.done == entered(said_walk.done) + (x - entered(x)) && said_walk.y == entered(said_walk.y)))
		lessens(stop - x)
	)
		for (int k = 0; k < parts; k++)
		LOOP(
			writes(k, in, whole(sums), whole(s->coefficients), SAID_IN_ROWS)
			keeps(k >= 0 && k <= parts && LOOKED(s->bits.bytes, &in, k * MOST_LOOKUPS))
			WALK_SAME(s, &in, sums, keeps) keeps(WALK_STAYS(entered, 1))
			keeps(WALK_KNOWN(said_walk.part == (k < parts ? k : 0) && said_walk.x == x + (k == parts) && said_walk.done == entered(said_walk.done) + (k == parts) && said_walk.y == entered(said_walk.y)))
			lessens(parts - k)
		) {
			/* Locate the block by its column in the component, independently of blocks_in.
			 * A zero level takes no store, so compare it too if its place was clear. */
			only_proof(
				const Part *const p = &s->part[k];
				const int column = (p->step == 2 ? 2 * x : x) + p->x;
				const int16_t *const expected = block_in(row_of(s, p), p->scale, column);
				const int offset = THE_WAVE ? WAVE_AT(1 << p->scale, any_wave) : 0;
				const int clear = offset && !expected[offset / 2];
				SAYS_PLACE(blocks[k].to, blocks[k].scale);
			)
			SAYS_BLOCK_BEGINS(s->bits.bytes, clear);
			sequential_block(s, &blocks[k], &in, sums, x);
			only_proof(
				__CPROVER_assert(KNOWN(expected[0] == (int16_t) said.first), "the mean is in the block of this part");
				__CPROVER_assert(KNOWN(!clear || expected[offset / 2] == said.level), "the level is in the block of this part");
			)
			SAYS_BLOCK_ENDS(s);
		}
	keep_cursor(&s->bits, &in);
	memcpy(s->last_dc, sums, sizeof(sums));
	s->x = x;
}

FITS(MOST_CODE + MOST_DC + SKIP_BITS + MOST_AC, REFILLED);

/* Whether a code for the end of a block has made a counter of coefficients
 * negative while some of them were left. If none were, it is no such code, but
 * the start of the next block. */
#define BLOCK_ENDS(next) ((next) - (STEP_END + 1) * PASSED_ONE < (uint32_t) (STEP_SLOW - STEP_END) * PASSED_ONE)

/* How much the first coefficient of the next block differs. The
 * others are skipped. Above its lowest six bits, in->count has how many of them
 * are left. Proof: values; any-tables */
INLINE int
average(const uint8_t *input, Cursor *in, const Tables *t, const Codes *dc, const Codes *ac)
PROMISE(
	needs(object(input, INPUT_ROOM))
	needs(object(in, sizeof(*in)) && within(input + BLOCK_INPUT, in->at, input + INPUT_TOP))
	needs(object(t, sizeof(*t)) && object(dc, sizeof(*dc)) && object(ac, sizeof(*ac)))
	needs(SAID_STATUS && (said.status == SQUARE_WRONG || (SAID_RUNNING && SAME_BITS(input, in) &&
		CODES_READY(dc) && CODES_READY(ac) && DC_RIGHT(t->dc, dc) && SKIP_RIGHT(t->skip, ac))))
	writes(*in, SAID_VARIABLES)
	gives(WRONG_STAYS(before))
	gives(said.status == SQUARE_COMPLETE || said.status == SQUARE_WRONG)
	gives(KNOWN(returned == said.first))
	EACH_SAME(gives, input, in)
	gives(within(input, in->at, before(in->at)))
	gives(POSITION(input, in->at, in->count) >= POSITION(input, before(in->at), before(in->count)) - MOST_LOOKUPS * MOST_DROPPED)
)
{
	refill_next(input, in);
	SAYS_DC(input, t->dc, dc, 0);
	uint32_t e = look16(t->dc, DC_BITS, in);
	if (__builtin_expect(!e, 0))
		e = long_dc(dc, in->bits);
	const int change = difference(e, in->bits);
	drop(in, e);
	uint32_t next;
	in->count = (in->count & 63) | 63 * PASSED_ONE;
	for (;;)
	LOOP(
		writes(e, next, *in, SAID_SKIPS)
		keeps(in->count >= PASSED_ONE && in->count <= entered(in->count))
		keeps(LOOKED(input, in, (entered(in->count) >> 6) - (in->count >> 6)))
		keeps(WRONG_STAYS(entered))
		keeps(KNOWN((in->count & 63) >= SKIP_BITS + MOST_AC))
		SAME_REST(keeps, input, in, (int) (in->count >> 6))
		lessens(in->count)
	)
	{
		/* One lookup fits behind the longest difference, and two into a refill. */
		e = look_skip(input, in, t->skip, ac);
		next = in->count - PASSED_ONE - e;
		if ((int) next >= PASSED_ONE) {
			in->bits <<= e & 63;
			in->count = next;
			refill_next(input, in);
			e = look_skip(input, in, t->skip, ac);
			next = in->count - PASSED_ONE - e;
			if ((int) next >= PASSED_ONE) {
				in->bits <<= e & 63;
				in->count = next;
				continue;
			}
		}
		if (__builtin_expect(BLOCK_ENDS(next), 1) || next < PASSED_ONE)
			break;
		/* It's a long code, or there are some of the next block. */
		refill_next(input, in);
		e = look_single(input, in, ac);
		next = in->count - PASSED_ONE - e;
		if ((int) next < PASSED_ONE)
			break;
		in->bits <<= e & 63;
		in->count = next;
		refill_next(input, in);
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

#ifdef CBMC
#include "proofs/memory/lane-means.h"

/* A row starts at its offset in the coefficient buffer. The stride of a
 * column is the square of its side, in 16-bit levels. */
#define LANE_ROW_BLOCK(s, k, column) ((int16_t *) ((s)->coefficients + (s)->part[k].row) + \
	(((column) * (s)->part[k].step + (s)->part[k].x) * (1 << (2 * (s)->part[k].scale))))
#endif

/* The differences of a component become sums. There are n groups of blocks,
 * `parts` apart. Proof: values; separate; z3 */
INLINE uint32_t
add_up(int16_t *changes, int parts, int blocks, int n, uint32_t sum
	only_proof(, const int16_t *list_at, int parts_at, int wanted_blocks, int size_at, PREDICTOR))
PROMISE(
	needs(n >= 1 && n <= GROUP && parts >= 1 && parts <= MOST_PARTS && blocks >= 1 && blocks <= parts)
	needs(object(changes, sizeof(*changes) * ((n - 1) * parts + blocks)))
	needs(points(list_at, changes) && parts == parts_at && blocks == wanted_blocks && n == size_at)
	REPORT
	writes(bytes(changes, sizeof(*changes) * CHANGE_END), *reported)
	tells(CHANGE_CHAIN(before, before(sum), 0, n * parts, CHANGE_INDEX))
	tells((int16_t) returned == CHANGE_BASE(n * parts, before(sum)))
)
{
	only_proof(const uint32_t initial = sum;)
	const int last = (n - 1) * parts;
	for (int at = 0; at <= last; at += parts)
	LOOP(
		writes(at, sum, bytes(changes, sizeof(*changes) * CHANGE_END))
		keeps(at >= 0 && at <= last + parts && at % parts == 0)
		keeps(CHANGE_CHAIN(entered, initial, 0, at, CHANGE_INDEX))
		keeps((int16_t) sum == CHANGE_BASE(at, initial))
		lessens(last + parts - at)
	)
	{
		int16_t *const group = changes + at;
		for (int i = 0; i < blocks; i++)
		LOOP(
			writes(i, sum, bytes(changes, sizeof(*changes) * CHANGE_END))
			keeps(i >= 0 && i <= blocks)
			keeps(CHANGE_CHAIN(entered, initial, at, at + i, CHANGE_INDEX))
			keeps(CHANGE_SAME(entered, at, CHANGE_INDEX))
			keeps((int16_t) sum == CHANGE_BASE(at + i, initial))
			lessens(blocks - i)
		)
			group[i] = sum += group[i];
	}
	only_proof(*reported = sum;)
	return sum;
}

/* In promises: n blocks of a row from block x on, each `step` behind the one
 * before, and where the first coefficient of such a block is */
#define ROW_SPACE(row, stride, scale, x, step, n) \
	needs((n) >= 1 && (n) <= GROUP && (step) >= 1 && (step) <= 2 && (scale) >= 0 && (scale) <= 3) \
	needs((stride) >= 1 && (stride) <= MOST_STRIDE && (x) >= 0 && (x) < MOST_STRIDE && (x) + (((n) - 1) << ((step) > 1)) < (stride)) \
	needs(object(row, ROW_BYTES(stride, scale)))
#define ROW_BLOCKS(row, stride, scale, x, step, n) ROW_SPACE(row, stride, scale, x, step, n) writes(whole(row))
#define FIRST_OF(i, scale, x, step) (((x) + ((i) << ((step) > 1))) << 2 * (scale))

#ifdef CBMC
/* Select the facts for the part used in the scalar loop. In SCAN
 * they are ten separate clauses indexed by constants. Proof: values */
static size_t
selected_part(const Scan *s, int k)
PROMISE(
	SCAN(s)
	needs(!s->coding && k >= 0 && k < s->parts)
	writes()
	gives(PART_FITS(s, k))
	gives(returned == s->part[k].row && returned < s->room)
)
{
	return s->part[k].row;
}

/* The address of a DC store depends on the scale of the row. Read
 * it back through the same block_in as for a full block. Proof: values */
static int16_t
stored_mean(uint8_t *row, int stride, int scale, int column)
PROMISE(
	needs(stride >= 1 && stride <= MOST_STRIDE && scale >= 0 && scale <= 3 && column >= 0 && column < stride)
	needs(object(row, ROW_BYTES(stride, scale)))
	writes()
	gives(returned == ((int16_t *) row)[column * (1 << (2 * scale))])
)
{
	(void) stride;
	return *block_in(row, scale, column);
}
#define STORED_MEAN(k) stored_mean(row, stride, scale, x + (k) * step)
#endif

/* Store the first coefficients of these blocks. They are `parts` apart in the
 * list. Proof: values; separate; z3 */
INLINE void
store_part(uint8_t *row, int stride, int scale, int x, int step, const int16_t *from, int parts, int n only_proof(, MEAN_ARGUMENTS))
PROMISE(
	ROW_BLOCKS(row, stride, scale, x, step, n)
	needs(parts >= 1 && parts <= MOST_PARTS && object(from, sizeof(*from) * ((n - 1) * parts + 1)))
	EXACT_MEAN
	tells(MEAN_COPY(n) && MEAN_UNTOUCHED(before, n))
)
{
	(void) stride;
	const int jump = step << 2 * scale;
	int to = x << 2 * scale, at = 0;
	PLAIN_LOOP for (int i = 0; i < n; i++, to += jump, at += parts)
	LOOP(
		writes(i, to, at, whole(row))
		keeps(i >= 0 && i <= n && to == FIRST_OF(i, scale, x, step) && at == i * parts)
		keeps(MEAN_COPY(i) && MEAN_UNTOUCHED(entered, i))
		lessens(n - i)
	)
		((int16_t *) row)[to] = from[at];
	only_proof(__CPROVER_assert(STORED_MEAN(MEAN_BLOCK) == from[MEAN_BLOCK * parts], "the column gets its own accumulated DC level");)
}

/* The same for a component with only one block in each MCU. These are still
 * differences, which are added to its sum. Proof: values; separate; z3 */
INLINE uint32_t
store_sums(uint8_t *row, int stride, int scale, int x, int step, const int16_t *from, int parts, int n, uint32_t sum
	only_proof(, MEAN_ARGUMENTS, PREDICTOR))
PROMISE(
	ROW_SPACE(row, stride, scale, x, step, n) writes(whole(row), *reported)
	needs(parts >= 1 && parts <= MOST_PARTS && object(from, sizeof(*from) * ((n - 1) * parts + 1)))
	EXACT_MEAN REPORT
	tells(MEAN_CHAIN(before(sum), n) && MEAN_UNTOUCHED(before, n))
	tells((int16_t) returned == MEAN_AT(n - 1))
)
{
	(void) stride;
	const int jump = step << 2 * scale;
	int to = x << 2 * scale, at = 0;
	PLAIN_LOOP for (int i = 0; i < n; i++, to += jump, at += parts)
	LOOP(
		writes(i, to, at, sum, whole(row))
		keeps(i >= 0 && i <= n && to == FIRST_OF(i, scale, x, step) && at == i * parts)
		keeps(MEAN_CHAIN(entered(sum), i) && MEAN_UNTOUCHED(entered, i))
		keeps((int16_t) sum == MEAN_BASE(i, entered(sum)))
		lessens(n - i)
	)
		((int16_t *) row)[to] = sum += from[at];
	only_proof(
		*reported = sum;
		__CPROVER_assert(STORED_MEAN(n - 1) == (int16_t) *reported, "the single part keeps its final predictor");
	)
	return sum;
}

/* Each value and all in front of it together. last: this sum for the values before, eight times. Proof: values */
INLINE vec
running_sums(vec v, vec *last)
PROMISE(
	needs(object(last, sizeof(*last))) writes(*last)
	tells(EIGHT_SPLAT(*last) && FOUR_HALF(*last, 0) == FOUR_HALF(returned, 7))
	tells(PLUS_EIGHT(1, EIGHT_SPLAT))
)
{
	v = wasm_i16x8_add(v, wasm_i64x2_shl(v, 16));
	v = wasm_i16x8_add(v, wasm_i64x2_shl(v, 32));
	v = wasm_i16x8_add(v, wasm_i16x8_shuffle(v, wasm_i64x2_const_splat(0), 8, 8, 8, 8, 3, 3, 3, 3));
	v = wasm_i16x8_add(v, *last);
	*last = wasm_i16x8_shuffle(v, v, 7, 7, 7, 7, 7, 7, 7, 7);
	return v;
}

/* The same for the values of two colors, which take turns. Proof: values */
INLINE vec
color_sums(vec v, vec *last)
PROMISE(
	needs(object(last, sizeof(*last))) writes(*last)
	tells(FOUR_SPLAT(*last) && FOUR_HALF(*last, 0) == FOUR_HALF(returned, 6) && FOUR_HALF(*last, 1) == FOUR_HALF(returned, 7))
	tells(PLUS_EIGHT(2, FOUR_SPLAT))
)
{
	v = wasm_i16x8_add(v, wasm_i64x2_shl(v, 32));
	v = wasm_i16x8_add(v, wasm_i32x4_shuffle(v, wasm_i64x2_const_splat(0), 4, 4, 1, 1));
	v = wasm_i16x8_add(v, *last);
	*last = wasm_i32x4_shuffle(v, v, 3, 3, 3, 3);
	return v;
}

/* store_firsts() for four MCUs at once, if there are only averages, and the colors have
 * half as many columns and maybe half as many rows. Nearly all cameras write such
 * photos. Returns how many MCUs it did. Proof: values; no-tables; separate; cases FOUR_HEIGHT; parts 8 */
INLINE int
store_fours(const Scan *s, uint32_t *sums, const int16_t *changes, int x, int n)
PROMISE(
	SCAN(s) SCAN_OUTPUT(s) FOUR_LAYOUT(s->parts)
	needs(!s->coding && object(sums, SUMS) && object(changes, sizeof(*changes) * GROUP * MOST_PARTS))
	needs(n >= 1 && n <= GROUP && x >= 0 && x < s->across && n <= s->across - x)
	writes(whole(sums), whole(s->coefficients))
	gives(returned >= 0 && returned <= n && (!returned || returned == (n & ~3)))
	tells(returned || sums[any_lane_mean & 3] == before(sums[any_lane_mean & 3]))
)
{
	const int parts = s->parts, lumas = parts - 2, all = n & ~3;
	if (parts != 6 && parts != 4)
		return 0;
	const Part *const p = s->part, *const color = p + lumas;
	/* The last one of brightness has the same step and scale, because it's the same component. */
	const Part *const below = p + lumas - 1;
	if (!all || p->scale || below->scale || color[0].scale || color[1].scale || p->blocks != lumas || p->step != 2 || below->step != 2 ||
		color->blocks != 1 || color[0].step != 1 || color[1].step != 1)
		return 0;
	int16_t *const top = (int16_t *) row_of(s, p) + 2 * x, *const bottom = (int16_t *) row_of(s, below) + 2 * x;
	int16_t *const blue = (int16_t *) row_of(s, color) + x, *const red = (int16_t *) row_of(s, color + 1) + x;
	uint32_t *const luma_sum = &sums[p->component], *const blue_sum = &sums[color->component], *const red_sum = &sums[color[1].component];
	vec last = wasm_i16x8_splat(*luma_sum), last_colors = wasm_i32x4_splat((*blue_sum & 0xffff) | *red_sum << 16);
	only_proof(__CPROVER_assert(FOUR_HALF(last, 0) == (uint16_t) *luma_sum && FOUR_HALF(last_colors, 0) == (uint16_t) *blue_sum &&
		FOUR_HALF(last_colors, 1) == (uint16_t) *red_sum, "the three prefix sums start at the preceding MCU");)
	for (int i = 0; i < all; i += 4)
	LOOP(
		writes(i, last, last_colors, whole(s->coefficients))
		keeps(i >= 0 && i <= all && !(i & 3) && EIGHT_SPLAT(last) && FOUR_SPLAT(last_colors))
		lessens(all - i)
	)
	{
		only_proof(
			const int j = any_lane_mean & 3;
			const int light = FOUR_HALF(last, 0), cb = FOUR_HALF(last_colors, 0), cr = FOUR_HALF(last_colors, 1);
		)
		const int16_t *const in = changes + i * parts;
		const vec a = wasm_v128_load(in), b = wasm_v128_load(in + 8);
		vec colors;
		if (parts == 6) {
			/* Pairs of values: two of brightness for the first row, two for the second one, and the colors */
			const vec c = wasm_v128_load(in + 16);
			const vec left = running_sums(wasm_i32x4_shuffle(a, b, 0, 1, 3, 4), &last);
			const vec right = running_sums(wasm_i32x4_shuffle(b, c, 2, 3, 5, 6), &last);
			wasm_v128_store(top + 2 * i, wasm_i32x4_shuffle(left, right, 0, 2, 4, 6));
			wasm_v128_store(bottom + 2 * i, wasm_i32x4_shuffle(left, right, 1, 3, 5, 7));
			colors = wasm_i32x4_shuffle(wasm_i32x4_shuffle(a, b, 2, 2, 5, 5), c, 0, 2, 4, 7);
		}
		else {
			wasm_v128_store(top + 2 * i, running_sums(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), &last));
			colors = wasm_i32x4_shuffle(a, b, 1, 3, 5, 7);
		}
		only_proof(__CPROVER_assert(!FOUR_ROWS_APART || FOUR_LIGHT(j, light), "the luma sums visit both columns in MCU order");)
		colors = color_sums(colors, &last_colors);
		colors = wasm_i16x8_shuffle(colors, colors, 0, 2, 4, 6, 1, 3, 5, 7);
		wasm_v128_store64_lane(blue + i, colors, 0);
		only_proof(__CPROVER_assert(FOUR_PLANE(blue, j, lumas, cb, 0), "the first chroma row adds only its own differences");)
		wasm_v128_store64_lane(red + i, colors, 1);
		only_proof(__CPROVER_assert(FOUR_PLANE(red, j, lumas + 1, cr, 1), "the second chroma row adds only its own differences");)
	}
	const uint32_t both = wasm_i32x4_extract_lane(last_colors, 0);
	*luma_sum = wasm_i32x4_extract_lane(last, 0) & 0xffff;
	*blue_sum = both & 0xffff;
	*red_sum = both >> 16;
	only_proof(__CPROVER_assert(!FOUR_COLORS_APART || (*luma_sum == FOUR_HALF(last, 0) &&
		*blue_sum == FOUR_HALF(last_colors, 0) && *red_sum == FOUR_HALF(last_colors, 1)), "the next group keeps the three low sums");)
	return all;
}

/* Add up the differences of n MCUs from x on. The sums are the first
 * coefficients. Proof: separate; parts 2 */
INLINE void
store_firsts(const Scan *s, uint32_t *sums, int16_t *changes, int x, int n)
PROMISE(
	SCAN(s) SCAN_OUTPUT(s)
	needs(!s->coding && object(sums, SUMS) && object(changes, sizeof(*changes) * GROUP * MOST_PARTS))
	needs(n >= 1 && n <= GROUP && x >= 0 && x < s->across && n <= s->across - x)
	writes(whole(sums), whole(changes), whole(s->coefficients))
)
{
	only_proof(
		const int begin = x, count = n;
		const int16_t *const source = changes;
		uint32_t found;
	)
	const int parts = s->parts, done = store_fours(s, sums, changes, x, n);
	changes += done * parts;
	x += done;
	n -= done;
	only_proof(__CPROVER_assert(x == begin + done && n == count - done && changes == source + done * s->parts,
		"the tail starts after all vectorized MCUs");)
	if (!n)
		return;
	for (int i = 0, blocks; i < parts; i += blocks)
	LOOP(
		writes(i, blocks, found, whole(sums), whole(changes), whole(s->coefficients))
		keeps(i >= 0 && i <= parts)
		lessens(parts - i)
	)
	{
		only_proof(const size_t first_offset = selected_part(s, i);)
		const Part *const p = &s->part[i];
		uint32_t *const sum = &sums[p->component];
		blocks = p->blocks;
		if (blocks == 1) {
			*sum = store_sums(row_of(s, p), p->stride, p->scale, x * p->step + p->x, p->step, changes + i, parts, n, *sum
				only_proof(, MEAN_FOR(i, first_offset), PREDICTOR_OF(i)));
			only_proof(__CPROVER_assert(sums[s->part[i].component] == found, "the single part keeps its final predictor");)
			continue;
		}
		*sum = add_up(changes + i, parts, blocks, n, *sum
			only_proof(, source + done * s->parts + i, s->parts, s->part[i].blocks, count - done, PREDICTOR_OF(i)));
		only_proof(__CPROVER_assert(sums[s->part[i].component] == found,
			"the grouped predictor ends at the last block of the last MCU");)
		for (int k = i; k < i + blocks; k++)
		LOOP(writes(k, whole(s->coefficients)) keeps(k >= i && k <= i + blocks) lessens(i + blocks - k))
		{
			only_proof(const size_t offset = selected_part(s, k);)
			const Part *const q = &s->part[k];
			store_part(row_of(s, q), q->stride, q->scale, x * q->step + q->x, q->step, changes + k, parts, n
				only_proof(, MEAN_FOR(k, offset)));
		}
	}
}

/* In promises: blocks from `from` to `to` have been read since a loop began. */
#define PARTS_READ(i, from, to, input, in, lookups, ...) LOOP( \
	writes(i, *(in), __VA_ARGS__) \
	keeps(i >= (from) && i <= (to) && LOOKED(input, in, (i - (from)) * (lookups))) \
	lessens((to) - i) \
)

/* The differences in an MCU: some blocks of brightness, then the colors, which
 * share their tables. Proof: any-tables */
INLINE void
average_mcu(const Scan *s, Cursor *in, int16_t *out)
PROMISE(
	IN_MCU(s, in)
	needs(object(out, sizeof(*out) * s->parts))
	writes(*in, whole(out), SAID_VARIABLES)
)
{
	const uint8_t *const input = s->bits.bytes;
	const int parts = s->parts, lumas = s->part->blocks;
	const Part *const luma = s->part, *const color = &s->part[parts - 1];
	for (int i = 0; i < lumas; i++)
	PARTS_READ(i, 0, lumas, input, in, MOST_LOOKUPS, whole(out), SAID_VARIABLES)
	{
		SAYS_NOTHING();
		out[i] = average(input, in, &shared[0], &s->codes[luma->dc], &s->codes[luma->ac]);
	}
	for (int i = lumas; i < parts; i++)
	PARTS_READ(i, lumas, parts, input, in, MOST_LOOKUPS, whole(out), SAID_VARIABLES)
	{
		SAYS_NOTHING();
		out[i] = average(input, in, &shared[1], &s->codes[color->dc], &s->codes[color->ac]);
	}
}

/* The same as sequential_row() for the usual kinds of files if only averages
 * are needed. That is most of the work for large photos. */
STEP void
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
		writes(x, in, whole(changes), whole(sums), whole(s->coefficients), SAID_VARIABLES)
		keeps(IN_ROW(s, x, stop, in))
		lessens(stop - x)
	)
	{
		const int most = stop - x < GROUP ? stop - x : GROUP;
		int n = 0;
		while (n < most && in.at >= floor)
		LOOP(
			writes(n, in, whole(changes), SAID_VARIABLES)
			keeps(n >= 0 && n <= most && ROW_INPUT(s, in) && (n || in.at >= floor))
			lessens(most - n)
		)
			average_mcu(s, &in, changes + n++ * parts);
		store_firsts(s, sums, changes, x, n);
		x += n;
	}
	keep_cursor(&s->bits, &in);
	memcpy(s->last_dc, sums, sizeof(sums));
	s->x = x;
}

/* The next first coefficient of a progressive scan. Large ones are
 * not in the table with values. Proof: values; separate; z3; any-tables */
INLINE int
first(const uint8_t *input, Cursor *in, const uint32_t *values, const uint16_t *table, const Codes *codes, int low)
PROMISE(
	needs(object(input, INPUT_ROOM))
	LOOKS(input, in, 1)
	needs(object(values, sizeof(*values) << AC_BITS) && IN_TABLES(table, dc) && object(codes, sizeof(*codes)))
	needs(low >= 0 && low <= 13)
	tells(INITIAL_SINGLE(in, INITIAL_CELL(values, in)))
)
{
	(void) input;
	uint32_t e = look32(values, AC_BITS, in);
	int change = VALUE_OF(e);
	if (__builtin_expect(STEP_OF(e) == STEP_SLOW, 0)) {
		refill(in);
		if (!(e = look16(table, DC_BITS, in)))
			e = slow_dc(codes, in->bits);
		change = (int16_t) (difference(e, in->bits) * (1 << low));
		only_proof(__CPROVER_assert(change == INITIAL_LONG(e, in->bits, low), "a long DC difference is signed before the scan shift");)
		drop(in, e);
		refill(in);
		e = 0;
	}
	drop(in, e);
	return change;
}

#ifdef CBMC
/* Without a pair the two calls must advance the same cursor and
 * return their differences in the order in which they are read. */
#define first(input_, in_, values_, table_, codes_, low_) ({ \
	__CPROVER_assert((input_) == input && (in_) == in && (values_) == values && (table_) == table && \
		(codes_) == codes && (low_) == low && received < 2, "both differences use the selected DC table and cursor"); \
	int change_ = first(input_, in_, values_, table_, codes_, low_); \
	separate[received++] = change_; \
	change_; \
})
#endif

/* The next two of them. pairs: the table for that. Proof: values; separate; z3 */
INLINE void
first_two(const uint8_t *input, Cursor *in, const uint32_t *pairs, const uint32_t *values, const uint16_t *table, const Codes *codes, int low, int16_t *out)
PROMISE(
	needs(object(input, INPUT_ROOM))
	LOOKS(input, in, 2)
	/* This is enough for another look-up behind the first one. */
	needs(POSITION(input, in->at, in->count) >= 4 * MOST_DROPPED)
	needs(object(pairs, sizeof(*pairs) << AC_BITS) && object(values, sizeof(*values) << AC_BITS) && IN_TABLES(table, dc) && object(codes, sizeof(*codes)))
	needs(low >= 0 && low <= 13 && object(out, 2 * sizeof(*out)))
	writes(out[0], out[1])
	tells(INITIAL_BOTH(in, INITIAL_CELL(pairs, in), low, out))
)
{
	const uint32_t e = look32(pairs, AC_BITS, in);
	if (__builtin_expect(!e, 0)) {
		only_proof(int received = 0; int16_t separate[2];)
		out[0] = first(input, in, values, table, codes, low);
		out[1] = first(input, in, values, table, codes, low);
		only_proof(__CPROVER_assert(received == 2 && out[0] == separate[0] && out[1] == separate[1], "the two DC differences stay in input order");)
		return;
	}
	out[0] = PAIR_FIRST(e) * (1 << low);
	out[1] = PAIR_SECOND(e) * (1 << low);
	drop(in, e);
}

#ifdef CBMC
#undef first
#endif

/* In promises: an MCU of first coefficients. There is enough input for many. */
#define IN_FIRSTS(s, in, out) \
	needs(object(s, sizeof(*(s))) && SCAN_FITS(s)) SCAN_INPUT(s) \
	needs(object(in, sizeof(*(in)))) \
	needs(within((s)->bits.bytes + MOST_PARTS * MOST_DROPPED / 8 + 17, (in)->at, (s)->bits.bytes + INPUT_TOP)) \
	needs(object(out, sizeof(*(out)) * (s)->parts)) \
	writes(*(in), whole(out)) \
	gives(within((s)->bits.bytes, (in)->at, before((in)->at))) \
	gives(POSITION((s)->bits.bytes, (in)->at, (in)->count) >= POSITION((s)->bits.bytes, before((in)->at), before((in)->count)) - (s)->parts * MOST_DROPPED)

FITS(5 * AC_BITS, REFILLED);

#ifdef CBMC
#include "proofs/memory/jpeg-initial-order.h"
#define INITIAL_SOURCE INITIAL_COMMON(s, initial, lumas)
#define INITIAL_CODE INITIAL_BOOK(s, initial, lumas)
#define first(...) INITIAL_ONE(__VA_ARGS__)
#define first_two(...) INITIAL_TWO(__VA_ARGS__)
#endif

/* The differences in an MCU: some blocks of the first component, then up to
 * five which share their tables. Proof: separate; z3 */
INLINE void
first_mcu(const Scan *s, const Blocks *b, int lumas, Cursor *in, int16_t *out)
PROMISE(
	IN_FIRSTS(s, in, out)
	needs(lumas >= 1 && lumas <= s->parts && object(b, 2 * sizeof(*b)) && b[0].dc_codes < MOST_CODES && b[1].dc_codes < MOST_CODES)
	needs(IN_TABLES(b[1].dc, dc) && IN_TABLES(b[1].ac, ac))
	needs(INITIAL_GROUPS(s, b, lumas))
)
{
	const uint8_t *const input = s->bits.bytes;
	const int parts = s->parts;
	/* This is enough for five codes from the tables. */
	refill(in);
	only_proof(int initial = 0; int16_t reported = 0;)
	int i = 0;
	for (; i < lumas - 1; i += 2)
	LOOP(writes(i, initial, *in, whole(out)) keeps(initial == i && i >= 0 && i <= lumas && LOOKED(input, in, i)) lessens(lumas - i))
		first_two(input, in, scan_pairs[0], shared[0].ac, shared[0].dc, &s->codes[b[0].dc_codes], s->low, out + i);
	if (i < lumas)
		out[i] = first(input, in, shared[0].ac, shared[0].dc, &s->codes[b[0].dc_codes], s->low);
	only_proof(__CPROVER_assert(initial == lumas && (i == lumas || out[i] == reported), "all differences of the first component are stored");)
	if (parts > 5)
		refill(in);
	const uint32_t *const pairs = scan_pairs[s->part[parts - 1].slot & 3];
	for (i = lumas; i < parts - 1; i += 2)
	LOOP(writes(i, initial, *in, whole(out)) keeps(initial == i && i >= lumas && i <= parts && LOOKED(input, in, i - lumas)) lessens(parts - i))
		first_two(input, in, pairs, b[1].ac, b[1].dc, &s->codes[b[1].dc_codes], s->low, out + i);
	if (i < parts)
		out[i] = first(input, in, b[1].ac, b[1].dc, &s->codes[b[1].dc_codes], s->low);
	only_proof(__CPROVER_assert(initial == parts && (i == parts || out[i] == reported), "all differences of the common group are stored");)
}

#ifdef CBMC
#undef INITIAL_SOURCE
#undef INITIAL_CODE
#define INITIAL_SOURCE (s->part[initial].slot)
#define INITIAL_CODE (s->part[initial].dc)
#endif

/* The same for components with any tables. Proof: separate; z3 */
INLINE void
mixed_first_mcu(const Scan *s, Cursor *in, int16_t *out)
PROMISE(IN_FIRSTS(s, in, out) PARTS_FIT(s, needs))
{
	only_proof(int initial = 0; int16_t reported = 0;)
	for (int i = 0; i < s->parts; i++)
	LOOP(
		writes(i, initial, reported, *in, whole(out))
		keeps(initial == i && i >= 0 && i <= s->parts && LOOKED(s->bits.bytes, in, i))
		lessens(s->parts - i)
	)
	{
		const Part *const p = &s->part[i];
		refill(in);
		out[i] = first(s->bits.bytes, in, table_of[p->slot].ac, table_of[p->slot].dc, &s->codes[p->dc], s->low);
		only_proof(__CPROVER_assert(initial == i + 1 && out[i] == reported, "the mixed difference reaches its own place");)
	}
	only_proof(__CPROVER_assert(initial == s->parts, "all components with distinct codes are read");)
}

#ifdef CBMC
#undef first
#undef first_two
#undef INITIAL_SOURCE
#undef INITIAL_CODE
#endif

FITS(GROUP * MOST_PARTS * MOST_DROPPED + 63, (MCU_BYTES - 16) * 8);

#ifdef CBMC
#define first_mcu(scan_, blocks_, lumas_, in_, out_) ({ \
	INITIAL_SENT(0, scan_, in_, out_); \
	__CPROVER_assert((blocks_) == b && (lumas_) == s->part[0].blocks, "the common tables belong to this row"); \
	first_mcu(scan_, blocks_, lumas_, in_, out_); \
})
#define mixed_first_mcu(scan_, in_, out_) ({ \
	INITIAL_SENT(1, scan_, in_, out_); \
	mixed_first_mcu(scan_, in_, out_); \
})
#define store_firsts(scan_, sums_, changes_, x_, n_) ({ \
	__CPROVER_assert((scan_) == s && (sums_) == sums && (changes_) == changes && (x_) == at && (n_) == sent, \
		"the row stores the differences just read for these MCUs"); \
	store_firsts(scan_, sums_, changes_, x_, n_); \
})
#endif

/* The first coefficients of a progressive scan, without their lowest bits.
 * The input for a group of MCUs is always there. */
INLINE void
first_rows(Scan *s, int stop, int mixed)
{
	int16_t changes[GROUP * MOST_PARTS];
	uint32_t sums[4];
	memcpy(sums, s->last_dc, sizeof(sums));
	const int parts = s->parts, lumas = s->part->blocks;
	Blocks b[2];
	blocks_in(s, 0, &b[0]);
	blocks_in(s, parts - 1, &b[1]);
	Cursor in = cursor_of(&s->bits);
	const uint8_t *const floor = s->bits.bytes + s->bits.floor;
	int x = s->x;
	while (x < stop && in.at >= floor)
	LOOP(
		writes(x, in, whole(changes), whole(sums), whole(s->coefficients))
		keeps(IN_ROW(s, x, stop, in))
		lessens(stop - x)
	)
	{
		const int n = stop - x < GROUP ? stop - x : GROUP;
		only_proof(int sent = 0; const int at = x;)
		for (int i = 0; i < n; i++)
		LOOP(
			writes(i, in, whole(changes), sent)
			keeps(sent == i && i >= 0 && i <= n && LOOKED(s->bits.bytes, &in, i * parts))
			lessens(n - i)
		)
		{
			if (mixed)
				mixed_first_mcu(s, &in, changes + i * parts);
			else
				first_mcu(s, b, lumas, &in, changes + i * parts);
		}
		store_firsts(s, sums, changes, x, n);
		x += n;
		only_proof(__CPROVER_assert(x == at + sent, "the next group starts at the first unread MCU");)
	}
	keep_cursor(&s->bits, &in);
	memcpy(s->last_dc, sums, sizeof(sums));
	s->x = x;
	only_proof(__CPROVER_assert(s->x == x && s->last_dc[0] == sums[0] && s->last_dc[1] == sums[1] &&
		s->last_dc[2] == sums[2] && s->last_dc[3] == sums[3], "a row passes all four DC predictors to the next row");)
}

#ifdef CBMC
#undef first_mcu
#undef mixed_first_mcu
#undef store_firsts
#endif

/* Proof: separate */
STEP void
first_row(Scan *s, int stop)
PROMISE(ROW(s, stop) needs(!s->mixed) writes(FIRSTS(s)))
{
	first_rows(s, stop, 0);
}

/* Proof: separate */
STEP void
mixed_first_row(Scan *s, int stop)
PROMISE(ROW(s, stop) needs(s->mixed) writes(FIRSTS(s)))
{
	first_rows(s, stop, 1);
}

#ifdef CBMC
#include "proofs/memory/jpeg-progress.h"
#endif

/* Add bits to the first coefficients of these blocks. The one for each is
 * `parts` behind that for the one before. Proof: values; separate; z3 */
INLINE void
add_bits(uint8_t *row, int stride, int scale, int x, int step, uint64_t bits, int parts, int low, int n)
PROMISE(
	ROW_BLOCKS(row, stride, scale, x, step, n)
	needs(parts >= 1 && parts <= MOST_PARTS && low >= 0 && low <= 13)
	tells(DC_REFINED(before, n) && MEAN_UNTOUCHED(before, n))
)
{
	(void) stride;
	const int jump = step << 2 * scale;
	int to = x << 2 * scale;
	PLAIN_LOOP for (int i = 0; i < n; i++, to += jump, bits <<= parts)
	LOOP(
		writes(i, to, bits, whole(row))
		keeps(i >= 0 && i <= n && to == FIRST_OF(i, scale, x, step))
		keeps(bits == DC_AHEAD(entered, i))
		keeps(DC_REFINED(entered, i) && MEAN_UNTOUCHED(entered, i))
		lessens(n - i)
	)
		((int16_t *) row)[to] |= (int) (bits >> 63) << low;
}

#ifdef CBMC
/* Before the row changes, compare the actual arguments with the
 * component and block of this part. */
#define add_bits(row_, stride_, scale_, x_, step_, bits_, parts_, low_, n_) ({ \
	const Part *const target_ = &s->part[visited]; \
	__CPROVER_assert((row_) == s->coefficients + target_->row && (stride_) == target_->stride && \
		(scale_) == target_->scale && (x_) == x * target_->step + target_->x && (step_) == target_->step && \
		(bits_) == bits << visited && (parts_) == s->parts && (low_) == s->low && (n_) == n, \
		"each part refines its own blocks using its own first bit and stride"); \
	visited++; \
	add_bits(row_, stride_, scale_, x_, step_, bits_, parts_, low_, n_); \
})
#endif

/* The next bit of all first coefficients in n MCUs, from MCU x on */
INLINE void
first_bits(const Scan *s, uint64_t bits, int x, int n)
PROMISE(
	SCAN(s) SCAN_OUTPUT(s)
	needs(!s->coding && n >= 1 && n <= REFILLED && x >= 0 && x < s->across && n <= s->across - x)
	writes(whole(s->coefficients))
)
{
	only_proof(int visited = 0;)
	for (int i = 0; i < s->parts; i++)
	LOOP(
		writes(i, visited, whole(s->coefficients))
		keeps(i >= 0 && i <= s->parts && visited == i)
		lessens(s->parts - i)
	)
	{
		const Part *const p = &s->part[i];
		add_bits(row_of(s, p), p->stride, p->scale, x * p->step + p->x, p->step, bits << i, s->parts, s->low, n);
	}
	only_proof(__CPROVER_assert(visited == s->parts, "all parts of the MCU get a bit");)
}

#ifdef CBMC
#undef add_bits
#define first_bits(scan_, word_, x_, n_) ({ \
	__CPROVER_assert((scan_) == s && (word_) == in.bits && (x_) == covered && (n_) >= 1 && \
		(n_) <= stop - covered && (n_) * s->parts <= REFILLED, \
		"a group of new DC bits starts at the next unread MCU and fits the word"); \
	covered += (n_); \
	first_bits(scan_, word_, x_, n_); \
})
#endif

/* Proof: separate; z3 */
STEP void
first_bit_row(Scan *s, int stop)
PROMISE(
	ROW(s, stop) writes(FIRSTS(s))
	gives(DC_ROOM(s->bits) == (int) before(s->bits.at) * 8 + (int) (before(s->bits.count) & 63) - (s->x - before(s->x)) * s->parts)
)
{
	Cursor in = cursor_of(&s->bits);
	const uint8_t *const floor = s->bits.bytes + s->bits.floor;
	const int parts = s->parts, group = REFILLED / parts;
	int x = s->x;
	only_proof(int covered = x;)
	while (x < stop && in.at >= floor)
	LOOP(
		writes(x, covered, in, whole(s->coefficients))
		keeps(IN_ROW(s, x, stop, in) && covered == x)
		keeps(POSITION(s->bits.bytes, in.at, in.count) == DC_ROOM(s->bits) - (x - s->x) * parts)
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
}

#ifdef CBMC
#undef first_bits
#endif

#ifdef CBMC
#include "proofs/memory/jpeg-corrections.h"
#endif

/* How many blocks end with this one. The value of the code tells how many
 * bits follow for that. Proof: values; separate; z3 */
INLINE unsigned
block_ends(Cursor *in, uint32_t e only_proof(, const uint8_t *input))
PROMISE(
	needs(object(input, INPUT_ROOM))
	LOOKS(input, in, 2)
	gives(returned >= 1 && returned < 1u << 16)
	tells(returned == AC_ENDS(before, e))
	tells((before(in->count) & 63) < AC_LENGTH(e) || AC_PROGRESS(AC_LENGTH(e) + AC_EXTRA(e)))
)
{
	const int more = VALUE_OF(e) & 15;
	drop(in, e);
	refill(in);
	const unsigned n = (1u << more) + (unsigned) (in->bits >> 1 >> (63 - more));
	drop(in, more);
	return n;
}

/* In promises: a block of a progressive scan of other coefficients. It is the
 * only one in its MCU, so there is more input than for other blocks. */
#define IN_PROGRESSIVE(s, b, in, ends, block) \
	needs(object(s, sizeof(*(s))) && SCAN_FITS(s) && (s)->first) SCAN_INPUT(s) FOR_BLOCK(b) needs((b)->ac_codes < MOST_CODES) \
	needs(object(in, sizeof(*(in))) && object(ends, sizeof(*(ends))) && object(block, BLOCK_BYTES((b)->scale))) \
	writes(*(in), *(ends), bytes(block, BLOCK_BYTES((b)->scale)))
#define IN_ONE_BLOCK(s, in) \
	needs(within((s)->bits.bytes + MCU_BYTES - 16, (in)->at, (s)->bits.bytes + INPUT_TOP)) \
	gives(within(before((in)->at) - (MCU_BYTES - 16), (in)->at, before((in)->at)))

/* In promises: codes of such a block, with this many look-ups at most */
#define IN_CODES(s, b, in, ends, lookups) \
	needs(object(s, sizeof(*(s))) && SCAN_FITS(s) && (s)->first) SCAN_INPUT(s) FOR_BLOCK(b) needs((b)->ac_codes < MOST_CODES) \
	needs(object(in, sizeof(*(in))) && object(ends, sizeof(*(ends)))) \
	needs(within((s)->bits.bytes + (lookups) * MOST_DROPPED / 8 + 9, (in)->at, (s)->bits.bytes + INPUT_TOP)) \
	writes(*(in), *(ends)) \
	gives(within((s)->bits.bytes, (in)->at, before((in)->at))) \
	gives(POSITION((s)->bits.bytes, (in)->at, (in)->count) >= POSITION((s)->bits.bytes, before((in)->at), before((in)->count)) - (lookups) * MOST_DROPPED)

#ifdef CBMC
#include "proofs/memory/jpeg-solo.h"
#endif

/* The next code, if it isn't in the table. Returns 0 if there is none for this block.
 * Proof: values; any-tables */
STEP uint32_t
rare_single_code(const uint8_t *input, const Codes *c, Cursor *in, unsigned *ends, uint32_t e, int low)
PROMISE(
	needs(object(input, INPUT_ROOM) && object(c, sizeof(*c)) && object(ends, sizeof(*ends)) && low >= 0 && low <= 13)
	LOOKS(input, in, 2)
	writes(*ends)
	gives(!returned || *ends == before(*ends))
	tells(STEP_OF(before(e)) == STEP_SLOW || SOLO_SAID(before(e), before(*ends)))
	tells(STEP_OF(before(e)) != STEP_SLOW || SOLO_SLOW(c, low, before(*ends)))
)
{
	(void) input;
	if (STEP_OF(e) == STEP_SLOW)
		e = slow_code(c, in->bits, low);
	if (STEP_OF(e) == STEP_END) {
		*ends = block_ends(in, e only_proof(, input));
		return 0;
	}
	drop(in, e);
	return e;
}

/* The next code, on its own. Proof: values; any-tables; separate; z3 */
INLINE uint32_t
single_code(const Scan *s, const Blocks *b, Cursor *in, unsigned *ends)
PROMISE(
	IN_CODES(s, b, in, ends, 2)
	gives(!returned || !*ends || *ends == before(*ends))
	tells(STEP_OF(SOLO_LOOK) <= STEP_SLOW || SOLO_READ(SOLO_LOOK, before(*ends)))
	tells(STEP_OF(SOLO_LOOK) >= STEP_SLOW || SOLO_SAID(SOLO_LOOK, 0))
	tells(STEP_OF(SOLO_LOOK) != STEP_SLOW || SOLO_SLOW((&s->codes[b->ac_codes]), s->low, 0))
)
{
	const uint32_t e = look32(b->ac, AC_BITS, in);
	if (STEP_OF(e) <= STEP_SLOW) {
		/* The others can stay in registers. */
		Cursor now = *in;
		unsigned n = 0;
		const uint32_t rare = rare_single_code(s->bits.bytes, &s->codes[b->ac_codes], &now, &n, e, s->low);
		*in = now;
		*ends = n;
		only_proof(__CPROVER_assert(SOLO_COPIED(in, now) && *ends == n, "the longer code passes on its whole cursor and end count");)
		return rare;
	}
	drop(in, e);
	return e;
}

/* Where to find places by the index of a coefficient, if it's subtracted. The
 * code for that is shorter than for FOLLOWING(index). */
#define BY_INDEX(to) ((to) + FOLLOWING(0))

/* Read a block of a scan with the other coefficients, without their lowest bits.
 * ends: how many blocks behind it have none. Returns the set of those which are
 * not zero. Proof: separate; no-tables */
INLINE uint64_t
rough_block(const Scan *s, const Blocks *b, Cursor *in, unsigned *ends, int16_t *block only_proof(, Early *picked))
PROMISE(
	IN_PROGRESSIVE(s, b, in, ends, block) IN_ONE_BLOCK(s, in)
	needs(object(picked, sizeof(*picked))) writes(*picked)
	gives(*block == before(*block))
	gives(EARLY_DONE(*picked))
)
{
	const uint8_t *const to = BY_INDEX(b->to);
	const int stop = s->last + 1;
	const int16_t dc = *block;
	uint64_t set = 0;
	int k = s->first;
	unsigned ended = 0;
	only_proof(
		const int16_t was = AC_SAMPLE;
		int16_t wanted = 0;
		unsigned expected = 0;
		_Bool written = 0, valid = 1;
		__CPROVER_assert(k == s->first && stop == s->last + 1, "the first and last coefficients of the band both take part");
	)
#define ROUGH_AT(k) *(int16_t *) ((uint8_t *) block + to[-(k)])
	while (k < stop)
	LOOP(
		writes(k, set, ended, *in, bytes(block, BLOCK_BYTES(b->scale)), written, valid, wanted, expected)
		keeps(!ended && !expected && EARLY_STAYS(k))
		keeps(k >= entered(k) && k <= 192 && LOOKED(s->bits.bytes, in, 2 * (k < 64 ? k : 64)))
		lessens(k < stop ? stop - k : 0)
	)
	{
		refill(in);
		const uint64_t e = rough_steps[in->bits >> (64 - ROUGH_BITS)];
		only_proof(
			const int start = k;
			const uint64_t window = in->bits;
			const unsigned count = in->count;
			__CPROVER_assert(e == rough_steps[window >> 53], "the next eleven bits choose a group");
		)
		/* A block with its last coefficient has no code for its end. What follows
		 * belongs to another block. */
		if (__builtin_expect(!e || k + ROUGH_NEEDED(e) > stop, 0)) {
			only_proof(__CPROVER_assert(!EARLY_FITS(e, start), "a group that fits is used in full");)
			const uint32_t one = single_code(s, b, in, &ended);
			only_proof(expected = ended;)
			if (!one)
				break;
			k += ZEROS_OF(one);
			ROUGH_AT(k) = VALUE_OF(one);
			set |= (uint64_t) (VALUE_OF(one) != 0) << (k & 63);
			k++;
			only_proof(
				const int index = start + (int) (~one >> 6 & 15);
				valid = valid && index <= s->last;
				if (EARLY_AT == index) {
					written = 1;
					wanted = (int16_t) (one >> 16);
				}
				__CPROVER_assert(k == index + 1 && EARLY_STAYS(k), "one code puts the signed value and its presence at the end of the run");
			)
			continue;
		}
		only_proof(__CPROVER_assert(EARLY_FITS(e, start), "a group cannot reach across a block boundary");)
		drop(in, e);
		only_proof(__CPROVER_assert(in->bits == window << (e & 63) && ((count - in->count) & 63) == (e & 63),
			"the cursor advances by the length of the group");)
		const int first = k + ROUGH_FIRST(e), second = k + ROUGH_SECOND(e);
		const uint64_t any = (e >> 32 & 0xffff) != 0;
		ROUGH_AT(second) = (int16_t) (e >> 48);
		ROUGH_AT(first) = (int16_t) (e >> 32);
		set |= any << (first & 63) | any << (second & 63);
		k = second + 1;
		only_proof(
			expected = e >> 26 & 63;
			valid = valid && EARLY_GROUP(e);
			const int a = start + (int) (e >> 6 & 127), b_ = start + (int) (e >> 13 & 127);
			if (EARLY_AT == a || EARLY_AT == b_) {
				written = 1;
				wanted = EARLY_AT == a ? EARLY_LOW(e) : EARLY_HIGH(e);
			}
			__CPROVER_assert(k == b_ + 1 && EARLY_STAYS(k), "both levels and the presence mask agree with the group");
		)
		if ((ended = ROUGH_ENDS(e)))
			break;
	}
	*ends = ended - (ended != 0);
	*block = dc;
	only_proof(*picked = (Early) { wanted, valid, written };)
	only_proof(__CPROVER_assert(EARLY_STAYS(k) && ended == expected && *ends == (expected ? expected - 1 : 0),
		"the block keeps its coefficients and only the unused part of an end");)
	return set;
}

#ifdef CBMC
#include "proofs/memory/jpeg-band.h"
#endif

/* What the rows of the other coefficients write */
#define OTHERS(s) s->x, s->ends, s->bits.bits, s->bits.count, s->bits.at, whole(s->coefficients)

/* Proof: values; separate; cases EARLY_SCALE:4 */
STEP void
rough_row(Scan *s, int stop)
PROMISE(
	ROW(s, stop) needs(s->first) EARLY_ROW(s) writes(OTHERS(s))
	gives(BAND_RESULT(s))
	gives((unsigned) (s->x - before(s->x)) >= BAND_SKIP(before(s->ends), (unsigned) (stop - before(s->x))))
	tells((unsigned) (stop - before(s->x)) > before(s->ends) || BAND_UNTOUCHED(s))
)
{
	Blocks b;
	blocks_in(s, 0, &b);
	uint64_t *const found = found_in(s, s->part);
	Cursor in = cursor_of(&s->bits);
	const uint8_t *const floor = s->bits.bytes + s->bits.floor;
	unsigned ends = s->ends;
	int x = s->x;
	only_proof(
		const unsigned at = (unsigned) any_band_byte < s->room ? (unsigned) any_band_byte : 0;
		const uint8_t old = s->coefficients[at];
	)
	for (; x < stop; x++)
	LOOP(
		writes(x, in, ends, whole(s->coefficients))
		keeps(IN_ROW(s, x, stop, in))
		keeps(BAND_REST(s, x, ends))
		keeps(BAND_DONE(s, x) > s->ends || (BAND_CURSOR(s, in) && s->coefficients[at] == old))
		lessens(stop - x)
	)
	{
		if (ends) {
			const int n = ends < (unsigned) (stop - x) ? (int) ends : stop - x;
			only_proof(__CPROVER_assert((unsigned) n == BAND_SKIP(ends, (unsigned) (stop - x)), "a common end stops at its last block or the row boundary");)
			ends -= n;
			x += n - 1;
			continue;
		}
		if (in.at < floor)
			break;
		only_proof(Early picked; const uint64_t original = found[x];)
		found[x] |= rough_block(s, &b, &in, &ends, scan_block(s, &b, x) only_proof(, &picked));
		only_proof(__CPROVER_assert(!picked.valid || !!(found[x] & AC_WATCH) == ((original & AC_WATCH) || EARLY_ON(picked)),
			"the row adds the new nonzero coefficient to the previous bands");)
	}
	keep_cursor(&s->bits, &in);
	s->ends = ends;
	s->x = x;
}

/* Another bit for each coefficient in `set`, from the top of `next`. Proof: values; separate */
INLINE void
refine(int16_t *block, const Blocks *b, uint64_t set, uint64_t next, int one)
PROMISE(
	needs(object(b, sizeof(*b)) && b->scale <= 3 && within(PLACES_OF(b->scale), b->to, PLACES_OF(b->scale)))
	needs(object(block, BLOCK_BYTES(b->scale)) && one >= 1 && one <= 1 << 13)
	writes(bytes(block, BLOCK_BYTES(b->scale)))
	tells(AC_DONE(before, 0))
)
{
	const uint8_t *const to = BY_INDEX(b->to);
	for (; set; set &= set - 1, next <<= 1)
	LOOP(
		writes(set, next, bytes(block, BLOCK_BYTES(b->scale)))
		keeps(AC_DONE(entered, set) && AC_LATER(entered))
		lessens(set)
	)
	{
		only_proof(if (set & AC_WATCH) ac_later(set, next);)
		int16_t *const p = (int16_t *) ((uint8_t *) block + to[-__builtin_ctzll(set)]);
		const int v = *p;
		*p = v + (((v >> 31 | 1) * one) & -(int) (next >> 63));
	}
}

/* Move n of the next bits to the end of `known`. At least 32 of them must be
 * there, also behind a new coefficient of one bit. */
FITS(MOST_CODE + 1 + 32, REFILLED);
/* Proof: values; separate; z3 */
INLINE uint64_t
take_bits(const uint8_t *input, Cursor *in, uint64_t known, int n)
PROMISE(
	needs(object(input, INPUT_ROOM))
	LOOKS(input, in, 2)
	tells(before(n) < 0 || before(n) > 64 || (before(in->count) & 63) < 32 ||
		(returned == AC_BITS_TAKEN(before) && AC_PROGRESS(before(n))))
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

/* What a block in a scan of next bits tells */
typedef struct {
	uint64_t new, negative;        /* the sets of new coefficients, and of the negative ones */
	uint64_t bits;                 /* a bit for each coefficient that was known */
	int taken;                     /* how many of these bits have come */
	int next;                      /* the first coefficient behind the last code */
} Fine;

/* List the coefficients that are still zero up to the last one that is known, and 16 behind it.
 * This writes up to 32 bytes behind the last one that counts. Proof: values; separate; no-tables; bytewise */
INLINE void
list_zeros(uint8_t *out, uint64_t zeros, int last_known)
PROMISE(
	needs(object(out, 64 + 32) && last_known >= 0 && last_known <= 63)
	writes(whole(out))
	tells(ZERO_PREFIX(before(out), before(zeros), ZERO_FIRST(last_known)))
	tells(ZERO_SUFFIX(before(out), before(zeros), ZERO_FIRST(last_known)))
)
{
	static const uint8_t next[16] = { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
	uint8_t *const start = out;
	(void) start;
	int i = 0;
	do
	LOOP(
		writes(i, zeros, out, whole(start))
		keeps(zeros == entered(zeros) >> (i & 63) && moved(out, start) == ZERO_WRITTEN(entered(zeros), i))
		keeps(next[ZERO_AFTER & 15] == (ZERO_AFTER & 15))
		keeps(ZERO_PREFIX(start, entered(zeros), i))
		keeps(i >= 0 && i <= last_known && !(i & 7) && together(out, start) && moved(out, start) >= 0 && moved(out, start) <= i)
		lessens(64 - i)
	)
	{
		remember(out, start);
		const uint64_t some = eight_bytes(bit_list[zeros & 255]) + i * 0x0101010101010101;
		memcpy(out, &some, 8);
		out += __builtin_popcount(zeros & 255);
		zeros >>= 8;
		i += 8;
	} while (i <= last_known);
	const vec more = wasm_i8x16_add(wasm_v128_load(next), wasm_i8x16_splat(i));
	wasm_v128_store(out, more);
	wasm_v128_store(out + 16, wasm_i8x16_add(more, wasm_i8x16_const_splat(16)));
}

#ifdef CBMC
#include "proofs/memory/jpeg-zero-runs.h"
#define list_zeros(out_, zeros_, last_) ({ \
	__CPROVER_assert((out_) == zeros && (zeros_) == (~known & (UINT64_MAX << s->first)) && \
		(last_) == 63 - __builtin_clzll(known), "the zero list starts at the first level and reaches the last one already known"); \
	list_zeros(out_, zeros_, last_); \
})
#define take_bits(input_, in_, bits_, n_) ({ \
	__CPROVER_assert((input_) == s->bits.bytes && (in_) == in && (bits_) == previous && \
		(n_) == RUN_BETWEEN(k, s->first, passed, used), "append exactly the corrections before the next free position"); \
	take_bits(input_, in_, bits_, n_); \
})
#endif

/* The codes up to the last coefficient that is known. Each tells how many zeros stay so
 * before the next new one. Behind it is a bit for each coefficient in between that is
 * known. all: how many are. The last code is the one that passes all zeros in front of the
 * last known coefficient. Proof: separate */
INLINE void
codes_between(const Scan *s, const Blocks *b, Cursor *in, unsigned *ends, uint64_t known, int all, Fine *f)
PROMISE(
	IN_CODES(s, b, in, ends, 4 * 64)
	needs(known && all >= 1 && all <= 64 && object(f, sizeof(*f)) && !f->taken)
	writes(*f)
	gives(f->taken >= -512 && f->taken <= 512 && f->next >= 0 && f->next <= 256)
	gives(RUN_SIGNS(f, before))
)
{
	const int first = s->first, last_known = 63 - __builtin_clzll(known);
	uint8_t zeros[64 + 32];
	list_zeros(zeros, ~known & ~(((uint64_t) 1 << first) - 1), last_known);
	const int in_front = last_known - first - (all - 1);
	only_proof(__CPROVER_assert(in_front == RUN_BEFORE(last_known, s->first, all), "each occupied level removes one place from the run");)
	int passed = 0, k = 0;
	do
	LOOP(
		writes(passed, k, *in, *ends, f->new, f->negative, f->bits, f->taken, f->next)
		keeps(passed >= 0 && passed <= 63 && (!passed || passed <= in_front) && k >= 0 && k <= 255 && f->taken >= -512 && f->taken <= 512)
		keeps(passed ? f->taken == k - first - (passed - 1) : !f->taken)
		keeps(RUN_SIGNS(f, entered))
		keeps(LOOKED(s->bits.bytes, in, 4 * passed))
		lessens(64 - passed)
	)
	{
		refill(in);
		const uint32_t e = single_code(s, b, in, ends);
		if (!e) {
			f->next = 64;
			only_proof(__CPROVER_assert(f->next > s->last, "the end leaves no codes behind the last known level");)
			return;
		}
		only_proof(const int old = passed, used = f->taken; const uint64_t previous = f->bits, raised = f->new, signed_ = f->negative;)
		passed += ZEROS_OF(e) + 1;
		k = zeros[passed - 1];
		only_proof(__CPROVER_assert(passed == RUN_PASSED(old, (int) (~e >> 6 & 15)) && k == zeros[RUN_INDEX(passed)],
			"a code selects the next zero after its run");)
		const int between = k - first - (passed - 1) - f->taken;
		f->bits = take_bits(s->bits.bytes, in, f->bits, between);
		f->taken += between;
		f->new |= (uint64_t) (VALUE_OF(e) != 0) << (k & 63);
		f->negative |= (uint64_t) (VALUE_OF(e) < 0) << (k & 63);
		only_proof(__CPROVER_assert(f->taken == used + between && RUN_ON(f->new) == RUN_NEW(raised, e, k) &&
			RUN_ON(f->negative) == RUN_NEGATIVE(signed_, e, k), "only the selected position acquires the new sign and magnitude");)
	} while (passed <= in_front);
	f->next = k + 1;
	only_proof(__CPROVER_assert(passed > in_front && f->next == k + 1, "the consecutive codes begin just beyond the last selected zero");)
}
#undef list_zeros
#undef take_bits

/* The codes behind it, which follow each other. Proof: separate */
INLINE void
codes_behind(const Scan *s, const Blocks *b, Cursor *in, unsigned *ends, Fine *f)
PROMISE(
	IN_CODES(s, b, in, ends, 2 * 66)
	needs(object(f, sizeof(*f)) && f->next >= 0 && f->next <= 256)
	writes(f->new, f->negative)
	gives(RUN_BOTH(f, before))
)
{
	const int stop = s->last + 1;
	uint64_t new = f->new, negative = f->negative;
	int k = f->next;
	while (k < stop)
	LOOP(
		writes(k, new, negative, *in, *ends)
		keeps(RUN_ADDED(f->new, new) && RUN_ADDED(f->negative, negative))
		keeps(k >= entered(k) && k <= 256 && LOOKED(s->bits.bytes, in, 2 * (k < 64 ? k : 64)))
		lessens(k < stop ? stop - k : 0)
	)
	{
		refill(in);
		const uint64_t e = fine_steps[(1 << FINE_BITS) + (in->bits >> (64 - FINE_BITS))];
		only_proof(const int start = k, joined = e && FINE_NEEDED(e) <= s->last - k + 1;
			const uint64_t raised = new, signed_ = negative;)
		/* A block with its last coefficient has no code for its end. What follows
		 * belongs to another block. */
		if (__builtin_expect(!e || k + FINE_NEEDED(e) > stop, 0)) {
			only_proof(__CPROVER_assert(!joined, "a group that fits is read together");)
			const uint32_t one = single_code(s, b, in, ends);
			if (!one)
				break;
			k += ZEROS_OF(one);
			new |= (uint64_t) (VALUE_OF(one) != 0) << (k & 63);
			negative |= (uint64_t) (VALUE_OF(one) < 0) << (k & 63);
			k++;
			only_proof(__CPROVER_assert(k == start + (int) (~one >> 6 & 15) + 1 && RUN_ON(new) == RUN_NEW(raised, one, k - 1) &&
				RUN_ON(negative) == RUN_NEGATIVE(signed_, one, k - 1), "a single AC run puts its sign at the last position");)
			continue;
		}
		drop(in, e);
		only_proof(__CPROVER_assert(joined, "a group cannot consume the first code of another square");)
		new |= FINE_NEW(e) << (k & 63);
		negative |= FINE_NEGATIVE(e) << (k & 63);
		k += FINE_PASSED(e);
		only_proof(__CPROVER_assert(k == start + ((e >> 6) & 31) + 1 && RUN_ON(new) == (RUN_ON(raised) || RUN_DIGIT(FINE_NEW(e), start)) &&
			RUN_ON(negative) == (RUN_ON(signed_) || RUN_DIGIT(FINE_NEGATIVE(e), start)), "the code group adds both masks at its starting position");)
		if (FINE_ENDS(e)) {
			*ends = FINE_ENDS(e);
			only_proof(__CPROVER_assert(*ends == (e >> 20 & 4095), "a joined end includes the current square");)
			break;
		}
	}
	f->new = new;
	f->negative = negative;
	only_proof(__CPROVER_assert(f->new == new && f->negative == negative, "the final masks keep all the new levels and signs");)
}

/* In promises: where store_new() writes */
#define IN_SQUARE(b, block, one) \
	needs(object(b, sizeof(*(b))) && (b)->scale <= 3 && within(PLACES_OF((b)->scale), (b)->to, PLACES_OF((b)->scale))) \
	needs(object(block, BLOCK_BYTES((b)->scale)) && (one) >= 1 && (one) <= 1 << 13) \
	writes(bytes(block, BLOCK_BYTES((b)->scale)))

/* Store the first coefficient in `set`, or something at the place of the first one of the block
 * if the set is empty. Returns the others. Proof: values */
INLINE uint64_t
store_next(int16_t *block, const Blocks *b, uint64_t set, uint64_t negative, int one)
PROMISE(
	IN_SQUARE(b, block, one)
	gives(set ? returned < set : !returned)
	tells(returned == AC_LESS(set) && AC_NEW(before, returned))
)
{
	const int k = set ? __builtin_ctzll(set) : 64;
	*(int16_t *) ((uint8_t *) block + BY_INDEX(b->to)[-k]) = one - (int) (negative >> (k & 63) & 1) * 2 * one;
	return set & (set - 1);
}

/* Store the new coefficients in `set`, four at a time. Proof: values; separate */
INLINE void
store_new(int16_t *block, const Blocks *b, uint64_t set, uint64_t negative, int one)
PROMISE(IN_SQUARE(b, block, one) tells(AC_NEW(before, 0)))
{
	while (set)
	LOOP(writes(set, bytes(block, BLOCK_BYTES(b->scale))) keeps(AC_NEW(entered, set)) lessens(set))
	{
		set = store_next(block, b, set, negative, one);
		set = store_next(block, b, set, negative, one);
		set = store_next(block, b, set, negative, one);
		set = store_next(block, b, set, negative, one);
	}
}

#ifdef CBMC
#define take_bits(input_, in_, bits_, n_) ({ \
	__CPROVER_assert((input_) == s->bits.bytes && (in_) == in && (bits_) == f.bits && \
		(n_) == RUN_LEFT(__builtin_popcountll(known), f.taken), "the final corrections exhaust the known levels"); \
	take_bits(input_, in_, bits_, n_); \
})
#endif

/* The next bit of the coefficients in a block. known: which of them are not
 * zero yet. ends: blocks without new ones, from this one on. Returns the set of
 * the new ones. Proof: values; separate */
INLINE uint64_t
fine_block(const Scan *s, const Blocks *b, Cursor *in, unsigned *ends, uint64_t known, int16_t *block)
PROMISE(
	IN_PROGRESSIVE(s, b, in, ends, block) IN_ONE_BLOCK(s, in)
	tells(*block == before(*block))
	tells(!before(*ends) || (!returned && *ends == before(*ends) - 1))
)
{
	const uint64_t used = ((uint64_t) 2 << FOLLOWING(b->unused)) - 1;
	const int16_t dc = *block;
	const int all = __builtin_popcountll(known);
	Fine f = { .next = s->first };
	if (!*ends) {
		if (known)
			codes_between(s, b, in, ends, known, all, &f);
		codes_behind(s, b, in, ends, &f);
		store_new(block, b, f.new & used, f.negative, 1 << s->low);
	}
	if (known) {
		refill(in);
		f.bits = take_bits(s->bits.bytes, in, f.bits, all - f.taken);
		refine(block, b, known & used, f.bits << (64 - all), 1 << s->low);
	}
	*ends -= *ends > 0;
	*block = dc;
	return f.new;
}
#undef take_bits

/* The next bit of all coefficients of a progressive scan. Proof: values; separate */
STEP void
fine_row(Scan *s, int stop)
PROMISE(
	ROW(s, stop) needs(s->first) writes(OTHERS(s))
	gives(BAND_RESULT(s))
)
{
	Blocks b;
	blocks_in(s, 0, &b);
	uint64_t *const found = found_in(s, s->part);
	Cursor in = cursor_of(&s->bits);
	const uint8_t *const floor = s->bits.bytes + s->bits.floor;
	const uint64_t scan = ((uint64_t) 2 << s->last) - ((uint64_t) 1 << s->first);
	unsigned ends = s->ends;
	int x = s->x;
	only_proof(int quiet = 1;)
	for (; x < stop && in.at >= floor; x++)
	LOOP(
		writes(x, in, ends, whole(s->coefficients), quiet)
		keeps(IN_ROW(s, x, stop, in))
		keeps(BAND_REST(s, x, ends))
		keeps(!quiet || (BAND_CURSOR(s, in) && BAND_DONE(s, x) <= s->ends))
		lessens(stop - x)
	)
	{
		const uint64_t all = found[x], known = all & scan;
		only_proof(__CPROVER_assert(BAND_KNOWN(s, known, all), "only previously nonzero levels inside the band need a bit");)
		if (ends && !known) {
			ends--;
			continue;
		}
		only_proof(quiet = 0; const unsigned prior = ends;)
		found[x] = all | fine_block(s, &b, &in, &ends, known, scan_block(s, &b, x));
		only_proof(__CPROVER_assert(!prior || found[x] == all, "a correction inside a common end introduces no new level");)
	}
	only_proof(__CPROVER_assert(!quiet || BAND_CURSOR(s, in), "a run without corrections consumes no file bits");)
	keep_cursor(&s->bits, &in);
	s->ends = ends;
	s->x = x;
}

/* ---- Pixels ---- */

/* What is always true for the sizes that start_picture() chooses. finish_until()
 * looks at them once more, and the functions in front of it rely on that. */
#define OUTPUT_NOW(value) (value)
#define SIZES(r) SIZES_AT(r, OUTPUT_NOW)
#define SIZES_AT(r, when) ( \
	((r)->components >= 1) & ((r)->components <= 4) & (when((r)->row) >= 0) & ((r)->down <= MOST_SAMPLES) & \
	((r)->out_w >= 1) & ((r)->out_w <= MOST_SAMPLES) & ((r)->out_h >= 1) & ((r)->out_h <= MOST_SAMPLES) & \
	(when((r)->rows) >= 0) & (when((r)->rows) <= MOST_SAMPLES) & ((r)->lines >= 1) & ((r)->lines <= 32) & ((r)->deep >= 0) & ((r)->deep <= 1))
#define SIZES_OF(r, i) (((i) >= (r)->components) | COMPONENT(r, (r)->component[i]))
/* A component: its rows of blocks are in the memory for coefficients, and those
 * of samples in the other one. */
#define COMPONENT(r, c) ( \
	((c).scale >= 0) & ((c).scale <= 3) & SQUARE_FITS(c) & ((c).h >= 1) & ((c).h <= 4) & ((c).v >= 1) & ((c).v <= 4) & \
	((c).across >= 1) & ((c).across <= (c).stride) & ((c).stride <= MOST_STRIDE) & !((c).stride & 7) & ((c).down <= MOST_STRIDE) & \
	(ROW_BYTES((c).stride, (c).scale & 3) <= (c).row_bytes) & ((c).row_bytes <= (r)->room) & \
	((c).width >= 1) & ((uint32_t) (c).width <= SAMPLES_ACROSS(c)) & ((c).height >= 1) & ((c).height <= MOST_SAMPLES) & \
	((c).sample_stride == (SAMPLES_ACROSS(c) + SLACK) << ((r)->deep & 1)) & ((c).sample_stride <= 1 << 15) & \
	((c).sample_stride << ((c).scale & 3) <= (r)->sample_room))
/* A block has 8 x 8 coefficients for six samples in each direction, too. */
#define SQUARE_FITS(c) (((c).size == 1 << ((c).scale & 3)) | (((c).size == 6) & ((c).scale == 3)))
#define SAMPLES_ACROSS(c) ((uint32_t) (c).stride << ((c).scale & 3))
/* For pixels, a row of samples has all columns, or enlarge() makes twice as many
 * of it. There is also room for what the kernels read behind them. */
#define COLUMNS_OF(r, i) (((i) >= (r)->components) | (r)->deep | COLUMNS(r, (r)->component[i], (i) > 0))
#define COLUMNS(r, c, color) ((((uint32_t) (r)->out_w <= SAMPLES_ACROSS(c)) | (DOUBLED(r, c) & (color))) & \
	(!(color) | (((uint32_t) (c).width + 24 <= (r)->wide_stride) & (UP((uint32_t) (c).width, 8) << DOUBLED(r, c) <= (r)->wide_stride) & \
		(UP((uint32_t) (r)->out_w, 16) <= (r)->wide_stride))))
/* Whether it has fewer columns or rows than the first component */
#define DOUBLED(r, c) (MCU_WIDTH(c) < MCU_WIDTH((r)->component[0]))
#define TALL(r, c) (MCU_HEIGHT(c) < MCU_HEIGHT((r)->component[0]))
/* Its samples across an MCU, and down */
#define MCU_WIDTH(c) ((uint32_t) (c).h << ((c).scale & 3))
#define MCU_HEIGHT(c) ((uint32_t) (c).v << ((c).scale & 3))

INLINE int
sizes_fit(const JpegReader *r)
{
	return SIZES(r) & SIZES_OF(r, 0) & SIZES_OF(r, 1) & SIZES_OF(r, 2) & SIZES_OF(r, 3);
}

INLINE int
columns_fit(const JpegReader *r)
{
	return (r->components != 2) & COLUMNS_OF(r, 0) & COLUMNS_OF(r, 1) & COLUMNS_OF(r, 2) & COLUMNS_OF(r, 3);
}

/* In promises */
#define FOR_SIZES(r) needs(object(r, sizeof(*(r)))) needs(SIZES(r)) needs(SIZES_OF(r, 0)) needs(SIZES_OF(r, 1)) needs(SIZES_OF(r, 2)) needs(SIZES_OF(r, 3))
#define FOR_COLUMNS(r) needs((r)->components != 2) needs(COLUMNS_OF(r, 0)) needs(COLUMNS_OF(r, 1)) needs(COLUMNS_OF(r, 2)) needs(COLUMNS_OF(r, 3))
/* A row can be sent on either as planes or to the color conversion.
 * A change in an output counter must not invalidate the next row. */
#define CAN_FINISH(r, img) CAN_FINISH_AT(r, img, OUTPUT_NOW)
#define CAN_FINISH_AT(r, img, when) (SIZES_AT(r, when) && SIZES_OF(r, 0) && SIZES_OF(r, 1) && SIZES_OF(r, 2) && SIZES_OF(r, 3) && \
	(r)->components != 2 && (HAS_PLANES(img) || (COLUMNS_OF(r, 0) && COLUMNS_OF(r, 1) && COLUMNS_OF(r, 2) && COLUMNS_OF(r, 3))))

/* Where some rows of samples are, from row y of a component on. These are always
 * ones which exist. */
INLINE uint8_t *
sample_rows(const JpegReader *r, const Component *c, int y, int rows_shift)
{
	const size_t at = c->sample_begin + (size_t) y * c->sample_stride;
	return r->samples + (at <= r->sample_room - (c->sample_stride << rows_shift) ? at : 0);
}

INLINE uint8_t *
sample_row(const JpegReader *r, const Component *c, int y)
{
	return sample_rows(r, c, y, 0);
}

#include "jpeg-rare.h"

/* The strengths of a block with n x n coefficients together, or a number above all limits */
INLINE uint32_t
strength_of(const int16_t *levels, const uint16_t *steps, int n)
PROMISE(
	needs(n == 1 || n == 2 || n == 4 || n == 8)
	needs(object(levels, sizeof(*levels) * n * n) && object(steps, 128))
	writes()
)
{
	uint32_t all = 0;
	if (n < 4) {
		for (int i = 0; i < n * n; i++)
		COUNTS(i, n * n, all)
		{
			const uint32_t one = (uint32_t) (levels[i] < 0 ? -levels[i] : levels[i]) * steps[i];
			all += one < 1 << 20 ? one : 1 << 20;
		}
		return all;
	}
	const vec most = wasm_i32x4_const_splat(1 << 20);
	vec sum = wasm_i64x2_const_splat(0);
	for (int i = 0; i < n * n; i += 8)
	GROUPS(i, n * n, 8, sum)
	{
		const vec level = wasm_i16x8_abs(wasm_v128_load(levels + i)), step = wasm_v128_load(steps + i);
		sum = wasm_i32x4_add(sum, wasm_u32x4_min(wasm_u32x4_extmul_low_u16x8(level, step), most));
		sum = wasm_i32x4_add(sum, wasm_u32x4_min(wasm_u32x4_extmul_high_u16x8(level, step), most));
	}
	sum = wasm_i32x4_add(sum, high_halves(sum, sum));
	return wasm_u32x4_extract_lane(sum, 0) + wasm_u32x4_extract_lane(sum, 1);
}

/* Wave u of a block with six samples, at sample x. If that folds, wave 6 is a part of others. */
static double
wave_6(int u, int x, int folds)
PROMISE(needs(u >= 0 && u < 8 && x >= 0 && x < 6) writes())
{
	static const double waves[6][3] = {
		{ 1.4142135623730951, 1.4142135623730951, 1.4142135623730951 }, { 1.9318516525781366, 1.4142135623730951, 0.5176380902050415 },
		{ 1.7320508075688772, 0, -1.7320508075688772 }, { 1.4142135623730951, -1.4142135623730951, -1.4142135623730951 },
		{ 1, -2, 1 }, { 0.5176380902050415, -1.4142135623730951, 1.9318516525781366 },
	};
	/* the same as SIX_0 to SIX_2 */
	static const double six[3] = { -0.5293005351863927, 0.444904545570495, -0.18289037367261726 };
	const int near = x < 3 ? x : 5 - x;
	if (u < 6)
		return x > near && u & 1 ? -waves[u][near] : waves[u][near];
	return u == 6 && folds ? six[near] : 0;
}

/* The six by six samples of a block with levels and steps of any size */
static void
strong_6(const int16_t *levels, const int16_t *quant, uint8_t *out, size_t stride, int folds)
PROMISE(
	needs(object(levels, 128) && object(quant, 128) && stride <= LONGEST_ROW && object(out, 5 * stride + 6))
	writes(whole(out))
)
{
	for (int x = 0; x < 6; x++)
	COUNTS(x, 6, whole(out))
	{
		double column[8] = { 0 };
		for (int i = 0; i < 64; i++)
		COUNTS(i, 64, whole(column))
			column[i % 8] += (double) levels[i] * (uint16_t) quant[i] * wave_6(i / 8, x, folds & FOLD_ACROSS);
		for (int y = 0; y < 6; y++)
		COUNTS(y, 6, whole(out))
		{
			double v = 128.5;
			for (int k = 0; k < 8; k++)
			COUNTS(k, 8, v)
				v += column[k] * wave_6(k, y, folds & FOLD_DOWN) / 16;
			out[y * stride + x] = !(v > 0) ? 0 : v > 255 ? 255 : (int) v;
		}
	}
}

/* Blocks which are too strong for the usual transforms. No picture has them. But
 * inverse_row() only knows a limit for all blocks of a row together, so this looks for
 * them. */
STEP void
strong_row(const Component *c, const uint8_t *row, uint8_t *out)
PROMISE(
	needs(object(c, sizeof(*c)))
	needs((c->scale >= 0) & (c->scale <= 3) & SQUARE_FITS(*c) & (c->across >= 1) & (c->across <= c->stride) & (c->stride <= MOST_STRIDE) & !(c->stride & 7))
	needs(c->sample_stride == SAMPLES_ACROSS(*c) + SLACK)
	needs(object(row, ROW_BYTES(c->stride, c->scale)) && object(out, c->sample_stride << c->scale))
	writes(whole(out))
)
{
	const int n = 1 << c->scale;
	uint16_t steps[64], square[64];
	for (int i = 0; i < n * n; i++)
	COUNTS(i, n * n, whole(steps))
		steps[i] = c->quant[i / n * 8 + i % n];
	for (int x = 0; x < c->across; x++)
	COUNTS(x, c->across, whole(square), whole(out))
	{
		const int16_t *const levels = (const int16_t *) row + (x << (2 * c->scale));
		if (strength_of(levels, steps, n) <= MOST_STRENGTH(n))
			continue;
		if (c->size == 6) {
			strong_6(levels, c->quant, out + 6 * x, c->sample_stride, c->folds);
			continue;
		}
		wide_samples(levels, steps, n, n, 255, square);
		/* Columns and rows are exchanged in both. */
		for (int i = 0; i < n * n; i++)
		COUNTS(i, n * n, whole(out))
			out[i % n * c->sample_stride + n * x + i / n] = square[i];
	}
}

/* The samples of a row of blocks */
STEP void
inverse_row(const Component *c, const uint8_t *row, uint8_t *out)
PROMISE(
	needs(object(c, sizeof(*c)))
	needs((c->scale >= 0) & (c->scale <= 3) & SQUARE_FITS(*c) & (c->across >= 1) & (c->across <= c->stride) & (c->stride <= MOST_STRIDE) & !(c->stride & 7))
	needs(c->sample_stride == SAMPLES_ACROSS(*c) + SLACK)
	needs(object(row, ROW_BYTES(c->stride, c->scale)) && object(out, c->sample_stride << c->scale))
	writes(whole(out))
)
{
	const int16_t *const in = (const int16_t *) row;
	int strong;
	switch (c->scale) {
	case 0:
		strong = inverse_1(in, c->quant, c->across, out);
		break;
	case 1:
		strong = inverse_2(in, c->quant, c->across, out, c->sample_stride);
		break;
	case 2:
		strong = inverse_4(in, c->quant, c->across, out, c->sample_stride);
		break;
	default:
		vec most = wasm_i64x2_const_splat(0);
		/* These need steps with a sign. */
		int negative = 0;
		for (int i = 0; i < 64; i++)
		COUNTS(i, 64, negative)
			negative |= c->quant[i];
		if (c->size == 6) {
			strong = inverse_6(in, c->quant, c->across, out, c->sample_stride, c->folds) | (negative < 0);
			break;
		}
		for (int x = 0; x < c->across; x++)
		COUNTS(x, c->across, most, whole(out))
			inverse_8(in + 64 * x, c->quant, out + 8 * x, c->sample_stride, &most);
		strong = negative < 0 || wasm_v128_any_true(wasm_u32x4_gt(most, wasm_i32x4_const_splat(MOST_STRENGTH(8))));
	}
	if (strong)
		strong_row(c, row, out);
}

/* Transform a row of MCUs of component i. at: where its samples belong */
static void
inverse_mcus(const JpegReader *r, int i, int row, int at)
PROMISE(
	FOR_SIZES(r)
	needs(READER_ROWS(r))
	needs(i >= 0 && i < r->components && row >= 0 && row < r->down && at >= -MOST_SAMPLES && at <= MOST_SAMPLES)
	writes(whole(r->samples))
)
{
	const Component *const c = &r->component[i];
	const size_t above = r->buffered ? ((size_t) row - r->base) * c->v : r->lossless ? (row & 1) * c->v : 0;
	for (int y = 0; y < c->v && row * c->v + y < c->down; y++)
	COUNTS(y, c->v, whole(r->samples))
	{
		const uint8_t *const in = r->coefficients + row_at(r->room, c->begin, c->row_bytes, above + y);
		uint8_t *const out = sample_rows(r, c, at + y * c->size, c->scale);
		if (r->deep)
			deep_row(c, r->lossless, largest_sample(r), in, out);
		else
			inverse_row(c, in, out);
	}
}

/* Component i for row y of the picture, which is in the current row of MCUs.
 * These are the samples as they are, or more of them in a row of r->wide.
 * color_row() and the others read up to 16 at a time.
 * Proof: any-loads */
INLINE const uint8_t *
color_samples(const JpegReader *r, int i, int y)
PROMISE(
	FOR_SIZES(r) FOR_COLUMNS(r)
	needs(READER_ROWS(r)) needs(READER_COLORS(r))
	needs(i >= 1 && i < r->components && y >= 0 && y < MOST_SAMPLES && r->row < r->down && !r->deep)
	writes(whole(r->wide), whole(r->sums))
	gives(DOUBLED(r, r->component[i]) || TALL(r, r->component[i]) ?
		within(r->wide, (uint8_t *) returned, r->wide + (WIDE_BYTES(r) - UP((uint32_t) r->out_w, 16))) :
		within(r->samples, (uint8_t *) returned, r->samples + (r->sample_room - UP((uint32_t) r->out_w, 16))))
)
{
	const Component *const c = &r->component[i];
	const int lines = c->v << c->scale, doubled = DOUBLED(r, *c), tall = TALL(r, *c);
	const int above = r->row * lines, at = (tall ? y >> 1 : y) - above;
	const uint8_t *const near = sample_row(r, c, at + 1), *far = NULL;
	if (!doubled && !tall)
		return near;
	if (tall) {
		const int next = at + (y & 1 ? 1 : -1), most = c->height - 1 - above;
		far = sample_row(r, c, (next < most ? next : most) + 1);
	}
	uint8_t *const wide = r->wide + (i - 1) * r->wide_stride;
	enlarge(wide, near, far, c->width, doubled, y & 1, r->sums);
	return wide;
}

/* Turn the samples for row y of the picture into pixels.
 * Proof: any-loads */
static void
finish_pixels(const JpegReader *r, int y, uint8_t *out)
PROMISE(
	FOR_SIZES(r) FOR_COLUMNS(r)
	needs(READER_ROWS(r)) needs(READER_COLORS(r))
	needs(y >= 0 && y < MOST_SAMPLES && r->row < r->down && object(out, 4 * r->out_w))
	writes(whole(out); r->components > 1: whole(r->wide); r->components > 1: whole(r->sums))
)
{
	if (r->deep) {
		finish_deep(r, y, out);
		return;
	}
	const Component *const luma = &r->component[0];
	const uint8_t *const samples = sample_row(r, luma, y - r->row * (luma->v << luma->scale) + 1);
	const uint8_t *const more = r->components > 1 ? color_samples(r, 1, y) : NULL, *const last = r->components > 1 ? color_samples(r, 2, y) : NULL;
	if (r->space == YCC || r->space == YCCK || !more)
		color_row(out, samples, more, last, r->out_w);
	else
		interleave_row(out, samples, more, last, r->out_w);
	/* Adobe's programs write how much light remains. */
	if (r->components > 3)
		ink_row(out, color_samples(r, 3, y), r->out_w, r->space == YCCK || !r->adobe ? 255 : 0, r->adobe ? 0 : 255);
}

/* The rows of the picture up to `stop` become a part of the frame. */
static void
rows_to_frame(JpegReader *r, const Image *img, int stop)
PROMISE(
	FOR_SIZES(r) FOR_COLUMNS(r)
	needs(READER_ROWS(r)) needs(READER_COLORS(r))
	needs(r->row < r->down && stop <= r->out_h)
	needs(object(img, sizeof(*img)) && FRAME(img) && READER_FRAME(r, img))
	writes(r->rows, whole(img->frame); r->components > 1: whole(r->wide); r->components > 1: whole(r->sums))
	gives(r->rows >= 0 && r->rows <= MOST_SAMPLES)
)
{
	(void) picture_size(r->out_w, r->out_h);
	for (; r->rows < stop; r->rows++)
	LOOP(
		writes(r->rows, whole(img->frame); r->components > 1: whole(r->wide); r->components > 1: whole(r->sums))
		keeps(r->rows >= 0 && r->rows <= MOST_SAMPLES)
		lessens(stop - r->rows)
	)
		finish_pixels(r, r->rows, img->frame + row_offset(r->rows, r->out_h, 4 * r->out_w));
}

/* Turn the samples for the next n rows into pixels for the filter. */
static void
filter_pixels(const JpegReader *r, int n)
PROMISE(
	FOR_SIZES(r) FOR_COLUMNS(r)
	needs(READER_ROWS(r)) needs(READER_COLORS(r))
	needs(r->row < r->down && n >= 1 && n <= RING && n <= MOST_SAMPLES - r->rows)
	needs(r->pixel_stride == 4 * r->out_w && object(r->pixels, RING * r->pixel_stride))
	writes(whole(r->pixels); r->components > 1: whole(r->wide); r->components > 1: whole(r->sums))
)
{
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(r->pixels); r->components > 1: whole(r->wide); r->components > 1: whole(r->sums))
		finish_pixels(r, r->rows + i, r->pixels + i * r->pixel_stride);
}

/* These go through the filter. */
static void
filter_rows(const JpegReader *r, Image *img, int n)
PROMISE(
	FOR_SIZES(r) FOR_COLUMNS(r)
	needs(READER_ROWS(r)) needs(READER_COLORS(r))
	needs(r->row < r->down && n >= 1 && n <= RING && n <= MOST_SAMPLES - r->rows)
	needs(object(img, sizeof(*img)) && FRAME(img) && img->filter != NULL && READER_FILTER(r, img))
	writes(whole(img->frame), whole(r->pixels); r->components > 1: whole(r->wide); r->components > 1: whole(r->sums); FILTER_PARTS(1, img->filter))
	gives(FILTER_STATE(img->filter))
)
{
	filter_pixels(r, n);
	/* A proof needs to know that this is where the last one of them starts. */
	(void) line_start(n - 1, RING, r->pixel_stride);
	(void) product(RING, r->pixel_stride);
	resize_rows(img->filter, r->pixels, r->pixel_stride, n, img->frame);
}

/* The same for all rows up to `stop` */
static void
rows_to_filter(JpegReader *r, Image *img, int stop)
PROMISE(
	FOR_SIZES(r) FOR_COLUMNS(r)
	needs(READER_ROWS(r)) needs(READER_COLORS(r))
	needs(r->row < r->down && stop <= r->out_h)
	needs(object(img, sizeof(*img)) && FRAME(img) && img->filter != NULL && READER_FILTER(r, img))
	writes(r->rows, whole(img->frame), whole(r->pixels); r->components > 1: whole(r->wide); r->components > 1: whole(r->sums); FILTER_PARTS(1, img->filter))
	gives(r->rows >= 0 && r->rows <= MOST_SAMPLES && FILTER_STATE(img->filter))
)
{
	while (r->rows < stop)
	LOOP(
		writes(r->rows, whole(img->frame), whole(r->pixels); r->components > 1: whole(r->wide); r->components > 1: whole(r->sums);
			FILTER_PARTS(1, img->filter))
		keeps(r->rows >= 0 && r->rows <= MOST_SAMPLES && FILTER_STATE(img->filter))
		lessens(stop - r->rows)
	)
	{
		const int n = stop - r->rows < RING ? stop - r->rows : RING;
		filter_rows(r, img, n);
		r->rows += n;
	}
}

/* The samples of component i in the current row of MCUs, for pixels. enlarge()
 * also needs the row above them. */
static void
finish_samples(const JpegReader *r, int i)
PROMISE(
	FOR_SIZES(r)
	needs(READER_ROWS(r))
	needs(i >= 0 && i < r->components && r->row < r->down)
	writes(whole(r->samples))
)
{
	const Component *const c = &r->component[i];
	uint8_t *const above = sample_row(r, c, 0);
	if (r->row && r->behind)
		memmove(above, sample_row(r, c, c->v << c->scale), c->sample_stride);
	inverse_mcus(r, i, r->row, 1);
	if (!r->row)
		memmove(above, sample_row(r, c, 1), c->sample_stride);
}

/* In promises: what a row of MCUs changes in the memory for pixels */
#define PICTURE_CHANGES(r, img) whole((r)->samples), whole((img)->frame); IF_ANY((r)->wide); IF_ANY((r)->sums); IF_ANY((r)->pixels); \
	FILTER_PARTS(1, (img)->filter)

/* Turn a row of MCUs into pixels. If colors are interpolated between rows,
 * the last one has to wait for the next MCUs. */
static void
finish_picture(JpegReader *r, Image *img)
PROMISE(
	FOR_SIZES(r) FOR_COLUMNS(r)
	needs(READER_ROWS(r)) needs(READER_COLORS(r))
	needs(r->row < r->down)
	needs(object(img, sizeof(*img)) && FRAME(img) && READER_PIXELS(r, img))
	writes(r->rows, PICTURE_CHANGES(r, img))
	gives(r->rows >= 0 && r->rows <= MOST_SAMPLES && (img->filter == NULL || FILTER_STATE(img->filter)))
)
{
	for (int i = 0; i < r->components; i++)
	COUNTS(i, r->components, whole(r->samples))
		finish_samples(r, i);
	const int stop = (r->row + 1) * r->lines - !!r->behind;
	if (img->filter)
		rows_to_filter(r, img, r->row + 1 < r->down && stop < r->out_h ? stop : r->out_h);
	else
		rows_to_frame(r, img, r->row + 1 < r->down && stop < r->out_h ? stop : r->out_h);
}

/* All rows of MCUs up to `stop` */
static void
finish_picture_rows(JpegReader *r, Image *img, int stop)
PROMISE(
	FOR_SIZES(r) FOR_COLUMNS(r)
	needs(READER_ROWS(r)) needs(READER_COLORS(r))
	needs(stop <= r->down)
	needs(object(img, sizeof(*img)) && FRAME(img) && READER_PIXELS(r, img))
	writes(FIELDS(r, row, rows), PICTURE_CHANGES(r, img))
	gives(r->row == (stop > before(r->row) ? stop : before(r->row)) && r->rows >= 0 && r->rows <= MOST_SAMPLES)
	gives(img->filter == NULL || FILTER_STATE(img->filter))
)
{
	for (; r->row < stop; r->row++)
	LOOP(
		writes(FIELDS(r, row, rows), PICTURE_CHANGES(r, img))
		keeps(r->row >= 0 && r->rows >= 0 && r->rows <= MOST_SAMPLES && (img->filter == NULL || FILTER_STATE(img->filter)))
		keeps(r->row >= entered(r->row) && (r->row <= stop || r->row == entered(r->row)))
		lessens(stop - r->row)
	)
		finish_picture(r, img);
}

/* In promises: plane p is made of component i. */
#define FOR_PLANE(r, i, p) \
	FOR_SIZES(r) \
	needs(READER_ROWS(r)) \
	needs((i) >= 0 && (i) < 3 && (i) < (r)->components) \
	needs(PLANE(p) && PLANE_OUT(p) && (p)->from == (r)->component[i].width && (p)->y.from == (r)->component[i].height) \
	writes((r)->first_row[i], whole((r)->samples), whole((p)->out); PLANE_PARTS(1, p)) \
	gives(PLANE_STATE(p))

/* Reduce the samples of a component in a row of MCUs. */
static void
finish_plane(JpegReader *r, int i, Plane *p, int row)
PROMISE(FOR_PLANE(r, i, p) needs(row >= 0 && row < r->down))
{
	const Component *const c = &r->component[i];
	const int lines = c->v * c->size, from = row * lines, to = from + lines < c->height ? from + lines : c->height;
	const int next = plane_next(p), room = c->room;
	int top = r->first_row[i];
	/* None of this ever happens. */
	if (room < lines || room >= 1 << 15 || top < 0 || top > next || top > from || from > c->height || from - top > room ||
		c->sample_begin > r->sample_room || product(room + 1, c->sample_stride) > r->sample_room - c->sample_begin)
		return;
	uint8_t *const samples = r->samples + c->sample_begin;
	if (from + lines - top > room) {
		/* Move the rows which are still necessary to the start of the memory. */
		const int gone = (next < from ? next : from) - top;
		top += gone;
		if (from + lines - top > room)
			return;
		memmove(samples, samples + lines_start(gone, from - top, room + 1, c->sample_stride), product(from - top, c->sample_stride));
		r->first_row[i] = top;
	}
	inverse_mcus(r, i, row, from - top);
	(void) lines_start(0, to - top + 1, room + 1, c->sample_stride);
	plane_rows(p, samples, c->sample_stride, top, to);
}

/* The next rows of MCUs up to `stop` */
static void
finish_plane_rows(JpegReader *r, int i, Plane *p, int stop)
PROMISE(FOR_PLANE(r, i, p) needs(stop >= 0 && stop <= r->down))
{
	for (int row = r->row; row < stop; row++)
	LOOP(
		writes(row, r->first_row[i], whole(r->samples), whole(p->out); PLANE_PARTS(1, p))
		keeps(row >= 0 && PLANE_STATE(p))
		lessens(stop - row)
	)
		finish_plane(r, i, p, row);
}

/* All of them, and count the rows that are complete. */
static void
finish_planes(JpegReader *r, const Image *img, int stop)
PROMISE(
	FOR_SIZES(r)
	needs(READER_ROWS(r) && r->components != 2 && stop >= 0 && stop <= r->down)
	needs(object(img, sizeof(*img)) && img->planes != NULL && PLANES(img)) needs(READER_PLANES(r, img))
	writes(FIELDS(r, row, first_row), whole(r->samples), whole(img->planes); PLANE_PARTS(1, r->plane[0]); PLANE_PARTS(1, r->plane[1]); PLANE_PARTS(1, r->plane[2]))
	gives(PLANES_STATE(r))
	gives(r->row == stop && r->rows >= 0 && r->rows <= MOST_SAMPLES)
)
{
	(void) img;
	const Component *const luma = &r->component[0];
	finish_plane_rows(r, 0, r->plane[0], stop);
	if (r->components > 1) {
		finish_plane_rows(r, 1, r->plane[1], stop);
		finish_plane_rows(r, 2, r->plane[2], stop);
	}
	const int rows = stop * (luma->v * luma->size);
	r->rows = rows < luma->height ? rows : luma->height;
	r->row = stop;
}

/* Turn the next rows of MCUs into rows of the result.
 * Proof: cases FOR_PLANES */
STEP void
finish_until(JpegReader *r, Image *img, int stop)
PROMISE(
	needs(object(r, sizeof(*r)) && object(img, sizeof(*img)))
	needs(READER_ROWS(r)) needs(READER_RESULT(r, img))
	writes(RESULT_CHANGES(r, img))
	gives(RESULT_STATE(r, img))
	gives(!CAN_FINISH_AT(r, img, before) || CAN_FINISH(r, img))
	gives(r->row == (CAN_FINISH_AT(r, img, before) && before(r->row) < stop && stop <= r->down ? stop : before(r->row)))
)
{
	/* The sizes always fit. */
	if (stop <= r->row || stop > r->down || r->components == 2 || !sizes_fit(r))
		return;
	if (img->planes)
		finish_planes(r, img, stop);
	else if (columns_fit(r))
		finish_picture_rows(r, img, stop);
}

/* ---- Scans ---- */

/* What is always true about where a scan is. read_scan() looks at it once more
 * when it starts, together with SCAN_FITS and PART_FITS. */
#define SCAN_POSITION(s) (((s)->x >= 0) & ((s)->x < (s)->across) & ((s)->y >= 0) & ((s)->down >= 1) & ((s)->down <= MOST_SAMPLES) & \
	((s)->interval >= 0) & ((s)->interval < 1 << 16) & ((s)->left >= 0) & ((s)->left <= (s)->interval))
#define IF_SO(...) gives(!returned || (__VA_ARGS__))
#define AND_FIT(...) && (__VA_ARGS__)
#define ALL_FIT(s) (SCAN_FITS(s) && SCAN_POSITION(s) && BITS(&(s)->bits) PARTS_FIT(s, AND_FIT))
/* What was loaded is another fact after these changes, see REGISTER_SAID. */
#if defined(SCAN_SAYS) && defined(CLOSED_TABLES)
#define BYTES_CHANGE , register_says, bytes_say
#else
#define BYTES_CHANGE
#endif
/* The bytes themselves stay. (prove.mjs has to see SCAN_MEANS in each promise.) */
#define BYTES_STAY(s) needs(BYTES_SAID((s)->bits.bytes, (s)->bits.end)) gives(BYTES_SAID((s)->bits.bytes, (s)->bits.end))
/* In jpeg-scan.c, where the program for the bytes of a scan is, and the one for its blocks: at the same bit as the reader, */
#define SCAN_THERE(s, clause) \
	clause(SCAN_KNOWN(said_scan.at == (s)->pos && (s)->pos >= 1 && said_scan.status == ((s)->bits.over ? SCAN_MARKER : SCAN_READING))) \
	clause(BYTES_SAID((s)->bits.bytes, (s)->bits.end)) \
	clause(WALK_STATUS && WALK_KNOWN(WALK_BEFORE(&(s)->bits))) \
	clause(WALK_KNOWN((s)->bits.over || (s)->bits.at >= (s)->bits.end || (!(s)->bits.bits && !(s)->bits.count))) \
	clause(WALK_KNOWN(REGISTER_SAID(&(s)->bits)))
/* and at the same MCU, with the same sums, and as many MCUs in front of the next restart marker */
#define SCAN_FOLLOWED(s, clause) SCAN_THERE(s, clause) \
	clause(WALK_KNOWN(!said_walk.part && said_walk.x == (s)->x && said_walk.y == (s)->y && WALK_SUMS((s)->last_dc))) \
	clause(WALK_KNOWN((s)->interval ? said_walk.done == (s)->interval - (s)->left : said_walk.done >= 0 && (uint32_t) said_walk.done <= ((uint32_t) (s)->y << 14) + (uint32_t) (s)->x))

/* Proof: unwind scan_fits.0:11 */
INLINE int
scan_fits(const Scan *s)
PROMISE(
	needs(object(s, sizeof(*s)))
	writes()
	IF_SO(SCAN_FITS(s)) IF_SO(SCAN_POSITION(s)) IF_SO(BITS(&s->bits)) PARTS_FIT(s, IF_SO)
	gives(!ALL_FIT(s) || returned == 1)
)
{
	if (!(SCAN_FITS(s) & SCAN_POSITION(s)) || !BITS(&s->bits))
		return 0;
	for (int i = 0; i < s->parts; i++)
		if (!PART_FITS(s, i))
			return 0;
	return 1;
}

/* Fill the tables of a slot, if they are needed. In promises: those that were there stay right.
 * Proof: z3; separate */
INLINE void
fill_dc(int slot, Tables *t, const Codes *dc, int needed, int progressive, int low, uint32_t blocks)
PROMISE(
	needs(object(t, sizeof(*t)) && object(dc, sizeof(*dc)) && low >= 0 && low <= 13 && slot >= 0 && slot < 4) needs(points(said_fill.t, t) && points(said_fill.dc, dc))
	needs(!said_fill.usual || (!progressive && FILL_CODES && FILL_THERE(said_fill.had, NEEDS_DC, FILL_DC)))
	writes(bytes(t->dc, sizeof(t->dc)) ALSO(dc_says); progressive: bytes(t->ac, sizeof(t->ac)), whole(scan_steps) ALSO(ac_says))
	gives(!said_fill.usual || FILL_THERE(said_fill.had | needed, NEEDS_DC, FILL_DC))
)
{
	if (needed & NEEDS_DC) {
		dc_table(t->dc, dc);
		/* A scan with nothing else has room for a table with values. */
		if (progressive) {
			ac_table(t->ac, dc, low, 0, 0);
			pair_table(scan_pairs[slot], t->ac, low, blocks);
		}
	}
}

/* Proof: z3; separate */
INLINE void
fill_ac(Tables *t, const Codes *ac, int needed, int progressive, int low, int high, uint32_t blocks)
PROMISE(
	needs(object(t, sizeof(*t)) && object(ac, sizeof(*ac)) && low >= 0 && low <= 13)
	needs(points(said_fill.t, t) && points(said_fill.ac, ac))
	needs(!said_fill.usual || (!progressive && !low && !high && FILL_CODES && FILL_THERE(said_fill.had, NEEDS_AC, FILL_AC)))
	writes(bytes(t->ac, sizeof(t->ac)), whole(scan_steps) ALSO(ac_says))
	gives(!said_fill.usual || FILL_THERE(said_fill.had | needed, NEEDS_AC, FILL_AC))
)
{
	if (needed & NEEDS_AC)
		ac_table(t->ac, ac, low, progressive, high);
	if (needed & NEEDS_AC && progressive) {
		if (high)
			fine_table(t->ac, blocks);
		else
			rough_table(t->ac, blocks);
	}
}

/* Proof: z3; separate */
INLINE void
fill_skip(Tables *t, const Codes *ac, int needed)
PROMISE(
	needs(object(t, sizeof(*t)) && object(ac, sizeof(*ac))) needs(points(said_fill.t, t) && points(said_fill.ac, ac))
	needs(!said_fill.usual || (FILL_CODES && FILL_THERE(said_fill.had, NEEDS_SKIP, FILL_SKIP)))
	writes(bytes(t->skip, sizeof(t->skip)), whole(short_skips) ALSO(skip_says))
	gives(!said_fill.usual || FILL_THERE(said_fill.had | needed, NEEDS_SKIP, FILL_SKIP))
)
{
	if (needed & NEEDS_SKIP)
		skip_table(t->skip, ac);
}

/* Proof: closed-tables */
static void
fill_tables(int slot, const Codes *dc, const Codes *ac, int needed, int progressive, int low, int high, uint32_t blocks)
PROMISE(
	needs(object(dc, sizeof(*dc)) && object(ac, sizeof(*ac)) && low >= 0 && low <= 13 && slot >= 0 && slot < 4)
	needs(points(said_fill.t, &shared[slot]) && points(said_fill.dc, dc) && points(said_fill.ac, ac))
	needs(needed >= 0 && needed < 8 && said_fill.had >= 0 && said_fill.had < 8)
	needs(!said_fill.usual || (!progressive && !low && !high && FILL_RIGHT))
	writes(bytes(&shared[slot & 3], sizeof(Tables)), whole(short_skips), whole(scan_steps), said_fill.had ALSO(FILL_SAYS) ALSO(shared_say[slot & 3]))
	gives(said_fill.had == (before(said_fill.had) | needed))
	gives(!said_fill.usual || FILL_RIGHT)
)
{
	Tables *const t = &shared[slot];
	fill_dc(slot, t, dc, needed, progressive, low, blocks);
	fill_ac(t, ac, needed, progressive, low, high, blocks);
	fill_skip(t, ac, needed);
	SAYS_FILLED(needed);
}

/* Fill those that are needed for part i. Proof: closed-tables */
INLINE void
fill_part(const Scan *s, int i, int needed, int progressive)
PROMISE(
	needs(object(s, sizeof(*s)) && SCAN_FITS(s) && i >= 0 && i < s->parts) needs(PART_FITS(s, i)) needs(object(s->codes, MOST_CODES * sizeof(Codes)))
	needs(needed >= 0 && needed < 8 && SLOT_THERE(s, i) >= 0 && SLOT_THERE(s, i) < 8)
	needs(!CHECKED_SCAN(s, progressive) || (SLOT_HERE(s, i) && SLOT_FACT(s, i, SLOT_CODED) && SLOT_FACT(s, i, TABLES_OF)))
	writes(bytes(&shared[s->part[i].slot & 3], sizeof(Tables)), whole(short_skips), whole(scan_steps), said_fill, SLOT_THERE(s, i) ALSO(shared_say[s->part[i].slot & 3]) ALSO(FILL_SAYS))
	gives(SLOT_THERE(s, i) == (before(SLOT_THERE(s, i)) | needed))
	gives(!CHECKED_SCAN(s, progressive) || SLOT_FACT(s, i, TABLES_OF))
)
{
	const Part *const p = &s->part[i];
	SAYS_FILL(s, i, CHECKED_SCAN(s, progressive));
	fill_tables(p->slot, &s->codes[p->dc], &s->codes[p->ac], needed, progressive, s->low, s->high,
		(uint32_t) s->across * (uint32_t) s->down);
	SAYS_FULL(s, i);
}

/* In promises: the lists of tables here and in the program are the same. */
#define SAME_SLOTS(done) ((done)[0] == said_there[0] && (done)[1] == said_there[1] && (done)[2] == said_there[2] && (done)[3] == said_there[3] && \
	(done)[0] < 8 && (done)[1] < 8 && (done)[2] < 8 && (done)[3] < 8)

/* Proof: closed-tables */
STEP void
build_tables(const Scan *s, int progressive)
PROMISE(
	SCAN(s)
	needs(object(s->codes, MOST_CODES * sizeof(Codes)))
	needs(!CHECKED_SCAN(s, progressive) || SCAN_CODED(s))
	writes(TABLES_WRITTEN)
	gives(!CHECKED_SCAN(s, progressive) || SCAN_BUILT(s))
)
{
	uint8_t done[4] = { 0 };
	SAYS_NO_TABLES(s);
	for (int i = 0; i < s->parts; i++)
	LOOP(
		writes(i, whole(done), whole(shared), whole(short_skips), whole(scan_steps), TABLES_SAID)
		keeps(i >= 0 && i <= s->parts && SLOTS_KNOWN(s, i) && SAME_SLOTS(done))
		keeps(!CHECKED_SCAN(s, progressive) || (SLOTS_RIGHT(s) && PARTS_BUILT(s, i)))
		lessens(s->parts - i)
	)
	{
		const Part *const p = &s->part[i];
		int needed = !s->first && !s->high ? NEEDS_DC : 0;
		if (s->last)
			needed |= (p->scale || progressive ? NEEDS_AC : 0) | (p->scale < 3 && !progressive ? NEEDS_SKIP : 0);
		SAYS_SLOT(s, i, CHECKED_SCAN(s, progressive));
		fill_part(s, i, needed & ~done[p->slot], progressive);
		done[p->slot] |= needed;
	}
	numbers.shared = s->tables;
}

/* In promises: this is true if nothing is wrong with the data. */
#define UNLESS_WRONG(...) gives(returned || (__VA_ARGS__))

/* In promises: this is what a new row changes in the parts. */
#define PART_ROWS(s) (s)->part[0].row, (s)->part[1].row, (s)->part[2].row, (s)->part[3].row, (s)->part[4].row, \
	(s)->part[5].row, (s)->part[6].row, (s)->part[7].row, (s)->part[8].row, (s)->part[9].row

/* A single sequential scan uses one row of MCUs at a time. The leftmost block
 * of each component row clears it for all the MCUs. A block of just one mean
 * has no AC levels to clear. */
anything(any_row_byte);
#define PART_ROW_START(c, p) ((c).begin + (size_t) (p).y * (p).row_bytes)
#define COMPONENT_ROW(r, s, c, p) ( \
	((r)->buffered || (r)->lossless || PART_ROW_START(c, p) > (s)->room - (p).row_bytes || (p).row == PART_ROW_START(c, p)) && \
	((p).x || !(p).scale || (c).seen != (s)->number || (size_t) any_row_byte >= (p).row_bytes || !(s)->coefficients[(p).row + (size_t) any_row_byte]))
#define ROWS_CLEAR(r, s, n) whichever(any_scan_part, n, COMPONENT_ROW(r, s, \
	(r)->component[PART_AT(s, any_scan_part).component & 3], PART_AT(s, any_scan_part)))

/* Prepare the next row of MCUs. */
static void
start_row(const JpegReader *r, Scan *s)
PROMISE(
	needs(object(r, sizeof(*r)))
	SCAN(s) SCAN_OUTPUT(s)
	writes(PART_ROWS(s), whole(s->coefficients))
	PARTS_FIT(s, gives)
	gives(ROWS_CLEAR(r, s, s->parts))
)
{
	for (int i = 0; i < s->parts; i++)
	LOOP(
		writes(i, PART_ROWS(s), whole(s->coefficients))
		keeps(i >= 0 && i <= s->parts) PARTS_FIT(s, keeps)
		keeps(ROWS_CLEAR(r, s, i))
		lessens(s->parts - i)
	)
	{
		Part *const p = &s->part[i];
		const Component *const c = &r->component[p->component];
		/* The rows of blocks in memory which precede those of these MCUs */
		const size_t above = r->buffered ? (size_t) s->y * (s->parts > 1 ? c->v : 1) - (size_t) r->base * c->v : r->lossless ? (s->y & 1) * c->v : 0;
		p->row = row_at(s->room, c->begin, p->row_bytes, above + p->y);
		/* Only coefficients other than zero are stored. If there are only averages, the
		 * usual ones all are. But nothing comes behind the last MCU, and inverse_1() has
		 * to find something weak there. */
		if (!p->x && c->seen == s->number) {
			const size_t n = p->scale || r->progressive || p->row_bytes < 16 ? p->row_bytes : 16;
			memset(row_of(s, p) + p->row_bytes - n, 0, n);
		}
	}
}

/* The place of the second byte of the next marker, or the end if there is none */
static size_t
find_marker(const uint8_t *data, size_t pos, size_t size)
PROMISE(needs(object(data, size) && pos <= size) writes() gives(returned >= pos && returned <= size))
{
	int last = 0;
	while (pos < size && !(last == 0xff && data[pos] && data[pos] != 0xff))
	LOOP(writes(pos, last) keeps(pos >= entered(pos) && pos <= size) lessens(size - pos))
		last = data[pos++];
	return pos;
}

/* Fetch more of the scan. Meaning: z3; known-bytes */
INLINE void
fetch_more(Scan *s, const Image *img)
PROMISE(
	needs(object(s, sizeof(*s)) && BITS(&s->bits) && !s->bits.over && object(s->bits.bytes, INPUT_ROOM))
	needs(object(img, sizeof(*img)) && object(img->src, img->len) && s->pos <= img->len)
	writes(s->pos, FIELDS(&s->bits, at, over), whole(s->bits.bytes))
	gives(BITS(&s->bits) && s->bits.at == INPUT_TOP && s->pos >= before(s->pos) && s->pos <= img->len && (!s->bits.over || s->pos < img->len))
	SCAN_MEANS(
		needs(SCAN_NUMBERS(img->len)) SCAN_THERE(s, needs)
		writes(SCAN_READS BYTES_CHANGE)
		gives(SCAN_NUMBERS(img->len) && (before(said_scan.status) != SCAN_WRONG || said_scan.status == SCAN_WRONG))
		SCAN_THERE(s, gives)
		gives(s->bits.over || s->bits.at >= s->bits.floor || SCAN_ONLY_FF(img->src, s->pos, img->len))
	)
)
{
	bits_fetch(&s->bits, img->src, &s->pos, img->len);
}

/* Read what follows a restart marker, whose second byte is the next one. b: the bits of the scan. Meaning: z3; known-bytes */
INLINE void
pass_marker(Scan *s, Bits *b, const Image *img)
PROMISE(
	needs(object(s, sizeof(*s)) && object(s->bits.bytes, INPUT_ROOM) && s->interval >= 1 && s->interval < 1 << 16) needs(points(b, &s->bits))
	needs(object(img, sizeof(*img)) && object(img->src, img->len) && s->pos < img->len && (img->src[s->pos] & 0xf8) == 0xd0)
	writes(s->pos, s->left, s->ends, s->fresh, bytes(s->last_dc, sizeof(s->last_dc)), FIELDS(&s->bits, bits, over), SAID_IN_ROWS)
	gives(BITS(&s->bits) && s->pos == before(s->pos) + 1 && s->left == s->interval)
	SCAN_MEANS(
		needs(SCAN_NUMBERS(img->len) && SCAN_KNOWN(said_scan.status == SCAN_MARKER && said_scan.at == s->pos))
		needs(WALK_STATUS && WALK_KNOWN(!said_walk.part && said_walk.done == s->interval && said_walk.x == s->x && said_walk.y == s->y))
		writes(said_scan BYTES_CHANGE)
		gives(SCAN_NUMBERS(img->len) && (before(said_scan.status) != SCAN_WRONG || said_scan.status == SCAN_WRONG) && WALK_STAYS(before, 1))
		SCAN_FOLLOWED(s, gives)
	)
)
{
	(void) img;
	SAYS_RESTART(s, img);
	s->pos++;
	bits_start(b);
	s->left = s->interval;
	s->ends = 0;
	s->fresh = 1;
	memset(s->last_dc, 0, sizeof(s->last_dc));
}

/* Check that the data ends here. Some cameras write a few bytes too many, which mean
 * nothing. Then the next byte is the second one of a marker. Meaning: z3; known-bytes */
static int
at_marker(Scan *s, const Image *img)
PROMISE(
	needs(object(s, sizeof(*s)) && BITS(&s->bits) && object(s->bits.bytes, INPUT_ROOM))
	needs(object(img, sizeof(*img)) && object(img->src, img->len) && s->pos <= img->len)
	writes(s->pos, FIELDS(&s->bits, bits, over), whole(s->bits.bytes))
	gives(BITS(&s->bits) && s->pos <= img->len && (returned || (s->pos >= 1 && s->pos < img->len)))
	SCAN_MEANS(
		needs(SCAN_NUMBERS(img->len)) SCAN_THERE(s, needs) needs(WALK_KNOWN(WALK_AT_END(s)))
		writes(said_scan, said_walk.status, said_walk.lost BYTES_CHANGE)
		gives(SCAN_NUMBERS(img->len) && (before(said_scan.status) != SCAN_WRONG || said_scan.status == SCAN_WRONG) && WALK_STAYS(before, s->coding != ARITHMETIC_CODES))
		SCAN_THERE(s, UNLESS_WRONG)
		gives(returned ? said_walk.status == WALK_WRONG : SCAN_KNOWN(said_scan.status == SCAN_MARKER))
	)
)
{
	Bits *const b = &s->bits;
	if (s->coding == ARITHMETIC_CODES) {
		SAYS_LOST(s);
		s->pos = find_marker(img->src, s->pos, img->len);
		return s->pos < 1 || s->pos >= img->len ? 422 : 0;
	}
	if (!b->over)
		fetch_more(s, img);
	if (!b->over) {
		if (b->at < b->floor) {
			SAYS_BROKEN(s, BROKEN_FILE(img));
			return JPEG_MORE;
		}
		/* There is so much that no marker was found yet. */
		SAYS_BROKEN(s, BROKEN_REST(s));
		s->pos = find_marker(img->src, s->pos, img->len);
		if (s->pos < img->len)
			return s->pos ? 0 : 422;
		/* Next time, begin with the last byte. What was loaded doesn't end there, and
		 * lane_rows() would look for its start at a wrong place. */
		s->pos -= s->pos > 0;
		bits_start(b);
		return JPEG_MORE;
	}
	/* Behind the zeros that follow the data, there can be something of another picture. */
	if (bits_left(b) < 0 || s->pos < 1 || s->pos >= img->len) {
		SAYS_BROKEN(s, BROKEN_BITS);
		return 422;
	}
	return 0;
}

#ifdef CBMC
#include "proofs/memory/jpeg-before.h"
#endif

/* The place in the file that is n bytes of a scan's data in front of `end`. first: where
 * this data starts. marker: whether to go in front of a restart marker that is there. */
static size_t
place_before(const uint8_t *data, size_t first, size_t end, uint32_t n, int marker only_proof(, JpegBack *back))
PROMISE(
	needs(object(data, end) && object(back, sizeof(*back)))
	needs(first == back->first && end == back->stop && n == back->behind && !!marker == back->marker)
	writes(back->resume)
	gives(returned <= end && returned == back->resume)
)
{
	size_t pos = end;
	only_proof(__CPROVER_assert(pos == back->stop, "the backward search starts at the end of the bytes");)
	while (n && pos > first)
	LOOP(writes(n, pos) keeps(pos <= end) lessens(pos))
	{
		only_proof(__CPROVER_assert(n && pos > first, "the backward search still has a byte to find");)
		only_proof(const size_t previous = pos; const uint32_t left = n;)
		pos--;
		/* 0xff is data only with a zero behind it. */
		n -= data[pos] == 0xff ? pos + 1 < end && !data[pos + 1] : pos == first || data[pos - 1] != 0xff;
		only_proof(__CPROVER_assert(pos == previous - 1 && n == left - jpeg_before_byte(data, first, end, pos),
			"the backward search takes one file byte and counts only payload");)
	}
	only_proof(__CPROVER_assert(!n || pos <= first, "the backward search stops at the requested byte or the start");)
	only_proof(back->resume = jpeg_before_resume(data, first, pos, marker);)
	return marker && pos > first && pos - first > 1 && data[pos - 2] == 0xff && data[pos - 1] ? pos - 2 : pos;
}

/* How much longer the lanes took for some blocks than the usual way would have,
 * in units of 1/64 nanosecond. The numbers are from measurements of many files. */
static int
lanes_loss(int scale, uint32_t blocks, uint32_t bits)
PROMISE(needs(scale >= 0 && scale <= 3) writes())
{
	static const struct { uint32_t round, repeated, odd, bit; int block; } time[4] = {
		{ 1500, 3000, 0, 26, 520 }, { 1560, 3700, 0, 23, 640 }, { 1950, 6200, 720, 39, 740 }, { 2350, 3200, 330, 45, 530 },
	};
	return time[scale].round * lanes.rounds + time[scale].repeated * lanes.repeated + time[scale].odd * lanes.odd -
		time[scale].bit * bits - time[scale].block * blocks;
}

/* The memory that the lanes need for a scan. scale: of its largest blocks */
INLINE void
lanes_for(int scale)
{
	/* Values take more time for all blocks. Without them, small blocks are read
	 * once more, but only at their start. */
	lanes.values = scale < 2 ? 0 : scale == 2 ? 32 : 64;
	only_proof(FORGET_WIDTH();)
	lanes.room = list_start(LANES) + LIST_ROOM;
}

/* The bytes of the three blocks of memory that they need: for lists, for slots
 * or for tables with the first few coefficients, and for steps. Each of these
 * starts at a multiple of SLOT. */
#define LANES_NEED(i) ((i) == 0 ? lanes.room * sizeof(uint64_t) : (i) == 2 ? STEPS_BYTES(!!lanes.values) : \
	lanes.values ? (lanes.room + 2) * SLOT : 2 * sizeof(Few))
INLINE size_t
lanes_bytes(int i)
{
	return SLOT + LANES_NEED(i);
}

/* Give them the memory of a reader. Returns 0 if there isn't enough. */
INLINE int
lanes_place(const JpegReader *r)
{
	uint8_t *const lists = r->lane_memory[0], *const slots = r->lane_memory[1], *const steps = r->lane_memory[2];
	if (!lists || !slots || !steps || r->lane_size[0] < lanes_bytes(0) || r->lane_size[1] < lanes_bytes(1) || r->lane_size[2] < lanes_bytes(2))
		return 0;
	lane_lists = (uint64_t *) (lists + to_slot(lists));
	lane_slots = slots + to_slot(slots);
	lane_few = (Few *) lane_slots;
	lane_steps = (uint32_t *) (steps + to_slot(steps));
	only_proof(FORGET_STEPS();)
	return 1;
}

INLINE int
largest_scale(const Scan *s)
PROMISE(needs(object(s, sizeof(*s))) writes() gives(returned >= 0 && returned <= 3))
{
	int scale = 0;
	for (int i = 0; i < s->parts && i < MOST_PARTS; i++)
	LOOP(writes(i, scale) keeps(i >= 0 && i <= MOST_PARTS && scale >= 0 && scale <= 3) lessens(MOST_PARTS - i))
		scale = larger(scale, s->part[i].scale & 3);
	return scale;
}

/* Whether this many bytes are enough for them, and what is between restart
 * markers */
INLINE int
lanes_help(const Scan *s, const Image *img, size_t size)
{
	return !img->careful && size >= (size_t) lane_limits.bytes &&
		(!s->interval || (uint32_t) s->interval * (uint32_t) s->parts >= (uint32_t) lane_limits.interval);
}

/* In promises: what filling the tables of the lanes needs and writes */
#define FOR_TABLES(s) \
	SCAN(s) \
	needs(lanes.parts == (s)->parts && LANE_LISTS && LANE_STEPS && LANE_CODES && (lanes.values || (lanes.room == MOST_NUMBERS && object(lane_few, 2 * sizeof(Few))))) \
	needs(ONE_LANES_WIDTH && (!said_sure || (PARTS_SHARE(s) && SLOT_CODES)))
#define TABLES_FILLED bytes(lanes.dc, sizeof(lanes.dc)), bytes(lanes.ac, sizeof(lanes.ac)), bytes(lanes.tables, sizeof(lanes.tables)), whole(lane_single), whole(lane_lists), LANE_SEEN, whole(lane_steps), \
	whole(said_built), whole(said_singled), whole(said_ones) ALSO(tables_say) ALSO(codes_say) ALSO(slots_say) ALSO(singled_say) ALSO(ready_say)
/* Those of the first n parts are there. */
#define LANE_TABLES_THERE(s, n) (!said_sure || (PARTS_LISTED(n) && PARTS_THERE(s, n) && SLOTS_BUILT(LANES_WIDE)))

/* Fill the tables of a slot for blocks of 2 x 2 coefficients. Its codes have these numbers. */
INLINE void
slot_few(int slot, int first, int others)
PROMISE(
	needs(LANE_LISTS && LANE_CODES && lanes.room == MOST_NUMBERS && object(lane_few, 2 * sizeof(Few)))
	needs(slot >= 0 && slot < 2 && first >= 0 && first < AC && others >= AC && others < MOST_CODES)
	writes(whole(lane_few), whole(lane_lists), LANE_SEEN)
)
{
	const Codes *const dc = &lane_codes[first], *const ac = &lane_codes[others];
	Few *const few = &lane_few[slot];
	SAYS_ONE();
	few_steps(few->next, ac, lane_lists);
	SAYS_ONE();
	few_next_codes(few->code, ac);
	few_first_bits(few->dc, dc);
}

/* In promises: a slot of the lanes, and the numbers of its codes. All tables that were there before stay right. */
#define FOR_SLOT needs(LANE_STEPS && LANE_CODES && ONE_LANES_WIDTH && slot >= 0 && slot < 2 && ONE_SLOT(slot))
#define FIRST_CODES(first) needs(first >= 0 && first < AC && (!said_sure || said_slot[slot].dc == first))
#define OTHER_CODES(others) needs(others >= AC && others < MOST_CODES && (!said_sure || said_slot[slot].ac == others))

/* What the lanes do with the next bits. Proof: any-tables; z3; separate; cases WIDE_TABLE SLOT_NUMBER */
INLINE void
slot_steps(int slot, int first, int others)
PROMISE(
	FOR_SLOT FIRST_CODES(first) OTHER_CODES(others)
	needs(!said_sure || (SLOT_CODES && SLOTS_STEPPED(LANES_WIDE)))
	writes(LANE_SEEN, whole(lane_steps), said_built[slot] ALSO(tables_say) ALSO(slots_say))
	gives(said_built[slot] == 1 && (!said_sure || SLOTS_STEPPED(LANES_WIDE)))
)
{
	KNOW_SLOT(slot);
	const Codes *const dc = &lane_codes[first], *const ac = &lane_codes[others];
	const int wide = !!lanes.values;
	uint32_t *const steps = lane_steps + ENTRIES(slot * 4 * TABLE);
	SAYS_ONE();
	if (wide)
		wide_steps(steps, dc, ac);
	else
		narrow_steps(steps, dc, ac);
	SAYS_BUILT(slot);
}

/* The changes of first coefficients, which are behind the narrow tables. Proof: any-tables; z3; separate; cases SLOT_NUMBER */
INLINE void
slot_changes(int slot, int first)
PROMISE(
	FOR_SLOT FIRST_CODES(first)
	needs(!lanes.values && (!said_sure || SLOTS_STEPPED(0)))
	writes(whole(lane_steps), LANE_SEEN ALSO(tables_say) ALSO(slots_say))
	gives(!said_sure || SLOTS_STEPPED(0))
)
{
	KNOW_SLOT(slot);
	SAYS_ONE();
	first_changes((int16_t *) (lane_steps + 8 * TABLE) + slot * TABLE, &lane_codes[first]);
}

/* The codes that a lane reads alone. Proof: any-tables; z3; separate; cases SLOT_NUMBER */
INLINE void
slot_singles(int slot, int others)
PROMISE(
	FOR_SLOT OTHER_CODES(others)
	needs(!said_sure || SLOTS_SINGLED)
	writes(whole(lane_single), said_singled[slot] ALSO(codes_say) ALSO(singled_say))
	gives(said_singled[slot] == 1 && (!said_sure || SLOTS_SINGLED))
)
{
	KNOW_SLOT(slot);
	single_codes(lane_single[slot], &lane_codes[others]);
	SAYS_SINGLED(slot);
}

/* Fill the tables of a slot. Its codes have these numbers. Proof: closed-tables; separate; cases WIDE_TABLE */
INLINE void
slot_tables(int slot, int first, int others, int scale)
PROMISE(
	FOR_SLOT FIRST_CODES(first) OTHER_CODES(others)
	needs(LANE_LISTS && (lanes.values || (lanes.room == MOST_NUMBERS && object(lane_few, 2 * sizeof(Few)))))
	needs(!said_sure || (SLOT_CODES && SLOTS_BUILT(LANES_WIDE)))
	writes(whole(lane_single), whole(lane_lists), LANE_SEEN, whole(lane_steps), said_built[slot], said_singled[slot] ALSO(tables_say) ALSO(codes_say) ALSO(slots_say) ALSO(singled_say);
		!lanes.values: whole(lane_few))
	gives(said_built[slot] == 1 && said_singled[slot] == 1 && (!said_sure || SLOTS_BUILT(LANES_WIDE)))
)
{
	slot_steps(slot, first, others);
	if (!lanes.values)
		slot_changes(slot, first);
	slot_singles(slot, others);
	if (scale == 1 && !lanes.values)
		slot_few(slot, first, others);
}

/* Fill the tables of the lanes for a part of an MCU. Parts with the same codes share them. Proof: closed-tables; separate; cases WIDE_TABLE */
INLINE void
part_tables(const Scan *s, int i, int scale)
PROMISE(
	FOR_TABLES(s)
	needs(i >= 0 && i < s->parts && LANE_TABLES_THERE(s, i))
	writes(TABLES_FILLED; !lanes.values: whole(lane_few))
	gives(LANE_TABLES_THERE(s, i + 1))
)
{
	const Part *const p = &s->part[i];
	lanes.dc[i] = p->dc;
	lanes.ac[i] = p->ac;
	lanes.tables[i] = p->slot;
	SAYS_ONES(i);
	if (i && p[-1].slot == p->slot)
		return;
	slot_tables(p->slot & 1, p->dc, p->ac, scale);
}

/* Fill the tables of the lanes. Proof: closed-tables; separate; cases WIDE_TABLE */
static void
lanes_tables(const Scan *s, int scale)
PROMISE(
	FOR_TABLES(s)
	writes(TABLES_FILLED, whole(lane_part), whole(lane_tables), whole(lane_masks); !lanes.values: whole(lane_few))
	gives(PARTS_FOLLOW)
	gives(!said_sure || (PARTS_THERE(s, s->parts) && SLOTS_BUILT(LANES_WIDE) && TABLES_KNOWN(LANES_WIDE) && CODES_KNOWN(LANES_WIDE)))
)
{
	SAYS_UNBUILT(LANES_WIDE);
	for (int i = 0; i < s->parts; i++)
	LOOP(
		writes(i, TABLES_FILLED; !lanes.values: whole(lane_few))
		keeps(i >= 0 && i <= s->parts)
		keeps(LANE_TABLES_THERE(s, i))
		lessens(s->parts - i)
	)
		part_tables(s, i, scale);
	lanes_ready();
	SAYS_TABLES(LANES_WIDE);
}


/* Where the blocks of a part are in n MCUs of a row, from the one at x on */
INLINE int16_t *
blocks_at(const Scan *s, int k, int x, int n)
PROMISE(
	needs(object(s, sizeof(*s)) && SCAN_FITS(s) && k >= 0 && k < s->parts) needs(PART_FITS(s, k)) SCAN_OUTPUT(s)
	needs(n >= 1 && n <= GROUP && x >= 0 && x < s->across && n <= s->across - x)
	writes()
	gives(within(s->coefficients, (uint8_t *) returned, s->coefficients + (s->room - BLOCKS_BYTES(n, s->part[k].step, s->part[k].scale))))
	gives(returned == LANE_ROW_BLOCK(s, k, x))
)
{
	const Part *const p = &s->part[k];
	(void) n;
	return block_in(row_of(s, p), p->scale, x * p->step + p->x);
}

/* For the next n MCUs of a row, which have their numbers in the lists from this
 * one on */
#define FOR_MCUS(s, from, n) \
	SCAN(s) SCAN_OUTPUT(s) \
	needs(!(s)->coding && (n) >= 1 && (n) <= GROUP && (s)->x >= 0 && (s)->x < (s)->across && (n) <= (s)->across - (s)->x) \
	needs(lanes.parts == (s)->parts && LANE_LISTS && LANE_CODES && (from) <= lanes.room - (n) * lanes.parts - 16)

/* Add the values which have more bits than their place in the slots.
 * Proof: separate; no-tables; parts 3 */
STEP void
large_blocks(const Scan *s, uint32_t from, int n only_proof(, LaneGroup *group))
PROMISE(
	FOR_MCUS(s, from, n)
	needs(lanes.values && LANE_SLOTS)
	needs(object(group, sizeof(*group)))
	writes(whole(s->coefficients), *group)
	gives(group->from == from && group->n == n && group->x == s->x && group->y == s->y)
)
{
	const int parts = lanes.parts, blocks = n * parts;
	only_proof(
		*group = (LaneGroup) { from, n, s->x, s->y };
		const unsigned watch = any_lift;
		const int wanted = watch < (unsigned) blocks && !(lane_lists[from + watch] & HIGH_PLAIN) && s->part[watch % parts].scale;
		int visits = 0;
	)
	for (int first = 0; first < blocks; first += 16)
	LOOP(
		writes(first, visits, whole(s->coefficients))
		keeps(first >= 0 && first < blocks + 16 && !(first & 15))
		keeps(visits == (wanted && watch < (unsigned) first))
		lessens(blocks + 16 - first)
	)
	{
		unsigned large = not_plain(lane_lists + from + first);
		if (blocks - first < 16)
			large &= (1 << (blocks - first)) - 1;
		for (; large; large &= large - 1)
		LOOP(
			writes(large, visits, whole(s->coefficients))
			keeps(large < 1 << 16 && (blocks - first >= 16 || large < 1 << (blocks - first)))
			keeps(!(large & ~entered(large)))
			keeps(visits == (wanted && watch < (unsigned) first + 16 && (watch < (unsigned) first || !(large & LIFT_BIT(watch)))))
			lessens(large)
		)
		{
			const int k = first + __builtin_ctz(large), part = k % parts;
			const int scale = s->part[part].scale;
			only_proof(Lift use = { 0 };)
			if (scale)
				large_values(from + k, part, blocks_at(s, part, s->x + k / parts, 1), scale only_proof(, &use));
			only_proof(
				const int which = first + __builtin_ctz(large), p = which % s->parts;
				__CPROVER_assert(use.scale == s->part[p].scale && (!use.scale || (use.number == from + which && use.part == p &&
					use.out == LANE_ROW_BLOCK(s, p, s->x + which / s->parts))), "a large level goes to its own block");
				visits += use.scale && use.number - from == watch;
			)
		}
	}
	only_proof(__CPROVER_assert(visits == wanted, "each non-plain block with AC levels is revisited once");)
}

/* Store the next n MCUs of a row. from: where their numbers are in the lists. Proof: values; separate; z3; parts 3 */
static void
mcus_to_row(Scan *s, uint32_t from, int n only_proof(, LaneGroup *group))
PROMISE(
	FOR_MCUS(s, from, n)
	needs(LANE_STEPS && (lanes.values ? LANE_SLOTS : object(lane_few, 2 * sizeof(Few))))
	needs(object(group, sizeof(*group)))
	writes(bytes(s->last_dc, sizeof(s->last_dc)), whole(s->coefficients), *group)
	gives(group->from == from && group->n == n && group->x == s->x && group->y == s->y)
)
{
	only_proof(
		*group = (LaneGroup) { from, n, s->x, s->y };
		LaneGroup lifted = {0};
		const unsigned channel = (unsigned) any_lane_mean & 3;
	)
	int16_t changes[GROUP * MOST_PARTS + 7];
	for (int i = 0; i < s->parts; i++)
	COUNTS(i, s->parts, whole(s->coefficients))
	{
		const Part *const p = &s->part[i];
		only_proof(SmallRow used = {0};)
		if (p->scale && lanes.values)
			slots_to_row(from + i, n, p->scale, blocks_at(s, i, s->x, n), p->step);
		else if (p->scale)
			read_few(from + i, n, &lane_few[p->slot & 1], &lane_codes[p->dc], &lane_codes[p->ac], (uint64_t *) blocks_at(s, i, s->x, n), p->step only_proof(, &used));
		only_proof(
			__CPROVER_assert(!p->scale || lanes.values ||
				(used.from == from + i && used.n == n && used.step == p->step && used.table == &lane_few[p->slot & 1] &&
				used.dc == &lane_codes[p->dc] && used.ac == &lane_codes[p->ac] &&
				(int16_t *) used.out == LANE_ROW_BLOCK(s, i, s->x)), "the small part gets its own codes and row");
			__CPROVER_assert(!p->scale || !lanes.values || !SLOT_VISIBLE(p->scale) || SLOT_COLUMN(n, p->step) % p->step ||
				COPIED_WAVE(LANE_ROW_BLOCK(s, i, s->x), n, p->scale, p->step) == SLOT_LEVEL(SLOT_ENTRY(from + i, n, p->step)),
				"the part copies each AC level from its own slot");
		)
	}
	if (lanes.values)
		large_blocks(s, from, n only_proof(, &lifted));
	only_proof(__CPROVER_assert(!lanes.values || (lifted.from == from && lifted.n == n && lifted.x == s->x && lifted.y == s->y),
		"large AC levels are restored for exactly this group");)
	lanes_changes(from, n * lanes.parts, changes);
	only_proof(
		const int blocks = n * s->parts;
		__CPROVER_assert(DELTA_RIGHT(DELTA_FULL(from, blocks), lanes.values ? DELTA_WIDE(from, blocks) : DELTA_SHORT(from, blocks),
			changes[DELTA_AT(blocks)]), "the DC differences use the same MCU numbers as the AC slots");
	)
	uint32_t sums[4];
	memcpy(sums, s->last_dc, sizeof(sums));
	only_proof(__CPROVER_assert(sums[channel] == s->last_dc[channel], "a group takes over all four predictors");)
	store_firsts(s, sums, changes, s->x, n);
	memcpy(s->last_dc, sums, sizeof(sums));
	only_proof(__CPROVER_assert(s->last_dc[channel] == sums[channel], "the next group starts with the predictors just stored");)
}

#ifdef CBMC
typedef struct {
	size_t first;
	uint32_t bit;
	int marker;
} LaneResume;
#endif

/* The first byte available to the bit reader has already contributed
 * bit % 8 bits. The remaining bits are left aligned in the register. */
#define LANE_SUFFIX(b, bit) ((bit) % 8 && (b)->end < INPUT_ROOM ? \
	(b)->count == 8 - (bit) % 8 && (b)->at == INPUT_TOP - 1 && \
	(b)->bits == (uint64_t) (((uint32_t) (b)->bytes[INPUT_TOP + 7] << ((bit) % 8)) & 255u) << 56 : \
	!(b)->count && !(b)->bits && (b)->at == INPUT_TOP)

/* Go on in the usual way behind the MCUs that the lanes have found. bit: where
 * they end in the data, which starts at `first` in the file. marker: whether a
 * restart marker which is there was not read yet. */
static void
lanes_end(Scan *s, const Image *img, size_t first, uint32_t bit, int marker only_proof(, LaneResume *origin))
PROMISE(
	needs(object(s, sizeof(*s)) && object(s->bits.bytes, INPUT_ROOM))
	needs(object(img, sizeof(*img)) && object(img->src, img->len) && LANE_DATA(img->len))
	needs(object(origin, sizeof(*origin)))
	writes(FIELDS(s, pos, bits.over), whole(s->bits.bytes), *origin)
	gives(origin->first == first && origin->bit == bit && origin->marker == marker)
	gives(BITS(&s->bits) && s->pos <= img->len)
	gives(LANE_SUFFIX(&s->bits, bit))
)
{
	Bits *const b = &s->bits;
	only_proof(*origin = (LaneResume) { first, bit, marker };)
	only_proof(JpegBack back = { .first = first, .stop = lanes.over ? lanes.pos - 1 : lanes.pos,
		.behind = lanes.filled - bit / 8, .marker = marker && bit % 8 == 0 };)
	s->pos = place_before(img->src, first, lanes.pos - !!lanes.over, lanes.filled - (bit >> 3), marker && !(bit & 7) only_proof(, &back));
	only_proof(__CPROVER_assert(s->pos == back.resume, "refill begins at the byte found by the backward search");)
	bits_start(b);
	bits_fetch(b, img->src, &s->pos, img->len);
	/* Only a part of the first byte is left. There may be no other one. */
	if (bit & 7 && b->end < INPUT_ROOM) {
		b->bits = (uint64_t) b->bytes[INPUT_TOP + 7] << 56 << (bit & 7);
		b->count = 8 - (bit & 7);
		b->at--;
	}
}

/* In promises: what reading a scan needs, and what it writes besides the
 * coefficients */
#define FOR_SCAN(r, s, img) \
	needs(object(r, sizeof(*(r))) && object(s, sizeof(*(s))) && object(img, sizeof(*(img))) && object((img)->src, (img)->len)) \
	SCAN_INPUT(s)
#define SCAN_CHANGES(s) SAID_IN_ROWS, FIELDS(s, part, bits.over), whole((s)->bits.bytes) ALSO(coded_say)
/* The same for the rest of a row: the parts stay, only their rows change. */
#define ROW_CHANGES(s) SAID_IN_ROWS, PART_ROWS(s), FIELDS(s, last_dc, bits.over), whole((s)->bits.bytes)
/* and what is true between two rows */
#define SCAN_STATE(s, img, clause) clause(SCAN_POSITION(s)) clause((s)->pos <= (img)->len) clause(BITS(&(s)->bits)) PARTS_FIT(s, clause)
/* Nothing of it has been read yet: no bit, no MCU, and all sums are 0. */
#define SCAN_BEGUN(s) (!(s)->x && !(s)->y && (s)->left == (s)->interval && !(s)->ends && !(s)->last_dc[0] && !(s)->last_dc[1] && !(s)->last_dc[2] && !(s)->last_dc[3] && \
	BITS(&(s)->bits) && !(s)->bits.bits && !(s)->bits.count && (s)->bits.at == (s)->bits.end - 8 && !(s)->bits.over)
/* and that's at the first byte behind the header. */
#define READER_BEGINS_SCAN(r) (CLOSED(begun_says, SCAN_BEGUN((r)->scan)) && (r)->scan->pos == (r)->pos && (r)->pos >= 1 && HEADER_CODED(r))
#define HEADER_CODED(r) (!USUAL_SCAN((r)->scan, (r)->progressive) || SCAN_CODED_BY((r)->scan, (r)->codes))
#ifdef SCAN_SAYS
/* The last row is complete, and no other one has begun. */
#define SCAN_COMPLETE(s) (!said_walk.part && !said_walk.x && said_walk.y == (s)->down)
/* scan_goes_on first sets room to r->room. The parts can change while
 * reading rows. At entry SCAN_BEGUN already gives x, y, left and the bits. */
#define PART_IN_READER(r, s, k) ((k) >= (s)->parts || (PART(before((s)->part[k]), 2, (s)->across, (r)->room, (s)->first) && \
	before((s)->part[k].blocks) >= 1 && before((s)->part[k].blocks) + (k) <= (s)->parts))
#define ORDERED_INPUT(r, s, img) (SCAN_FOLLOWS(s, (r)->progressive) && !before((s)->lanes) && before(numbers.shared) != (s)->tables && \
	before((s)->pos) <= (img)->len && SCAN_FITS(s) && (s)->down >= 1 && (s)->down <= MOST_SAMPLES && (s)->interval >= 0 && (s)->interval < 1 << 16 && \
	PART_IN_READER(r, s, 0) && PART_IN_READER(r, s, 1) && PART_IN_READER(r, s, 2) && PART_IN_READER(r, s, 3) && PART_IN_READER(r, s, 4) && \
	PART_IN_READER(r, s, 5) && PART_IN_READER(r, s, 6) && PART_IN_READER(r, s, 7) && PART_IN_READER(r, s, 8) && PART_IN_READER(r, s, 9))
/* Both programs begin with the scan. Proof: known-bytes */
static void
says_scan(const Scan *s, const Image *img)
PROMISE(
	needs(object(s, sizeof(*s)) && BITS(&s->bits) && object(s->bits.bytes, INPUT_ROOM) && SCAN_BEGUN(s) && object(img, sizeof(*img)) && s->pos >= 1 && s->pos <= img->len)
	writes(said_scan, said_walk BYTES_CHANGE)
	gives(SCAN_NUMBERS(img->len) && !said_walk.lost) SCAN_FOLLOWED(s, gives)
	gives(said_scan.status == SCAN_READING && said_scan.at == s->pos && !said_scan.marks && !said_scan.passed)
	gives(said_walk.status == WALK_GOING && !said_walk.bit && !said_walk.done)
)
{
	(void) img;
	jpeg_says_scan(s->pos);
	jpeg_says_first();
}
/* They are only about the usual scans, and only if the tables are built for this one: see read_picture(). */
#define SAYS_SCAN(s, img, progressive) do { says_scan(s, img); if (!USUAL_SCAN(s, progressive) || numbers.shared == (s)->tables) SAYS_LOST(s); } while (0)
#else
#define SAYS_SCAN(s, img, progressive) ((void) 0)
#endif

/* Read MCUs of the current row up to `stop`, with the function for scans of this
 * kind. Proof: any-tables
 * Meaning: any-tables */
INLINE void
read_mcus(Scan *s, int stop, int progressive)
PROMISE(ROW(s, stop) needs(WALK_KNOWN(SCAN_BUILT(s))) WALK_IN_ROW(s, stop, SCAN_FOLLOWS(s, progressive)) SCAN_MEANS(BYTES_STAY(s)) writes(s->ends, FIRSTS(s) BYTES_CHANGE))
{
	if (s->averages)
		average_row(s, stop);
	else if (!progressive) {
		SAYS_READY(s);
		sequential_row(s, stop);
	}
	else if (s->first && s->high)
		fine_row(s, stop);
	else if (s->first)
		rough_row(s, stop);
	else if (s->high)
		first_bit_row(s, stop);
	else if (s->mixed)
		mixed_first_row(s, stop);
	else
		first_row(s, stop);
	/* No program follows the others yet. */
	if (s->averages || progressive)
		SAYS_NO_WALK();
}

/* The same for the other ones */
static int
rare_mcus(const JpegReader *r, Scan *s, const Image *img, int stop)
PROMISE(
	FOR_SCAN(r, s, img)
	needs(SCAN_FITS(s) && s->coding && s->x >= 0 && s->x <= stop && stop <= s->across) PARTS_FIT(s, needs) SCAN_OUTPUT(s)
	needs(BITS(&s->bits) && s->pos <= img->len)
	writes(FIELDS(s, last_dc, x), FIELDS(s, fresh, pos), s->bits.bits, s->bits.count, s->bits.at, whole(s->coefficients) BYTES_CHANGE)
	SCAN_MEANS(BYTES_STAY(s))
	gives(BITS(&s->bits) && s->pos <= img->len && s->x >= before(s->x) && s->x <= stop)
	gives(returned || s->x > before(s->x) || s->x == stop || before(s->bits.at) < s->bits.floor)
)
{
	if (s->coding == ARITHMETIC_CODES)
		return arithmetic_row(r, s, img, stop);
	if (s->coding == LOSSLESS_CODES && r->depth >= 1 && r->depth <= 16)
		return lossless_row(r, s, stop);
	return plain_row(r, s, stop);
}

/* Read MCUs up to the end of a row of them. The lanes may have read some of them already.
 * Proof: any-tables
 * Meaning: any-tables; closed-tables */
static int
read_scan_row(const JpegReader *r, Scan *s, const Image *img)
PROMISE(
	FOR_SCAN(r, s, img)
	needs(SCAN_FITS(s) && s->y < s->down) SCAN_STATE(s, img, needs) SCAN_OUTPUT(s)
	writes(ROW_CHANGES(s), whole(s->coefficients))
	SCAN_STATE(s, img, UNLESS_WRONG)
	gives(returned || (s->y == before(s->y) + 1 && !s->x))
	SCAN_MEANS(
		needs(SCAN_NUMBERS(img->len)) SCAN_FOLLOWED(s, needs) needs(WALK_KNOWN(SCAN_BUILT(s)))
		writes(said_scan, said_top BYTES_CHANGE)
		gives(SCAN_NUMBERS(img->len) && (before(said_scan.status) != SCAN_WRONG || said_scan.status == SCAN_WRONG) && WALK_STAYS(before, SCAN_FOLLOWS(s, r->progressive)))
		gives(!returned || said_walk.status == WALK_WRONG)
		SCAN_FOLLOWED(s, UNLESS_WRONG)
	)
)
{
	Bits *const b = &s->bits;
	int status;
	for (;;)
	LOOP(
		writes(status, ROW_CHANGES(s), whole(s->coefficients) SCAN_ALSO(said_scan, said_top) BYTES_CHANGE)
		SCAN_STATE(s, img, keeps) keeps(s->y == entered(s->y))
		SCAN_MEANS(keeps(SCAN_NUMBERS(img->len) && (entered(said_scan.status) != SCAN_WRONG || said_scan.status == SCAN_WRONG) && WALK_STAYS(entered, SCAN_FOLLOWS(s, r->progressive))) SCAN_FOLLOWED(s, keeps))
		lessens(s->across - s->x, s->interval && !s->left, b->at < b->floor)
	)
	{
		if (s->interval && !s->left) {
			if ((status = at_marker(s, img)))
				return status;
			/* Without this, each scan could read all of the file. */
			if ((img->src[s->pos] & 0xf8) != 0xd0) {
				SAYS_BROKEN(s, BROKEN_MARKER(s, img));
				return 422;
			}
			pass_marker(s, b, img);
		}
		only_proof(
			const size_t at = (size_t) any_row_byte;
			const uint8_t previous = at < s->room ? s->coefficients[at] : 0;
		)
		if (!s->x)
			start_row(r, s);
		only_proof(
			__CPROVER_assert(s->x ? at >= s->room || s->coefficients[at] == previous : ROWS_CLEAR(r, s, s->parts),
				"only the beginning of an MCU row clears its levels");
		)
		const int x = s->x, row_left = s->across - x;
		const int stop = x + (s->interval && s->left < row_left ? s->left : row_left);
		SAYS_ROW(s);
		if (!s->coding)
			read_mcus(s, stop, r->progressive);
		else if (rare_mcus(r, s, img, stop))
			return 422;
		SAYS_REGISTER(s);
		if (s->interval)
			s->left -= s->x - x;
		if (s->x == s->across)
			break;
		if (s->x < stop) {
			if (b->over) {
				SAYS_BROKEN(s, BROKEN_BITS);
				return 422;
			}
			fetch_more(s, img);
			if (b->at < b->floor) {
				SAYS_BROKEN(s, BROKEN_FILE(img));
				return JPEG_MORE;
			}
		}
	}
	SAYS_ROW_END(s);
	s->x = 0;
	s->y++;
	return 0;
}

/* Whether a scan can go on up to a row. Its coefficients go to those of the
 * reader. */
INLINE int
scan_goes_on(const JpegReader *r, Scan *s, const Image *img, int end)
{
	s->coefficients = r->coefficients;
	s->room = r->room;
	return scan_fits(s) && s->pos <= img->len && end >= 0 && end <= s->down;
}

/* A marker follows the last MCU. Meaning: closed-tables */
static int
scan_ends(Scan *s, const Image *img)
PROMISE(
	needs(object(s, sizeof(*s)) && BITS(&s->bits) && object(s->bits.bytes, INPUT_ROOM))
	needs(object(img, sizeof(*img)) && object(img->src, img->len) && s->pos <= img->len)
	writes(s->pos, FIELDS(&s->bits, bits, over), whole(s->bits.bytes))
	gives(s->pos <= img->len)
	SCAN_MEANS(
		needs(SCAN_NUMBERS(img->len)) SCAN_THERE(s, needs) needs(WALK_KNOWN(WALK_AT_END(s)))
		writes(said_scan, said_walk.status, said_walk.lost BYTES_CHANGE)
		gives(WALK_STAYS(before, s->coding != ARITHMETIC_CODES))
		gives(returned ? said_walk.status == WALK_WRONG : SCAN_KNOWN(said_scan.status == SCAN_MARKER && said_scan.at == s->pos + 1))
	)
)
{
	if (at_marker(s, img))
		return 422;
	s->pos--;
	return 0;
}

/* Read one of several scans, up to row `end` of its MCUs. Proof: closed-tables */
static int
read_scan(const JpegReader *r, Scan *s, const Image *img, int end)
PROMISE(
	FOR_SCAN(r, s, img)
	needs(r->room >= 1 && object(r->coefficients, r->room))
	writes(TABLE_CHANGES, SCAN_CHANGES(s), pointer(s->coefficients), s->room, whole(r->coefficients))
	gives(returned || s->pos <= img->len)
)
{
	if (!scan_goes_on(r, s, img, end))
		return 422;
	SAYS_CHECKED(0);
	if (numbers.shared != s->tables && !s->coding)
		build_tables(s, r->progressive);
	while (s->y < end)
	LOOP(
		writes(SCAN_CHANGES(s), whole(s->coefficients))
		SCAN_STATE(s, img, keeps)
		lessens(end - s->y)
	)
	{
		const int status = read_scan_row(r, s, img);
		if (status)
			return 422;
	}
	return end < s->down ? 0 : scan_ends(s, img);
}

/* Where the next MCU of the lanes is */
typedef struct {
	int span;                      /* one of lanes.span */
	uint32_t bit;
	int behind;                    /* there is nothing between the last restart marker and this */
} LanePlace;

/* In promises: what the lanes need for a scan, and what is true between two of
 * their rows */
#define LANES_READY(s) (lanes.parts == (s)->parts && OWN_CODES && OWN_LANE_TABLES && LANE_ROOMS && LANE_LISTS && LANE_STEPS && LANE_CODES && \
	(lanes.values ? LANE_SLOTS : object(lane_few, 2 * sizeof(Few))))
#define LANES_STATE(a, img) ((a)->span >= 0 && (a)->span <= MOST_SPANS && lanes.spans >= 0 && lanes.spans <= MOST_SPANS && \
	LANE_DATA((img)->len) && LANE_NUMBERS && lanes.most <= LANE_BYTES)

/* and that they have the memory of a reader */
#define LANES_PLACED(r) (LANES_IN(r, 0, lane_lists) && LANES_IN(r, 1, lane_slots) && LANES_IN(r, 2, lane_steps) && \
	points(lane_few, (Few *) lane_slots) && lanes.room >= LEAST_NUMBERS && lanes.room <= MOST_NUMBERS)
#define LANES_IN(r, i, p) ((r)->lane_memory[i] != NULL && (r)->lane_size[i] >= LANES_NEED(i) && \
	within((r)->lane_memory[i], (uint8_t *) (p), (r)->lane_memory[i] + ((r)->lane_size[i] - LANES_NEED(i))))

#define LANE_SLOT_FITS(s, k, n) ((k) >= (n) || (s)->part[k].slot < 2)
#define TWO_SLOTS(s, n) (LANE_SLOT_FITS(s, 0, n) && LANE_SLOT_FITS(s, 1, n) && LANE_SLOT_FITS(s, 2, n) && LANE_SLOT_FITS(s, 3, n) && LANE_SLOT_FITS(s, 4, n) && \
	LANE_SLOT_FITS(s, 5, n) && LANE_SLOT_FITS(s, 6, n) && LANE_SLOT_FITS(s, 7, n) && LANE_SLOT_FITS(s, 8, n) && LANE_SLOT_FITS(s, 9, n))

#ifdef CBMC
#include "proofs/memory/lane-slots.h"
#endif

/* Prepare them for a scan that has just begun. Returns 0 if they have no memory. Proof: closed-tables; separate; no-tables */
static int
lanes_begin(const JpegReader *r, Scan *s, const Image *img, LanePlace *a)
PROMISE(
	FOR_SCAN(r, s, img)
	needs(READER_LANES(r)) needs(object(a, sizeof(*a)))
	needs(SCAN_FITS(s)) SCAN_STATE(s, img, needs) needs(s->y < s->down)
	needs(!USUAL_SCAN(s, r->progressive) || SCAN_CODED(s))
	writes(*a, LANE_STATICS, pointer(lane_few); LANE_MEMORY(r))
	gives(!returned || (LANES_PLACED(r) && points(lane_codes, s->codes) && lanes.parts == s->parts && LANE_ROOMS && LANES_STATE(a, img)))
	gives(!returned || (said_sure == (USUAL_SCAN(s, r->progressive) && TWO_SLOTS(s, s->parts)) && OWN_CODES && OWN_LANE_TABLES))
	gives(!returned || (!a->span && !a->bit && a->behind == !!s->interval && !lanes.start && lanes.pos == s->pos && lanes.first == s->pos))
)
{
	const int scale = largest_scale(s);
	lanes_for(scale);
	if (!lanes_place(r))
		return 0;
	lanes.last = last_index[scale];
	lanes.parts = s->parts;
	/* This is paper, with a bit of noise. */
	lanes.flat = r->page ? 40 : 0;
	lane_codes = s->codes;
	only_proof(FORGET_CODES();)
	only_proof(says_lane_slots(s, USUAL_SCAN(s, r->progressive));)
	lanes_tables(s, scale);
	lanes_start(s->pos, img->len, s->across * s->down * s->parts);
	*a = (LanePlace) { .behind = !!s->interval };
	return 1;
}

/* Take over what the lanes have found, up to the end of a row. Returns 0 where
 * the usual way has to go on. Proof: closed-tables */
static int
lane_row(const JpegReader *r, Scan *s, const Image *img, LanePlace *a)
PROMISE(
	needs(object(r, sizeof(*r)) && object(img, sizeof(*img)) && object(img->src, img->len) && object(a, sizeof(*a)))
	SCAN(s) SCAN_OUTPUT(s) needs(SCAN_POSITION(s) && !s->coding && s->y < s->down) needs(LANES_READY(s)) needs(LANES_STATE(a, img))
	writes(*a, PART_ROWS(s), FIELDS(s, last_dc, lane_loss), whole(s->coefficients), LANES_NEXT; lanes.values: whole(lane_slots); said_sure: SAID_TURN)
	gives(LANES_STATE(a, img)) gives(SCAN_POSITION(s)) PARTS_FIT(s, gives)
	gives(s->y == before(s->y) + !!returned && (returned ? !s->x : s->x >= before(s->x)))
)
{
	for (;;)
	LOOP(
		writes(*a, PART_ROWS(s), FIELDS(s, last_dc, lane_loss), whole(s->coefficients), LANES_NEXT; lanes.values: whole(lane_slots); said_sure: SAID_TURN)
		keeps(LANES_STATE(a, img)) keeps(SCAN_POSITION(s)) PARTS_FIT(s, keeps) keeps(s->y == entered(s->y) && s->x >= entered(s->x))
		lessens(s->across - s->x)
	)
	{
		if (a->span >= lanes.spans) {
			/* Data like noise takes longer this way. */
			const uint32_t all = s->lane_loss < lane_limits.loss ? lanes_next(img->src, img->len) : 0;
			if (!all) {
				a->bit = lanes.start;
				return 0;
			}
			a->span = 0;
			a->bit = bit_of(*number_at(lanes.span[0].list));
			/* Where a detailed part of a picture becomes a plain one, the lists are too
			 * short once, and much work was in vain. That alone doesn't end the lanes. */
			const int loss = lanes_loss(largest_scale(s), all * s->parts, lanes.start - a->bit), most = lane_limits.loss - lane_limits.loss / 2;
			s->lane_loss = larger(0, (int) ((uint32_t) s->lane_loss + (loss < most ? loss : most)));
		}
		Span *const span = &lanes.span[a->span];
		only_proof(
			const Span take = *span;
			const int index = a->span, x = s->x;
			const int behind = a->behind;
			const int left = take.restart ? s->interval : s->left;
			const unsigned channel = (unsigned) any_scan_part & 3;
			const uint32_t dc = take.restart ? 0 : s->last_dc[channel];
		)
		if (span->restart) {
			s->left = s->interval;
			memset(s->last_dc, 0, sizeof(s->last_dc));
			span->restart = 0;
			a->behind = 1;
		}
		if (!s->x)
			start_row(r, s);
		int n = span->left < GROUP ? span->left : GROUP;
		if (n > s->across - s->x)
			n = s->across - s->x;
		if (s->interval && n > s->left)
			n = s->left;
		only_proof(
			__CPROVER_assert(s->left == left && s->last_dc[channel] == dc && !span->restart &&
				a->behind == (take.restart ? 1 : behind), "a span restarts exactly before its first MCU");
			__CPROVER_assert(n <= GROUP && n <= take.left && n <= s->across - x && (!s->interval || n <= left) &&
				(n == GROUP || n == take.left || n == s->across - x || (s->interval && n == left)),
				"a group ends at the nearest boundary");
		)
		if (n < 1 || span->list > lanes.room - n * lanes.parts - 16)
			return 0;
		only_proof(LaneGroup group = {0};)
		mcus_to_row(s, span->list, n only_proof(, &group));
		only_proof(__CPROVER_assert(group.from == take.list && group.n == n && group.x == x && group.y == s->y,
			"a span hands over exactly this group");)
		span->list += n * s->parts;
		a->bit = bit_of(*number_at(span->list));
		a->behind = 0;
		if (s->interval)
			s->left -= n;
		if (!(span->left -= n))
			a->span++;
		s->x += n;
		only_proof(
			__CPROVER_assert(s->x == x + n && s->left == left - (s->interval ? n : 0) &&
				a->span == index + (n == take.left) && span->left == take.left - n &&
				span->list == take.list + n * s->parts && !a->behind,
				"a group consumes each MCU once and in order");
			__CPROVER_assert(a->bit == FIRST_PLACE - ITEM_PLACE(lane_lists[span->list], LANES_WIDE),
				"the usual way can resume at the first unread bit");
		)
		if (s->x == s->across)
			break;
	}
	s->x = 0;
	s->y++;
	return 1;
}

/* In promises: what is true while the lanes are used, and what changes */
#define LANES_CHANGE(r, s, img, a) *(a), PART_ROWS(s), FIELDS(s, last_dc, lane_loss), LANES_NEXT, whole((r)->coefficients), RESULT_CHANGES(r, img); \
	lanes.values: whole(lane_slots); said_sure: SAID_TURN
#define LANES_WITH(s, img, a, always) always(LANES_STATE(a, img)) always(SCAN_POSITION(s)) PARTS_FIT(s, always)
#define SENT_ROWS(r, s, img) SENT_ROWS_AT(r, s, img, OUTPUT_NOW)
#define SENT_ROWS_AT(r, s, img, when) (CAN_FINISH_AT(r, img, when) && when((r)->row) == when((s)->y) && (s)->down == (r)->down && when((s)->y) <= (s)->down)

/* Take over all rows that they find. Each one becomes a part of the result at
 * once.
 * Proof: closed-tables; cases FOR_PLANES; parts 2 */
static void
lanes_follow(JpegReader *r, Scan *s, Image *img, LanePlace *a)
PROMISE(
	needs(object(r, sizeof(*r)) && object(img, sizeof(*img)) && object(img->src, img->len) && object(a, sizeof(*a)))
	needs(READER_ROWS(r)) needs(READER_RESULT(r, img))
	SCAN(s) needs(within(r->coefficients, s->coefficients, r->coefficients) && s->room == r->room && !s->coding) needs(LANES_READY(s))
	LANES_WITH(s, img, a, needs)
	writes(LANES_CHANGE(r, s, img, a))
	LANES_WITH(s, img, a, gives) gives(RESULT_STATE(r, img))
	gives(!SENT_ROWS_AT(r, s, img, before) || SENT_ROWS(r, s, img))
	gives(s->y >= before(s->y) && (s->y > before(s->y) || s->x >= before(s->x)))
)
{
	only_proof(const int aligned = SENT_ROWS(r, s, img), first = s->y, begin = s->x;)
	while (s->y < s->down && lane_row(r, s, img, a))
	LOOP(
		writes(LANES_CHANGE(r, s, img, a))
		LANES_WITH(s, img, a, keeps) keeps(RESULT_STATE(r, img))
		keeps(!aligned || SENT_ROWS(r, s, img))
		keeps(s->y >= first && (s->y > first || s->x >= begin))
		lessens(s->down - s->y)
	)
		finish_until(r, img, s->y);
}

/* Read many rows at several places at once, see jpeg-lanes.h. The usual way goes
 * on where this stops: near the end of the input, and where a lane finds no code.
 * Proof: closed-tables; cases FOR_PLANES */
static void
lane_rows(JpegReader *r, Scan *s, Image *img)
PROMISE(
	FOR_SCAN(r, s, img)
	needs(READER_ROWS(r)) needs(READER_LANES(r)) needs(READER_RESULT(r, img))
	needs(SCAN_FITS(s)) SCAN_STATE(s, img, needs)
	needs(within(r->coefficients, s->coefficients, r->coefficients) && s->room == r->room && !s->coding && s->y < s->down)
	needs(!USUAL_SCAN(s, r->progressive) || SCAN_CODED(s))
	writes(LANE_STATICS, pointer(lane_few), ROW_CHANGES(s) SCAN_ALSO(said_scan) BYTES_CHANGE, whole(r->coefficients), RESULT_CHANGES(r, img); LANE_MEMORY(r))
	SCAN_STATE(s, img, gives)
	gives(RESULT_STATE(r, img))
	gives(!SENT_ROWS_AT(r, s, img, before) || SENT_ROWS(r, s, img))
	gives(s->y >= before(s->y) && (s->y > before(s->y) || s->x >= before(s->x)))
)
{
	LanePlace a;
	if (!lanes_begin(r, s, img, &a))
		return;
	lanes_follow(r, s, img, &a);
	only_proof(LaneResume origin = {0};)
	lanes_end(s, img, r->first_data, a.bit, s->interval && !a.behind only_proof(, &origin));
	only_proof(__CPROVER_assert(origin.first == r->first_data && origin.bit == a.bit &&
		origin.marker == (s->interval && !a.behind) && LANE_SUFFIX(&s->bits, a.bit),
		"the usual reader keeps the bit, marker and first data byte");)
}

/* Read the rest of the only scan of a file in the usual way. Each row becomes a
 * part of the result at once.
 * Proof: cases FOR_PLANES
 * Meaning: closed-tables; cases FOR_PLANES */
static int
picture_rows(JpegReader *r, Scan *s, Image *img)
PROMISE(
	FOR_SCAN(r, s, img)
	needs(READER_ROWS(r)) needs(READER_RESULT(r, img))
	needs(SCAN_FITS(s)) SCAN_STATE(s, img, needs)
	needs(within(r->coefficients, s->coefficients, r->coefficients) && s->room == r->room)
	writes(SCAN_CHANGES(s), whole(r->coefficients), RESULT_CHANGES(r, img))
	gives((returned == 422 || s->pos <= img->len) && RESULT_STATE(r, img))
	SCAN_MEANS(
		needs(SCAN_NUMBERS(img->len)) SCAN_FOLLOWED(s, needs) needs(WALK_KNOWN(SCAN_BUILT(s) && (s->y < s->down || (s->y == s->down && !s->x))))
		writes(said_scan, said_top BYTES_CHANGE)
		gives(WALK_STAYS(before, SCAN_FOLLOWS(s, r->progressive)))
		gives(returned ? said_walk.status == WALK_WRONG : WALK_KNOWN(SCAN_COMPLETE(s)) && SCAN_KNOWN(said_scan.status == SCAN_MARKER && said_scan.at == s->pos + 1))
	)
)
{
	while (s->y < s->down)
	LOOP(
		writes(SCAN_CHANGES(s) SCAN_ALSO(said_scan, said_top) BYTES_CHANGE, whole(s->coefficients), RESULT_CHANGES(r, img))
		SCAN_STATE(s, img, keeps) keeps(RESULT_STATE(r, img))
		SCAN_MEANS(keeps(SCAN_NUMBERS(img->len)) SCAN_FOLLOWED(s, keeps) keeps(WALK_KNOWN(SCAN_BUILT(s) && (s->y < s->down || (s->y == s->down && !s->x)))) keeps(WALK_STAYS(entered, SCAN_FOLLOWS(s, r->progressive))))
		lessens(s->down - s->y)
	)
	{
		const int status = read_scan_row(r, s, img);
		if (status)
			return 422;
		finish_until(r, img, s->y);
	}
	return scan_ends(s, img);
}

/* Read the only scan of a file.
 * Proof: closed-tables; cases FOR_PLANES; parts 2
 * Meaning: closed-tables; cases FOR_PLANES */
static int
read_picture(JpegReader *r, Scan *s, Image *img)
PROMISE(
	FOR_SCAN(r, s, img)
	needs(READER_ROWS(r)) needs(READER_LANES(r)) needs(READER_RESULT(r, img)) needs(SCAN_BEGUN(s) && s->pos >= 1)
	needs(!USUAL_SCAN(s, r->progressive) || SCAN_CODED(s))
	writes(SCAN_TABLES)
	writes(SCAN_CHANGES(s), pointer(s->coefficients), s->room, whole(r->coefficients), RESULT_CHANGES(r, img); LANE_MEMORY(r))
	gives((returned == 422 || s->pos <= img->len) && RESULT_STATE(r, img))
	SCAN_MEANS(
		writes(said_scan, said_top BYTES_CHANGE)
		gives(returned || (WALK_KNOWN(SCAN_COMPLETE(s)) && SCAN_KNOWN(said_scan.status == SCAN_MARKER && said_scan.at == s->pos + 1)))
		gives(!ORDERED_INPUT(r, s, img) || (!said_walk.lost && (!returned || said_walk.status == WALK_WRONG)))
	)
)
{
	if (!scan_goes_on(r, s, img, s->down))
		return 422;
	SAYS_SCAN(s, img, r->progressive);
	/* The scan has just begun, and always has a row. */
	if (s->lanes && !s->coding && s->y < s->down) {
		lane_rows(r, s, img);
		SAYS_LOST(s);
	}
	/* The number of the only scan is a new one. If numbers of 32 bits are used up, the program says nothing. */
	SAYS_CHECKED(numbers.shared != s->tables);
	if (numbers.shared != s->tables && !s->coding)
		build_tables(s, r->progressive);
	return picture_rows(r, s, img);
}

/* ---- Several scans ---- */

/* In promises: a reader behind its first header, for the same picture */
#define FOR_READER(r, img) \
	needs(object(r, sizeof(*(r))) && (r)->components >= 1 && (r)->components <= 4) \
	needs(object(img, sizeof(*(img))) && object((img)->src, (img)->len)) \
	needs(READER_ROWS(r)) needs(READER_KEPT(r)) needs(READER_LANES(r)) needs(READER_RESULT(r, img))

/* The last blocks can be behind the picture and in no scan. */
static void
clear_last(const JpegReader *r)
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && r->room >= 1 && object(r->coefficients, r->room))
	writes(whole(r->coefficients))
)
{
	for (int i = 0; i < r->components; i++)
	COUNTS(i, r->components, whole(r->coefficients))
	{
		const Component *const c = &r->component[i];
		for (int y = 0; y < c->v; y++)
		COUNTS(y, c->v, whole(r->coefficients))
			if (c->row_bytes <= r->room)
				memset(r->coefficients + row_at(r->room, c->begin, c->row_bytes, ((size_t) r->down - 1 - r->base) * c->v + y), 0, c->row_bytes);
	}
}

static void
copy_scan(Scan *to, const Scan *from)
PROMISE(needs(object(to, sizeof(*to)) && object(from, sizeof(*from))) writes(*to))
{
	*to = *from;
}

/* Keep the current scan, which was just started, for later. */
static int
keep_scan(JpegReader *r)
PROMISE(
	needs(object(r, sizeof(*r)) && object(r->scan, sizeof(Scan)) && object(r->codes, MOST_CODES * sizeof(Codes)))
	needs(READER_KEPT(r))
	writes(r->keeping; IF_ANY(r->kept); IF_ANY(r->kept_codes))
)
{
	const int i = r->keeping;
	if (!r->kept || i < 0 || i >= r->most_kept)
		return 422;
	copy_scan(&r->kept[i], r->scan);
	memcpy(r->kept_codes + MOST_CODES * i, r->codes, MOST_CODES * sizeof(Codes));
	r->keeping++;
	return 0;
}

/* Go on with scan i of those, up to a row of the picture's MCUs. */
static int
read_kept(const JpegReader *r, const Image *img, int i, int stop)
PROMISE(
	needs(object(r, sizeof(*r)) && object(img, sizeof(*img)) && object(img->src, img->len))
	needs(r->room >= 1 && object(r->coefficients, r->room)) needs(READER_KEPT(r))
	needs(r->kept != NULL && i >= 0 && i < r->most_kept && stop >= 0 && stop <= MOST_SAMPLES)
	writes(TABLE_CHANGES, whole(r->coefficients), whole(r->kept), whole(r->kept_input))
)
{
	Scan s;
	copy_scan(&s, &r->kept[i]);
	s.codes = r->kept_codes + MOST_CODES * i;
	s.bits.bytes = r->kept_input + INPUT_ROOM * i;
	const int v = r->component[s.part->component & 3].v, rows = s.parts > 1 || v < 1 || v > 4 ? stop : v * stop;
	const int status = read_scan(r, &s, img, stop < r->down && rows < s.down ? rows : s.down);
	copy_scan(&r->kept[i], &s);
	return status;
}

/* Go on with all of them up to a row. */
static int
read_band(const JpegReader *r, const Image *img, int stop)
PROMISE(
	needs(object(r, sizeof(*r)) && object(img, sizeof(*img)) && object(img->src, img->len))
	needs(r->room >= 1 && object(r->coefficients, r->room)) needs(READER_KEPT(r))
	needs(stop >= 0 && stop <= MOST_SAMPLES && r->keeping <= (r->kept ? r->most_kept : 0))
	writes(TABLE_CHANGES, whole(r->coefficients); IF_ANY(r->kept); IF_ANY(r->kept_input))
)
{
	for (int i = 0; i < r->keeping; i++)
	LOOP(
		writes(i, TABLE_CHANGES, whole(r->coefficients); IF_ANY(r->kept); IF_ANY(r->kept_input))
		keeps(i >= 0)
		lessens(r->keeping - i)
	)
	{
		const int status = read_kept(r, img, i, stop);
		if (status)
			return status;
	}
	return 0;
}

/* What reading the kept scans changes */
#define BAND_CHANGES(r, img) TABLE_CHANGES, whole((r)->coefficients), (r)->base, RESULT_CHANGES(r, img); \
	IF_ANY((r)->kept); IF_ANY((r)->kept_input)

/* Read the next rows of all scans that were kept, and turn them into a part of the
 * result.
 * Proof: cases FOR_PLANES */
static int
next_band(JpegReader *r, Image *img)
PROMISE(
	FOR_READER(r, img)
	needs(r->keeping <= (r->kept ? r->most_kept : 0) && r->base >= 0 && r->base < r->down && r->down <= MOST_SAMPLES && r->band >= 1)
	writes(BAND_CHANGES(r, img))
	gives(r->base > before(r->base) && r->base <= r->down && RESULT_STATE(r, img))
)
{
	const int stop = r->band < r->down - r->base ? r->base + r->band : r->down;
	/* In lossless files, the next row still needs the last one in memory. */
	if (stop == r->down && !r->lossless)
		clear_last(r);
	const int status = read_band(r, img, stop);
	if (!status)
		finish_until(r, img, stop);
	r->base = stop;
	return status;
}

/* Read all of them.
 * Proof: cases FOR_PLANES */
static int
read_bands(JpegReader *r, Image *img)
PROMISE(
	FOR_READER(r, img)
	writes(BAND_CHANGES(r, img))
	gives(RESULT_STATE(r, img))
)
{
	if (r->keeping > (r->kept ? r->most_kept : 0) || r->base < 0 || r->band < 1 || r->down > MOST_SAMPLES)
		return 422;
	int status = 0;
	while (!status && r->base < r->down)
	LOOP(
		writes(status, BAND_CHANGES(r, img))
		keeps(r->base >= 0 && RESULT_STATE(r, img))
		lessens(r->base < r->down ? r->down - r->base : 0)
	)
		status = next_band(r, img);
	return status;
}

/* FF 00 belongs to the data, FF FF is fill, and restart markers stay in the scan.
 * Any other marker, including DQT, must be returned before the search can pass it. */
anything(any_jpeg_marker);
#define ENDS_SCAN(b) ((b) != 0 && (b) != 0xff && ((b) < 0xd0 || (b) > 0xd7))
#define NOT_PASSED(data, start, pos, size) ((uint32_t) any_jpeg_marker < (start) || (uint32_t) any_jpeg_marker >= (pos) || \
	(size) - (uint32_t) any_jpeg_marker < 2 || (data)[(uint32_t) any_jpeg_marker] != 0xff || !ENDS_SCAN((data)[(uint32_t) any_jpeg_marker + 1]))

#ifdef CBMC
/* The two loads overlap. For each we need just the bytes of the marker in
 * question. Check that fact on the actual load once for any starting point. */
#define MARK_BYTE(i) ((i) < (size_t) moved(p, data) || (i) - (size_t) moved(p, data) >= 16 || \
	returned.b[(i) - (size_t) moved(p, data)] == data[i])
/* Proof: bytewise */
static vec
jpeg_marker_load(const uint8_t *data, size_t size, const uint8_t *p)
PROMISE(
	needs(object(data, size) && size >= 16 && within(data, p, data + (size - 16)))
	writes()
	gives(MARK_BYTE((uint32_t) any_jpeg_marker))
	gives((uint32_t) any_jpeg_marker >= size || MARK_BYTE((uint32_t) any_jpeg_marker + 1))
)
{
	remember(p, data);
	return wasm_v128_load(p);
}
#undef MARK_BYTE
#define wasm_v128_load(p) jpeg_marker_load(data, size, p)
#endif

/* The next marker behind the data of a scan, or the end if there is none. This also
 * passes restart markers, and bytes between two segments that mean nothing.
 * Proof: separate */
STEP size_t
skip_scan(const uint8_t *data, size_t pos, size_t size)
PROMISE(
	needs(object(data, size) && pos <= size)
	writes()
	gives(returned >= pos && returned <= size && NOT_PASSED(data, pos, returned, size))
	gives(returned == size || (data[returned] == 0xff && (size - returned == 1 || ENDS_SCAN(data[returned + 1]))))
)
{
	const vec ones = SPLAT8(-1);
	/* Where there is 0xff and no zero behind it. A zero there belongs to the data. */
#define MARKS_AT(p) wasm_v128_andnot(wasm_i8x16_eq(wasm_v128_load(p), ones), wasm_i8x16_eq(wasm_v128_load((p) + 1), wasm_i8x16_const_splat(0)))
	while (pos < size)
	LOOP(writes(pos) keeps(pos >= entered(pos) && pos <= size && NOT_PASSED(data, entered(pos), pos, size)) lessens(size - pos))
	{
		while (size - pos > 64)
		LOOP(writes(pos) keeps(pos >= entered(pos) && pos < size && NOT_PASSED(data, entered(pos), pos, size)) lessens(size - pos))
		{
			const vec a = MARKS_AT(data + pos), b = MARKS_AT(data + pos + 16), c = MARKS_AT(data + pos + 32), d = MARKS_AT(data + pos + 48);
			if (wasm_v128_any_true(wasm_v128_or(wasm_v128_or(a, b), wasm_v128_or(c, d)))) {
				const uint64_t found = wasm_i8x16_bitmask(a) | wasm_i8x16_bitmask(b) << 16 |
					(uint64_t) (wasm_i8x16_bitmask(c) | wasm_i8x16_bitmask(d) << 16) << 32;
				pos += __builtin_ctzll(found | 1ull << 63);
				break;
			}
			pos += 64;
		}
#undef MARKS_AT
		if (data[pos] != 0xff)
			pos++;
		else if (pos + 1 == size)
			return pos;
		else if (data[pos + 1] && (data[pos + 1] & 0xf8) != 0xd0 && data[pos + 1] != 0xff)
			return pos;
		else
			pos += data[pos + 1] == 0xff ? 1 : 2;
	}
	return pos;
}

#ifdef CBMC
#undef wasm_v128_load
#endif

/* ---- Segments ---- */

INLINE int
read16(const uint8_t *p)
{
	return p[0] << 8 | p[1];
}

/* In promises: the contents of a segment */
#define CONTENTS(p, n) ((n) >= 0 && (n) < 1 << 16 && object(p, n))

/* DQT. In promises: the reader has the steps of the file, and refuses no valid segment.
 * Proof: no-tables */
static int
read_quantization(JpegReader *r, const uint8_t *data, int n only_proof(, const uint8_t *payload, int length))
PROMISE(
	needs(object(r, sizeof(*r)) && CONTENTS(data, n) && QUANT_TABLES(r))
	needs(points(payload, data) && length == n)
	writes(bytes(r->quant, sizeof(r->quant)), r->quant_known, said_dqt)
	gives(QUANT_TABLES(r) && QUANT_WRONG(before) && ONLY_TABLES(before) && (said_dqt.wrong || (!returned && said_dqt.at == (uint32_t) n)))
)
{
	int at = 0;
	jpeg_says_tables();
	while (at < n)
	LOOP(
		writes(at, bytes(r->quant, sizeof(r->quant)), r->quant_known, said_dqt)
		keeps(at >= 0 && at <= n && QUANT_TABLES(r) && QUANT_WRONG(entered) && ONLY_TABLES(entered) && (said_dqt.wrong || said_dqt.at == (uint32_t) at))
		lessens(n - at)
	)
	{
		jpeg_says_table(data, n);
		const uint8_t *const p = data + at;
		const int slot = *p & 15, wide = *p >> 4, size = wide ? 129 : 65;
		if (slot > 3 || n - at < size)
			return 422;
		only_proof(const int was = r->quant[any_steps & 3][any_level & 63];)
		for (int i = 0; i < 64; i++)
		LOOP(
			writes(i, bytes(r->quant, sizeof(r->quant)))
			keeps(i >= 0 && i <= 64)
			keeps(!ANY_OF_TABLES || r->quant[any_steps][any_level] == (slot != any_steps || i <= any_level ? was : wide ? p[1 + 2 * any_level] << 8 | p[2 + 2 * any_level] : p[1 + any_level]))
			lessens(64 - i)
		)
			r->quant[slot][i] = wide ? read16(p + 1 + 2 * i) : p[1 + i];
		r->quant_known |= 1 << slot;
		at += size;
	}
	return 0;
}

/* Instead of 1 for `known` */
enum { LOSSLESS_ONLY = 2, WRONG_CODES = 3 };

/* Read the codes of a table whose first byte is known. Returns how long it is, or 0 if it's invalid. In promises: it has the
 * counts and the values of the file, and nothing else is refused than what breaks a rule. Proof: separate; no-tables; unwind read_table.0:17 */
INLINE int
read_table(Codes *c, const uint8_t *data, int n, int others)
PROMISE(
	needs(object(c, sizeof(*c)) && CONTENTS(data, n) && n >= 17)
	writes(*c, TABLE_SAID)
	gives(returned >= 0 && returned <= n) gives(returned ? c->known != 1 || CODES_READY(c) : !c->known || c->known == before(c->known))
	gives(TABLE_READ(data, n)) gives(!returned || (said_sum >= 0 && said_sum <= 256 && returned - 17 == said_sum && TABLE_IS(c)))
	gives(returned || said_refused || said_sum > n - 17 || said_sum > 256)
	gives(!returned || c->known == 1 || (!others && said_large >= 0 && said_large < said_sum && data[17 + (said_large & 255)] > 15))
)
{
	int count = 0, most = 0;
	jpeg_says_reads(data, n);
	for (int i = 1; i <= 16; i++)
	LOOP() /* Unrolled in the proof, counted in the test. */
		count += c->counts[i] = data[i];
	if (count > 256 || n - 17 < count)
		return 0;
	jpeg_says_large(0);
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, bytes(c->symbols, sizeof(c->symbols)), most, said_large)
		keeps(i >= 0 && i <= count && said_large >= 0 && (!most || said_large < i))
		keeps(any_value < 0 || any_value >= i || c->symbols[any_value & 255] == data[17 + any_value])
		keeps(most == (most ? data[17 + (said_large & 255)] : 0))
		lessens(count - i)
	)
	{
		c->symbols[i] = data[17 + i];
		if (c->symbols[i] > most)
			jpeg_says_large(i);
		most = larger(most, c->symbols[i]);
	}
	if (!codes_ready(c)) {
		jpeg_says_bad_codes(data);
		return 0;
	}
	/* These are sizes. That of a first coefficient is never above 15, and that of a lossless
	 * sample never above 16. Such codes only matter if a scan uses them. */
	if (!others && most > 15)
		c->known = most > 16 ? WRONG_CODES : LOSSLESS_ONLY;
	return 17 + count;
}

/* In promises: which table this is */
#define TABLE_AT(data) ((*(data) >> 4 & 1) * AC + (*(data) & 3))

/* One of the tables of a segment. Returns how long it is, or 0 if it's invalid. Proof: separate */
static int
read_code_table(Codes *codes, const uint8_t *data, int n)
PROMISE(
	needs(object(codes, MOST_CODES * sizeof(Codes)) && CONTENTS(data, n))
	needs(n < 17 || HEADER_CODE(codes, TABLE_AT(data)))
	writes(TABLE_SAID; n >= 17: codes[TABLE_AT(data)] ALSO(known_say[TABLE_AT(data)]) ALSO(coded_say))
	gives(returned >= 0 && returned <= n)
	/* Codes that weren't there still aren't if these are invalid. */
	gives((!returned && (n < 17 || before(codes[TABLE_AT(data)].known))) || HEADER_CODE(codes, TABLE_AT(data)))
	gives(!returned || (said_sum >= 0 && said_sum <= 256 && returned - 17 == said_sum && (any_codes != TABLE_AT(data) || TABLE_IS(&codes[any_codes & 7])) && data[0] <= 0x1f && (data[0] & 15) <= 3))
	gives(returned || n < 17 || data[0] > 0x1f || (data[0] & 15) > 3 || said_refused || said_sum > n - 17 || said_sum > 256)
	gives(n < 17 || data[0] > 0x1f || (data[0] & 15) > 3 || TABLE_READ(data, n))
)
{
	if (n < 17 || *data > 0x1f || (*data & 15) > 3)
		return 0;
	const int others = *data >> 4;
	return read_table(&codes[others * AC + (*data & 3)], data, n, others);
}

/* The next table of a segment, from `at` on. Returns how long it is, or 0 if it's invalid. Proof: closed-tables */
INLINE int
next_codes(Codes *codes, const uint8_t *data, int at, int n)
PROMISE(
	needs(object(codes, MOST_CODES * sizeof(Codes)) && CONTENTS(data, n) && at >= 0 && at < n) needs(HEADER_KNOWN(codes))
	needs(DHT_SAID(codes) && (said_dht.wrong || said_dht.at == (uint32_t) at))
	writes(whole(codes), said_dht, TABLE_SAID ALSO(whole(known_say)) ALSO(coded_say))
	gives(returned >= 0 && returned <= n - at) gives(!returned || HEADER_KNOWN(codes))
	gives(DHT_SAID(codes) && DHT_WRONG(before) && (said_dht.wrong || (returned && said_dht.at == (uint32_t) (at + returned))))
)
{
	const int size = read_code_table(codes, data + at, n - at);
	jpeg_says_codes_read(data, at, n, size);
	return size;
}

/* DHT. In promises: the reader has the codes of the file, and refuses no valid segment. Proof: closed-tables */
static int
read_code_tables(Codes *codes, const uint8_t *data, int n only_proof(, const uint8_t *payload, int length))
PROMISE(
	needs(object(codes, MOST_CODES * sizeof(Codes)) && CONTENTS(data, n)) needs(HEADER_KNOWN(codes)) needs(DHT_SAID(codes))
	needs(points(payload, data) && length == n)
	writes(whole(codes), said_dht, TABLE_SAID ALSO(whole(known_say)) ALSO(coded_say))
	gives(returned ? returned == 422 : HEADER_KNOWN(codes)) gives(DHT_SAID(codes) && DHT_WRONG(before) && (said_dht.wrong || (!returned && said_dht.at == (uint32_t) n)))
)
{
	jpeg_says_segment_codes();
	for (int at = 0, size; at < n; at += size)
	LOOP(
		writes(at, size, whole(codes), said_dht, TABLE_SAID ALSO(whole(known_say)) ALSO(coded_say))
		keeps(at >= 0 && at <= n) keeps(HEADER_KNOWN(codes))
		keeps(DHT_SAID(codes) && DHT_WRONG(entered) && (said_dht.wrong || said_dht.at == (uint32_t) at))
		lessens(n - at)
	)
		if (!(size = next_codes(codes, data, at, n)))
			return 422;
	return 0;
}

/* The codes of T.81, K.3.3, like in segments of a file. Pictures of videos (Motion
 * JPEG) don't have them. */
enum { TYPICAL_AC = 29, TYPICAL_COLORS = 208 };
static const uint8_t typical_codes[416] = {
	0x00, 0, 1, 5, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0,
	0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b,
	0x10, 0, 2, 1, 3, 3, 2, 4, 3, 5, 5, 4, 4, 0, 0, 1, 125,
	0x01, 0x02, 0x03, 0x00, 0x04, 0x11, 0x05, 0x12, 0x21, 0x31, 0x41, 0x06, 0x13, 0x51, 0x61, 0x07, 0x22, 0x71,
	0x14, 0x32, 0x81, 0x91, 0xa1, 0x08, 0x23, 0x42, 0xb1, 0xc1, 0x15, 0x52, 0xd1, 0xf0, 0x24, 0x33, 0x62, 0x72,
	0x82, 0x09, 0x0a, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x34, 0x35, 0x36, 0x37,
	0x38, 0x39, 0x3a, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59,
	0x5a, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a, 0x83,
	0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9a, 0xa2, 0xa3,
	0xa4, 0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba, 0xc2, 0xc3,
	0xc4, 0xc5, 0xc6, 0xc7, 0xc8, 0xc9, 0xca, 0xd2, 0xd3, 0xd4, 0xd5, 0xd6, 0xd7, 0xd8, 0xd9, 0xda, 0xe1, 0xe2,
	0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9, 0xfa,
	0x01, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0,
	0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b,
	0x11, 0, 2, 1, 2, 4, 4, 3, 4, 7, 5, 4, 4, 0, 1, 2, 119,
	0x00, 0x01, 0x02, 0x03, 0x11, 0x04, 0x05, 0x21, 0x31, 0x06, 0x12, 0x41, 0x51, 0x07, 0x61, 0x71, 0x13, 0x22,
	0x32, 0x81, 0x08, 0x14, 0x42, 0x91, 0xa1, 0xb1, 0xc1, 0x09, 0x23, 0x33, 0x52, 0xf0, 0x15, 0x62, 0x72, 0xd1,
	0x0a, 0x16, 0x24, 0x34, 0xe1, 0x25, 0xf1, 0x17, 0x18, 0x19, 0x1a, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x35, 0x36,
	0x37, 0x38, 0x39, 0x3a, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58,
	0x59, 0x5a, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a,
	0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9a,
	0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba,
	0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7, 0xc8, 0xc9, 0xca, 0xd2, 0xd3, 0xd4, 0xd5, 0xd6, 0xd7, 0xd8, 0xd9, 0xda,
	0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9, 0xfa,
};

/* Use them for what a sequential file has not said in front of its first scan. Proof: closed-tables */
static void
add_typical_codes(Codes *codes)
PROMISE(
	needs(object(codes, MOST_CODES * sizeof(Codes))) needs(HEADER_KNOWN(codes)) needs(DHT_SAID(codes))
	writes(whole(codes), said_dht, TABLE_SAID ALSO(whole(known_say)) ALSO(coded_say))
	gives(HEADER_KNOWN(codes)) gives(DHT_SAID(codes) && DHT_WRONG(before))
)
{
	jpeg_says_typical(typical_codes);
	for (int i = 0; i < 2; i++) {
		const uint8_t *const p = typical_codes + i * TYPICAL_COLORS;
		if (!codes[i].known) {
			const int size = read_code_table(codes, p, TYPICAL_AC);
			jpeg_says_typical_read(p, TYPICAL_AC, size);
		}
		if (!codes[AC + i].known) {
			const int size = read_code_table(codes, p + TYPICAL_AC, TYPICAL_COLORS - TYPICAL_AC);
			jpeg_says_typical_read(p + TYPICAL_AC, TYPICAL_COLORS - TYPICAL_AC, size);
		}
	}
}

/* Starting at one, take the largest factor of all components so far. */
#define PEAK_FACTOR(r, n, f, top) ((top) >= 1 && \
	((n) < 1 || (r)->component[0].f <= (top)) && ((n) < 2 || (r)->component[1].f <= (top)) && \
	((n) < 3 || (r)->component[2].f <= (top)) && ((n) < 4 || (r)->component[3].f <= (top)) && \
	((top) == 1 || ((n) >= 1 && (r)->component[0].f == (top)) || ((n) >= 2 && (r)->component[1].f == (top)) || \
	 ((n) >= 3 && (r)->component[2].f == (top)) || ((n) >= 4 && (r)->component[3].f == (top))))
#define PEAK_FACTORS(r, n) (PEAK_FACTOR(r, n, h, (r)->most_h) && PEAK_FACTOR(r, n, v, (r)->most_v))
#define DEEP_FRAME(r) ((r)->depth != 8 || (r)->lossless || (r)->most_h > 2 || (r)->most_v > 2 || \
	(r)->component[0].h < (r)->most_h || (r)->component[0].v < (r)->most_v)

/* What the MCUs of a frame are made of */
static void
read_factors(JpegReader *r)
PROMISE(
	needs(object(r, sizeof(*r)) && r->components >= 1 && r->components <= 4)
	writes(r->deep, r->most_h, r->most_v)
	gives(PEAK_FACTORS(r, r->components) && r->deep == DEEP_FRAME(r))
)
{
	const Component *const c = r->component;
	r->most_h = r->most_v = 1;
	for (int i = 0; i < r->components; i++)
	LOOP(
		writes(i, r->most_h, r->most_v)
		keeps(0 <= i && i <= r->components)
		keeps(PEAK_FACTORS(r, i))
		lessens(r->components - i)
	)
	{
		r->most_h = larger(r->most_h, c[i].h);
		r->most_v = larger(r->most_v, c[i].v);
	}
	/* Usually the first one, brightness, has all samples. */
	r->deep = r->depth != 8 || r->lossless || r->most_h > 2 || r->most_v > 2 || c->h < r->most_h || c->v < r->most_v;
}

/* In promises: which components had scans stays. */
#define STILL_SEEN(r, was) ((r)->component[0].seen == was((r)->component[0].seen) && (r)->component[1].seen == was((r)->component[1].seen) && \
	(r)->component[2].seen == was((r)->component[2].seen) && (r)->component[3].seen == was((r)->component[3].seen))

/* DQT and DHT change their own tables. Only a frame header starts a new list of components. */
#define SAME_TABLES(was) (said_dqt.known == was(said_dqt.known) && said_dqt.step == was(said_dqt.step) && said_dqt.wrong == was(said_dqt.wrong))
#define SAME_CODE_TABLES(was) (said_dht.known == was(said_dht.known) && said_dht.count == was(said_dht.count) && \
	said_dht.all == was(said_dht.all) && said_dht.value == was(said_dht.value) && said_dht.wrong == was(said_dht.wrong))
#define INTERVAL_READ(r, data, n) ((n) == 2 ? !returned && (r)->interval == 256 * (data)[0] + (data)[1] : returned == 422 && (r)->interval == before((r)->interval))
#define FRAME_MARKER(m) (((m) >= 0xc0 && (m) <= 0xc3) || ((m) >= 0xc9 && (m) <= 0xcb))
#define SAME_CHANNELS(r, was) ((r)->components == was((r)->components) && ONLY_TABLES(was))

/* A frame in the definition (SOF0, SOF1 or SOF2, with one, three or four components)
 * cannot be refused here. The sample factors and Tq are separate fields. */
#define FRAME_FIELDS(data, k) ((k) >= (data)[5] || ((data)[7 + 3 * (k)] / 16 >= 1 && (data)[7 + 3 * (k)] / 16 <= 4 && \
	(data)[7 + 3 * (k)] % 16 >= 1 && (data)[7 + 3 * (k)] % 16 <= 4 && (data)[8 + 3 * (k)] <= 3))
#define FRAME_FITS(data, n) ((n) >= 9 && (n) == 6 + 3 * (data)[5] && (data)[5] != 2 && (data)[5] <= 4 && \
	((data)[0] == 8 || (data)[0] == 12) && ((data)[3] || (data)[4]) && \
	FRAME_FIELDS(data, 0) && FRAME_FIELDS(data, 1) && FRAME_FIELDS(data, 2) && FRAME_FIELDS(data, 3))
#define ACCEPT_FRAME(r, marker, data, n) gives(!returned || before((r)->components) || (marker) < 0xc0 || (marker) > 0xc2 || !FRAME_FITS(data, n))

/* C, H, V and Tq. For a single component the factors cancel, see gray_size. */
#define FRAME_ENTRY(r, data, k) ((r)->component[k].id == (data)[6 + 3 * (k)] && (r)->component[k].table == (data)[8 + 3 * (k)] && (r)->component[k].table <= 3 && \
	(r)->component[k].h == ((data)[5] == 1 ? 1 : (data)[7 + 3 * (k)] / 16) && (r)->component[k].v == ((data)[5] == 1 ? 1 : (data)[7 + 3 * (k)] % 16))
#define FRAME_READ(r, marker, data, n) ((n) >= 9 && (r)->components == (data)[5] && (n) == 6 + 3 * (r)->components && \
	(r)->progressive == ((marker) == 0xc2 || (marker) == 0xca) && (r)->lossless == ((marker) == 0xc3 || (marker) == 0xcb) && \
	(r)->arithmetic == ((marker) == 0xc9 || (marker) == 0xca || (marker) == 0xcb) && \
	(r)->depth == (data)[0] && (r)->h == 256 * (data)[1] + (data)[2] && (r)->w == 256 * (data)[3] + (data)[4] && \
	PEAK_FACTORS(r, (r)->components) && (r)->deep == DEEP_FRAME(r) && \
	whichever(any_component, (r)->components, FRAME_ENTRY(r, data, any_component)))

static int
read_frame_header(JpegReader *r, int marker, const uint8_t *data, int n)
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && CONTENTS(data, n) && QUANT_SAID(r))
	writes(said_dqt; !r->components: FIELDS(r, w, component))
	gives(COMPONENTS(r) && QUANT_SAID(r) && QUANT_WRONG(before) && STILL_SEEN(r, before))
	gives(SAME_TABLES(before))
	gives(returned || FRAME_READ(r, marker, data, n))
	ACCEPT_FRAME(r, marker, data, n)
)
{
	const int count = n < 6 ? 0 : data[5];
	if (r->components || count < 1)
		return 422;
	if ((count == 2 && !r->plain) || count > 4)
		return 415;
	r->lossless = marker == 0xc3 || marker == 0xcb;
	r->arithmetic = marker == 0xc9 || marker == 0xca || marker == 0xcb;
	r->progressive = marker == 0xc2 || marker == 0xca;
	r->depth = data[0];
	if (n != 6 + 3 * count || (r->lossless ? r->depth < 2 || r->depth > 16 : r->depth != 8 && r->depth != 12))
		return 422;
	r->h = read16(data + 1);
	r->w = read16(data + 3);
	if (!r->w)
		return 422;
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, bytes(r->component, sizeof(r->component)))
		keeps(i >= 0 && i <= count)
		keeps(STILL_SEEN(r, entered))
		keeps(whichever(any_component, i, FRAME_ENTRY(r, data, any_component)))
		keeps(any_component < 0 || any_component >= i || (r->component[any_component].precision[0] == -1 && r->component[any_component].precision[any_level & 63] == -1))
		lessens(count - i)
	)
	{
		Component *const c = &r->component[i];
		const uint8_t *const p = data + 6 + 3 * i;
		c->id = p[0];
		c->h = p[1] >> 4;
		c->v = p[1] & 15;
		c->table = p[2];
		if (c->h < 1 || c->h > 4 || c->v < 1 || c->v > 4 || c->table > 3)
			return 422;
		if (count == 1)
			c->h = c->v = 1;
		memset(c->precision, -1, sizeof(c->precision));
	}
	r->components = count;
	jpeg_says_frame();
	read_factors(r);
	return 0;
}

/* DAC: what arithmetic coding expects in the tables from now on. If something is wrong, that
 * only matters to a scan which needs it. */
static void
read_conditions(JpegReader *r, const uint8_t *data, int n)
PROMISE(
	needs(object(r, sizeof(*r)) && CONTENTS(data, n))
	writes(FIELDS(r, least, low))
)
{
	for (int i = 0; i < n; i += 2)
	LOOP(writes(i, FIELDS(r, least, low)) keeps(i >= 0 && i <= n + 1) lessens(n - i))
	{
		if (data[i] >> 5 || (data[i] & 15) > 3 || i + 1 == n) {
			/* No scan accepts these. */
			memset(r->least, 1, sizeof(r->least));
			memset(r->most, 0, sizeof(r->most));
			memset(r->low, 0, sizeof(r->low));
			return;
		}
		const int slot = data[i] & 3, value = data[i + 1];
		if (data[i] >> 4)
			r->low[slot] = value;
		else {
			r->least[slot] = value & 15;
			r->most[slot] = value >> 4;
		}
	}
}

/* DNL: how many lines the picture has. If it isn't what the frame says, the file is
 * of a kind that nearly no program reads. It only counts right behind the first
 * scan. */
static int
other_height(const JpegReader *r, const uint8_t *data, int n)
PROMISE(needs(object(r, sizeof(*r)) && CONTENTS(data, n)) writes())
{
	return n >= 2 && read16(data) != r->h;
}

/* Whether there is such a segment at this place */
static int
tells_height(const JpegReader *r, const Image *img, size_t at)
PROMISE(needs(object(r, sizeof(*r)) && object(img, sizeof(*img)) && object(img->src, img->len) && at <= img->len) writes())
{
	if (img->len - at < 6 || img->src[at + 1] != 0xdc)
		return 0;
	const uint8_t *const p = img->src + at + 2;
	return other_height(r, p + 2, read16(p) >= 4 ? 2 : 0);
}

/* The transform in a segment of Adobe's programs, and 1. 0 for all others */
INLINE int
adobe_transform(const uint8_t *data, int n)
{
	return n >= 12 && !memcmp(data, "Adobe", 6) ? data[11] + 1 : 0;
}

/* Read what an application says about the picture. at: where it is in the file */
static void
read_application(JpegReader *r, int marker, const Image *img, size_t at, int n)
PROMISE(
	needs(object(r, sizeof(*r)) && object(img, sizeof(*img)) && object(img->src, img->len))
	needs(n >= 0 && n < 1 << 16 && at <= img->len && (size_t) n <= img->len - at)
	writes(FIELDS(r, jfif, data))
)
{
	const uint8_t *const data = img->src + at;
	const int transform = marker == 0xee ? adobe_transform(data, n) : 0;
	/* Behind the first scan, look_ahead() has found what counts. */
	if (r->scans)
		return;
	if (transform)
		r->adobe = transform;
	if (marker == 0xe0)
		r->jfif |= n >= 14 && !memcmp(data, "JFIF", 5);
	take_jpeg_data(&r->data, marker, img->src, at, n);
}

/* Read the contents of a segment. at: where they are in the file. behind: whether the
 * segment is right behind a scan. Proof: closed-tables */
static int
read_contents(JpegReader *r, int marker, const Image *img, size_t at, int n, int behind)
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && object(r->codes, MOST_CODES * sizeof(Codes)))
	needs(object(img, sizeof(*img)) && object(img->src, img->len))
	needs(n >= 0 && n < 1 << 16 && at <= img->len && (size_t) n <= img->len - at && FILE_SAID(r)) needs(HEADER_STATE(r))
	needs(at >= 4 && marker == img->src[at - 3] && n + 2 == 256 * img->src[at - 2] + img->src[at - 1] && r->pos == at + n)
	writes(SEGMENT_CHANGES(r), TABLES_SAY; !r->components: FIELDS(r, w, component))
	gives(COMPONENTS(r) && FILE_SAID(r) && FILE_WRONG(before) && STILL_SEEN(r, before))
	gives(marker == 0xdb || SAME_TABLES(before))
	gives(marker == 0xc4 || SAME_CODE_TABLES(before))
	gives(marker == 0xdd ? INTERVAL_READ(r, img->src + at, n) : r->interval == before(r->interval))
	gives(FRAME_MARKER(marker) || SAME_CHANNELS(r, before))
	gives(marker != 0xdb || said_dqt.wrong || (!returned && said_dqt.at == (uint32_t) n))
	gives(marker != 0xc4 || said_dht.wrong || (!returned && said_dht.at == (uint32_t) n))
	gives(returned || marker < 0xc0 || marker > 0xc2 || FRAME_READ(r, marker, img->src + at, n))
	ACCEPT_FRAME(r, marker, img->src + at, n)
	gives(returned > 0 || HEADER_STATE(r))
)
{
	const uint8_t *const data = img->src + at;
	switch (marker) {
	case 0xc0:
	case 0xc1:
	case 0xc2:
	case 0xc3:
	case 0xc9:
	case 0xca:
	case 0xcb:
		return read_frame_header(r, marker, data, n);
	/* Hierarchical files */
	case 0xc5:
	case 0xc6:
	case 0xc7:
	case 0xcd:
	case 0xce:
	case 0xcf:
	case 0xde:
	case 0xdf:
		return r->components ? 422 : 415;
	case 0xc4:
		return read_code_tables(r->codes, data, n only_proof(, img->src + at, n));
	/* Other files may mention this, too. */
	case 0xcc:
		read_conditions(r, data, n);
		return 0;
	case 0xdb:
		return read_quantization(r, data, n only_proof(, img->src + at, n));
	case 0xdc:
		return behind && r->scans == 1 && other_height(r, data, n) ? 415 : 0;
	case 0xdd:
		if (n != 2)
			return 422;
		r->interval = read16(data);
		return 0;
	/* Comments */
	case 0xfe:
		return 0;
	default:
		if (marker < 0xe0 || marker > 0xef)
			return 422;
		read_application(r, marker, img, at, n);
		return 0;
	}
}

/* Instead of a status: what comes next */
enum { PICTURE_ENDS = -1, SCAN_STARTS = -2, FILE_ENDS = -3 };

/* The length includes its own two bytes. The header of a scan stays for the scan
 * reader. A table segment has to be read here, including its last byte. */
#define SEGMENT_BYTES(img, at) (256 * (img)->src[(at) + 2] + (img)->src[(at) + 3] - 2)
#define WHOLE_SEGMENT(img, at) ((at) <= (img)->len && (img)->len - (at) >= 4 && SEGMENT_BYTES(img, at) >= 0 && \
	(size_t) SEGMENT_BYTES(img, at) <= (img)->len - (at) - 4)
/* Save the position returned by the search. The first FF can be fill,
 * and a table can start any distance behind the header of a scan. */
#define MARKER_AFTER(file, size, start, at) ((at) >= (start) && (at) <= size && NOT_PASSED(file, start, at, size) && \
	((at) == size || (file[at] == 0xff && (size - (at) == 1 || ENDS_SCAN(file[(at) + 1])))))
#define FOUND_MARKER(img, start, at) MARKER_AFTER((img)->src, (img)->len, start, at)
#define FRAME_HERE(img, at) ((img)->src[(at) + 1] >= 0xc0 && (img)->src[(at) + 1] <= 0xc2)
#define HEADER_HERE(img, at) ((at) != 0 && WHOLE_SEGMENT(img, at))

/* Read everything up to the next marker, or a whole segment, unless that is the
 * header of a scan. Proof: closed-tables; no-tables; separate */
static int
read_segment(JpegReader *r, const Image *img only_proof(, size_t *found))
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && object(r->codes, MOST_CODES * sizeof(Codes)))
	needs(object(img, sizeof(*img)) && object(img->src, img->len) && r->pos <= img->len && FILE_SAID(r)) needs(HEADER_STATE(r))
	needs(object(found, sizeof(*found)))
	writes(*found, r->pos, r->behind_scan, SEGMENT_CHANGES(r), TABLES_SAY; !r->components: FIELDS(r, w, component))
	gives(COMPONENTS(r) && r->pos <= img->len && r->pos >= before(r->pos) && (returned || r->pos - before(r->pos) >= 2) && FILE_SAID(r) && FILE_WRONG(before) && STILL_SEEN(r, before))
	gives(before(r->pos) || img->len < 2 || img->src[0] != 0xff || img->src[1] != 0xd8 || (!returned && r->pos == 2))
	gives(!before(r->pos) ? !*found : FOUND_MARKER(img, before(r->pos), *found))
	gives((HEADER_HERE(img, *found) && img->src[*found + 1] == 0xdb) || SAME_TABLES(before))
	gives((HEADER_HERE(img, *found) && img->src[*found + 1] == 0xc4) || SAME_CODE_TABLES(before))
	gives(HEADER_HERE(img, *found) && img->src[*found + 1] == 0xdd ?
		INTERVAL_READ(r, img->src + *found + 4, SEGMENT_BYTES(img, *found)) : r->interval == before(r->interval))
	gives((HEADER_HERE(img, *found) && FRAME_MARKER(img->src[*found + 1])) || SAME_CHANNELS(r, before))
	gives(!*found || *found > img->len || img->len - *found < 2 || img->src[*found + 1] != 0xd9 || (returned == PICTURE_ENDS && r->pos == *found))
	gives(!HEADER_HERE(img, *found) || img->src[*found + 1] != 0xda || (returned == SCAN_STARTS && r->pos == *found))
	gives(!HEADER_HERE(img, *found) || img->src[*found + 1] == 1 || img->src[*found + 1] == 0xd9 || img->src[*found + 1] == 0xda ||
		r->pos == *found + 4 + SEGMENT_BYTES(img, *found))
	gives(!HEADER_HERE(img, *found) || img->src[*found + 1] != 0xdb || said_dqt.wrong || (!returned && said_dqt.at == (uint32_t) SEGMENT_BYTES(img, *found)))
	gives(!HEADER_HERE(img, *found) || img->src[*found + 1] != 0xc4 || said_dht.wrong || (!returned && said_dht.at == (uint32_t) SEGMENT_BYTES(img, *found)))
	gives(!HEADER_HERE(img, *found) || !FRAME_HERE(img, *found) ||
		(returned ? before(r->components) || !FRAME_FITS(img->src + *found + 4, SEGMENT_BYTES(img, *found)) :
		FRAME_READ(r, img->src[*found + 1], img->src + *found + 4, SEGMENT_BYTES(img, *found))))
	gives(returned > 0 || HEADER_STATE(r))
)
{
	const size_t size = img->len;
	only_proof(*found = 0;)
	/* The first marker is for the start, and nothing is in front of it. */
	if (!r->pos) {
		if (size < 2)
			return FILE_ENDS;
		r->pos = 2;
		return img->src[0] == 0xff && img->src[1] == 0xd8 ? 0 : 422;
	}
	const size_t from = r->pos;
	r->pos = skip_scan(img->src, from, size);
	only_proof(*found = r->pos;)
	const uint8_t *const p = img->src + r->pos;
	const size_t left = size - r->pos;
	if (left < 2)
		return FILE_ENDS;
	const int marker = p[1], behind = r->behind_scan;
	r->behind_scan = 0;
	if (marker == 0xd9)
		return PICTURE_ENDS;
	/* This one has no contents, and no meaning. */
	if (marker == 0x01) {
		r->pos += 2;
		return 0;
	}
	if (left < 4)
		return FILE_ENDS;
	const int n = read16(p + 2) - 2;
	if (n < 0)
		return 422;
	if (left - 4 < (size_t) n)
		return FILE_ENDS;
	if (marker == 0xda)
		return SCAN_STARTS;
	const size_t at = r->pos + 4;
	r->pos = at + n;
	return read_contents(r, marker, img, at, n, behind);
}

/* The bytes in the segment that is next, or -1 if it isn't complete */
static int
segment_size(const JpegReader *r, const Image *img)
PROMISE(
	needs(object(r, sizeof(*r)) && object(img, sizeof(*img)) && object(img->src, img->len))
	writes()
	gives(returned >= -1 && returned < 1 << 16)
	gives(returned < 0 || (r->pos <= img->len && img->len - r->pos >= 4 && img->len - r->pos - 4 >= (size_t) returned))
	gives(returned == (WHOLE_SEGMENT(img, r->pos) ? SEGMENT_BYTES(img, r->pos) : -1))
)
{
	if (r->pos > img->len || img->len - r->pos < 4)
		return -1;
	const int n = read16(img->src + r->pos + 2) - 2;
	return n >= 0 && (size_t) n <= img->len - r->pos - 4 ? n : -1;
}

/* ---- Headers of scans ---- */

/* The scan takes exactly the bytes of SOS. The next byte begins the coded data. */
#define SOS_PAYLOAD(r, img) (img)->src + (r)->pos + 4, SEGMENT_BYTES(img, (r)->pos)
#define NEXT_NUMBER(r) ((r)->scans == before((r)->scans) + 1 && (r)->scan->number == (r)->scans && (r)->scans != 0)
/* The table serial is global. Before it wraps, a number from any earlier
 * scan cannot prevent the first scan of the next picture from building tables. */
#define NEXT_CODES(r) ((r)->scan->tables == numbers.last && numbers.last == before(numbers.last) + 1u && \
	(!numbers.last || numbers.shared > before(numbers.last) || numbers.shared != (r)->scan->tables))
#define PAST_SOS(r, img) (NEXT_NUMBER(r) && (r)->scan->pos == (r)->pos && ((r)->scans != 1 || (r)->first_data == (r)->pos) && \
	WHOLE_SEGMENT(img, before((r)->pos)) && \
	(r)->pos == before((r)->pos) + 4 + SEGMENT_BYTES(img, before((r)->pos)))

/* The coefficients of a scan */
#define KIND(s) ((s)->first >= 0 && (s)->first <= (s)->last && (s)->last <= 63 && (s)->low >= 0 && (s)->low <= 13 && (s)->high >= 0 && (s)->high <= 14)

/* Ss, Se, Ah and Al in the last three bytes of SOS. Sequential files always send every bit. */
#define BAND_READ(r, s, p, n) ((n) >= 6 && (p)[0] <= (r)->components && (n) == 4 + 2 * (p)[0] && ((r)->lossless || \
	((s)->first == ((r)->progressive ? (p)[(n) - 3] : 0) && (s)->last == ((r)->progressive ? (p)[(n) - 2] : 63) && \
	(s)->high == ((r)->progressive ? (p)[(n) - 1] / 16 : 0) && (s)->low == ((r)->progressive ? (p)[(n) - 1] % 16 : 0))))
#define VALID_BAND(first, last, high, low, count) (((first) == 0 ? (last) == 0 : (count) == 1 && (first) <= (last) && (last) <= 63) && \
	(high) <= 13 && (low) <= 13 && (!(high) || (high) == (low) + 1))

/* Find out which ones it has, and check that this is possible. */
static int
scan_kind(const JpegReader *r, Scan *s, const uint8_t *p, int n only_proof(, const uint8_t *payload, int length))
PROMISE(
	needs(object(r, sizeof(*r)) && object(s, sizeof(*s)) && CONTENTS(p, n))
	needs(points(payload, p) && length == n)
	writes(s->first, s->last, s->high, s->low, s->predictor, s->shift)
	gives(returned || (KIND(s) && BAND_READ(r, s, p, n)))
	gives(!returned || r->lossless || n < 6 || p[0] > r->components || n != 4 + 2 * p[0] ||
		(r->progressive && !VALID_BAND(p[n - 3], p[n - 2], p[n - 1] / 16, p[n - 1] % 16, p[0])))
)
{
	const int count = n ? p[0] : 0;
	if (count < 1 || count > r->components || n != 4 + 2 * count)
		return 422;
	const uint8_t *const rest = p + 1 + 2 * count;
	s->first = rest[0];
	s->last = rest[1];
	s->high = rest[2] >> 4;
	s->low = rest[2] & 15;
	if (r->lossless) {
		s->predictor = s->first;
		s->shift = s->low;
		const int fits = s->predictor >= 1 && s->predictor <= 7 && !s->last && !s->high && s->shift < r->depth;
		s->first = s->last = s->high = s->low = 0;
		return fits ? 0 : 422;
	}
	/* A sequential scan has everything, also if some old program writes other
	 * numbers. */
	if (!r->progressive) {
		s->first = s->high = s->low = 0;
		s->last = 63;
		return 0;
	}
	if (s->first ? count > 1 || s->last < s->first || s->last > 63 : s->last)
		return 422;
	return s->low > 13 || (s->high && s->high != s->low + 1) ? 422 : 0;
}

/* A successful scan records the missing bits of every level in its band. */
#define SAW_BAND(c, s) ((c)->seen && (!ANY_OF_TABLES || any_level < (s)->first || any_level > (s)->last || (c)->precision[any_level] == (s)->low))

/* Note that component k has these coefficients from now on. Returns 0 if that
 * isn't possible after the scans before it. Proof: no-tables */
static int
add_bits_known(JpegReader *r, int k, const Scan *s)
PROMISE(
	needs(object(r, sizeof(*r)) && k >= 0 && k < 4 && object(s, sizeof(*s)) && KIND(s))
	needs(QUANT_SAID(r) && s->number && k < r->components)
	writes(SEEN(r, k), said_dqt)
	gives(QUANT_SAID(r) && QUANT_WRONG(before) && (returned || said_dqt.wrong))
	gives(!returned || SAW_BAND(&r->component[k], s))
	gives(!returned || r->component[k].seen == (before(r->component[k].seen) ? before(r->component[k].seen) : s->number))
	gives(!returned || !ANY_OF_TABLES || (before(r->component[k].seen) ?
		r->component[k].quant[STEP_PLACE] == before(r->component[k].quant[STEP_PLACE]) :
		(uint16_t) r->component[k].quant[STEP_PLACE] == r->quant[r->component[k].table & 3][any_level]))
)
{
	Component *const c = &r->component[k];
	jpeg_says_component(k, c->table & 3, s->first, s->last, s->high, s->low);
	if (s->first && c->precision[0] < 0) {
		jpeg_says_refused(k, -1, -1);
		return 0;
	}
	only_proof(const int was = c->precision[any_level & 63], was_first = c->precision[0];)
	for (int j = s->first; j <= s->last; j++)
	LOOP(
		writes(j, bytes(c->precision, sizeof(c->precision)))
		keeps(j >= s->first && j <= s->last + 1)
		keeps(c->precision[0] == (!s->first && j ? s->low : was_first))
		keeps(!ANY_OF_TABLES || c->precision[any_level] == (s->first <= any_level && any_level < j ? s->low : was))
		lessens(64 - j)
	)
	{
		if (s->high != larger(0, c->precision[j])) {
			jpeg_says_refused(k, -1, j);
			return 0;
		}
		c->precision[j] = s->low;
	}
	if (c->seen)
		return 1;
	if (!(r->quant_known >> (c->table & 3) & 1) && !r->lossless) {
		jpeg_says_refused(k, c->table & 3, -1);
		return 0;
	}
	for (int j = 0; j < 64; j++)
	LOOP(
		writes(j, bytes(c->quant, sizeof(c->quant)))
		keeps(j >= 0 && j <= 64)
		keeps(!ANY_OF_TABLES || j <= any_level || (uint16_t) c->quant[STEP_PLACE] == r->quant[c->table & 3][any_level])
		lessens(64 - j)
	)
		c->quant[place(j) & 63] = r->quant[c->table & 3][j];
	c->seen = s->number;
	return 1;
}

/* The first new block names the component that got the band. */
#define NAMED_PART(r, s, id_, at) ((s)->parts > (at) && (s)->part[at].component < (r)->components && \
	(r)->component[(s)->part[at].component].id == (id_) && SAW_BAND(&(r)->component[(s)->part[at].component], s))
/* start_row clears a component on its first scan. A mark is never lost and
 * only this scan can add one. */
#define SEEN_ON(c, s, was) ((c).seen == was((c).seen) || (!was((c).seen) && (c).seen == (s)->number))
#define SEEN_IN_SCAN(r, s, was) (SEEN_ON((r)->component[0], s, was) && SEEN_ON((r)->component[1], s, was) && \
	SEEN_ON((r)->component[2], s, was) && SEEN_ON((r)->component[3], s, was))

/* Add h x v blocks of component k to an MCU, with these codes. Proof: separate */
INLINE void
add_blocks(Scan *s, const Component *c, int k, int h, int v, int dc, int ac, int slot)
PROMISE(
	needs(object(s, sizeof(*s)) && object(c, sizeof(*c)) && k >= 0 && k < 4 && h >= 1 && h <= 4 && v >= 1 && v <= 4)
	needs(s->parts >= 0 && s->parts <= MOST_PARTS && s->parts + h * v <= MOST_PARTS && dc >= 0 && dc < AC && ac >= 0 && ac < AC && slot >= 0 && slot < 4)
	writes(s->parts, bytes(s->part, sizeof(s->part)))
	gives(s->part[before(s->parts)].component == k)
	gives(s->parts == before(s->parts) + h * v && PARTS_STAY(s) && PARTS_ADDED(s, dc, ac, slot, before(s->parts)))
	gives(NEW_PLACES(s, c, k, h, v, before(s->parts)))
)
{
	for (int i = 0; i < h * v; i++)
	LOOP(
		writes(i, s->parts, bytes(s->part, sizeof(s->part)))
		keeps(i >= 0 && i <= h * v && s->parts == entered(s->parts) + i)
		keeps(!i || s->part[entered(s->parts)].component == k)
		keeps(PARTS_ADDED(s, dc, ac, slot, entered(s->parts))) keeps(PARTS_STILL(s, entered(s->parts)))
		keeps(NEW_PLACES(s, c, k, h, v, entered(s->parts)))
		lessens(h * v - i)
	)
		s->part[s->parts++] = (Part) { .component = k, .scale = c->scale, .step = h, .x = i % h, .y = i / h, .blocks = h * v - i,
			.dc = dc, .ac = AC + ac, .slot = slot, .stride = c->stride, .row_bytes = c->row_bytes };
}

/* Add the blocks of a component to the MCUs of a scan. id: which one it is.
 * codes: which ones it has, as in the header. alone: whether there is no other
 * component. Proof: any-tables */
static int
add_component(JpegReader *r, Scan *s, int id, int codes, int slot, int alone)
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && object(r->codes, MOST_CODES * sizeof(Codes)))
	needs(object(s, sizeof(*s)) && KIND(s) && s->parts >= 0 && s->parts <= MOST_PARTS && codes >= 0 && codes < 256)
	needs(slot >= 0 && slot < 4) needs(HEADER_KNOWN(r->codes)) needs(QUANT_SAID(r) && s->number)
	needs(SLOT_FITS(s, slot, codes)) needs(!USUAL_KIND(r, s) || SCAN_CODED_BY(s, r->codes))
	writes(ALL_SEEN(r), s->parts, bytes(s->part, sizeof(s->part)), bytes(s->last_dc, sizeof(s->last_dc)), said_dqt ALSO(coded_say))
	gives(!NO_SUMS_THEN(s, before) || NO_SUMS(s))
	gives(s->parts >= 0 && s->parts <= MOST_PARTS)
	gives(returned || (s->parts >= before(s->parts) && PARTS_STAY(s) && PARTS_ADDED(s, codes >> 4, codes & 15, slot, before(s->parts))))
	gives(returned || (codes >> 4 < AC && (codes & 15) < AC))
	gives(returned || !USUAL_KIND(r, s) || SCAN_CODED_BY(s, r->codes))
	gives(QUANT_SAID(r) && QUANT_WRONG(before))
	gives(returned || NAMED_PART(r, s, id, before(s->parts)))
	gives(returned || SEEN_IN_SCAN(r, s, before))
	gives(returned || COMPONENT_RECT(r, s, s->part[before(s->parts)].component, alone, before(s->parts), s->parts))
)
{
	int k = 0;
	/* The same name can mean several of them. */
	while (k < r->components && (r->component[k].id != id || r->component[k].seen == s->number))
	COUNTS(k, r->components)
		k++;
	if (k >= r->components)
		return 422;
	const Component *const c = &r->component[k];
	const int dc = codes >> 4, ac = codes & 15;
	if (dc > 3 || ac > 3)
		return 422;
	SAYS_KNOWN(r->codes, dc);
	SAYS_KNOWN(r->codes, AC + ac);
	const int needs_dc = !s->first && !s->high, known = r->codes[dc].known;
	if (r->arithmetic ? (needs_dc && r->least[dc] > r->most[dc]) || (s->last && (!r->low[ac] || r->low[ac] > 63)) :
		(needs_dc && known != 1 && !(r->lossless && known == LOSSLESS_ONLY)) || (s->last && r->codes[AC + ac].known != 1))
		return 422;
	if (!add_bits_known(r, k, s))
		return 422;
	s->last_dc[k] = 0;
	r->component[k].shift = s->shift;
	const int h = alone ? 1 : c->h, v = alone ? 1 : c->v, first = s->parts;
	if (h < 1 || h > (s->coding ? 4 : 2) || v < 1 || v > 4 || first + h * v > MOST_PARTS)
		return 422;
	add_blocks(s, c, k, h, v, dc, ac, slot);
	return 0;
}

/* Add all components of a scan to its MCUs, as in its header. Proof: closed-tables; separate */
INLINE int
add_components(JpegReader *r, Scan *s, const uint8_t *p, int count only_proof(, const uint8_t *payload, PartOrder *order))
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && object(r->codes, MOST_CODES * sizeof(Codes)) && object(s, sizeof(*s)) && KIND(s) && !s->parts)
	needs(count >= 1 && count <= 4 && object(p, 4 + 2 * count)) needs(HEADER_KNOWN(r->codes)) needs(QUANT_SAID(r) && s->number)
	needs(points(payload, p) && count == p[0] && object(order, sizeof(*order)))
	writes(ALL_SEEN(r), s->parts, bytes(s->part, sizeof(s->part)), bytes(s->last_dc, sizeof(s->last_dc)), said_dqt, *order ALSO(coded_say))
	gives(!NO_SUMS_THEN(s, before) || NO_SUMS(s))
	gives(returned || (s->parts >= count && s->parts <= MOST_PARTS))
	gives(returned || (PARTS_NAMED(s, p, count) && ORDERED_PARTS(r, s, p, count, count, order)))
	gives(returned || FIRST_RUN(s))
	gives(returned || SEEN_IN_SCAN(r, s, before))
	gives(returned || !USUAL_KIND(r, s) || SCAN_CODED_BY(s, r->codes))
	gives(QUANT_SAID(r) && QUANT_WRONG(before))
)
{
	SAYS_NO_PARTS(s, r->codes);
	only_proof(order->first[0] = 0;)
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, ALL_SEEN(r), s->parts, bytes(s->part, sizeof(s->part)), bytes(s->last_dc, sizeof(s->last_dc)), said_dqt, *order ALSO(coded_say))
		keeps(!NO_SUMS_THEN(s, entered) || NO_SUMS(s))
		keeps(i >= 0 && i <= count && s->parts >= i && s->parts <= MOST_PARTS)
		keeps(PARTS_NAMED(s, p, i))
		keeps(FIRST_RUN(s))
		keeps(ORDERED_PARTS(r, s, p, count, i, order))
		keeps(SEEN_IN_SCAN(r, s, entered))
		keeps(!USUAL_KIND(r, s) || SCAN_CODED_BY(s, r->codes))
		keeps(QUANT_SAID(r) && QUANT_WRONG(entered))
		lessens(count - i)
	)
	{
		/* Use the same tables as another component with the same codes. */
		int slot = 0;
		while (slot < i && p[2 + 2 * slot] != p[2 + 2 * i])
		COUNTS(slot, i)
			slot++;
		only_proof(const int before_part = s->parts;)
		const int status = add_component(r, s, p[1 + 2 * i], p[2 + 2 * i], slot, count == 1);
		if (status)
			return status;
		only_proof(__CPROVER_assert(NAMED_PART(r, s, p[1 + 2 * i], before_part), "the scan gives its band to the named component");)
		only_proof(says_part_order(order, i, s->part[before_part].component, s->parts);)
	}
	return 0;
}

/* Prepare the scan with this header. Its kind is known. Proof: any-tables; separate */
static int
start_scan(JpegReader *r, const uint8_t *p, int n only_proof(, const uint8_t *payload, int length))
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && object(r->codes, MOST_CODES * sizeof(Codes)) && object(r->scan, sizeof(Scan)))
	needs(KIND(r->scan) && CONTENTS(p, n) && QUANT_SAID(r) && BAND_READ(r, r->scan, p, n)) needs(HEADER_KNOWN(r->codes))
	needs(points(payload, p) && length == n)
	writes(r->scans, ALL_SEEN(r), whole(r->scan), numbers.last, said_dqt ALSO(begun_says) ALSO(coded_say))
	gives(QUANT_SAID(r) && QUANT_WRONG(before))
	gives(returned || NEXT_NUMBER(r))
	gives(returned || ROW_GROUPS(r->scan))
	gives(returned || SEEN_IN_SCAN(r, r->scan, before))
	gives(returned || NEXT_CODES(r))
	gives(returned || r->arithmetic || r->lossless || r->deep || !r->scan->coding)
	gives(returned || !r->scan->averages || (!r->component[r->scan->part[0].component & 3].scale &&
		!r->component[(r->components - 1) & 3].scale && p[0] == r->components))
	gives(returned || (r->scan->interval == r->interval && r->scan->left == r->interval))
	gives(returned || (r->scan->across == (p[0] > 1 ? r->across : r->component[r->scan->part[0].component & 3].across) &&
		r->scan->down == (p[0] > 1 ? r->down : r->component[r->scan->part[0].component & 3].down)))
	gives(returned || (r->scan->parts >= p[0] && r->scan->parts <= MOST_PARTS && BAND_READ(r, r->scan, p, n)))
	gives(returned || !USUAL_SCAN(r->scan, r->progressive) || SCAN_CODED_BY(r->scan, r->codes))
	gives(returned || !NO_SUMS_THEN(r->scan, before) || CLOSED(begun_says, SCAN_BEGUN(r->scan)))
)
{
	Scan *const s = r->scan;
	const int count = n ? p[0] : 0;
	/* scan_kind() has checked this. */
	if (count < 1 || count > 4 || n < 4 + 2 * count)
		return 422;
	/* A valid file sends each of 14 bits of 64 coefficients once at most. We also read files that
	 * repeat a scan, but not without an end. */
	if (r->scans >= 14 * 64 * (unsigned) r->components) {
		only_proof(__CPROVER_assert(r->scans >= 14 * 64 * (unsigned) r->components, "all scans that can add bits have been counted");)
		return 422;
	}
	s->number = ++r->scans;
	s->parts = 0;
	s->coding = r->arithmetic ? ARITHMETIC_CODES : r->lossless ? LOSSLESS_CODES : r->deep && !s->first ? PLAIN_CODES : USUAL_CODES;
	only_proof(PartOrder order;)
	const int status = add_components(r, s, p, count only_proof(, payload, &order));
	if (status)
		return status;
	/* first_row() knows only one more table for up to five other blocks. */
	const int others = s->part->blocks;
	int mixed = s->parts - others > 5;
	only_proof(int different = -1;)
	for (int i = others; i < s->parts; i++)
	LOOP(
		writes(i, mixed, different)
		keeps(i >= others)
		keeps(mixed || SECOND_RUN(s, others, i))
		keeps(!mixed || s->parts - others > 5 || (different >= others && different < i && different < s->parts &&
			PART_AT(s, different).slot != PART_AT(s, others).slot))
		lessens(s->parts - i)
	)
	{
		mixed |= s->part[i].slot != s->part[others].slot;
		only_proof(if (s->part[i].slot != s->part[others].slot) different = i;)
	}
	s->mixed = mixed;
	only_proof(__CPROVER_assert(ROW_GROUPS(s), "two sets of codes suffice for the first row");)
	only_proof(__CPROVER_assert(!s->mixed || s->parts - others > 5 || (different >= others && different < s->parts &&
		PART_AT(s, different).slot != PART_AT(s, others).slot), "a mixed row has a sixth later block or a different slot");)
	const Component *const c = &r->component[s->part->component & 3];
	s->averages = !s->coding && !r->progressive && !c->scale && !r->component[(r->components - 1) & 3].scale &&
		count == r->components && (count == 1 || (s->parts >= 3 &&
		s->part[s->parts - 3].component == s->part->component && s->part[s->parts - 2].slot == 1 && s->part[s->parts - 1].slot == 1));
	s->across = count > 1 ? r->across : c->across;
	s->down = count > 1 ? r->down : c->down;
	s->lanes = s->lane_loss = 0;
	s->x = s->y = 0;
	s->ends = 0;
	s->fresh = 1;
	s->left = s->interval = r->interval;
	s->tables = ++numbers.last;
	bits_start(&s->bits);
	memcpy(s->arithmetic.least, r->least, sizeof(r->least));
	memcpy(s->arithmetic.most, r->most, sizeof(r->most));
	memcpy(s->arithmetic.low, r->low, sizeof(r->low));
	only_proof(__CPROVER_assert(ORDERED_PARTS(r, s, p, count, count, &order) && PARTS_NAMED(s, p, count), "every block keeps its place and codes from SOS");)
	/* A lossless picture has whole rows between restart markers (H.1.1). */
	return r->lossless && (s->across < 1 || s->interval % s->across) ? 422 : 0;
}

/* Lanes need large tables. They are no help if the blocks are so short that it's
 * easy to predict where they end. If they are very long, many have all of their
 * coefficients, which has no code, so lanes have to stop often. That only pays if
 * the usual way needs most of the values. left: the bytes that follow */
static int
worth_lanes(const JpegReader *r, const Scan *s, size_t left)
PROMISE(needs(object(r, sizeof(*r)) && object(s, sizeof(*s)) && s->parts >= 0 && s->parts <= MOST_PARTS) writes() gives(!returned || (TWO_SLOTS(s, s->parts) && !s->coding && !r->buffered)))
{
	const uint32_t blocks = (uint32_t) s->across * (uint32_t) s->down * (uint32_t) s->parts;
	const int scale = largest_scale(s), wide = scale >= 2;
	int lanes = !r->buffered && !s->coding && blocks >= (uint32_t) lane_limits.blocks &&
		(uint64_t) left * 8 >= (uint64_t) lane_limits.short_blocks[wide] * blocks &&
		(scale != 2 || left <= (uint64_t) lane_limits.long_blocks * blocks);
	for (int i = 0; i < s->parts; i++)
	LOOP(writes(i, lanes) keeps(i >= 0 && i <= s->parts && (!lanes || (!s->coding && !r->buffered && TWO_SLOTS(s, i)))) lessens(s->parts - i))
		lanes &= s->part[i].slot < 2;
	return lanes;
}

/* ---- Which scans are needed ---- */

/* Whether component i needs the last bits of its coefficients. Without them,
 * each one is wrong by a quantization step at most. The squares of each wave of the
 * transform have the sum 1, and all waves are at right angles. So the squared
 * changes of all samples of a block have the same sum as those of its strengths:
 * at most LIMIT, before samples are rounded. The scans with these bits are often
 * the longest. A component keeps its quantization table from its first scan on, but
 * it's not known before. */
static int
last_bits_matter(const JpegReader *r, int i)
PROMISE(needs(object(r, sizeof(*r)) && i >= 0 && i < 4) writes())
{
	enum { LIMIT = 128 };
	const Component *const c = &r->component[i];
	uint32_t squares = 0;
	for (int k = 1; k < 64 && squares <= LIMIT; k++)
	COUNTS(k, 64, squares)
	{
		const uint16_t step = c->quant[place(k) & 63];
		if (PLACES_OF(c->scale & 3)[FOLLOWING(k)])
			squares += (uint32_t) step * step;
	}
	return r->exact || !c->seen || squares > LIMIT;
}

/* What the header of a scan says. component: which one it has, or -1 if there
 * are several of them, or only first coefficients */
typedef struct {
	int component, first, last, high;
} Planned;

/* Remember the header of any one scan. The position kept for later must be
 * the first marker behind that scan's data, including when the next scan
 * uses a different table. */
anything(any_planned_scan);
#define JPEG_HEADER_LENGTH(file, at) (256 * (file)[(at) + 2] + (file)[(at) + 3])
#define SAVED_END(r, file, size, n, at) (any_planned_scan < 0 || any_planned_scan >= (n) || any_planned_scan >= MOST_SCANS || \
	((at) <= (size) && (size) - (at) >= 10 && (file)[at] == 0xff && (file)[(at) + 1] == 0xda && \
	JPEG_HEADER_LENGTH(file, at) >= 8 && (size_t) JPEG_HEADER_LENGTH(file, at) <= (size) - (at) - 2 && \
	MARKER_AFTER(file, size, (at) + 2 + JPEG_HEADER_LENGTH(file, at), (r)->ends_at[any_planned_scan])))

/* Look at a file whose components can come in several scans. at: the marker
 * of the first one. This finds the scans and where they end, and what applications say
 * between them. Returns how many scans there are, but only the first MOST_SCANS are in the
 * list. Proof: no-tables; separate */
static int
look_ahead(JpegReader *r, Planned *scan, const uint8_t *file, size_t at, size_t size only_proof(, size_t *header))
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && object(scan, sizeof(*scan) * MOST_SCANS) && object(file, size) && at <= size)
	needs(object(header, sizeof(*header)))
	writes(*header, whole(scan), bytes(r->ends_at, sizeof(r->ends_at)), r->adobe, r->data)
	gives(returned >= 0 && returned <= MOST_SCANS + 1 && SAVED_END(r, file, size, returned, *header))
)
{
	int n = 0, adobe = 0;
	/* The segments with a color profile, all of them and those in front of a scan.
	 * Any number above 1 counts as 2. */
	unsigned profiles = 0, in_front = 0;
	size_t profile = 0;
	while ((at = skip_scan(file, at, size)) < size && size - at > 4 && file[at + 1] != 0xd9)
	LOOP(
		writes(n, at, adobe, profiles, in_front, profile, *header, whole(scan), bytes(r->ends_at, sizeof(r->ends_at)), r->adobe)
		keeps(n >= 0 && n <= MOST_SCANS + 1 && at <= size && in_front <= profiles && (!profiles || profile < size))
		keeps(SAVED_END(r, file, size, n, *header))
		lessens(size - at)
	)
	{
		only_proof(const size_t here = at; const int counted = n;)
		const uint8_t *const p = file + at + 4;
		const int marker = p[-3], length = read16(p - 2) - 2;
		if (marker == 0x01) {
			at += 2;
			only_proof(__CPROVER_assert(file[here + 1] == 0x01 && at == here + 2 && n == counted, "only TEM has no length");)
			continue;
		}
		/* Whatever is wrong, reading it finds that again. */
		if (length < 0 || size - at - 4 < (size_t) length) {
			only_proof(__CPROVER_assert(JPEG_HEADER_LENGTH(file, here) < 2 || (size_t) JPEG_HEADER_LENGTH(file, here) > size - here - 2,
				"a whole segment never ends the search early");)
			break;
		}
		const int transform = marker == 0xee ? adobe_transform(p, length) : 0;
		if (transform)
			adobe = transform;
		if (marker == 0xe2 && has_jpeg_profile(p, length)) {
			/* Others can follow behind the last scan. */
			if (!profiles)
				profile = at;
			profiles += profiles < 2;
		}
		at += 4 + length;
		only_proof(__CPROVER_assert(at == here + 2 + JPEG_HEADER_LENGTH(file, here), "the next marker search starts after the payload");)
		if (marker != 0xda || length < 6) {
			only_proof(__CPROVER_assert(n == counted && (file[here + 1] != 0xda || JPEG_HEADER_LENGTH(file, here) < 8),
				"each whole scan header counts");)
			continue;
		}
		if (adobe)
			r->adobe = adobe;
		in_front = profiles;
		if (n <= MOST_SCANS)
			n++;
		only_proof(__CPROVER_assert(file[here + 1] == 0xda && JPEG_HEADER_LENGTH(file, here) >= 8 && n == counted + (counted <= MOST_SCANS),
			"only a scan header advances the count");)
		if (n > MOST_SCANS)
			continue;
		int component = -1;
		for (int i = r->components; i-- > 0 && p[0] == 1 && p[3];)
		LOOP(writes(i, component) keeps(i >= 0 && i <= r->components) lessens(i))
			if (r->component[i].id == p[1])
				component = i;
		scan[n - 1] = (Planned) { component, p[3], p[4] & 63, p[5] >> 4 };
		/* The next marker is there, so the loop doesn't pass this data again. */
		only_proof(if (n - 1 == any_planned_scan) *header = here;)
		at = r->ends_at[n - 1] = skip_scan(file, at, size);
	}
	/* Behind the first scan, a profile only counts if it is in a single segment. */
	if (in_front == 1 && !r->data.parts && size - profile > 4) {
		const int length = read16(file + profile + 2) - 2;
		if (length >= 0 && size - profile - 4 >= (size_t) length)
			take_jpeg_data(&r->data, 0xe2, file, profile + 4, length);
	}
	return n;
}

/* Find those of these scans that aren't needed. */
static void
plan_scans(JpegReader *r, const Planned *scan, int count)
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && object(scan, sizeof(*scan) * MOST_SCANS) && count >= 0 && count <= MOST_SCANS)
	writes(bytes(r->unused, sizeof(r->unused)))
)
{
	uint64_t needed[4];
	int all_bits[4];
	for (int i = 0; i < r->components; i++)
	COUNTS(i, r->components, whole(needed), whole(all_bits))
	{
		needed[i] = ((uint64_t) 2 << last_index[r->component[i].scale & 3]) - 2;
		all_bits[i] = last_bits_matter(r, i);
	}
	for (int n = count; n-- > 0;)
	LOOP(writes(n, whole(needed), bytes(r->unused, sizeof(r->unused))) keeps(n >= 0 && n <= count) lessens(n))
	{
		const Planned *const s = &scan[n];
		if (s->component < 0 || s->last < s->first)
			continue;
		const int c = s->component & 3;
		const uint64_t set = ((uint64_t) 2 << (s->last & 63)) - ((uint64_t) 1 << (s->first & 63));
		if (!(set & needed[c]) || (s->high == 1 && !all_bits[c]))
			r->unused[n] = 1;
		/* Reading a refinement takes all that is known before. */
		else if (s->high)
			needed[c] |= set;
	}
}

/* Whether the result doesn't need the current scan */
static int
is_unused(const JpegReader *r)
PROMISE(needs(object(r, sizeof(*r)) && object(r->scan, sizeof(Scan))) writes())
{
	const Scan *const s = r->scan;
	const int c = s->part->component & 3;
	const unsigned k = r->scans - 1;
	return s->first && (!r->component[c].scale || (s->high == 1 && !last_bits_matter(r, c)) || (k < MOST_SCANS && r->unused[k]));
}

/* ---- The first scan ---- */

/* What the components mean. All programs have these rules from libjpeg. */
static int
space_of(const JpegReader *r)
PROMISE(needs(object(r, sizeof(*r))) writes())
{
	const Component *const c = r->component;
	const int adobe = r->adobe;
	if (r->components == 4)
		return adobe > 1 ? YCCK : CMYK;
	if (r->components != 3 || r->jfif)
		return YCC;
	return adobe ? adobe == 1 ? RGB : YCC : r->lossless || (c[0].id == 'R' && c[1].id == 'G' && c[2].id == 'B') ? RGB : YCC;
}

/* What is always true for a frame that read_frame_header() and dimensions_limit()
 * accept. start_picture() looks at it once more, and the functions below rely on
 * it. */
#define FACTORS(r) ( \
	((r)->components >= 1) & ((r)->components <= 4) & \
	((r)->w >= 1) & ((r)->w <= MOST_SAMPLES) & ((r)->h >= 1) & ((r)->h <= MOST_SAMPLES) & \
	((r)->most_h >= 1) & ((r)->most_h <= 4) & ((r)->most_v >= 1) & ((r)->most_v <= 4) & \
	FACTORS_OF(r, 0) & FACTORS_OF(r, 1) & FACTORS_OF(r, 2) & FACTORS_OF(r, 3))
#define FACTORS_OF(r, i) (((i) >= (r)->components) | \
	(((r)->component[i].h >= 1) & ((r)->component[i].h <= (r)->most_h) & ((r)->component[i].v >= 1) & ((r)->component[i].v <= (r)->most_v)))

/* A quotient, rounded up */
static int
divide_up(int a, int b)
PROMISE(needs(a >= 0 && a <= 1 << 20 && b >= 1 && b <= 64) writes() gives(returned >= 0 && returned <= a && returned == (a + b - 1) / b))
{
	return (a + b - 1) / b;
}

/* The last samples of odd sizes are mixed with what is behind the picture. That matters most for small ones. */
INLINE int
small_and_odd(int w, int h)
{
	return w * h <= 512 * 512 && (w | h) & 1;
}

/* Whether a side that has `own` of `from` pixels, but only `hundredths` / 100 of 8 samples, has at least one for each of `to` pixels */
INLINE int
is_enough(int from, int own, int hundredths, int to, int most, int half)
{
	return (int64_t) from * own * hundredths << half >= 800ll * to * most;
}

/* Whether 8 samples of a side become exactly 5, except for a part of the last one */
INLINE int
becomes_five(int from, int own, int to, int most, int half)
{
	const int64_t more = 8ll * to * most - (5ll * from * own << half), one = 8 * most;
	return more < one && more > -one;
}

/* Whether 6 x 6 samples of a block are enough for a plane that would get 8 x 8. half: whether it has half as many columns
 * and rows as the result. The picture loses a bit then, so this is only for effort: "fast". Brightness keeps
 * the long filter then, see start_plane(). Its loss grows fast with more than 4.85 samples for each 8, except at
 * exactly 5, see inverse_6(). Colors hardly lose anything. */
static int
six_for(JpegReader *r, int i, const Image *img, int half)
PROMISE(
	needs(object(r, sizeof(*r)) && FACTORS(r) && i >= 0 && i < r->components && object(img, sizeof(*img)) && SIDES(img))
	needs(half == 0 || half == 1)
	writes(r->component[i].folds)
	gives(returned == 0 || returned == 1)
)
{
	Component *const c = &r->component[i];
	const int across = becomes_five(r->w, c->h, img->width, r->most_h, half), down = becomes_five(r->h, c->v, img->height, r->most_v, half);
	const int most = i ? 600 : 485;
	c->folds = across * FOLD_ACROSS | down * FOLD_DOWN;
	return !small_and_odd(r->w, r->h) && ((across && down) ||
		(is_enough(r->w, c->h, most, img->width, r->most_h, half) && is_enough(r->h, c->v, most, img->height, r->most_v, half)));
}

/* Is this a page with text, or something like it? The steps of the lower frequencies are small, and still most
 * blocks take few bits: they are flat, and the bits belong to a few strong edges.
 *
 * A mean for each block is enough for a photo that gets 8 times smaller, or a bit more. But letters become blurred, because their
 * edges are nowhere near those of the blocks. Twice as many samples in each direction help, but only if hardly any reduction is
 * left behind them: from 1.3 times on, that hides most of the difference. They take up to half as long again, so
 * most photos don't get them. Photos with as few bytes as a page do, because the header doesn't tell them apart from a page that
 * was compressed a lot. Most gain 0 to 3 points of SSIMULACRA2, and such pages 5 to 26. */
INLINE int
is_page(const JpegReader *r, size_t bytes)
{
	/* The mean of the first six steps, times six */
	int steps = 0;
	for (int i = 0; i < 6; i++)
	LOOP(
		writes(i, steps)
		keeps(i >= 0 && i <= 6 && steps >= 0 && steps <= 65535 * i)
		lessens(6 - i)
	)
		steps += r->quant[r->component[0].table & 3][i];
	/* At least about a million pixels: a page needs so many for its letters. And at most 8 bytes for a block, or at most 42 if they are
	 * multiplied by the mean step */
	const uint64_t blocks = (uint64_t) r->w * (uint64_t) r->h / 64;
	return blocks >= 1 << 14 && bytes <= 8 * blocks && (uint64_t) bytes * (uint64_t) steps <= 6 * 42 * blocks;
}

/* Whether twice as many samples in each direction are worth their time for a page: these ones of 8 leave less than 1.3 of them for
 * each new one, and there are few. With one of 8, public files gain 11 points of SSIMULACRA2 for each millisecond, and with two of 8 still 4. But
 * with four of 8, letters are fine already, and it's only 0.3. Above 10 million pixels, twice as many samples take the most time, and nearly all files
 * are photos: a page has 8.7 million at 300 dots per inch. So there it's only for one of 8, and the limit is 1.15. */
INLINE int
more_may_help(int w, int h, int samples, int out_w, int out_h)
{
	const int large = (long long) w * h > 10000000;
	const long long most = large ? 920 : 1040;
	return samples < (large ? 2 : 4) && (100ll * w * samples < most * out_w || 100ll * h * samples < most * out_h);
}

/* Whether the file has one color for 2 x 2 pixels, or fewer */
INLINE int
shares_colors(const JpegReader *r)
{
	return r->components == 3 && !r->deep && r->space == YCC &&
		2 * r->component[1].h <= r->most_h && 2 * r->component[1].v <= r->most_v && 2 * r->component[2].h <= r->most_h && 2 * r->component[2].v <= r->most_v;
}

/* Whether a color of the result comes from several ones of the file, if both are planes */
INLINE int
mixes_colors(const JpegReader *r, const Image *img)
{
	const Component *const c = &r->component[1];
	return r->components > 1 && (img->resized || (!img->whole_colors && (2 * c->h > r->most_h || 2 * c->v > r->most_v)));
}

/* In promises: these sizes are possible. */
#define SQUARE_OF_ONE(r, i) ((r)->component[i].scale >= 0 && (r)->component[i].scale <= 3 && SQUARE_FITS((r)->component[i]))
#define SQUARES_OF(r) ((r)->components <= 4 && ((r)->components < 1 || SQUARE_OF_ONE(r, 0)) && ((r)->components < 2 || SQUARE_OF_ONE(r, 1)) && \
	((r)->components < 3 || SQUARE_OF_ONE(r, 2)) && ((r)->components < 4 || SQUARE_OF_ONE(r, 3)))
/* The number of visible blocks uses the sampling factors, but each row in
 * memory has space for complete MCUs and is rounded up to eight blocks. */
#define SCAN_EXTENT(n, factor, most) (((n) * (factor) + 8 * (most) - 1) / (8 * (most)))
#define SCAN_GRID(r, c) ((c).across == SCAN_EXTENT((r)->w, (c).h, (r)->most_h) && (c).down == SCAN_EXTENT((r)->h, (c).v, (r)->most_v) && \
	(c).stride == (((r)->across * (c).h + 7) & ~7) && (c).row_bytes == ROW_BYTES((c).stride, (c).scale & 3))
/* Choose the size of the blocks of component i. size: of those of the first one.
 * planes: whether the result has planes. What this gives isn't known in
 * the proofs, see SIZES. */
static void
choose_size(JpegReader *r, int i, const Image *img, int size, int planes)
PROMISE(
	needs(object(r, sizeof(*r)) && FACTORS(r) && i >= 0 && i < r->components && object(img, sizeof(*img)) && SIDES(img))
	needs((size == 1 || size == 2 || size == 4 || size == 8) && r->across >= 0 && r->across <= MOST_SAMPLES)
	writes(FIELDS(&r->component[i], size, row_bytes), r->behind)
	gives(SQUARE_OF_ONE(r, i))
	gives(r->progressive || r->lossless || SCAN_GRID(r, r->component[i]))
)
{
	Component *const c = &r->component[i];
	/* The samples of an MCU, as many as the file has */
	const int unit = r->lossless ? 1 : 8, across = unit * r->most_h, down = unit * r->most_v, h = c->h, v = c->v, half = !img->whole_colors;
	int samples = size;
	if (i && planes) {
		/* At least one sample for each color of the result. If the last one is
		 * only a part of a sample, it doesn't count as a whole one. */
		samples = 1;
		while (samples < 8 && (r->w * h * samples << half < img->width * across || r->h * v * samples << half < img->height * down))
		LOOP(
			writes(samples)
			keeps(samples == 1 || samples == 2 || samples == 4 || samples == 8)
			lessens(8 - samples)
		)
			samples *= 2;
	}
	/* Decoding more frequencies of the colors is better than interpolating
	 * them. */
	else if (!r->lossless)
		while (samples < 8 && r->most_h * size % (2 * h * samples) == 0 && r->most_v * size % (2 * v * samples) == 0)
		LOOP(
			writes(samples)
			keeps(samples == 1 || samples == 2 || samples == 4 || samples == 8)
			lessens(8 - samples)
		)
			samples *= 2;
	c->scale = __builtin_ctz(samples);
	c->size = planes && samples == 8 && img->kernel == KERNEL_SHORT && six_for(r, i, img, i && half) ? 6 : samples;
	c->across = divide_up(r->w * h, across);
	c->down = divide_up(r->h * v, down);
	c->width = divide_up(r->w * h * c->size, across);
	c->height = divide_up(r->h * v * c->size, down);
	/* A.1.1 allows e.g. two samples for three pixels. All factors divide 12,
	 * and when producing pixels, samples is a multiple of size. */
	c->horizontal = SAMPLE_SPAN * h * samples / (r->most_h * size);
	c->vertical = SAMPLE_SPAN * v * samples / (r->most_v * size);
	c->stride = (r->across * h + 7) & ~7;
	c->row_bytes = ROW_BYTES(c->stride, c->scale) + (r->progressive ? c->stride * sizeof(uint64_t) : 0);
	/* The arithmetic model in H.1.2.3 needs the categories of the differences
	 * of the row above. Keep them behind its samples. */
	if (r->arithmetic && r->lossless)
		c->row_bytes += UP((size_t) c->stride, 16);
	c->room = v * samples;
	if (v * samples < r->most_v * size)
		r->behind = 1;
}

/* Bound the memory for the coefficients. If they don't fit, all scans are read side by side. */
static int
choose_band(JpegReader *r)
PROMISE(needs(object(r, sizeof(*r)) && COMPONENTS(r)) writes(r->band) gives(r->buffered || r->lossless || (!returned && r->band == 1)))
{
	size_t row = 0;
	for (int i = 0; i < r->components; i++)
	COUNTS(i, r->components, row)
		row += r->component[i].v * r->component[i].row_bytes;
	/* In lossless files, a row needs the one above it. */
	const int least = r->lossless ? 2 : 1;
	r->band = r->buffered ? r->down : least;
	/* So many scans can't be kept. */
	const int many = r->most_kept > MOST_SCANS;
	const size_t memory = many && r->memory < FOR_MANY_SCANS ? FOR_MANY_SCANS : r->memory;
	if (r->buffered && r->down * row > memory) {
		if (many)
			return 413;
		r->band = row < memory / least ? memory / row : least;
	}
	return 0;
}

/* Reduce the samples of component i without turning them into pixels. at: where
 * its plane starts. w, h: the sides of the result before its orientation */
static int
start_plane(JpegReader *r, const Image *img, int i, uint32_t at, int w, int h, int orientation)
PROMISE(
	needs(object(r, sizeof(*r)) && FACTORS(r) && i >= 0 && i < r->components && i < 3 && SQUARE_OF_ONE(r, i))
	needs(object(img, sizeof(*img)) && SIDES(img) && PLANES(img) && at <= PLANES_BYTES(img) && orientation >= 1 && orientation <= 8)
	needs(orientation >= 5 ? img->width == h && img->height == w : img->width == w && img->height == h)
	needs(i < 2 || PLANE(r->plane[1]))
	writes(pointer(r->plane[i]), r->component[i].room, heap)
	gives(returned ? r->plane[i] == NULL : READER_PLANE(r, img, i))
)
{
	Component *const c = &r->component[i];
	const int half = i > 0 && !img->whole_colors, lines = c->v * c->size;
	const Side x = { r->w, w, c->h * c->size, 8 * r->most_h, c->width }, y = { r->h, h, lines, 8 * r->most_v, c->height };
	const int stride = vp8_stride(img->width) >> half, rows = vp8_rows(img->height) >> half;
	const enum Range range = img->target != WEBP_OUT ? JPEG_RANGE : i ? WEBP_COLORS : WEBP_BRIGHTNESS;
	r->plane[i] = NULL;
	/* Six samples of brightness and the short filter would lose too much together. */
	const int lobes = kernel_lobes(!i && c->size == 6 ? KERNEL_LANCZOS : img->kernel);
	/* All of this is always true. */
	if (!SIDE(x) || !SIDE(y) || product(rows, stride) > planes_bytes(img) - at)
		return 422;
	Plane *const p = r->plane[i] = plane_new(x, y, orientation, half, range, lobes, i == 2 ? r->plane[1] : NULL, img->planes + at, stride);
	if (!p)
		return 413;
	/* With some more room than necessary, moving the rows is rare. */
	c->room = 2 * (plane_window(p) + lines);
	return 0;
}

/* Reduce brightness and colors as they are. */
static int
start_planes(JpegReader *r, Image *img, int orientation)
PROMISE(
	needs(object(r, sizeof(*r)) && FACTORS(r) && SQUARES_OF(r) && r->components != 2 && object(img, sizeof(*img)) && SIDES(img) && orientation >= 1 && orientation <= 8)
	needs(NO_PLANES(r))
	writes(img->width, img->height, pointer(img->planes), PLANES_START(r),
		r->component[0].room, r->component[1].room, r->component[2].room, heap)
	gives(returned ? OWNED(img->planes) && ANY_PLANE(r->plane[0]) && ANY_PLANE(r->plane[1]) && ANY_PLANE(r->plane[2]) :
		img->planes != NULL && PLANES(img) && READER_PLANES(r, img))
)
{
	const int w = img->width, h = img->height;
	int status = prepare_planes(img, orientation);
	if (status)
		return status;
	/* Brightness, then both colors with so many bytes each */
	const uint32_t all = planes_bytes(img), color = img->whole_colors ? all / 3 : all / 6;
	if ((status = start_plane(r, img, 0, 0, w, h, orientation)))
		return status;
	if (r->components == 1) {
		memset(img->planes + all - 2 * color, 128, 2 * color);
		return 0;
	}
	status = start_plane(r, img, 1, all - 2 * color, w, h, orientation);
	return status ? status : start_plane(r, img, 2, all - color, w, h, orientation);
}

/* Interpolate reduced colors, and turn the rows into pixels. */
static int
start_pixels(JpegReader *r, Image *img, int orientation)
PROMISE(
	needs(object(r, sizeof(*r)) && FACTORS(r) && r->components != 2 && r->out_w >= 1 && r->out_w <= MOST_SAMPLES && r->out_h >= 1 && r->out_h <= MOST_SAMPLES)
	needs(object(img, sizeof(*img)) && SIDES(img) && RESULT_EMPTY(img) && NO_PIXELS(r))
	writes(img->width, img->height, pointer(img->frame), pointer(img->filter), PIXELS_START(r), heap)
	gives(returned ? OWNED(r->wide) && OWNED(r->sums) && OWNED(r->pixels) && OWNED(img->frame) && ANY_FILTER(img->filter) :
		FRAME(img) && READER_COLORS(r) && READER_PIXELS(r, img))
)
{
	if (r->components > 1) {
		r->wide_stride = 2 * r->out_w + 2 * SLACK;
		r->wide = malloc(WIDE_BYTES(r));
		r->sums = malloc(r->wide_stride * sizeof(*r->sums));
		if (!r->wide || !r->sums)
			return 413;
	}
	const int status = prepare(img, r->out_w, r->out_h, orientation, 0);
	if (status)
		return status;
	r->pixel_stride = 4 * r->out_w;
	return img->filter && !(r->pixels = malloc(RING * r->pixel_stride)) ? 413 : 0;
}

/* In promises: where the memory of a component is */
#define PLACE_OF(r, i) FIELDS(&(r)->component[i], begin, sample_stride)
#define ALL_PLACES(r) PLACE_OF(r, 0), PLACE_OF(r, 1), PLACE_OF(r, 2), PLACE_OF(r, 3)
/* In one band the components are consecutive. These are byte positions
 * computed with the size_t of the reader. */
#define BAND_END(c) ((c).begin + (size_t) (c).v * (c).row_bytes)
#define BAND_PLACES(r, n, end) ((r)->band != 1 || (!(n) ? !(end) : \
	(!(r)->component[0].begin && ((n) == 1 ? (end) : (r)->component[1].begin) == BAND_END((r)->component[0]) && \
	((n) < 2 || ((n) == 2 ? (end) : (r)->component[2].begin) == BAND_END((r)->component[1])) && \
	((n) < 3 || ((n) == 3 ? (end) : (r)->component[3].begin) == BAND_END((r)->component[2])) && \
	((n) < 4 || (end) == BAND_END((r)->component[3])))))

/* Get memory for the coefficients and the samples. Proof: unwind allocate_rows.0:5; separate */
static int
allocate_rows(JpegReader *r)
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && SQUARES_OF(r))
	writes(ALL_PLACES(r), ROWS_START(r), heap)
	gives(returned ? OWNED(r->coefficients) && OWNED(r->samples) : READER_ROWS(r))
	gives(BAND_PLACES(r, r->components, r->room))
)
{
	size_t room = 0, samples = 0;
	for (int i = 0; i < r->components; i++)
	LOOP() /* Unrolled in the proof, counted in the test. */
	{
		Component *const c = &r->component[i];
		c->begin = room;
		room += (size_t) r->band * c->v * c->row_bytes;
		c->sample_begin = samples;
		c->sample_stride = (((size_t) c->stride << c->scale) + SLACK) << (r->deep & 1);
		/* sample_rows() looks for 8 rows if there are 6. */
		samples += ((size_t) c->room + 1 + (1 << c->scale) - c->size) * c->sample_stride;
	}
	/* Vectors at multiples of 16 are never in two lines of the cache. */
	r->room = room;
	r->sample_room = UP(samples, 16);
	r->coefficients = r->room ? aligned_alloc(16, r->room) : NULL;
	r->samples = r->sample_room ? aligned_alloc(16, r->sample_room) : NULL;
	return r->coefficients && r->samples ? 0 : 413;
}

/* In promises: the result at any time, */
#define RESULT_OWNED(img) (OWNED((img)->frame) && OWNED((img)->planes) && ANY_FILTER((img)->filter))

/* What the sequential reader needs for one scan of all components. */
#define COMPONENT_GRID(r, i) ((i) >= (r)->components || (SCAN_GRID(r, (r)->component[i]) && COMPONENT(r, (r)->component[i])))
#define ONE_SCAN_GRID(r) (FACTORS(r) && (r)->band == 1 && BAND_PLACES(r, (r)->components, (r)->room) && \
	(r)->across == SCAN_EXTENT((r)->w, 1, (r)->most_h) && (r)->down == SCAN_EXTENT((r)->h, 1, (r)->most_v) && \
	COMPONENT_GRID(r, 0) && COMPONENT_GRID(r, 1) && COMPONENT_GRID(r, 2) && COMPONENT_GRID(r, 3))

/* Allocate what the first scan needs.
 * Proof: unwind start_picture.0:5; separate */
static int
start_picture(JpegReader *r, Image *img)
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && READER_EMPTY(r))
	needs(object(img, sizeof(*img)) && object(img->src, img->len) && RESULT_EMPTY(img))
	needs(PROFILE(img->profile))
	writes(MADE_SIZES(r), FIELDS(r, space, behind), FIELDS(r, coefficients, plane), PICTURE_BEGINS(img), heap)
	gives(PROFILE_THEN(img->profile))
	gives(COLOR_GRID(img) && (img->whole_colors == before(img->whole_colors) || !img->resized))
	gives(returned ? READER_OWNED(r) && RESULT_OWNED(img) :
		r->components >= 1 && READER_ROWS(r) && NOTHING_KEPT(r) && NO_LANES(r) && READER_RESULT(r, img))
	gives(returned || r->lossless || r->progressive || r->buffered || ONE_SCAN_GRID(r))
)
{
	r->space = space_of(r);
	int status = keep_jpeg_profile(&r->data, img);
	if (status)
		return status;
	const int orientation = r->data.orientation >= 1 && r->data.orientation <= 8 ? r->data.orientation : 1;
	img->transpose = orientation >= 5;
	if ((status = dimensions_limit(img, r->w, r->h, MOST_JPEG_PIXELS)))
		return status;
	if (!FACTORS(r) || r->components == 2)
		return 422;
	const int usual = r->lossless ? 1 : jpeg_scale(r->w, r->h, img->width, img->height);
	r->page = !r->lossless && !r->deep && !img->careful && more_may_help(r->w, r->h, usual, img->width, img->height) && is_page(r, img->len - r->pos);
	const int size = usual << r->page;
	/* More colors than the file has would only take bytes. */
	img->shares = img->may_share && img->whole_colors && !img->resized && shares_colors(r);
	only_proof(__CPROVER_assert(!img->shares || (r->components == 3 && !r->deep && r->space == YCC &&
		r->component[1].h <= r->most_h / 2 && r->component[1].v <= r->most_v / 2 &&
		r->component[2].h <= r->most_h / 2 && r->component[2].v <= r->most_v / 2), "both colors have at most one sample in two by two pixels");)
	if (img->shares)
		img->whole_colors = 0;
	/* Does a photo stay one? */
	const int mixed = mixes_colors(r, img);
	const int planes = !r->deep && r->space == YCC && !(img->only_pixels && mixed) && (img->target == WEBP_OUT ? !img->lossless : img->target == JPEG_OUT || img->target == BASELINE_OUT);
	img->mixed = planes && mixed;
	const int all = r->lossless ? 8 : size, unit = r->lossless ? 1 : 8;
	r->out_w = reduced(r->w, all);
	r->out_h = reduced(r->h, all);
	img->pad_x = padding(r->w, all);
	img->pad_y = padding(r->h, all);
	r->across = divide_up(r->w, unit * r->most_h);
	r->down = divide_up(r->h, unit * r->most_v);
	r->lines = r->most_v * size;
	r->exact = img->target == WEBP_OUT ? img->lossless : img->target != JPEG_OUT && img->target != BASELINE_OUT;
	for (int i = 0; i < r->components; i++)
		choose_size(r, i, img, size, planes);
	if ((status = choose_band(r)))
		return status;
	status = planes ? start_planes(r, img, orientation) : start_pixels(r, img, orientation);
	if (status || (status = allocate_rows(r)))
		return status;
	if (r->band == r->down && !r->lossless)
		clear_last(r);
	/* This is always true. Without it, rows would be missing. */
	return sizes_fit(r) && (planes || columns_fit(r)) ? 0 : 422;
}

/* Get memory to keep the scans of a large file. */
static int
start_kept(JpegReader *r)
PROMISE(
	needs(object(r, sizeof(*r)))
	writes(KEPT_START(r), heap)
	gives(returned ? OWNED(r->kept) && OWNED(r->kept_codes) && OWNED(r->kept_input) : READER_KEPT(r))
)
{
	const int n = r->most_kept;
	r->kept = NULL;
	r->kept_codes = NULL;
	r->kept_input = NULL;
	if (n < 1 || n > MOST_SCANS)
		return 413;
	r->kept = malloc(n * sizeof(Scan));
	r->kept_codes = malloc(n * MOST_CODES * sizeof(Codes));
	r->kept_input = malloc(n * INPUT_ROOM);
	return r->kept && r->kept_codes && r->kept_input ? 0 : 413;
}

/* The data of the current scan is behind its header with n bytes. */
INLINE void
pass_header(JpegReader *r, int n)
PROMISE(
	needs(object(r, sizeof(*r)) && object(r->scan, sizeof(Scan)) && n >= 0 && n < 1 << 16)
	writes(r->skipping, r->pos, r->first_data, r->scan->pos)
	gives(r->pos == before(r->pos) + n + 4 && r->scan->pos == r->pos)
	gives(r->first_data == (r->scans == 1 ? r->pos : before(r->first_data)))
)
{
	r->skipping = is_unused(r);
	r->pos += n + 4;
	if (r->scans == 1)
		r->first_data = r->pos;
	r->scan->pos = r->pos;
}

/* In promises: what this changes besides the reader and the picture */
#define START_TABLES numbers.last, lanes.values, lanes.room, TABLES_SAY

/* The lanes have their own memory. It's only there if they can be used. Proof: any-tables */
static void
allocate_lanes(JpegReader *r)
PROMISE(
	needs(object(r, sizeof(*r)) && object(r->scan, sizeof(Scan)) && NO_LANES(r)) needs(CLOSED(begun_says, SCAN_BEGUN(r->scan)) && HEADER_CODED(r))
	writes(FIELDS(r, lane_memory, lane_size), r->scan->lanes, lanes.values, lanes.room, heap ALSO(begun_says) ALSO(coded_say))
	gives(READER_LANES(r)) gives(CLOSED(begun_says, SCAN_BEGUN(r->scan)) && HEADER_CODED(r))
)
{
	int all = 1;
	lanes_for(largest_scale(r->scan));
	for (int i = 0; i < 3; i++) {
		r->lane_size[i] = lanes_bytes(i);
		r->lane_memory[i] = malloc(r->lane_size[i]);
		all &= r->lane_memory[i] != NULL;
	}
	if (!all)
		for (int i = 0; i < 3; i++) {
			free(r->lane_memory[i]);
			r->lane_memory[i] = NULL;
		}
	r->scan->lanes = all;
}

/* Get ready for the first scan. Proof: closed-tables */
static int
first_scan(JpegReader *r, Image *img)
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && object(r->scan, sizeof(Scan)) && object(r->codes, MOST_CODES * sizeof(Codes)) && READER_EMPTY(r)) needs(HEADER_STATE(r) && NEW_SCAN(r))
	needs(object(img, sizeof(*img)) && object(img->src, img->len) && RESULT_EMPTY(img))
	needs(PROFILE(img->profile) && FILE_SAID(r))
	writes(FIELDS(r, component, base), FIELDS(r, coefficients, lane_size), whole(r->codes), whole(r->scan), START_TABLES, PICTURE_BEGINS(img), heap ALSO(begun_says) ALSO(coded_say) ALSO(whole(known_say)))
	gives(PROFILE_THEN(img->profile)) gives(FILE_SAID(r) && FILE_WRONG(before))
	gives(returned ? READER_OWNED(r) && RESULT_OWNED(img) : READER_STARTED(r, img) && READER_BEGINS_SCAN(r)) gives(returned || HEADER_STATE(r))
	gives(COLOR_GRID(img))
	gives(returned || PAST_SOS(r, img))
	gives(returned || NEXT_CODES(r))
)
{
	const int n = segment_size(r, img);
	if (n < 1)
		return 422;
	const uint8_t *const p = img->src + r->pos + 4;
	int status = scan_kind(r, r->scan, p, n only_proof(, SOS_PAYLOAD(r, img)));
	if (status)
		return status;
	r->buffered = r->progressive || p[0] < r->components;
	Planned scan[MOST_SCANS];
	if (r->buffered)
		r->most_kept = look_ahead(r, scan, img->src, r->pos, img->len only_proof(, &(size_t) { 0 }));
	/* It should be behind the first scan. */
	if (!r->h)
		return tells_height(r, img, skip_scan(img->src, r->pos + 4 + n, img->len)) ? 415 : 422;
	if (!r->progressive && !r->lossless)
		add_typical_codes(r->codes);
	if ((status = start_picture(r, img)) || (status = start_scan(r, p, n only_proof(, SOS_PAYLOAD(r, img)))))
		return status;
	if (r->progressive && r->most_kept <= MOST_SCANS)
		plan_scans(r, scan, r->most_kept);
	pass_header(r, n);
	if (worth_lanes(r, r->scan, img->len - r->pos) && lanes_help(r->scan, img, img->len - r->pos))
		allocate_lanes(r);
	return reads_bands(r) ? start_kept(r) : 0;
}

/* Free everything that is there since the first scan. */
static void
free_memory(JpegReader *r)
PROMISE(
	needs(object(r, sizeof(*r)) && READER_OWNED(r))
	writes(heap)
	frees(READER_MEMORY(r))
)
{
	plane_free(r->plane[0]);
	plane_free(r->plane[1]);
	plane_free(r->plane[2]);
	free(r->coefficients);
	free(r->samples);
	free(r->kept);
	free(r->kept_codes);
	free(r->kept_input);
	for (int i = 0; i < 3; i++)
		free(r->lane_memory[i]);
	free(r->wide);
	free(r->sums);
	free(r->pixels);
}

/* After a failure, the reader and the picture are as empty as before. */
static void
empty_again(JpegReader *r, Image *img)
PROMISE(
	needs(object(r, sizeof(*r)) && READER_OWNED(r) && object(img, sizeof(*img)) && RESULT_OWNED(img))
	writes(FIELDS(r, coefficients, lane_memory), RESULT_START(img), heap)
	frees(img->frame, img->planes, READER_MEMORY(r); FILTER_MEMORY(img->filter))
	gives(READER_EMPTY(r) && RESULT_EMPTY(img))
)
{
	free_memory(r);
	r->plane[0] = r->plane[1] = r->plane[2] = NULL;
	r->lane_memory[0] = r->lane_memory[1] = r->lane_memory[2] = NULL;
	r->coefficients = r->samples = r->kept_input = r->wide = r->pixels = NULL;
	r->kept = NULL;
	r->kept_codes = NULL;
	r->sums = NULL;
	resize_free(img->filter);
	img->filter = NULL;
	free(img->frame);
	free(img->planes);
	img->frame = img->planes = NULL;
}

/* Read everything up to the first scan, and get ready for it. Proof: closed-tables; separate; no-tables */
static int
read_headers(JpegReader *r, Image *img)
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && READER_INPUT(r) && READER_EMPTY(r)) needs(HEADER_STATE(r) && NEW_SCAN(r))
	needs(object(img, sizeof(*img)) && object(img->src, img->len) && RESULT_EMPTY(img))
	needs(PROFILE(img->profile) && FILE_SAID(r))
	writes(READER_BEGINS(r, img), START_TABLES, heap)
	gives(PROFILE_THEN(img->profile))
	gives(COLOR_GRID(img))
	gives(COMPONENTS(r) && (returned ? READER_EMPTY(r) && RESULT_EMPTY(img) : READER_STARTED(r, img) && READER_BEGINS_SCAN(r))) gives(returned || HEADER_STATE(r))
	gives(FILE_SAID(r) && FILE_WRONG(before))
	gives(returned || (NEXT_NUMBER(r) && r->scan->pos == r->pos))
	gives(returned || NEXT_CODES(r))
)
{
	int status = 0;
	if (r->pos > img->len)
		return 422;
	while (!status)
	LOOP(
		writes(status, r->pos, r->behind_scan, SEGMENT_CHANGES(r), FIELDS(r, w, component), TABLES_SAY)
		keeps(COMPONENTS(r) && r->pos <= img->len && (status > 0 || HEADER_STATE(r)))
		keeps(FILE_SAID(r) && FILE_WRONG(entered))
		lessens(!status, img->len - r->pos)
	)
		status = read_segment(r, img only_proof(, &(size_t) { 0 }));
	if (status != SCAN_STARTS)
		return status > 0 ? status : 422;
	if ((status = first_scan(r, img)))
		empty_again(r, img);
	return status;
}

/* ---- All together ---- */

/* Get ready for another scan. Proof: closed-tables */
static int
next_scan(JpegReader *r, const Image *img)
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && object(r->scan, sizeof(Scan)) && object(r->codes, MOST_CODES * sizeof(Codes))) needs(HEADER_STATE(r)) needs(QUANT_SAID(r))
	needs(object(img, sizeof(*img)) && object(img->src, img->len))
	writes(r->pos, FIELDS(r, scans, skipping), ALL_SEEN(r), whole(r->scan), numbers.last, said_dqt ALSO(begun_says) ALSO(coded_say))
	gives(returned || (r->pos <= img->len && r->pos > before(r->pos) && r->buffered)) gives(QUANT_SAID(r) && QUANT_WRONG(before))
	gives(returned || PAST_SOS(r, img))
)
{
	const int n = segment_size(r, img);
	if (!r->buffered || n < 0)
		return 422;
	const uint8_t *const p = img->src + r->pos + 4;
	int status = scan_kind(r, r->scan, p, n only_proof(, SOS_PAYLOAD(r, img)));
	if (status || (status = start_scan(r, p, n only_proof(, SOS_PAYLOAD(r, img)))))
		return status;
	pass_header(r, n);
	return 0;
}

/* In promises: what reading such a scan changes */
#define SCAN_DATA_CHANGES(r) r->pos, r->behind_scan, r->keeping, whole(r->scan), whole(r->input) ALSO(begun_says) ALSO(coded_say)

/* A skipped scan goes to its own saved marker, or searches from the first
 * byte of its data when there is no such position. */
#define SCAN_LIMIT(r) ((r)->scans && (r)->scans <= MOST_SCANS ? (r)->ends_at[(r)->scans - 1] : 0)
#define SKIPPED_TO(r, img) (SCAN_LIMIT(r) >= before((r)->pos) && SCAN_LIMIT(r) <= (img)->len ? \
	(r)->pos == SCAN_LIMIT(r) : FOUND_MARKER(img, before((r)->pos), (r)->pos))

/* Read the data of one of several scans, keep it for later, or pass it. */
static int
read_one_of_scans(JpegReader *r, const Image *img)
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && object(img, sizeof(*img)) && object(img->src, img->len))
	needs(r->room >= 1 && object(r->coefficients, r->room)) needs(READER_KEPT(r)) needs(READER_INPUT(r) && r->pos <= img->len)
	writes(TABLE_CHANGES, SCAN_DATA_CHANGES(r), whole(r->coefficients); IF_ANY(r->kept); IF_ANY(r->kept_codes))
	gives(r->pos <= img->len && (returned || r->pos >= before(r->pos)))
	gives(returned || (!r->skipping && (!r->buffered || r->band >= r->down)) || SKIPPED_TO(r, img))
)
{
	const unsigned k = r->scans - 1;
	const int later = reads_bands(r);
	int status = later && !r->skipping ? keep_scan(r) : 0;
	if (status)
		return status;
	if (later || r->skipping) {
		const size_t end = k < MOST_SCANS ? r->ends_at[k] : 0;
		r->pos = end >= r->pos && end <= img->len ? end : skip_scan(img->src, r->pos, img->len);
	}
	else {
		Scan *const s = r->scan;
		s->codes = r->codes;
		s->bits.bytes = r->input;
		status = read_scan(r, s, img, s->down);
		/* The marker behind it is never in front of what was read before. */
		if (s->pos > img->len || (!status && s->pos < r->pos))
			return 422;
		r->pos = s->pos;
	}
	if (!status)
		r->behind_scan = 1;
	return status;
}

/* Read the data of the current scan, or pass it.
 * Proof: separate; cases FOR_PLANES */
static int
read_scan_data(JpegReader *r, Image *img)
PROMISE(
	FOR_READER(r, img)
	needs(READER_INPUT(r) && r->pos <= img->len && (r->buffered || READER_BEGINS_SCAN(r)))
	writes(SCAN_TABLES)
	writes(SCAN_DATA_CHANGES(r), RESULT_CHANGES(r, img); MEMORY_CHANGES(r))
	gives(r->pos <= img->len && (returned || r->pos >= before(r->pos)))
	gives(returned || !r->buffered || (!r->skipping && r->band >= r->down) || SKIPPED_TO(r, img))
	gives(RESULT_STATE(r, img))
)
{
	if (r->buffered)
		return read_one_of_scans(r, img);
	Scan *const s = r->scan;
	s->codes = r->codes;
	s->bits.bytes = r->input;
	const int status = read_picture(r, s, img);
	/* The marker behind it is never in front of what was read before. */
	if (s->pos > img->len || (!status && s->pos < r->pos))
		return 422;
	r->pos = s->pos;
	if (!status)
		r->behind_scan = 1;
	return status;
}

/* Read the next segment, and the data behind it if that's the header of a scan.
 * Proof: closed-tables; cases FOR_PLANES; no-tables; separate */
INLINE int
read_next(JpegReader *r, Image *img)
PROMISE(
	FOR_READER(r, img)
	needs(READER_INPUT(r) && r->pos <= img->len) needs(HEADER_STATE(r)) needs(FILE_SAID(r))
	writes(JPEG_TABLES)
	writes(PART_CHANGES(r), RESULT_CHANGES(r, img); MEMORY_CHANGES(r))
	gives(returned || (r->pos <= img->len && r->pos > before(r->pos)))
	gives(COMPONENTS(r) && RESULT_STATE(r, img) && (returned > 0 || HEADER_STATE(r)))
	gives(FILE_SAID(r) && FILE_WRONG(before))
)
{
	int status = read_segment(r, img only_proof(, &(size_t) { 0 }));
	if (status == SCAN_STARTS && !(status = next_scan(r, img)))
		status = read_scan_data(r, img);
	return status;
}

/* Read everything behind the first scan, up to the end of the picture.
 * Proof: closed-tables; cases FOR_PLANES */
static int
read_parts(JpegReader *r, Image *img)
PROMISE(
	FOR_READER(r, img)
	needs(READER_INPUT(r) && r->pos <= img->len && RESULT_STATE(r, img)) needs(HEADER_STATE(r)) needs(FILE_SAID(r))
	writes(JPEG_TABLES)
	writes(PART_CHANGES(r), RESULT_CHANGES(r, img); MEMORY_CHANGES(r))
	gives(RESULT_STATE(r, img))
	gives(FILE_SAID(r) && FILE_WRONG(before))
)
{
	int status = 0;
	while (!status)
	LOOP(
		writes(status, JPEG_TABLES, PART_CHANGES(r), RESULT_CHANGES(r, img); MEMORY_CHANGES(r))
		keeps((status || r->pos <= img->len) && COMPONENTS(r) && RESULT_STATE(r, img) && (status > 0 || HEADER_STATE(r)))
		keeps(FILE_SAID(r) && FILE_WRONG(entered))
		lessens(!status, img->len - r->pos)
	)
		status = read_next(r, img);
	return status;
}

/* All scans have been read. Finish the rows that are still in memory.
 * Proof: cases FOR_PLANES */
INLINE int
finish_scans(JpegReader *r, Image *img)
PROMISE(
	FOR_READER(r, img)
	writes(BAND_CHANGES(r, img))
	gives(RESULT_STATE(r, img))
)
{
	if (reads_bands(r))
		return read_bands(r, img);
	if (r->buffered)
		finish_until(r, img, r->down);
	return 0;
}

/* Read all scans.
 * Proof: closed-tables; cases FOR_PLANES */
static int
read_scans(JpegReader *r, Image *img)
PROMISE(
	FOR_READER(r, img)
	needs(READER_INPUT(r) && READER_BEGINS_SCAN(r)) needs(HEADER_STATE(r)) needs(FILE_SAID(r))
	writes(JPEG_TABLES)
	writes(PART_CHANGES(r), RESULT_CHANGES(r, img); MEMORY_CHANGES(r))
	gives(RESULT_STATE(r, img))
	gives(FILE_SAID(r) && FILE_WRONG(before))
)
{
	if (r->pos > img->len)
		return 422;
	int status = read_scan_data(r, img);
	if (!status)
		status = read_parts(r, img);
	return status == PICTURE_ENDS ? finish_scans(r, img) : status > 0 ? status : 422;
}

/* Whether a file only seems to be damaged, because its first scan has another
 * height than the frame says. */
static int
has_other_height(const JpegReader *r, const Image *img)
PROMISE(needs(object(r, sizeof(*r)) && object(img, sizeof(*img)) && object(img->src, img->len)) writes())
{
	const size_t at = r->first_data;
	return at <= img->len && tells_height(r, img, skip_scan(img->src, at, img->len));
}

#include "jpeg-samples.h"

/* The plans for memory rely on this, see native/proofs/Rules.lean. */
_Static_assert(sizeof(Scan) <= 1800 && MOST_CODES * sizeof(Codes) <= 3328 && INPUT_ROOM <= 21504, "a scan needs more memory");

#ifdef CBMC
/* ---- What other files see ----
 *
 * They know less about these promises, see jpeg-reader.h. These functions are only for proofs.
 * After a call, others believe this about a picture, */
static void
others_know(const Image *img)
PROMISE(
	needs(object(img, sizeof(Image)))
	needs(img->frame != NULL || img->planes != NULL || (missing(img->frame) && missing(img->planes) && missing(img->filter)))
	JPEG_RESULT(needs, img, img->frame != NULL || img->planes != NULL)
	writes()
)
{
	(void) img;
}

/* and it's true. Proof: cases FOR_PLANES */
void
check_told(const JpegReader *r, const Image *img)
PROMISE(
	needs(object(r, sizeof(JpegReader)) && object(img, sizeof(Image)) && (HAS_RESULT(img) ? READER_STARTED(r, img) : RESULT_EMPTY(img)))
	writes()
)
{
	others_know(img);
}
#endif

int
jpeg_reader_read(JpegReader *r, Image *img)
{
	jpeg_says_file();
	int status = read_headers(r, img);
	if (status)
		return status;
	status = read_scans(r, img);
	return status == 422 && has_other_height(r, img) ? 415 : status;
}

JpegReader *
jpeg_reader_new(void)
{
	only_proof(const int fill = !bit_list[2][0]; const uint8_t kept = bit_list[ZERO_BYTE][ZERO_SLOT];)
	if (!bit_list[2][0])
		for (int i = 0; i < 256; i++)
		LOOP(
			writes(i, whole(bit_list))
			keeps(i >= 0 && i <= 256 && ZERO_BEFORE(i))
			lessens(256 - i)
		)
			for (int j = 0, n = 0; j < 8; j++)
			LOOP(
				writes(j, n, whole(bit_list))
				keeps(j >= 0 && j <= 8 && n >= 0 && n <= j && n == ZERO_COUNT(i, j))
				keeps(ZERO_BEFORE(i) && (i != ZERO_BYTE || ZERO_SAYS(ZERO_BYTE, j, n)))
				lessens(8 - j)
			)
				if (i >> j & 1)
					bit_list[i][n++] = j;
	only_proof(__CPROVER_assert(fill ? ZERO_BEFORE(256) : bit_list[ZERO_BYTE][ZERO_SLOT] == kept,
		"each bit comes after all the lower bits in its byte");)
	JpegReader *const r = calloc(1, sizeof(*r));
	if (!r)
		return NULL;
	r->memory = MOST_COEFFICIENTS;
	for (int i = 0; i < 4; i++)
	COUNTS(i, 4, bytes(r->most, sizeof(r->most)), bytes(r->low, sizeof(r->low)))
	{
		r->most[i] = 1;
		r->low[i] = 5;
	}
	r->scan = calloc(1, sizeof(Scan));
	r->codes = calloc(MOST_CODES, sizeof(Codes));
	r->input = malloc(INPUT_ROOM);
	if (r->scan && r->codes && r->input)
		return r;
	jpeg_reader_free(r);
	return NULL;
}

void
jpeg_reader_free(JpegReader *r)
{
	if (!r)
		return;
	free_memory(r);
	free(r->scan);
	free(r->codes);
	free(r->input);
	free(r);
}

int
jpeg_scale(int w, int h, int out_w, int out_h)
{
	const int least = least_samples(w, h, out_w, out_h);
	if (least >= 4 && small_and_odd(w, h))
		return 8;
	return next_samples(least);
}
