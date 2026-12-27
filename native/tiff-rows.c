#include <stdlib.h>
#include <string.h>
#include "bytes.h"
#include "simd.h"

/* ---- Promises ---- */

/* In promises: what a reader for the rows of `t` has */
#define IS_TURNED(t) ((t)->reversed && !IS_JPEG(t))
enum { TIFF_MOST_BYTES = 1 << 28 };
#define ROWS_SIZES(r, t) ((r)->all <= TIFF_MOST_BYTES && (r)->most >= (t)->row_bytes && (r)->most <= TIFF_MOST_BATCH * 2 * TIFF_MOST_ROW && \
	(r)->most_data <= (t)->size && (r)->end <= TIFF_MOST_BYTES && (IS_DEFLATE(t) || (r)->end == (r)->most))
#define with_rows(so, r, t) \
	with_space(so, r, t) \
	with_decoder(so, r, t) \
	so(ROWS_STATE(r, t))
#define with_space(so, r, t) \
	so(ROWS_SIZES(r, t)) \
	so(growing((r)->turned, IS_TURNED(t), (r)->most_data + TIFF_SLACK)) \
	so(growing((r)->rows, (t)->compression != TIFF_LZW, (r)->end + ZLIB_SLACK + TIFF_SLACK)) \
	so(object((r)->line, TIFF_LINE_ROOM(t)))
#define with_decoder(so, r, t) \
	so(IS_DEFLATE(t) ? ZLIB_READER((r)->zlib) : missing((r)->zlib)) \
	so((t)->compression == TIFF_LZW ? TIFF_LZW((r)->lzw) : missing((r)->lzw)) \
	so(IS_FAX(t) ? TIFF_FAX((r)->fax) && (r)->fax->w == (t)->part_w : missing((r)->fax)) \
	so(TIFF_IS_LOG(t) ? object((r)->log, sizeof(TiffLog)) && (r)->log->kind == TIFF_LOG_KIND(t) : missing((r)->log)) \
	so(IS_JPEG(t) ? TIFF_JPEG((r)->jpeg) : missing((r)->jpeg))
#define TIFF_LOG_KIND(t) ((t)->compression == TIFF_LOG24 ? LOG_COLORS24 : (t)->channels == 1 ? LOG_GRAY : LOG_COLORS)
/* The current part is inside of the data. The rows that are ready have TIFF_SLACK bytes behind them. */
#define ROWS_STATE(r, t) (ROWS_DATA(r, t) && ROWS_READY(r, t) && (r)->left <= (r)->all && \
	(r)->repeat >= 0 && (r)->repeat <= 129 && (r)->literal >= 0 && (r)->literal <= 128 && \
	(!IS_DEFLATE(t) || ((r)->row <= (r)->out && (r)->out <= (r)->end + ZLIB_OVER)) && \
	((t)->compression != TIFF_LZW || ((r)->row >= LZW_FRONT && (r)->row <= (r)->lzw->done)))
#define ROWS_DATA(r, t) ((IS_TURNED(t) ? (r)->from == 0 && (r)->size <= (r)->most_data : \
	(r)->from <= (t)->size && (r)->size <= (t)->size - (r)->from) && (r)->at <= (r)->size)
#define ROWS_READY(r, t) ((r)->next <= 1 << 30 && (r)->ready <= 1 << 30 && (r)->place >= TIFF_IN_ROWS && (r)->place <= TIFF_IN_STRINGS && \
	((r)->place == TIFF_IN_STRINGS) == ((t)->compression == TIFF_LZW) && \
	(r)->next + (r)->ready <= ROWS_LIMIT(r) && \
	((r)->place != TIFF_IN_DATA || (r)->size - (r)->next - (r)->ready >= TIFF_SLACK))
#define ROWS_LIMIT(r) ((r)->place == TIFF_IN_ROWS ? (r)->end + ZLIB_OVER : (r)->place == TIFF_IN_STRINGS ? (r)->lzw->done : (r)->size)
#define ROWS_WRITES(r, t) (r)->from, (r)->size, (r)->at, (r)->left, (r)->row, (r)->out, (r)->repeat, (r)->literal, (r)->chained, \
	(r)->place, (r)->next, (r)->ready, whole((r)->line); \
	IS_TURNED(t): whole((r)->turned); \
	(t)->compression != TIFF_LZW: whole((r)->rows); \
	(t)->compression == TIFF_LZW: LZW_CHANGES((r)->lzw), whole((r)->lzw->out); \
	IS_DEFLATE(t): ZLIB_CALL_CHANGES((r)->zlib); \
	IS_FAX(t): FAX_CHANGES((r)->fax); \
	TIFF_IS_LOG(t): whole((r)->log); \
	IS_JPEG(t): whole((r)->jpeg)
/* and where a row is which it returned: in the line, or as it was decompressed */
#define TIFF_AS_READ(t) ((t)->bits == 8 && TIFF_PREDICTION(t) == 1 && (t)->compression != TIFF_PIXAR)
#define ROW_START(r, t) ((r)->next - (t)->row_bytes)
#define gives_row(row, r, t) \
	gives(row == NULL || (r)->next >= (t)->row_bytes) \
	gives(row == NULL || (r)->place != TIFF_IN_ROWS || points(row, (r)->rows + ROW_START(r, t))) \
	gives(row == NULL || (r)->place != TIFF_IN_STRINGS || points(row, (r)->lzw->out + ROW_START(r, t))) \
	gives(row == NULL || (r)->place != TIFF_IN_DATA || points(row, ((r)->turned ? (r)->turned : (t)->file) + (r)->from + ROW_START(r, t)))

#define gives_good(...) gives(!returned || (__VA_ARGS__))
#define with_state(so, r, t) \
	so(!IS_DEFLATE(t) || ZLIB_STATE((r)->zlib)) \
	so((t)->compression != TIFF_LZW || LZW_STATE((r)->lzw)) \
	so(!IS_FAX(t) || FAX_STATE((r)->fax)) \
	so(!TIFF_IS_LOG(t) || (r)->log->kind == TIFF_LOG_KIND(t)) \
	so(ROWS_STATE(r, t))

/* In promises: what decompresses a part, if there is anything */
#define needs_decoder(r) \
	needs(r->zlib == NULL || (object(r->zlib, sizeof(ZlibReader)) && object(r->zlib->kept, ZLIB_KEPT + ZLIB_STEP))) \
	needs(r->lzw == NULL || LZW_OWNED(r->lzw)) \
	needs(r->fax == NULL || FAX_OWNED(r->fax)) \
	needs(r->jpeg == NULL || TIFF_JPEG(r->jpeg))
#define DECODER_PARTS(r) r->zlib != NULL: r->zlib, r->zlib->kept; r->lzw != NULL: LZW_MEMORY(r->lzw); \
	r->fax != NULL: FAX_MEMORY(r->fax); r->jpeg != NULL: r->jpeg
#define needs_buffers(r) needs(OWNED(r->turned) && OWNED(r->rows) && OWNED(r->line))

/* What the promises in tiff-rows.h mean here */
#define KNOWS_TIFF_ROWS
#define needs_rows(r) with_rows(needs, r, r->t)
#define gives_rows(r) with_rows(gives_good, r, r->t)
#define rows_stay(r) with_state(gives, r, r->t)
#define ROWS_CHANGES(r) ROWS_WRITES(r, r->t)
#define needs_memory(r) needs_decoder(r) needs_buffers(r) needs(OWNED(r->log))
#define ROWS_FREES(r) heap; r->jpeg != NULL: whole(r->jpeg)
#define ROWS_MEMORY(r) r->turned, r->rows, r->line, r->log; DECODER_PARTS(r)
#define ROOM_AT(p, n) __CPROVER_r_ok(p, n)
#include "tiff-rows.h"

/* How much Deflate decompresses at a time */
enum { WINDOW = 65536 };

int
tiff_part_rows(const Tiff *t, int y)
{
	const int left = t->h - y, rows = t->part_h < left ? t->part_h : left;
	return (rows + t->down_y - 1) / t->down_y;
}

static int
fax_kind(const Tiff *t)
{
	switch (t->compression) {
	case TIFF_FAX_ROWS:
		return FAX_BYTES;
	case TIFF_FAX_WORDS:
		return FAX_WORDS;
	case TIFF_FAX3:
		return t->fax_options & 1 ? FAX_GROUP3_2D : FAX_GROUP3;
	case TIFF_FAX4:
		return FAX_GROUP4;
	default:
		return -1;
	}
}

int
tiff_part(const Tiff *t, uint32_t part, size_t *start, size_t *size)
{
	/* Only the color planes and the alpha plane are read. */
	if (t->planar && t->skip) {
		const uint32_t parts = (uint32_t) t->columns * t->rows;
		if (part >= t->channels * parts)
			part += t->skip * parts;
	}
	if (part >= t->places.count)
		return 422;
	const uint32_t at = tiff_integer(t, t->places, part);
	if (at >= t->size)
		return 422;
	const size_t most = t->size - at;
	uint32_t n = part < t->sizes.count ? tiff_integer(t, t->sizes, part) : 0;
	const int alone = t->places.count == 1;
	/* The size can be missing, and a few programs write a wrong one. Then the data ends where
	 * that of the next part begins, if this is behind it. */
	if (!n && (alone || part >= t->sizes.count)) {
		const uint32_t next = part + 1 < t->places.count ? tiff_integer(t, t->places, part + 1) : 0;
		n = next > at && next - at < most ? next - at : most;
	}
	if (!n || !at || (n > most && !alone && t->compression != TIFF_PLAIN))
		return 422;
	*start = at;
	*size = n < most && t->compression != TIFF_PLAIN ? n : most;
	return 0;
}

/* The most data that a part of this plane has */
static size_t
most_data(const Tiff *t, int plane)
PROMISE(
	needs(TIFF_FILE(t) && TIFF(t) && plane >= 0 && plane < TIFF_MOST_USED)
	writes()
	gives(returned <= t->size)
)
{
	const uint32_t parts = (uint32_t) t->rows * t->columns, first = plane * parts;
	size_t most = 0;
	for (uint32_t i = 0; i < parts; i++)
	LOOP(writes(i, most) keeps(i <= parts && most <= t->size) lessens(parts - i))
	{
		size_t at, size;
		if (!tiff_part(t, first + i, &at, &size) && size > most)
			most = size;
	}
	return most;
}

/* Can several rows be decompressed at a time? */
static int
has_batches(const Tiff *t)
{
	return t->compression == TIFF_PLAIN || t->compression == TIFF_LZW || t->compression == TIFF_PACKBITS || IS_DEFLATE(t);
}

/* What the kind of compression needs */
static int
new_decoder(TiffRows *r)
PROMISE(
	needs(object(r, sizeof(TiffRows)) && TIFF_FILE(r->t) && TIFF(r->t) && ROWS_SIZES(r, r->t))
	needs(missing(r->zlib) && missing(r->lzw) && missing(r->fax) && missing(r->log) && missing(r->jpeg))
	needs(ZLIB_TABLES_RIGHT)
	writes(pointer(r->zlib), pointer(r->lzw), pointer(r->fax), pointer(r->log), pointer(r->jpeg), heap)
	with_decoder(gives_good, r, r->t)
	gives(returned || (missing(r->zlib) && missing(r->lzw) && missing(r->fax) && missing(r->log) && missing(r->jpeg)))
)
{
	const Tiff *const t = r->t;
	if (t->compression == TIFF_LZW)
		return !!(r->lzw = tiff_lzw_new(r->all, r->most));
	if (IS_DEFLATE(t))
		return !!(r->zlib = zlib_new());
	if (IS_JPEG(t))
		return !!(r->jpeg = tiff_jpeg_new());
	if (fax_kind(t) >= 0)
		return !!(r->fax = tiff_fax_new(fax_kind(t), t->part_w));
	if (TIFF_IS_LOG(t)) {
		if (!(r->log = malloc(planned_constant(sizeof(TiffLog), PLAN_TIFF_LOG))))
			return 0;
		tiff_log_start(r->log, TIFF_LOG_KIND(t));
	}
	return 1;
}

/* The buffers. Returns 0 if there isn't enough memory for all of them. */
static int
new_buffers(TiffRows *r, int plane, int batch)
PROMISE(
	needs(object(r, sizeof(TiffRows)) && TIFF_FILE(r->t) && TIFF(r->t))
	needs(plane >= 0 && plane < TIFF_MOST_USED && batch >= 1 && batch <= TIFF_MOST_BATCH && BATCH_FITS(r->t, batch))
	needs(missing(r->turned) && missing(r->rows) && missing(r->line) && r->most_data == 0)
	writes(r->all, r->most, r->end, r->most_data, pointer(r->turned), pointer(r->rows), pointer(r->line), heap)
	with_space(gives_good, r, r->t)
	gives(returned || (OWNED(r->turned) && OWNED(r->rows) && OWNED(r->line)))
)
{
	const Tiff *const t = r->t;
	const uint64_t all = (uint64_t) t->row_bytes * tiff_part_rows(t, 0);
	r->all = all < TIFF_MOST_BYTES ? all : TIFF_MOST_BYTES;
	r->most = r->end = t->row_bytes * (has_batches(t) ? batch : 1);
	int good = 1;
	if (IS_TURNED(t)) {
		r->most_data = most_data(t, plane);
		/* Data without compression can go on up to the end of the file. */
		if (t->compression == TIFF_PLAIN && r->most_data > r->all)
			r->most_data = r->all;
		good = !!(r->turned = malloc(planned(r->most_data + TIFF_SLACK, PLAN_TIFF_TURNED(t->size))));
	}
	if (IS_DEFLATE(t)) {
		const size_t window = (r->most > ZLIB_HISTORY ? r->most : ZLIB_HISTORY) + WINDOW;
		r->end = r->all < window ? r->all : window;
	}
	if (t->compression != TIFF_LZW)
		good &= !!(r->rows = malloc(planned(r->end + ZLIB_SLACK + TIFF_SLACK, PLAN_TIFF_DECODED(t->row_bytes))));
	return good & !!(r->line = malloc(planned(TIFF_LINE_ROOM(t), PLAN_TIFF_LINE(PLAN_LARGER(t->row_bytes, t->line)))));
}

static void
free_buffers(TiffRows *r)
PROMISE(
	needs(object(r, sizeof(TiffRows)))
	needs_buffers(r)
	writes(heap)
	frees(r->turned, r->rows, r->line)
)
{
	free(r->turned);
	free(r->rows);
	free(r->line);
}

int
tiff_rows_open(TiffRows *r, const Tiff *t, int plane, int batch)
{
	const int lzw = t->compression == TIFF_LZW;
	*r = (TiffRows) { .t = t, .row = lzw ? LZW_FRONT : 0, .place = lzw ? TIFF_IN_STRINGS : TIFF_IN_ROWS };
	if (new_buffers(r, plane, batch) && new_decoder(r))
		return 1;
	free_buffers(r);
	return 0;
}

static void
free_decoder(TiffRows *r)
PROMISE(
	needs(object(r, sizeof(TiffRows)))
	needs_decoder(r)
	needs(ZLIB_TABLES_RIGHT)
	writes(ZLIB_TABLES)
	writes(heap; r->jpeg != NULL: whole(r->jpeg))
	frees(DECODER_PARTS(r))
	gives(ZLIB_TABLES_RIGHT)
)
{
	if (r->zlib)
		zlib_free(r->zlib);
	tiff_lzw_free(r->lzw);
	tiff_fax_free(r->fax);
	tiff_jpeg_free(r->jpeg);
}

void
tiff_rows_close(TiffRows *r)
{
	free_decoder(r);
	free_buffers(r);
	free(r->log);
}

/* The same bits from the other end */
static uint8_t
turned(unsigned v)
{
	v = (v & 0x55) << 1 | (v >> 1 & 0x55);
	v = (v & 0x33) << 2 | (v >> 2 & 0x33);
	return v << 4 | v >> 4;
}

/* Find the data of a part, and turn the bits if that's necessary. */
static int
find_data(TiffRows *r, uint32_t part)
PROMISE(
	needs(object(r, sizeof(TiffRows)) && TIFF_FILE(r->t) && TIFF(r->t) && r->most_data <= r->t->size && ROWS_DATA(r, r->t))
	needs(growing(r->turned, IS_TURNED(r->t), r->most_data + TIFF_SLACK))
	writes(r->from, r->size, r->at, r->next, r->ready; IS_TURNED(r->t): whole(r->turned))
	gives(ROWS_DATA(r, r->t) && r->next == 0 && r->ready == 0)
	gives(returned ? r->from == before(r->from) && r->size == before(r->size) && r->at == before(r->at) : r->at == 0)
)
{
	size_t at, size;
	const int status = tiff_part(r->t, part, &at, &size);
	r->next = r->ready = 0;
	if (status)
		return status;
	if (r->turned) {
		/* Rows without compression don't need more. */
		size = size < r->most_data ? size : r->most_data;
		for (size_t i = 0; i < size; i++)
		COUNTS(i, size, whole(r->turned))
			r->turned[i] = turned(r->t->file[at + i]);
		at = 0;
	}
	r->from = at;
	r->size = size;
	r->at = 0;
	return 0;
}

/* The data of the current part */
static const uint8_t *
tiff_data(const TiffRows *r)
{
	return (r->turned ? r->turned : r->t->file) + r->from;
}

int
tiff_rows_data(TiffRows *r, uint32_t part, const uint8_t **in, size_t *size)
{
	r->place = TIFF_IN_ROWS;
	const int status = find_data(r, part);
	if (status)
		return status;
	*in = tiff_data(r);
	*size = r->size;
	return 0;
}

int
tiff_rows_start(TiffRows *r, uint32_t part, int rows)
{
	const Tiff *const t = r->t;
	const uint64_t bytes = (uint64_t) t->row_bytes * rows;
	r->left = bytes < r->all ? bytes : r->all;
	r->next = r->ready = r->chained = 0;
	r->place = t->compression == TIFF_LZW ? TIFF_IN_STRINGS : TIFF_IN_ROWS;
	const int joined = IS_JPEG(t) && t->joined, status = joined ? 0 : find_data(r, part);
	if (status)
		return status;
	if (IS_JPEG(t))
		return tiff_jpeg_start(r->jpeg, t, joined ? 0 : r->from, joined ? 0 : r->size, rows);
	const uint8_t *const in = tiff_data(r);
	r->row = r->out = 0;
	r->repeat = r->literal = 0;
	if (t->compression == TIFF_LZW) {
		tiff_lzw_start(r->lzw, in, r->size);
		r->row = LZW_FRONT;
	}
	if (IS_FAX(t))
		tiff_fax_start(r->fax, in, r->size);
	if (IS_DEFLATE(t))
		zlib_restart(r->zlib);
	return 0;
}

/* ---- The kinds of compression ---- */

/* In promises: a loop that takes vectors of bytes */
#define VECTORS(i, n, ...) LOOP(writes(i, __VA_ARGS__) keeps((i) < (n) + 16) lessens((n) + 16 - (i)))

/* In promises: the parts of a reader which its functions for some kinds of compression need */
#define ROWS_FILE(r) (object(r, sizeof(TiffRows)) && TIFF_FILE((r)->t) && TIFF((r)->t) && ROWS_SIZES(r, (r)->t))
#define needs_data(r) \
	needs(growing((r)->turned, IS_TURNED((r)->t), (r)->most_data + TIFF_SLACK)) \
	needs(ROWS_DATA(r, (r)->t))
#define ROWS_BUFFER(r) object((r)->rows, (r)->end + ZLIB_SLACK + TIFF_SLACK)

/* Rows without compression are in the file, except for the last ones: behind these,
 * there isn't enough that can be read. */
static int
plain_rows(TiffRows *r, size_t n)
PROMISE(
	needs(ROWS_FILE(r) && r->t->compression == TIFF_PLAIN && n <= r->most && ROWS_BUFFER(r))
	needs_data(r)
	needs(r->place == TIFF_IN_ROWS && r->next == 0)
	writes(r->place, r->next, r->at, whole(r->rows))
	gives(r->at <= r->size && (r->place == TIFF_IN_ROWS ? r->next == 0 : r->place == TIFF_IN_DATA && r->next <= r->size))
	gives(!returned || r->place == TIFF_IN_ROWS || (n <= r->size - r->next && r->size - r->next - n >= TIFF_SLACK))
	gives(returned || r->place == TIFF_IN_ROWS)
)
{
	const size_t left = r->size - r->at;
	if (left < n)
		return 0;
	if (left - n >= TIFF_SLACK) {
		r->place = TIFF_IN_DATA;
		r->next = r->at;
	}
	else
		memcpy(r->rows, tiff_data(r) + r->at, n);
	r->at += n;
	return 1;
}

static size_t
larger_size(size_t a, size_t b)
{
	return a > b ? a : b;
}

static int
deflate_rows(TiffRows *r, size_t n)
PROMISE(
	needs(ROWS_FILE(r) && IS_DEFLATE(r->t) && n <= r->left && r->left <= r->all && ROWS_BUFFER(r))
	needs_data(r)
	needs(ZLIB_READER(r->zlib) && r->row <= r->out && r->out <= r->end + ZLIB_OVER)
	needs(ZLIB_TABLES_RIGHT)
	writes(ZLIB_TABLES)
	writes(r->next, r->row, r->out, whole(r->rows), ZLIB_CALL_CHANGES(r->zlib))
	gives(ZLIB_TABLES_RIGHT && ZLIB_STATE(r->zlib))
	gives(r->row <= r->out && r->out <= r->end + ZLIB_OVER)
	gives(returned ? r->next <= r->row && r->row - r->next == n : r->next == before(r->next))
)
{
	while (r->out - r->row < n)
	LOOP(
		writes(r->row, r->out, whole(r->rows), ZLIB_CALL_CHANGES(r->zlib))
		keeps(ZLIB_TABLES_RIGHT && ZLIB_STATE(r->zlib))
		keeps(r->row <= r->out && r->out <= r->end + ZLIB_OVER)
		lessens(r->out - r->row < n ? n - (r->out - r->row) : 0)
	)
	{
		if (r->out >= r->end) {
			/* Later matches can start so far back. */
			const size_t rest = r->out - r->row, kept = larger_size(rest, r->out < ZLIB_HISTORY ? r->out : ZLIB_HISTORY), from = r->out - kept;
			memmove(r->rows, r->rows + from, kept);
			r->row -= from;
			r->out = kept;
		}
		const size_t last = r->row + r->left, stop = last < r->end ? last : r->end;
		if (r->out >= stop)
			return 0;
		const int result = zlib_read(r->zlib, tiff_data(r), r->size, r->rows, &r->out, stop);
		/* Some files have more data than the rows need, or a damaged end behind it. */
		if (result == ZLIB_MORE || (result != ZLIB_FULL && r->out - r->row < n))
			return 0;
	}
	r->next = r->row;
	r->row += n;
	return 1;
}

static int
lzw_rows(TiffRows *r, size_t n)
PROMISE(
	needs(ROWS_FILE(r) && r->t->compression == TIFF_LZW)
	needs_data(r)
	needs(TIFF_LZW(r->lzw) && r->row >= LZW_FRONT && r->row <= r->lzw->done)
	writes(r->place, r->next, r->row, LZW_CHANGES(r->lzw), whole(r->lzw->out))
	gives(LZW_STATE(r->lzw) && r->row >= LZW_FRONT && r->row <= r->lzw->done && r->place == TIFF_IN_STRINGS)
	gives(returned ? r->next <= r->row && r->row - r->next == n : r->next == before(r->next))
)
{
	r->place = TIFF_IN_STRINGS;
	if (!tiff_lzw_read(r->lzw, tiff_data(r), r->size, &r->row, n))
		return 0;
	r->next = r->row;
	r->row += n;
	return 1;
}

/* What is left of the last code */
#define CODE_REST(repeat, literal) (repeat >= 0 && repeat <= 129 && literal >= 0 && literal <= 128)

/* Section 9 of TIFF 6.0. Some programs let runs go on in the next row. */
static int
packbits_rows(TiffRows *r, size_t n)
PROMISE(
	needs(ROWS_FILE(r) && r->t->compression == TIFF_PACKBITS && n <= r->most && ROWS_BUFFER(r))
	needs_data(r)
	needs(CODE_REST(r->repeat, r->literal))
	writes(r->at, r->repeat, r->literal, whole(r->rows))
	gives(r->at <= r->size && CODE_REST(r->repeat, r->literal))
)
{
	const uint8_t *const in = tiff_data(r);
	size_t x = 0, at = r->at;
	int repeat = r->repeat, literal = r->literal;
	while (x < n)
	LOOP(
		writes(x, at, repeat, literal, whole(r->rows))
		keeps(x <= n && at <= r->size && CODE_REST(repeat, literal))
		lessens(n - x + (r->size - at))
	)
	{
		if (!repeat && !literal) {
			if (r->size - at < 2)
				return 0;
			const int code = (int8_t) in[at++];
			if (code >= 0)
				literal = code + 1;
			else if (code != -128)
				repeat = 1 - code;
			continue;
		}
		const size_t count = repeat ? repeat : literal, some = count < n - x ? count : n - x;
		if (r->size - at < (repeat ? 1 : some))
			return 0;
		/* Whole vectors, if they can be read. Codes have up to 128 bytes. */
		uint8_t *const out = r->rows + x;
		if (repeat) {
			const vec v = wasm_i8x16_splat(in[at]);
			for (size_t i = 0; i < some; i += 16)
			VECTORS(i, some, whole(r->rows))
				wasm_v128_store(out + i, v);
			repeat -= some;
			at += !repeat;
		}
		else {
			if (r->size - at >= some + 16)
				for (size_t i = 0; i < some; i += 16)
				VECTORS(i, some, whole(r->rows))
					wasm_v128_store(out + i, wasm_v128_load(in + at + i));
			else
				memcpy(out, in + at, some);
			literal -= some;
			at += some;
		}
		x += some;
	}
	r->at = at;
	r->repeat = repeat;
	r->literal = literal;
	return 1;
}

/* Scans of ThunderWare: gray with four bits. The first two bits of a byte say what the others are:
 * a run of the last pixel, differences of two or three bits, or a pixel. */
static int
thunder_row(TiffRows *r)
PROMISE(
	needs(ROWS_FILE(r) && r->t->compression == TIFF_THUNDER && ROWS_BUFFER(r))
	needs_data(r)
	writes(r->at, whole(r->rows))
	gives(r->at <= r->size)
)
{
	enum { RUN, DIFFERENCES_2, DIFFERENCES_3, PIXEL };
	static const int8_t two[4] = { 0, 1, 0, -1 }, three[8] = { 0, 1, 2, 3, 0, -3, -2, -1 };
	const int w = r->t->part_w;
	int x = 0, last = 0;
	const uint8_t *const in = tiff_data(r);
	uint8_t *const out = r->rows;
	memset(out, 0, r->t->row_bytes);
#define PUT(v) do { \
	last = (v) & 15; \
	if (x == w) \
		return 0; \
	out[x / 2] |= x % 2 ? last : last << 4; \
	x++; \
} while (0)
	while (x < w)
	LOOP(
		writes(x, last, r->at, whole(out))
		keeps(x >= 0 && x <= w && last >= 0 && last <= 15 && r->at <= r->size)
		lessens(r->size - r->at)
	)
	{
		if (r->at == r->size)
			return 0;
		const int code = in[r->at++];
		switch (code >> 6) {
		case RUN:
			for (int i = code & 63; i; i--)
			LOOP(writes(i, x, last, whole(out)) keeps(i >= 0 && x >= 0 && x <= w && last >= 0 && last <= 15) lessens(i))
				PUT(last);
			break;
		case DIFFERENCES_2:
			for (int shift = 4; shift >= 0; shift -= 2)
			LOOP(writes(shift, x, last, whole(out)) keeps(shift >= -2 && shift <= 4 && x >= 0 && x <= w && last >= 0 && last <= 15) lessens(shift + 2))
			{
				const int v = code >> shift & 3;
				if (v != 2)
					PUT(last + two[v]);
			}
			break;
		case DIFFERENCES_3:
			for (int shift = 3; shift >= 0; shift -= 3)
			LOOP(writes(shift, x, last, whole(out)) keeps(shift >= -3 && shift <= 3 && x >= 0 && x <= w && last >= 0 && last <= 15) lessens(shift + 3))
			{
				const int v = code >> shift & 7;
				if (v != 4)
					PUT(last + three[v]);
			}
			break;
		case PIXEL:
			PUT(code);
		}
	}
#undef PUT
	return 1;
}

/* Pictures of NeXT computers: gray with two bits. 0 is a row without compression, and 64 one with
 * a part that isn't white. Other rows consist of runs. The last rows can be missing. */
static int
next_row(TiffRows *r)
PROMISE(
	needs(ROWS_FILE(r) && r->t->compression == TIFF_NEXT && ROWS_BUFFER(r))
	needs_data(r)
	writes(r->at, whole(r->rows))
	gives(r->at <= r->size)
)
{
	uint8_t *const out = r->rows;
	const uint8_t *const in = tiff_data(r) + r->at;
	const size_t left = r->size - r->at, stride = r->t->row_bytes;
	memset(out, 255, stride);
	if (!left)
		return 1;
	if (in[0] == 0) {
		if (left - 1 < stride)
			return 0;
		memcpy(out, in + 1, stride);
		r->at += 1 + stride;
		return 1;
	}
	if (in[0] == 64) {
		if (left < 5)
			return 0;
		const size_t start = big16(in + 1), n = big16(in + 3);
		if (start + n > stride || left - 5 < n)
			return 0;
		memcpy(out + start, in + 5, n);
		r->at += 5 + n;
		return 1;
	}
	const int w = r->t->line;
	size_t at = 0;
	for (int x = 0; x < w; at++)
	LOOP(writes(x, at, whole(out)) keeps(x >= 0 && x <= w && at <= left) lessens(left - at))
	{
		if (at == left)
			return 0;
		for (int i = in[at] & 63; i && x < w; i--, x++)
		LOOP(writes(i, x, whole(out)) keeps(i >= 0 && x >= 0 && x <= w) lessens(i))
			out[x / 4] ^= (3 - (in[at] >> 6)) << (6 - x % 4 * 2);
	}
	r->at += at;
	return 1;
}

static int
log_row(TiffRows *r)
PROMISE(
	needs(ROWS_FILE(r) && TIFF_IS_LOG(r->t) && ROWS_BUFFER(r) && object(r->line, TIFF_LINE_ROOM(r->t)))
	needs_data(r)
	needs(object(r->log, sizeof(TiffLog)) && r->log->kind == TIFF_LOG_KIND(r->t))
	writes(r->at, whole(r->rows), whole(r->line))
	gives(r->at <= r->size)
)
{
	const size_t n = tiff_log_row(r->log, tiff_data(r) + r->at, r->size - r->at, r->line, r->rows, r->t->part_w);
	r->at += n;
	return n > 0;
}

uint8_t *
tiff_own_row(TiffRows *r)
{
	r->place = TIFF_IN_ROWS;
	r->next = 0;
	r->ready = r->t->row_bytes;
	return r->rows;
}

/* Decompress the next n bytes. */
static int
decompress(TiffRows *r, size_t n)
{
	const Tiff *const t = r->t;
	if (t->compression == TIFF_LZW)
		return lzw_rows(r, n);
	if (IS_DEFLATE(t))
		return deflate_rows(r, n);
	if (IS_JPEG(t))
		return tiff_jpeg_row(r->jpeg, t, r->rows);
	if (IS_FAX(t))
		return tiff_fax_row(r->fax, tiff_data(r), r->size, r->rows);
	if (TIFF_IS_LOG(t))
		return log_row(r);
	switch (t->compression) {
	case TIFF_PLAIN:
		return plain_rows(r, n);
	case TIFF_PACKBITS:
		return packbits_rows(r, n);
	case TIFF_THUNDER:
		return thunder_row(r);
	case TIFF_NEXT:
		return next_row(r);
	default:
		return 0;
	}
}

/* The next row as it is decompressed */
static const uint8_t *
raw_row(TiffRows *r)
PROMISE(
	needs(object(r, sizeof(TiffRows)) && TIFF_FILE(r->t) && TIFF(r->t) && ROWS_SIZES(r, r->t))
	needs(growing(r->turned, IS_TURNED(r->t), r->most_data + TIFF_SLACK))
	needs(growing(r->rows, r->t->compression != TIFF_LZW, r->end + ZLIB_SLACK + TIFF_SLACK))
	needs(r->t->compression == TIFF_LZW ? TIFF_LZW(r->lzw) : missing(r->lzw))
	needs(ROWS_STATE(r, r->t))
	writes(r->next, r->ready)
	gives(ROWS_STATE(r, r->t))
	gives_row(returned, r, r->t)
)
{
	const Tiff *const t = r->t;
	if (r->ready < t->row_bytes)
		return NULL;
	const size_t at = r->next;
	r->next += t->row_bytes;
	r->ready -= t->row_bytes;
	return (r->place == TIFF_IN_ROWS ? r->rows : r->place == TIFF_IN_DATA ? tiff_data(r) : r->lzw->out) + at;
}

/* The samples of a row */
static const uint8_t *
row_as_samples(TiffRows *r, const uint8_t *raw, const uint16_t *pixar)
PROMISE(
	needs(object(r, sizeof(TiffRows)) && TIFF_SHAPE(r->t) && TIFF_LINES(r->t, raw, r->line))
	needs(growing(pixar, r->t->compression == TIFF_PIXAR, 4096))
	writes(r->chained, whole(r->line))
	gives(TIFF_AS_READ(r->t) ? points(returned, raw) : points(returned, r->line))
)
{
	const Tiff *const t = r->t;
	if (t->compression == TIFF_PIXAR) {
		tiff_pixar_samples(t, pixar, raw, r->line, &r->chained);
		return r->line;
	}
	if (!TIFF_SHARED(t))
		return tiff_samples(t, raw, r->line);
	if (tiff_prediction(t) == 1)
		return raw;
	tiff_shared_samples(t, raw, r->line, &r->chained);
	return r->line;
}

const uint8_t *
tiff_next_samples(TiffRows *r, const uint16_t *pixar)
{
	if (!r->ready) {
		const size_t n = r->left < r->most ? r->left : r->most;
		if (r->t->compression != TIFF_LZW)
			r->place = TIFF_IN_ROWS;
		r->next = 0;
		if (!n || !decompress(r, n))
			return NULL;
		r->left -= n;
		r->ready = n;
	}
	const uint8_t *const raw = raw_row(r);
	return raw ? row_as_samples(r, raw, pixar) : NULL;
}
