/* Read the first picture of a TIFF file. Its rows go to the resizer as soon as they are
 * complete: a few of a strip at a time, or a row of tiles. */
#include <stdlib.h>
#include <string.h>
#include "codec.h"
#include "simd.h"
#include "tiff-jpeg.h"
#include "tiff-pixels.h"
#include "tiff-rows.h"
#include "tiff-samples.h"
#include "webp-reader.h"

enum {
	BATCH = 8,                     /* rows of pixels at a time */
	BATCH_BYTES = 65536,           /* or fewer, if they are long */
	MOST_PARTS = 65536,
	MOST_RAW = 1 << 29,            /* the bytes of all rows before their conversion */
	MOST_BAND = 1 << 22,           /* the pixels of a row of tiles */
};

typedef struct {
	const Tiff *t;
	const Tiff *chroma;            /* the dimensions of smaller Cb and Cr planes, if any */
	TiffRows *planes;              /* the rows of each plane, or of everything */
	int plane_count;
	int batch;                     /* rows of pixels at a time */
	uint8_t *joined;               /* planes: a row with all samples of a pixel */
	uint8_t *tile_row;             /* a row of pixels which is wider than it may be */
	TiffPixels *pixels;
	uint16_t *pixar;
	/* Where the pixels go: the whole picture, or so many rows of it, which go to the resizer */
	uint8_t *out;
	int whole, room;
	Filter *filter;
	uint8_t *frame;

	int first;                     /* the row of the picture which is the first one there */
	int x, y, end;                 /* the next row of a part from the WebP reader, and the last one */
	uint32_t again;                /* how many groups of codes the other parts from there may read again */
} Reader;

/* ---- Promises ---- */

#define READER_BATCH(r, t) ((t)->down_y >= 1 && (r)->batch >= (t)->down_y && (r)->batch <= BATCH && (r)->batch % (t)->down_y == 0)
#define READER_ROOM(r, t) ((r)->room >= 1 && (r)->room <= MOST_SOURCE && PRODUCT((r)->room, (t)->w) <= 1 << 26 && \
	((r)->whole ? (r)->room == (t)->h : (r)->room >= ((t)->columns == 1 ? BATCH : (t)->part_h < (t)->h ? (t)->part_h : (t)->h)))
#define READER_SIZES(r, t) (READER_BATCH(r, t) && READER_ROOM(r, t))
#define READER_PIXELS(p, t) (PIXELS(p) && (t)->channels <= 4 && (p)->step == TIFF_USED_STEP(t) && (p)->wide == TIFF_WIDE(t) && \
	(p)->across == (t)->across_y && (p)->down == (t)->down_y && PRODUCT(TIFF_WIDTH(t), (p)->step) <= TIFF_MOST_LINE)
#define JOINED_ROW(r, t) growing((r)->joined, (t)->planar, ((r)->pixels->wide ? 2 : 1) * (size_t) PRODUCT(TIFF_WIDTH(t), (r)->pixels->step) + TIFF_SLACK)
#define TILE_ROW(r, t) growing((r)->tile_row, (t)->columns > 1, 4 * (TIFF_WIDTH(t) + 16))
#define READER_PLANES(t) ((t)->planar ? TIFF_USED_STEP(t) : 1)
/* There is always room for the most planes. Proofs are much harder with a size that depends on the file. */
#define PLANE_ROWS(r) object((r)->planes, TIFF_MOST_USED * sizeof(TiffRows))
#define SMALL_PLANES(c, t) (points((c)->file, (t)->file) && (c)->size == (t)->size && missing((c)->joined) && !(c)->joined_size && \
	TIFF(c) && !TIFF_SHARED(c) && (c)->compression == (t)->compression && (t)->compression != TIFF_PIXAR && \
	(t)->planar && (t)->colors == TIFF_YCC && (t)->samples == 3 && (t)->bits == 8 && \
	SHARES((t)->sub_x) && SHARES((t)->sub_y) && (c)->line > (TIFF_WIDTH(t) - 1) / (t)->sub_x && (c)->row_bytes <= (t)->row_bytes)
#define CHROMA(r) (!(r)->chroma || (object((r)->chroma, sizeof(Tiff)) && SMALL_PLANES((r)->chroma, (r)->t)))
#define with_buffers(so, r, t) \
	so(PLANE_ROWS(r)) \
	so(CHROMA(r)) \
	so(READER_SIZES(r, t)) \
	so(READER_PIXELS((r)->pixels, t)) \
	so(JOINED_ROW(r, t)) \
	so(TILE_ROW(r, t)) \
	so(growing((r)->pixar, (t)->compression == TIFF_PIXAR, 4096)) \
	so((r)->plane_count == READER_PLANES(t))
#define READER_OUT(r, t) object((r)->out, 4 * ((size_t) PRODUCT((r)->room, (t)->w) + 16))
#define with_filter(so, r, t) \
	so((r)->whole ? (r)->filter == NULL && (r)->first == 0 : object((r)->filter, sizeof(Filter)) && FILTER_SIZES((r)->filter)) \
	so((r)->whole || FILTER_BUFFERS((r)->filter)) \
	so((r)->whole || (FILTER_STATE((r)->filter) && FILTER_ACROSS((r)->filter) <= (t)->w)) \
	so((r)->whole || FILTER_RESULT((r)->filter, (r)->frame))
/* What changes with each row, and with rows for the resizer */
#define READER_CHANGES(r) whole((r)->planes), whole((r)->out); IF_ANY((r)->joined); IF_ANY((r)->tile_row)
#define RESULT_CHANGES(r) FILTER_PARTS(1, (r)->filter); (r)->filter != NULL: whole((r)->frame)
/* The same as with_filter(), but only unless `none` */
#define with_new_filter(so, r, t, none) \
	so((none) || (object((r)->filter, sizeof(Filter)) && FILTER_SIZES((r)->filter))) \
	so((none) || FILTER_BUFFERS((r)->filter)) \
	so((none) || (FILTER_STATE((r)->filter) && FILTER_ACROSS((r)->filter) <= (t)->w)) \
	so((none) || FILTER_RESULT((r)->filter, (r)->frame))
#define RESULT_BARE(img) ((img)->frame == NULL && (img)->filter == NULL && (img)->planes == NULL)
/* All of it */
#define with_reader(so, r, t) \
	with_buffers(so, r, t) \
	so(READER_OUT(r, t)) \
	with_filter(so, r, t)
#define FILTER_KEEPS(r) ((r)->filter == NULL || FILTER_STATE((r)->filter))
/* The rows from y on have a place. */
#define PLACE(r, t, n, x, y) (n >= 1 && x >= 0 && x < (t)->w && y >= (r)->first && (r)->first >= 0 && y < (t)->h && n <= (t)->h - y && \
	n <= (r)->room - (y - (r)->first))
/* The resizer gets strips after a few rows, but tiles once a row of them is complete. */
#define PART_PLACE(r, t, rows, x, y) (rows >= 1 && x >= 0 && x < (t)->w && y >= 0 && y < (t)->h && rows <= (t)->h - y && rows <= (t)->part_h && \
	((r)->whole ? (r)->first == 0 : (t)->columns == 1 ? (r)->first == y : (r)->first >= 0 && y >= (r)->first && rows <= (r)->room - (y - (r)->first)))
#define PART_DONE(r, t, end) ((r)->whole ? (r)->first == 0 : (t)->columns > 1 || (r)->first == end)

/* The rows of plane i. All planes belong to the same file. Proofs forget that in loops,
 * so this says it again. */
static TiffRows *
plane_at(const Reader *r, int i)
{
	TiffRows *const p = r->planes + i;
	p->t = i && r->chroma ? r->chroma : r->t;
	return p;
}

/* ---- Rows ---- */

static uint8_t *
place(const Reader *r, int x, int y)
{
	return r->out + 4 * (line_start(y - r->first, r->room, r->t->w) + x);
}

/* Samples of three or four planes for one pixel after the other */
static void
join_vectors(uint8_t *out, const uint8_t *a, const uint8_t *b, const uint8_t *c, const uint8_t *d, int w)
PROMISE(
	needs(w >= 1 && w <= MOST_SOURCE && object(out, (d ? 4 : 3) * w + TIFF_SLACK))
	needs(object(a, w + 16) && object(b, w + 16) && object(c, w + 16))
	needs(d == NULL || object(d, w + 16))
	writes(whole(out))
)
{
	const vec dense = KEPT8(0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, -1, -1, -1, -1);
	const int n = d ? 4 : 3;
	for (int x = 0; x < w; x += 16)
	LOOP(writes(x, whole(out)) keeps(x >= 0 && x < w + 16) lessens(w + 16 - x))
	{
		const vec va = wasm_v128_load(a + x), vb = wasm_v128_load(b + x), vc = wasm_v128_load(c + x);
		const vec vd = d ? wasm_v128_load(d + x) : vc;
		const vec ab = zip_low8(va, vb), cd = zip_low8(vc, vd), ab2 = zip_high8(va, vb), cd2 = zip_high8(vc, vd);
#define PUT(i, v) wasm_v128_store(out + n * (x + (i)), d ? (v) : wasm_i8x16_swizzle(v, dense))
		PUT(0, zip_low16(ab, cd));
		PUT(4, zip_high16(ab, cd));
		PUT(8, zip_low16(ab2, cd2));
		PUT(12, zip_high16(ab2, cd2));
#undef PUT
	}
}

/* The samples of a plane go to place i of each pixel, which has n of them. */
static void
join_plane(uint8_t *out, const uint8_t *from, int w, int n, int i, int wide)
PROMISE(
	needs(w >= 1 && w <= MOST_SOURCE && n >= 1 && n <= TIFF_MOST_USED && i >= 0 && i < n && PRODUCT(w, n) <= TIFF_MOST_LINE)
	needs(object(out, (wide ? 2 : 1) * (size_t) PRODUCT(w, n)) && object(from, (wide ? 2 : 1) * w))
	writes(whole(out))
)
{
	WIDE_LOOP
	for (int x = 0; x < w; x++)
	COUNTS(x, w, whole(out))
	{
		const size_t to = line_start(x, w, n) + i;
		if (wide)
			memcpy(out + 2 * to, from + 2 * x, 2);
		else
			out[to] = from[x];
	}
}

/* The next row of a plane */
static const uint8_t *
plane_samples(const Reader *r, int i)
{
	return tiff_next_samples(plane_at(r, i), r->pixar);
}

/* Repeat the two colors across each group. They stay in the joined row until the next group of rows. */
static void
join_chroma(uint8_t *out, const uint8_t *cb, const uint8_t *cr, int w, int across)
PROMISE(
	needs(w >= 1 && w <= MOST_SOURCE && SHARES(across))
	needs(object(out, 3 * w) && object(cb, (w - 1) / across + 1) && object(cr, (w - 1) / across + 1))
	writes(whole(out))
)
{
	for (int x = 0; x < w; x++)
	COUNTS(x, w, whole(out))
	{
		out[3 * x + 1] = cb[x / across];
		out[3 * x + 2] = cr[x / across];
	}
}

/* The next row with all samples, of which w pixels count. Returns NULL if the data is damaged.
 * Proof: separate */
static const uint8_t *
row_samples(Reader *r, int w, int y)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t) && r->t->planar && w >= 1 && w <= TIFF_WIDTH(r->t))
	needs(ZLIB_TABLES_RIGHT)
	with_buffers(needs, r, r->t)
	writes(ZLIB_TABLES)
	writes(whole(r->planes), whole(r->joined))
	gives(ZLIB_TABLES_RIGHT)
	gives(returned == NULL || points(returned, r->joined))
)
{
	const int n = r->plane_count, wide = r->pixels->wide;
	(void) lines_start(0, w, TIFF_WIDTH(r->t), n);
	few_samples(w, n);
	if (r->chroma) {
		const uint8_t *const light = plane_samples(r, 0);
		if (!light)
			return NULL;
		join_plane(r->joined, light, w, 3, 0, 0);
		if (y % r->t->sub_y == 0) {
			const uint8_t *const cb = plane_samples(r, 1), *const cr = plane_samples(r, 2);
			if (!cb || !cr)
				return NULL;
			join_chroma(r->joined, cb, cr, w, r->t->sub_x);
		}
		return r->joined;
	}
	if (!wide && (n == 3 || n == 4)) {
		const uint8_t *const a = plane_samples(r, 0), *const b = plane_samples(r, 1), *const c = plane_samples(r, 2);
		const uint8_t *const d = n == 4 ? plane_samples(r, 3) : NULL;
		if (!a || !b || !c || (n == 4 && !d))
			return NULL;
		join_vectors(r->joined, a, b, c, d, w);
		return r->joined;
	}
	for (int i = 0; i < n; i++)
	LOOP(writes(i, whole(r->planes), whole(r->joined)) keeps(ZLIB_TABLES_RIGHT && i >= 0 && i <= n) lessens(n - i))
	{
		const uint8_t *const from = plane_samples(r, i);
		if (!from)
			return NULL;
		join_plane(r->joined, from, w, n, i, wide);
	}
	return r->joined;
}

/* Convert w pixels, which begin at x and y in the picture. j: the row in units with shared colors */
static void
convert_tiff_row(const Reader *r, const uint8_t *samples, int j, int w, int x, int y)
PROMISE(
	needs(object(r, sizeof(Reader)) && object(r->t, sizeof(Tiff)) && TIFF_SIDES(r->t) && READER_SIZES(r, r->t) && READER_PIXELS(r->pixels, r->t))
	needs(growing(r->tile_row, r->t->columns > 1, 4 * (TIFF_WIDTH(r->t) + 16)))
	needs(READER_OUT(r, r->t) && PLACE(r, r->t, 1, x, y) && j >= 0 && j < r->t->down_y)
	needs(w >= 1 && w <= TIFF_WIDTH(r->t) && w <= r->t->w - x && PRODUCT(w, r->pixels->step) <= TIFF_MOST_LINE)
	needs(object(samples, TIFF_SHARED(r->t) ? (size_t) TIFF_UNIT_BYTES(r->t->across_y, r->t->down_y, w) :
		(r->pixels->wide ? 2 : 1) * (size_t) PRODUCT(w, r->pixels->step) + TIFF_SLACK))
	writes(whole(r->out); IF_ANY(r->tile_row))
)
{
	uint8_t *const to = place(r, x, y), *const out = r->t->columns > 1 ? r->tile_row : to;
	if (TIFF_SHARED(r->t))
		tiff_shared_pixels(r->pixels, samples, j, out, w);
	else
		tiff_pixels(r->pixels, samples, out, w);
	if (r->t->columns > 1)
		memcpy(to, out, 4 * (size_t) w);
}

/* Convert the next n rows. They begin at x and y in the picture, and at the first row of units with
 * shared colors. Returns 0 if the data is damaged. */
static int
convert_rows(Reader *r, int n, int x, int y)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t))
	needs(ZLIB_TABLES_RIGHT)
	with_buffers(needs, r, r->t)
	needs(READER_OUT(r, r->t) && PLACE(r, r->t, n, x, y))
	writes(ZLIB_TABLES)
	writes(READER_CHANGES(r))
	gives(ZLIB_TABLES_RIGHT)
)
{
	const Tiff *const t = r->t;
	const int left = t->w - x, w = t->part_w < left ? t->part_w : left, down = t->down_y;
	(void) lines_start(0, w, TIFF_WIDTH(t), r->pixels->step);
	for (int k = 0; k < n; k += down)
	LOOP(
		writes(k, READER_CHANGES(r))
		keeps(ZLIB_TABLES_RIGHT && k >= 0 && k < n + down)
		lessens(n + down - k)
	)
	{
		const uint8_t *const samples = t->planar ? row_samples(r, w, y + k) : plane_samples(r, 0);
		if (!samples)
			return 0;
		for (int j = 0; j < down && k + j < n; j++)
		LOOP(writes(j, whole(r->out); IF_ANY(r->tile_row)) keeps(j >= 0 && j <= down) lessens(down - j))
			convert_tiff_row(r, samples, j, w, x, y + k + j);
	}
	return 1;
}

/* The resizer takes the rows up to y. */
static void
resize_until(Reader *r, int y)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t) && READER_SIZES(r, r->t) && READER_OUT(r, r->t))
	needs(r->first >= 0 && y >= r->first && y <= r->t->h && y - r->first <= r->room)
	with_filter(needs, r, r->t)
	writes(r->first; RESULT_CHANGES(r))
	gives(r->first == (r->whole ? 0 : y) && FILTER_KEEPS(r))
)
{
	if (r->whole)
		return;
	const int n = y - r->first;
	if (!n)
		return;
	(void) lines_start(0, n, r->room, r->t->w);
	exchanged(n, r->t->w);
	(void) known_size(r->t->w, n);
	resize_rows(r->filter, r->out, 4 * r->t->w, n, r->frame);
	r->first = y;
}

/* ---- Strips and tiles ---- */

/* A row of a WebP picture. It has no order of samples, but only colors. */
static void
take_webp_row(TiffRows *p, const Tiff *t, const uint8_t *row)
PROMISE(
	needs(object(t, sizeof(Tiff)) && TIFF(t) && t->compression == TIFF_WEBP && t->part_w <= 1 << 14)
	needs(object(p, sizeof(TiffRows)) && points(p->t, t) && object(row, 4 * t->part_w))
	writes(whole(p))
)
{
	uint8_t *const in = tiff_own_row(p);
	const int n = t->samples;
	for (int x = 0; x < t->part_w; x++)
	COUNTS(x, t->part_w, whole(in))
	{
		in[n * x] = row[4 * x + 2];
		in[n * x + 1] = row[4 * x + 1];
		in[n * x + 2] = row[4 * x];
		if (n == 4)
			in[4 * x + 3] = row[4 * x + 3];
	}
}

/* In promises: a part from the WebP reader */
#define WEBP_PART(r, t) ((t)->compression == TIFF_WEBP && (t)->part_w <= 1 << 14 && (r)->x >= 0 && (r)->x < (t)->w && \
	(r)->y >= 0 && (r)->y <= (r)->end && (r)->end <= (t)->h && \
	((r)->whole ? (r)->first == 0 : (t)->columns == 1 ? (r)->first == (r)->y : \
		(r)->first >= 0 && (r)->y >= (r)->first && (r)->end - (r)->first <= (r)->room))

static void
take_webp_rows(Reader *r, const uint8_t *rows, int stride, int count)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t))
	needs(ZLIB_TABLES_RIGHT)
	with_reader(needs, r, r->t)
	needs(WEBP_PART(r, r->t))
	needs(count >= 0 && count <= 1 << 14 && (stride == 0 || stride >= 4 * r->t->part_w) && stride <= 1 << 16)
	needs(object(rows, stride ? PRODUCT(count, stride) : 4 * r->t->part_w))
	writes(ZLIB_TABLES)
	writes(r->first, r->y, READER_CHANGES(r); RESULT_CHANGES(r))
	gives(ZLIB_TABLES_RIGHT)
	gives(WEBP_PART(r, r->t) && FILTER_KEEPS(r))
	gives(r->t->columns == 1 || r->first == before(r->first))
)
{
	const Tiff *const t = r->t;
	for (int i = 0; i < count && r->y < r->end; i++)
	LOOP(
		writes(i, r->first, r->y, READER_CHANGES(r); RESULT_CHANGES(r))
		keeps(ZLIB_TABLES_RIGHT && i >= 0 && i <= count && WEBP_PART(r, t) && FILTER_KEEPS(r))
		keeps(t->columns == 1 || r->first == entered(r->first))
		lessens(count - i)
	)
	{
		stays_there(i);
		take_webp_row(plane_at(r, 0), t, rows + line_start(i, count, stride));
		convert_rows(r, 1, r->x, r->y);
		r->y++;
		if (t->columns == 1)
			resize_until(r, r->y);
	}
}

/* Read a WebP picture. A part at the end of the picture can have more rows than belong to it.
 * Proof: separate */
static int
read_webp_rows(Reader *r, const uint8_t *in, size_t size, const WebpPicture *picture)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t))
	needs(ZLIB_TABLES_RIGHT)
	with_reader(needs, r, r->t)
	needs(WEBP_PART(r, r->t))
	needs(size <= 1 << 28 && object(in, size) && object(picture, sizeof(WebpPicture)) && PICTURE(*picture, size) && picture->w == r->t->part_w)
	needs(picture->w <= VP8L_MOST_SIDE && picture->h <= VP8L_MOST_SIDE)
	writes(ZLIB_TABLES)
	writes(r->first, r->y, r->again, heap, READER_CHANGES(r); RESULT_CHANGES(r))
	gives(ZLIB_TABLES_RIGHT)
	gives(WEBP_PART(r, r->t) && FILTER_KEEPS(r) && (r->t->columns == 1 || r->first == before(r->first)))
)
{
	WebpReader webp;
	const int status = webp_start(&webp, in, size, picture, &r->again);
	if (status)
		return status;
	while (webp.open && webp.y < webp.h)
	LOOP(
		writes(WEBP_CHANGES(&webp), r->first, r->y, READER_CHANGES(r); RESULT_CHANGES(r))
		keeps(ZLIB_TABLES_RIGHT && WEBP_PART(r, r->t) && FILTER_KEEPS(r) && (r->t->columns == 1 || r->first == entered(r->first)))
		keeps(!webp.open || WEBP_OPEN(&webp))
		lessens(webp.open ? webp.h + 1 - webp.y : 0)
	)
	{
		int count;
		const uint8_t *const rows = webp_rows(&webp, &count);
		if (rows)
			take_webp_rows(r, rows, webp.step, count);
	}
	webp_finish(&webp);
	return webp.open ? 0 : 422;
}

static int
read_webp_part(Reader *r, uint32_t part, int rows, int x, int y)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t) && r->t->compression == TIFF_WEBP)
	needs(ZLIB_TABLES_RIGHT)
	with_reader(needs, r, r->t)
	needs(PART_PLACE(r, r->t, rows, x, y))
	writes(ZLIB_TABLES)
	writes(r->first, r->x, r->y, r->end, r->again, heap, READER_CHANGES(r); RESULT_CHANGES(r))
	gives(ZLIB_TABLES_RIGHT)
	gives(FILTER_KEEPS(r) && (returned || PART_DONE(r, r->t, y + rows)) && (r->t->columns == 1 || r->first == before(r->first)))
)
{
	const uint8_t *in;
	size_t size;
	const int status = tiff_rows_data(plane_at(r, 0), part, &in, &size);
	if (status)
		return status;
	WebpFile file;
	if (webp_file(&file, in, size) || file.frames || file.still.w != r->t->part_w || file.still.h < rows || file.still.h > r->t->part_h)
		return 422;
	if (file.still.w > VP8L_MOST_SIDE || file.still.h > VP8L_MOST_SIDE)
		return 413;
	r->x = x;
	r->y = y;
	r->end = y + rows;
	const int result = read_webp_rows(r, in, size, &file.still);
	return result || r->y == r->end ? result : 422;
}

/* Copy n rows of a part from row k on, which begins at x and y in the picture. */
static void
copy_part_rows(const Reader *r, const uint8_t *pixels, int k, int n, int rows, int x, int y)
PROMISE(
	needs(object(r, sizeof(Reader)) && object(r->t, sizeof(Tiff)) && TIFF_SIDES(r->t) && READER_SIZES(r, r->t) && READER_OUT(r, r->t))
	needs(r->t->part_w <= MOST_SAMPLES && rows >= 1 && rows <= MOST_SOURCE && k >= 0 && n >= 1 && n <= rows && k <= rows - n)
	needs(PRODUCT(rows, r->t->part_w) <= 1 << 26 && object(pixels, 4 * (size_t) PRODUCT(rows, r->t->part_w)))
	needs(PLACE(r, r->t, n, x, y))
	writes(whole(r->out))
)
{
	const Tiff *const t = r->t;
	const int left = t->w - x, w = t->part_w < left ? t->part_w : left;
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(r->out))
		memcpy(place(r, x, y + i), pixels + 4 * (size_t) line_start(k + i, rows, t->part_w), 4 * (size_t) w);
}

/* A part whose rows are ready at once. Returns 415 if its rows have to be read. */
static int
read_jpeg_part(Reader *r, const Image *img, uint32_t part, int rows, int x, int y)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t) && object(img, sizeof(Image)))
	with_reader(needs, r, r->t)
	needs(PART_PLACE(r, r->t, rows, x, y))
	writes(r->first, heap, whole(r->out); RESULT_CHANGES(r))
	gives(FILTER_KEEPS(r) && (returned || PART_DONE(r, r->t, y + rows)) && ((!returned && r->t->columns == 1) || r->first == before(r->first)))
)
{
	uint8_t *pixels;
	const int status = tiff_jpeg_part(img, r->t, part, rows, &pixels);
	if (status)
		return status;
	for (int done = 0; done < rows;)
	LOOP(
		writes(done, r->first, whole(r->out); RESULT_CHANGES(r))
		keeps(done >= 0 && done <= rows && FILTER_KEEPS(r) && PART_DONE(r, r->t, y + done) && (r->t->columns == 1 || r->first == entered(r->first)))
		lessens(rows - done)
	)
	{
		const int n = rows - done < BATCH ? rows - done : BATCH;
		copy_part_rows(r, pixels, done, n, rows, x, y + done);
		done += n;
		if (r->t->columns == 1)
			resize_until(r, y + done);
	}
	free(pixels);
	return 0;
}

/* Get ready for the rows of a part. Proof: separate */
static int
start_part(const Reader *r, uint32_t part, int y)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t) && y >= 0 && y < r->t->h)
	needs(PLANE_ROWS(r) && r->plane_count == READER_PLANES(r->t))
	needs(CHROMA(r))
	needs(TIFF_JOINED(r->t))
	needs(ZLIB_TABLES_RIGHT)
	writes(ZLIB_TABLES) writes(whole(r->planes), heap)
	gives(ZLIB_TABLES_RIGHT)
)
{
	const Tiff *const t = r->t;
	const uint32_t parts = (uint32_t) t->rows * t->columns;
	const int rows = tiff_part_rows(t, y);
	for (int i = 0; i < r->plane_count; i++)
	LOOP(writes(i, whole(r->planes), heap) keeps(ZLIB_TABLES_RIGHT && i >= 0 && i <= r->plane_count) lessens(r->plane_count - i))
	{
		const int height = i && r->chroma ? (rows - 1) / t->sub_y + 1 : rows;
		const int status = tiff_rows_start(plane_at(r, i), part + i * parts, height);
		if (status)
			return status;
	}
	return 0;
}

/* Read a part whose rows are decompressed a few at a time. Proof: separate */
static int
read_row_part(Reader *r, uint32_t part, int rows, int x, int y)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t))
	needs(TIFF_JOINED(r->t))
	needs(ZLIB_TABLES_RIGHT)
	with_reader(needs, r, r->t)
	needs(PART_PLACE(r, r->t, rows, x, y))
	writes(ZLIB_TABLES) writes(heap)
	writes(r->first, READER_CHANGES(r); RESULT_CHANGES(r))
	gives(ZLIB_TABLES_RIGHT)
	gives(FILTER_KEEPS(r) && (returned || PART_DONE(r, r->t, y + rows)) && (r->t->columns == 1 || r->first == before(r->first)))
)
{
	const int status = start_part(r, part, y);
	if (status)
		return status;
	for (int done = 0; done < rows;)
	LOOP(
		writes(done, r->first, READER_CHANGES(r); RESULT_CHANGES(r))
		keeps(ZLIB_TABLES_RIGHT && done >= 0 && done <= rows)
		keeps(FILTER_KEEPS(r) && PART_DONE(r, r->t, y + done) && (r->t->columns == 1 || r->first == entered(r->first)))
		lessens(rows - done)
	)
	{
		const int n = rows - done < r->batch ? rows - done : r->batch;
		if (!convert_rows(r, n, x, y + done))
			return 422;
		done += n;
		if (r->t->columns == 1)
			resize_until(r, y + done);
	}
	return 0;
}

/* Read a part whose first pixel is at x and y. Proof: separate */
static int
read_one_part(Reader *r, const Image *img, uint32_t part, int rows, int x, int y)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t) && object(img, sizeof(Image)))
	needs(TIFF_JOINED(r->t))
	needs(ZLIB_TABLES_RIGHT)
	with_reader(needs, r, r->t)
	needs(PART_PLACE(r, r->t, rows, x, y))
	writes(ZLIB_TABLES)
	writes(r->first, r->x, r->y, r->end, r->again, heap, READER_CHANGES(r); RESULT_CHANGES(r))
	gives(ZLIB_TABLES_RIGHT)
	gives(FILTER_KEEPS(r) && (returned || PART_DONE(r, r->t, y + rows)) && (r->t->columns == 1 || r->first == before(r->first)))
)
{
	const Tiff *const t = r->t;
	if (t->compression == TIFF_WEBP)
		return read_webp_part(r, part, rows, x, y);
	const int status = t->compression == TIFF_JPEG ? read_jpeg_part(r, img, part, rows, x, y) : 415;
	return status == 415 ? read_row_part(r, part, rows, x, y) : status;
}

/* Read the parts from *part on, which start in row y. */
static int
read_across(Reader *r, const Image *img, uint32_t *part, int rows, int y)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t) && object(img, sizeof(Image)) && object(part, sizeof(*part)))
	needs(TIFF_JOINED(r->t))
	needs(ZLIB_TABLES_RIGHT)
	with_reader(needs, r, r->t)
	needs(PART_PLACE(r, r->t, rows, 0, y))
	writes(ZLIB_TABLES)
	writes(*part, r->first, r->x, r->y, r->end, r->again, heap, READER_CHANGES(r); RESULT_CHANGES(r))
	gives(ZLIB_TABLES_RIGHT)
	gives(FILTER_KEEPS(r) && (returned || PART_DONE(r, r->t, y + rows)) && (r->t->columns == 1 || r->first == before(r->first)))
)
{
	const Tiff *const t = r->t;
	for (int x = 0; x < t->w; x += t->part_w)
	LOOP(
		writes(x, *part, r->first, r->x, r->y, r->end, r->again, heap, READER_CHANGES(r); RESULT_CHANGES(r))
		keeps(ZLIB_TABLES_RIGHT && x >= 0 && x <= 1 << 21 && FILTER_KEEPS(r))
		keeps(x == 0 || x >= t->part_w)
		keeps(x == 0 || t->columns > 1 ? r->first == entered(r->first) : PART_DONE(r, t, y + rows))
		lessens(t->w + t->part_w - x)
	)
	{
		const int status = read_one_part(r, img, (*part)++, rows, x, y);
		if (status)
			return status;
	}
	return 0;
}

/* The same, and then the resizer has all of their rows. */
static int
read_and_resize(Reader *r, const Image *img, uint32_t *part, int rows, int y)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t) && object(img, sizeof(Image)) && object(part, sizeof(*part)))
	needs(TIFF_JOINED(r->t))
	needs(ZLIB_TABLES_RIGHT)
	with_reader(needs, r, r->t)
	needs(PART_PLACE(r, r->t, rows, 0, y) && r->first == (r->whole ? 0 : y))
	writes(ZLIB_TABLES)
	writes(*part, r->first, r->x, r->y, r->end, r->again, heap, READER_CHANGES(r); RESULT_CHANGES(r))
	gives(ZLIB_TABLES_RIGHT)
	gives(FILTER_KEEPS(r) && (returned || r->first == (r->whole ? 0 : y + rows)))
)
{
	const int status = read_across(r, img, part, rows, y);
	if (!status && r->t->columns > 1)
		resize_until(r, y + rows);
	return status;
}

static int
read_down(Reader *r, const Image *img)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t) && object(img, sizeof(Image)))
	needs(TIFF_JOINED(r->t))
	needs(ZLIB_TABLES_RIGHT)
	with_reader(needs, r, r->t)
	needs(r->first == 0)
	writes(ZLIB_TABLES)
	writes(r->first, r->x, r->y, r->end, r->again, heap, READER_CHANGES(r); RESULT_CHANGES(r))
	gives(ZLIB_TABLES_RIGHT)
)
{
	const Tiff *const t = r->t;
	uint32_t part = 0;
	for (int y = 0; y < t->h;)
	LOOP(
		writes(y, part, r->first, r->x, r->y, r->end, r->again, heap, READER_CHANGES(r); RESULT_CHANGES(r))
		keeps(ZLIB_TABLES_RIGHT && y >= 0 && y <= t->h && r->first == (r->whole ? 0 : y) && FILTER_KEEPS(r))
		lessens(t->h - y)
	)
	{
		const int rows = t->h - y < t->part_h ? t->h - y : t->part_h;
		if (img->cut && !r->whole) {
			/* Strips and tiles above and below the part that stays */
			if (y >= img->part.y + img->part.h)
				break;
			if (rows <= r->filter->skip) {
				r->filter->skip -= rows;
				r->first = y += rows;
				part += t->columns;
				continue;
			}
		}
		const int status = read_and_resize(r, img, &part, rows, y);
		if (status)
			return status;
		y += rows;
	}
	return 0;
}

/* ---- The start ---- */

/* Get the memory for the rows of all planes. */
static int
start_plane_rows(Reader *r, int planes, int batch)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t) && r->planes == NULL && r->plane_count == 0)
	needs(CHROMA(r))
	needs(planes >= 1 && planes <= TIFF_MOST_USED && batch >= 1 && batch <= TIFF_MOST_BATCH && BATCH_FITS(r->t, batch))
	needs(!r->chroma || BATCH_FITS(r->chroma, batch))
	needs(ZLIB_TABLES_RIGHT)
	writes(pointer(r->planes), r->plane_count, heap)
	gives(r->plane_count >= 0 && r->plane_count <= planes && (returned || r->plane_count == planes))
	gives(returned && r->planes == NULL ? r->plane_count == 0 : PLANE_ROWS(r))
)
{
	const Tiff *const t = r->t;
	size_t turned = 0;
	if (!(r->planes = malloc(planned_constant(TIFF_MOST_USED * sizeof(TiffRows), PLAN_TIFF_ROWS))))
		return 413;
	for (int i = 0; i < planes; i++)
	LOOP(
		writes(i, turned, whole(r->planes), r->plane_count, heap)
		keeps(i >= 0 && i <= planes && r->plane_count == i && turned <= t->size)
		lessens(planes - i)
	)
	{
		if (!tiff_rows_open(r->planes + i, i && r->chroma ? r->chroma : t, i, batch))
			return 413;
		r->plane_count = i + 1;
		/* This is only possible if they overlap, or if their sizes are missing. */
		turned += r->planes[i].most_data;
		if (turned > t->size)
			return 413;
	}
	return 0;
}

/* Get the memory for rows. */
static int
start_memory(Reader *r)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t) && READER_PIXELS(r->pixels, r->t))
	needs(r->planes == NULL && r->plane_count == 0 && r->joined == NULL && r->tile_row == NULL && r->pixar == NULL)
	needs(CHROMA(r))
	needs(ZLIB_TABLES_RIGHT)
	writes(pointer(r->planes), r->plane_count, r->batch, pointer(r->joined), pointer(r->tile_row), pointer(r->pixar), heap)
	gives(r->plane_count >= 0 && r->plane_count <= READER_PLANES(r->t))
	gives(returned && r->planes == NULL ? r->plane_count == 0 : PLANE_ROWS(r))
	gives(returned || (READER_BATCH(r, r->t) && r->plane_count == READER_PLANES(r->t)))
	gives(returned ? OWNED(r->joined) : JOINED_ROW(r, r->t))
	gives(returned ? OWNED(r->tile_row) : TILE_ROW(r, r->t))
	gives(returned ? OWNED(r->pixar) : growing(r->pixar, r->t->compression == TIFF_PIXAR, 4096))
)
{
	const Tiff *const t = r->t;
	const size_t row = t->row_bytes;
	const int fitting = BATCH_BYTES / row, most = BATCH / t->down_y;
	const int batch = fitting < 1 ? 1 : fitting < most ? fitting : most, planes = t->planar ? tiff_used(t) : 1;
	r->batch = batch * t->down_y;
	const int status = start_plane_rows(r, planes, batch);
	if (status)
		return status;
	if (t->planar && !(r->joined = malloc(planned((r->pixels->wide ? 2 : 1) * (size_t) product(TIFF_WIDTH(t), planes) + TIFF_SLACK, PLAN_TIFF_JOINED(PRODUCT(TIFF_WIDTH(t), planes))))))
		return 413;
	if (t->columns > 1 && !(r->tile_row = malloc(planned(4 * (TIFF_WIDTH(t) + 16), PLAN_TIFF_TILES(t->part_w)))))
		return 413;
	if (t->compression == TIFF_PIXAR) {
		if (!(r->pixar = malloc(planned_constant(2048 * sizeof(uint16_t), PLAN_TIFF_PIXAR))))
			return 413;
		tiff_pixar_table(t, r->pixar);
	}
	return 0;
}

/* Is this kind of picture often drawn, and not a photo? */
static int
is_drawn(const Tiff *t)
{
	return t->colors == TIFF_PALETTE || t->bits < 8;
}

/* For these kinds, all pixels decide about the kernel if there is memory for them. */
static int
is_mixed(const Tiff *t)
{
	const int colors = t->colors == TIFF_GRAY ? 1 : 3;
	return is_drawn(t) || t->tiled || t->planar || (t->colors != TIFF_GRAY && t->colors != TIFF_RGB) || t->jpeg_ycc ||
		t->samples > colors + 1;
}

/* Get the memory for pixels. */
static int
start_canvas(Reader *r, Image *img)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t) && r->filter == NULL && r->first == 0)
	needs(object(img, sizeof(Image)) && RESULT_NONE(img) && SIDES(img))
	needs((img->resized != 0) == (r->t->w != img->width || r->t->h != img->height))
	writes(img->kernel, img->width, img->height, pointer(img->frame), pointer(img->filter), pointer(img->scratch), heap)
	writes(r->whole, r->room, pointer(r->filter), pointer(r->frame), pointer(r->out))
	gives(returned ? img->scratch == NULL : READER_ROOM(r, r->t) && READER_OUT(r, r->t) && points(img->scratch, r->out))
	gives(returned || !r->whole || (RESULT_BARE(img) && r->filter == NULL && img->width == before(img->width) && img->height == before(img->height)))
	with_new_filter(gives, r, r->t, returned || r->whole)
	/* The picture has the same filter and frame. */
	gives(!returned || (ANY_BLOCK(img->frame) && ANY_FILTER(img->filter)))
	gives(returned || r->whole || (points(img->filter, r->filter) && points(img->frame, r->frame)))
	gives(returned || r->whole || (SIDES(img) && RESULT_PIXELS(img) >= 1 && RESULT_PIXELS(img) == PRODUCT(r->filter->out_w, r->filter->out_h)))
)
{
	const Tiff *const t = r->t;
	int rows = t->h;
	r->whole = (!img->resized && !img->cut && t->orientation == 1) || (is_mixed(t) && t->w * t->h <= MOST_WHOLE_PIXELS);
	if (!r->whole) {
		if (is_drawn(t))
			img->kernel = KERNEL_AREA;
		const int status = prepare(img, t->w, t->h, t->orientation, t->alpha != TIFF_OPAQUE);
		if (status)
			return status;
		r->filter = img->filter;
		r->frame = img->frame;
		if (t->columns == 1)
			rows = BATCH;
		else if (t->part_h < t->h)
			rows = t->part_h;
	}
	const uint32_t pixels = product(rows, t->w);
	grows(rows <= t->h ? rows : t->h, t->w, t->h, t->w);
	if (!r->whole && pixels > MOST_BAND)
		return 413;
	/* The conversion writes behind the last row. */
	r->room = rows;
	r->out = img->scratch = malloc(planned(4 * ((size_t) pixels + 16), PLAN_TIFF_PIXELS(!r->whole && t->columns == 1 ? BATCH * t->w : PRODUCT(t->h, t->w))));
	return r->out ? 0 : 413;
}

static void
free_reader(Reader *r)
PROMISE(
	needs(object(r, sizeof(Reader)) && TIFF_FILE(r->t) && TIFF(r->t) && r->plane_count >= 0 && r->plane_count <= READER_PLANES(r->t))
	needs(r->planes == NULL ? r->plane_count == 0 : PLANE_ROWS(r))
	needs(OWNED(r->joined) && OWNED(r->tile_row) && OWNED(r->pixels) && OWNED(r->pixar))
	needs(ZLIB_TABLES_RIGHT)
	writes(ZLIB_TABLES)
	writes(heap; IF_ANY(r->planes))
	frees(r, r->planes, r->joined, r->tile_row, r->pixels, r->pixar)
	gives(ZLIB_TABLES_RIGHT)
)
{
	for (int i = 0; i < r->plane_count; i++)
	LOOP(writes(i, heap; IF_ANY(r->planes)) keeps(ZLIB_TABLES_RIGHT && i >= 0 && i <= r->plane_count) lessens(r->plane_count - i))
		tiff_rows_close(plane_at(r, i));
	free(r->planes);
	free(r->joined);
	free(r->tile_row);
	free(r->pixels);
	free(r->pixar);
	free(r);
}

/* Section 21 of TIFF 6.0. All three planes have the same grid of parts, but the two
 * with the colors have fewer samples in each part. Read them as ordinary planes. */
static int
small_planes(Tiff *c, const Tiff *t)
PROMISE(
	needs(object(c, sizeof(Tiff)) && TIFF_FILE(t) && TIFF(t) && TIFF_JOINED(t))
	writes(*c)
	gives(returned || SMALL_PLANES(c, t))
)
{
	const int x = t->sub_x, y = t->sub_y;
	if (!t->planar || t->colors != TIFF_YCC || t->samples != 3 || t->bits != 8 || t->compression == TIFF_PIXAR || t->joined ||
	    !SHARES(x) || !SHARES(y) || t->w % x || t->h % y || t->part_w % x || t->part_h % y)
		return 415;
	*c = *t;
	c->w /= x;
	c->h /= y;
	c->part_w /= x;
	c->part_h /= y;
	c->sub_x = c->sub_y = 0;
	grows(c->h, c->w, t->h, t->w);
	return tiff_measure(c);
}

static int
read_all_parts(Image *img, const Tiff *t)
PROMISE(
	needs(object(img, sizeof(Image)) && RESULT_NONE(img) && SIDES(img) && TIFF_FILE(t) && TIFF(t))
	needs(TIFF_JOINED(t))
	needs((img->resized != 0) == (t->w != img->width || t->h != img->height))
	needs(ZLIB_TABLES_RIGHT)
	writes(ZLIB_TABLES)
	writes(READS_FILE(img), heap)
	gives(ZLIB_TABLES_RIGHT)
	gives(ANY_BLOCK(img->scratch))
	gives(ANY_FILTER(img->filter))
	gives(returned ? ANY_BLOCK(img->frame) : FRAME(img))
)
{
	Tiff chroma;
	if (t->sub_x && small_planes(&chroma, t))
		return 415;
	Reader *const r = malloc(planned_constant(sizeof(Reader), PLAN_TIFF_READER));
	if (!r)
		return 413;
	below_limit(t->h, t->w);
	*r = (Reader) { .t = t, .chroma = t->sub_x ? &chroma : NULL, .pixels = malloc(planned_constant(sizeof(TiffPixels), PLAN_TIFF_READER)), .again = most_again(product(t->h, t->w), 1) };
	int status = r->pixels ? tiff_pixels_start(r->pixels, t) : 413;
	/* A row of joined planes has at most eight samples for a pixel. */
	const int width = TIFF_WIDTH(t), used = t->planar ? tiff_used(t) : 1;
	exchanged(width, used);
	grows(used, width, 8, width);
	(void) product(8, width);
	if (!status && !(status = start_canvas(r, img)) && !(status = start_memory(r)))
		status = read_down(r, img);
	const int whole = r->whole;
	free_reader(r);
	exchanged(t->w, t->h);
	(void) known_size(t->w, t->h);
	if (!status && whole)
		status = from_pixels(img, t->w, t->h, t->orientation, t->alpha != TIFF_OPAQUE);
	return status;
}

/* The most bytes of tables that are usual for JPEG data: four of each kind have less than 2,800. */
enum { USUAL_TABLES = 4096 };

/* Parts can share their data, but only so much that reading all of them takes no longer than
 * for a file that has a few times as many bytes. Data without compression has as many bytes as
 * its pixels anyway. JPEG data also needs the shared tables again for each part. Usual ones are
 * small, and don't count here. */
static int
parts_fit(const Tiff *t)
PROMISE(
	needs(TIFF_FILE(t) && TIFF(t))
	writes()
)
{
	const uint32_t planes = t->planar ? tiff_used(t) : 1, all = (uint32_t) t->rows * t->columns * planes;
	const uint32_t count = all < t->places.count ? all : t->places.count;
	if (count <= 4 || t->compression == TIFF_PLAIN)
		return 1;
	const size_t tables = t->compression == TIFF_JPEG && t->tables.count > USUAL_TABLES ? t->tables.count : 0;
	uint64_t left = 4 * (uint64_t) t->size + (1 << 20);
	for (uint32_t i = 0; i < count; i++)
	LOOP(writes(i, left) keeps(i <= count) lessens(count - i))
	{
		size_t at, size;
		if (tiff_part(t, i, &at, &size))
			continue;
		if (size + tables > left)
			return 0;
		left -= size + tables;
	}
	return 1;
}

static int
read_tiff_picture(Image *img, Tiff *t)
PROMISE(
	needs(object(img, sizeof(Image)) && RESULT_NONE(img) && SIDES(img) && TIFF_FILE(t) && TIFF(t) && t->places.count <= t->size)
	needs(t->joined == NULL && t->joined_size == 0)
	needs((img->resized != 0) == (t->w != img->width || t->h != img->height))
	needs(PROFILE(img->profile))
	needs(ZLIB_TABLES_RIGHT)
	writes(ZLIB_TABLES)
	writes(STILL_CHANGES(img), img->mixed, img->whole_colors, img->shares, whole(t), heap)
	gives(ZLIB_TABLES_RIGHT)
	STILL_READ(img)
	gives(ANY_BLOCK(img->scratch))
)
{
	uint8_t *file = NULL;
	int status = 415;
	if (!parts_fit(t))
		return 413;
	if (t->compression == TIFF_OLD_JPEG && !tiff_old_tiles(t)) {
		size_t size;
		if ((status = tiff_join_old_jpeg(t, &file, &size)))
			return status;
		t->joined = file;
		t->joined_size = size;
	}
	if (t->compression == TIFF_JPEG || file)
		status = tiff_jpeg_picture(img, t);
	if (status == 415)
		status = read_all_parts(img, t);
	free(file);
	return status;
}

int
decode_tiff(Image *img)
{
	Tiff t;
	int status = tiff_tags(&t, img->src, img->len);
	if (status)
		return status;
	img->general = 1;
	img->transpose = t.orientation >= 5;
	img->orientation = t.orientation;
	if (dimensions_limit(img, t.w, t.h, MOST_STILL_PIXELS))
		return 413;
	const uint64_t raw = (uint64_t) t.row_bytes * ((t.h + t.down_y - 1) / t.down_y) * t.columns * (t.planar ? tiff_used(&t) : 1);
	if ((uint64_t) t.rows * t.columns > MOST_PARTS || raw > MOST_RAW)
		return 413;
	if (t.profile.count && (status = save_profile(img, t.file + t.profile.at, t.profile.count)))
		return status;
	return read_tiff_picture(img, &t);
}
