/* All pictures come out in rows, and only the rows that others need stay in memory. */

/* ---- In promises: what is inside of a reader ---- */

#define INSIDE_WEBP_READER
#ifdef FOR_KIND
#define FOR_RAW (FOR_KIND == 2)
#endif
/* What belongs to a reader depends on the kind of the picture: lossless, or lossy without
 * transparency, or with plain or compressed levels of it. Some functions are proven for one
 * kind after the other, with FOR_KIND from 0 to 3, see "cases" in prove.mjs. Then these
 * conditions are numbers, and each pointer has only one place to go. */
#ifdef FOR_KIND
#define IS_LOSSLESS(r) (FOR_KIND == 0)
#define HAS_ALPHA(r) (FOR_KIND >= 2)
#define LOSSLESS_PICTURE(p) (FOR_KIND == 0)
#define ALPHA_PICTURE(p) (FOR_KIND >= 2)
#define KIND_RIGHT(p, file) (FOR_KIND == 0 ? (p).lossless : !(p).lossless && ((p).alpha.at != 0) == (FOR_KIND >= 2) && \
	(FOR_KIND < 2 || RAW_RIGHT((file) + (p).alpha.at, (p).alpha.size)))
#else
#define IS_LOSSLESS(r) ((r)->lossless != NULL)
#define HAS_ALPHA(r) (!IS_LOSSLESS(r) && (r)->alpha != NULL)
#define LOSSLESS_PICTURE(p) ((p)->lossless)
#define ALPHA_PICTURE(p) ((p)->alpha.at != 0)
#define KIND_RIGHT(p, file) 1
#endif
/* A decoder reads n bytes from here on. They are somewhere in the file. */
#define WEBP_DATA(r, p, n) (within((r)->file, p, (r)->file + ((n) <= (r)->size ? (r)->size - (n) : 0)) && (n) <= (r)->size)
#define WEBP_LOSSLESS(so, r, when) \
	VP8L_READER(so, (r)->lossless, when, WEBP_DATA(r, (r)->lossless->bits.data, (r)->lossless->bits.size)) \
	so(!(when) || (points((r)->rows, (r)->lossless->rows) && (r)->room == WEBP_LOSSLESS_ROOM)) \
	so(!(when) || WEBP_LOSSLESS_STATE(r))
#define WEBP_LOSSLESS_STATE(r) ((r)->lossless->w == (r)->w && (r)->lossless->h == (r)->h && (r)->lossless->y == (r)->y && \
	(r)->lossless->kind == VP8L_BGRA && (r)->lossless->stride == (size_t) (r)->stride)
#define WEBP_LOSSY(so, r, when) \
	so(!(when) || VP8_READER_SIZES(&(r)->lossy)) \
	so(!(when) || object((r)->lossy.above, ((r)->lossy.across + 1) * sizeof(Neighbour))) \
	so(!(when) || object((r)->lossy.changes, (r)->lossy.across * sizeof(Changes))) \
	so(!(when) || object((r)->lossy.planes, VP8_PLANES_SIZE((r)->lossy.room, (r)->lossy.rows.stride))) \
	so(!(when) || (r)->lossy.tables == NULL || object((r)->lossy.tables, KINDS * sizeof(Tables))) \
	so(!(when) || VP8_READER_ROWS(&(r)->lossy)) \
	so(!(when) || WEBP_DATA(r, (r)->lossy.modes.data, (r)->lossy.size)) \
	so(!(when) || (VP8_READER_NUMBERS(&(r)->lossy) && VP8_READER_STATE(&(r)->lossy) && VP8_HEADER_DONE(&(r)->lossy))) \
	so(!(when) || (object((r)->rows, WEBP_MOST_ROWS * 4 * (r)->w) && (r)->stride == 4 * (r)->w && (r)->room == WEBP_MOST_ROWS)) \
	so(!(when) || WEBP_LOSSY_STATE(r)) \
	so(!(when) || (HAS_ALPHA(r) ? object((r)->alpha, sizeof(AlphaReader)) : missing((r)->alpha))) \
	ALPHA_READER(so, (r)->alpha, (when) && HAS_ALPHA(r), WEBP_DATA(r, (r)->alpha->raw, PRODUCT((r)->h, (r)->w)), \
		WEBP_DATA(r, (r)->alpha->packed->bits.data, (r)->alpha->packed->bits.size)) \
	so(!(when) || !HAS_ALPHA(r) || ((r)->alpha->w == (r)->w && (r)->alpha->h == (r)->h && (r)->alpha->room == WEBP_MOST_ROWS + VP8L_MOST_ROWS))
/* The next row follows those that the decoder has finished. */
#define WEBP_LOSSY_STATE(r) ((r)->lossy.h == (r)->h && (r)->lossy.across == ((r)->w + 15) / 16 && (r)->lossy.kept >= 1 && (r)->step == (r)->stride && \
	(r)->y == ((r)->lossy.next ? READY_ROWS(&(r)->lossy.rows, (r)->h) : 0))
#define WEBP_PARTS(so, r, when) \
	so(!(when) || (IS_LOSSLESS(r) ? object((r)->lossless, sizeof(Vp8lReader)) : missing((r)->lossless))) \
	WEBP_LOSSLESS(so, r, (when) && IS_LOSSLESS(r)) \
	WEBP_LOSSY(so, r, (when) && !IS_LOSSLESS(r))

/* What reading rows changes, and what is true again behind it */
#define WEBP_PARTS_CHANGE(r) (r)->y, (r)->opaque, (r)->open LOSSY_CHANGES(r) LOSSLESS_CHANGES(r) TRANSPARENCY_CHANGES(r)
#define LOSSLESS_CHANGES(r) ; IS_LOSSLESS(r): (r)->step; VP8L_CHANGES((r)->lossless, IS_LOSSLESS(r))
#define LOSSY_CHANGES(r) , VP8_CHANGED_NUMBERS(&(r)->lossy), VP8_CHANGED_PLACES(&(r)->lossy); \
	!IS_LOSSLESS(r): whole((r)->lossy.above); !IS_LOSSLESS(r): whole((r)->lossy.changes); !IS_LOSSLESS(r): whole((r)->lossy.planes); !IS_LOSSLESS(r): whole((r)->rows)
#define TRANSPARENCY_CHANGES(r) ; ALPHA_CHANGES((r)->alpha, HAS_ALPHA(r))
/* CBMC compares each place with all others, so those that a kind doesn't have are left out. */
#ifdef FOR_KIND
#if FOR_KIND == 0
#undef LOSSY_CHANGES
#define LOSSY_CHANGES(r)
#else
#undef LOSSLESS_CHANGES
#define LOSSLESS_CHANGES(r)
#endif
#if FOR_KIND < 2
#undef TRANSPARENCY_CHANGES
#define TRANSPARENCY_CHANGES(r)
#endif
#endif
#define WEBP_PARTS_STATE(r) (IS_LOSSLESS(r) ? VP8L_STATE((r)->lossless) && WEBP_LOSSLESS_STATE(r) : \
	VP8_READER_STATE(&(r)->lossy) && VP8_HEADER_DONE(&(r)->lossy) && WEBP_LOSSY_STATE(r) && (!HAS_ALPHA(r) || ALPHA_STATE((r)->alpha)))
/* The memory of a reader, also after damaged data */
#define WEBP_PARTS_OWNED(r) \
	needs(IS_LOSSLESS(r) ? (r)->lossless != NULL : (r)->lossless == NULL) \
	needs(IS_LOSSLESS(r) || HAS_ALPHA(r) || (r)->alpha == NULL) \
	VP8L_OWNED(needs, (r)->lossless, IS_LOSSLESS(r)) \
	needs(IS_LOSSLESS(r) || (OWNED((r)->lossy.tables) && OWNED((r)->lossy.above) && OWNED((r)->lossy.changes) && OWNED((r)->lossy.planes) && OWNED((r)->rows))) \
	needs(!HAS_ALPHA(r) || (object((r)->alpha, sizeof(AlphaReader)) && OWNED((r)->alpha->levels))) \
	needs(!HAS_ALPHA(r) || !HAS_RAW((r)->alpha) || (r)->alpha->packed == NULL) \
	VP8L_OWNED(needs, (r)->alpha->packed, HAS_ALPHA(r) && !HAS_RAW((r)->alpha))
#define WEBP_PARTS_FREED(r) \
	writes(IS_LOSSLESS(r): *(r)->lossless->main; HAS_ALPHA(r) && !HAS_RAW((r)->alpha): *(r)->alpha->packed->main) \
	VP8L_FREES((r)->lossless, IS_LOSSLESS(r)) \
	frees(!IS_LOSSLESS(r): (r)->lossy.tables, (r)->lossy.above, (r)->lossy.changes, (r)->lossy.planes, (r)->rows; HAS_ALPHA(r): (r)->alpha, (r)->alpha->levels) \
	VP8L_FREES((r)->alpha->packed, HAS_ALPHA(r) && !HAS_RAW((r)->alpha))

#include "webp-reader.h"
#include <stdlib.h>
#include <string.h>
#include "planned.h"
#include "planes.h"
#include "vp8/encoder.h"

/* ---- Rows ---- */

/* Decode the next rows of a lossy picture. Returns how many new rows of pixels they
 * make behind the first y, or 0 if the data are damaged. */
static int
more_pixels(Vp8Reader *d, int y)
PROMISE(
	needs(VP8_READER(d) && d->next < d->down && d->kept >= 1 && y == (d->next ? READY_ROWS(&d->rows, d->h) : 0))
	writes(VP8_CHANGED_READER(d))
	gives(returned >= 0 && returned <= WEBP_MOST_ROWS)
	gives(!returned || (VP8_READER_STATE(d) && VP8_HEADER_DONE(d) && d->next == before(d->next) + 1 && y + returned == READY_ROWS(&d->rows, d->h)))
	gives(!returned || d->rows.first == 0 || y >= d->rows.first + VP8_PIXELS_KEEP)
)
{
	return vp8_more(d) ? vp8_ready(&d->rows, d->h) - y : 0;
}

/* Tells the proofs how large the rows are that come together. */
/* Proof: products */
static inline void
some_rows(uint32_t count, uint32_t stride)
PROMISE(
	needs(count >= 1 && count <= WEBP_MOST_ROWS && stride <= 1 << 16)
	writes()
	gives(PRODUCT(count, stride) <= WEBP_MOST_ROWS * stride && (count > VP8L_MOST_ROWS || PRODUCT(count, stride) <= VP8L_MOST_ROWS * stride))
	gives(PRODUCT(count - 1, stride) == PRODUCT(count, stride) - stride && PRODUCT(count, stride) >= stride)
)
{
	(void) count, (void) stride;
}

const uint8_t *
webp_rows(WebpReader *r, int *count)
{
	const uint8_t *alpha = NULL;
	if (IS_LOSSLESS(r)) {
		size_t stride;
		const uint8_t *const rows = vp8l_rows(r->lossless, count, &stride);
		r->step = (int) stride;
		r->opaque = vp8l_opaque(r->lossless);
		if (rows)
			r->y += *count;
		else
			r->open = 0;
		some_rows(*count, r->stride);
		return rows;
	}
	*count = more_pixels(&r->lossy, r->y);
	if (!*count || (HAS_ALPHA(r) && !(alpha = alpha_rows(r->alpha, *count)))) {
		r->open = 0;
		return NULL;
	}
	some_rows(*count, r->stride);
	vp8_pixels(&r->lossy.rows, r->w, r->h, r->y, *count, alpha, r->rows, r->stride);
	r->y += *count;
	return r->rows;
}

/* ---- Pictures ---- */

static int
start_lossless(WebpReader *r, const uint8_t *data, size_t size, uint32_t *again)
{
	int status;
	r->lossless = vp8l_open(data, size, r->w, r->h, VP8L_BGRA, again, &status);
	if (!status) {
		r->rows = r->lossless->rows;
		r->step = r->stride = (int) r->lossless->stride;
		r->room = WEBP_LOSSLESS_ROOM;
	}
	return status;
}

static int
start_lossy(WebpReader *r, const WebpPicture *p, uint32_t *again)
{
	int status = 0;
	r->step = r->stride = 4 * r->w;
	r->room = WEBP_MOST_ROWS;
	r->alpha = ALPHA_PICTURE(p) ? alpha_open(r->file + p->alpha.at, p->alpha.size, r->w, r->h, WEBP_MOST_ROWS, again, &status) : NULL;
	if (status)
		return status;
	r->rows = malloc(planned((size_t) WEBP_MOST_ROWS * r->stride, PLAN_LOSSY_ROWS(r->w)));
	status = r->rows ? vp8_open(&r->lossy, r->file + p->data.at, p->data.size, r->w, r->h, VP8_PIXELS_KEEP) : 413;
	if (status) {
		if (HAS_ALPHA(r))
			alpha_close(r->alpha);
		free(r->rows);
		r->rows = NULL;
	}
	return status;
}

int
webp_start(WebpReader *r, const uint8_t *file, size_t size, const WebpPicture *p, uint32_t *again)
{
	r->file = file;
	r->size = size;
	r->w = p->w;
	r->h = p->h;
	r->y = r->opaque = 0;
	r->rows = NULL;
	r->lossless = NULL;
	const int status = LOSSLESS_PICTURE(p) ? start_lossless(r, file + p->data.at, p->data.size, again) : start_lossy(r, p, again);
	r->open = !status;
	return status;
}

void
webp_finish(WebpReader *r)
{
	if (IS_LOSSLESS(r)) {
		vp8l_close(r->lossless);
		return;
	}
	vp8_close(&r->lossy);
	if (HAS_ALPHA(r))
		alpha_close(r->alpha);
	free(r->rows);
}

/* ---- Planes ---- */

/* In promises: a plane whose next row needs none that aren't there any more. It knows
 * so many. */
#define WAITS(p, known) (PLANE_STATE(p) && ((known) == 0 || (known) < (p)->window.end))
#define COLOR_ROWS(n) (((n) + 1) / 2)

/* Reduce the next rows of one plane, which begins here. */
static void
put_plane(Plane *p, const uint8_t *rows, int stride, int room, int first, int end)
PROMISE(
	needs(PLANE(p) && PLANE_OUT(p) && first >= 0 && first <= p->window.start && first <= end && end <= p->y.from)
	needs(room >= 1 && room <= 1 << 14 && end - first <= room && stride >= p->from + 15 && stride <= 1 << 15)
	needs(PRODUCT(room, stride) <= 1 << 29 && object(rows, PRODUCT(room, stride) + p->from + 15))
	writes(p->done, p->window, whole(p->out); IF_ANY(p->sums); IF_ANY(p->lines))
	gives(WAITS(p, end))
)
{
	/* One more row can be read. */
	inside(0, end - first, room, stride);
	adds_up(end - first, 1, end - first + 1, stride);
	(void) product(1, stride);
	plane_rows(p, rows, stride, first, end);
}

/* In promises: how many rows of a plane are known if it begins in row `top` of the picture, and if there are all rows up to `end` */
#define ROWS_KNOWN(p, end, top) ((end) <= (top) ? 0 : (end) - (top) < (p)->y.from ? (end) - (top) : (p)->y.from)

/* The same if the plane is only a part of these rows. It begins in row `top` of the picture, and in column `left`. */
static void
put_cut(Plane *p, const uint8_t *rows, int stride, int room, int first, int end, int left, int top)
PROMISE(
	needs(PLANE(p) && PLANE_OUT(p) && first >= 0 && first <= end && end <= 1 << 14 && end - first <= room && room >= 1 && room <= 1 << 14)
	needs(left >= 0 && left <= MOST_SAMPLES && top >= 0 && top <= MOST_SAMPLES && (p->done == p->h || first <= top || first - top <= p->window.start))
	needs(stride >= left + p->from + 15 && stride <= 1 << 15 && PRODUCT(room, stride) <= 1 << 29 && object(rows, PRODUCT(room, stride) + stride))
	writes(p->done, p->window, whole(p->out); IF_ANY(p->sums); IF_ANY(p->lines))
	gives(WAITS(p, ROWS_KNOWN(p, end, top)))
)
{
	const int above = first < top ? top - first : 0, to = (end < top + p->y.from ? end : top + p->y.from) - top;
	if (to <= 0 || p->done == p->h)
		return;
	adds_up(above, room - above, room, stride);
	(void) product(room - above, stride);
	put_plane(p, rows + product(above, stride) + left, stride, room - above, first + above - top, to);
}

/* The rows that a new one can need at once */
static int
most_rows(const Plane *light, const Plane *blue, const Plane *red)
PROMISE(
	needs(object(light, sizeof(Plane)) && PLANE_SIZES(light) && object(blue, sizeof(Plane)) && PLANE_SIZES(blue))
	needs(object(red, sizeof(Plane)) && PLANE_SIZES(red))
	writes()
	gives(returned >= PLANE_WINDOW(light) && returned >= 2 * PLANE_WINDOW(blue) && returned >= 2 * PLANE_WINDOW(red))
)
{
	const int a = plane_window(light), b = plane_window(blue), c = plane_window(red), color = 2 * (b > c ? b : c);
	return a > color ? a : color;
}

#define SIZE_OF(p, w, h) ((p)->from == (w) && (p)->y.from == (h))
#define CHANGED_PLANE(p) p->done, p->window, whole(p->out)
#define IF_BUFFERS(p) IF_ANY(p->sums); IF_ANY(p->lines)

/* Two columns and rows share a color, so a part begins with both. */
#define PART_BEGINS(part) ((part).x >= 0 && (part).x <= MOST_SAMPLES && (part).x % 2 == 0 && (part).y >= 0 && (part).y <= MOST_SAMPLES && (part).y % 2 == 0)

/* Reduce the next rows of a color. */
static void
put_color(const Vp8Rows *rows, uint32_t from, Rect part, Plane *p)
PROMISE(
	needs(object(rows, sizeof(*rows)) && VP8_ROWS(rows) && (from == rows->u || from == rows->v))
	needs(PLANE(p) && PLANE_OUT(p) && PART_BEGINS(part) && rows->color_stride >= part.x / 2 + p->from + 15)
	needs(p->done == p->h || rows->first <= part.y || (rows->first - part.y) / 2 <= p->window.start)
	writes(CHANGED_PLANE(p); IF_BUFFERS(p))
	gives(WAITS(p, ROWS_KNOWN(p, COLOR_ROWS(rows->end), part.y / 2)))
)
{
	half_planes(rows->room, rows->stride);
	put_cut(p, rows->y + from, rows->color_stride, rows->room / 2, rows->first / 2, COLOR_ROWS(rows->end), part.x / 2, part.y / 2);
}

/* In promises: the planes of a part, and what the next rows change */
#define THREE_PLANES(light, blue, red, w, h) (PLANE(light) && PLANE_OUT(light) && SIZE_OF(light, w, h) && \
	PLANE(blue) && PLANE_OUT(blue) && SIZE_OF(blue, COLOR_ROWS(w), COLOR_ROWS(h)) && \
	PLANE(red) && PLANE_OUT(red) && SIZE_OF(red, COLOR_ROWS(w), COLOR_ROWS(h)))
#define THREE_WAIT(light, blue, red, rows, top) (WAITS(light, ROWS_KNOWN(light, (rows)->end, top)) && \
	WAITS(blue, ROWS_KNOWN(blue, COLOR_ROWS((rows)->end), (top) / 2)) && WAITS(red, ROWS_KNOWN(red, COLOR_ROWS((rows)->end), (top) / 2)))
/* The part that the planes have of a picture with these sides */
#define PLANES_PART(part, all_w, all_h) (PART_BEGINS(part) && IN_CANVAS(part, all_w, all_h) && (part).w >= 1 && (part).h >= 1)
#define ALL_CHANGED(light, blue, red) CHANGED_PLANE(light), CHANGED_PLANE(blue), CHANGED_PLANE(red); \
	IF_BUFFERS(light); IF_BUFFERS(blue); IF_BUFFERS(red)
/* The decoder keeps the rows that they still need. */
#define KEEPS_FOR(d, light, blue, red) (16 * (d)->kept >= (PLANE_WINDOW(light) < (d)->h ? PLANE_WINDOW(light) : (d)->h) && \
	16 * (d)->kept >= (2 * PLANE_WINDOW(blue) < (d)->h ? 2 * PLANE_WINDOW(blue) : (d)->h) && \
	16 * (d)->kept >= (2 * PLANE_WINDOW(red) < (d)->h ? 2 * PLANE_WINDOW(red) : (d)->h))

/* Decode the next rows, and put them into the planes. The result is 0 or 422. */
static int
next_planes(Vp8Reader *d, Rect part, Plane *light, Plane *blue, Plane *red)
PROMISE(
	needs(VP8_READER(d) && d->next < d->down && PLANES_PART(part, 16 * d->across, d->h))
	needs(THREE_PLANES(light, blue, red, part.w, part.h) && THREE_WAIT(light, blue, red, &d->rows, part.y) && KEEPS_FOR(d, light, blue, red))
	writes(VP8_CHANGED_READER(d), ALL_CHANGED(light, blue, red))
	gives(returned == 0 || returned == 422)
	gives(returned || (VP8_READER_STATE(d) && VP8_HEADER_DONE(d) && d->next == before(d->next) + 1 && THREE_WAIT(light, blue, red, &d->rows, part.y)))
)
{
	if (!vp8_more(d))
		return 422;
	const Vp8Rows *const rows = &d->rows;
	put_cut(light, rows->y, rows->stride, rows->room, rows->first, rows->end, part.x, part.y);
	put_color(rows, rows->u, part, blue);
	put_color(rows, rows->v, part, red);
	return 0;
}

/* If each side becomes 2.5 times smaller, a new pixel covers a good part of a block. Then nobody
 * sees whether its edges were smoothed, unless the file asks for a lot of that. Files of low
 * quality do, and their blocks are easy to see. */
enum { SEEN_LEVEL = 30 };

static int
is_much_smaller(int from, int to)
{
	return 5 * to <= 2 * from;
}

/* Read a picture whose rows go to these planes. */
static int
read_planes(const uint8_t *file, const WebpPicture *p, Rect part, int plain, Plane *light, Plane *blue, Plane *red)
PROMISE(
	needs(object(p, sizeof(*p)) && PICTURE(*p, 1 << 28) && object(file, p->data.at + p->data.size))
	needs(p->w <= MOST_SAMPLES && p->h <= MOST_SAMPLES && PLANES_PART(part, p->w, p->h) && THREE_PLANES(light, blue, red, part.w, part.h))
	writes(heap, ALL_CHANGED(light, blue, red))
)
{
	Vp8Reader d;
	int status = vp8_open(&d, file + p->data.at, p->data.size, p->w, p->h, most_rows(light, blue, red));
	if (status)
		return status;
	if (plain)
		vp8_keep_edges(&d, SEEN_LEVEL);
	/* Nobody needs the rows below the part. */
	while (!status && d.next < d.down && (light->done < light->h || blue->done < blue->h || red->done < red->h))
	LOOP(
		writes(status, VP8_CHANGED_READER(&d), ALL_CHANGED(light, blue, red))
		keeps(status || (VP8_READER_STATE(&d) && VP8_HEADER_DONE(&d) && THREE_WAIT(light, blue, red, &d.rows, part.y)))
		lessens(status ? 0 : d.down + 1 - d.next)
	)
		status = next_planes(&d, part, light, blue, red);
	vp8_close(&d);
	return status;
}

int
webp_read_planes(const uint8_t *file, const WebpPicture *p, const Reduced *to, int orientation, enum PlanesFor use, int lobes, uint8_t *out)
{
	const int w = to->w, h = to->h;
	Rect part = to->part;
	/* Two columns and rows share a color. */
	part.x &= ~1;
	part.y &= ~1;
	const int turned = orientation >= 5, stride = vp8_stride(turned ? h : w), rows = vp8_rows(turned ? w : h);
	const int half = use == FOR_WEBP, color_stride = half ? stride / 2 : stride;
	const uint32_t size = product(rows, stride), color_size = half ? size / 4 : size;
	const enum Range range = use == FOR_JPEG ? FROM_COLORS : JPEG_RANGE;
	half_planes(rows, stride);
	const Side x = { part.w, w, 1, 1, part.w }, y = { part.h, h, 1, 1, part.h };
	const Side color_x = { part.w, w, 1, 2, COLOR_ROWS(part.w) }, color_y = { part.h, h, 1, 2, COLOR_ROWS(part.h) };
	Plane *const light = plane_new(x, y, orientation, 0, use == FOR_JPEG ? FROM_BRIGHTNESS : JPEG_RANGE, lobes, NULL, out, stride);
	Plane *const blue = plane_new(color_x, color_y, orientation, half, range, lobes, NULL, out + size, color_stride);
	Plane *const red = plane_new(color_x, color_y, orientation, half, range, lobes, blue, out + size + color_size, color_stride);
	const int status = light && blue && red ? read_planes(file, p, part, is_much_smaller(part.w, w) && is_much_smaller(part.h, h), light, blue, red) : 413;
	plane_free(light);
	plane_free(blue);
	plane_free(red);
	return status;
}
