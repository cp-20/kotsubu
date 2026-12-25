/* All pictures come out in rows, and only the rows that others need stay in memory. */
#include "webp-reader.h"
#include <stdlib.h>
#include <string.h>
#include "alpha-reader.h"
#include "animation.h"
#include "codec.h"
#include "over.h"
#include "planes.h"
#include "vp8/decoder.h"
#include "vp8/encoder.h"
#include "vp8/pixels.h"
#include "vp8l-reader.h"

/* The decoder for lossy pictures passes on a row of macroblocks, eight more rows
 * at the end because the edges are smooth, and one waited for the colors below. */
enum { MOST_ROWS = 16 + 8 + 1 };

/* The rows of a lossy picture go through this. */
typedef struct {
	TakeRows *take;
	void *to;
	uint8_t *rows;
	int stride;
	int w, y;                    /* the width of the picture, and its next row */
	AlphaReader *alpha;
} Reader;

/* ---- Rows ---- */

/* Decode the next rows of a lossy picture. Returns how many new rows of pixels they
 * make behind the first y, or 0 if the data are damaged. */
static int
more_pixels(Vp8Reader *d, int y)
PROMISE(
	needs(READER(d) && d->next < d->down && d->kept >= 1 && y == (d->next ? d->rows.end - 1 : 0))
	writes(CHANGED_READER(d))
	gives(returned >= 0 && returned <= MOST_ROWS)
	gives(!returned || (READER_STATE(d) && HEADER_DONE(d) && d->next == before(d->next) + 1 && y + returned == READY_ROWS(&d->rows, d->h)))
	gives(!returned || d->rows.first == 0 || y >= d->rows.first + VP8_PIXELS_KEEP)
)
{
	return vp8_more(d) ? vp8_ready(&d->rows, d->h) - y : 0;
}

/* Pass on the next rows of a lossy picture. Returns 0 if the data are damaged. */
static int
put_lossy(Reader *r, Vp8Reader *d)
{
	const int count = more_pixels(d, r->y);
	const uint8_t *alpha = NULL;
	if (!count || (r->alpha && !(alpha = alpha_rows(r->alpha, count))))
		return 0;
	vp8_pixels(&d->rows, r->w, d->h, r->y, count, alpha, r->rows, r->stride);
	r->take(r->to, r->rows, r->stride, count);
	r->y += count;
	return 1;
}

/* ---- Pictures ---- */

static int
read_lossy(const uint8_t *file, const WebpPicture *p, TakeRows *take, void *to)
{
	Reader r = { .take = take, .to = to, .w = p->w, .stride = 4 * p->w };
	int status = 0;
	if (p->alpha.at)
		r.alpha = alpha_open(file + p->alpha.at, p->alpha.size, p->w, p->h, MOST_ROWS, &status);
	if (!status && !(r.rows = malloc((size_t) MOST_ROWS * r.stride)))
		status = 413;
	Vp8Reader d;
	if (!status && !(status = vp8_open(&d, file + p->data.at, p->data.size, p->w, p->h, VP8_PIXELS_KEEP))) {
		while (!status && r.y < p->h)
			status = put_lossy(&r, &d) ? 0 : 422;
		vp8_close(&d);
	}
	alpha_close(r.alpha);
	free(r.rows);
	return status;
}

static int
read_lossless(const uint8_t *data, const WebpPicture *p, TakeRows *take, void *to)
{
	int status;
	size_t stride;
	Vp8lReader *const r = vp8l_open(data, p->data.size, p->w, p->h, VP8L_BGRA, &status);
	for (int y = 0, count; !status && y < p->h; y += count) {
		const uint8_t *const rows = vp8l_rows(r, &count, &stride);
		if (!rows) {
			status = 422;
			break;
		}
		take(to, rows, stride, count);
	}
	vp8l_close(r);
	return status;
}

int
webp_read(const uint8_t *file, const WebpPicture *p, TakeRows *take, void *to)
{
	return p->lossless ? read_lossless(file + p->data.at, p, take, to) : read_lossy(file, p, take, to);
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
	needs(PLANE(p) && PLANE_OUT(p) && first >= 0 && first <= p->window.start && first <= end && end <= p->down.from)
	needs(room >= 1 && room <= 1 << 14 && end - first <= room && stride >= p->from + 15 && stride <= 1 << 15)
	needs(PRODUCT(room, stride) <= 1 << 29 && object(rows, PRODUCT(room, stride) + stride))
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

#define SIZE_OF(p, w, h) ((p)->from == (w) && (p)->down.from == (h))
#define CHANGED_PLANE(p) p->done, p->window, whole(p->out)
#define IF_BUFFERS(p) IF_ANY(p->sums); IF_ANY(p->lines)

/* Reduce the next rows of a color. */
static void
put_color(const Vp8Rows *rows, uint32_t from, Plane *p)
PROMISE(
	needs(object(rows, sizeof(*rows)) && VP8_ROWS(rows) && (from == rows->u || from == rows->v))
	needs(PLANE(p) && PLANE_OUT(p) && rows->first / 2 <= p->window.start && COLOR_ROWS(rows->end) <= p->down.from && rows->color_stride >= p->from + 15)
	writes(CHANGED_PLANE(p); IF_BUFFERS(p))
	gives(WAITS(p, COLOR_ROWS(rows->end)))
)
{
	half_planes(rows->room, rows->stride);
	put_plane(p, rows->y + from, rows->color_stride, rows->room / 2, rows->first / 2, COLOR_ROWS(rows->end));
}

/* In promises: the planes of a picture, and what the next rows change */
#define THREE_PLANES(light, blue, red, w, h) (PLANE(light) && PLANE_OUT(light) && SIZE_OF(light, w, h) && \
	PLANE(blue) && PLANE_OUT(blue) && SIZE_OF(blue, COLOR_ROWS(w), COLOR_ROWS(h)) && \
	PLANE(red) && PLANE_OUT(red) && SIZE_OF(red, COLOR_ROWS(w), COLOR_ROWS(h)))
#define THREE_WAIT(light, blue, red, rows) \
	(WAITS(light, (rows)->end) && WAITS(blue, COLOR_ROWS((rows)->end)) && WAITS(red, COLOR_ROWS((rows)->end)))
#define ALL_CHANGED(light, blue, red) CHANGED_PLANE(light), CHANGED_PLANE(blue), CHANGED_PLANE(red); \
	IF_BUFFERS(light); IF_BUFFERS(blue); IF_BUFFERS(red)
/* The decoder keeps the rows that they still need. */
#define KEEPS_FOR(d, light, blue, red) (16 * (d)->kept >= (PLANE_WINDOW(light) < (d)->h ? PLANE_WINDOW(light) : (d)->h) && \
	16 * (d)->kept >= (2 * PLANE_WINDOW(blue) < (d)->h ? 2 * PLANE_WINDOW(blue) : (d)->h) && \
	16 * (d)->kept >= (2 * PLANE_WINDOW(red) < (d)->h ? 2 * PLANE_WINDOW(red) : (d)->h))

/* Decode the next rows, and put them into the planes. The result is 0 or 422. */
static int
next_planes(Vp8Reader *d, int w, Plane *light, Plane *blue, Plane *red)
PROMISE(
	needs(READER(d) && d->next < d->down && w >= 1 && d->across == (w + 15) / 16)
	needs(THREE_PLANES(light, blue, red, w, d->h) && THREE_WAIT(light, blue, red, &d->rows) && KEEPS_FOR(d, light, blue, red))
	writes(CHANGED_READER(d), ALL_CHANGED(light, blue, red))
	gives(returned == 0 || returned == 422)
	gives(returned || (READER_STATE(d) && HEADER_DONE(d) && d->next == before(d->next) + 1 && THREE_WAIT(light, blue, red, &d->rows)))
)
{
	(void) w;
	if (!vp8_more(d))
		return 422;
	const Vp8Rows *const rows = &d->rows;
	put_plane(light, rows->y, rows->stride, rows->room, rows->first, rows->end);
	put_color(rows, rows->u, blue);
	put_color(rows, rows->v, red);
	return 0;
}

/* Read a picture whose rows go to these planes. */
static int
read_planes(const uint8_t *file, const WebpPicture *p, Plane *light, Plane *blue, Plane *red)
PROMISE(
	needs(object(p, sizeof(*p)) && PICTURE(*p, 1 << 28) && object(file, p->data.at + p->data.size))
	needs(THREE_PLANES(light, blue, red, p->w, p->h))
	writes(heap, ALL_CHANGED(light, blue, red))
)
{
	Vp8Reader d;
	int status = vp8_open(&d, file + p->data.at, p->data.size, p->w, p->h, most_rows(light, blue, red));
	if (status)
		return status;
	while (!status && d.next < d.down)
	LOOP(
		writes(status, CHANGED_READER(&d), ALL_CHANGED(light, blue, red))
		keeps(status || (READER_STATE(&d) && HEADER_DONE(&d) && THREE_WAIT(light, blue, red, &d.rows)))
		lessens(status ? 0 : d.down + 1 - d.next)
	)
		status = next_planes(&d, p->w, light, blue, red);
	vp8_close(&d);
	return status;
}

int
webp_read_planes(const uint8_t *file, const WebpPicture *p, int w, int h, int orientation, uint8_t *out)
{
	const int turned = orientation >= 5, stride = vp8_stride(turned ? h : w), rows = vp8_rows(turned ? w : h);
	const uint32_t size = product(rows, stride);
	half_planes(rows, stride);
	const Side x = { p->w, w, 1, 1, p->w }, y = { p->h, h, 1, 1, p->h };
	const Side color_x = { p->w, w, 1, 2, COLOR_ROWS(p->w) }, color_y = { p->h, h, 1, 2, COLOR_ROWS(p->h) };
	Plane *const light = plane_new(x, y, orientation, 0, JPEG_RANGE, out, stride);
	Plane *const blue = plane_new(color_x, color_y, orientation, 1, JPEG_RANGE, out + size, stride / 2);
	Plane *const red = plane_new(color_x, color_y, orientation, 1, JPEG_RANGE, out + size + size / 4, stride / 2);
	const int status = light && blue && red ? read_planes(file, p, light, blue, red) : 413;
	plane_free(light);
	plane_free(blue);
	plane_free(red);
	return status;
}

/* ---- Animations ---- */

int
webp_open(Animation *a, const uint8_t *data, size_t size, int rgba)
{
	*a = (Animation) { .data = data, .size = size, .orientation = 1, .rgba = rgba };
	WebpFile *const f = &a->webp.file;
	if (webp_file(f, data, size) || !f->frames)
		return 422;
	a->w = f->w;
	a->h = f->h;
	a->frames = f->frames;
	a->plays = f->plays;
	a->background = f->background;
	if (!acceptable(a->w, a->h, MOST_CANVAS))
		return 413;
	if (f->exif.at)
		a->orientation = exif_orientation(data + f->exif.at, f->exif.size);
	if (f->profile.at) {
		Image found = { 0 };
		const int status = save_profile(&found, data + f->profile.at, f->profile.size);
		a->profile = found.profile;
		if (status)
			return status;
	}
	a->canvas = calloc((size_t) a->w * a->h, 4);
	return a->canvas ? 0 : 413;
}

void
webp_close(Animation *a)
{
	WebPDataClear(&a->profile);
	free(a->canvas);
	*a = (Animation) { 0 };
}

typedef struct {
	const Animation *a;
	Rect rect;
	int y, blend;
} Drawing;

static void
draw(void *to, const uint8_t *rows, int stride, int count)
{
	Drawing *const d = to;
	const Animation *const a = d->a;
	const Rect r = d->rect, last = a->last;
	for (; count--; d->y++, rows += stride) {
		const uint32_t *const in = (const uint32_t *) rows;
		uint32_t *const out = a->canvas + (size_t) d->y * a->w + r.x;
		/* Where the last frame disappeared there is nothing to blend with. */
		const int clear = a->gone && d->y >= last.y && d->y < last.y + last.h;
		const int from = clear ? last.x - r.x : 0, end = clear ? from + last.w : 0;
		uint32_t all = ~0u;
		for (int x = 0; x < r.w; x++)
			all &= in[x];
		const int blend = d->blend && all >> 24 != 255;
		for (int x = 0; x < r.w; x++) {
			uint32_t p = in[x];
			if (a->rgba)
				p = (p & 0xff00ff00) | (p >> 16 & 255) | (p & 255) << 16;
			out[x] = blend && p >> 24 != 255 && (x < from || x >= end) ? over(p, out[x]) : p;
		}
	}
}

int
webp_next(Animation *a, int *duration)
{
	WebpFrame f;
	if (a->index >= a->frames || webp_frame(&a->webp.file, a->data, &f))
		return 422;
	*duration = f.duration;
	const Rect r = f.place, last = a->last;
	const int full = r.w == a->w && r.h == a->h;
	for (int y = 0; a->gone && y < last.h; y++)
		memset(a->canvas + (size_t) (last.y + y) * a->w + last.x, 0, 4 * last.w);
	/* Such a frame replaces the canvas, or is the only one on it. */
	const int alone = a->index == 0 || (full && ((!f.picture.lossless && !f.picture.translucent) || !f.blend)) ||
		(a->gone && (a->webp.alone || (last.w == a->w && last.h == a->h)));
	Drawing d = { a, r, r.y, f.blend && !alone };
	const int status = webp_read(a->data, &f.picture, draw, &d);
	a->index++;
	a->last = r;
	a->gone = f.gone;
	a->webp.alone = alone;
	return status;
}
