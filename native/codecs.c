/* Single-threaded codec adapters for the compact Worker */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifdef CBMC
/* The last status from bmp.c. There the proofs show that it reads each valid file within its limits, so read_bmp()
 * promises that it adds no reasons of its own. */
static int bitmap_status;
#define STILL_VARIABLES , bitmap_status
#define bitmap_says(status) ((void) (bitmap_status = (status)))
#else
#define bitmap_says(status) ((void) 0)
#endif
#include "bmp.h"
#include "changes.h"
#include "codec.h"
#include "color-table.h"
#include "jpeg-reader.h"
#include "planned.h"
#include "png-chunks.h"
#include "png-reader.h"
#include "vp8/encoder.h"
#include "webp-reader.h"

/* Look for runs of the same color. Sample across the whole canvas, so
 * a transparent border alone doesn't classify a photograph as line art.
 */
int
has_runs(const uint8_t *pixels, size_t count, unsigned percent)
{
	if (count < 2)
		return 0;
	unsigned matches = 0;
	for (unsigned i = 0; i < RUN_PLACES; i++)
	COUNTS(i, RUN_PLACES, matches)
	{
		const uint8_t *at = pixels + 4 * run_place(count, i);
		/* Hidden colors must not choose the filter for visible ones. */
		matches += (!at[3] && !at[7]) || !memcmp(at, at + 4, 4);
	}
	return matches * 100 >= percent * RUN_PLACES;
}

/* Count up to limit + 1 (at most 256) colors. Most photos exit within
 * one scanline. When choosing the encoder, transparency counts as one
 * color, whatever the RGB behind it. Zero is the empty slot.
 *
 * A color is in the first of 512 places which its bits choose, or behind other
 * colors that follow each other from there on. So with n colors, everything is
 * empty from place 512 + n on. There are less than 256, so each search ends. */
#define PLACES_TAKEN(colors, n) (n <= 255 && every(i, 512 + 256, colors[i] == 0 || (unsigned) i < 512 + n))

/* Move all colors, which are `count`, to where another factor puts them. Returns how far one of them is from its place, at most. */
static unsigned
move_colors(uint32_t colors[512 + 256], unsigned count, uint32_t factor)
PROMISE(
	needs(object(colors, 4 * (512 + 256)) && count <= 255)
	writes(bytes(colors, 4 * (512 + 256)))
	gives(PLACES_TAKEN(colors, count))
)
{
	uint32_t before[512 + 256];
	unsigned far = 0;
	memcpy(before, colors, sizeof(before));
	memset(colors, 0, sizeof(before));
	for (unsigned i = 0, moved = 0; i < 512 + 256 && moved < count; i++)
	LOOP(
		writes(i, moved, far, bytes(colors, 4 * (512 + 256)))
		keeps(i <= 512 + 256 && moved <= count && PLACES_TAKEN(colors, moved))
		lessens(512 + 256 - i)
	)
		if (before[i]) {
			const unsigned first = color_place(before[i], factor, 9);
			unsigned pos = first;
			while (colors[pos])
			LOOP(writes(pos) keeps(pos <= 512 + moved) lessens(512 + moved - pos))
				pos++;
			colors[pos] = before[i];
			far = pos - first > far ? pos - first : far;
			moved++;
		}
	return far;
}

unsigned
palette_count(const uint8_t *bgra, int w, int h, int stride, unsigned limit, int count_clear)
{
	uint32_t colors[512 + 256] = { 0 };
	uint32_t last = 0, factor = FIRST_FACTOR;
	unsigned count = 0;
	int zero = 0, moves = 0;
	for (int y = 0; y < h; y++)
	LOOP(
		writes(y, last, count, zero, factor, moves, whole(colors))
		keeps(y >= 0 && y <= h && moves >= 0 && moves <= MOST_MOVES && PLACES_TAKEN(colors, count))
		lessens(h - y)
	)
	{
		const uint32_t *const row = (const uint32_t *) (bgra + row_offset(y, h, stride));
		for (int x = 0; x < w; x += 16)
		LOOP(
			writes(x, last, count, zero, factor, moves, whole(colors))
			keeps(moves >= 0 && moves <= MOST_MOVES && x >= 0 && x <= w + 15 && x % 16 == 0 && PLACES_TAKEN(colors, count))
			lessens(w + 15 - x)
		)
			/* Nothing is known about the first pixel, so it isn't like the one before it. */
			for (uint32_t others = last_changes(row + x, x ? row[x - 1] : ~row[0], w - x); others; others &= others - 1)
			LOOP(
				writes(others, last, count, zero, factor, moves, whole(colors))
				keeps(moves >= 0 && moves <= MOST_MOVES && others >> 16 == 0 && (w - x >= 16 || others >> (w - x) == 0) && PLACES_TAKEN(colors, count))
				lessens(others)
			)
			{
				const uint32_t pixel = row[x + __builtin_ctz(others)];
				if (!(pixel >> 24)) {
					zero = count_clear;
					continue;
				}
				if (pixel == last)
					continue;
				last = pixel;
				const unsigned first = color_place(pixel, factor, 9);
				unsigned pos = first;
				while (colors[pos] && colors[pos] != pixel)
				LOOP(writes(pos) keeps(pos <= 512 + count) lessens(512 + count - pos))
					pos++;
				if (!colors[pos]) {
					if (++count > limit || count == 256)
						return count;
					colors[pos] = pixel;
					for (unsigned far = pos - first; far >= FAR_PLACE && moves < MOST_MOVES; moves++)
					LOOP(
						writes(far, moves, factor, whole(colors))
						keeps(moves >= 0 && moves <= MOST_MOVES && PLACES_TAKEN(colors, count))
						lessens(MOST_MOVES - moves)
					)
						far = move_colors(colors, count, factor = NEXT_FACTOR(factor));
				}
			}
	}
	return count + zero;
}

int
palette_art(const uint8_t *bgra, size_t pixels)
{
	(void) product(0, 0);
	return palette_count(bgra, (int) pixels, 1, 0, 32, 0) <= 32;
}

/* Three facts for proofs. The first two are about numbers as PRODUCT() has them, see lines.h. Proof: products */
static inline void
side_product(int a, int b)
PROMISE(needs(a >= 0 && a <= MOST_SOURCE && b >= 0 && b <= MOST_SOURCE) writes() gives(PRODUCT(a, b) == (uint32_t) (a * b)))
{
	(void) a, (void) b;
}

/* Like whole_lines(). Proof: cases PRODUCTS:1 */
static inline void
rounds_down(int all, int part)
PROMISE(
	needs(all >= 0 && all <= 1 << 28 && part >= 1 && part <= MOST_SOURCE)
	writes()
	gives(PRODUCT(all / part, part) <= (uint32_t) all)
	gives(all / part <= 1 << 15 || PRODUCT(1 << 15, part) <= (uint32_t) all)
)
{
	(void) all, (void) part;
}

/* A side doesn't grow if the other one doesn't. Lean says the same: `fits` in proofs/Claims.lean. Proof: z3 */
static inline void
not_longer(int side, int bound, int other)
PROMISE(
	needs(side >= 1 && side <= MOST_SOURCE && other >= 1 && other <= MOST_SOURCE && bound >= 0 && bound <= other)
	writes()
	gives(side * bound / other <= side)
)
{
	(void) side, (void) bound, (void) other;
#ifdef CBMC
	const int now = side * bound / other;
	side_product(side, bound);
	rounds_down(side * bound, other);
	(void) product(side, other);
	/* side * bound <= side * other < (side + 1) * other */
	exchanged(side, bound);
	exchanged(side, other);
	lines_apart(bound, other, side);
	lines_apart(side, now <= 1 << 15 ? now : 1 << 15, other);
#endif
}

/* The same as below if the result has the shape of its bounds */
static __attribute__((noinline)) int
part_dimensions(Image *img, int w, int h)
PROMISE(
	needs(object(img, sizeof(Image)) && w >= 1 && w <= MOST_SOURCE && h >= 1 && h <= MOST_SOURCE)
	writes(FINDS_SIDES(img))
	gives(returned == 0 || returned == 413)
	gives(returned || SIDES(img))
	gives(img->source_w == (img->transpose ? h : w) && img->source_h == (img->transpose ? w : h))
	gives(STAYS_IN(img, w, h) && img->width >= 1 && img->width <= img->part.w && img->height >= 1 && img->height <= img->part.h)
	gives((img->resized != 0) == (img->part.w != img->width || img->part.h != img->height))
	gives(returned != 413 || RESULT_TOO_LARGE(img))
)
{
	const int across = between(1, img->transpose ? img->bound_h : img->bound_w, MOST_SAMPLES), down = between(1, img->transpose ? img->bound_w : img->bound_h, MOST_SAMPLES);
	img->source_w = img->transpose ? h : w;
	img->source_h = img->transpose ? w : h;
	const Rect part = img->part = part_of_picture(w, h, across, down, img->place_x, img->place_y, img->orientation);
	img->cut = part.w < w || part.h < h;
	img->width = bounded(part.w, across);
	img->height = bounded(part.h, down);
	img->resized = part.w != img->width || part.h != img->height;
	return acceptable(img->width, img->height, img->lossless ? MOST_LOSSLESS : MOST_RESULT) ? 0 : 413;
}

/* Proof: z3 */
int
dimensions_limit(Image *img, int w, int h, int pixels)
{
	if (w < 1 || h < 1)
		return 422;
	if (pixels > MOST_PIXELS ? !acceptable_large(w, h, pixels) : !acceptable(w, h, pixels))
		return 413;
	side_product(w, h);
	/* Fit in display coordinates first. The resizer applies EXIF after
	 * filtering, so the two bounds must be exchanged before filtering. */
	const int x = bounded(w, img->transpose ? img->bound_h : img->bound_w);
	const int y = bounded(h, img->transpose ? img->bound_w : img->bound_h);
	img->part = (Rect) { 0, 0, w, h };
	img->cut = 0;
	if (img->place_x)
		return part_dimensions(img, w, h);
	not_longer(w, y, h);
	not_longer(h, x, w);
	img->source_w = img->transpose ? h : w;
	img->source_h = img->transpose ? w : h;
	img->width = fit_width(w, h, x, y);
	img->height = fit_height(w, h, x, y);
	img->resized = w != img->width || h != img->height;
	return acceptable(img->width, img->height, img->lossless ? MOST_LOSSLESS : MOST_RESULT) ? 0 : 413;
}

int
dimensions(Image *img, int w, int h)
{
	return dimensions_limit(img, w, h, MOST_PIXELS);
}

static void
exchange_sides(Image *img)
{
	const int swap = img->width;
	img->width = img->height;
	img->height = swap;
	exchanged(img->width, img->height);
}

int
new_frame(Image *img)
{
	const size_t size = picture_size(img->width, img->height);
	img->frame = img->animated ? calloc(1, planned(size, PLAN_FRAME(img->height, img->width))) : malloc(planned(size, PLAN_FRAME(img->height, img->width)));
	return img->frame ? 0 : 413;
}

void
free_frame(Image *img)
{
	free(img->frame);
	free(img->planes);
	img->frame = img->planes = NULL;
}

void
free_source(Image *img)
{
	resize_free(img->filter);
	free(img->scratch);
	free(img->src);
	img->filter = NULL;
	img->scratch = img->src = NULL;
}

int
prepare(Image *img, int w, int h, int orientation, int alpha)
{
	if (w != img->width || h != img->height || orientation != 1 ||
		img->pad_x || img->pad_y || img->cut) {
		img->filter = resize_new(img->cut ? img->part.w : w, img->cut ? img->part.h : h, img->width, img->height,
			orientation, alpha, img->pad_x, img->pad_y, img->kernel);
		if (img->filter && img->cut)
			resize_part(img->filter, img->part.x, img->part.y);
		/* The plan for animations has no memory for this either: `areas` in proofs/Rules.lean. */
		if (!img->filter || (!img->animated && !resize_repeats(img->filter)))
			return 413;
		if (orientation >= 5)
			exchange_sides(img);
	}
	return new_frame(img);
}

int
prepare_planes(Image *img, int orientation)
{
	if (orientation >= 5)
		exchange_sides(img);
	img->planes = malloc(planned(planes_bytes(img), PLAN_PLANES((img->height + 15) & ~15, (img->width + 15) & ~15)));
	return img->planes ? 0 : 413;
}

void
keep_part(uint32_t *pixels, int w, Rect part)
{
	for (int y = 0; y < part.h; y++)
	COUNTS(y, part.h, whole(pixels))
	{
		grows(y, part.w, part.y + y, w);
		const uint32_t to = product(y, part.w), from = line_start(part.y + y, part.y + part.h, w) + part.x;
		memmove(pixels + to, pixels + from, 4 * part.w);
	}
}

int
from_pixels(Image *img, int w, int h, int orientation, int alpha)
{
	const int cut = img->cut;
	if (cut) {
		const Rect part = img->part;
		exchanged(w, h);
		inside(part.y, part.h, h, w);
		inside(0, part.y + part.h, h, w);
		keep_part((uint32_t *) img->scratch, w, part);
		grows(part.w, part.h, w, h);
		img->cut = 0;
		w = part.w;
		h = part.h;
	}
	if (w == img->width && h == img->height && orientation == 1) {
		/* Whoever writes the file has no room for what was cut off. */
		if (cut) {
			const int status = new_frame(img);
			if (!status)
				memcpy(img->frame, img->scratch, picture_size(w, h));
			return status;
		}
		img->frame = img->scratch;
		img->scratch = NULL;
		return 0;
	}
	const size_t pixels = product(w, h);
	if (has_lobes(img->kernel) && (has_runs(img->scratch, pixels, 75) || palette_art(img->scratch, pixels)))
		img->kernel = KERNEL_AREA;
	int status = prepare(img, w, h, orientation, alpha);
	if (!status)
		resize_frame(img->filter, img->scratch, img->frame);
	return status;
}

/* ---- WebP ---- */

/* Where the rows of a WebP picture go */
typedef struct {
	const Image *img;
	int y;                       /* the next row of the whole picture */
	uint32_t opaque;             /* bits to set */
	int look;                    /* Find out which bits all pixels have? */
	uint32_t all;                /* These. */
	Rect part;                   /* where the picture is on the canvas */
	uint32_t *row;               /* of the canvas, if that is larger, or NULL */
	uint32_t again;              /* how many groups of codes may be read again */
	int w, h;                    /* the sides of the canvas */
} WebpRows;

/* Proofs are for pictures that go through the resizer, and for the other ones, see "cases" in
 * prove.mjs. */
#ifdef FOR_FILTER
#define HAS_FILTER(img) FOR_FILTER
#else
#define HAS_FILTER(img) ((img)->filter != NULL)
#endif
/* In promises: the sides of the whole picture, and everything that its rows need */
#define WHOLE_W(t) (t)->w
#define WHOLE_H(t) (t)->h
#define TAKES_ROWS(needs, t) \
	needs(object(t, sizeof(WebpRows)) && object((t)->img, sizeof(Image)) && FRAME((t)->img)) \
	needs((t)->w >= 1 && (t)->w <= MOST_SOURCE && (t)->h >= 1 && (t)->h <= MOST_SOURCE) \
	needs(HAS_FILTER((t)->img) ? FILTER_OF((t)->img) && FILTER_ACROSS((t)->img->filter) <= (t)->w : \
		missing((t)->img->filter) && (t)->w == (t)->img->width && (t)->h == (t)->img->height) \
	needs((t)->part.x >= 0 && (t)->part.w >= 1 && (t)->part.w <= WHOLE_W(t) && (t)->part.x <= WHOLE_W(t) - (t)->part.w) \
	needs((t)->part.y >= 0 && (t)->part.h >= 1 && (t)->part.h <= WHOLE_H(t) && (t)->part.y <= WHOLE_H(t) - (t)->part.h) \
	needs((t)->y >= 0 && (t)->y <= WHOLE_H(t))
#define TAKES_CHANGES(t) (t)->y, (t)->all, (t)->again, whole((t)->img->frame); FILTER_PARTS(HAS_FILTER((t)->img), (t)->img->filter)
#define TAKES_STATE(t) (!HAS_FILTER((t)->img) || FILTER_STATE((t)->img->filter))

/* The bits that all pixels of a row have */
static uint32_t
common_bits(const uint32_t *row, int w)
PROMISE(needs(w >= 1 && w <= MOST_SOURCE && object(row, sizeof(*row) * w)) writes())
{
	uint32_t all = ~0u;
	WIDE_LOOP
	for (int x = 0; x < w; x++)
	COUNTS(x, w, all)
		all &= row[x];
	return all;
}

static void
copy_webp_row(uint32_t *out, const uint32_t *row, int w, uint32_t opaque)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && object(out, sizeof(*out) * w) && object(row, sizeof(*row) * w))
	writes(bytes(out, sizeof(*out) * w))
)
{
	WIDE_LOOP
	for (int x = 0; x < w; x++)
	COUNTS(x, w, bytes(out, sizeof(*out) * w))
		out[x] = row[x] | opaque;
}

/* Proof: cases FOR_FILTER */
static void
take_webp(WebpRows *t, const uint8_t *rows, int stride, int count)
PROMISE(
	TAKES_ROWS(needs, t)
	needs(count >= 1 && count <= WEBP_MOST_ROWS && count <= WHOLE_H(t) - t->y && (stride == 0 || stride >= 4 * WHOLE_W(t)) && stride <= 1 << 16)
	needs(object(rows, stride ? PRODUCT(count, stride) : 4 * WHOLE_W(t)))
	writes(TAKES_CHANGES(t))
	gives(t->y == before(t->y) + count && TAKES_STATE(t))
)
{
	const Image *const img = t->img;
	if (HAS_FILTER(img)) {
		adds_up(count - 1, 1, count, stride);
		(void) product(count, stride);
		(void) product(1, stride);
		stays_there(count - 1);
		resize_rows(img->filter, rows, stride, count, img->frame);
	}
	else {
		exchanged(img->width, img->height);
		for (int i = 0; i < count; i++)
		COUNTS(i, count, whole(img->frame))
		{
			stays_there(i);
			copy_webp_row((uint32_t *) img->frame + line_start(t->y + i, img->height, img->width),
				(const uint32_t *) (rows + line_start(i, count, stride)), img->width, t->opaque);
		}
	}
	t->y += count;
}

/* Take n times the row of the canvas.
 * Proof: cases FOR_FILTER */
static void
take_canvas_row(WebpRows *t, int n)
PROMISE(
	TAKES_ROWS(needs, t)
	needs(object(t->row, 4 * WHOLE_W(t)) && n >= 0 && n <= WHOLE_H(t) - t->y)
	writes(TAKES_CHANGES(t))
	gives(t->y == before(t->y) + n && TAKES_STATE(t))
)
{
	const int stride = 4 * WHOLE_W(t);
	(void) product(1, stride);
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, TAKES_CHANGES(t))
		keeps(i >= 0 && i <= n && t->y == entered(t->y) + i && TAKES_STATE(t))
		lessens(n - i)
	)
		take_webp(t, (const uint8_t *) t->row, stride, 1);
}

/* The rest of the canvas is transparent.
 * Proof: cases FOR_FILTER */
static void
take_part(WebpRows *t, const uint8_t *rows, int stride, int count)
PROMISE(
	TAKES_ROWS(needs, t)
	needs(object(t->row, 4 * WHOLE_W(t)))
	needs(count >= 1 && count <= WEBP_MOST_ROWS && count <= WHOLE_H(t) - t->y && (stride == 0 || stride >= 4 * t->part.w) && stride <= 1 << 16)
	needs(object(rows, stride ? PRODUCT(count, stride) : 4 * t->part.w))
	writes(whole(t->row), TAKES_CHANGES(t))
	gives(t->y == before(t->y) + count && TAKES_STATE(t))
)
{
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, whole(t->row), TAKES_CHANGES(t))
		keeps(i >= 0 && i <= count && t->y == entered(t->y) + i && TAKES_STATE(t))
		lessens(count - i)
	)
	{
		stays_there(i);
		memcpy(t->row + t->part.x, rows + line_start(i, count, stride), 4 * t->part.w);
		take_canvas_row(t, 1);
	}
}

/* Proof: cases FOR_FILTER; separate */
static int
read_webp_rows(WebpRows *t, const WebpPicture *p)
PROMISE(
	TAKES_ROWS(needs, t)
	needs(t->row != NULL ? object(t->row, 4 * WHOLE_W(t)) : missing(t->row))
	needs(t->row != NULL || t->part.w == WHOLE_W(t))
	needs(t->img->len <= 1 << 28 && object(t->img->src, t->img->len) && object(p, sizeof(*p)) && PICTURE(*p, t->img->len))
	needs(p->w <= VP8L_MOST_SIDE && p->h <= VP8L_MOST_SIDE)
	needs(p->w == t->part.w && p->h == t->part.h && t->y == t->part.y)
	writes(heap, TAKES_CHANGES(t); IF_ANY(t->row))
	gives(returned || (t->y >= t->part.y && t->y <= t->part.y + t->part.h && (t->img->cut || t->y == t->part.y + t->part.h)))
	gives(TAKES_STATE(t))
)
{
	WebpReader r;
	const int status = webp_start(&r, t->img->src, t->img->len, p, &t->again);
	if (status)
		return status;
	/* Nobody needs the rows below the part. */
	const Filter *const only = t->img->cut ? t->img->filter : NULL;
	while (r.open && r.y < r.h && !(only && only->fed == only->h))
	LOOP(
		writes(WEBP_CHANGES(&r), TAKES_CHANGES(t); IF_ANY(t->row))
		keeps(TAKES_STATE(t) && (!r.open || (WEBP_OPEN(&r) && t->y == t->part.y + r.y)))
		lessens(r.open ? r.h + 1 - r.y : 0)
	)
	{
		int count;
		const uint8_t *const rows = webp_rows(&r, &count);
		/* Repeated rows have the same bits as the one before. */
		for (int i = 0; rows && t->look && !r.opaque && r.step && i < count; i++)
		COUNTS(i, count, t->all)
			t->all &= common_bits((const uint32_t *) (rows + line_start(i, count, r.step)), t->part.w);
		if (rows && t->row)
			take_part(t, rows, r.step, count);
		else if (rows)
			take_webp(t, rows, r.step, count);
	}
	webp_finish(&r);
	return r.open ? 0 : 422;
}

/* The picture is a part of a canvas with w x h pixels.
 * Proof: cases FOR_FILTER */
static int
read_part(WebpRows *t, const WebpPicture *p, int w, int h)
PROMISE(
	TAKES_ROWS(needs, t)
	needs(w == WHOLE_W(t) && h == WHOLE_H(t))
	needs(t->img->len <= 1 << 28 && object(t->img->src, t->img->len) && object(p, sizeof(*p)) && PICTURE(*p, t->img->len))
	needs(p->w <= VP8L_MOST_SIDE && p->h <= VP8L_MOST_SIDE)
	needs(p->w == t->part.w && p->h == t->part.h && t->y == 0)
	writes(heap, pointer(t->row), TAKES_CHANGES(t))
	gives(TAKES_STATE(t))
)
{
	t->row = calloc(planned_each(w, 4, PLAN_ROW(w)));
	if (!t->row)
		return 413;
	take_canvas_row(t, t->part.y);
	const int status = read_webp_rows(t, p);
	memset(t->row, 0, 4 * w);
	if (!status)
		take_canvas_row(t, h - t->y);
	free(t->row);
	return status;
}

/* The picture has transparent pixels, but only the pixels themselves say so. */
enum { NOT_OPAQUE = -1 };

/* Read a picture to its place on a canvas with w x h pixels. The result is only NOT_OPAQUE
 * without `alpha`. */
static int
read_webp_pixels(Image *img, const WebpFrame *f, int w, int h, int orientation, int alpha)
PROMISE(
	needs(object(img, sizeof(Image)) && SIDES(img) && img->frame == NULL && img->filter == NULL)
	needs(img->len <= 1 << 28 && object(img->src, img->len) && object(f, sizeof(*f)) && PICTURE(f->picture, img->len))
	needs(w >= 1 && w <= VP8L_MOST_SIDE && h >= 1 && h <= VP8L_MOST_SIDE && orientation >= 1 && orientation <= 8)
	needs(!img->cut || STAYS_IN(img, w, h))
	needs(f->place.x >= 0 && f->place.w >= 1 && f->place.w <= w && f->place.x <= w - f->place.w && f->picture.w == f->place.w)
	needs(f->place.y >= 0 && f->place.h >= 1 && f->place.h <= h && f->place.y <= h - f->place.h && f->picture.h == f->place.h)
	writes(img->width, img->height, img->again, pointer(img->frame), pointer(img->filter), heap)
	gives(ANY_FILTER(img->filter) && (img->frame == NULL ? returned != 0 : FRAME(img)))
)
{
	const int status = prepare(img, w, h, orientation, alpha);
	if (status)
		return status;
	below_limit(h, w);
	const uint32_t most = most_again(product(h, w), 1);
	WebpRows to = { .img = img, .again = most, .opaque = alpha ? 0 : 0xff000000, .look = f->picture.lossless && !alpha, .all = 0xff000000, .part = f->place, .w = w, .h = h };
	const int whole = f->place.w == w && f->place.h == h, result = whole ? read_webp_rows(&to, &f->picture) : read_part(&to, &f->picture, w, h);
	img->again += most - to.again;
	return !result && to.look && to.all >> 24 != 255 ? NOT_OPAQUE : result;
}

/* Proof: products */
static inline void
even_product(uint32_t a, uint32_t b)
PROMISE(needs(a % 2 == 0) writes() gives(PRODUCT(a, b) % 2 == 0))
{
	(void) a, (void) b;
}

/* A plane of complete blocks has all rows, and an even number of samples. */
static inline void
planes_hold(int h, int w, int stride)
PROMISE(
	needs(h >= 1 && h <= MOST_SAMPLES && w >= 1 && w <= MOST_SAMPLES && stride >= 0 && stride <= 1 << 14)
	writes()
	gives(PRODUCT((h + 15) & ~15, stride) <= 1 << 28 && PRODUCT(h, stride) <= PRODUCT((h + 15) & ~15, stride) && PRODUCT((h + 15) & ~15, stride) % 2 == 0)
	gives(PRODUCT(h, 4 * w) == 4 * PRODUCT(w, h))
)
{
	grows(h, stride, (h + 15) & ~15, stride);
	even_product((h + 15) & ~15, stride);
	(void) picture_size(w, h);
	(void) product(1, 4 * w);
	adds_up(h - 1, 1, h, 4 * w);
}

/* Reduce brightness and colors of an opaque lossy picture apart from each other. */
static int
read_webp_planes(Image *img, const WebpPicture *p, int w, int h, int orientation, int jpeg)
PROMISE(
	needs(object(img, sizeof(Image)) && SIDES(img) && w == img->width && h == img->height && img->planes == NULL && img->frame == NULL)
	needs(img->len <= 1 << 28 && object(img->src, img->len) && object(p, sizeof(*p)) && PICTURE(*p, img->len) && orientation >= 1 && orientation <= 8)
	needs(p->w <= MOST_SOURCE && p->h <= MOST_SOURCE && STAYS_IN(img, p->w, p->h))
	writes(img->width, img->height, img->whole_colors, pointer(img->planes), pointer(img->frame), heap)
	gives(img->whole_colors == before(img->whole_colors))
	gives(returned ? ANY_BLOCK(img->planes) : img->planes == NULL || PLANES(img))
	gives(returned ? ANY_BLOCK(img->frame) : img->planes != NULL ? missing(img->frame) : FRAME(img))
)
{
	/* For JPEG files with a color for 2 × 2 pixels, the writer has to see the pixels: see sharp-colors.h. */
	const int pixels = jpeg && !img->whole_colors;
	img->whole_colors |= pixels;
	int status = prepare_planes(img, orientation);
	only_proof(planes_hold(img->height, img->width, (img->width + 15) & ~15);)
	const Reduced to = { .part = img->part, .w = w, .h = h };
	if (!status)
		status = webp_read_planes(img->src, p, &to, orientation, !jpeg ? FOR_WEBP : pixels ? FOR_PIXELS : FOR_JPEG, kernel_lobes(img->kernel), img->planes);
	if (pixels) {
		if (!status && !(status = new_frame(img)))
			vp8_colored_pixels(img->planes, planes_bytes(img) / 3, (img->width + 15) & ~15, img->width, img->height, img->frame);
		free(img->planes);
		img->planes = NULL;
		img->whole_colors = 0;
	}
	return status;
}

static int
read_webp(Image *img)
PROMISE(
	needs(object(img, sizeof(Image)) && img->frame == NULL && img->filter == NULL && img->planes == NULL)
	needs(img->target != WEBP_OUT || !img->whole_colors)
	needs(img->len <= 1 << 28 && object(img->src, img->len))
	needs(PROFILE(img->profile))
	writes(FINDS_SIDES(img), img->mixed, img->whole_colors, TURN_OF(img), img->again, img->profile, heap)
	gives(img->whole_colors == before(img->whole_colors))
	writes(pointer(img->frame), pointer(img->filter), pointer(img->planes))
	STILL_READ(img)
)
{
	WebpFile f;
	int status = webp_file(&f, img->src, img->len);
	if (status)
		return status;
	if (f.frames > 1)
		return 416;
	/* An animation with a single frame is a still picture. */
	WebpFrame only = { .place = { 0, 0, f.w, f.h }, .picture = f.still };
	if (f.frames && (status = webp_frame(&f, img->src, &only)))
		return status;
	const int whole = only.place.w == f.w && only.place.h == f.h;
	const int orientation = f.exif.at ? exif_orientation(img->src + f.exif.at, f.exif.size) : 1;
	if (f.profile.at && (status = save_profile(img, img->src + f.profile.at, f.profile.size)))
		return status;
	img->transpose = orientation >= 5;
	img->orientation = orientation;
	if (larger(f.w, f.h) > VP8L_MOST_SIDE)
		return 413;
	if ((status = dimensions_limit(img, f.w, f.h, MOST_STILL_PIXELS)))
		return status;
	const int w = img->width, h = img->height;
	/* At its full size, a picture gets to a JPEG file faster through pixels. */
	const int jpeg = (img->target == JPEG_OUT || img->target == BASELINE_OUT) && img->resized;
	if ((jpeg || (img->target == WEBP_OUT && !img->lossless)) && !img->careful && !(img->only_pixels && img->resized) && whole && !only.picture.lossless && !only.picture.translucent) {
		img->mixed = img->resized;
		return read_webp_planes(img, &only.picture, w, h, orientation, jpeg);
	}
	status = read_webp_pixels(img, &only, f.w, f.h, orientation, only.picture.translucent || !whole);
	if (status != NOT_OPAQUE)
		return status;
	/* A lossless picture says whether it has alpha, but that is only a hint. Start again. */
	resize_free(img->filter);
	free_frame(img);
	img->filter = NULL;
	img->width = w;
	img->height = h;
	return read_webp_pixels(img, &only, f.w, f.h, orientation, 1);
}

/* The bytes of its pixels, for both ways to say that in promises. Proof: products */
static inline uint32_t
bitmap_size(const Bitmap *b)
PROMISE(
	needs(object(b, sizeof(Bitmap)) && BITMAP(b))
	writes()
	gives(returned == sizeof(uint32_t) * (b->w * b->h) && returned == 4 * PRODUCT(b->w, b->h) && PRODUCT(b->w, b->h) <= 1 << 26)
)
{
	return sizeof(uint32_t) * (b->w * b->h);
}

static int
read_bmp(Image *img)
PROMISE(
	NEW_FILE(img)
	needs(UNPADDED(img))
	writes(READS_FILE(img), img->general, heap, bitmap_status)
	gives(returned ? ANY_BLOCK(img->frame) : FRAME(img))
	gives(ANY_BLOCK(img->scratch) && ANY_FILTER(img->filter))
	gives(returned == 0 || returned == bitmap_status || (returned == 413 && (heap_can_fail || img->len > MOST_FILE || RESULT_TOO_LARGE(img))))
)
{
	if (img->len > MOST_FILE)
		return 413;
	Bitmap b;
	int status = read_bitmap(&b, img->src, img->len);
	bitmap_says(status);
	if (!status)
		status = dimensions(img, b.w, b.h);
	if (status)
		return status;
	img->general = 1;
	if (!(img->scratch = malloc(planned(bitmap_size(&b), PLAN_PIXELS(b.w, b.h)))))
		return 413;
	status = read_bitmap_pixels(&b, img->src, img->len, (uint32_t *) img->scratch);
	bitmap_says(status);
	return status ? status : from_pixels(img, b.w, b.h, 1, b.fields[3].most > 0);
}

int
read_jpeg(Image *img)
{
	JpegReader *const reader = jpeg_reader_new();
	const int status = reader ? jpeg_reader_read(reader, img) : 413;
	jpeg_reader_free(reader);
	return status;
}

int
decode_still(Image *img)
{
	if (img->len >= 3 && !memcmp(img->src, "\377\330\377", 3))
		return read_jpeg(img);
	if (img->len >= 8 && !memcmp(img->src, "\x89PNG\r\n\x1a\n", 8))
		return read_png(img);
	if (img->len >= 12 && !memcmp(img->src, "RIFF", 4) &&
		!memcmp(img->src + 8, "WEBP", 4))
		return read_webp(img);
	if (img->len >= 2 && !memcmp(img->src, "BM", 2))
		return read_bmp(img);

	return 415;
}

unsigned
small_palette(const Image *img)
{
	const unsigned limit = img->type == '<' ? 255 : 64;
	exchanged(img->width, img->height);
	(void) picture_size(img->width, img->height);
	const unsigned n = palette_count(img->frame, img->width, img->height, img->width * 4, limit, 1);
	return n <= limit ? n : 0;
}

void
prepare_encoding(const Image *img, Settings *config)
{
	/* Small palettes usually beat high-quality VP8 in both size and CPU.
	 * Decide once per animation so colors cannot flicker between codecs.
	 * A blank intro tells us too little about the following frames. */
	if (config->lossless || !keeps_palettes(config) || img->type == 0xff || !img->frame)
		return;
	if (small_palette(img) > (unsigned) !!img->animated)
		config->lossless = 1;
}
