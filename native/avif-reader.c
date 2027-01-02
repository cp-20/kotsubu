/* The rows of a picture go from the decoder to the resizer, so a still one never has to
 * be in memory completely. */
#include "avif-reader.h"
#include <stdlib.h>
#include <string.h>
#include "avif-cell.h"
#include "avif-colors.h"
#include "avif-file.h"
#include "cut.h"
#include "avif-fit.h"
#include "geometry.h"

enum {
	/* Pictures whose sides are at most this long aren't reduced here. */
	CANVAS = 512,
	/* The pixels of an animation. Later frames can refer to eight of them. */
	MOST_MOVING = 4 << 20,
	/* Rows of pixels to pass on at a time */
	RING = 8,
	/* Bytes on both sides of a row of samples */
#ifdef HEIC
	SLACK = 2 * SAMPLES_BEHIND,
#else
	SLACK = SAMPLES_BEHIND,
#endif
	/* What color_row() can write behind a row, in bytes */
	PIXEL_SLACK = 32,
#ifdef HEIC
	/* A status: the next row of cells has to come first. */
	WAITS = 102,
	/* The pixels of several pictures on top of each other, which are in memory */
	MOST_PILE = MOST_PIXELS,
#endif
};

/* The rows of a plane that are still needed, from row `first` on */
typedef struct {
	uint8_t *memory;
	int first, rows, stride;
} PlaneRows;

/* Colors or alpha. All cells of a row are decoded at the same time. */
typedef struct {
	AvifPicture picture;
	/* For an animation: where its frames are, and the current one */
	const AvifTrack *track;
	AvifFrame frame;
	Cell *cells;
	/* Their data, if it isn't in one piece */
	uint8_t **copies;
	/* The current row of cells */
	int row;
	/* How many rows of pixels are ready */
	int ready;
	/* The cells of a row that somebody sees, and the first row with such cells */
	int from, to, first_row;
	/* What all cells have in common */
	Shown about;
	int planes, bytes;
	/* Is it decoded without the filters that smooth it? */
	int rough;
#ifdef HEIC
	/* 1 << less rows and columns become one before they get their colors. Then the windows have such rows, in all planes, of
	 * samples with 14 bits. */
	int less;
	/* The bytes of all cells so far. Many of them can have the same data. */
	uint64_t taken;
	/* Do other threads decode the cells? Then all of a row come at once. Are they there? */
	int joined, there;
	/* So much memory is fine for their rows, or any if this is 0. */
	uint32_t most;
#endif
	PlaneRows windows[3];
} Layer;

/* Only HEIC files have that. AVIF files could, but then their results would change. */
#ifdef HEIC
#define LESS(l) ((l)->less)
/* The most rows that are new at once */
#define NEW_ROWS(l) ((l)->joined ? (l)->picture.cell_h : MOST_NEW_ROWS)
#else
#define LESS(l) 0
#define NEW_ROWS(l) MOST_NEW_ROWS
#endif

typedef struct Reader {
	AvifFile file;
	Layer colors, alpha;
	int translucent, multiplied;
	/* The size of the result before it is turned */
	int out_w, out_h;
	/* If the result only has a part of the picture, AvifFile says where that is, and this is all that the file shows. Otherwise, it's empty. */
	Rect whole;
	Colors meaning, alpha_meaning;
	/* A row of samples with 14 bits, and of alpha */
	int16_t *samples[3];
	uint8_t *levels;
	/* Some rows of pixels */
	uint8_t *ring;
	size_t ring_stride;
	int kept;
#ifdef HEIC
	/* For a part of a pile: all pixels of that in RGBA, its size, and the place of this part in it */
	uint8_t *pile;
	int pile_w, pile_h, left, top;
	/* For the pile: the pixels of all of its parts so far */
	uint64_t parts;
#endif
	/* Makes the picture smaller, or is NULL */
	Filter *filter;
	/* Rows of the picture which are done, and of the part that is shown */
	int done, passed;
	/* The time of all frames so far, in the units of the file and in ms */
	uint64_t time, shown;
	/* Of the first frame that failed. There are no others after it. */
	int status;
	/* Is the next frame of an animation open already? */
	int opened;
} Reader;

/* ---- Cells ---- */

/* How many cells of a row show something: all of them, except in some HEIC files */
static int
columns(const AvifPicture *p)
{
	const int needed = (p->w + p->cell_w - 1) / p->cell_w;
	return needed < p->across ? needed : p->across;
}

/* The cells that the part of the picture needs, if it's only a part. Colors are mixed with those of the next row and column, and
 * choose_less() can move the part by less than four pixels. */
static void
choose_cells(const Reader *r, Layer *l)
{
	enum { AROUND = 4 };
	const AvifFile *const f = &r->file;
	const AvifPicture *const p = &l->picture;
	l->from = l->first_row = 0;
	l->to = columns(p);
	if (rect_empty(r->whole) || p->w != r->colors.picture.w || p->h != r->colors.picture.h)
		return;
	const int left = f->x - AROUND, right = f->x + f->w + AROUND, top = f->y - AROUND;
	while (l->to > 1 && (l->to - 1) * p->cell_w >= right)
		l->to--;
	while (l->from < l->to - 1 && (l->from + 1) * p->cell_w <= left)
		l->from++;
	while ((l->first_row + 1) * p->cell_h <= top)
		l->first_row++;
}

static void
close_cells(Layer *l)
{
	for (int i = 0; l->cells && l->copies && i < l->picture.across; i++) {
		cell_close(l->cells + i);
		free(l->copies[i]);
		l->copies[i] = NULL;
	}
}

static void
free_windows(Layer *l)
{
	for (int plane = 0; plane < 3; plane++)
		free(l->windows[plane].memory);
	memset(l->windows, 0, sizeof(l->windows));
}

static void
close_layer(Layer *l)
{
	close_cells(l);
	free(l->cells);
	free(l->copies);
	free_windows(l);
}

static int
same_kind(const Shown *a, const Shown *b)
{
	return a->bits == b->bits && a->planes == b->planes && a->half_w == b->half_w && a->half_h == b->half_h &&
		a->primaries == b->primaries && a->transfer == b->transfer && a->matrix == b->matrix && a->full_range == b->full_range;
}

/* Some layers of an item can be left out. Then this is the size of the rest, or 0 if the one to show doesn't exist. */
static uint32_t
layers_size(const AvifItem *item, uint32_t size)
{
	uint32_t end = 0;
	if (item->layer < 0 || !item->layer_sizes[0])
		return item->layer < 4 ? size : 0;
	for (int i = 0; i <= item->layer; i++) {
		if (i == 3 || !item->layer_sizes[i])
			return i == item->layer ? size : 0;
		if (item->layer_sizes[i] >= size - end)
			return 0;
		end += item->layer_sizes[i];
	}
	return end;
}

static int
open_cell(Layer *l, const AvifFile *f, int i)
{
	const AvifPicture *const p = &l->picture;
	const uint8_t *data;
	uint32_t size;
#ifndef HEIC
	if (l->track) {
		const int status = avif_frame(f, l->track, &l->frame);
		const Choice all = { 0, -1 };
		data = l->frame.data;
		size = l->frame.size;
		return status ? status : f->frames > 1 ? cell_frame(l->cells, data, size, all, p->cell_w, p->cell_h) :
			cell_open(l->cells, data, size, all, p->cell_w, p->cell_h, l->rough);
	}
#endif
	const AvifItem *const item = avif_cell(f, p, l->row * p->across + i);
	const int status = item ? avif_data(f, item, &data, &size, l->copies + i) : 422;
	if (status)
		return status;
#ifdef HEIC
	/* A small file could take a minute otherwise. */
	l->taken += size;
	if (l->taken > (1 << 20) + 4 * (uint64_t) f->size)
		return 413;
	const Choice choice = { item->config.data + item->config.at, item->config.end - item->config.at, i > l->from ? l->cells + l->from : NULL };
#else
	const Choice choice = { item->point, item->layer };
#endif
	return cell_open(l->cells + i, data, layers_size(item, size), choice, p->cell_w, p->cell_h, l->rough);
}

static int
open_cells(Layer *l, const AvifFile *f)
{
#ifdef HEIC
	/* One of them tells what the samples of all are like. */
	const int to = l->joined ? l->from + 1 : l->to;
#else
	const int to = l->to;
#endif
	for (int i = l->from; i < to; i++) {
		const int status = open_cell(l, f, i);
		if (status)
			return status;
		if (l->row == l->first_row && i == l->from)
			l->about = *l->cells[i].shown;
		else if (!same_kind(&l->about, l->cells[i].shown))
			return 422;
	}
	return 0;
}

static int
make_windows(Layer *l, int planes)
{
	const AvifPicture *const p = &l->picture;
	const Shown *const s = &l->about;
#ifndef HEIC
	/* Cells can't share a sample of a color. In HEIC files, the next cell has it. */
	if (p->item && p->item->cells && s->planes > 1 && ((s->half_w && (p->w | p->cell_w) & 1) || (s->half_h && (p->h | p->cell_h) & 1)))
		return 422;
#endif
	l->planes = planes < s->planes ? planes : s->planes;
	l->bytes = s->bits > 8 ? 2 : 1;
	for (int plane = 0; plane < l->planes; plane++) {
		PlaneRows *const w = l->windows + plane;
		w->first = l->ready >> (LESS(l) ? LESS(l) : plane ? s->half_h : 0);
		if (LESS(l)) {
			/* None of them has to stay until the next ones come. */
			w->stride = 2 * SLACK + 2 * (p->w >> LESS(l));
			w->rows = (NEW_ROWS(l) >> LESS(l)) + 1;
			continue;
		}
		w->stride = 2 * SLACK + l->bytes * (plane ? (p->w + s->half_w) >> s->half_w : p->w);
		/* The row above can still be necessary for colors. Rows move up less often if there is room for some more. */
		w->rows = ((4 + MOST_NEW_ROWS + NEW_ROWS(l)) >> (plane ? s->half_h : 0)) + 1;
	}
#ifdef HEIC
	uint64_t all = 0;
	for (int plane = 0; plane < l->planes; plane++)
		all += (uint64_t) l->windows[plane].rows * l->windows[plane].stride;
	if (l->most && all > l->most)
		return 415;
#endif
	for (int plane = 0; plane < l->planes; plane++) {
		PlaneRows *const w = l->windows + plane;
		w->memory = malloc((size_t) w->rows * w->stride);
		if (!w->memory)
			return 413;
	}
	return 0;
}

static int
open_layer(const Reader *r, Layer *l)
{
	const AvifPicture *const p = &l->picture;
	choose_cells(r, l);
	l->row = l->first_row;
	l->ready = l->row * p->cell_h;
	l->cells = calloc(p->across, sizeof(*l->cells));
	l->copies = calloc(p->across, sizeof(*l->copies));
	if (!l->cells || !l->copies)
		return 413;
	return open_cells(l, &r->file);
}

/* ---- Rows of samples ---- */

static uint8_t *
window_row(const Layer *l, int plane, int y)
{
	const PlaneRows *const w = l->windows + plane;
	return w->memory + (y - w->first) * w->stride + SLACK;
}

/* Rows before `first` are not needed any more. */
static void
make_room(Layer *l, int first)
{
	for (int plane = 0; plane < l->planes; plane++) {
		PlaneRows *const w = l->windows + plane;
		const int less = LESS(l) ? LESS(l) : plane ? l->about.half_h : 0, from = first >> less, end = w->first + w->rows;
		if ((l->ready + NEW_ROWS(l) + (1 << less) - 1) >> less <= end || from <= w->first)
			continue;
		memmove(w->memory, w->memory + (from - w->first) * w->stride, (size_t) (end - from) * w->stride);
		w->first = from;
	}
}

#ifdef HEIC
/* Put the averages of the new rows of a cell next to those of the others. */
static void
take_less(Layer *l, int i)
{
	const AvifPicture *const p = &l->picture;
	const Shown *const s = l->cells[i].shown;
	const int less = LESS(l), top = l->row * p->cell_h, left = i * p->cell_w, w = p->cell_w < p->w - left ? p->cell_w : p->w - left;
	for (int plane = 0; plane < l->planes; plane++)
		average_rows(s, plane, less, p->h - top, window_row(l, plane, (top + s->first) >> less) + 2 * (left >> less), l->windows[plane].stride, w);
}

/* The same for averages from another thread */
static void
take_averages(Layer *l, int i)
{
	const AvifPicture *const p = &l->picture;
	const Shown *const s = l->cells[i].shown;
	const int less = LESS(l), top = l->row * p->cell_h, left = i * p->cell_w, w = p->cell_w < p->w - left ? p->cell_w : p->w - left;
	for (int plane = 0; plane < l->planes; plane++)
		for (int y = 0; y < p->cell_h && top + y < p->h; y += 1 << less)
			memcpy(window_row(l, plane, (top + y) >> less) + 2 * (left >> less), s->rows[plane] + (y >> less) * s->stride[plane], 2 * (w >> less));
}

#endif

/* Copy the new rows of a cell next to those of the others. */
static void
take_rows(Layer *l, int i)
{
	const AvifPicture *const p = &l->picture;
	const Shown *const s = l->cells[i].shown;
	const int top = l->row * p->cell_h, bytes = l->bytes;
	for (int plane = 0; plane < l->planes; plane++) {
		const int half_w = plane ? s->half_w : 0, half_h = plane ? s->half_h : 0;
		const int all = (p->w + half_w) >> half_w, down = (p->h + half_h) >> half_h;
		const int left = i * p->cell_w >> half_w, wide = (p->cell_w + half_w) >> half_w, w = wide < all - left ? wide : all - left;
		const int from = (top + s->first) >> half_h, to = (top + s->end + half_h) >> half_h;
		for (int y = from; y < to && y < down; y++) {
			uint8_t *const row = window_row(l, plane, y);
			memcpy(row + left * bytes, s->rows[plane] + (y - from) * s->stride[plane], w * bytes);
			/* spread_samples() needs the last samples twice. */
			if (!left)
				memcpy(row - bytes, row, bytes);
			if (left + w == all)
				memcpy(row + all * bytes, row + (all - 1) * bytes, bytes);
		}
	}
}

/* Decode more rows of the cells that are behind the others. Those before `first`
 * are not needed any more. */
static int
next_rows(Layer *l, const AvifFile *f, int first)
{
	const AvifPicture *const p = &l->picture;
#ifdef HEIC
	if (l->joined) {
		if (!l->there) {
			make_room(l, first);
			return WAITS;
		}
		l->there = 0;
		l->ready = ++l->row * p->cell_h;
		if (l->ready > p->h)
			l->ready = p->h;
		return 0;
	}
#endif
	if (l->ready == (l->row + 1) * p->cell_h) {
		close_cells(l);
		l->row++;
		const int status = open_cells(l, f);
		if (status)
			return status;
	}
	make_room(l, first);
	const int top = l->row * p->cell_h;
	int ready = p->h;
	for (int i = l->from; i < l->to; i++) {
		const Shown *const s = l->cells[i].shown;
		if (top + s->end == l->ready) {
			const int status = cell_next(l->cells + i);
			if (status)
				return status;
#ifdef HEIC
			if (l->less)
				take_less(l, i);
			else
#endif
				take_rows(l, i);
		}
		if (top + s->end < ready)
			ready = top + s->end;
	}
	l->ready = ready;
	return 0;
}

/* A grid with alpha can have another size than the colors. Then all of it has to be there before the first row. */
static int
fit_alpha(Layer *l, const AvifFile *f, int w, int h)
{
	AvifPicture *const p = &l->picture;
	const int bytes = l->bytes, row = p->w * bytes, stride = w * bytes + 2 * SLACK;
	uint8_t *const all = malloc((size_t) p->h * row), *const fit = malloc((size_t) h * stride);
	int status = all && fit ? 0 : 413;
	for (int y = 0; !status && y < p->h;) {
		status = next_rows(l, f, y);
		for (; !status && y < l->ready; y++)
			memcpy(all + y * row, window_row(l, 0, y), row);
	}
	if (!status && !fit_samples(all, row, p->w, p->h, fit + SLACK, stride, w, h, bytes))
		status = 413;
	free(all);
	close_cells(l);
	free_windows(l);
	l->windows[0] = (PlaneRows) { .memory = fit, .rows = h, .stride = stride };
	l->ready = h;
	p->w = w;
	p->h = h;
	return status;
}

/* ---- Pixels ---- */

static void
make_row(const Reader *r, int y, uint8_t *out)
{
	const Layer *const l = &r->colors;
	const Shown *const s = &l->about;
	const int w = l->picture.w >> LESS(l), down = (l->picture.h + s->half_h) >> s->half_h;
	if (LESS(l)) {
		const int16_t *const u = (const int16_t *) window_row(l, l->planes > 1 ? 1 : 0, y), *const v = (const int16_t *) window_row(l, l->planes > 1 ? 2 : 0, y);
		color_row(&r->meaning, (const int16_t *) window_row(l, 0, y), u, v, out, w);
		return;
	}
	widen_samples(window_row(l, 0, y), s->bits, r->samples[0], w);
	for (int plane = 1; plane < l->planes; plane++) {
		if (!s->half_w) {
			widen_samples(window_row(l, plane, y), s->bits, r->samples[plane], w);
			continue;
		}
#ifdef HEIC
		if (!s->half_h) {
			spread_pairs(window_row(l, plane, y), s->bits, r->samples[plane], w);
			continue;
		}
#endif
		const int near = y >> s->half_h, other = s->half_h ? near + (y & 1 ? 1 : -1) : near;
		const int far = other < 0 ? 0 : other < down ? other : down - 1;
		spread_samples(window_row(l, plane, near), window_row(l, plane, far), s->bits, r->samples[plane], w);
	}
	const int16_t *const u = r->samples[l->planes > 1 ? 1 : 0], *const v = r->samples[l->planes > 1 ? 2 : 0];
	if (r->translucent) {
		widen_samples(window_row(&r->alpha, 0, y), r->alpha.about.bits, r->samples[2] + w + SLACK, w);
		alpha_row(&r->alpha_meaning, r->samples[2] + w + SLACK, r->levels, w);
	}
	if (r->multiplied)
		divided_row(&r->meaning, r->samples[0], u, v, &r->alpha_meaning, r->samples[2] + w + SLACK, out, w);
	else
		color_row(&r->meaning, r->samples[0], u, v, out, w);
	if (r->translucent)
		add_alpha(r->levels, out, w);
}

#ifdef HEIC
/* Put a row of a picture on top of those below it. Only few files have that. */
static void
lay_row(const Reader *r, const uint8_t *row, int y)
{
	const int way = r->file.orientation, w = r->file.w, h = r->file.h;
	for (int x = 0; x < w; x++, row += 4) {
		/* As in EXIF data: mirrored, upside down, and then on its side */
		const int from_left = way == 2 || way == 3 || way == 7 || way == 8 ? w - 1 - x : x;
		const int from_top = way == 3 || way == 4 || way == 6 || way == 7 ? h - 1 - y : y;
		const int to_x = r->left + (way < 5 ? from_left : from_top), to_y = r->top + (way < 5 ? from_top : from_left);
		if (to_x < 0 || to_x >= r->pile_w || to_y < 0 || to_y >= r->pile_h)
			continue;
		uint8_t *const to = r->pile + 4 * (to_y * r->pile_w + to_x);
		for (int i = 0; i < 3; i++)
			to[i] = (row[i] * row[3] + to[i] * (255 - row[3])) / 255;
	}
}
#endif

/* Give the rows in the ring to the resizer. */
static void
pass_rows(Reader *r, uint8_t *pixels)
{
	const uint8_t *const rows = r->ring + 4 * (r->file.x >> LESS(&r->colors));
#ifdef HEIC
	if (r->pile) {
		for (int i = 0; i < r->kept; i++)
			lay_row(r, rows + i * r->ring_stride, r->passed + i);
		r->passed += r->kept;
		r->kept = 0;
		return;
	}
#endif
	if (r->filter) {
		resize_rows(r->filter, rows, r->ring_stride, r->kept, pixels);
	} else {
		const size_t row = 4 * r->file.w;
		for (int i = 0; i < r->kept; i++)
			memcpy(pixels + (r->passed + i) * row, rows + i * r->ring_stride, row);
	}
	r->passed += r->kept;
	r->kept = 0;
}

static void
make_rows(Reader *r, uint8_t *pixels, int end)
{
	for (; r->done < end; r->done++) {
		/* Rows above and below the part that is shown */
		if (r->done < r->file.y >> LESS(&r->colors) || r->done >= (r->file.y + r->file.h) >> LESS(&r->colors))
			continue;
		make_row(r, r->done, r->ring + r->kept++ * r->ring_stride);
		if (r->kept == RING)
			pass_rows(r, pixels);
	}
	if (r->kept)
		pass_rows(r, pixels);
}

/* ---- The whole picture ---- */

/* Smaller sizes are chosen here for large pictures. */
static void
choose_size(Reader *r, AvifStill *still)
{
	AvifFile *const f = &r->file;
	const int turned = f->orientation >= 5;
	still->source_w = turned ? f->h : f->w;
	still->source_h = turned ? f->w : f->h;
	/* The file can have a part, too. From here on, there is only the smaller one. */
	if (still->place_x) {
		const Rect all = { f->x, f->y, f->w, f->h };
		const Rect part = part_of_picture(f->w, f->h, turned ? still->bound_h : still->bound_w, turned ? still->bound_w : still->bound_h, still->place_x, still->place_y, f->orientation);
		f->x += part.x;
		f->y += part.y;
		f->w = part.w;
		f->h = part.h;
		if (part.w < all.w || part.h < all.h)
			r->whole = all;
	}
	r->out_w = f->w;
	r->out_h = f->h;
	if (f->w > CANVAS || f->h > CANVAS) {
		/* The picture is turned after it became smaller. */
		const int x = bounded(f->w, turned ? still->bound_h : still->bound_w), y = bounded(f->h, turned ? still->bound_w : still->bound_h);
		r->out_w = still->place_x ? x : fit_width(f->w, f->h, x, y);
		r->out_h = still->place_x ? y : fit_height(f->w, f->h, x, y);
	}
	/* In half of the size, nobody sees what the filters of the decoder do. */
	r->colors.rough = r->alpha.rough = 2 * r->out_w <= f->w && 2 * r->out_h <= f->h;
}

#ifdef HEIC
/* Parts begin and end at a multiple of `step` then, which is at most half a pixel of the result away. Returns 0 if that isn't possible. */
static int
move_part(int *at, int *size, int step, int from, int to)
{
	const int near = (*at + step / 2) & -step;
	/* The nearest length, or else the next shorter one */
	for (int n = (*size + step / 2) & -step; n > 0 && n > *size - step; n -= step) {
		const int start = near + n > to ? near - step : near;
		if (start < from)
			continue;
		*at = start;
		*size = n;
		return 1;
	}
	return 0;
}

/* The average of a few pixels is enough for what becomes much smaller than that, and the rest of the work then only needs
 * these. Alpha would have to decide how much each pixel counts. */
static void
choose_less(Reader *r)
{
	AvifFile *const f = &r->file;
	const Rect all = r->whole;
	/* A side from which something is cut off can move. */
	const int cut_x = f->w < all.w, cut_y = f->h < all.h;
	const AvifPicture *const p = &r->colors.picture;
	/* A row of averages is made for 8 of them at a time. More than the own ones could belong to the next cell. */
	const int sides = (cut_x ? 0 : f->x | f->w) | (cut_y ? 0 : f->y | f->h) | (p->across > 1 ? p->cell_w >> 3 | !!(p->cell_w & 7) : 0) | (p->cell_h < p->h ? p->cell_h : 0);
	int less = 0;
	while (!r->translucent && !r->pile && less < 2 && !(sides & ((2 << less) - 1))) {
		/* The resizer can take longer rows, but needs less memory for averages of them. */
		const int more = less + (f->w >> less > MOST_SAMPLES || f->h >> less > MOST_SAMPLES ? 1 : 2);
		if (r->out_w << more > f->w || r->out_h << more > f->h)
			break;
		less++;
	}
	Rect part = { f->x, f->y, f->w, f->h };
	if ((cut_x && !move_part(&part.x, &part.w, 1 << less, all.x, all.x + all.w)) || (cut_y && !move_part(&part.y, &part.h, 1 << less, all.y, all.y + all.h)))
		return;
	f->x = part.x;
	f->y = part.y;
	f->w = part.w;
	f->h = part.h;
	r->colors.less = less;
}
#endif

static int
open_layers(Reader *r)
{
	const AvifFile *const f = &r->file;
	const AvifPicture *const p = &r->colors.picture;
	if (f->frames) {
		r->colors.track = &f->track;
		r->alpha.track = &f->alpha_track;
	}
	int status = open_layer(r, &r->colors);
	if (status)
		return status;
	status = avif_alpha(f, p, &r->alpha.picture);
	if (!status) {
		r->translucent = 1;
		r->multiplied = f->frames ? f->track.multiplied_by == f->alpha_track.id :
			p->item->alpha && p->item->multiplied_by == f->items[p->item->alpha - 1].id;
		status = open_layer(r, &r->alpha);
		if (!status)
			status = make_windows(&r->alpha, 1);
		if (!status && (r->alpha.picture.w != p->w || r->alpha.picture.h != p->h))
			status = fit_alpha(&r->alpha, f, p->w, p->h);
	} else if (status == 404) {
		status = 0;
	}
	if (status)
		return status;
#ifdef HEIC
	choose_less(r);
#endif
	/* Nobody needs the rows above these. */
	r->done = r->colors.ready;
	if (r->translucent && r->alpha.ready < r->done)
		r->done = r->alpha.ready;
	r->done >>= LESS(&r->colors);
	return make_windows(&r->colors, 3);
}

/* What the numbers mean */
static int
find_meaning(Reader *r)
{
#ifdef HEIC
	/* The numbers of alpha go from 0 to the largest one, whatever the data says. */
	r->alpha.about.full_range = 1;
#endif
	const AvifFile *const f = &r->file;
	const Shown *const s = &r->colors.about, *const alpha = &r->alpha.about;
	const int known = f->colors_known;
	return colors_new(&r->meaning, s->bits, known ? f->primaries : s->primaries, known ? f->matrix : s->matrix,
			known ? f->full_range : s->full_range, s->planes, s->half_w) &&
		(!r->translucent || colors_new(&r->alpha_meaning, alpha->bits, 2, 2, alpha->full_range, 1, 0)) ? 0 : 422;
}

/* The same for whoever shows the pixels. The numbers of the AV1 data count if the file has none. */
static void
tell_meaning(AvifMeaning *m, const AvifFile *f, const Shown *s)
{
	const Cursor *const p = &f->profile;
	const int primaries = f->colors_known ? f->primaries : s->primaries, transfer = f->colors_known ? f->transfer : s->transfer;
	m->numbers[0] = primaries;
	m->numbers[1] = transfer;
	/* Numbers of more than 8 bits have no meaning. */
	const int known = primaries < 256 && transfer < 256;
	m->data = p->data ? p->data + p->at : m->numbers;
	m->size = p->data ? p->end - p->at : known ? 2 : 0;
}

static int
make_filter(Reader *r, enum Kernel kernel)
{
	const AvifFile *const f = &r->file;
	if (r->out_w == f->w && r->out_h == f->h && f->orientation == 1)
		return 1;
	resize_free(r->filter);
	r->filter = resize_new(f->w >> LESS(&r->colors), f->h >> LESS(&r->colors), r->out_w, r->out_h, f->orientation, r->translucent, 0, 0, kernel);
	return r->filter && resize_repeats(r->filter);
}

/* Memory for rows of pixels */
static int
make_ring(Reader *r)
{
	const int w = r->colors.picture.w >> LESS(&r->colors);
	/* The last one also has a row of alpha. */
	for (int i = 0; i < 3; i++)
		if (!(r->samples[i] = calloc((i == 2 ? 2 : 1) * (w + SLACK), sizeof(int16_t))))
			return 413;
	r->ring_stride = 4 * w + PIXEL_SLACK;
	r->ring = malloc(RING * r->ring_stride);
	r->levels = malloc(w + SLACK);
	return r->ring && r->levels ? 0 : 413;
}

static int
start_still(Reader *r, AvifStill *still)
{
	const AvifFile *const f = &r->file;
	const int turned = f->orientation >= 5, out_w = r->out_w, out_h = r->out_h;
	if (out_w * out_h > MOST_RESULT || !make_filter(r, r->colors.about.drawing ? KERNEL_AREA : still->kernel))
		return 413;
	still->width = turned ? out_h : out_w;
	still->height = turned ? out_w : out_h;
	still->pixels = malloc((size_t) 4 * out_w * out_h);
	return still->pixels ? 0 : 413;
}

static int
read_rows(Reader *r, uint8_t *pixels)
{
	const Layer *const l = &r->colors;
	const int h = l->picture.h, less = LESS(&r->colors), last = rect_empty(r->whole) ? h : r->file.y + r->file.h;
	while (less && r->done < last >> less) {
		if (l->ready < (r->done + 1) << less) {
			const int status = next_rows(&r->colors, &r->file, r->done << less);
			if (status)
				return status;
		}
		make_rows(r, pixels, l->ready >> less);
	}
	while (!less && r->done < last) {
		/* Colors of an odd row are between two samples. */
		const int first = r->done > 2 ? (r->done - 2) & -2 : 0;
		int status = 0;
		if (l->ready <= r->done + 1 && l->ready < h)
			status = next_rows(&r->colors, &r->file, first);
		if (!status && r->translucent && r->alpha.ready <= r->done + 1 && r->alpha.ready < h)
			status = next_rows(&r->alpha, &r->file, first);
		if (status)
			return status;
		int end = l->ready < h ? l->ready - 1 : h;
		if (r->translucent && r->alpha.ready < end)
			end = r->alpha.ready;
		make_rows(r, pixels, end < last ? end : last);
	}
	return 0;
}

static void
close_reader(Reader *r)
{
	close_layer(&r->colors);
	close_layer(&r->alpha);
	avif_close(&r->file);
	resize_free(r->filter);
	for (int i = 0; i < 3; i++)
		free(r->samples[i]);
	free(r->levels);
	free(r->ring);
}

static int
readable(int w, int h)
{
#ifdef HEIC
	/* As many pixels as in a JPEG file, because cameras make these, too */
	return acceptable_large(w, h, MOST_LARGE_JPEG_PIXELS);
#else
	return acceptable_large(w, h, MOST_STILL_PIXELS);
#endif
}

/* The boxes of the file, of which `here` bytes are there, and the size of the picture */
static int
open_file(Reader *r, const uint8_t *data, uint32_t here, uint32_t size)
{
	int status = avif_open(&r->file, data, here);
#ifdef HEIC
	if (here < size && !r->file.described)
		return NOT_HERE;
	r->file.size = size;
#else
	(void) size;
#endif
	if (!status)
		status = avif_colors(&r->file, &r->colors.picture);
	const AvifPicture *const p = &r->colors.picture;
	return status ? status : readable(p->w, p->h) ? 0 : 413;
}

#ifdef HEIC
/* ---- Pictures on top of each other ---- */

/* One of them, on top of those below it */
static int
read_part(Reader *pile, uint8_t *pixels, uint32_t i)
{
	Reader r = { .pile = pixels, .pile_w = pile->colors.picture.w, .pile_h = pile->colors.picture.h };
	AvifPicture *const p = &r.colors.picture;
	int status = avif_part(&pile->file, &pile->colors.picture, i, &r.file, &r.left, &r.top);
	if (!status)
		status = avif_colors(&r.file, p);
	/* Parts can be larger than the picture, but not all of them. */
	if (!status && (!readable(p->w, p->h) || (pile->parts += p->w * p->h) > 4 * MOST_PILE))
		status = 413;
	r.colors.taken = pile->colors.taken;
	if (!status)
		status = open_layers(&r);
	if (!status)
		status = find_meaning(&r);
	if (!status)
		status = make_ring(&r);
	if (!status)
		status = read_rows(&r, NULL);
	pile->colors.taken = r.colors.taken;
	/* These belong to the whole file. */
	r.file.items = NULL;
	r.file.properties = NULL;
	close_reader(&r);
	return status;
}

static int
read_pile(Reader *r, AvifStill *still)
{
	enum { ROWS = 8, MOST_PARTS = 64 };
	const AvifFile *const f = &r->file;
	const AvifPicture *const p = &r->colors.picture;
	uint8_t color[3];
	int status = avif_behind(f, p, color);
	if (!status && (p->w * p->h > MOST_PILE || p->item->cell_count > MOST_PARTS))
		status = 413;
	if (!status)
		status = start_still(r, still);
	uint8_t *const pixels = status ? NULL : malloc((size_t) 4 * p->w * p->h + PIXEL_SLACK);
	if (!status && !pixels)
		status = 413;
	for (int i = 0; !status && i < p->w * p->h; i++) {
		memcpy(pixels + 4 * i, color, 3);
		pixels[4 * i + 3] = 255;
	}
	for (uint32_t i = 0; !status && i < p->item->cell_count; i++)
		status = read_part(r, pixels, i);
	const size_t stride = 4 * p->w;
	for (int y = 0; !status && y < f->h; y += ROWS) {
		const int rows = f->h - y < ROWS ? f->h - y : ROWS;
		const uint8_t *const from = pixels + (f->y + y) * stride + 4 * f->x;
		if (r->filter)
			resize_rows(r->filter, from, stride, rows, still->pixels);
		else
			for (int i = 0; i < rows; i++)
				memcpy(still->pixels + (size_t) 4 * f->w * (y + i), from + i * stride, 4 * f->w);
	}
	free(pixels);
	return status;
}
#endif

/* All of a picture that isn't one of those, from its cells */
static int
read_cells(Reader *r, AvifStill *still)
{
	int status = open_layers(r);
	if (!status)
		status = find_meaning(r);
	if (!status)
		status = start_still(r, still);
	if (!status)
		status = make_ring(r);
	return status ? status : read_rows(r, still->pixels);
}

int
read_avif(AvifStill *still, const uint8_t *data, uint32_t size)
{
	Reader r = { 0 };
	still->pixels = NULL;
	int status = open_file(&r, data, size, size);
	const int moves = !status && r.file.frames > 1, first = still->first;
	still->first = moves;
	if (moves && !first)
		status = 409;
	else if (moves)
		r.file.frames = 1;
	if (!status) {
		choose_size(&r, still);
#ifdef HEIC
		if (avif_is_pile(&r.colors.picture))
			status = read_pile(&r, still);
		else
#endif
			status = read_cells(&r, still);
		if (moves && status && status != 413)
			status = 409;
	}
	if (!status)
		tell_meaning(&still->colors, &r.file, &r.colors.about);
	close_reader(&r);
	if (status) {
		free(still->pixels);
		still->pixels = NULL;
	}
	return status;
}

#ifdef HEIC
/* ---- Cells from other threads ---- */

/* The rows of cells that the result needs end before this one. */
static int
last_row(const Reader *r)
{
	const AvifPicture *const p = &r->colors.picture;
	/* Colors can be between two rows. */
	const int end = rect_empty(r->whole) ? p->h : r->file.y + r->file.h + 1, rows = (end + p->cell_h - 1) / p->cell_h;
	return rows < p->down ? rows : p->down;
}

int
join_open(JoinedStill *s, const uint8_t *data, uint32_t here, uint32_t size)
{
	Reader *const r = s->reader = calloc(1, sizeof(Reader));
	if (!r)
		return 413;
	Layer *const l = &r->colors;
	const AvifPicture *const p = &l->picture;
	int status = open_file(r, data, here, size);
	if (status)
		return status;
	if (avif_is_pile(p) || (int64_t) p->cell_w * p->cell_h > MOST_CELL)
		return 415;
	choose_size(r, &s->still);
	l->joined = 1;
	l->most = s->most;
	status = open_layers(r);
	close_cells(l);
	l->taken = 0;
	if (!status && r->translucent)
		status = 415;
	if (!status)
		status = find_meaning(r);
	if (!status)
		status = start_still(r, &s->still);
	if (!status)
		status = make_ring(r);
	if (!status)
		tell_meaning(&s->still.colors, &r->file, &l->about);
	s->from = l->from;
	s->to = l->to;
	s->row = l->row;
	s->end = last_row(r);
	s->cell_w = p->cell_w;
	s->cell_h = p->cell_h;
	s->rough = l->rough;
	s->less = l->less;
	return status;
}

int
join_cell(JoinedStill *s, int row, int i)
{
	Reader *const r = s->reader;
	Layer *const l = &r->colors;
	const AvifItem *const item = avif_cell(&r->file, &l->picture, row * l->picture.across + i);
	free(s->copy);
	s->copy = NULL;
	s->size = 0;
	const int status = item ? avif_data(&r->file, item, &s->data, &s->size, &s->copy) : 422;
	if (status && !(status == NOT_HERE && s->size))
		return status;
	l->taken += s->size;
	s->size = layers_size(item, s->size);
	s->sets = item->config.data + item->config.at;
	s->sets_size = item->config.end - item->config.at;
	return join_fits(s, r->file.size) ? 0 : 413;
}

int
join_fits(const JoinedStill *s, uint32_t size)
{
	return s->reader->colors.taken <= (1 << 20) + 4 * (uint64_t) size;
}

int
join_take(JoinedStill *s, int i, WholeCell *c, uint32_t size)
{
	Layer *const l = &s->reader->colors;
	if (size < sizeof(*c) || !same_kind(&l->about, &c->shown) || find_planes(c, l->picture.cell_w, l->picture.cell_h, l->less) > size)
		return 422;
	l->cells[i].shown = &c->shown;
	if (l->less)
		take_averages(l, i);
	else
		take_rows(l, i);
	l->cells[i].shown = NULL;
	return 0;
}

int
join_rows(JoinedStill *s, int there)
{
	s->reader->colors.there = there;
	return read_rows(s->reader, s->still.pixels);
}

void
join_close(JoinedStill *s)
{
	if (s->reader)
		close_reader(s->reader);
	free(s->reader);
	free(s->copy);
	free(s->still.pixels);
	*s = (JoinedStill) { 0 };
}
#endif

#ifndef HEIC
/* ---- Animations ---- */

int
open_avif_movie(AvifMovie *m, const uint8_t *data, uint32_t size, uint32_t most)
{
	*m = (AvifMovie) { 0 };
	Reader *const r = m->reader = calloc(1, sizeof(Reader));
	if (!r)
		return 413;
	const int status = open_file(r, data, size, size);
	if (status)
		return status;
	const AvifFile *const f = &r->file;
	const AvifPicture *const p = &r->colors.picture;
	const uint32_t frames = f->frames < most ? f->frames : most;
	if (p->w * p->h > MOST_MOVING || frames > MOST_PICTURE_PIXELS / (uint32_t) (p->w * p->h))
		return 413;
	r->out_w = f->w;
	r->out_h = f->h;
	m->width = f->orientation >= 5 ? f->h : f->w;
	m->height = f->orientation >= 5 ? f->w : f->h;
	m->frames = frames;
	m->loops = f->loops;
	m->pixels = malloc((size_t) 4 * f->w * f->h);
	if (!m->pixels || make_ring(r))
		return 413;
	/* If only the AV1 data says what the colors mean, that is in the first frame. */
	if (!f->colors_known && !f->profile.data) {
		r->status = open_layers(r);
		r->opened = 1;
	}
	tell_meaning(&m->colors, f, &r->colors.about);
	return 0;
}

/* The next frame of a track. Few animations change what their samples mean. */
static int
open_frame(Layer *l, const AvifFile *f, int planes)
{
	const Shown before = l->about;
	const int status = open_cells(l, f);
	l->ready = 0;
	for (int plane = 0; plane < 3; plane++)
		l->windows[plane].first = 0;
	if (status || same_kind(&before, &l->about))
		return status;
	free_windows(l);
	return make_windows(l, planes);
}

static void
take_time(AvifMovie *m)
{
	/* The end of the frame, and then the nearest ms. Errors would add up if this rounded the time of each frame. */
	Reader *const r = m->reader;
	const uint64_t second = r->file.track.second;
	r->time += r->colors.frame.duration;
	const uint64_t end = second ? (r->time * 1000 + second / 2) / second : 0, ms = end - r->shown;
	/* WebP can't show a frame for more than four hours. */
	m->ms = ms < 0xffffff ? ms : 0xffffff;
	r->shown = end;
}

int
next_avif_frame(AvifMovie *m)
{
	Reader *const r = m->reader;
	int status = r->status;
	if (status)
		return status;
	if (r->opened) {
		r->opened = 0;
	} else if (!r->colors.cells) {
		status = open_layers(r);
	} else {
		status = open_frame(&r->colors, &r->file, 3);
		if (!status && r->translucent)
			status = open_frame(&r->alpha, &r->file, 1);
	}
	if (!status)
		status = find_meaning(r);
	if (!status && !make_filter(r, KERNEL_AREA))
		status = 413;
	r->done = r->passed = 0;
	if (!status)
		status = read_rows(r, m->pixels);
	take_time(m);
	return r->status = status;
}

void
close_avif_movie(AvifMovie *m)
{
	if (m->reader)
		close_reader(m->reader);
	free(m->reader);
	free(m->pixels);
	*m = (AvifMovie) { 0 };
}
#endif
