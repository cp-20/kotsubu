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
	SLACK = SAMPLES_BEHIND,
	/* What color_row() can write behind a row, in bytes */
	PIXEL_SLACK = 32,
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
	PlaneRows windows[3];
} Layer;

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

/* How many cells of a row show something: usually all of them */
static int
columns(const AvifPicture *p)
{
	const int needed = (p->w + p->cell_w - 1) / p->cell_w;
	return needed < p->across ? needed : p->across;
}

/* The cells that the part of the picture needs, if it's only a part. Colors are mixed with those of the next row and column. */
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
	if (l->track) {
		const int status = avif_frame(f, l->track, &l->frame);
		const Choice all = { 0, -1 };
		data = l->frame.data;
		size = l->frame.size;
		return status ? status : f->frames > 1 ? cell_frame(l->cells, data, size, all, p->cell_w, p->cell_h) :
			cell_open(l->cells, data, size, all, p->cell_w, p->cell_h, l->rough);
	}
	const AvifItem *const item = avif_cell(f, p, l->row * p->across + i);
	const int status = item ? avif_data(f, item, &data, &size, l->copies + i) : 422;
	if (status)
		return status;
	const Choice choice = { item->point, item->layer };
	return cell_open(l->cells + i, data, layers_size(item, size), choice, p->cell_w, p->cell_h, l->rough);
}

static int
open_cells(Layer *l, const AvifFile *f)
{
	const int to = l->to;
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
	/* Cells can't share a sample of a color. */
	if (p->item && p->item->cells && s->planes > 1 && ((s->half_w && (p->w | p->cell_w) & 1) || (s->half_h && (p->h | p->cell_h) & 1)))
		return 422;
	l->planes = planes < s->planes ? planes : s->planes;
	l->bytes = s->bits > 8 ? 2 : 1;
	for (int plane = 0; plane < l->planes; plane++) {
		PlaneRows *const w = l->windows + plane;
		w->first = l->ready >> (plane ? s->half_h : 0);
		w->stride = 2 * SLACK + l->bytes * (plane ? (p->w + s->half_w) >> s->half_w : p->w);
		/* The row above can still be necessary for colors. Rows move up less often if there is room for some more. */
		w->rows = ((4 + 2 * MOST_NEW_ROWS) >> (plane ? s->half_h : 0)) + 1;
	}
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
		const int less = plane ? l->about.half_h : 0, from = first >> less, end = w->first + w->rows;
		if ((l->ready + MOST_NEW_ROWS + (1 << less) - 1) >> less <= end || from <= w->first)
			continue;
		memmove(w->memory, w->memory + (from - w->first) * w->stride, (size_t) (end - from) * w->stride);
		w->first = from;
	}
}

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
	const int w = l->picture.w, down = (l->picture.h + s->half_h) >> s->half_h;
	widen_samples(window_row(l, 0, y), s->bits, r->samples[0], w);
	for (int plane = 1; plane < l->planes; plane++) {
		if (!s->half_w) {
			widen_samples(window_row(l, plane, y), s->bits, r->samples[plane], w);
			continue;
		}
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

/* Give the rows in the ring to the resizer. */
static void
pass_rows(Reader *r, uint8_t *pixels)
{
	const uint8_t *const rows = r->ring + 4 * r->file.x;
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
		if (r->done < r->file.y || r->done >= r->file.y + r->file.h)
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
	/* Nobody needs the rows above these. */
	r->done = r->colors.ready;
	if (r->translucent && r->alpha.ready < r->done)
		r->done = r->alpha.ready;
	return make_windows(&r->colors, 3);
}

/* What the numbers mean */
static int
find_meaning(Reader *r)
{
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
	r->filter = resize_new(f->w, f->h, r->out_w, r->out_h, f->orientation, r->translucent, 0, 0, kernel);
	return r->filter && resize_repeats(r->filter);
}

/* Memory for rows of pixels */
static int
make_ring(Reader *r)
{
	const int w = r->colors.picture.w;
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
	const int h = l->picture.h, last = rect_empty(r->whole) ? h : r->file.y + r->file.h;
	while (r->done < last) {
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
	return acceptable_large(w, h, MOST_STILL_PIXELS);
}

/* The boxes of the file, and the size of the picture */
static int
open_file(Reader *r, const uint8_t *data, uint32_t size)
{
	int status = avif_open(&r->file, data, size);
	if (!status)
		status = avif_colors(&r->file, &r->colors.picture);
	const AvifPicture *const p = &r->colors.picture;
	return status ? status : readable(p->w, p->h) ? 0 : 413;
}

/* All of a picture, from its cells */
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
	int status = open_file(&r, data, size);
	const int moves = !status && r.file.frames > 1, first = still->first;
	still->first = moves;
	if (moves && !first)
		status = 409;
	else if (moves)
		r.file.frames = 1;
	if (!status) {
		choose_size(&r, still);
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

/* ---- Animations ---- */

int
open_avif_movie(AvifMovie *m, const uint8_t *data, uint32_t size, uint32_t most)
{
	*m = (AvifMovie) { 0 };
	Reader *const r = m->reader = calloc(1, sizeof(Reader));
	if (!r)
		return 413;
	const int status = open_file(r, data, size);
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
