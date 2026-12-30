/* The rows of a picture go from the decoder to the resizer, so it never has to
 * be in memory completely. */
#include "avif-reader.h"
#include <stdlib.h>
#include <string.h>
#include "av1/decoder.h"
#include "avif-colors.h"
#include "avif-file.h"
#include "geometry.h"

enum {
	/* Pictures whose sides are at most this long aren't reduced here. */
	CANVAS = 512,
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
	Decoder **cells;
	/* Their data, if it isn't in one piece */
	uint8_t **copies;
	/* The current row of cells */
	int row;
	/* How many rows of pixels are ready */
	int ready;
	/* What all cells have in common */
	Shown about;
	int planes, bytes;
	/* Is it decoded without the filters that smooth it? */
	int rough;
	PlaneRows windows[3];
} Layer;

typedef struct {
	AvifFile file;
	Layer colors, alpha;
	int translucent, multiplied;
	/* The size of the result before it is turned */
	int out_w, out_h;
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
} Reader;

/* ---- Cells ---- */

static void
close_cells(Layer *l)
{
	for (int i = 0; l->cells && l->copies && i < l->picture.across; i++) {
		if (l->cells[i])
			decoder_close(l->cells[i]);
		free(l->copies[i]);
		l->cells[i] = NULL;
		l->copies[i] = NULL;
	}
}

static void
close_layer(Layer *l)
{
	close_cells(l);
	free(l->cells);
	free(l->copies);
	for (int plane = 0; plane < 3; plane++)
		free(l->windows[plane].memory);
}

static int
same_kind(const Shown *a, const Shown *b)
{
	return a->bits == b->bits && a->planes == b->planes && a->half_w == b->half_w && a->half_h == b->half_h &&
		a->primaries == b->primaries && a->transfer == b->transfer && a->matrix == b->matrix && a->full_range == b->full_range;
}

static int
open_cells(Layer *l, const AvifFile *f)
{
	const AvifPicture *const p = &l->picture;
	for (int i = 0; i < p->across; i++) {
		const uint8_t *data;
		uint32_t size;
		int status = avif_cell(f, p, l->row * p->across + i, &data, &size, l->copies + i);
		if (!status)
			status = decoder_open(l->cells + i, data, size, l->rough);
		if (status)
			return status;
		const Shown *const s = decoder_shown(l->cells[i]);
		/* libavif scales the picture to the size that the file gives. */
		if (s->w != p->cell_w || s->h != p->cell_h)
			return 415;
		if (!l->row && !i)
			l->about = *s;
		else if (!same_kind(&l->about, s))
			return 422;
	}
	return 0;
}

/* `kept` is how many rows are needed at the same time, apart from new ones. */
static int
open_layer(Layer *l, const AvifFile *f, int planes, int kept)
{
	const AvifPicture *const p = &l->picture;
	l->cells = calloc(p->across, sizeof(*l->cells));
	l->copies = calloc(p->across, sizeof(*l->copies));
	if (!l->cells || !l->copies)
		return 413;
	const int status = open_cells(l, f);
	if (status)
		return status;
	const Shown *const s = &l->about;
	/* Cells can't share a sample of a color. */
	if (p->item->cells && s->planes > 1 && ((s->half_w && (p->w | p->cell_w) & 1) || (s->half_h && (p->h | p->cell_h) & 1)))
		return 422;
	l->planes = planes < s->planes ? planes : s->planes;
	l->bytes = s->bits > 8 ? 2 : 1;
	for (int plane = 0; plane < l->planes; plane++) {
		PlaneRows *const w = l->windows + plane;
		w->stride = 2 * SLACK + l->bytes * (plane ? (p->w + s->half_w) >> s->half_w : p->w);
		/* Rows move up less often if there is room for some more. */
		w->rows = ((kept + 2 * MOST_NEW_ROWS) >> (plane ? s->half_h : 0)) + 1;
		w->memory = malloc((size_t) w->rows * w->stride);
		if (!w->memory)
			return 413;
	}
	return 0;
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
		const int half_h = plane ? l->about.half_h : 0, from = first >> half_h, end = w->first + w->rows;
		if ((l->ready + MOST_NEW_ROWS + half_h) >> half_h <= end || from <= w->first)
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
	const Shown *const s = decoder_shown(l->cells[i]);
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
	for (int i = 0; i < p->across; i++) {
		const Shown *const s = decoder_shown(l->cells[i]);
		if (top + s->end == l->ready) {
			const int status = decoder_next(l->cells[i]);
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
choose_size(Reader *r, const AvifStill *still)
{
	const AvifFile *const f = &r->file;
	r->out_w = f->w;
	r->out_h = f->h;
	if (f->w > CANVAS || f->h > CANVAS) {
		/* The picture is turned after it became smaller. */
		const int turned = f->orientation >= 5;
		const int x = bounded(f->w, turned ? still->bound_h : still->bound_w), y = bounded(f->h, turned ? still->bound_w : still->bound_h);
		r->out_w = fit_width(f->w, f->h, x, y);
		r->out_h = fit_height(f->w, f->h, x, y);
	}
	/* In half of the size, nobody sees what the filters of the decoder do. */
	r->colors.rough = r->alpha.rough = 2 * r->out_w <= f->w && 2 * r->out_h <= f->h;
}

static int
open_layers(Reader *r, const AvifStill *still)
{
	const AvifFile *const f = &r->file;
	int status = avif_colors(f, &r->colors.picture);
	if (status)
		return status;
	const AvifPicture *const p = &r->colors.picture;
	if (p->w > 8192 || p->h > 8192 || p->w * p->h > MOST_PIXELS)
		return 413;
	choose_size(r, still);
	/* The row above can still be necessary for colors. */
	if ((status = open_layer(&r->colors, f, 3, 4)))
		return status;
	status = avif_alpha(f, p, &r->alpha.picture);
	if (status)
		return status == 404 ? 0 : status;
	r->translucent = 1;
	r->multiplied = !p->item->alpha ? 0 : p->item->multiplied_by == f->items[p->item->alpha - 1].id;
	return open_layer(&r->alpha, f, 1, 4);
}

/* What the numbers mean, and memory for rows of pixels */
static int
start(Reader *r, AvifStill *still)
{
	AvifFile *const f = &r->file;
	const Shown *const s = &r->colors.about;
	if (!f->colors_known) {
		f->primaries = s->primaries;
		f->matrix = s->matrix;
		f->full_range = s->full_range;
	}
	if (!colors_new(&r->meaning, s->bits, f->primaries, f->matrix, f->full_range, s->planes, s->half_w))
		return 422;
	if (r->translucent && !colors_new(&r->alpha_meaning, r->alpha.about.bits, 2, 2, r->alpha.about.full_range, 1, 0))
		return 422;
	const int w = r->colors.picture.w, turned = f->orientation >= 5;
	const int out_w = r->out_w, out_h = r->out_h;
	if (out_w * out_h > MOST_RESULT)
		return 413;
	if (out_w != f->w || out_h != f->h || f->orientation != 1) {
		r->filter = resize_new(f->w, f->h, out_w, out_h, f->orientation, r->translucent, 0, 0, s->drawing ? KERNEL_AREA : still->kernel);
		if (!r->filter || !resize_repeats(r->filter))
			return 413;
	}
	still->source_w = turned ? f->h : f->w;
	still->source_h = turned ? f->w : f->h;
	still->width = turned ? out_h : out_w;
	still->height = turned ? out_w : out_h;
	still->pixels = malloc((size_t) 4 * out_w * out_h);
	if (!still->pixels)
		return 413;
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
read_rows(Reader *r, uint8_t *pixels)
{
	const Layer *const l = &r->colors;
	const int h = l->picture.h;
	while (r->done < h) {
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
		make_rows(r, pixels, end);
	}
	return 0;
}

int
read_avif(AvifStill *still, const uint8_t *data, uint32_t size)
{
	Reader r = { 0 };
	still->pixels = NULL;
	int status = avif_open(&r.file, data, size);
	if (!status)
		status = open_layers(&r, still);
	if (!status)
		status = start(&r, still);
	if (!status)
		status = read_rows(&r, still->pixels);
	close_layer(&r.colors);
	close_layer(&r.alpha);
	avif_close(&r.file);
	resize_free(r.filter);
	for (int i = 0; i < 3; i++)
		free(r.samples[i]);
	free(r.levels);
	free(r.ring);
	if (status) {
		free(still->pixels);
		still->pixels = NULL;
	}
	return status;
}
