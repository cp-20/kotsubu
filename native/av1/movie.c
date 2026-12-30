/* Decodes one frame after the other, and keeps those that later ones refer to */
#include <stdlib.h>
#include <string.h>
#include "later.h"
#include "movie.h"

/* Vectors read up to 16 pixels behind the end of a row. */
enum { BEHIND_ROWS = 32 };

static void
let_go(Picture *p)
{
	if (!p || --p->users)
		return;
	for (int i = 0; i < 3; i++)
		free(p->rows_of[i]);
	free(p->traces);
	free(p->segments);
	free(p);
}

static void
replace(Picture **to, Picture *p)
{
	if (p)
		p->users++;
	let_go(*to);
	*to = p;
}

static Picture *
new_picture(const Decoder *d)
{
	const Sequence *const q = d->sequence;
	const Frame *const f = d->frame;
	Picture *const p = calloc(1, sizeof(Picture));
	if (!p)
		return 0;
	p->users = 1;
	p->w = f->w;
	p->h = f->h;
	p->columns = f->columns;
	p->rows = f->rows;
	int fine = 1;
	for (int plane = 0; plane < q->planes; plane++) {
		const int w = (f->w + (plane ? q->half_w : 0)) >> (plane ? q->half_w : 0), h = (f->h + (plane ? q->half_h : 0)) >> (plane ? q->half_h : 0);
		p->stride[plane] = (w * (q->bits > 8 ? 2 : 1) + BEHIND_ROWS + 15) & -16;
		p->rows_of[plane] = malloc(h * p->stride[plane]);
		fine = p->rows_of[plane] && fine;
	}
	p->traces = calloc((f->columns >> 1) * (f->rows >> 1), sizeof(Trace));
	p->segments = calloc(f->columns * f->rows, 1);
	if (fine && p->traces && p->segments)
		return p;
	let_go(p);
	return 0;
}

/* The frames that the current one refers to */
static void
find_references(Movie *m)
{
	Decoder *const d = &m->now;
	const Frame *const f = d->frame;
	for (int i = 1; i < 8 && !f->intra; i++) {
		const Picture *const p = d->references[i] = m->slots[f->slots[i - 1]];
		d->scales[i][0] = ((p->w << 14) + f->coded_w / 2) / f->coded_w;
		d->scales[i][1] = ((p->h << 14) + f->h / 2) / f->h;
		int shear[4];
		d->can_warp[i] = f->motion_type[i] > MOVED && !is_scaled(d, i) && find_shear(f->carried.motion[i], shear);
	}
}

/* Segments that stay the same as in another frame */
static void
find_segments(Movie *m)
{
	Decoder *const d = &m->now;
	const Frame *const f = d->frame;
	const Picture *const old = f->primary >= 0 ? m->slots[f->primary] : 0;
	d->segments = d->now->segments;
	d->old_segments = old && f->segments && old->columns == f->columns && old->rows == f->rows ? old->segments : 0;
	if (f->segments && !f->segment_map && d->old_segments)
		memcpy(d->segments, d->old_segments, f->columns * f->rows);
}

static void
keep_rows(const Decoder *d)
{
	const Sequence *const q = d->sequence;
	for (int plane = 0; plane < q->planes; plane++) {
		const int half_w = plane ? q->half_w : 0, half_h = plane ? q->half_h : 0, stride = d->now->stride[plane];
		const int first = d->shown.first >> half_h, end = (d->shown.end + half_h) >> half_h, w = ((d->shown.w + half_w) >> half_w) * (q->bits > 8 ? 2 : 1);
		for (int y = first; y < end; y++)
			memcpy(d->now->rows_of[plane] + y * stride, d->shown.rows[plane] + (y - first) * d->shown.stride[plane], w);
	}
}

/* The header has the film grain. */
static void
show(Movie *m, Picture *p)
{
	if (m->layer >= 0 && (m->shown || m->now.stream.space_layer != m->layer))
		return;
	replace(&m->shown, p);
	m->grain = m->now.header.grain;
}

/* All tiles are there. */
static int
decode_frame(Movie *m)
{
	Decoder *const d = &m->now;
	const Frame *const f = d->frame;
	/* Film grain is only for what is shown. */
	const Grain grain = d->header.grain;
	d->header.grain.on = 0;
	use_headers(d, 0);
	d->now = new_picture(d);
	if (!d->now)
		return 413;
	find_references(m);
	find_segments(m);
	if (f->primary >= 0)
		d->room->odds = m->slots[f->primary]->odds;
	else
		start_odds(f, &d->room->odds);
	d->now->odds = d->room->odds;
	d->odds = &d->room->odds;
	if (f->motion_field && !(d->flows = calloc((f->columns >> 1) * (f->rows >> 1), sizeof(Flow))))
		return 413;
	if (!allocate(d))
		return 413;
	if (f->motion_field)
		find_flows(d);
	d->top = d->next = d->tile_row = 0;
	do {
		const int status = decoder_next(d);
		if (status)
			return status;
		keep_rows(d);
	} while (d->shown.end < f->h);
	d->now->shown = d->shown;
	d->header.grain = grain;
	keep_frame(&d->stream, f);
	for (int i = 0; i < SLOTS; i++)
		if (f->refresh >> i & 1)
			replace(m->slots + i, d->now);
	if (f->shown)
		show(m, d->now);
	return 0;
}

/* Everything that belongs to one frame. Headers and slots stay. */
static void
clear_frame(Decoder *d)
{
	Decoder old = { .stream = d->stream, .header = d->header, .room = d->room, .data = d->data, .largest_sum = d->largest_sum };
	free_arrays(d);
	free(d->flows);
	let_go(d->now);
	*d = old;
	d->sequence = &d->stream.sequence;
	d->frame = &d->header;
}

static void
show_again(Movie *m)
{
	const Frame *const f = m->now.frame;
	Picture *const p = m->slots[f->existing];
	show(m, p);
	keep_frame(&m->now.stream, f);
	for (int i = 0; i < SLOTS; i++)
		if (f->refresh >> i & 1)
			replace(m->slots + i, p);
}

/* A header, and the tiles after it in the same unit */
static int
read_header(Movie *m, const Unit *u, int *next)
{
	Decoder *const d = &m->now;
	uint32_t end;
	d->stream.time_layer = u->time_layer;
	d->stream.space_layer = u->space_layer;
	const int status = read_frame_header(&d->header, &d->stream, u->data, u->size, &end);
	if (status)
		return status;
	*next = 0;
	if (d->header.existing >= 0) {
		if (u->type != FRAME_HEADER || !is_end(u->data, u->size, end))
			return 422;
		show_again(m);
		return 0;
	}
	d->parts = calloc(d->header.tile_columns * d->header.tile_rows, sizeof(Part));
	if (!d->parts)
		return 413;
	if (u->type == FRAME_HEADER)
		return is_end(u->data, u->size, end) ? 0 : 422;
	/* The rest of the last byte is 0. */
	const uint32_t from = (end + 7) >> 3;
	if (end & 7 && u->data[end >> 3] & 0xff >> (end & 7))
		return 422;
	return read_tiles(d, u->data + from, u->size - from, 0, next);
}

/* Another sequence makes all frames before it useless. */
static int
read_new_sequence(Decoder *d, const Unit *u)
{
	Sequence q;
	const int status = read_sequence(&q, u->data, u->size);
	if (status || !memcmp(&q, &d->stream.sequence, sizeof(q)))
		return status;
	for (int i = 0; i < SLOTS; i++)
		d->stream.slots[i].valid = 0;
	d->stream.sequence = q;
	return 0;
}

/* Decode all units of the data. */
static int
read_units(Movie *m, const uint8_t *data, uint32_t size)
{
	Decoder *const d = &m->now;
	int started = 0, next = 0, status = 0;
	for (uint32_t at = 0; at < size && !status;) {
		/* Zeros after a frame are no units. */
		if (!started && m->shown && !data[at]) {
			at++;
			continue;
		}
		Unit u;
		at = next_unit(data, size, at, &u);
		if (!at)
			return 422;
		if (u.type == SEQUENCE) {
			status = started ? 422 : read_new_sequence(d, &u);
		} else if (u.type == FRAME || (u.type == FRAME_HEADER && !started)) {
			if (started || !d->stream.sequence.w)
				return 422;
			if (!is_chosen(d->sequence, &u, m->point))
				continue;
			status = read_header(m, &u, &next);
			started = d->header.existing < 0;
		} else if (u.type == TILES || u.type == HEADER_AGAIN) {
			if (!is_chosen(d->sequence, &u, m->point))
				continue;
			status = !started ? 422 : u.type == TILES ? read_tiles(d, u.data, u.size, 1, &next) : 0;
		} else if (u.type == TILE_LIST) {
			return 415;
		}
		if (!status && started && next == d->header.tile_columns * d->header.tile_rows) {
			status = decode_frame(m);
			started = 0;
			if (!status)
				clear_frame(d);
		}
	}
	return status ? status : started ? 422 : 0;
}

int
movie_next(Movie *m, const uint8_t *data, uint32_t size)
{
	Decoder *const d = &m->now;
	if (!size || size > INT32_MAX / 8)
		return size ? 413 : 422;
	/* What is left of a frame that failed, or film grain */
	clear_frame(d);
	replace(&m->shown, 0);
	d->data = data;
	const int status = read_units(m, data, size);
	if (!m->shown)
		return status;
	d->shown = m->shown->shown;
	d->shown.first = d->shown.end = 0;
	return status;
}

const Shown *
movie_shown(const Movie *m)
{
	return m->shown ? &m->now.shown : 0;
}

void
movie_choose(Movie *m, int point, int layer)
{
	m->point = point;
	m->layer = layer;
}

int
movie_open(Movie **out)
{
	Movie *const m = calloc(1, sizeof(Movie));
	if (!m)
		return 413;
	m->layer = -1;
	m->now.sequence = &m->now.stream.sequence;
	m->now.frame = &m->now.header;
	m->now.room = malloc(sizeof(struct Room));
	if (!m->now.room) {
		free(m);
		return 413;
	}
	*out = m;
	return 0;
}

void
movie_close(Movie *m)
{
	clear_frame(&m->now);
	for (int i = 0; i < SLOTS; i++)
		let_go(m->slots[i]);
	let_go(m->shown);
	free(m->now.room);
	free(m);
}

/* Memory for film grain. Returns 0 if there isn't enough. */
static int
start_noise(Decoder *d)
{
	d->noise = calloc(1, sizeof(Noise));
	d->noise_row = calloc(d->header.w + 34, 2 * sizeof(int16_t));
	int fine = d->noise && d->noise_row;
	for (int plane = 0; plane < d->shown.planes; plane++)
		fine = (d->noisy[plane] = calloc(MOST_NEW_ROWS, d->shown.stride[plane])) && fine;
	if (fine)
		prepare_noise(d->noise, &d->header.grain, d->sequence);
	return fine;
}

int
movie_rows(Movie *m)
{
	Decoder *const d = &m->now;
	const Picture *const p = m->shown;
	d->shown.first = d->shown.end;
	d->shown.end = smaller(d->shown.first + 128, p->h);
	for (int plane = 0; plane < d->shown.planes; plane++) {
		d->shown.stride[plane] = p->stride[plane];
		d->shown.rows[plane] = p->rows_of[plane] + (d->shown.first >> (plane ? d->shown.half_h : 0)) * p->stride[plane];
	}
	if (m->grain.on) {
		d->header.grain = m->grain;
		d->header.w = p->w;
		if (!d->noise && !start_noise(d))
			return 413;
		add_noise(d);
	}
	return 0;
}
