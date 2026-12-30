#include "avif-cell.h"
#include "avif-fit.h"
#include <stdlib.h>
#include <string.h>

static void
free_planes(Cell *c)
{
	for (int i = 0; i < 3; i++) {
		free(c->planes[i]);
		c->planes[i] = NULL;
	}
}

void
cell_close(Cell *c)
{
	if (c->still)
		decoder_close(c->still);
	if (c->movie)
		movie_close(c->movie);
	free_planes(c);
	*c = (Cell) { 0 };
}

static int
half(int n, int is_half)
{
	return (n + is_half) >> is_half;
}

/* All rows of a frame, as they are shown, in planes without gaps */
static int
collect(Cell *c, uint8_t **planes)
{
	const Shown *const s = movie_shown(c->movie);
	const int bytes = s->bits > 8 ? 2 : 1;
	for (int i = 0; i < s->planes; i++)
		if (!(planes[i] = malloc(bytes * half(s->w, i && s->half_w) * half(s->h, i && s->half_h))))
			return 413;
	while (s->end < s->h) {
		const int status = movie_rows(c->movie);
		if (status)
			return status;
		for (int i = 0; i < s->planes; i++) {
			const int down = i && s->half_h, row = bytes * half(s->w, i && s->half_w), first = s->first >> down;
			for (int y = first; y < half(s->end, down); y++)
				memcpy(planes[i] + y * row, s->rows[i] + (y - first) * s->stride[i], row);
		}
	}
	return 0;
}

static int
make_fit(Cell *c, uint8_t **planes, int w, int h)
{
	const Shown *const s = movie_shown(c->movie);
	const int bytes = s->bits > 8 ? 2 : 1;
	c->fit = *s;
	c->fit.w = w;
	c->fit.h = h;
	c->fit.first = c->fit.end = 0;
	for (int i = 0; i < s->planes; i++) {
		const int half_w = i && s->half_w, half_h = i && s->half_h, stride = c->fit.stride[i] = bytes * half(w, half_w);
		c->planes[i] = malloc(stride * half(h, half_h));
		if (!c->planes[i] || !fit_samples(planes[i], bytes * half(s->w, half_w), half(s->w, half_w), half(s->h, half_h),
			c->planes[i], stride, half(w, half_w), half(h, half_h), bytes))
			return 413;
	}
	c->shown = &c->fit;
	return 0;
}

int
cell_frame(Cell *c, const uint8_t *data, uint32_t size, Choice choice, int w, int h)
{
	int status = 0;
	free_planes(c);
	if (!c->movie && !(status = movie_open(&c->movie)))
		movie_choose(c->movie, choice.point, choice.layer);
	if (!status)
		status = movie_next(c->movie, data, size);
	if (status)
		return status;
	const Shown *const s = c->shown = movie_shown(c->movie);
	if (!s)
		return 422;
	if (s->w == w && s->h == h)
		return 0;
	uint8_t *planes[3] = { 0 };
	status = collect(c, planes);
	if (!status)
		status = make_fit(c, planes, w, h);
	for (int i = 0; i < 3; i++)
		free(planes[i]);
	return status;
}

int
cell_open(Cell *c, const uint8_t *data, uint32_t size, Choice choice, int w, int h, int rough)
{
	if (!choice.point && choice.layer < 0) {
		const int status = decoder_open(&c->still, data, size, rough);
		if (status && status != 415)
			return status;
		if (!status) {
			c->shown = decoder_shown(c->still);
			if (c->shown->w == w && c->shown->h == h)
				return 0;
			decoder_close(c->still);
			c->still = NULL;
		}
	}
	return cell_frame(c, data, size, choice, w, h);
}

int
cell_next(Cell *c)
{
	if (c->still)
		return decoder_next(c->still);
	if (c->shown != &c->fit)
		return movie_rows(c->movie);
	Shown *const s = &c->fit;
	s->first = s->end;
	s->end = s->first + 128 < s->h ? s->first + 128 : s->h;
	for (int i = 0; i < s->planes; i++)
		s->rows[i] = c->planes[i] + (s->first >> (i && s->half_h)) * s->stride[i];
	return 0;
}
