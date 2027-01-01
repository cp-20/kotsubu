/* The same as avif-cell.c for HEIC files: a picture of them, or a cell of one. */
#include "avif-cell.h"
#include "hevc/decoder.h"
#include <stdlib.h>
#include <string.h>

enum {
	/* Bytes on both sides of a row */
	SLACK = 32,
	/* The last rows, which wait for the filters of those below them, and for three others: a multiple of 4 is shown */
	KEPT = HEVC_LATE + 4,
};

static void
take_planes(Cell *c, const HevcInfo *i)
{
	Shown *const s = &c->about;
	*s = (Shown) {
		.w = i->w - i->hidden[0] - i->hidden[1], .h = i->h - i->hidden[2] - i->hidden[3], .bits = i->bits[0],
		.planes = i->chroma ? 3 : 1, .half_w = i->chroma == 1 || i->chroma == 2, .half_h = i->chroma == 1,
		.primaries = i->colors[0], .transfer = i->colors[1], .matrix = i->colors[2], .full_range = i->full_range
	};
	c->left = i->hidden[0];
	c->top = i->hidden[2];
	c->bottom = i->h - i->hidden[3];
	c->end = c->top;
}

int
cell_open(Cell *c, const uint8_t *data, uint32_t size, Choice choice, int w, int h, int rough)
{
	const HevcSource source = { .sets = choice.sets, .sets_size = choice.sets_size, .data = data, .size = size };
	HevcInfo info;
	*c = (Cell) { 0 };
	const int status = hevc_open(&c->decoder, &info, &source, rough, choice.like ? choice.like->decoder : NULL);
	if (status)
		return status;
	if ((info.chroma && info.bits[0] != info.bits[1]) || (info.bits[0] & 1) || info.bits[0] > 12)
		return 415;
	take_planes(c, &info);
	if (c->about.w != w || c->about.h != h)
		return 422;
	const int whole = (info.w + 15) & ~15, bytes = info.bits[0] > 8 ? 2 : 1;
	c->step = info.side;
	for (int i = 0; i < c->about.planes; i++) {
		const int half_w = i && c->about.half_w, half_h = i && c->about.half_h;
		c->about.stride[i] = (whole >> half_w) * bytes + 2 * SLACK;
		c->memory[i] = calloc((KEPT + c->step) >> half_h, c->about.stride[i]);
		if (!c->memory[i])
			return 413;
	}
	c->shown = &c->about;
	return 0;
}

int
cell_next(Cell *c)
{
	Shown *const s = &c->about;
	void *to[3] = { 0 };
	int strides[3] = { 0 };
	const int bytes = s->bits > 8 ? 2 : 1;
	for (int i = 0; i < s->planes; i++) {
		const int half_h = i && s->half_h, kept = KEPT >> half_h;
		if (c->at)
			memcpy(c->memory[i], c->memory[i] + (c->step >> half_h) * s->stride[i], kept * s->stride[i]);
		to[i] = c->memory[i] + kept * s->stride[i] + SLACK;
		strides[i] = s->stride[i] / bytes;
	}
	hevc_rows(c->decoder, to, strides);
	const int from = c->end, ready = c->at + c->step - HEVC_LATE - c->top;
	c->end = c->at + c->step >= c->bottom ? c->bottom : ready > 0 ? c->top + (ready & ~3) : c->top;
	s->first = from - c->top;
	s->end = c->end - c->top;
	for (int i = 0; i < s->planes; i++) {
		const int half_w = i && s->half_w, half_h = i && s->half_h;
		s->rows[i] = (uint8_t *) to[i] + ((from - c->at) >> half_h) * s->stride[i] + (c->left >> half_w) * bytes;
	}
	c->at += c->step;
	return 0;
}

void
cell_close(Cell *c)
{
	hevc_free(c->decoder);
	for (int i = 0; i < 3; i++)
		free(c->memory[i]);
	*c = (Cell) { 0 };
}
