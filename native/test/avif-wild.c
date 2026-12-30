/* For avif-reader.c: can the pixels of a damaged file differ from those of another decoder? It can have coefficients that no
 * encoder may write, see av1-decoder.c. Or its frames have another size than the file says, and everybody has another
 * way to change that. */
#include "../av1/movie.h"
#include "../avif-cell.h"
#include "../avif-file.h"
#include <stdlib.h>

int is_wild(const uint8_t *data, size_t size);

static int
is_wild_sum(const Decoder *d)
{
	return d->largest_sum >= 1 << (limit(d->sequence->bits + 6, 16, 18) - 1);
}

static int
is_wild_track(const AvifFile *f, const AvifTrack *t)
{
	Movie *m;
	AvifFrame frame = { 0 };
	if (!t->id || movie_open(&m))
		return 0;
	int wild = 0;
	for (uint32_t i = 0; !wild && i < f->frames && !avif_frame(f, t, &frame) && !movie_next(m, frame.data, frame.size); i++) {
		const Shown *const s = movie_shown(m);
		wild |= is_wild_sum(&m->now) || (s && (s->w != f->track.w || s->h != f->track.h));
	}
	movie_close(m);
	return wild;
}

static int
is_wild_picture(const AvifFile *f, const AvifPicture *p)
{
	int wild = 0;
	for (int i = 0; !wild && i < p->across * p->down; i++) {
		const uint8_t *data;
		uint8_t *copy = NULL;
		uint32_t size;
		Cell c = { 0 };
		const AvifItem *const item = avif_cell(f, p, i);
		if (item && !avif_data(f, item, &data, &size, &copy) && !cell_open(&c, data, size, (Choice) { item->point, item->layer }, p->cell_w, p->cell_h, 0))
			while (c.shown->end < c.shown->h && !cell_next(&c))
				;
		/* A layer behind the one that is shown can have an error. */
		const Decoder *const d = c.still ? c.still : c.movie ? &c.movie->now : NULL;
		wild = c.shown == &c.fit || (d && d->sequence->w && is_wild_sum(d));
		cell_close(&c);
		free(copy);
	}
	return wild;
}

int
is_wild(const uint8_t *data, size_t size)
{
	AvifFile f;
	AvifPicture colors, alpha;
	const int wild = !avif_open(&f, data, size) && !avif_colors(&f, &colors) && (f.frames ? is_wild_track(&f, &f.track) || is_wild_track(&f, &f.alpha_track) :
		is_wild_picture(&f, &colors) || (!avif_alpha(&f, &colors, &alpha) && is_wild_picture(&f, &alpha)));
	avif_close(&f);
	return wild;
}
