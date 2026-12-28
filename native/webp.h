/* WebP files from BGRA pixels. vp8/encoder.c writes the lossy
 * pictures, vp8l-any.c the lossless ones. */
#pragma once
#include "codec.h"
#include "marks.h"
#include "rect.h"
#include "vp8/encoder.h"

/* An animation. The Image of each call has the size of the first one. It becomes a PNG file if
 * that is its target. */
typedef struct Movie Movie;

/* Only webp.c sees the size and the content of a movie. */
#ifdef CBMC
extern const size_t movie_bytes;
#endif
#define MOVIE(m) object(m, movie_bytes)
/* In promises: planes of this size, whose rows are so many bytes apart */
#define PLANE_ROWS(h) (((h) - 1) >> 1)
#define CANVAS_PLANES(p, w, h) (object(p, sizeof(Vp8Planes)) && (p)->stride % 16 == 0 && (p)->stride >= (w) && (p)->stride <= 1 << 13 && \
	object((p)->y, PRODUCT((h) - 1, (p)->stride) + (w)) && object((p)->u, PRODUCT(PLANE_ROWS(h), (p)->stride / 2) + (((w) + 1) >> 1)) && \
	object((p)->v, PRODUCT(PLANE_ROWS(h), (p)->stride / 2) + (((w) + 1) >> 1)))
/* In promises: the marks of a canvas, see marks.h, and the word behind them */
#define CANVAS_MARKS(marks, w, h) (PRODUCT(h, MARK_WORDS(w)) <= 1 << 23 && object(marks, 2 * PRODUCT(h, MARK_WORDS(w)) + 2))

Movie *movie_new(const Image *img, const Settings *config)
PROMISE(
	needs(object(img, sizeof(Image)) && SIDES(img) && object(config, sizeof(Settings)))
	writes(heap)
	gives(returned == NULL ? heap_can_fail : MOVIE(returned))
);
void movie_free(Movie *m)
PROMISE(
	needs(m == NULL || MOVIE(m))
	writes(m != NULL: whole(m); heap)
	frees(m)
);

/* Call this before the canvas in img->frame changes. A careful attempt then has a copy of
 * the last one only until the end of movie_add(). Otherwise, one that stays is made without
 * this. Returns 0 if memory runs out. */
int movie_remember(Movie *m, const Image *img)
PROMISE(
	needs(MOVIE(m) && object(img, sizeof(Image)) && FRAME(img))
	writes(whole(m), heap)
);
/* Does movie_add() only compare the next canvas with what is on the screen? Then it can be anywhere, and nobody needs the last one. Its
 * transparent pixels have to be zero, as always. */
int movie_compares(const Movie *m)
PROMISE(needs(MOVIE(m)) writes());
/* Add the canvas in img->frame. A lossy frame can need the colors around
 * the changed rectangle. marks tells which of its pixels changed, see
 * marks.h, or is NULL. A word follows the last one. If the pixels come from a
 * lossy frame and still have their size, squares is its place on the canvas,
 * and otherwise empty. */
int movie_add(Movie *m, const Image *img, unsigned duration, Rect changed, const uint16_t *marks, Rect squares)
PROMISE(
	needs(MOVIE(m) && object(img, sizeof(Image)) && FRAME(img) && IN_CANVAS(changed, img->width, img->height))
	needs(IN_CANVAS(squares, img->width, img->height))
	needs(marks == NULL || CANVAS_MARKS(marks, img->width, img->height))
	writes(whole(m), heap)
);
/* The same for a canvas of planes, all of whose frames are opaque. The movie has
 * to be lossy, and not a careful attempt. Only the first frame can have come as
 * pixels, and then movie_losses() is between them. */
int movie_add_planes(Movie *m, const Image *img, unsigned duration, Rect changed, const Vp8Planes *canvas, const uint16_t *marks)
PROMISE(
	needs(MOVIE(m) && object(img, sizeof(Image)) && SIDES(img) && img->frame == NULL && IN_CANVAS(changed, img->width, img->height))
	needs(CANVAS_PLANES(canvas, img->width, img->height))
	needs(CANVAS_MARKS(marks, img->width, img->height))
	writes(whole(m), heap)
);
/* Write the frames that wait. losses tells whether the first one has losses, and the later ones would be about as small if they had
 * them, too. */
int movie_losses(Movie *m, int *losses)
PROMISE(
	needs(MOVIE(m) && object(losses, sizeof(int)))
	writes(whole(m), *losses, heap)
);
/* What the last frame leaves on the screen, or NULL if that is always its picture, or if this one has another size. Small changes that
 * nobody sees can stay out of a frame. It belongs to the movie, and is only right until the next call. */
const uint32_t *movie_screen(Movie *m, const Image *img)
PROMISE(
	needs(MOVIE(m) && object(img, sizeof(Image)) && SIDES(img))
	writes(whole(m))
	gives(returned == NULL || object(returned, 4 * PRODUCT(img->height, img->width)))
);
/* Zero loops are for ever. */
int movie_finish(Movie *m, unsigned loops, Output *out)
PROMISE(
	needs(MOVIE(m) && object(out, sizeof(Output)))
	writes(whole(m), *out, heap)
);
