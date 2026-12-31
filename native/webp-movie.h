/* The interface of webp.h, also read after the definition of Movie in the writer's proofs. */
#pragma once

#ifndef WEBP_MOVIE_PRIVATE
#define BETWEEN_MOVIE
#define DISCARD_MOVIE
#define REMEMBER_MOVIE
#define FLUSH_MOVIE
#define MOVIE_CANVAS
#define CHANGE_CANVAS
#define FINISH_MOVIE
#define BORROW_SCREEN object(returned, 4 * PRODUCT(img->height, img->width))
#endif

Movie *movie_new(const Image *img, const Settings *config)
PROMISE(
	needs(object(img, sizeof(Image)) && SIDES(img) && object(config, sizeof(Settings)))
	writes(heap)
	gives(returned == NULL ? heap_can_fail : MOVIE(returned))
);
void movie_free(Movie *m)
PROMISE(
	needs(m == NULL || MOVIE(m))
	BETWEEN_MOVIE DISCARD_MOVIE
	writes(m != NULL: whole(m); heap)
	frees(m)
);

/* Call this before the canvas in img->frame changes. A careful attempt then has a copy of
 * the last one only until the end of movie_add(). Otherwise, one that stays is made without
 * this. Returns 0 if memory runs out. */
int movie_remember(Movie *m, const Image *img)
PROMISE(
	needs(MOVIE(m) && object(img, sizeof(Image)) && FRAME(img))
	BETWEEN_MOVIE REMEMBER_MOVIE
	writes(whole(m), heap)
	gives(MOVIE_CHECKED(m))
);
/* Does movie_add() only compare the next canvas with what is on the screen? Then it can be anywhere, and nobody needs the last one. Its
 * transparent pixels have to be zero, as always. */
int movie_compares(const Movie *m)
PROMISE(needs(MOVIE(m)) writes() gives(returned == 0 || returned == 1));
/* The step of the waves of brightness for the quality until now. Changes that are too small for it can stay out of the next canvas. */
int movie_step(const Movie *m)
PROMISE(needs(MOVIE(m)) writes() gives(returned >= 0 && returned <= 1000));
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
	MOVIE_CANVAS CHANGE_CANVAS
	writes(whole(m), heap)
	gives(MOVIE_CHECKED(m))
);
/* The same for a canvas of planes, all of whose frames are opaque. The movie has
 * to be lossy, and not a careful attempt. Only the first frame can have come as
 * pixels, and then movie_losses() is between them. */
int movie_add_planes(Movie *m, const Image *img, unsigned duration, Rect changed, const Vp8Planes *canvas, const uint16_t *marks)
PROMISE(
	needs(MOVIE(m) && object(img, sizeof(Image)) && SIDES(img) && img->frame == NULL && IN_CANVAS(changed, img->width, img->height))
	needs(CANVAS_PLANES(canvas, img->width, img->height))
	needs(CANVAS_MARKS(marks, img->width, img->height))
	MOVIE_CANVAS
	writes(whole(m), heap)
	gives(MOVIE_CHECKED(m))
);
/* Write the frames that wait. losses tells whether the first one has losses, and the later ones would be about as small if they had
 * them, too. */
int movie_losses(Movie *m, int *losses)
PROMISE(
	needs(MOVIE(m) && object(losses, sizeof(int)))
	BETWEEN_MOVIE FLUSH_MOVIE
	writes(whole(m), *losses, heap)
	gives(MOVIE_CHECKED(m))
);
/* What the last frame leaves on the screen, or NULL if that is always its picture, or if this one has another size. Small changes that
 * nobody sees can stay out of a frame. It belongs to the movie, and is only right until the next call. */
const uint32_t *movie_screen(Movie *m, const Image *img)
PROMISE(
	needs(MOVIE(m) && object(img, sizeof(Image)) && SIDES(img))
	BETWEEN_MOVIE
	writes(whole(m))
	gives(MOVIE_CHECKED(m))
	gives(returned == NULL || BORROW_SCREEN)
);
/* How many frames the file has. If the screen stays the same, the frame before can be longer instead of another one. */
int movie_frames(const Movie *m)
PROMISE(needs(MOVIE(m)) writes() gives(returned >= 0 && returned <= MOST_FRAMES));
/* Zero loops are for ever. */
int movie_finish(Movie *m, unsigned loops, Output *out)
PROMISE(
	needs(MOVIE(m) && object(out, sizeof(Output)))
	FINISH_MOVIE
	writes(whole(m), *out, heap)
	gives(MOVIE_CHECKED(m))
);
