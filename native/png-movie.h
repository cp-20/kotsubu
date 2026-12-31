/* Declarations for png-writer.h, also read after the definition of PngMovie in the writer's proofs. */
#pragma once

/* A call can only use a movie that was checked when it was made or last changed.
 * Its first byte in a proof is this private flag. */
#define PNG_CHECKED(m) (png_movie_bytes >= 1 && *(const uint8_t *) (m) == 1)
#define PNG_MOVIE(m) (object(m, png_movie_bytes) && PNG_CHECKED(m))

/* In the writer each of these proofs starts with all the conditions of check_state().
 * Other files can only pass the checked movie from one call to the next. */
#ifndef PNG_MOVIE_PRIVATE
#define PNG_MOVIE_START
#define PNG_MOVIE_DISCARD
#define PNG_MOVIE_COMPRESS
#define PNG_MOVIE_COMPLETE
#define PNG_MOVIE_LONGER
#endif
#define PNG_PICTURE(p) (object(p, sizeof(PngPicture)) && (p)->w >= 1 && (p)->w <= 1 << 13 && (p)->h >= 1 && (p)->h <= 1 << 13)

#define PNG_MARKS(marks, w, h) (PRODUCT(h, MARK_WORDS(w)) <= 1 << 23 && object(marks, 2 * PRODUCT(h, MARK_WORDS(w)) + 2))

PngMovie *png_movie_new(const PngPicture *canvas)
PROMISE(
	needs(PNG_PICTURE(canvas))
	writes(heap)
	gives(returned == NULL || PNG_MOVIE(returned))
);
void png_movie_free(PngMovie *m)
PROMISE(
	needs(m == NULL || PNG_MOVIE(m))
	PNG_MOVIE_START PNG_MOVIE_DISCARD
	writes(m != NULL: whole(m); heap)
	frees(m)
);
/* Free what is only needed while a frame is added. */
void png_movie_trim(PngMovie *m)
PROMISE(
	needs(PNG_MOVIE(m))
	PNG_MOVIE_START PNG_MOVIE_DISCARD
	writes(whole(m), heap)
	gives(PNG_CHECKED(m))
);
/* Add the canvas as it is now. Only the changed rectangle is stored, and maybe only the pixels in it
 * that have marks, see marks.h. So all that changed need one. There are no marks outside of the rectangle.
 * Without them (NULL), all of it can have changed. A word follows the last one. The duration is in milliseconds. Returns 0 if there is not enough memory, or if the file gets larger
 * than MOST_MOVIE. */
int png_movie_add(PngMovie *m, const PngPicture *canvas, unsigned duration, Rect changed, const uint16_t *marks, Output *out)
PROMISE(
	needs(PNG_MOVIE(m) && PNG_PICTURE(canvas) && object(out, sizeof(Output)))
	needs(marks == NULL || PNG_MARKS(marks, canvas->w, canvas->h))
	needs(object(canvas->pixels, 4 * PRODUCT(canvas->h, canvas->w)))
	needs(canvas->profile_size <= INT32_MAX && growing(canvas->profile, canvas->profile_size, canvas->profile_size))
	needs(IN_CANVAS(changed, canvas->w, canvas->h))
	PNG_MOVIE_START PNG_MOVIE_COMPRESS
	writes(whole(m), *out, heap PNG_VARIABLES)
	gives(PNG_CHECKED(m))
);
/* The last canvas stays for so many milliseconds more. Returns 0 if that takes another frame. */
int png_movie_longer(PngMovie *m, unsigned duration)
PROMISE(
	needs(PNG_MOVIE(m))
	PNG_MOVIE_START PNG_MOVIE_LONGER
	writes(whole(m))
	gives(PNG_CHECKED(m))
);
/* Zero loops are for ever. A movie has only one end, so a second one returns 0. */
int png_movie_finish(PngMovie *m, unsigned loops, Output *out)
PROMISE(
	needs(PNG_MOVIE(m) && object(out, sizeof(Output)))
	PNG_MOVIE_START PNG_MOVIE_COMPLETE
	writes(whole(m), *out, heap)
	gives(PNG_CHECKED(m))
);
