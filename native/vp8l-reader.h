/* Reads the data of lossless WebP pictures, and of the transparency of lossy
 * ones: https://www.rfc-editor.org/rfc/rfc9649#section-3 */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "lines.h"
#include "vp8l-codes.h"
#include "vp8l-colors.h"
#include "vp8l-picture.h"
#include "vp8l-rows.h"

typedef enum {
	/* A picture with four bytes for each pixel. The data starts with its size,
	 * which the caller has read already. */
	VP8L_BGRA,
	/* Levels of transparency, with one byte for each pixel. There is no size. */
	VP8L_GREEN,
} Vp8lKind;

/* At most so many rows come together. */
enum { VP8L_MOST_ROWS = PICTURE_ROWS };

/* What turns the pixels of the large picture into those of the result, or of the
 * transform before it. The last one of the file comes first. */
typedef enum { PREDICTOR, CROSS_COLOR, SUBTRACT_GREEN, COLOR_TABLE, TRANSFORMS } Transformation;
typedef struct {
	Transformation kind;
	int w;                       /* of the rows of its result */
	int shift, across;           /* the tiles, like in Groups, or how many pixels are in a byte */
	/* A mode or a CrossColor for each tile, or 256 colors */
	void *data;
} Transform;

typedef struct {
	Vp8lKind kind;
	int w, h, y;
	int lenient;                 /* The last symbol can end behind the data. */
	Vp8lBits bits;
	int count;
	Transform transforms[TRANSFORMS];
	Vp8lPicture *main;
	/* The last row of the last result, before the green parts were added, and then
	 * the next ones */
	uint8_t *rows;
	size_t stride;
	/* Rows of the large picture that are still to come, and the byte where they begin */
	int ready, place;
	/* Only vp8l-reader.c uses the rest. In proofs, other files can't even see it. */
#if !defined(CBMC) || defined(INSIDE_VP8L_READER)
	/* A bit for each four of them: do they all repeat the row before them? That is only asked if no pixel depends
	 * on another row, and not where new tiles begin, one line of which has so many rows. */
	int alone, tile_rows;
	uint32_t repeats;
	const uint8_t *newest;       /* the last row of the result that isn't a repeated one */
#endif
} Vp8lReader;

/* In promises: the transform i, if there are so many, */
#define TRANSFORM_TILES(t, h) PRODUCT(TILE_LINES(0, h, (t)->shift), (t)->across)
#define TRANSFORM_NUMBERS(t, most, h) ((t)->w >= 1 && (t)->w <= (most) && (int) (t)->kind >= PREDICTOR && (t)->kind < TRANSFORMS && \
	((t)->kind != COLOR_TABLE || ((t)->shift >= 0 && (t)->shift <= 3)) && \
	((t)->kind > CROSS_COLOR || (TILES_RIGHT((t)->w, 0, h, (t)->across, (t)->shift) && \
		TRANSFORM_TILES(t, h) >= 1 && TRANSFORM_TILES(t, h) <= 1 << 25)))
#define TRANSFORM_DATA(t, h) ((t)->kind == SUBTRACT_GREEN ? missing((t)->data) : object((t)->data, \
	(t)->kind == COLOR_TABLE ? 1024 : (t)->kind == PREDICTOR ? TRANSFORM_TILES(t, h) : sizeof(CrossColor) * (size_t) TRANSFORM_TILES(t, h)))
#define TRANSFORM_RIGHT(needs, r, i, when) \
	needs(!(when) || (i) >= (r)->count || (TRANSFORM_NUMBERS(&(r)->transforms[i], (r)->w, (r)->h) && (r)->main->w <= (r)->transforms[i].w)) \
	needs(!(when) || ((i) >= (r)->count ? missing((r)->transforms[i].data) : TRANSFORM_DATA(&(r)->transforms[i], (r)->h))) \
	needs(!(when) || (i) >= (r)->count || ALONE_RIGHT(r, i)) \
	needs(!(when) || (i) >= (r)->count || (r)->transforms[i].kind != COLOR_TABLE || \
		(r)->main->w == NUMBERS_SIZE((r)->transforms[i].w, (r)->transforms[i].shift))
#ifdef INSIDE_VP8L_READER
/* Only without a predictor can rows be used in fours. */
#define ALONE_RIGHT(r, i) (!(r)->alone || (r)->transforms[i].kind != PREDICTOR)
/* Which rows can repeat the one before them? Not the first one of the picture, so there is a newest row whenever one does. */
#define REPEATS_RIGHT(r) (((r)->alone == 0 || ((r)->alone == 1 && (r)->kind == VP8L_BGRA)) && (r)->repeats < 1 << VP8L_MOST_ROWS / 4 && \
	((r)->alone || (r)->repeats == 0) && ((r)->y > 0 || (r)->repeats % 2 == 0) && (r)->tile_rows >= 4 && (r)->tile_rows <= VP8L_MOST_SIDE && \
	((r)->y == (r)->h || (r)->y % ((r)->alone ? 4 : VP8L_MOST_ROWS) == 0))
#define NEWEST_RIGHT(r) (!(r)->alone || (r)->y == 0 || within((r)->rows, (r)->newest, (r)->rows + VP8L_MOST_ROWS * (r)->stride))
#define VP8L_REPEATS_CHANGE(r, when) when: (r)->repeats; when: pointer((r)->newest);
#else
#define ALONE_RIGHT(r, i) 1
#define REPEATS_RIGHT(r) 1
#define NEWEST_RIGHT(r) 1
#define VP8L_REPEATS_CHANGE(r, when)
#endif
#define COMING_RIGHT(r) ((r)->ready == 0 || ROWS_AT((r)->main, (r)->place, (r)->ready))
/* and everything that a reader has */
#define VP8L_SIZES_RIGHT(r) ((r)->w >= 1 && (r)->w <= VP8L_MOST_SIDE && (r)->h >= 1 && (r)->h <= VP8L_MOST_SIDE && ROW_SIZE((r)->w, (r)->stride) && \
	(r)->y >= 0 && (r)->y <= (r)->h && (r)->count >= 0 && (r)->count <= TRANSFORMS)
#define VP8L_ROWS_RIGHT(r) (VP8L_SIZES_RIGHT(r) && (r)->ready >= 0 && (r)->ready <= VP8L_MOST_ROWS && (r)->ready <= (r)->h - (r)->y && \
	((r)->kind == VP8L_BGRA || !(r)->ready) && \
	(((r)->y + (r)->ready) % VP8L_MOST_ROWS == 0 || (r)->y + (r)->ready == (r)->h))
#define VP8L_READER(needs, r, when, data_right) \
	needs(!(when) || (VP8L_ROWS_RIGHT(r) && REPEATS_RIGHT(r))) \
	needs(!(when) || (BITS_NUMBERS(&(r)->bits) && (data_right))) \
	needs(!(when) || (object((r)->main, sizeof(Vp8lPicture)) && (r)->main->h == (r)->h && (r)->main->w <= (r)->w)) \
	PICTURE_RIGHT(needs, (r)->main, when) \
	COLORS_RIGHT(needs, (r)->main, when) \
	needs(!(when) || (ROWS_BEFORE((r)->main, (r)->y + (r)->ready) && ((r)->count > 0 ? (r)->transforms[0].w : (r)->main->w) == (r)->w)) \
	TRANSFORM_RIGHT(needs, r, 0, when) \
	TRANSFORM_RIGHT(needs, r, 1, when) \
	TRANSFORM_RIGHT(needs, r, 2, when) \
	TRANSFORM_RIGHT(needs, r, 3, when) \
	needs(!(when) || object((r)->rows, (1 + VP8L_MOST_ROWS) * (r)->stride)) \
	needs(!(when) || (NEWEST_RIGHT(r) && COMING_RIGHT(r)))

/* The data belongs to the caller. Behind the start, it is what the caller gave. */
#define VP8L_DATA(r) object((r)->bits.data, (r)->bits.size)
#define VP8L_GIVEN(r, from, length) (points((r)->bits.data, from) && (r)->bits.size == (length))

/* What reading rows changes, and what is true again behind it */
#define VP8L_CHANGES(r, when) when: (r)->y; when: (r)->ready; when: (r)->place; VP8L_REPEATS_CHANGE(r, when) when: (r)->bits.at; when: whole((r)->rows); PICTURE_CHANGES((r)->main, when)
#define VP8L_STATE(r) (VP8L_ROWS_RIGHT(r) && REPEATS_RIGHT(r) && NEWEST_RIGHT(r) && COMING_RIGHT(r) && ROWS_BEFORE((r)->main, (r)->y + (r)->ready) && PICTURE_STATE((r)->main))

/* Its memory at any time */
#define VP8L_OWNED(needs, r, when) \
	needs(!(when) || (object(r, sizeof(Vp8lReader)) && object((r)->main, sizeof(Vp8lPicture)))) \
	needs(!(when) || OWNED((r)->rows)) \
	needs(!(when) || OWNED((r)->transforms[0].data)) \
	needs(!(when) || OWNED((r)->transforms[1].data)) \
	needs(!(when) || OWNED((r)->transforms[2].data)) \
	needs(!(when) || OWNED((r)->transforms[3].data)) \
	needs(!(when) || OWNED((r)->main->cache)) \
	needs(!(when) || OWNED((r)->main->colors)) \
	needs(!(when) || OWNED((r)->main->groups.index)) \
	needs(!(when) || OWNED((r)->main->groups.tables)) \
	needs(!(when) || OWNED((r)->main->groups.slot)) \
	needs(!(when) || OWNED((r)->main->groups.group)) \
	needs(!(when) || OWNED((r)->main->pixels)) \
	needs(!(when) || OWNED((r)->main->segments))
#define VP8L_FREES(r, when) frees(when: r, (r)->main, (r)->rows, (r)->transforms[0].data, (r)->transforms[1].data, (r)->transforms[2].data, \
	(r)->transforms[3].data, (r)->main->cache, (r)->main->colors, (r)->main->groups.index, (r)->main->groups.tables, \
	(r)->main->groups.slot, (r)->main->groups.group, (r)->main->pixels, (r)->main->segments)

/* Start with the data of a picture. The status becomes 0, or 413 or 422 together
 * with NULL. The data has to stay until the end. All pictures of a file share `again`,
 * which starts with most_again(). */
Vp8lReader *vp8l_open(const uint8_t *data, size_t size, int w, int h, Vp8lKind kind, uint32_t *again, int *status)
PROMISE(
	needs(size <= 1 << 28 && object(data, size) && object(again, sizeof(uint32_t)) && object(status, sizeof(int)))
	needs(w >= 1 && w <= VP8L_MOST_SIDE && h >= 1 && h <= VP8L_MOST_SIDE && (kind == VP8L_BGRA || kind == VP8L_GREEN))
	writes(*again, *status, heap GROUPS_NOTE)
	gives(*status == 0 || (*status == 413 && (heap_can_fail || TOO_MANY_GROUPS)) || *status == 422)
	gives(*status ? missing(returned) : object(returned, sizeof(Vp8lReader)))
	VP8L_READER(gives, returned, !*status, VP8L_GIVEN(returned, data, size))
	gives(*status || (returned->w == w && returned->h == h && returned->y == 0 && returned->kind == kind))
);

/* The next rows, which are there until the next call. Each one begins `stride` bytes
 * behind the one before. If that is 0, all of them are the same as the last one of the
 * call before. NULL if the data is damaged. Nothing may be asked for after the last row. */
const uint8_t *vp8l_rows(Vp8lReader *r, int *count, size_t *stride)
PROMISE(
	needs(object(r, sizeof(Vp8lReader)))
	VP8L_READER(needs, r, 1, VP8L_DATA(r))
	needs(r->y < r->h && object(count, sizeof(int)) && object(stride, sizeof(size_t)))
	writes(*count, *stride; VP8L_CHANGES(r, 1))
	gives(*count >= 1 && *count <= VP8L_MOST_ROWS && *count <= r->h - before(r->y))
	gives(returned == NULL || r->y == before(r->y) + *count)
	gives(returned == NULL || *stride == r->stride || (*stride == 0 && r->kind == VP8L_BGRA) || (r->kind == VP8L_GREEN && *stride == (size_t) r->w && PRODUCT(*count, r->w) <= r->main->room))
	gives(returned == NULL || (*stride == 0 ? within(r->rows, returned, r->rows + VP8L_MOST_ROWS * r->stride) : *stride == r->stride ? within(r->rows, returned, r->rows + r->stride) :
		within(r->main->pixels, returned, r->main->pixels + (r->main->room - PRODUCT(*count, r->w)))))
	gives(returned == NULL || VP8L_STATE(r))
);

/* Are all pixels opaque that have come so far? 0 if only a look at them can tell.
 *
 * Copies and most colors from the cache come from literals. But a place of the cache that nobody has written stands for
 * the color 0. No loop reads that, so the simple function goes on from there. */
INLINE int
vp8l_opaque(const Vp8lReader *r)
PROMISE(
	needs(object(r, sizeof(Vp8lReader)) && object(r->main, sizeof(Vp8lPicture)))
	writes()
	gives(!returned || (r->main->opaque && (!r->main->never_zero || !r->main->cache_bits || r->main->style != SIMPLE)))
)
{
	const Vp8lPicture *const p = r->main;
	return p->opaque && !(p->never_zero && p->cache_bits && p->style == SIMPLE);
}

void vp8l_close(Vp8lReader *r)
PROMISE(
	VP8L_OWNED(needs, r, r != NULL)
	writes(heap; r != NULL: *r->main)
	VP8L_FREES(r, r != NULL)
);
