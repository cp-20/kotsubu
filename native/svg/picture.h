/* PNG, JPEG, GIF, WebP and SVG files inside of an SVG file */
#pragma once
#include "document.h"
#include "work.h"

typedef struct {
	uint32_t node;              /* the element that shows it */
	uint32_t at, length;        /* where its file is */
	int width, height;          /* as it is shown */
	uint32_t scans;             /* of a JPEG file, or 0 */
	int drawing;                /* whether it is an SVG file, */
	double wide, high;          /* and its size then, or 0 if it takes that of its place */
} Embedded;

/* All of them. They stay the same while something is drawn, apart from the
 * pixels of the last one: A picture is often drawn again. */
typedef struct {
	Embedded *all;              /* in the order of the elements */
	uint8_t *files;
	uint32_t *last;
	uint32_t count;
	uint32_t length;            /* of all files */
	int room;                   /* how many pixels fit into `last` */
} Pictures;

/* More pixels than these aren't useful for a drawing. */
enum { MOST_USEFUL = 1 << 21 };

/* What a proof has to know about them */
#define PICTURES(p) ((p)->count <= MOST_TEXT && (p)->length <= MOST_TEXT && (p)->room >= 0 && (p)->room <= MOST_USEFUL && \
	object((p)->all, sizeof(Embedded) * (p)->count) && object((p)->files, (p)->length) && \
	object((p)->last, sizeof(uint32_t) * (p)->room))

/* Clean the SVG files inside of a document in the same way as the document itself. Those inside of them are left out, like damaged ones. Returns an HTTP
 * status, or 0. */
int clean_drawings(Document *d, Work *left)
PROMISE(
	needs(DOCUMENT(d) && object(left, sizeof(Work)))
	writes(*d, *left, whole(d->attributes), whole(d->nodes), heap)
	frees(d->text)
	gives(DOCUMENT(d))
);
/* Whether somebody would see text in HTML that can't be drawn. Returns -1 if that takes too much work or memory. This is in svg.c. */
int shows_html(const Document *d, Work *left)
PROMISE(needs(DOCUMENT(d) && object(left, sizeof(Work))) writes(*left, heap));
/* The size of an SVG file, see Embedded. This is in svg.c. Returns whether it can be drawn. */
int drawing_size(const uint8_t *file, size_t length, double *wide, double *high, Work *left)
PROMISE(
	needs(length <= MOST_TEXT && object(file, length) && object(wide, sizeof(double)) && object(high, sizeof(double)) && object(left, sizeof(Work)))
	writes(*wide, *high, *left, heap)
);

/* Find the pictures of a document. document.c only leaves URLs that start with
 * "data:image/" or with "#". Returns whether there is enough memory. Call
 * close_pictures() in any case. */
int open_pictures(Pictures *p, const Document *d, Work *left)
PROMISE(
	needs(object(p, sizeof(Pictures)) && TREE(d) && object(left, sizeof(Work)))
	writes(*p, *left, heap)
	gives(returned ? PICTURES(p) : BLOCK(p->all) && BLOCK(p->files) && !p->last)
);
void close_pictures(Pictures *p)
PROMISE(
	needs(object(p, sizeof(Pictures)) && BLOCK(p->all) && BLOCK(p->files) && BLOCK(p->last))
	writes(*p, heap)
	frees(p->all, p->files, p->last)
);
/* The picture that an element shows. Its width is 0 if there is none. */
Embedded find_picture(const Pictures *p, uint32_t node)
PROMISE(
	needs(object(p, sizeof(Pictures)) && PICTURES(p))
	writes()
	gives(!returned.width || (returned.width >= 1 && returned.width <= 1 << 28 && returned.height >= 1 && returned.height <= 1 << 28))
);

typedef struct {
	int width, height;          /* as it is shown */
	uint32_t *pixels;
	int across, down;           /* how many of them */
	uint32_t again;             /* how many groups of codes in a WebP file were read again */
} Picture;

/* What a proof has to know about one that is decoded */
#define DECODED(p) ((p)->across >= 1 && (p)->down >= 1 && (p)->across <= MOST_USEFUL && (p)->down <= MOST_USEFUL && \
	(int64_t) (p)->across * (p)->down <= 1 << 28 && object((p)->pixels, sizeof(uint32_t) * (size_t) ((p)->across * (p)->down)))

/* The first frame of a file in a box, with straight alpha. Takes over the
 * file. The size of the picture is known already. Returns an HTTP status, or
 * 0. This is in complete/codec.c, because it needs the decoders. */
int decode_picture(uint8_t *file, size_t length, int across, int down, Picture *p)
PROMISE(
	needs(length <= MOST_TEXT && object(file, length) && object(p, sizeof(Picture)) && across >= 1 && down >= 1)
	writes(pointer(p->pixels), p->across, p->down, p->again, heap)
	frees(file)
	gives(returned ? p->pixels == NULL : DECODED(p))
);
