/* A file in the order in which it is written. Its pieces stay where they
 * are, so it grows without a copy, and fills gaps in the memory. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"

/* core.mjs reads the first three. */
typedef struct Piece {
	struct Piece *next;
	uint8_t *data;
	size_t size;
	size_t room;                 /* for data */
	void *block;                 /* the data, if it is a separate allocation */
} Piece;

typedef struct {
	Piece *first, *last;
	size_t size;                 /* of all pieces */
} Output;

/* A byte of an output, maybe the next one to be written */
typedef struct {
	const Piece *piece;
	size_t at;
} Place;

/* A new piece usually has room for USUAL_ROOM bytes. The most that a writer adds at once is a segment of a JPEG file: two
 * bytes for its marker, and up to 65,535 that begin with this number. The plans for memory have pieces of this size: MOST_PIECE. */
enum { USUAL_ROOM = 1 << 16, MOST_ADDED = 2 + 65535 };

/* All of these return NULL or 0 if memory runs out. An output starts with
 * zeros. What they return stays valid until output_clear(). */

/* Append n bytes next to each other, for the caller to write. */
uint8_t *output_add(Output *o, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)) && n <= MOST_ADDED)
	writes(*o, heap)
	gives(returned == NULL || object(returned, n))
);
int output_write(Output *o, const void *data, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)) && object(data, n))
	writes(*o, heap)
);
/* Append a copy of n bytes which it already has. */
int output_copy(Output *o, Place from, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)))
	writes(*o, heap)
);
/* Append data from malloc(), which now belongs to the output. */
int output_take(Output *o, void *data, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)) && object(data, n) && __CPROVER_is_freeable(data))
	writes(*o, heap)
	frees(data)
);
/* Replace the first bytes of the first piece. The caller writes the new ones. */
uint8_t *output_replace(Output *o, size_t old, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)))
	writes(*o, heap)
	gives(returned == NULL || object(returned, n))
);
/* The first n bytes, or NULL if they do not follow each other. */
const uint8_t *output_start(const Output *o, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)))
	writes()
	gives(returned == NULL || object(returned, n))
);
void output_clear(Output *o)
PROMISE(
	needs(object(o, sizeof(Output)))
	writes(*o, heap)
);
Place output_end(const Output *o)
PROMISE(
	needs(object(o, sizeof(Output)))
	writes()
);

/* Go back to a place that output_end() returned, when there was already a piece, and to the size
 * at that time. What was written since then is gone, with its pieces, and so are places behind this one. */
void output_cut(Output *o, Place end, size_t size)
PROMISE(
	needs(object(o, sizeof(Output)))
	writes(*o, heap)
);

/* For writers that do not know how much comes next: the room at the end, and
 * then how much of it was used. */
uint8_t *output_space(Output *o, size_t least, size_t *room)
PROMISE(
	needs(object(o, sizeof(Output)) && object(room, sizeof(size_t)) && least <= MOST_ADDED)
	writes(*o, *room, heap)
	gives(missing(returned) || (object(returned, *room) && *room >= least))
);
void output_used(Output *o, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)))
	writes(*o)
);

/* ---- For other sizes ---- */

/* The same as output_space(), but it can be more, and the usual room of a new piece is another one. The plan has to know such a piece. */
uint8_t *output_room(Output *o, size_t least, size_t usual, size_t *room)
PROMISE(
	needs(object(o, sizeof(Output)) && object(room, sizeof(size_t)))
	writes(*o, *room, heap)
	gives(returned == NULL || (*room >= least && object(returned, *room)))
);
/* Begin again, and use the same pieces. Until then, they stay behind the last one. */
void output_rewind(Output *o)
PROMISE(
	needs(object(o, sizeof(Output)))
	writes(*o)
);

/* What a proof has to know about a piece */
#define PIECE(p) (object(p, sizeof(Piece)) && (p)->size <= (p)->room && object((p)->data, (p)->room) && \
	((p)->block == NULL || points((p)->block, (p)->data)))

/* Follow a pointer to a piece. All of them come from new_piece(), and stay
 * where they are until drop_first() takes them out of the list and frees them. CBMC
 * has no way to say this for a list of any length, so its proofs rely on it here.
 * They take each result for a piece of its own.
 * Proof: trusted */
static inline Piece *
piece_at(const Piece *p)
PROMISE(
	needs(1)
	writes()
	gives(returned == NULL || PIECE(returned))
	gives(returned == NULL || heap_now >= (uint64_t) sizeof(Piece) + (returned->block != NULL ? returned->room : 0))
)
{
	return (Piece *) p;
}

/* Everything that changes a piece calls this afterwards. It does nothing, but
 * proofs check here that PIECE() is still true. */
static inline void
check_piece(const Piece *p)
PROMISE(needs(PIECE(p)) writes())
{
	(void) p;
}

/* An empty piece, for which free() is enough */
Piece *new_piece(size_t room)
PROMISE(
	needs(1)
	writes(heap)
	gives(returned == NULL || (PIECE(returned) && returned->room == room && returned->size == 0))
);
/* Copies next to calls that return new memory would take the prover very long. */
void copy_bytes(uint8_t *to, const uint8_t *from, size_t n)
PROMISE(
	needs(object(to, n) && object(from, n))
	writes(whole(to))
);
