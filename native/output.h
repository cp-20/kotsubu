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
	/* What the proofs follow: the room at the end of the last piece, and the bytes at output_place and output_source. */
	only_proof(uint32_t left; uint8_t seen, source;)
#ifdef OUTPUT_PRIVATE
	_Bool changing;               /* the last piece is being changed */
#endif
} Output;

/* Any place in an output. A proof only looks at the byte there, so what it proves is true for all of them. */
anything(output_place);
/* Another one, for those that copy a part: it can be where the byte at output_place comes from. */
anything(output_source);
/* In gives(): n bytes from here are the next ones, and those before stay. */
#define OUTPUT_GROWS(o, n) ((o)->size == before((o)->size) + (n) && (o)->size >= before((o)->size))
#define OUTPUT_NEXT(o) ((uint32_t) output_place - (uint32_t) before((o)->size))
/* The byte at output_source stays, unless it's one of the next n. */
#define SOURCE_NEXT(o) ((uint32_t) output_source - (uint32_t) before((o)->size))
#define SOURCE_STAYS(o, n) (SOURCE_NEXT(o) < (n) || (o)->source == before((o)->source))
#define OUTPUT_GETS(o, data, n) (OUTPUT_GROWS(o, n) && (o)->seen == (OUTPUT_NEXT(o) < (n) ? ((const uint8_t *) (data))[OUTPUT_NEXT(o)] : before((o)->seen)) && SOURCE_STAYS(o, n))
/* Those before stay, and the caller writes what is new. */
#define OUTPUT_KEEPS(o) ((o)->seen == before((o)->seen) && (o)->source == before((o)->source))
#define OUTPUT_STAYS(o) (OUTPUT_GROWS(o, 0) && OUTPUT_KEEPS(o))
/* It gets n bytes, about which this says nothing, and those before stay. */
#define OUTPUT_MORE(o, n) (OUTPUT_GROWS(o, n) && (OUTPUT_NEXT(o) < (n) || (o)->seen == before((o)->seen)) && SOURCE_STAYS(o, n))
/* It has more bytes than before or entered, or as many, and those from then are still there. */
#define OUTPUT_LONGER(o, then) ((o)->size >= then((o)->size) && ((uint32_t) output_place >= then((o)->size) || (o)->seen == then((o)->seen)) && \
	((uint32_t) output_source >= then((o)->size) || (o)->source == then((o)->source)))
/* The same, and what is known about a place behind the end stays, too. */
#define OUTPUT_ADDED(o, then) ((o)->size >= then((o)->size) && \
	((uint32_t) output_place - (uint32_t) then((o)->size) < (uint32_t) ((o)->size - then((o)->size)) || (o)->seen == then((o)->seen)) && \
	((uint32_t) output_source - (uint32_t) then((o)->size) < (uint32_t) ((o)->size - then((o)->size)) || (o)->source == then((o)->source)))
/* It gets n bytes that it has from place `from` on. */
#define OUTPUT_COPIES(o, from, n) (OUTPUT_GROWS(o, n) && SOURCE_STAYS(o, n) && \
	(OUTPUT_NEXT(o) < (n) ? output_source >= before((o)->size) || SOURCE_NEXT(o) < (n) || (uint32_t) output_source - (from) != OUTPUT_NEXT(o) || (o)->seen == before((o)->source) : \
		(o)->seen == before((o)->seen)))

#ifdef CBMC
/* Only for proofs: the last n bytes of the output are those at `data`. Everybody calls it who has written into the memory of output_add() or
 * output_space(), right behind output_used() for the last one. Nobody else says what `seen` and `source` are. */
static inline void
output_notes(Output *o, const uint8_t *data, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)) && object(data, n))
	writes(o->seen, o->source)
	gives(o->seen == ((uint32_t) output_place - (uint32_t) (o->size - n) < n ? data[(uint32_t) output_place - (uint32_t) (o->size - n)] : before(o->seen)))
	gives(o->source == ((uint32_t) output_source - (uint32_t) (o->size - n) < n ? data[(uint32_t) output_source - (uint32_t) (o->size - n)] : before(o->source)))
)
{
	const uint32_t start = o->size - n, place = (uint32_t) output_place - start, source = (uint32_t) output_source - start;
	if (place < n)
		o->seen = data[place];
	if (source < n)
		o->source = data[source];
}

/* The first n bytes are those at `data`: for who has written into the memory of output_replace(). */
static inline void
output_begins(Output *o, const uint8_t *data, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)) && object(data, n))
	writes(o->seen)
	gives(o->seen == ((uint32_t) output_place < n ? data[(uint32_t) output_place] : before(o->seen)))
)
{
	if ((uint32_t) output_place < n)
		o->seen = data[(uint32_t) output_place];
}
#endif

/* In proofs: all bytes of an output are in memory at the same time, those that it has and n new ones. So their number has 32 bits.
 * Each function calls this before it counts more bytes. Proof: trusted */
static inline void
fits_memory(size_t size, size_t n)
PROMISE(needs(1) writes() gives((uint32_t) (size + n) >= size))
{
	(void) size, (void) n;
}

/* A byte of an output, maybe the next one to be written */
typedef struct {
	const Piece *piece;
	size_t at;
	only_proof(uint32_t number;)         /* the bytes in front of it, in all pieces */
} Place;

/* A new piece usually has room for USUAL_ROOM bytes. The most that a writer adds at once is a segment of a JPEG file: two
 * bytes for its marker, and up to 65,535 that begin with this number. The plans for memory have pieces of this size: MOST_PIECE. */
enum { USUAL_ROOM = 1 << 16, MOST_ADDED = 2 + 65535 };
/* The most bytes for which there can be a piece */
#define LARGEST_PIECE (UINT32_MAX - sizeof(Piece))

/* What a proof has to know about a piece */
#define PIECE(p) (object(p, sizeof(Piece)) && (p)->size <= (p)->room && object((p)->data, (p)->room) && \
	((p)->block == NULL || points((p)->block, (p)->data)))

/* Only output.c can change which piece is last, its size and its room.
 * An empty output starts with no unused room. Each change ends with
 * check_last(), including the change back to an empty output. */
#define LAST_ROOM(o, p) ((p) == NULL ? (o)->left == 0 : PIECE(p) && (p)->room - (p)->size == (o)->left)
#define SAME_END(o) (points((o)->last, before((o)->last)) && (o)->left == before((o)->left))
#ifdef OUTPUT_PRIVATE
#define CHECKED_END(o) writes((o)->changing) gives(!(o)->changing)
#ifdef CLOSED_TABLES
#define USE_END(o) needs(!CLOSED((o)->changing, !LAST_ROOM(o, (o)->last))) CHECKED_END(o)
#define AT_END(...)
#else
#define USE_END(o) needs(!(o)->changing) needs(LAST_ROOM(o, (o)->last)) CHECKED_END(o)
#define AT_END(...) __VA_ARGS__
#endif
#else
#define USE_END(o)
#define CHECKED_END(o)
#define AT_END(...)
#endif

/* All of these return NULL or 0 if memory runs out. An output starts with
 * zeros. What they return stays valid until output_clear(). */

/* Append n bytes next to each other, for the caller to write. */
uint8_t *output_add(Output *o, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)) && n <= MOST_ADDED)
	USE_END(o)
	writes(*o, heap)
	gives(returned == NULL || object(returned, n))
	gives(OUTPUT_GROWS(o, returned == NULL ? 0 : n) && OUTPUT_KEEPS(o))
	gives(returned != NULL || heap_can_fail)
);
int output_write(Output *o, const void *data, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)) && object(data, n))
	USE_END(o)
	writes(*o, heap)
	gives(returned ? OUTPUT_GETS(o, data, n) : heap_can_fail)
);
/* Append a copy of n bytes which it already has. */
int output_copy(Output *o, Place from, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)))
	USE_END(o)
	writes(*o, heap)
	gives(returned ? OUTPUT_COPIES(o, from.number, n) : heap_can_fail || from.number == 0 || from.number + (uint64_t) n > before(o->size))
);
/* Append data from malloc(), which now belongs to the output. */
int output_take(Output *o, void *data, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)) && object(data, n) && __CPROVER_is_freeable(data))
	USE_END(o)
	AT_END(writes(o->last != NULL: pointer(o->last->next)))
	writes(*o, heap)
	frees(data)
	AT_END(gives((returned && n) || SAME_END(o)))
	gives(returned ? OUTPUT_GETS(o, data, n) : heap_can_fail)
);
/* Replace the first bytes of the first piece. The caller writes the new ones. Those behind them stay, but have other places now. */
uint8_t *output_replace(Output *o, size_t old, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)))
	USE_END(o)
	AT_END(needs(missing(o->first) || points(o->first, o->last) || PIECE(o->first))
		writes(o->first != NULL: *o->first, whole(o->first->data)))
	writes(*o, heap)
	AT_END(gives(points(o->last, before(o->last)) && (returned != NULL || o->left == before(o->left))))
	gives(returned == NULL || object(returned, n))
	gives(o->size == before(o->size) + (returned == NULL ? 0 : n - old))
	gives(returned == NULL ? OUTPUT_KEEPS(o) : (uint32_t) output_place < n || (uint32_t) output_source < old ||
		(uint32_t) output_place - n != (uint32_t) output_source - old || o->seen == before(o->source))
);
/* The first n bytes, or NULL if they do not follow each other. */
const uint8_t *output_start(const Output *o, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)))
	writes()
	gives(returned == NULL || object(returned, n))
	gives(returned == NULL || (uint32_t) output_source >= n || (uint32_t) output_source >= o->size || returned[(uint32_t) output_source] == o->source)
);
void output_clear(Output *o)
PROMISE(
	needs(object(o, sizeof(Output)))
	CHECKED_END(o)
	writes(*o, heap)
	gives(!o->first && !o->last && !o->size)
);
Place output_end(const Output *o)
PROMISE(
	needs(object(o, sizeof(Output)))
	writes()
	gives(returned.number == (uint32_t) o->size)
	AT_END(gives(returned.at == (returned.piece ? returned.piece->size : 0)))
);

/* Go back to a place that output_end() returned, when there was already a piece, and to the size
 * at that time. What was written since then is gone, with its pieces, and so are places behind this one. */
void output_cut(Output *o, Place end, size_t size)
PROMISE(
	needs(object(o, sizeof(Output)) && end.number == (uint32_t) size)
	AT_END(needs(!o->changing)) CHECKED_END(o)
	writes(*o, heap)
	AT_END(gives(o->size == size || (o->last == before(o->last) && o->left == before(o->left))))
	gives(size == 0 || size > before(o->size) || o->size == size)
	gives(OUTPUT_KEEPS(o))
);

/* For writers that do not know how much comes next: the room at the end, and
 * then how much of it was used. */
uint8_t *output_space(Output *o, size_t least, size_t *room)
PROMISE(
	needs(object(o, sizeof(Output)) && object(room, sizeof(size_t)) && least <= MOST_ADDED)
	USE_END(o)
	writes(*o, *room, heap)
	gives(missing(returned) || (object(returned, *room) && *room >= least && o->left == *room))
	gives(OUTPUT_STAYS(o) && (returned != NULL || heap_can_fail))
);
void output_used(Output *o, size_t n)
PROMISE(
	needs(object(o, sizeof(Output)))
	USE_END(o)
	AT_END(writes(o->last != NULL: o->last->size))
	writes(*o)
	gives(OUTPUT_GROWS(o, n < before(o->left) ? n : before(o->left)) && OUTPUT_KEEPS(o))
);

/* ---- For other sizes ---- */

/* The same as output_space(), but it can be more, and the usual room of a new piece is another one. The plan has to know such a piece. */
uint8_t *output_room(Output *o, size_t least, size_t usual, size_t *room)
PROMISE(
	needs(object(o, sizeof(Output)) && object(room, sizeof(size_t)))
	USE_END(o)
	writes(*o, *room, heap)
	gives(returned == NULL || (*room >= least && object(returned, *room) && o->left == *room))
	gives(OUTPUT_STAYS(o) && (returned != NULL || heap_can_fail || (least > usual ? least : usual) > LARGEST_PIECE))
);
/* Begin again, and use the same pieces. Until then, they stay behind the last one. */
void output_rewind(Output *o)
PROMISE(
	needs(object(o, sizeof(Output)))
	CHECKED_END(o)
	writes(*o)
);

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

/* The piece of a place that output_end() has given. What is written stays there, so this piece has the byte at output_source if that is in it.
 * There is one, unless the place is at the end, or was at the start of an empty output. After output_cut(), a place behind the cut is gone, also
 * when there are as many bytes again. Nobody may keep one. Proof: trusted */
static inline const Piece *
source_at(const Output *o, const Place *from)
PROMISE(
	needs(object(o, sizeof(Output)) && object(from, sizeof(Place)))
	writes()
	gives(returned == NULL || (PIECE(returned) && from->at <= returned->size))
	gives(returned != NULL || from->number == 0 || from->number >= o->size)
	gives(returned == NULL || from->at > returned->size || output_source >= o->size || (uint32_t) output_source - from->number >= returned->size - from->at ||
		returned->data[from->at + ((uint32_t) output_source - from->number)] == o->source)
)
{
	(void) o;
	return from->piece;
}

/* Pieces can be empty, but the memory has no room for so many. Proof: trusted */
static inline int
pieces_left(size_t pieces)
PROMISE(needs(1) writes() gives(returned == 1 && pieces > 0))
{
	return pieces > 0;
}

#if !defined(CBMC) || defined(OUTPUT_PRIVATE)
/* The last piece still belongs to the output, including the room behind its bytes. */
static inline Piece *
last_at(const Output *o)
PROMISE(
	needs(object(o, sizeof(Output)))
	needs(LAST_ROOM(o, o->last))
	writes()
	gives(points(returned, o->last))
	gives(returned == NULL ? o->left == 0 : returned->size <= returned->room && returned->room - returned->size == o->left)
)
{
	return o->last;
}

static inline void
check_last(Output *o, const Piece *p)
PROMISE(
	needs(object(o, sizeof(Output)) && LAST_ROOM(o, p))
	needs(o->last == p)
	CHECKED_END(o)
)
{
	(void) o, (void) p;
	only_proof(o->changing = 0;)
}
#endif

/* Everything that changes a piece calls this afterwards. It does nothing, but
 * proofs check here that PIECE() is still true. */
static inline void
check_piece(const Piece *p)
PROMISE(needs(PIECE(p)) writes())
{
	(void) p;
}

/* An empty piece, for which free() is enough. No memory has room for more than LARGEST_PIECE. */
Piece *new_piece(size_t room)
PROMISE(
	needs(1)
	writes(heap)
	gives(returned != NULL || heap_can_fail || room > LARGEST_PIECE)
	gives(returned == NULL || (PIECE(returned) && returned->room == room && returned->size == 0 && !returned->next))
);
/* Copies next to calls that return new memory would take the prover very long. It only looks at byte i. */
void copy_bytes(uint8_t *to, const uint8_t *from, size_t n only_proof(, uint32_t i))
PROMISE(
	needs(object(to, n) && object(from, n))
	writes(whole(to))
	gives(i >= n || to[i] == from[i])
);
