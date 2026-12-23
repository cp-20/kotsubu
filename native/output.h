/* A file in the order in which it is written. Its pieces stay where they
 * are, so it grows without a copy, and fills gaps in the memory. */
#pragma once
#include <stddef.h>
#include <stdint.h>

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

/* All of these return NULL or 0 if memory runs out. */

/* Append n bytes next to each other, for the caller to write. */
uint8_t *output_add(Output *o, size_t n);
int output_write(Output *o, const void *data, size_t n);
/* Append a copy of n bytes which it already has. */
int output_copy(Output *o, Place from, size_t n);
/* Append data from malloc(), which now belongs to the output. */
int output_take(Output *o, void *data, size_t n);
/* Replace the first bytes of the first piece. The caller writes the new ones. */
uint8_t *output_replace(Output *o, size_t old, size_t n);
void output_clear(Output *o);
Place output_end(const Output *o);

/* For writers that do not know how much comes next: the room at the end, and
 * then how much of it was used. */
uint8_t *output_space(Output *o, size_t least, size_t *room);
void output_used(Output *o, size_t n);
