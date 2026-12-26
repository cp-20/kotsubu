/* Shared by the PNG proofs and their counterexamples in faults.c.
 * The counters never wrap in a valid picture. Even for a damaged
 * reader their unsigned differences count a single batch. */
#pragma once

/* One arbitrary component of one arbitrary pixel. A direct unfiltered
 * row can also be compared outright with the RGB or RGBA in the file. */
anything(png_component);
#define PNG_PLAIN_BYTE(step_, p, k) ((step_) == 3 && (k) % 4 == 3 ? 255 : \
	(p)[((step_) == 3 ? 3 * ((k) / 4) : 4 * ((k) / 4)) + ((k) % 4 == 3 ? 3 : 2 - (k) % 4)])
#define PNG_PLAIN_VALUE(step_, in_, out_, k) ((out_)[k] == PNG_PLAIN_BYTE(step_, in_, k))

/* Follow any byte inside the old storage. A vector store can touch
 * padding, but it must leave all other slots alone. */
anything(png_held);
#define PNG_IN_RANGE(at, start, amount) ((uint32_t) (at) - (start) < (amount))
#define PNG_KEEPS_BYTE(pixels, length, touched, old) whichever(png_held, (int) (length), \
	(touched) || (pixels)[png_held] == old((pixels)[png_held]))

/* Name a byte by its position before the slide. Both an incomplete
 * row and the preceding history move by oldEnd - end bytes. */
anything(png_saved);
#define PNG_RETAINED(p, oldEnd, end, old) ((end) <= (oldEnd) && \
	whichever(png_saved, (int) (oldEnd), (unsigned) png_saved < (oldEnd) - (end) || \
		(p)[(unsigned) png_saved - ((oldEnd) - (end))] == old((p)[png_saved])))

#define PNG_CHANGE(r, field, old) ((r)->field - old((r)->field))
/* The window is shorter than 2^19 bytes. Even for the widest rows
 * (stride <= 65537), the product below must fit in 32 bits. */
#define PNG_PROCESSED(r, old) ( \
	(r)->row >= old((r)->row) && (r)->left <= old((r)->left) && \
	PNG_CHANGE(r, row, old) == old((r)->left) - (r)->left && \
	PNG_CHANGE(r, y, old) <= PNG_CHANGE(r, row, old) && \
	((r)->stride < 8192 || PNG_CHANGE(r, y, old) <= 32768) && \
	PNG_CHANGE(r, waiting, old) <= PNG_CHANGE(r, y, old) && \
	PNG_CHANGE(r, again, old) <= PNG_CHANGE(r, y, old) && \
	PNG_CHANGE(r, waiting, old) + PNG_CHANGE(r, again, old) == PNG_CHANGE(r, y, old) && \
	PNG_CHANGE(r, row, old) == (PNG_CHANGE(r, y, old) ? PRODUCT(PNG_CHANGE(r, y, old), (r)->stride) : 0))
