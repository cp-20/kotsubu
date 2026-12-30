/* What movie.c needs of decoder.c: the steps for one frame */
#pragma once
#include "frame.h"

/* The places of the tiles in a unit, which is their own one or starts with a header. *next is the
 * number of the first one that is still missing. Returns 0 or 422. */
int read_tiles(Decoder *d, const uint8_t *data, uint32_t size, int own, int *next);
/* Does the unit belong to the layers of this choice? */
int is_chosen(const Sequence *q, const Unit *u, int point);
/* Everything that follows from the headers, and then the memory for a frame. The latter returns 0
 * if there isn't enough. */
void use_headers(Decoder *d, int rough);
int allocate(Decoder *d);
void free_arrays(Decoder *d);
void start_odds(const Frame *f, Odds *odds);
/* Film grain for the rows that are shown */
void add_noise(Decoder *d);

struct Movie {
	/* This one has the headers and the memory for the current frame. */
	Decoder now;
	Picture *slots[SLOTS], *shown;
	/* The film grain of the frame that is shown */
	Grain grain;
	/* Which layers count, and the one to show, or -1 */
	int point, layer;
};
