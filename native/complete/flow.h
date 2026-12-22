/* Decode a growing, contiguous prefix. Only offsets survive a change in
 * the input allocation. A stream belongs to one request, including on
 * cancellation. JS retains the original until the size decision at EOF. */
#pragma once
#include "../codec.h"

typedef struct {
	Image image;
	void *decoder;
	size_t capacity;
	int quality;
	int rows; /* fully decoded scanlines or fully encoded animation frames */
	int ready;
	WebPConfig config;
	WebPData movie;
} Flow;

int push_png(Flow *f);
void drop_png(void *state);
int push_jpeg(Flow *f);
void drop_jpeg(void *state);
int push_gif(Flow *f);
void drop_gif(void *state);
