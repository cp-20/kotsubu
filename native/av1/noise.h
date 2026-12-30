/* Film grain: noise that isn't part of the coded picture */
#pragma once
#include "headers.h"

typedef struct {
	/* Each square of 32x32 pixels takes its noise from some place of these. */
	int16_t blocks[3][73][82];
	/* How strong it is for each brightness, and the last one twice */
	uint8_t strength[3][257];
	/* Is there any for this plane? */
	uint8_t used[3];
} Noise;

/* Sections 7.18.3.3 and 7.18.3.4 */
void prepare_noise(Noise *n, const Grain *g, const Sequence *q);

/* A row of the noise for a plane of a picture with this width in luma. There
 * has to be space for 34 more numbers, and as many again after them. */
void noise_row(const Noise *n, const Grain *g, const Sequence *q, int plane, int y, int width, int16_t *row);
