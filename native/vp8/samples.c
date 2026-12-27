/* This is only for the proofs, see ../proofs/memory/vp8-samples.h. No file of the package needs it.
 *
 * It has the functions of decoder.c with other promises than levels.c: each macroblock is drawn from the samples around
 * it, and gets to its place in the picture. */
#define VP8_SAMPLES_SAYS
#include "decoder.c"

_Static_assert(VP8_SMALL == MODE_SMALL, "both are the same number");

/* The prover only sees functions that something can call. */
void *const vp8_sample_functions[] = { vp8_open, vp8_more };
