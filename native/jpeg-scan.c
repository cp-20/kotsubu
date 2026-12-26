/* This is only for the proofs, see proofs/memory/jpeg-scan.h. No file of the package needs it.
 *
 * It has the functions that take the data of a scan from the file, with more promises: they
 * get the right bytes. */
#define SCAN_SAYS
#include "jpeg-lanes.h"

/* The prover only sees functions that something can call. */
void *const jpeg_scan_functions[] = { bits_start, bits_fetch, lanes_fetch, lanes_drop };
