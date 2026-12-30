/* This is only for the proofs, see proofs/memory/jpeg-scan.h. No file of the package needs it.
 *
 * It has the reader with more promises. Its functions get the right bytes from the file, and read_picture() reads the blocks
 * of a baseline file in the right order: see proofs/memory/jpeg-walk.h. */
#define SCAN_SAYS
#include "jpeg-reader.c"

/* The prover only sees functions that something can call. */
void *const jpeg_scan_functions[] = { bits_start, bits_fetch, lanes_fetch, lanes_drop };
