/* This is only for the proofs, see proofs/memory/vp8l-steps.h. No file of the package needs it.
 *
 * It has the functions of vp8l-any.c that write which group of codes each tile has, with more promises: a reader that
 * gets these symbols finds the same groups. That the file has the bits of these symbols isn't a part of it. */
#define GROUPS_SAYS
#include "vp8l-any.c"
