/* What the careful attempt needs from the code. It's the second one, for conversions that
 * fail because there isn't enough memory, see attempt() in optimizer.mjs. */
#pragma once

#include "contracts.h"

/* A variable of memory.c, for its own proofs */
#ifndef CARE_VARIABLES
#define CARE_VARIABLES
#endif

/* This attempt fails for another reason, but a careful one can work. */
void need_care(void)
PROMISE(needs(1) writes(CARE_VARIABLES) gives(care_is_needed));

/* The blocks that are requested between optional_requests(1) and optional_requests(0) are
 * optional: the code goes on if there is no memory for them. All of them are free again at
 * the end. The plans in proofs/Rules.lean don't have them, and native/test/memory.mjs has to
 * know them. */
#ifdef RECORD_REQUESTS
void optional_requests(int now);
/* The careful attempt has read a still picture, and nothing is left but its frame or its planes, and a profile. The plan for
 * reading ends here, and the one for writing starts. */
void writing_starts(void);
#else
#define optional_requests(now) ((void) 0)
#define writing_starts() ((void) 0)
#endif
