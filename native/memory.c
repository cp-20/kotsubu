/* Whether a module could not get more memory. Many libraries report this
 * like a damaged file, or abort. modules.mjs asks for it after a failure. */
#include <emscripten/emscripten.h>
#include <stddef.h>
#include <stdlib.h>
#include <unistd.h>

static int refused;
#define CARE_VARIABLES refused
#include "careful.h"
#include "grow.h"

void
need_care(void)
{
	refused = 1;
	only_proof(__CPROVER_assume(care_is_needed);)
}

/* The linker replaces emscripten_resize_heap() with this. */
int
__wrap_emscripten_resize_heap(size_t size)
PROMISE(needs(1) writes(refused))
{
	const int grown = grow_memory(size);
	refused |= !grown;
	return grown;
}

EMSCRIPTEN_KEEPALIVE
int
exhausted(void)
PROMISE(needs(1) writes())
{
	return refused;
}

/* The careful attempt can begin in the same instance, because all blocks of the first one are free again. */
EMSCRIPTEN_KEEPALIVE
void
try_again(void)
PROMISE(needs(1) writes(refused) gives(refused == 0))
{
	refused = 0;
}

/* Libraries ask for variables of the environment. There are none here, and a
 * list of them would take a part of the memory in each instance. */
char *
getenv(const char *name)
PROMISE(needs(1) writes() gives(returned == NULL))
{
	return NULL;
}

/* The address behind the last block. test/memory.test.mjs compares it with the
 * plans in proofs/Rules.lean. */
EMSCRIPTEN_KEEPALIVE
size_t
heap_end(void)
PROMISE(needs(1) writes())
{
	return (size_t) sbrk(0);
}

#ifdef COUNT_PASSES
extern LoopCount __start_loop_counts[], __stop_loop_counts[];

EMSCRIPTEN_KEEPALIVE
LoopCount *
loop_counts(void)
{
	return __start_loop_counts;
}

EMSCRIPTEN_KEEPALIVE
LoopCount *
loop_counts_end(void)
{
	return __stop_loop_counts;
}
#endif
