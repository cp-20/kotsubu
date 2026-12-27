/* Let requests for memory fail, for readers/refusals.mjs. compact.sh gives the functions of the
 * allocator these names in all of our code. JavaScript still calls malloc() itself. */
#undef malloc
#undef calloc
#undef realloc
#undef aligned_alloc
#include "../careful.h"
#include <emscripten/emscripten.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

static int count, refused, optional, was_optional;

/* From now on, the request with this number fails, all of them for -1, and none for 0. */
EMSCRIPTEN_KEEPALIVE
void
refuse_request(int number)
{
	refused = number;
	count = was_optional = 0;
}

EMSCRIPTEN_KEEPALIVE
int
requests(void)
{
	return count;
}

/* Can the code go on without the block that it didn't get? See careful.h. */
EMSCRIPTEN_KEEPALIVE
int
refused_optional(void)
{
	return was_optional;
}

void
optional_requests(int now)
{
	optional = now;
}

/* Only record.c needs to know that. */
void
writing_starts(void)
{
}

static int
refuses(void)
{
	if (++count != refused && refused != -1)
		return 0;
	was_optional = optional;
	/* The same is known after the memory couldn't grow. */
	need_care();
	return 1;
}

/* A new block has whatever was there before, which is often right by chance. With this, it never is. */
static void *
filled(void *block, size_t size)
{
	return block ? memset(block, 0x5a, size) : NULL;
}

void *
refusing_malloc(size_t size)
{
	return refuses() ? NULL : filled(malloc(size), size);
}

void *
refusing_calloc(size_t n, size_t size)
{
	return refuses() ? NULL : calloc(n, size);
}

void *
refusing_realloc(void *block, size_t size)
{
	return refuses() ? NULL : realloc(block, size);
}

void *
refusing_aligned_alloc(size_t sides, size_t size)
{
	return refuses() ? NULL : filled(aligned_alloc(sides, size), size);
}
