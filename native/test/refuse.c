/* Let requests for memory fail, for readers/refusals.mjs. compact.sh gives the functions of the
 * allocator these names in all of our code. JavaScript still calls malloc() itself. */
#undef malloc
#undef calloc
#undef realloc
#undef aligned_alloc
#include "../careful.h"
#include "../planned.h"
#include <emscripten/emscripten.h>
#include <malloc.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static int count, refused, optional, was_optional;
static size_t largest = SIZE_MAX;
static uint8_t filling = 0x5a;

/* From now on, the request with this number fails, all of them for -1, and none for 0. */
EMSCRIPTEN_KEEPALIVE
void
refuse_request(int number)
{
	refused = number;
	count = was_optional = 0;
}

/* Also refuse all that are larger than this. */
EMSCRIPTEN_KEEPALIVE
void
refuse_larger(size_t size)
{
	largest = size;
}

/* New blocks are full of this byte from now on, and so is the part of the stack that nobody uses now. */
EMSCRIPTEN_KEEPALIVE
void
fill_with(int byte)
{
	volatile uint8_t stack[384 << 10];
	filling = byte;
	for (size_t i = 0; i < sizeof(stack); i++)
		stack[i] = byte;
}

EMSCRIPTEN_KEEPALIVE
int
requests(void)
{
	return count;
}

/* Can the code go on without the block that it didn't get? See careful.h, and try_malloc() in planned.h. */
EMSCRIPTEN_KEEPALIVE
int
refused_optional(void)
{
	return was_optional;
}

#ifdef RECORDS_TOO
/* of record.c */
void record_optional(int now);
#else
#define record_optional(now) ((void) 0)
#endif

void
optional_requests(int now)
{
	optional = now;
	record_optional(now);
}

/* Only record.c needs to know these. */
#ifndef RECORDS_TOO
void
writing_starts(void)
{
}

void
name_request(const char *entry)
{
	(void) entry;
}
#endif

static int
refuses(int can_go_on, size_t size)
{
	if (++count != refused && refused != -1 && size <= largest)
		return 0;
	was_optional = can_go_on;
	/* The same is known after the memory couldn't grow. */
	need_care();
	return 1;
}

/* A new block has whatever was there before, which is often right by chance. With this, it never is. */
static void *
filled(void *block, size_t size)
{
	return block ? memset(block, filling, size) : NULL;
}

void *
refusing_malloc(size_t size)
{
	return refuses(optional, size) ? NULL : filled(malloc(size), size);
}

void *
refusing_calloc(size_t n, size_t size)
{
	return refuses(optional, n * size) ? NULL : calloc(n, size);
}

void *
refusing_realloc(void *block, size_t size)
{
	if (refuses(optional, size))
		return NULL;
	const size_t old = block ? malloc_usable_size(block) : 0;
	uint8_t *const out = realloc(block, size);
	if (out && size > old)
		memset(out + old, filling, size - old);
	return out;
}

void *
refusing_aligned_alloc(size_t sides, size_t size)
{
	return refuses(optional, size) ? NULL : filled(aligned_alloc(sides, size), size);
}

void *
refusing_try_malloc(size_t size)
{
	return refuses(1, size) ? NULL : filled(malloc(size), size);
}

void *
refusing_try_calloc(size_t n, size_t size)
{
	return refuses(1, n * size) ? NULL : calloc(n, size);
}
