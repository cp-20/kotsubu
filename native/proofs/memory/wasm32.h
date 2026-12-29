/* Every proof reads this first. Sizes have 32 bits in WebAssembly, so that
 * n * sizeof(x) can wrap around there. Pointers keep 64 bits here, since CBMC
 * needs some of them for the number of the object. */
#pragma once
#include <limits.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define size_t uint32_t
#define sizeof(x) ((uint32_t) sizeof(x))
#undef SIZE_MAX
#define SIZE_MAX UINT32_MAX
/* C code instead of assembly, as with the sanitizers. The proofs of
 * native/test/ compare the two. */
#define __has_feature(x) 1
/* Structures with pointers have other sizes here. */
#define _Static_assert(...) extern int not_checked_here

/* The bytes in all blocks of malloc() now, and the most there have ever been.
 * writes(heap) stands for both. */
extern uint64_t heap_now, heap_most;

/* Can a request for memory fail? Nobody ever writes this. So a proof covers both answers, and no call of a function
 * changes the answer. gives(returned != 413 || heap_can_fail) means that 413 only comes if a request has failed:
 * without one, the function does the same as if none could. A request for more than there can ever be fails, too. */
extern int heap_can_fail;
#define heap_result(p) ((p) ? (void) 0 : __CPROVER_assume(heap_can_fail))

/* The same for need_care(): nobody writes this, and it's only 1 if a careful attempt was asked for. So
 * gives(returned != 413 || care_is_needed) means that 413 only comes after that call. */
extern int care_is_needed;

static inline void
more_heap(uint64_t size)
{
	if (heap_most < heap_now + size)
		heap_most = heap_now + size;
}

static inline void *
counted_malloc(size_t size)
{
	void *p = malloc(size);
	heap_result(p);
	if (p) {
		more_heap(size);
		heap_now += size;
	}
	return p;
}

static inline void *
counted_calloc(size_t count, size_t size)
{
	/* It returns NULL if the product is too large. */
	void *p = (uint64_t) count * size <= UINT32_MAX ? calloc(count, size) : NULL;
	heap_result(p);
	if (p) {
		more_heap((uint64_t) count * size);
		heap_now += (uint64_t) count * size;
	}
	return p;
}

/* An optional request can fail at any time, also if none of the others can. So its failure is no reason for 413. */
static inline void *
counted_try_malloc(size_t size)
{
	void *p = malloc(size);
	if (p) {
		more_heap(size);
		heap_now += size;
	}
	return p;
}

static inline void *
counted_try_calloc(size_t count, size_t size)
{
	void *p = (uint64_t) count * size <= UINT32_MAX ? calloc(count, size) : NULL;
	if (p) {
		more_heap((uint64_t) count * size);
		heap_now += (uint64_t) count * size;
	}
	return p;
}

/* The alignment only matters for speed. */
static inline void *
counted_aligned_alloc(size_t alignment, size_t size)
{
	(void) alignment;
	return counted_malloc(size);
}

static inline void
counted_free(void *p)
{
	if (p)
		heap_now -= __CPROVER_OBJECT_SIZE(p);
	free(p);
}

/* The old and the new block can exist at the same time. */
static inline void *
counted_realloc(void *old, size_t size)
{
	const uint64_t before_ = old ? __CPROVER_OBJECT_SIZE(old) : 0;
	void *p = realloc(old, size);
	heap_result(p);
	if (p) {
		more_heap(size);
		heap_now += size - before_;
	}
	return p;
}
#define malloc(size) counted_malloc(size)
#define try_malloc(size) counted_try_malloc(size)
/* planned_each() gives both arguments. */
#define calloc(...) counted_calloc(__VA_ARGS__)
#define try_calloc(...) counted_try_calloc(__VA_ARGS__)
#define aligned_alloc(alignment, size) counted_aligned_alloc(alignment, size)
#define free(p) counted_free(p)
#define realloc(p, size) counted_realloc(p, size)

/* Clang has these, but CBMC doesn't: the zeros behind the last 1 or before the first
 * one, and another number if there is none. */
#define __builtin_ctzg(x, none) ((x) ? __builtin_ctzll(x) : (none))
#define __builtin_clzg(x, none) ((x) ? __builtin_clz(x) : (none))
