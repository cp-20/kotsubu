/* Each request for memory says which entry of the plans in proofs/Rules.lean has room for it:
 *
 *	p = malloc(planned(4 * w, PLAN_LAST(w)));
 *	z = calloc(1, planned_constant(sizeof(*z), PLAN_ZLIB));
 *	table = calloc(planned_each(product(PADDED(n), pairs), sizeof(Pair), PLAN_AREA_PAIRS(n, from / n)));
 *	levels = aligned_alloc(16, planned_aligned(n, PLAN_LEVELS(n)));
 *	cache = try_malloc(n);
 *
 * The compiler sees nothing but the sizes. proofs/memory/ proves that they aren't larger than their entries, which are in
 * plan.h, for the numbers that the function knows. The compiler itself checks constants, because structures with pointers have
 * other sizes in the proofs. In the module for native/test/memory.mjs, each block has the name of its entry. */
#pragma once
#include <stdlib.h>
#include "contracts.h"
#include "plan.h"

/* A multiple of 16 as the address of a block can need so many bytes more, see Enough in proofs/Claims.lean. That isn't proven for higher
 * powers of two. */
enum { PLAN_ALIGNED = 8 };
/* The plans are for the careful attempt, so they have nothing for requests of the first one alone. native/test/memory.mjs refuses this
 * name in a careful attempt. */
#define planned_first(size) NAMED_REQUEST("PLAN_FIRST", (size))

#ifdef CBMC
#define NAMED_REQUEST(name, ...) (__VA_ARGS__)
#define PLAN_HAS_ROOM(...) __CPROVER_assert(__VA_ARGS__, "the plan has room for this request")
#define planned(size, entry) ({ const size_t size_ = (size); PLAN_HAS_ROOM(size_ <= (entry)); size_; })
#define planned_each(count, size, entry) ({ const size_t count_ = (count); PLAN_HAS_ROOM((uint64_t) count_ * (size) <= (entry)); count_; }), (size)
#define planned_constant(size, entry) (size)
#define planned_aligned(size, entry) ({ const size_t size_ = (size); PLAN_HAS_ROOM((uint64_t) size_ + PLAN_ALIGNED <= (entry)); size_; })
#else
#ifdef RECORD_REQUESTS
/* The next block has the name of this entry. */
void name_request(const char *entry);
#define NAMED_REQUEST(name, ...) (name_request(name), __VA_ARGS__)
#else
#define NAMED_REQUEST(name, ...) (__VA_ARGS__)
#endif
#define planned(size, entry) NAMED_REQUEST(#entry, (size))
#define planned_each(count, size, entry) NAMED_REQUEST(#entry, (count)), (size)
#define planned_constant(size, entry) ({ \
	_Static_assert(sizeof(void *) != 4 || (size) <= (entry), "The plan has no room for this request."); \
	NAMED_REQUEST(#entry, (size)); })
#define planned_aligned(size, entry) NAMED_REQUEST("aligned " #entry, (size))
/* For what the code can do without: a failure is no reason for 413, and the proofs have to show that it isn't one.
 * test/refuse.c has functions of its own for them. */
#ifdef try_malloc
void *try_malloc(size_t size);
void *try_calloc(size_t count, size_t size);
#else
#define try_malloc(size) malloc(size)
#define try_calloc(...) calloc(__VA_ARGS__)
#endif
#endif
