/* What functions and loops promise about memory. proofs/memory/ proves it, and
 * the compiler doesn't see it. A function has to keep its promises for all
 * values that it accepts, and may rely on those of the functions it calls. */
#pragma once

#ifdef CBMC
#define PROMISE(...) __VA_ARGS__
#define LOOP(...) __VA_ARGS__
/* Callers have to make sure of this. */
#define needs(...) __CPROVER_requires(__VA_ARGS__)
/* This is true afterwards. */
#define gives(...) __CPROVER_ensures(__VA_ARGS__)
/* Nothing else changes. */
#define writes(...) __CPROVER_assigns(__VA_ARGS__)
/* This memory is given back. */
#define frees(...) __CPROVER_frees(__VA_ARGS__)
/* This is true before each pass of a loop, */
#define keeps(...) __CPROVER_loop_invariant(__VA_ARGS__)
/* and this gets smaller, so the loop ends. */
#define lessens(...) __CPROVER_decreases(__VA_ARGS__)
/* Values when the function returns, when it was called, and when the loop began */
#define returned __CPROVER_return_value
#define before(...) __CPROVER_old(__VA_ARGS__)
#define entered(...) __CPROVER_loop_entry(__VA_ARGS__)
/* This many bytes, which don't overlap with those of another argument */
#define object(p, size) __CPROVER_is_fresh(p, size)
/* All bytes of the object that p points into, or this many from there on */
#define whole(p) __CPROVER_object_whole(p)
#define bytes(p, size) __CPROVER_object_upto(p, size)
/* A pointer that changes. With only its name in writes(), it would have the
 * same value after each call of the function in a proof. */
#define pointer(p) bytes(&(p), sizeof(p))
/* In writes(): it calls malloc() or free(). heap_now is how many bytes all of
 * its blocks have, and heap_most the most that they ever had. */
#define heap heap_now, heap_most
/* In needs(), for promises about them */
#define heap_known (heap_now <= heap_most && heap_most < 1ull << 40)
/* p is somewhere from low to high in the same object. */
#define within(low, p, high) __CPROVER_pointer_in_range_dfcc(low, p, high)
/* p == to, and callers also know which object p points into. */
#define points(p, to) __CPROVER_pointer_equals(p, to)
/* For pointers that move in a loop, in keeps(): p points into the same object
 * as `start`, this many bytes behind that. */
#define moved(p, start) (__CPROVER_POINTER_OFFSET(p) - __CPROVER_POINTER_OFFSET(start))
#define together(p, start) __CPROVER_same_object(p, start)
/* A statement which changes nothing, but it proves what keeps() has promised
 * about p. Without it, CBMC considers all objects for each use of p. */
#define remember(p, start) ((p) = (start) + ((p) - (start)))
#else
#define PROMISE(...)
#define LOOP(...)
#define remember(p, start) ((void) 0)
#endif

/* A loop that counts i up to a limit, and also writes to other places */
#define COUNTS(i, limit, ...) LOOP( \
	writes(i, ##__VA_ARGS__) \
	keeps((i) >= entered(i) && (i) <= (limit)) \
	lessens((limit) - (i)) \
)
