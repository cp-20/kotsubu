/* What functions and loops promise about memory. proofs/memory/ proves it, and
 * the compiler doesn't see it. A function has to keep its promises for all
 * values that it accepts, and may rely on those of the functions it calls. */
#pragma once

#ifdef CBMC
#define PROMISE(...) __VA_ARGS__
#ifdef OUTLINE
/* prove.mjs lists all functions of a file first, what each one writes, and the
 * texts of what it needs and gives. With everything else, this list can have a gigabyte. */
#define LOOP(...)
#define QUOTED(...) #__VA_ARGS__
#define needs(...) __CPROVER_requires(QUOTED(__VA_ARGS__) != 0)
#define gives(...) __CPROVER_ensures(QUOTED(__VA_ARGS__) != 0)
#else
#define LOOP(...) __VA_ARGS__
/* Callers have to make sure of this. */
#define needs(...) __CPROVER_requires(__VA_ARGS__)
/* This is true afterwards. */
#define gives(...) __CPROVER_ensures(__VA_ARGS__)
#endif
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
/* All bytes of the object that p points into, or this many from there on. An array or a structure
 * of the file itself can be in writes() with only its name. That is much less work for the solver,
 * which would look for the object otherwise. */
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
/* p == to, and callers also know which object p points into. */
#define points(p, to) __CPROVER_pointer_equals(p, to)
#define missing(p) points(p, NULL)
/* These words also tell CBMC where a pointer goes. Until then, and in each case
 * without one of them, a pointer in a structure may go anywhere, even into the
 * lists of what a function promised. Then proofs can take forever. So they come
 * first: needs(object(p, n) && n < 9). A pointer that depends on something has
 * a needs() or gives() of its own. */

/* A block that grows if necessary. `room` says how large it is. With some, it
 * has this many bytes, otherwise there is none. */
#define growing(p, room, size) ((room) ? object(p, size) : missing(p))
/* In gives(): the function has freed this block, if there was one. */
#define gone(p) __CPROVER_was_freed(p)
/* Nothing, or a block that free() accepts. It can have no bytes at all. */
#define ANY_BLOCK(p) ((p) == NULL || object(p, 0))
/* In gives(): p still points to the same block, and nobody freed that. */
#define stayed(p) (__CPROVER_was_freed(before(p)) ? missing(p) && 0 : points(p, before(p)))
/* The same for a block that another one can have replaced. If the room is the
 * same, so is the block. (To CBMC, nothing at all counts as freed.) */
#define renewed(p, room, size) ((room) && (room) == before(room) ? stayed(p) : growing(p, room, size))
/* The same without anything about the room of a new block, for functions that
 * can free a block and later get one of the same size. */
#define replaced(p, room, size) (__CPROVER_was_freed(before(p)) ? growing(p, room, size) : (room) == before(room) && points(p, before(p)))
/* p still points to the same block, or that is free, and p is NULL. */
#define used_up(p) (__CPROVER_was_freed(before(p)) ? missing(p) : points(p, before(p)))
/* The same if somebody else can have the block then. */
#define given_up(p) (__CPROVER_was_freed(before(p)) || (p) == NULL ? missing(p) : points(p, before(p)))
/* This is true for each i from 0 up to n, which has to be a constant. */
#define every(i, n, ...) __CPROVER_forall { int i; (0 <= i && i < (n)) ==> (__VA_ARGS__) }
/* The same for a large table. A proof only looks at one i. That can be any
 * number, and it stays the same. What is proven for that one is true for all
 * of them, so this may not be negated. anything(i) declares it before. */
#define whichever(i, n, ...) (i < 0 || i >= (n) || (__VA_ARGS__))
#ifdef OUTLINE
/* These files need the whole list. */
#define anything(i) extern int i; const int anything_##i = 1
#else
#define anything(i) extern int i
#endif
/* For functions that look something up in such a table, in needs(): their own
 * proof looks at i = x. That's enough, since their callers prove the rest of
 * needs() for each i. It takes "Proof: choose" in the comment before the
 * function, and gives() can't say something about i. */
#ifdef CHOOSE
#define choose(i, x) (!CHOSEN_##i || i == (int) (x))
#else
#define choose(i, x) 1
#endif
/* p is somewhere from low to high in the same object. */
#define within(low, p, high) __CPROVER_pointer_in_range_dfcc(low, p, high)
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
#define anything(i) _Static_assert(1, "only for the proofs")
#endif

/* The value at p. In a proof with "any-loads" it is any one, if it can be read. That is
 * enough for tables whose contents a function doesn't trust anyway, and much faster. */
#if defined(CBMC) && defined(ANY_LOADS)
#define any_at(p) ({ __typeof__(*(p)) v_; __CPROVER_assert(__CPROVER_r_ok(p, sizeof(*(p))), "all bytes of a load can be read"); v_; })
#else
#define any_at(p) (*(p))
#endif

/* A loop that counts i up to a limit, and also writes to other places */
#define COUNTS(i, limit, ...) LOOP( \
	writes(i, ##__VA_ARGS__) \
	keeps((i) >= entered(i) && (i) <= (limit)) \
	lessens((limit) - (i)) \
)
