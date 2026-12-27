/* For passes.mjs: contracts.h includes this with -DCOUNT_PASSES. Loops with a promise count how
 * often their body runs, and the library's functions for many bytes count 16 of them at a time. */
#pragma once
#include <stdlib.h>
#include <string.h>

typedef struct {
	const char *file, *function;
	unsigned line, kind;
	unsigned long long passes;
} LoopCount;

/* These names expand at the call site, alongside the codec's own macros. */
enum { PASS_LOOP, PASS_COPY, PASS_FEW_BYTES };

/* The linker puts all of them behind each other, also those of loops that never run. */
#define NEW_COUNT(kind) ({ \
	static LoopCount here_ __attribute__((section("loop_counts"), used)) = { __FILE__, __func__, __LINE__, kind }; \
	&here_; \
})

static inline int
count_passes(LoopCount *here, unsigned long long passes)
{
	here->passes += passes;
	return 0;
}

/* ---- Loops ----
 *
 * LOOP() stands in front of the body. It has an else, so that one behind the loop belongs to
 * what is in front of the loop. What it promises is only for the proofs. */
#define LOOP(...) if (count_passes(NEW_COUNT(PASS_LOOP), 1)) {} else

/* ---- Bytes ---- */

#define COUNT_COPY(n) NEW_COUNT(__builtin_choose_expr(__builtin_constant_p(n), (n), 1 << 20) <= 1024 ? PASS_FEW_BYTES : PASS_COPY)

static inline void
count_copied(LoopCount *here, size_t n)
{
	count_passes(here, (n + 15) / 16);
}

static inline void *
counted_memcpy(LoopCount *here, void *to, const void *from, size_t n)
{
	count_copied(here, n);
	return memcpy(to, from, n);
}
#define memcpy(to, from, n) counted_memcpy(COUNT_COPY(n), to, from, n)

static inline void *
counted_memmove(LoopCount *here, void *to, const void *from, size_t n)
{
	/* It returns at once if nothing moves. */
	if (to != from)
		count_copied(here, n);
	return memmove(to, from, n);
}
#define memmove(to, from, n) counted_memmove(COUNT_COPY(n), to, from, n)

static inline void *
counted_memset(LoopCount *here, void *to, int value, size_t n)
{
	count_copied(here, n);
	return memset(to, value, n);
}
#define memset(to, value, n) counted_memset(COUNT_COPY(n), to, value, n)

static inline int
counted_memcmp(LoopCount *here, const void *a, const void *b, size_t n)
{
	count_copied(here, n);
	return memcmp(a, b, n);
}
#define memcmp(a, b, n) counted_memcmp(COUNT_COPY(n), a, b, n)

static inline void *
counted_calloc(LoopCount *here, size_t n, size_t size)
{
	count_copied(here, n * size);
	return calloc(n, size);
}
/* planned_each() gives both arguments, so they are counted after that. */
#define COUNTED_CALLOC(n, size) counted_calloc(COUNT_COPY((n) * (size)), n, size)
#define calloc(...) COUNTED_CALLOC(__VA_ARGS__)
