/* For passes.mjs: contracts.h includes this with -DCOUNT_PASSES. Loops with a promise count how
 * often their body runs, and the library's functions for many bytes count 16 of them at a time. */
#pragma once
#include <stdlib.h>
#include <string.h>

typedef struct {
	const char *file, *function;
	unsigned line, kind;
	unsigned long long passes, most;  /* all of them, and at most how many each time */
} LoopCount;

enum { ONE_LOOP, ONE_COPY, FEW_BYTES };

/* The linker puts all of them behind each other, also those of loops that never run. */
#define NEW_COUNT(kind) ({ \
	static LoopCount here_ __attribute__((section("loop_counts"), used)) = { __FILE__, __func__, __LINE__, kind }; \
	&here_; \
})

static inline int
count_passes(LoopCount *here, unsigned long long passes, unsigned long long most)
{
	here->passes += passes;
	if (most > here->most)
		here->most = most;
	return 0;
}

/* ---- Loops ----
 *
 * LOOP() stands in front of the body. It has an else, so that one behind the loop belongs to
 * what is in front of the loop. What the loop lessens is how many passes are left. If there are
 * several numbers, a later one can start again whenever one before it gets smaller. */
#define LOOP(...) if (count_passes(NEW_COUNT(ONE_LOOP), 1, 0 __VA_ARGS__)) {} else
#define writes(...)
#define keeps(...)
#define lessens(...) + BY_NUMBER(__VA_ARGS__, PASSES_LEFT_4, PASSES_LEFT_3, PASSES_LEFT_2, PASSES_LEFT_1)(__VA_ARGS__)
#define PASSES_LEFT_1(a) (unsigned long long) (a)
#define PASSES_LEFT_2(a, b) (PASSES_LEFT_1(a) + 1) * (PASSES_LEFT_1(b) + 1)
#define PASSES_LEFT_3(a, b, c) PASSES_LEFT_2(a, b) * (PASSES_LEFT_1(c) + 1)
#define PASSES_LEFT_4(a, b, c, d) PASSES_LEFT_3(a, b, c) * (PASSES_LEFT_1(d) + 1)
#define moved(p, start) ((const char *) (p) - (const char *) (start))
#define heap_now 0

/* ---- Bytes ---- */

#define COUNT_COPY(n) NEW_COUNT(__builtin_choose_expr(__builtin_constant_p(n), (n), 1 << 20) <= 1024 ? FEW_BYTES : ONE_COPY)

static inline void
count_copied(LoopCount *here, size_t n)
{
	count_passes(here, (n + 15) / 16, (n + 15) / 16);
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
#define calloc(n, size) counted_calloc(COUNT_COPY((n) * (size)), n, size)
