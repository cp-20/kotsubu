#pragma once
#include <stdbool.h>
#include <stddef.h>
#include "contracts.h"

/* Make the memory at least this large. Returns whether that worked. */
#if defined(OWN_GROWTH) || defined(CBMC)
bool grow_memory(size_t size)
PROMISE(needs(1) writes());
#else
/* The JavaScript of Emscripten has to know about it. */
int __real_emscripten_resize_heap(size_t size);
#define grow_memory __real_emscripten_resize_heap
#endif
