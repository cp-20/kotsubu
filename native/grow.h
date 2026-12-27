#pragma once
#include <stdbool.h>
#include <stddef.h>
#include "contracts.h"

/* Make the memory at least this large. Returns whether that worked. */
#ifdef EMSCRIPTEN_JAVASCRIPT
/* It has to know about it. */
int __real_emscripten_resize_heap(size_t size);
#define grow_memory __real_emscripten_resize_heap
#else
bool grow_memory(size_t size)
PROMISE(needs(1) writes());
#endif
