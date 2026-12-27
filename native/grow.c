/* How the memory of raster.wasm grows. The other modules, and the versions for
 * tests, leave this to the JavaScript of Emscripten. */
#include "grow.h"

enum { PAGE = 65536 };

#ifdef CBMC
/* The compiler knows these. For the proof, they are in proofs/memory/library/c.c. */
size_t __builtin_wasm_memory_size(int memory);
size_t __builtin_wasm_memory_grow(int memory, size_t pages);
#endif

static bool
add_pages(size_t count)
{
	return __builtin_wasm_memory_grow(0, count) != (size_t) -1;
}

/* JavaScript needs new views of the memory each time. So take a fifth more than
 * there is, or as much of that as the limit allows. */
bool
grow_memory(size_t size)
{
	const size_t pages = __builtin_wasm_memory_size(0);
	const size_t needed = size / PAGE + (size % PAGE > 0);
	const size_t missing = needed > pages ? needed - pages : 0;
	for (size_t more = pages / 5; more > missing; more /= 2)
		LOOP(writes(more) lessens(more)) {
			if (add_pages(more))
				return true;
		}
	return add_pages(missing);
}
