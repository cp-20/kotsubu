/* What a version that compact.sh makes with COVERAGE=1 has seen, for test/properties/seen.mjs. It gets a place behind everything
 * else in the memory, so that looking changes nothing. */
#include <emscripten.h>
#include <stddef.h>
#include <stdint.h>

/* With this name, the part of the library that writes files stays out. */
int __llvm_profile_runtime;

uint64_t __llvm_profile_get_size_for_buffer(void);
int __llvm_profile_write_buffer(char *buffer);

EMSCRIPTEN_KEEPALIVE size_t
seen_size(void)
{
	return __llvm_profile_get_size_for_buffer();
}

EMSCRIPTEN_KEEPALIVE int
seen_write(char *buffer)
{
	return __llvm_profile_write_buffer(buffer);
}
