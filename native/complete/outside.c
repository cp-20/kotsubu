/* The libraries for AVIF and HEIC can use files and a clock. Here is neither, and
 * without these functions, JavaScript would have to say so. Their types have to be those
 * of wasi/api.h: with others, the linker takes each call for one that never happens. */
#include <stdint.h>
#include "../contracts.h"

enum { NOT_THERE = 52 }; /* ENOSYS of WASI */

/* No file depends on it: av_writer() in avif.c gives a time of its own to each. */
uint16_t
__wasi_clock_time_get(uint32_t clock, uint64_t precision, uint64_t *time)
PROMISE(needs(object(time, sizeof(*time))) writes(*time))
{
	(void) clock;
	(void) precision;
	*time = 0;
	return 0;
}

uint16_t
__wasi_fd_read(int file, const void *parts, uint32_t count, uint32_t *size)
PROMISE(needs(object(size, sizeof(*size))) writes(*size))
{
	(void) file;
	(void) parts;
	(void) count;
	*size = 0;
	return NOT_THERE;
}

uint16_t
__wasi_fd_write(int file, const void *parts, uint32_t count, uint32_t *size)
PROMISE(needs(object(size, sizeof(*size))) writes(*size))
{
	return __wasi_fd_read(file, parts, count, size);
}

uint16_t
__wasi_fd_seek(int file, int64_t offset, uint8_t from, uint64_t *place)
PROMISE(needs(object(place, sizeof(*place))) writes(*place))
{
	(void) file;
	(void) offset;
	(void) from;
	*place = 0;
	return NOT_THERE;
}

uint16_t
__wasi_fd_close(int file)
PROMISE(needs(1) writes())
{
	(void) file;
	return NOT_THERE;
}

int
__syscall_unlinkat(int folder, intptr_t name, int flags)
PROMISE(needs(1) writes())
{
	(void) folder;
	(void) name;
	(void) flags;
	return -NOT_THERE;
}
