/* Numbers in files */
#pragma once
#include <stdint.h>

static inline unsigned
big16(const uint8_t *p)
{
	return p[0] << 8 | p[1];
}

static inline uint32_t
big32(const uint8_t *p)
{
	return (uint32_t) big16(p) << 16 | big16(p + 2);
}

static inline unsigned
little16(const uint8_t *p)
{
	return p[1] << 8 | p[0];
}

static inline uint32_t
little32(const uint8_t *p)
{
	return (uint32_t) little16(p + 2) << 16 | little16(p);
}

static inline void
put_big32(uint8_t *p, uint32_t v)
{
	p[0] = v >> 24;
	p[1] = v >> 16;
	p[2] = v >> 8;
	p[3] = v;
}
