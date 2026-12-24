/* The two checksums in PNG files. Both continue with the result for the data
 * before, so parts can follow each other. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"

/* CRC-32 for the type and the data of a chunk. It starts with 0. */
uint32_t crc_of(uint32_t crc, const uint8_t *data, size_t n)
PROMISE(
	needs(n <= INT32_MAX && object(data, n))
	writes()
);

/* Adler-32 for the data that was compressed. It starts with 1. */
uint32_t adler_of(uint32_t adler, const uint8_t *data, size_t n)
PROMISE(
	needs(n <= INT32_MAX && object(data, n))
	writes()
);
