#include "checksums.h"

/* The remainders of all values of four bits */
static const uint32_t remainder[16] = {
	0x00000000, 0x1db71064, 0x3b6e20c8, 0x26d930ac, 0x76dc4190, 0x6b6b51f4, 0x4db26158, 0x5005713c,
	0xedb88320, 0xf00f9344, 0xd6d6a3e8, 0xcb61b38c, 0x9b64c2b0, 0x86d3d2d4, 0xa00ae278, 0xbdbdf21c,
};

uint32_t
crc_of(uint32_t crc, const uint8_t *data, size_t n)
{
	crc = ~crc;
	for (size_t i = 0; i < n; i++) {
		crc ^= data[i];
		crc = crc >> 4 ^ remainder[crc & 15];
		crc = crc >> 4 ^ remainder[crc & 15];
	}
	return ~crc;
}

/* After so many bytes, the sums could get larger than 32 bits. */
enum { ADLER = 65521, ADLER_PART = 5552 };

uint32_t
adler_of(uint32_t adler, const uint8_t *data, size_t n)
{
	uint32_t a = adler & 65535, b = adler >> 16;
	for (size_t i = 0; i < n;) {
		const size_t end = n - i < ADLER_PART ? n : i + ADLER_PART;
		for (; i < end; i++) {
			a += data[i];
			b += a;
		}
		a %= ADLER;
		b %= ADLER;
	}
	return b << 16 | a;
}
