/* The orientation in EXIF data, for the proof of ../../exif.c.
 *
 * Each function is one step. exif_orientation() decides the same at each of them, and lean.mjs translates this file to
 * ../Spec/ExifFollowed.lean. ../Spec/ExifSame.lean proves with it that the result is that of the definition. */
#pragma once
#include <stdint.h>

/* A number with four or two bytes, whose first one counts the most if it is `large` */
static uint32_t
exif_says_four(const uint8_t *p, uint32_t large)
{
	return large ? 16777216u * p[0] + 65536u * p[1] + 256u * p[2] + p[3] : 16777216u * p[3] + 65536u * p[2] + 256u * p[1] + p[0];
}

static uint32_t
exif_says_two(const uint8_t *p, uint32_t large)
{
	return large ? 256u * p[0] + p[1] : 256u * p[1] + p[0];
}

/* How many bytes are in front of the TIFF file: "Exif" and two zeros */
static uint32_t
exif_says_skips(const uint8_t *data, uint32_t n)
{
	return n >= 6 && exif_says_four(data, 1) == 0x45786966 && !data[4] && !data[5] ? 6 : 0;
}

/* The order of the bytes in all numbers: 1 if the first one counts the most, 2 if it counts the least, and 0 if this is no TIFF file */
static uint32_t
exif_says_order(const uint8_t *data, uint32_t n)
{
	return n < 8 ? 0 : exif_says_four(data, 1) == 0x4d4d002a ? 1 : exif_says_four(data, 1) == 0x49492a00 ? 2 : 0;
}

/* The place of the first directory, if the number of its entries is there, or n */
static uint32_t
exif_says_directory(const uint8_t *data, uint32_t n, uint32_t large)
{
	return exif_says_four(data + 4, large) <= n - 2 ? exif_says_four(data + 4, large) : n;
}

/* The orientation in this entry, or 0 if it has something else */
static uint32_t
exif_says_entry(const uint8_t *tag, uint32_t large)
{
	const uint32_t value = exif_says_two(tag + 8, large);
	return exif_says_two(tag, large) == 0x112 && exif_says_two(tag + 2, large) == 3 && exif_says_four(tag + 4, large) == 1 ?
		value >= 1 && value <= 8 ? value : 1 : 0;
}
