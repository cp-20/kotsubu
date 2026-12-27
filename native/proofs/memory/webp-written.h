/* The bytes of an animated WebP file that ../../webp.c writes, for its proofs.
 *
 * Each function says byte i of one part: webp_writes_canvas() what is in front of all other chunks, webp_writes_profile() the head of a
 * color profile, webp_writes_plays() the chunk in front of the frames, and webp_writes_frame() the 24 bytes in front of each payload.
 * In promises, the macro with the same bytes stands for each of them, because CBMC drops functions that only promises call.
 * lean.mjs translates these functions, and ../Spec/WebpWritten.lean proves that the definition reads such a file as exactly these frames. */
#pragma once

/* Byte i of a number whose first byte counts the least, and of a name of four letters */
#define WEBP_BYTE(v, i) ((v) >> (8 * (i)) & 255u)
#define WEBP_LETTER(a, b, c, d, i) ((i) == 0 ? (a) : (i) == 1 ? (b) : (i) == 2 ? (c) : (d))

#define WEBP_CANVAS(i, size, flags, w, h) ((i) < 4 ? WEBP_LETTER(82u, 73u, 70u, 70u, (i)) : (i) < 8 ? WEBP_BYTE((size) - 8, (i) - 4) : (i) < 12 ? WEBP_LETTER(87u, 69u, 66u, 80u, (i) - 8) \
	: (i) < 16 ? WEBP_LETTER(86u, 80u, 56u, 88u, (i) - 12) : (i) < 20 ? WEBP_BYTE(10u, (i) - 16) : (i) < 24 ? WEBP_BYTE((flags), (i) - 20) \
	: (i) < 27 ? WEBP_BYTE((w) - 1, (i) - 24) : WEBP_BYTE((h) - 1, (i) - 27))
static uint32_t
webp_writes_canvas(uint32_t i, uint32_t size, uint32_t flags, uint32_t w, uint32_t h)
{
	return WEBP_CANVAS(i, size, flags, w, h);
}

#define WEBP_PROFILE(i, size) ((i) < 4 ? WEBP_LETTER(73u, 67u, 67u, 80u, (i)) : WEBP_BYTE((size), (i) - 4))
static uint32_t
webp_writes_profile(uint32_t i, uint32_t size)
{
	return WEBP_PROFILE(i, size);
}

/* Zero loops are for ever. */
#define WEBP_PLAYS(i, background, loops) ((i) < 4 ? WEBP_LETTER(65u, 78u, 73u, 77u, (i)) : (i) < 8 ? WEBP_BYTE(6u, (i) - 4) : (i) < 12 ? WEBP_BYTE((background), (i) - 8) : WEBP_BYTE((loops), (i) - 12))
static uint32_t
webp_writes_plays(uint32_t i, uint32_t background, uint32_t loops)
{
	return WEBP_PLAYS(i, background, loops);
}

/* x and y are even. A frame lies over the last one, or it replaces that. */
#define WEBP_FRAME(i, x, y, w, h, time, over, size) ((i) < 4 ? WEBP_LETTER(65u, 78u, 77u, 70u, (i)) : (i) < 8 ? WEBP_BYTE(16 + (size), (i) - 4) : (i) < 11 ? WEBP_BYTE((x) / 2, (i) - 8) \
	: (i) < 14 ? WEBP_BYTE((y) / 2, (i) - 11) : (i) < 17 ? WEBP_BYTE((w) - 1, (i) - 14) : (i) < 20 ? WEBP_BYTE((h) - 1, (i) - 17) \
	: (i) < 23 ? WEBP_BYTE((time), (i) - 20) : (over) ? 0u : 2u)
static uint32_t
webp_writes_frame(uint32_t i, uint32_t x, uint32_t y, uint32_t w, uint32_t h, uint32_t time, uint32_t over, uint32_t size)
{
	return WEBP_FRAME(i, x, y, w, h, time, over, size);
}
