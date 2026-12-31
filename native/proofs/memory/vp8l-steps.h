/* What the symbols of a lossless WebP picture say (RFC 9649, 3.6 and 3.7.2.3), for the proofs of ../../vp8l-picture.c and
 * ../../vp8l-symbols.c.
 *
 * Each step takes one codeword, or one pixel of a copy. lean.mjs translates it, and ../Spec/Vp8lSteps.lean proves
 * that it does the same as readNext in ../Spec/Vp8l.lean. The readers call it for each symbol that they read. The compiler
 * doesn't see that, and nothing else changes these variables.
 *
 * This program makes no picture. It compares any picture with the file: `wrong` says that they aren't the same. If they
 * are, the proofs show that the memory of the reader has the pixels of that picture. The definition in Lean gives one for
 * each valid file, and Lean proves that nothing is wrong with it. */
#pragma once

/* What the next codeword is for. The first four are the numbers of the codes. Behind STEP_DISTANCE no codeword follows, but the
 * next pixel of a copy. */
enum { STEP_GREEN, STEP_RED, STEP_BLUE, STEP_ALPHA, STEP_DISTANCE, STEP_COPY };

static struct {
	uint32_t at;                 /* the next bit */
	uint32_t w, all;             /* how many columns, and pixels */
	uint32_t done, x, y;         /* so many pixels are there, and the place of the next one */
	int cache_bits;              /* 0 without a cache */
	int part;                    /* STEP_GREEN and so on */
	uint32_t color;              /* its parts so far */
	uint32_t count, copied;      /* of a copy: how many pixels it has, and how many of them are there */
	uint32_t distance;           /* and how far in front of it they come from */
	int wrong;
} steps;
/* The color in the cache for each symbol, as a number with alpha, red, green and blue from the highest bits on. The first 280
 * symbols are for something else. */
enum { STEP_CACHED = 256 + 24 };
static uint32_t steps_cache[STEP_CACHED + (1 << 11)];

/* How many bits follow this symbol for a length or distance */
static uint32_t
steps_extra(uint32_t number)
{
	return number < 4 ? 0 : (number - 2) >> 1;
}

/* The length or distance that begins with it */
static uint32_t
steps_number(uint32_t number, uint32_t bits)
{
	const uint32_t extra = steps_extra(number);
	return (number < 4 ? number + 1 : ((2 + (number & 1)) << extra) + 1) + (bits & ((1u << extra) - 1));
}

static void
steps_begin(uint32_t at, uint32_t w, uint32_t all, int cache_bits)
{
	steps.at = at;
	steps.w = w;
	steps.all = all;
	steps.done = 0;
	steps.x = 0;
	steps.y = 0;
	steps.cache_bits = cache_bits;
	steps.part = STEP_GREEN;
	steps.color = 0;
	steps.count = 0;
	steps.copied = 0;
	steps.distance = 0;
	steps.wrong = 0;
}

/* The place of a color in a cache with so many bits. The proofs of a reader can put any function there, see HASH_PLACE() in ../../vp8l-symbols.h. */
#define FILE_PLACE(color, bits) (color * 0x1e35a7bdu >> (32 - bits))
#ifndef STEP_PLACE
#define STEP_PLACE(color, bits) FILE_PLACE(color, bits)
#endif

/* The next pixel has this color. The picture has the color `there`. */
static void
steps_push(uint32_t color, uint32_t there)
{
	if (color != there || steps.done >= steps.all)
		steps.wrong = 1;
	if (steps.cache_bits)
		steps_cache[STEP_CACHED + STEP_PLACE(color, steps.cache_bits)] = color;
	steps.done++;
	steps.x++;
	if (steps.x == steps.w) {
		steps.x = 0;
		steps.y++;
	}
}

/* The codeword for a green part, a length or a place in the cache. `behind` has the bits behind it. */
static void
steps_green(uint32_t symbol, uint32_t behind, uint32_t there)
{
	if (symbol < 256) {
		steps.color = symbol << 8;
		steps.part = STEP_RED;
	}
	else if (symbol < STEP_CACHED) {
		steps.count = steps_number(symbol % 256, behind);
		steps.copied = 0;
		steps.at += steps_extra(symbol % 256);
		steps.part = STEP_DISTANCE;
	}
	else
		steps_push(steps_cache[symbol], there);
}

/* The codeword for a distance. `near` is how far away the nearby pixel with this number is. */
static void
steps_distance(uint32_t symbol, uint32_t behind, uint32_t near)
{
	const uint32_t number = steps_number(symbol, behind);
	steps.distance = number > 120 ? number - 120 : near;
	steps.at += steps_extra(symbol);
	steps.part = STEP_COPY;
	if (steps.distance > steps.done || steps.done + steps.count > steps.all)
		steps.wrong = 1;
}

/* A codeword with this symbol and so many bits */
static void
steps_symbol(uint32_t symbol, uint32_t size, uint32_t behind, uint32_t there, uint32_t near)
{
	steps.at += size;
	if (steps.part == STEP_GREEN)
		steps_green(symbol, behind, there);
	else if (steps.part == STEP_RED) {
		steps.color |= symbol << 16;
		steps.part = STEP_BLUE;
	}
	else if (steps.part == STEP_BLUE) {
		steps.color |= symbol;
		steps.part = STEP_ALPHA;
	}
	else if (steps.part == STEP_ALPHA) {
		steps_push(steps.color | symbol << 24, there);
		steps.part = STEP_GREEN;
	}
	else
		steps_distance(symbol, behind, near);
}

/* One pixel of a copy. The picture has the color `source` where it comes from. */
static void
steps_copy(uint32_t source, uint32_t there)
{
	steps_push(source, there);
	steps.copied++;
	if (steps.copied == steps.count)
		steps.part = STEP_GREEN;
}
