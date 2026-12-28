/* Where the reader of a lossless picture calls the program in vp8l-steps.h, for the proofs of ../../vp8l-picture.c.
 *
 * The program compares any picture with the file. As long as nothing is wrong, the reader and the program are at the same bit and the same
 * pixel, each pixel that the reader has written has the color of the picture, and the cache has the same colors. */
#pragma once
#include "vp8l-steps.h"

/* Any picture: the color of each pixel. Nobody writes it. */
static uint32_t picture[__CPROVER_constant_infinity_uint];
/* Whether the program runs next to the reader. It stops if tables are lost, see vp8l-symbols.h. */
static _Bool followed;
/* A loop counts its bits from another place on, which is this one. */
static uint32_t bits_before;
/* Any place in the cache */
anything(any_place);

#define FOLLOWS (followed && !steps.wrong)
/* The program is at this bit of this picture, and `count` pixels are there. */
#define STEPS_AT(p, bit, count) (steps.at == (bit) && steps.done == (count) && steps.w == (uint32_t) (p)->w && steps.all == (p)->all && steps.cache_bits == (p)->cache_bits)
/* any_old has the color of the picture, if it is one of the first `count` pixels. */
#define OLD_FOLLOWED(count) (any_old < 0 || (uint32_t) any_old >= (count) || its_color == picture[any_old])
#define IN_CACHE(p) (any_place >= 0 && any_place < CACHED_COLORS(p))
/* The caches are the same. After a single new pixel, the reader doesn't have that one in its cache yet. */
extern _Bool cache_says, one_says;
#define CACHE_FOLLOWED(p) CLOSED(cache_says, !IN_CACHE(p) || (p)->cache[any_place] == steps_cache[STEP_CACHED + any_place])
#define NEW_COLOR picture[steps.done - 1]
#define HASHED(color, bits) ((uint32_t) (color) * 0x1e35a7bdu >> (32 - (bits)))
#define CACHE_WITHOUT_ONE(p) CLOSED(one_says, !IN_CACHE(p) || steps_cache[STEP_CACHED + any_place] == ((uint32_t) any_place == HASHED(NEW_COLOR, (p)->cache_bits) ? NEW_COLOR : (p)->cache[any_place]))
#define FOLLOWED(b, p) (!FOLLOWS || (STEPS_AT(p, (b)->at, (p)->done) && steps.part == STEP_GREEN && OLD_FOLLOWED((p)->done) && CACHE_FOLLOWED(p)))
/* The same after a single new pixel, before the reader writes it to its cache */
#define LAST_PIXEL(p) ((const uint32_t *) (p)->pixels)[(p)->at - 1]
#define ONE_FOLLOWED(b, p) (!FOLLOWS || (STEPS_AT(p, (b)->at, (p)->done) && steps.part == STEP_GREEN && OLD_FOLLOWED((p)->done) && LAST_PIXEL(p) == NEW_COLOR && CACHE_WITHOUT_ONE(p)))
/* The codeword for this part of a color in this group begins at the bit `from`. It has this symbol, and ends at `to`. */
#define TAKES(b, group, part, from, symbol, to) ((to) - (from) <= 15 && CODEWORD(CODE_OF(group, part), bits_from(b, from)) == ((uint32_t) (symbol) << 4 | ((to) - (from))))
/* The number that begins with this prefix, and has its other bits from `from` on */
#define EXTRA_BITS_OF(prefix) ((prefix) < 4 ? 0 : ((prefix) - 2) >> 1 & 31)
#define NUMBER_WITH(b, prefix, from) ((prefix) < 4 ? (prefix) + 1 : ((2 + ((prefix) & 1)) << EXTRA_BITS_OF(prefix)) + ((uint32_t) bits_from(b, from) & ((1u << EXTRA_BITS_OF(prefix)) - 1)) + 1)
/* The program is where the next pixel begins with a green symbol. */
#define STEPS_BEGIN(p, bit) (STEPS_AT(p, bit, (p)->done) && steps.part == STEP_GREEN && OLD_FOLLOWED((p)->done) && CACHE_FOLLOWED(p))
/* What is needed to follow the reader to the next pixel, and what else doesn't change then */
#define STEPS_NEED(b, p) (object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)) && (p)->cache_bits >= 0 && (p)->cache_bits <= MOST_CACHE_BITS && \
	(p)->w >= 1 && (p)->w <= VP8L_MOST_SIDE && (p)->all <= 1 << 30 && (p)->done < (p)->all && ((p)->cache_bits == 0 || object((p)->cache, 4 * CACHE_ENTRIES)))
#define CACHE_CHANGES ALSO(cache_says) ALSO(one_says)
#define STEPS_CHANGE steps HIDDEN(whole(steps_cache)) CACHE_CHANGES
/* The next pixel has this color, like the picture. */
#define NEXT_FOLLOWED(b, p, color) (!FOLLOWS || (STEPS_AT(p, (b)->at, (p)->done + 1) && steps.part == STEP_GREEN && (color) == picture[(p)->done] && CACHE_WITHOUT_ONE(p) && ((p)->cache_bits || CACHE_FOLLOWED(p))))
/* The reader has read a green symbol, which began at this bit. The program hasn't yet. */
#define SYMBOL_FOLLOWS(b, p, symbol, group, begin) (!FOLLOWS || (STEPS_BEGIN(p, begin) && \
	(symbol) < (uint32_t) ALPHABET(GREEN, CACHED_COLORS(p)) && TAKES(b, group, GREEN, begin, symbol, (b)->at)))
/* The same after a copy to the last `count` pixels in memory, when the program has taken i of them and the cache has these */
#define COPY_FOLLOWED(b, p, i, count) (!FOLLOWS || (STEPS_AT(p, (b)->at, (p)->done - (count) + (i)) && steps.part == ((i) < (count) ? STEP_COPY : STEP_GREEN) && \
	((i) == (count) || (steps.copied == (i) && steps.count == (count))) && OLD_FOLLOWED(steps.done) && CACHE_FOLLOWED(p)))
/* What is known about the copy itself, which came from so many pixels before: each byte is the one of its source, and any_old has its_color, also as a whole. */
#define COPY_THERE(p, count, distance) (COPIES_OLD(SIMPLE, (p)->pixels, GONE(p), LAP_NOW(p), 4 * ((p)->at - (count)), 4 * ((p)->at - (count)), 4 * (count), 4 * (distance)) && \
	((p)->at - (count) < (distance) || !IS_COPIED(4 * ((p)->at - (count)), 4 * ((p)->at - (count) - (distance)), 4 * (count)) || (p)->pixels[any_pixel] == (p)->pixels[any_source]))
#define COPY_FACTS(p, count, distance) (((p)->at == (p)->done || (p)->at >= LONGEST_COPY + (count)) && (count) >= 1 && (count) <= LONGEST_COPY && (count) <= (p)->at && (distance) >= 1 && (distance) <= FARTHEST && (distance) <= (p)->done - (count) && \
	COPY_THERE(p, count, distance) && PIXELS_STAY(p) && \
	(any_old < 0 || (uint32_t) any_old < (p)->done - (count) || (uint32_t) any_old >= (p)->done || ((const uint32_t *) (p)->pixels)[(uint32_t) any_old - GONE(p)] == its_color))

/* ---- Loops ---- */

/* What no step changes */
#define STEPS_KEPT (steps.w == before(steps.w) && steps.all == before(steps.all) && steps.cache_bits == before(steps.cache_bits) && (!before(steps.wrong) || steps.wrong))
/* The color of any_old, if it's in front of the byte `noted`. Loops for green pixels only note that part. */
#define NOTED_COLOR(s, style) (ONE_BYTE(style) ? (s)->constant | (its_color & 255) << 8 : its_color)
#define NOTED_SAME(s, style, noted) (any_old < 0 || (uint32_t) any_old >= (s)->gone + (noted) / PIXEL_SIZE(style) || NOTED_COLOR(s, style) == picture[any_old])
/* The program is at this bit, and at the pixel that belongs to the byte `out`. */
#define LOOP_AT(s, style, bit, out) (steps.at == bits_before + (bit) && steps.done == (s)->gone + (out) / PIXEL_SIZE(style) && steps.w == (s)->w && steps.all == (s)->all && steps.cache_bits == 0)
/* Between two calls of a loop, nothing is new. So far, only the loop for green pixels without a cache tells the program what it reads. */
#define LOOP_STATE_FOLLOWED(s, style, bit) (!FOLLOWS || ((style) == ONLY_GREEN && !tables_lost && (s)->green_room == GREEN_ROOM && LOOP_AT(s, style, bit, (s)->out) && steps.part == STEP_GREEN && NOTED_SAME(s, style, (s)->out)))

/* A large picture is read with a loop, or with the simple function. These are the ones that tell the program what they read. */
#define IS_TOLD(style) ((style) == SIMPLE || (style) == ONLY_GREEN)
#define GREEN_FOLLOWED(p) (any_old < 0 || (uint32_t) any_old >= (p)->done || ((p)->constant | (its_color & 255) << 8) == picture[any_old])
#define PICTURE_FOLLOWED(b, p) ((p)->style == SIMPLE ? FOLLOWED(b, p) : !FOLLOWS || ((p)->style == ONLY_GREEN && STEPS_AT(p, (b)->at, (p)->done) && steps.part == STEP_GREEN && GREEN_FOLLOWED(p)))

/* The program begins with the first pixel. */
static inline void
begin_following(uint32_t at, uint32_t w, uint32_t all, int cache_bits)
{
	__CPROVER_array_set(steps_cache, 0);
	steps_begin(at, w, all, cache_bits);
	followed = 1;
}

/* A loop gets data that begins at this bit. */
static inline void
count_from(uint32_t bit)
{
	bits_before = bit;
}

static inline void
stop_following(void)
{
	followed = 0;
}

/* The program takes this codeword, which belongs to this part of a color. The reader has found it at the same bit. `behind` are the bits
 * that follow it. */
static inline void
follow_entry(uint32_t at, int part, uint32_t entry, uint32_t behind)
{
	if (!FOLLOWS)
		return;
	__CPROVER_assert(steps.at == at && steps.part == part, "the program is at this codeword, too");
	const uint32_t symbol = entry >> 4;
	steps_symbol(symbol, entry & 15, behind, picture[steps.done], part == DISTANCE ? DISTANCE_OF(steps_number(symbol, behind), (int) steps.w) : 0);
}

/* The same for the codeword of this group */
static inline void
follow_codeword(const Vp8lBits *b, uint32_t at, int part, uint32_t group)
{
	const uint32_t entry = CODEWORD(CODE_OF(group, part), bits_from(b, at));
	follow_entry(at, part, entry, part == GREEN || part == DISTANCE ? bits_from(b, at + (entry & 15)) : 0);
}

/* And the next pixel of a copy */
static inline void
follow_copied(void)
{
	steps_copy(picture[steps.done - steps.distance], picture[steps.done]);
}
