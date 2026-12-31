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
/* Any place in the cache, and any pixel that came not long ago */
anything(any_place);
anything(any_recent);

#define FOLLOWS (followed && !steps.wrong)
/* The program is at this bit of this picture, and `count` pixels are there. */
#define STEPS_AT(p, bit, count) (steps.at == (bit) && steps.done == (count) && steps.w == (uint32_t) (p)->w && steps.all == (p)->all && steps.cache_bits == (p)->cache_bits)
/* any_old has the color of the picture, if it is one of the first `count` pixels. */
#define OLD_FOLLOWED(count) (any_old < 0 || (uint32_t) any_old >= (count) || its_color == picture[any_old])
#define IN_CACHE(p) (any_place >= 0 && any_place < CACHED_COLORS(p))
/* The caches are the same. After a single new pixel, the reader doesn't have that one in its cache yet. */
extern _Bool cache_says, one_says, places_say, ahead_says, green_says, recent_says;
#define CACHE_FOLLOWED(p) CLOSED(cache_says, !IN_CACHE(p) || (p)->cache[any_place] == steps_cache[STEP_CACHED + any_place])
#define NEW_COLOR picture[steps.done - 1]
#define HASHED(color, bits) HASH_PLACE(color, 32 - (bits))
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
#define CACHE_CHANGES ALSO(cache_says) ALSO(one_says) ALSO(places_say) ALSO(ahead_says)
#define STEPS_CHANGE steps HIDDEN(whole(steps_cache)) CACHE_CHANGES
/* The next pixel has this color, like the picture. */
#define NEXT_FOLLOWED(b, p, color) (!FOLLOWS || (STEPS_AT(p, (b)->at, (p)->done + 1) && steps.part == STEP_GREEN && (color) == picture[(p)->done] && CACHE_WITHOUT_ONE(p) && ((p)->cache_bits || CACHE_FOLLOWED(p))))
/* The reader has read a green symbol, which began at this bit. The program hasn't yet. */
#define SYMBOL_FOLLOWS(b, p, symbol, group, begin) (!FOLLOWS || (STEPS_BEGIN(p, begin) && \
	(symbol) < (uint32_t) ALPHABET(GREEN, CACHED_COLORS(p)) && TAKES(b, group, GREEN, begin, symbol, (b)->at)))
/* The same after a copy to the last `count` pixels in memory, when the program has taken i of them and the cache has these */
#define COPY_FOLLOWED(b, p, i, count_) (!FOLLOWS || (STEPS_AT(p, (b)->at, (p)->done - (count_) + (i)) && steps.part == ((i) < (count_) ? STEP_COPY : STEP_GREEN) && \
	((i) == (count_) || (steps.copied == (i) && steps.count == (count_))) && OLD_FOLLOWED(steps.done) && CACHE_FOLLOWED(p)))
/* What is known about the copy itself, which came from so many pixels before: each byte is the one of its source, and any_old has its_color, also as a whole. */
#define COPY_THERE(p, count, distance) (COPIES_OLD(SIMPLE, (p)->pixels, GONE(p), LAP_NOW(p), 4 * ((p)->at - (count)), 4 * ((p)->at - (count)), 4 * (count), 4 * (distance)) && \
	((p)->at - (count) < (distance) || !IS_COPIED(4 * ((p)->at - (count)), 4 * ((p)->at - (count) - (distance)), 4 * (count)) || (p)->pixels[any_pixel] == (p)->pixels[any_source]))
#define COPY_FACTS(p, count, distance) (((p)->at == (p)->done || (p)->at >= LONGEST_COPY + (count)) && (count) >= 1 && (count) <= LONGEST_COPY && (count) <= (p)->at && (distance) >= 1 && (distance) <= FARTHEST && (distance) <= (p)->done - (count) && \
	COPY_THERE(p, count, distance) && PIXELS_STAY(p) && \
	(any_old < 0 || (uint32_t) any_old < (p)->done - (count) || (uint32_t) any_old >= (p)->done || ((const uint32_t *) (p)->pixels)[(uint32_t) any_old - GONE(p)] == its_color))

/* ---- Loops ---- */

/* What no step changes */
#define STEPS_KEPT (steps.w == before(steps.w) && steps.all == before(steps.all) && steps.cache_bits == before(steps.cache_bits) && (!before(steps.wrong) || steps.wrong))
/* Nothing changes at all. */
#define STEPS_SAME (steps.done == before(steps.done) && steps.part == before(steps.part) && steps.copied == before(steps.copied) && steps.count == before(steps.count) && \
	steps.distance == before(steps.distance) && steps.wrong == before(steps.wrong))
/* The uncached four-channel loop stores G, R, B, A in consecutive bytes.
 * The program and the cache compare ARGB numbers. Keep the old bytes
 * of an unfinished pixel across a lookup or an input boundary. */
#define WHOLE_COLOR(v) (((v) & 0xffffu) << 8 | ((v) >> 16 & 255u) | ((v) & 0xff000000u))
#define WHOLE_PREFIX(v, part) (((v) & 255u) << 8 | ((part) >= BLUE ? ((v) >> 8 & 255u) << 16 : 0) | \
	((part) == ALPHA ? (v) >> 16 & 255u : 0))
#define WHOLE_PART(v, q) (steps.part == (q) && ((q) == GREEN || steps.color == WHOLE_PREFIX(v, q)))
#define WHOLE_WORD(pixels, out) (((const AnyWord *) ((pixels) + ((out) & ~3u)))->v)
#define LOOP_PART(pixels, style, out) ((style) == WHOLE_COLORS ? WHOLE_PART(WHOLE_WORD(pixels, out), (out) & 3) : steps.part == STEP_GREEN)
#define COLOR_READ(style, v) ((style) == WHOLE_COLORS ? WHOLE_COLOR(v) : (v))
#define COLOR_SHIFT(style, i) (((style) != WHOLE_COLORS || (i) == ALPHA ? (i) : (i) == BLUE ? 0u : (i) + 1u) * 8)

/* The color of any_old, if it's in front of the byte `noted`. Loops for green pixels only note that part. */
#define NOTED_COLOR(s, style) (ONE_BYTE(style) ? (s)->constant | (its_color & 255) << 8 : COLOR_READ(style, its_color))
#define NOTED_SAME(s, style, noted) (any_old < 0 || (uint32_t) any_old >= (s)->gone + (noted) / PIXEL_SIZE(style) || NOTED_COLOR(s, style) == picture[any_old])
/* The program is at this bit, and at the pixel that belongs to the byte `out`. */
#define LOOP_AT(s, style, bit, out) (steps.at == bits_before + (bit) && steps.done == (s)->gone + (out) / PIXEL_SIZE(style) && steps.w == (s)->w && steps.all == (s)->all && steps.cache_bits == (CACHED(style) ? HASH_BITS(s) : 0))
/* The cache of a loop. Its first place is behind another one, and a place where nobody has written has UNWRITTEN. The program has the color 0 there.
 * Any other color is where it belongs. The program has a cache of the same size: these facts stay closed when a function changes other numbers of the loop. */
#define HASH_BITS(s) (32 - (s)->cache_shift)
#define PLACE_HAS(cache, i) ((cache)[1 + (i)] == UNWRITTEN ? steps_cache[STEP_CACHED + (i)] == 0 : \
	steps_cache[STEP_CACHED + (i)] == (cache)[1 + (i)] && HASHED((cache)[1 + (i)], steps.cache_bits) == (uint32_t) (i))
#define ANY_IS_PLACE (any_place >= 0 && steps.cache_bits >= 0 && steps.cache_bits <= MOST_CACHE_BITS && any_place < 1 << steps.cache_bits)
#define PLACES_HAVE(cache) CLOSED(places_say, !ANY_IS_PLACE || PLACE_HAS(cache, any_place))
/* The same after the program has put a color into its cache, but the loop hasn't yet */
#define PLACES_AHEAD(cache, color) CLOSED(ahead_says, !ANY_IS_PLACE || ((uint32_t) any_place == HASHED(color, steps.cache_bits) ? steps_cache[STEP_CACHED + any_place] == (color) : PLACE_HAS(cache, any_place)))
/* Pixels from `fresh` on are still there. A copy of these changes nothing. */
#define IS_RECENT(back, count) (any_recent >= 0 && (uint32_t) any_recent < (count) && (count) - (uint32_t) any_recent <= (back))
/* A change in the extent of a recent run only changes the guard.
 * Its pixel, the hash and the slot depend on the physical cache. */
#define THESE_HAVE(s, cache, back, count) (!IS_RECENT(back, count) || CLOSED(recent_says, picture[any_recent] != UNWRITTEN && (cache)[1 + HASHED(picture[any_recent], HASH_BITS(s))] == picture[any_recent]))
/* There is at least one, if there are `count` pixels at all. After a lap, the first one can be in front of the memory. */
#define BACK_RIGHT(each, back, count) ((count) <= 1 << 28 && (back) % (each) == 0 && (back) / (each) <= (count) && ((count) == 0 || (back) / (each) >= 1))
#define RECENT_RIGHT(s, style, fresh, out) BACK_RIGHT(PIXEL_SIZE(style), (out) - (fresh), (s)->gone + (out) / PIXEL_SIZE(style))
#define RECENT_HAVE(s, style, cache, fresh, out) THESE_HAVE(s, cache, ((out) - (fresh)) / PIXEL_SIZE(style), (s)->gone + (out) / PIXEL_SIZE(style))
/* The loop stores just one byte. All other components of a cached
 * pixel have to be those of the constant color of the picture. */
#define GREEN_FULL(s, color) ((s)->constant | ((color) & 0xff00))
#define GREEN_SOURCE(s, cache, i) ((cache)[1 + (i)] == UNWRITTEN || (cache)[1 + (i)] == GREEN_FULL(s, (cache)[1 + (i)]))
/* This fact is about the physical cache and the fixed fields of
 * Symbols. Changes to the program's cache alone leave it in force.
 * green_place and remember_color open the fact at the chosen slot. */
#define GREEN_ALL(s, cache) CLOSED(green_says, any_place < 0 || HASH_BITS(s) > MOST_CACHE_BITS || \
	(uint32_t) any_place >= 1u << HASH_BITS(s) || GREEN_SOURCE(s, cache, any_place))

#define GREEN_CACHE(s, style, cache) ((style) != GREEN_AND_CACHE || GREEN_ALL(s, cache))
/* A zero slot can only occur when the constant channels of the
 * green loop are zero too. The other unused slots are sentinels. */
#define GREEN_SEED(p) ((p)->style != GREEN_AND_CACHE || !IN_CACHE(p) || (p)->cache[1 + any_place] == UNWRITTEN || !(p)->symbols.constant)

/* No pixel has the color UNWRITTEN itself. */
#define NONE_UNWRITTEN(count) (any_old < 0 || (uint32_t) any_old >= (count) || picture[any_old] != UNWRITTEN)
#define CACHE_FITS(s, style, cache, fresh, out) (!CACHED(style) || (GREEN_CACHE(s, style, cache) && PLACES_HAVE(cache) && RECENT_RIGHT(s, style, fresh, out) && RECENT_HAVE(s, style, cache, fresh, out) && NONE_UNWRITTEN((s)->gone + (out) / PIXEL_SIZE(style))))
/* These loops tell the program what they read. */
#define LOOP_TELLS(s, style) (!tables_lost && ((style) == ONLY_GREEN || (style) == WHOLE_COLORS ? (s)->green_room == GREEN_ROOM : CACHED(style) && (s)->all <= 1 << 28 && (s)->cache_shift < 32 && (s)->cache_shift >= 32 - MOST_CACHE_BITS && \
	(s)->green_room == GREEN_ROOM + (1 << HASH_BITS(s))))
/* Between two calls of a loop, nothing is new. */
#define LOOP_STATE_FOLLOWED(s, b, style, bit) (!FOLLOWS || (LOOP_TELLS(s, style) && LOOP_AT(s, style, bit, (s)->out) && LOOP_PART((b)->pixels, style, (s)->out) && NOTED_SAME(s, style, (s)->out) && CACHE_FITS(s, style, (b)->cache, (s)->fresh, (s)->out)))

/* A large picture is read with a loop, or with the simple function. These are the ones that tell the program what they read. */
#define IS_TOLD(style) ((style) == SIMPLE || (style) == ONLY_GREEN || (style) == WHOLE_COLORS || CACHED(style))
#define LARGE_COLOR(p) (HAS_GREEN(p) ? (p)->constant | (its_color & 255) << 8 : COLOR_READ((p)->style, its_color))
#define LARGE_FITS(p) (!CACHED((p)->style) || ((p)->symbols.cache_shift == 32 - (p)->cache_bits && GREEN_CACHE(&(p)->symbols, (p)->style, (p)->cache) && PLACES_HAVE((p)->cache) && BACK_RIGHT(PIXEL_SIZE((p)->style), PIXEL_SIZE((p)->style) * (p)->at - (p)->symbols.fresh, (p)->done) && \
	THESE_HAVE(&(p)->symbols, (p)->cache, (PIXEL_SIZE((p)->style) * (p)->at - (p)->symbols.fresh) / PIXEL_SIZE((p)->style), (p)->done) && NONE_UNWRITTEN((p)->done)))
#define PICTURE_FOLLOWED(b, p) ((p)->style == SIMPLE ? FOLLOWED(b, p) : !FOLLOWS || (IS_TOLD((p)->style) && STEPS_AT(p, (b)->at, (p)->done) && steps.part == STEP_GREEN && \
	(any_old < 0 || (uint32_t) any_old >= (p)->done || LARGE_COLOR(p) == picture[any_old]) && LARGE_FITS(p)))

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

/* And the next pixel of a copy. This is the color of the picture where it comes from. */
static inline void
follow_copied_color(uint32_t color)
{
	__CPROVER_assert(color == picture[steps.done - steps.distance], "the color comes from the picture");
	steps_copy(color, picture[steps.done]);
}

static inline void
follow_copied(void)
{
	follow_copied_color(picture[steps.done - steps.distance]);
}
