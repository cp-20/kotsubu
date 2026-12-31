/* The same as vp8l-loops.h for copies: the program takes one pixel after the other. ../../vp8l-symbols.c includes this in front of the functions
 * for its cache. */
#pragma once

/* The color of a pixel in the memory of a loop */
#define LOOP_COLOR(s, style, pixels, i) (ONE_BYTE(style) ? (s)->constant | (uint32_t) (pixels)[i] << 8 : COLOR_READ(style, ((const AnyWord *) ((pixels) + 4 * (i)))->v))
/* Any pixel from the byte `noted` up to `out` has the color of the picture, see NOTED_SAME() for those in front of it. */
#define NEW_SAME(s, style, pixels, noted, out) (any_old < 0 || (uint32_t) any_old < (s)->gone + (noted) / PIXEL_SIZE(style) || (uint32_t) any_old >= (s)->gone + (out) / PIXEL_SIZE(style) || \
	LOOP_COLOR(s, style, pixels, (uint32_t) any_old - (s)->gone) == picture[any_old])
/* The copy has so many pixels, and comes from so many in front of it. */
#define COPY_NUMBERS(s, style, out, count, distance) (GONE_RIGHT(style, (s)->gone, (s)->lap, out) && (s)->end <= 1 << 28 && (s)->lap <= 1 << 24 && (out) % PIXEL_SIZE(style) == 0 && (count) >= 1 && (count) <= LONGEST_COPY && \
	(out) <= (s)->end && PIXEL_SIZE(style) * (count) <= (s)->end - (out) && (distance) >= 1 && (distance) <= FARTHEST && (distance) <= (s)->gone + (out) / PIXEL_SIZE(style))
/* A copy was put at the byte `out`, and nothing was new in front of it. Each byte is the one of its source: an old pixel, or one of the same copy. */
#define LOOP_COPIED(s, pixels, style, out, count, distance) (object(s, sizeof(Symbols)) && object(pixels, PIXELS_ROOM(s) + BYTES_BEHIND) && COPY_SAYS(s, pixels, style, out, count, distance))
#define COPY_SAYS(s, pixels, style, out, count, distance) (COPY_NUMBERS(s, style, out, count, distance) && \
	COPIES_OLD(style, pixels, (s)->gone, (s)->lap, out, out, PIXEL_SIZE(style) * (count), PIXEL_SIZE(style) * (distance)) && \
	(PIXEL_SIZE(style) * (distance) > (out) || any_pixel < 0 || any_source < 0 || (uint32_t) any_pixel < (out) || (uint32_t) any_pixel - (out) >= PIXEL_SIZE(style) * (count) || \
		(uint32_t) any_source != (uint32_t) any_pixel - PIXEL_SIZE(style) * (distance) || (pixels)[any_pixel] == (pixels)[any_source]) && NOTED_SAME(s, style, out))
/* This byte of a pixel is that of the color. If a pixel has only one, it has the whole color. */
#define HAS_BYTE(s, style, byte, color, channel) (ONE_BYTE(style) ? ((s)->constant | (uint32_t) (byte) << 8) == (color) : (byte) == (uint8_t) ((color) >> COLOR_SHIFT(style, channel)))
/* So each byte of the i-th pixel is the one of the picture where the copy comes from. */
/* Proof: choose; separate */
static void
loop_copy_byte(const Symbols *s, const uint8_t *pixels, Style style, uint32_t out, uint32_t i, uint32_t channel, uint32_t count, uint32_t distance)
PROMISE(
	needs(LOOP_COPIED(s, pixels, style, out, count, distance) && i < count && channel < PIXEL_SIZE(style))
	needs(choose(any_old, s->gone + out / PIXEL_SIZE(style) + i - distance) && choose(any_channel, channel) && choose(any_pixel, out + PIXEL_SIZE(style) * i + channel))
	needs(choose(any_source, out + PIXEL_SIZE(style) * i + channel - PIXEL_SIZE(style) * distance + (PIXEL_SIZE(style) * distance > out ? s->lap : 0)))
	needs(NEW_SAME(s, style, pixels, out, out + PIXEL_SIZE(style) * i))
	writes()
	gives(HAS_BYTE(s, style, pixels[out + PIXEL_SIZE(style) * i + channel], picture[s->gone + out / PIXEL_SIZE(style) + i - distance], channel))
)
{
	(void) s, (void) pixels, (void) style, (void) out, (void) i, (void) channel, (void) count, (void) distance;
}
/* Proof: separate */
static void
loop_copy_known(const Symbols *s, const uint8_t *pixels, Style style, uint32_t out, uint32_t i, uint32_t count, uint32_t distance)
PROMISE(
	needs(LOOP_COPIED(s, pixels, style, out, count, distance) && i < count && NEW_SAME(s, style, pixels, out, out + PIXEL_SIZE(style) * i))
	writes()
	gives(LOOP_COLOR(s, style, pixels, out / PIXEL_SIZE(style) + i) == picture[s->gone + out / PIXEL_SIZE(style) + i - distance])
)
{
	loop_copy_byte(s, pixels, style, out, i, 0, count, distance);
	if (ONE_BYTE(style))
		return;
	loop_copy_byte(s, pixels, style, out, i, 1, count, distance);
	loop_copy_byte(s, pixels, style, out, i, 2, count, distance);
	loop_copy_byte(s, pixels, style, out, i, 3, count, distance);
}

/* The program has taken i pixels of the copy. */
#define COPY_AT(s, style, out, i, count_, distance_) (steps.done == (s)->gone + (out) / PIXEL_SIZE(style) + (i) && steps.part == ((i) < (count_) ? STEP_COPY : STEP_GREEN) && \
	((i) == (count_) || (steps.copied == (i) && steps.count == (count_) && steps.distance == (distance_))))
#define STEPS_ENTERED (steps.at == entered(steps.at) && steps.w == entered(steps.w) && steps.all == entered(steps.all) && steps.cache_bits == entered(steps.cache_bits) && (!entered(steps.wrong) || steps.wrong))
/* The program takes all pixels of a copy without a cache. */
/* Proof: separate; batch 16 */
static void
loop_copy(const Symbols *s, const uint8_t *pixels, Style style, uint32_t out, uint32_t count, uint32_t distance)
PROMISE(
	needs(!FOLLOWS || (LOOP_COPIED(s, pixels, style, out, count, distance) && steps.cache_bits == 0 && COPY_AT(s, style, out, 0, count, distance)))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || (steps.at == before(steps.at) && COPY_AT(s, style, out, count, count, distance) && NEW_SAME(s, style, pixels, out, out + PIXEL_SIZE(style) * count))))
)
{
	for (uint32_t i = 0; i < count && FOLLOWS; i++)
	LOOP(
		writes(i, STEPS_CHANGE)
		keeps(i <= count && STEPS_ENTERED && (!FOLLOWS || (COPY_AT(s, style, out, i, count, distance) && NEW_SAME(s, style, pixels, out, out + PIXEL_SIZE(style) * i))))
		lessens(count - i)
	)
	{
		loop_copy_known(s, pixels, style, out, i, count, distance);
		follow_copied();
	}
}

/* ---- With a cache ---- */

#define CACHE_THERE(s, cache) (object(cache, 4 * CACHE_ENTRIES) && (s)->cache_shift < 32 && (s)->cache_shift >= 32 - MOST_CACHE_BITS)
/* What is true for any place is true for this one. */
/* Proof: choose */
static void
place_there(const Symbols *s, const uint32_t *cache, uint32_t i)
PROMISE(
	needs(object(s, sizeof(Symbols)) && CACHE_THERE(s, cache) && steps.cache_bits == HASH_BITS(s) && i < 1u << HASH_BITS(s) && choose(any_place, i) && PLACES_HAVE(cache))
	writes()
	gives(PLACE_HAS(cache, i))
)
{
	(void) s, (void) cache, (void) i;
}
/* The same for a pixel that came not long ago, */
/* Proof: choose */
static void
recent_there(const Symbols *s, Style style, const uint32_t *cache, uint32_t fresh, uint32_t out, uint32_t pixel)
PROMISE(
	needs(object(s, sizeof(Symbols)) && CACHE_THERE(s, cache) && s->gone <= 1 << 30 && out <= 1 << 28 && choose(any_recent, pixel) && RECENT_HAVE(s, style, cache, fresh, out))
	needs(pixel < s->gone + out / PIXEL_SIZE(style) && s->gone + out / PIXEL_SIZE(style) - pixel <= (out - fresh) / PIXEL_SIZE(style))
	writes()
	gives(picture[pixel] != UNWRITTEN && cache[1 + HASHED(picture[pixel], HASH_BITS(s))] == picture[pixel])
)
{
	(void) s, (void) style, (void) cache, (void) fresh, (void) out, (void) pixel;
}
/* and for any other */
/* Proof: choose */
static void
never_unwritten(uint32_t count, uint32_t pixel)
PROMISE(needs(count <= 1u << 31 && pixel < count && choose(any_old, pixel) && NONE_UNWRITTEN(count)) writes() gives(picture[pixel] != UNWRITTEN))
{
	(void) count, (void) pixel;
}

/* What else is known while the program takes the pixels of a copy: they are in the picture, and the cache of the loop has the first i ones. */
#define COPY_CACHED(s, cache, pixels, style, fresh, out, i) (steps.cache_bits == HASH_BITS(s) && steps.all <= 1 << 28 && NEW_SAME(s, style, pixels, out, (out) + PIXEL_SIZE(style) * (i)) && CACHE_FITS(s, style, cache, fresh, (out) + PIXEL_SIZE(style) * (i)))
#define COPY_STEP_NEEDS(s, cache, style, fresh, at, distance_) \
	needs(object(s, sizeof(Symbols)) && CACHE_THERE(s, cache) && CACHED(style) && s->gone <= 1 << 30 && at <= 1 << 28 && at % PIXEL_SIZE(style) == 0 && FOLLOWS && steps.part == STEP_COPY) \
	needs(steps.done == s->gone + at / PIXEL_SIZE(style) && steps.distance == (distance_) && (distance_) >= 1 && (distance_) <= steps.done && steps.cache_bits == HASH_BITS(s) && steps.copied < steps.count && steps.count <= LONGEST_COPY && steps.all <= 1 << 28) \
	needs(PLACES_HAVE(cache) && RECENT_HAVE(s, style, cache, fresh, at) && RECENT_RIGHT(s, style, fresh, at))
#define COPY_STEP_GIVES \
	gives(STEPS_KEPT && steps.at == before(steps.at) && steps.done == before(steps.done) + 1 && steps.count == before(steps.count) && steps.distance == before(steps.distance)) \
	gives(!FOLLOWS || before(steps.done) < steps.all) \
	gives(steps.copied == before(steps.copied) + 1 && steps.part == (steps.copied == steps.count ? STEP_GREEN : STEP_COPY))
/* The program takes a pixel whose color the cache of the loop has already. */
/* Proof: separate */
static void
loop_hit(const Symbols *s, const uint32_t *cache, Style style, uint32_t fresh, uint32_t at, uint32_t distance, uint32_t color)
PROMISE(
	COPY_STEP_NEEDS(s, cache, style, fresh, at, distance)
	needs(color != UNWRITTEN && picture[steps.done - distance] == color && cache[1 + HASHED(color, HASH_BITS(s))] == color)
	writes(STEPS_CHANGE)
	COPY_STEP_GIVES
	gives(!FOLLOWS || picture[before(steps.done)] == color)
	gives(!FOLLOWS || (PLACES_HAVE(cache) && RECENT_HAVE(s, style, cache, fresh, at + PIXEL_SIZE(style)) && RECENT_RIGHT(s, style, fresh, at + PIXEL_SIZE(style))))
)
{
	(void) style, (void) fresh, (void) at, (void) distance;
	place_there(s, cache, HASHED(color, HASH_BITS(s)));
	follow_copied_color(color);
}
/* The same for the color of another one that came not long ago. */
/* Proof: separate */
static void
loop_again(const Symbols *s, const uint32_t *cache, Style style, uint32_t fresh, uint32_t at, uint32_t distance, uint32_t other)
PROMISE(
	COPY_STEP_NEEDS(s, cache, style, fresh, at, distance)
	needs(other < steps.done && steps.done - other <= (at - fresh) / PIXEL_SIZE(style) && picture[other] == picture[steps.done - distance])
	writes(STEPS_CHANGE)
	COPY_STEP_GIVES
	gives(!FOLLOWS || (picture[before(steps.done)] == picture[before(steps.done) - distance] && picture[before(steps.done)] != UNWRITTEN))
	gives(!FOLLOWS || (PLACES_HAVE(cache) && RECENT_HAVE(s, style, cache, fresh, at + PIXEL_SIZE(style)) && RECENT_RIGHT(s, style, fresh, at + PIXEL_SIZE(style))))
)
{
	recent_there(s, style, cache, fresh, at, other);
	loop_hit(s, cache, style, fresh, at, distance, picture[other]);
}
/* The program takes any other pixel. The loop puts it into its cache right after that. */
/* Proof: separate */
static void
loop_new(const Symbols *s, const uint32_t *cache, Style style, uint32_t fresh, uint32_t at, uint32_t distance, uint32_t full)
PROMISE(
	COPY_STEP_NEEDS(s, cache, style, fresh, at, distance)
	needs(full == picture[steps.done - distance])
	writes(STEPS_CHANGE)
	COPY_STEP_GIVES
	gives(!FOLLOWS || (picture[before(steps.done)] == full && PLACES_AHEAD(cache, full)))
)
{
	(void) s, (void) cache, (void) style, (void) fresh, (void) at, (void) distance;
	follow_copied_color(full);
}

/* Pixels of a copy whose sources came not long ago */
/* Proof: closed-tables; separate; batch 48 */
static void
loop_recent_run(const Symbols *s, const uint32_t *cache, const uint8_t *pixels, Style style, uint32_t fresh, uint32_t out, uint32_t count, uint32_t distance, uint32_t from)
PROMISE(
	needs(!FOLLOWS || (LOOP_COPIED(s, pixels, style, out, count, distance) && CACHE_THERE(s, cache) && CACHED(style) && from <= count && (from == count || distance <= (out + PIXEL_SIZE(style) * from - fresh) / PIXEL_SIZE(style))))
	needs(!FOLLOWS || (COPY_AT(s, style, out, from, count, distance) && COPY_CACHED(s, cache, pixels, style, fresh, out, from)))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && steps.at == before(steps.at) && (!FOLLOWS || (COPY_AT(s, style, out, count, count, distance) && COPY_CACHED(s, cache, pixels, style, fresh, out, count))))
)
{
	for (uint32_t i = from; i < count && FOLLOWS; i++)
	LOOP(
		writes(i, STEPS_CHANGE)
		keeps(i >= from && i <= count && STEPS_ENTERED && (!FOLLOWS || (COPY_AT(s, style, out, i, count, distance) && COPY_CACHED(s, cache, pixels, style, fresh, out, i))))
		lessens(count - i)
	)
	{
		loop_copy_known(s, pixels, style, out, i, count, distance);
		loop_again(s, cache, style, fresh, out + PIXEL_SIZE(style) * i, distance, steps.done - distance);
	}
}

/* The pixel in front of the i-th one of a copy still has its color. */
/* Proof: choose; separate */
static void
left_byte(const Symbols *s, const uint8_t *pixels, Style style, uint32_t out, uint32_t i, uint32_t channel, uint32_t count, uint32_t distance)
PROMISE(
	needs(LOOP_COPIED(s, pixels, style, out, count, distance) && i <= count && channel < PIXEL_SIZE(style) && out / PIXEL_SIZE(style) + i >= 1)
	needs(choose(any_old, s->gone + out / PIXEL_SIZE(style) + i - 1) && choose(any_channel, channel))
	needs(NEW_SAME(s, style, pixels, out, out + PIXEL_SIZE(style) * i) && (i || STAYS_KNOWN(s, pixels, style, out, out + PIXEL_SIZE(style) * count)))
	writes()
	gives(HAS_BYTE(s, style, pixels[out + PIXEL_SIZE(style) * i - PIXEL_SIZE(style) + channel], picture[s->gone + out / PIXEL_SIZE(style) + i - 1], channel))
)
{
	(void) s, (void) pixels, (void) style, (void) out, (void) i, (void) channel, (void) count, (void) distance;
}
/* Proof: separate */
static void
left_known(const Symbols *s, const uint8_t *pixels, Style style, uint32_t out, uint32_t i, uint32_t count, uint32_t distance)
PROMISE(
	needs(LOOP_COPIED(s, pixels, style, out, count, distance) && i <= count && out / PIXEL_SIZE(style) + i >= 1)
	needs(NEW_SAME(s, style, pixels, out, out + PIXEL_SIZE(style) * i) && (i || STAYS_KNOWN(s, pixels, style, out, out + PIXEL_SIZE(style) * count)))
	writes()
	gives(LOOP_COLOR(s, style, pixels, out / PIXEL_SIZE(style) + i - 1) == picture[s->gone + out / PIXEL_SIZE(style) + i - 1])
)
{
	left_byte(s, pixels, style, out, i, 0, count, distance);
	if (ONE_BYTE(style))
		return;
	left_byte(s, pixels, style, out, i, 1, count, distance);
	left_byte(s, pixels, style, out, i, 2, count, distance);
	left_byte(s, pixels, style, out, i, 3, count, distance);
}

/* Any of 16 pixels that are compared with those on their left */
anything(any_lane);
/* A bit is only 0 if both have the same color. */
#define LANES_SAY(s, style, pixels, i, mask) (any_lane < 0 || any_lane >= 16 || ((mask) >> any_lane & 1) || LOOP_COLOR(s, style, pixels, (i) / PIXEL_SIZE(style) + any_lane) == LOOP_COLOR(s, style, pixels, (i) / PIXEL_SIZE(style) + any_lane - 1))
/* This is only known for the pixels from the one with the number `low` up to `high`. */
#define LANES_AMONG(low, high) (any_lane >= (int) (low) && any_lane < (int) (high))
/* What is true for any of them is true for this one. */
/* Proof: choose */
static void
lane_there(const Symbols *s, const uint8_t *pixels, uint32_t room, Style style, uint32_t i, uint32_t mask, uint32_t lane, uint32_t low, uint32_t high)
PROMISE(
	needs(object(s, sizeof(Symbols)) && room <= 1 << 29 && object(pixels, room) && i <= 1 << 28 && i % PIXEL_SIZE(style) == 0 && i >= PIXEL_SIZE(style) && i + 64 <= room && lane < 16)
	needs(low <= lane && lane < high && high <= 16 && choose(any_lane, lane) && (!LANES_AMONG(low, high) || LANES_SAY(s, style, pixels, i, mask)))
	writes()
	gives((mask >> lane & 1) || LOOP_COLOR(s, style, pixels, i / PIXEL_SIZE(style) + lane) == LOOP_COLOR(s, style, pixels, i / PIXEL_SIZE(style) + lane - 1))
)
{
	(void) s, (void) pixels, (void) room, (void) style, (void) i, (void) mask, (void) lane, (void) low, (void) high;
}

/* The loop looks at 16 pixels at once. */
#define CHUNK_END(style, i, stop) ((stop) - (i) < 16 * PIXEL_SIZE(style) ? (stop) : (i) + 16 * PIXEL_SIZE(style))
/* All that is known about a copy while its colors go into the cache. `there` are the pixels that are in memory already. */
#define COPY_SOURCE(s, cache, pixels, style, out, there, distance) (LOOP_COPIED(s, pixels, style, out, there, distance) && CACHE_THERE(s, cache) && CACHED(style) && (out) >= PIXEL_SIZE(style))
/* Pixels from the one with the number `from` up to `to` equal those on their left. The bits of a mask say that, which begin with the pixel `first`. */
/* Proof: closed-tables; separate; batch 48 */
static void
loop_same_run(const Symbols *s, const uint32_t *cache, const uint8_t *pixels, Style style, uint32_t fresh, uint32_t out, uint32_t there, uint32_t count, uint32_t distance, uint32_t first, uint32_t mask, uint32_t from, uint32_t to)
PROMISE(
	needs(!FOLLOWS || (COPY_SOURCE(s, cache, pixels, style, out, there, distance) && there <= count && count <= LONGEST_COPY && first <= from && from <= to && to <= there && to - first <= 16 && (mask >> (from - first) & ((1u << (to - from)) - 1)) == 0))
	/* Only the first pixel has its left one in front of the copy. */
	needs(!FOLLOWS || from == to || from || STAYS_KNOWN(s, pixels, style, out, out + PIXEL_SIZE(style) * there))
	needs(!FOLLOWS || ((!LANES_AMONG(from - first, to - first) || LANES_SAY(s, style, pixels, out + PIXEL_SIZE(style) * first, mask)) && out + PIXEL_SIZE(style) * from - fresh >= PIXEL_SIZE(style)))
	needs(!FOLLOWS || (COPY_AT(s, style, out, from, count, distance) && COPY_CACHED(s, cache, pixels, style, fresh, out, from)))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && steps.at == before(steps.at) && (!FOLLOWS || (COPY_AT(s, style, out, to, count, distance) && COPY_CACHED(s, cache, pixels, style, fresh, out, to))))
)
{
	for (uint32_t i = from; i < to && FOLLOWS; i++)
	LOOP(
		writes(i, STEPS_CHANGE)
		keeps(i >= from && i <= to && STEPS_ENTERED && (!FOLLOWS || (COPY_AT(s, style, out, i, count, distance) && COPY_CACHED(s, cache, pixels, style, fresh, out, i))))
		lessens(to - i)
	)
	{
		loop_copy_known(s, pixels, style, out, i, there, distance);
		left_known(s, pixels, style, out, i, there, distance);
		lane_there(s, pixels, PIXELS_ROOM(s) + BYTES_BEHIND, style, out + PIXEL_SIZE(style) * first, mask, i - first, from - first, to - first);
		loop_again(s, cache, style, fresh, out + PIXEL_SIZE(style) * i, distance, steps.done - 1);
	}
}
/* The next pixel can have any color. */
/* Proof: closed-tables; separate */
static void
loop_new_known(const Symbols *s, const uint32_t *cache, const uint8_t *pixels, Style style, uint32_t fresh, uint32_t out, uint32_t there, uint32_t count, uint32_t distance, uint32_t i, uint32_t full)
PROMISE(
	needs(FOLLOWS && LOOP_COPIED(s, pixels, style, out, there, distance) && CACHE_THERE(s, cache) && CACHED(style) && i < there && there <= count && count <= LONGEST_COPY && full == LOOP_COLOR(s, style, pixels, out / PIXEL_SIZE(style) + i))
	needs(COPY_AT(s, style, out, i, count, distance) && COPY_CACHED(s, cache, pixels, style, fresh, out, i))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && steps.at == before(steps.at))
	gives(!FOLLOWS || (COPY_AT(s, style, out, i + 1, count, distance) && steps.done <= steps.all && picture[s->gone + out / PIXEL_SIZE(style) + i] == full && full != UNWRITTEN && PLACES_AHEAD(cache, full)))
)
{
	loop_copy_known(s, pixels, style, out, i, there, distance);
	never_unwritten(steps.done, steps.done - distance);
	loop_new(s, cache, style, fresh, out + PIXEL_SIZE(style) * i, distance, full);
}

/* ---- Copies in one loop with their cache ---- */

/* copy_and_remember() has 16 pixels with four bytes in four vectors, and in memory. */
#define LANE_COLOR(a, b, c, d, lane) (((lane) < 4 ? a : (lane) < 8 ? b : (lane) < 12 ? c : d).w[(lane) & 3])
/* CBMC loses that the bytes of a vector are a part of its words, so this is a byte of a word. */
#define BYTE_OF(v, i) ((uint8_t) ((v).w[(i) >> 2 & 3] >> 8 * ((i) & 3)))
#define LANE_BYTE(a, b, c, d, i) ((uint8_t) (LANE_COLOR(a, b, c, d, (i) >> 2) >> 8 * ((i) & 3)))
#define CHUNK_THERE(pixels, at, a, b, c, d) (any_pixel < 0 || (uint32_t) any_pixel < (at) || (uint32_t) any_pixel - (at) >= 64 || (pixels)[any_pixel] == LANE_BYTE(a, b, c, d, (uint32_t) any_pixel - (at)))
#define LEFT_THERE(pixels, at, left) (any_pixel < 0 || (uint32_t) any_pixel >= (at) || (at) - (uint32_t) any_pixel > 16 || (pixels)[any_pixel] == BYTE_OF(left, 16 - ((at) - (uint32_t) any_pixel)))
#define WORD_OF(pixels, at) (((const AnyWord *) ((pixels) + (at)))->v)
#define CHUNK_NEEDS(pixels, room, at) needs(room <= 1 << 29 && object(pixels, room) && at <= 1 << 28 && at + 64 <= room)
/* Proof: choose */
static void
chunk_byte(const uint8_t *pixels, uint32_t room, uint32_t at, uint32_t i, vec a, vec b, vec c, vec d)
PROMISE(
	CHUNK_NEEDS(pixels, room, at)
	needs(i < 64 && choose(any_pixel, at + i) && CHUNK_THERE(pixels, at, a, b, c, d))
	writes()
	gives(pixels[at + i] == LANE_BYTE(a, b, c, d, i))
)
{
	(void) pixels, (void) room, (void) at, (void) i, (void) a, (void) b, (void) c, (void) d;
}
/* Proof: separate */
static void
chunk_word(const uint8_t *pixels, uint32_t room, uint32_t at, uint32_t lane, vec a, vec b, vec c, vec d)
PROMISE(
	CHUNK_NEEDS(pixels, room, at)
	needs(lane < 16 && CHUNK_THERE(pixels, at, a, b, c, d))
	writes()
	gives(WORD_OF(pixels, at + 4 * lane) == LANE_COLOR(a, b, c, d, lane))
)
{
	chunk_byte(pixels, room, at, 4 * lane, a, b, c, d);
	chunk_byte(pixels, room, at, 4 * lane + 1, a, b, c, d);
	chunk_byte(pixels, room, at, 4 * lane + 2, a, b, c, d);
	chunk_byte(pixels, room, at, 4 * lane + 3, a, b, c, d);
}
/* Proof: choose */
static void
left_vector_byte(const uint8_t *pixels, uint32_t room, uint32_t at, uint32_t i, vec left)
PROMISE(
	CHUNK_NEEDS(pixels, room, at)
	needs(at >= 16 && i < 4 && choose(any_pixel, at - 4 + i) && LEFT_THERE(pixels, at, left))
	writes()
	gives(pixels[at - 4 + i] == BYTE_OF(left, 12 + i))
)
{
	(void) pixels, (void) room, (void) at, (void) i, (void) left;
}
/* All of them are the same as the one on their left. */
#define LANES_SAME(left, a, b, c, d) (any_lane < 0 || any_lane >= 16 || LANE_COLOR(a, b, c, d, any_lane) == (any_lane ? LANE_COLOR(a, b, c, d, (any_lane - 1) & 15) : (left).w[3]))
/* Proof: separate */
static void
lanes_same(const Symbols *s, const uint8_t *pixels, uint32_t room, uint32_t at, vec left, vec a, vec b, vec c, vec d)
PROMISE(
	CHUNK_NEEDS(pixels, room, at)
	needs(object(s, sizeof(Symbols)) && at >= 16 && at % 4 == 0 && CHUNK_THERE(pixels, at, a, b, c, d) && LEFT_THERE(pixels, at, left) && LANES_SAME(left, a, b, c, d))
	writes()
	gives(LANES_SAY(s, COLORS_AND_CACHE, pixels, at, 0))
)
{
	(void) s;
	if (any_lane < 0 || any_lane >= 16)
		return;
	chunk_word(pixels, room, at, any_lane, a, b, c, d);
	if (any_lane)
		chunk_word(pixels, room, at, any_lane - 1, a, b, c, d);
	else {
		left_vector_byte(pixels, room, at, 0, left);
		left_vector_byte(pixels, room, at, 1, left);
		left_vector_byte(pixels, room, at, 2, left);
		left_vector_byte(pixels, room, at, 3, left);
	}
}
/* This can't be so for the first ones, since `left` is the opposite of the first color then. */
/* Proof: choose */
static void
first_differs(const uint8_t *pixels, uint32_t room, uint32_t from, vec left, vec a)
PROMISE(
	CHUNK_NEEDS(pixels, room, from)
	needs(choose(any_source, from) && (any_source < 0 || (uint32_t) any_source < from || (uint32_t) any_source - from >= 16 || BYTE_OF(a, (uint32_t) any_source - from) == pixels[any_source]))
	needs(BYTE_OF(left, 12) == (uint8_t) ~pixels[from])
	writes()
	gives(a.w[0] != left.w[3])
)
{
	(void) pixels, (void) room, (void) from, (void) left, (void) a;
}

/* If the bit of a color is 0, the cache has it. */
#define COLOR_HIT(cache, color, shift) ((cache)[1 + HASH_PLACE(color, shift)] == (color))
/* Any 32-bit word can be selected. If this lane has that word
 * and no conflict bit, its cache entry contains the word. */
anything(any_hit);
#define COLORS_HIT(cache, a, b, c, d, shift, bad) (any_lane < 0 || any_lane >= 16 || ((bad) >> any_lane & 1) || \
	(uint32_t) any_hit != LANE_COLOR(a, b, c, d, any_lane) || COLOR_HIT(cache, (uint32_t) any_hit, shift))
/* Proof: choose */
static void
color_hit(const uint32_t *cache, vec a, vec b, vec c, vec d, int shift, uint32_t bad, uint32_t lane, uint32_t high, uint32_t color)
PROMISE(
	needs(object(cache, 4 * CACHE_ENTRIES) && shift >= 32 - MOST_CACHE_BITS && shift < 32 && lane < high && high <= 16)
	needs(color == LANE_COLOR(a, b, c, d, lane))
	needs(choose(any_hit, color))
	needs(choose(any_lane, lane) && (!LANES_AMONG(0, high) || COLORS_HIT(cache, a, b, c, d, shift, bad)))
	writes()
	gives((bad >> lane & 1) || COLOR_HIT(cache, color, shift))
)
{
	(void) cache, (void) a, (void) b, (void) c, (void) d, (void) shift, (void) bad, (void) lane, (void) high, (void) color;
}
/* So the program takes those in front of the first bit that is 1. */
/* Proof: closed-tables; separate; parts 3 */
static void
loop_hit_run(const Symbols *s, const uint32_t *cache, const uint8_t *pixels, uint32_t fresh, uint32_t out, uint32_t there, uint32_t count, uint32_t distance, uint32_t first, uint32_t bad, uint32_t to, vec a, vec b, vec c, vec d)
PROMISE(
	needs(!FOLLOWS || (COPY_SOURCE(s, cache, pixels, COLORS_AND_CACHE, out, there, distance) && there <= count && count <= LONGEST_COPY && first <= to && to <= there && to - first <= 16 && (bad & ((1u << (to - first)) - 1)) == 0))
	needs(!FOLLOWS || (CHUNK_THERE(pixels, out + 4 * first, a, b, c, d) && (!LANES_AMONG(0, to - first) || COLORS_HIT(cache, a, b, c, d, s->cache_shift, bad))))
	needs(!FOLLOWS || (COPY_AT(s, COLORS_AND_CACHE, out, first, count, distance) && COPY_CACHED(s, cache, pixels, COLORS_AND_CACHE, fresh, out, first)))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && steps.at == before(steps.at) && (!FOLLOWS || (COPY_AT(s, COLORS_AND_CACHE, out, to, count, distance) && COPY_CACHED(s, cache, pixels, COLORS_AND_CACHE, fresh, out, to))))
)
{
	for (uint32_t i = first; i < to && FOLLOWS; i++)
	LOOP(
		writes(i, STEPS_CHANGE)
		keeps(i >= first && i <= to && STEPS_ENTERED && (!FOLLOWS || (COPY_AT(s, COLORS_AND_CACHE, out, i, count, distance) && COPY_CACHED(s, cache, pixels, COLORS_AND_CACHE, fresh, out, i))))
		lessens(to - i)
	)
	{
		loop_copy_known(s, pixels, COLORS_AND_CACHE, out, i, there, distance);
		chunk_word(pixels, PIXELS_ROOM(s) + BYTES_BEHIND, out + 4 * first, i - first, a, b, c, d);
		const uint32_t color = WORD_OF(pixels, out + 4 * i);
		color_hit(cache, a, b, c, d, s->cache_shift, bad, i - first, to - first, color);
		never_unwritten(steps.done, steps.done - distance);
		loop_hit(s, cache, COLORS_AND_CACHE, fresh, out + 4 * i, distance, color);
	}
}

/* While the loop writes more pixels, any byte of the ones that the program has taken stays. */
#define NEW_BYTES(s, pixels, out, end) (any_old < 0 || any_channel < 0 || any_channel >= 4 || (uint32_t) any_old < (s)->gone + (out) / 4 || (uint32_t) any_old >= (s)->gone + (end) / 4 || \
	(pixels)[OLD_PLACE(COLORS_AND_CACHE, (s)->gone)] == (uint8_t) (picture[any_old] >> 8 * (any_channel & 3)))
#define NEW_NEEDS(s, pixels, out, end_) needs(object(s, sizeof(Symbols)) && s->gone <= 1 << 30 && object(pixels, PIXELS_ROOM(s) + BYTES_BEHIND) && s->end <= 1 << 28 && s->lap <= 1 << 24 && out <= end_ && end_ <= (s)->end && out % 4 == 0 && end_ % 4 == 0)
/* Proof: choose */
static void
new_byte(const Symbols *s, const uint8_t *pixels, uint32_t out, uint32_t end, uint32_t channel)
PROMISE(
	NEW_NEEDS(s, pixels, out, end)
	needs(channel < 4 && choose(any_channel, channel) && NEW_BYTES(s, pixels, out, end))
	writes()
	gives(any_old < 0 || (uint32_t) any_old < s->gone + out / 4 || (uint32_t) any_old >= s->gone + end / 4 || pixels[4 * ((uint32_t) any_old - s->gone) + channel] == (uint8_t) (picture[any_old] >> 8 * channel))
)
{
	(void) s, (void) pixels, (void) out, (void) end, (void) channel;
}
/* Proof: separate */
static void
new_known(const Symbols *s, const uint8_t *pixels, uint32_t out, uint32_t end)
PROMISE(
	NEW_NEEDS(s, pixels, out, end)
	needs(NEW_BYTES(s, pixels, out, end))
	writes()
	gives(NEW_SAME(s, COLORS_AND_CACHE, pixels, out, end))
)
{
	new_byte(s, pixels, out, end, 0);
	new_byte(s, pixels, out, end, 1);
	new_byte(s, pixels, out, end, 2);
	new_byte(s, pixels, out, end, 3);
}
