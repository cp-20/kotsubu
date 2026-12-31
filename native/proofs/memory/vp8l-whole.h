/* The loop without a cache stores green, red, blue and alpha
 * in that order. The steps of the reader assemble an ARGB number.
 * At a lookup boundary only the earlier bytes of this word count. */
#pragma once

#define WHOLE_BYTE(v, part) ((v) >> (8 * ((part) & 3)) & 255u)

/* Follow one byte, whether obtained by itself or with the rest of a color. */
/* Proof: separate */
static void
whole_part(const Buffers *b, uint32_t size, uint32_t group, uint32_t at, int part, uint32_t value, uint32_t to)
PROMISE(
	needs(LOOP_DATA(b, size, at) && part >= GREEN && part <= ALPHA && steps.cache_bits == 0)
	needs(!FOLLOWS || (steps.at == bits_before + at && WHOLE_PART(value, part) &&
		LOOP_TAKES(b->data, group, part, at, WHOLE_BYTE(value, part), to)))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || (steps.at == bits_before + to && steps.done == before(steps.done) + (part == ALPHA))))
	gives(!FOLLOWS || (part == ALPHA ? steps.part == STEP_GREEN && picture[before(steps.done)] == WHOLE_COLOR(value)
		: WHOLE_PART(value, part + 1)))
)
{
	(void) bits_at(b->data, at);
	if (part == ALPHA)
		loop_last_part(b, size, group, at, WHOLE_COLOR(value), to);
	else
		loop_part(b, size, group, at, part, WHOLE_BYTE(value, part), to);
}

/* One whole-color lookup supplies either the current component
 * alone or all components through alpha. An absent component has
 * an empty interval. A present one can have a zero-bit code too. */
#define WHOLE_HIT(b, l, wide, part, next, entry, value) (!((entry) & SPECIAL) && \
	(entry) == SIZE_THERE((b)->tables + (l)->tables, wide, part, (next) & ((1u << (wide)) - 1)) && \
	(value) == VALUE_THERE((b)->tables + (l)->tables, wide, 4u, part, (next) & ((1u << (wide)) - 1)))
#define WHOLE_AT_PART(value, part, q) (((value) >> (8 * (((q) - (part)) & 3))) & 255)
#define WHOLE_GIVES(b, l, q, part, stop_, value, from_, to_) ((q) < (part) || (q) >= (stop_) ? (from_) == (to_) : \
	LOOP_TAKES((b)->data, (l)->group, q, from_, WHOLE_AT_PART(value, part, q), to_))
#define WHOLE_TAKES(b, l, part, entry, value, at, ends) ( \
	WHOLE_GIVES(b, l, GREEN, part, (entry) >> 5, value, at, (ends)->first) && \
	WHOLE_GIVES(b, l, RED, part, (entry) >> 5, value, (ends)->first, (ends)->second) && \
	WHOLE_GIVES(b, l, BLUE, part, (entry) >> 5, value, (ends)->second, (ends)->third) && \
	WHOLE_GIVES(b, l, ALPHA, part, (entry) >> 5, value, (ends)->third, (at) + ((entry) & 15)))

/* Proof: z3; closed-tables; separate */
static void
whole_codes(const Symbols *s, const Buffers *b, const Place *l, int wide, uint32_t at, int part, uint32_t next, uint32_t entry, uint32_t value, LookEnds *ends)
PROMISE(
	needs(object(ends, sizeof(LookEnds)) && LOOK_TABLES_RIGHT(s, b, l, WHOLE_COLORS, wide) && part >= GREEN && part <= ALPHA)
	needs(!tables_lost && PLACE_SAYS(s, b, l, WHOLE_COLORS, wide) && LOOP_BITS(b, DATA_SIZE(s), at))
	needs(LOW_BITS(next, bits_at(b->data, at), wide) && WHOLE_HIT(b, l, wide, part, next, entry, value))
	writes(*ends)
	gives((entry >> 5 == (uint32_t) part + 1 || entry >> 5 == 4) && (entry & 15) <= (uint32_t) wide)
	gives(at <= ends->first && ends->first <= ends->second && ends->second <= ends->third && ends->third <= at + (entry & 15))
	gives(WHOLE_TAKES(b, l, part, entry, value, at, ends))
)
{
	const uint32_t g = l->group;
	const uint64_t bits = bits_at(b->data, at);
	colors_known(s, b, l, wide, part, next);
	uint32_t used = 0;
	if (part == GREEN) {
		same_part(s, b, l, GREEN, WHOLE_COLORS, wide, next, bits);
		used = GREEN_CODE(g, part, next, wide) & 15;
	}
	ends->first = at + used;
	if (part <= RED && entry >> 5 > RED) {
		bits_follow(b->data, DATA_SIZE(s), at, bits, LOADED_BITS, used);
		same_part(s, b, l, RED, WHOLE_COLORS, wide, RED_BITS(g, part, next, wide), bits_at(b->data, at + used));
		used += RED_CODE(g, part, next, wide) & 15;
	}
	ends->second = at + used;
	if (part <= BLUE && entry >> 5 > BLUE) {
		bits_follow(b->data, DATA_SIZE(s), at, bits, LOADED_BITS, used);
		same_part(s, b, l, BLUE, WHOLE_COLORS, wide, BLUE_BITS(g, part, next, wide), bits_at(b->data, at + used));
		used += BLUE_CODE(g, part, next, wide) & 15;
	}
	ends->third = at + used;
	if (entry >> 5 == 4) {
		bits_follow(b->data, DATA_SIZE(s), at, bits, LOADED_BITS, used);
		same_part(s, b, l, ALPHA, WHOLE_COLORS, wide, ALPHA_BITS(g, part, next, wide), bits_at(b->data, at + used));
	}
}

/* A lookup starts inside a pixel. Pack just the earlier bytes
 * with those of the lookup. The next component is numbered from
 * the start of this pixel, even for a one-byte lookup. */
#define WHOLE_SHIFT(part) (8 * ((part) & 3))
#define WHOLE_LOW(part) ((1u << WHOLE_SHIFT(part)) - 1)
#define WHOLE_ADD(old_, part, value) (((old_) & WHOLE_LOW(part)) | (value) << WHOLE_SHIFT(part))

/* Proof: closed-tables; separate */
static void
whole_lookup(const Symbols *s, const Buffers *b, const Place *l, int wide, const uint8_t *data,
	uint32_t start, uint64_t loaded, uint32_t used, uint32_t entry, uint32_t value, int part, uint32_t earlier)
PROMISE(
	needs(LOOK_TABLES_RIGHT(s, b, l, WHOLE_COLORS, wide) && !tables_lost && PLACE_SAYS(s, b, l, WHOLE_COLORS, wide))
	needs(object(data, DATA_SIZE(s)) && points(b->data, data) && start <= (1u << 31) + 440 && ((start + used) >> 3) + 40 <= DATA_SIZE(s) && (s->limit >> 3) <= 1 << 28 && used <= 30)
	needs(part >= GREEN && part <= ALPHA && loaded == bits_at(data, start))
	needs(WHOLE_HIT(b, l, wide, part, (uint32_t) (loaded >> used), entry, value))
	needs(FOLLOWS && steps.at == bits_before + start + used && steps.cache_bits == 0 && WHOLE_PART(earlier, part))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (entry & 15) <= 10 && (entry >> 5 == 4 || entry >> 5 == 1u + part))
	gives(!FOLLOWS || (steps.at == bits_before + start + used + (entry & 15) && steps.done == before(steps.done) + (entry >> 5 == 4)))
	gives(!FOLLOWS || WHOLE_PART(WHOLE_ADD(earlier, part, value), (entry >> 5 & 3)))
	gives(!FOLLOWS || entry >> 5 != 4 || picture[before(steps.done)] == WHOLE_COLOR(WHOLE_ADD(earlier, part, value)))
)
{
	const uint32_t at = start + used, next = loaded >> used, stop = entry >> 5;
	const uint32_t size = DATA_SIZE(s), word = WHOLE_ADD(earlier, part, value);
	(void) bits_at(data, start);
	bits_follow(data, size, start, loaded, LOADED_BITS, used);
	LookEnds ends;
	whole_codes(s, b, l, wide, at, part, next, entry, value, &ends);
	if (part == GREEN)
		whole_part(b, size, l->group, at, GREEN, word, ends.first);
	if (part <= RED && stop > RED && FOLLOWS)
		whole_part(b, size, l->group, ends.first, RED, word, ends.second);
	if (part <= BLUE && stop > BLUE && FOLLOWS)
		whole_part(b, size, l->group, ends.second, BLUE, word, ends.third);
	if (stop == 4 && FOLLOWS)
		whole_part(b, size, l->group, ends.third, ALPHA, word, at + (entry & 15));
}

/* The unaligned four-byte store can cross into a pixel which the
 * decoder hasn't reached yet. Only the bytes in the current pixel
 * are significant. Keep all components already read. */
#define WHOLE_NEXT(out, entry) (((out) & ~3u) + ((entry) >> 5))

/* Proof: separate */
static void
whole_store(uint8_t *pixels, uint32_t size, uint32_t out, uint32_t value)
PROMISE(
	needs(object(pixels, size) && size <= 1 << 29 && out < 1 << 28 && out + 4 <= size)
	writes(bytes(pixels + out, 4))
	gives(WHOLE_WORD(pixels, out) == WHOLE_ADD(before(WHOLE_WORD(pixels, out)), out, value))
)
{
	store32(pixels + out, value);
}

/* Take all the components covered by this lookup and check the
 * resulting pixel in memory. The next lookup starts at its green
 * byte only when the current pixel is complete. */
/* Proof: closed-tables; separate */
static void
whole_put(const Symbols *s, const Buffers *b, const Place *l, int wide, const uint8_t *data,
	uint32_t start, uint64_t loaded, uint32_t used, uint32_t entry, uint32_t value, uint32_t out)
PROMISE(
	needs(LOOK_TABLES_RIGHT(s, b, l, WHOLE_COLORS, wide) && !tables_lost && PLACE_SAYS(s, b, l, WHOLE_COLORS, wide))
	needs(object(data, DATA_SIZE(s)) && points(b->data, data) && start <= (1u << 31) + 440 && ((start + used) >> 3) + 40 <= DATA_SIZE(s) && (s->limit >> 3) <= 1 << 28 && used <= 30)
	needs(out < s->end && s->end <= 1 << 28 && s->gone <= 1 << 30 && s->lap <= 1 << 24 && object(b->pixels, PIXELS_ROOM(s) + BYTES_BEHIND))
	needs(loaded == bits_at(data, start) && WHOLE_HIT(b, l, wide, out & 3, (uint32_t) (loaded >> used), entry, value))
	needs(FOLLOWS && LOOP_AT(s, WHOLE_COLORS, start + used, out) && WHOLE_PART(WHOLE_WORD(b->pixels, out), out & 3))
	writes(bytes(b->pixels + out, 4), STEPS_CHANGE)
	gives(STEPS_KEPT && (entry & 15) <= 10 && out < WHOLE_NEXT(out, entry) && WHOLE_NEXT(out, entry) <= (out & ~3u) + 4)
	gives(!FOLLOWS || LOOP_AT(s, WHOLE_COLORS, start + used + (entry & 15), WHOLE_NEXT(out, entry)))
	gives(!FOLLOWS || WHOLE_PART(WHOLE_WORD(b->pixels, WHOLE_NEXT(out, entry)), (entry >> 5 & 3)))
	gives(!FOLLOWS || entry >> 5 != 4 || picture[s->gone + out / 4] == WHOLE_COLOR(WHOLE_WORD(b->pixels, out)))
)
{
	const uint32_t earlier = WHOLE_WORD(b->pixels, out);
	(void) bits_at(data, start);
	whole_lookup(s, b, l, wide, data, start, loaded, used, entry, value, out & 3, earlier);
	whole_store(b->pixels, PIXELS_ROOM(s) + BYTES_BEHIND, out, value);
}
