/* A lookup of GREEN_AND_CACHE gives from one to three positions,
 * starting at one. The first and second have eleven bits apiece,
 * so only ten are left for the third. Zero is padding. */
#pragma once

#define GREEN_HIT(b, l, wide, next, entry) ((entry) == ((b)->tables + (l)->tables)[(next) & ((1u << (wide)) - 1)] && !((entry) & SPECIAL))
#define GREEN_A(value) ((value) & 2047)
#define GREEN_B(value) (((value) >> 11) & 2047)
#define GREEN_C(value) ((value) >> 22)
#define GREEN_USED(s, b, l, at, number, end) ((number) >= 1 && (number) <= (uint32_t) ((s)->green_room - GREEN_ROOM) && \
	LOOP_TAKES((b)->data, (l)->group, GREEN, at, LITERALS + LENGTHS + (number) - 1, end))
#define GREEN_HITS(s, b, l, at, count, value, ends) ((count) >= 1 && (count) <= 3 && GREEN_USED(s, b, l, at, GREEN_A(value), (ends)->first) && \
	((count) < 2 ? GREEN_B(value) == 0 : GREEN_USED(s, b, l, (ends)->first, GREEN_B(value), (ends)->second)) && \
	((count) < 3 ? GREEN_C(value) == 0 : GREEN_USED(s, b, l, (ends)->second, GREEN_C(value), (ends)->third)))

/* The last codeword ends at the bit the lookup reports. A missing
 * second or third position consumes no additional bit. */
/* Proof: z3; closed-tables; separate */
static void
green_hits(const Symbols *s, const Buffers *b, const Place *l, int wide, uint32_t at, uint32_t next, uint32_t entry, uint32_t value, LookEnds *ends)
PROMISE(
	needs(object(ends, sizeof(LookEnds)) && LOOK_TABLES_RIGHT(s, b, l, GREEN_AND_CACHE, wide))
	needs(!tables_lost && PLACE_SAYS(s, b, l, GREEN_AND_CACHE, wide) && LOOP_BITS(b, DATA_SIZE(s), at))
	needs(LOW_BITS(next, bits_at(b->data, at), wide) && GREEN_HIT(b, l, wide, next, entry))
	needs(value == VALUE_THERE(b->tables + l->tables, wide, 1u, 0, next & ((1u << wide) - 1)))
	writes(*ends)
	gives(ends->first >= at && ends->second >= ends->first && ends->third >= ends->second && ends->third - at <= 10)
	gives(GREEN_HITS(s, b, l, at, entry >> 5, value, ends))
	gives(ends->third == at + (entry & 15) && (entry >> 5 >= 2 || ends->second == ends->first) && (entry >> 5 >= 3 || ends->third == ends->second))
)
{
	const uint32_t g = l->group, first = GREEN_AFTER(g, next, wide) & 15;
	const uint64_t bits = bits_at(b->data, at);
	pixels_known(s, b, l, GREEN_AND_CACHE, wide, next);
	same_part(s, b, l, GREEN, GREEN_AND_CACHE, wide, next, bits);
	ends->first = ends->second = ends->third = at + first;
	if (entry >> 5 < 2)
		return;
	const uint32_t second = next >> first;
	const uint32_t both = first + (GREEN_AFTER(g, second, wide) & 15);
	bits_follow(b->data, DATA_SIZE(s), at, bits, LOADED_BITS, first);
	same_part(s, b, l, GREEN, GREEN_AND_CACHE, wide, second, bits_at(b->data, at + first));
	ends->second = ends->third = at + both;
	if (entry >> 5 < 3)
		return;
	const uint32_t third = next >> both;
	bits_follow(b->data, DATA_SIZE(s), at, bits, LOADED_BITS, both);
	same_part(s, b, l, GREEN, GREEN_AND_CACHE, wide, third, bits_at(b->data, at + both));
	ends->third = at + both + (GREEN_AFTER(g, third, wide) & 15);
}

/* Proof: choose */
static void
green_place(const Symbols *s, const uint32_t *cache, uint32_t i)
PROMISE(
	needs(object(s, sizeof(Symbols)) && CACHE_THERE(s, cache) && steps.cache_bits == HASH_BITS(s))
	needs(i < 1u << HASH_BITS(s) && choose(any_place, i) && GREEN_ALL(s, cache) && cache[1 + i] != UNWRITTEN)
	writes()
	gives(cache[1 + i] == (s->constant | (uint32_t) (uint8_t) (cache[1 + i] >> 8) << 8))
)
{
	(void) s, (void) cache, (void) i;
}

/* The code names a zero-based slot, the table a one-based one. */
#define GREEN_STATE(s, b, fresh, out, at_) (steps.at == bits_before + (at_) && steps.part == STEP_GREEN && steps.done == (s)->gone + (out) && \
	steps.cache_bits == HASH_BITS(s) && steps.all <= 1 << 28 && CACHE_FITS(s, GREEN_AND_CACHE, (b)->cache, fresh, out))
#define GREEN_READ(s, b, number) GREEN_FULL(s, (b)->cache[number])

/* Proof: separate */
static void
green_take(const Symbols *s, const Buffers *b, const Place *l, uint32_t fresh, uint32_t out, uint32_t at, uint32_t number, uint32_t end)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(l, sizeof(Place)) && LOOP_DATA(b, DATA_SIZE(s), at) && CACHE_THERE(s, b->cache))
	needs(s->green_room == GREEN_ROOM + (1 << HASH_BITS(s)) && s->gone <= 1 << 30 && out <= (1 << 28) + 32)
	needs(FOLLOWS && GREEN_STATE(s, b, fresh, out, at) && GREEN_USED(s, b, l, at, number, end) && b->cache[number] != UNWRITTEN)
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || GREEN_STATE(s, b, fresh, out + 1, end)))
	gives(!FOLLOWS || (steps.done == before(steps.done) + 1 && steps.done <= steps.all && picture[before(steps.done)] == GREEN_READ(s, b, number)))
)
{
	(void) bits_at(b->data, at);
	green_place(s, b->cache, number - 1);
	loop_cached(s, b, l, GREEN_AND_CACHE, fresh, out, at, number - 1, end);
}

/* Advance one whole lookup. Some of the three physical writes can
 * be padding. They do not consume input or advance the program. */
#define GREEN_WRITTEN(b, value) ((b)->cache[GREEN_A(value)] != UNWRITTEN && (b)->cache[GREEN_B(value)] != UNWRITTEN && (b)->cache[GREEN_C(value)] != UNWRITTEN)
#define GREEN_PIXEL(s, b, index, number) (any_old < 0 || (uint32_t) any_old != (index) || picture[any_old] == GREEN_READ(s, b, number))
#define GREEN_MATCHES(s, b, from, n, value) (GREEN_PIXEL(s, b, from, GREEN_A(value)) && \
	((n) < 2 || GREEN_PIXEL(s, b, (from) + 1, GREEN_B(value))) && ((n) < 3 || GREEN_PIXEL(s, b, (from) + 2, GREEN_C(value))))

/* Proof: closed-tables; separate */
static void
green_lookup(const Symbols *s, const Buffers *b, const Place *l, int wide, const uint8_t *data, uint32_t start, uint64_t loaded, uint32_t used, uint32_t entry, uint32_t value, uint32_t fresh, uint32_t out)
PROMISE(
	needs(LOOK_TABLES_RIGHT(s, b, l, GREEN_AND_CACHE, wide) && !tables_lost && PLACE_SAYS(s, b, l, GREEN_AND_CACHE, wide))
	needs(object(data, DATA_SIZE(s)) && points(b->data, data) && start <= (1u << 31) + 440 && ((start + used) >> 3) + 40 <= DATA_SIZE(s) && (s->limit >> 3) <= 1 << 28 && used <= 30)
	needs(CACHE_THERE(s, b->cache) && s->green_room == GREEN_ROOM + (1 << HASH_BITS(s)) && s->gone <= 1 << 30 && out <= (1 << 28) + 16)
	needs(loaded == bits_at(data, start) && GREEN_HIT(b, l, wide, (uint32_t) (loaded >> used), entry))
	needs(value == VALUE_THERE(b->tables + l->tables, wide, 1u, 0, (uint32_t) (loaded >> used) & ((1u << wide) - 1)) && GREEN_WRITTEN(b, value))
	needs(FOLLOWS && GREEN_STATE(s, b, fresh, out, start + used))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && entry >> 5 >= 1 && entry >> 5 <= 3 && (entry & 15) <= 10)
	gives(!FOLLOWS || GREEN_STATE(s, b, fresh, out + (entry >> 5), start + used + (entry & 15)))
	gives(!FOLLOWS || GREEN_MATCHES(s, b, before(steps.done), entry >> 5, value))
)
{
	const uint32_t at = start + used, next = loaded >> used, n = entry >> 5;
	(void) bits_at(data, start);
	bits_follow(data, DATA_SIZE(s), start, loaded, LOADED_BITS, used);
	LookEnds ends;
	green_hits(s, b, l, wide, at, next, entry, value, &ends);
	green_take(s, b, l, fresh, out, at, GREEN_A(value), ends.first);
	if (n > 1 && FOLLOWS)
		green_take(s, b, l, fresh, out + 1, ends.first, GREEN_B(value), ends.second);
	if (n > 2 && FOLLOWS)
		green_take(s, b, l, fresh, out + 2, ends.second, GREEN_C(value), ends.third);
}

/* Four consecutive lookups can be made from one load. At the
 * segment boundary only the complete ones have been taken. */
#define GREEN_NOTED(b, l, wide, loaded, k, i, used) (LOOK_NOTED(b, l, wide, loaded, k, i, used) && GREEN_WRITTEN(b, (k)->value[i]))
/* A loop writes three bytes. Pass the bounds from green_lookup
 * on to its caller, including for the last active lookup. */
#define GREEN_RESULT(s, b, first, k, i) (PIXELS_OF_LOOK(k, i) >= 1 && PIXELS_OF_LOOK(k, i) <= 3 && \
	GREEN_MATCHES(s, b, (first) + FIRST_LOOKS(k, i, PIXELS_OF_LOOK), PIXELS_OF_LOOK(k, i), (k)->value[i]))

/* Proof: closed-tables; separate */
static void
green_sequence(const Symbols *s, const Buffers *b, const Place *l, int wide, const uint8_t *data, uint32_t start, uint64_t loaded, const Looks *k, int n, uint32_t out)
PROMISE(
	needs(LOOK_TABLES_RIGHT(s, b, l, GREEN_AND_CACHE, wide) && !tables_lost && PLACE_SAYS(s, b, l, GREEN_AND_CACHE, wide))
	needs(object(k, sizeof(Looks)) && n >= 0 && n <= 4 && CACHE_THERE(s, b->cache))
	needs(object(data, DATA_SIZE(s)) && points(b->data, data) && start <= (1u << 31) + 400 && ((start + 30) >> 3) + 40 <= DATA_SIZE(s) && (s->limit >> 3) <= 1 << 28)
	needs(loaded == bits_at(data, start) && s->green_room == GREEN_ROOM + (1 << HASH_BITS(s)) && s->gone <= 1 << 30 && out <= 1 << 28)
	needs(n <= 0 || GREEN_NOTED(b, l, wide, loaded, k, 0, 0))
	needs(n <= 1 || GREEN_NOTED(b, l, wide, loaded, k, 1, SIZE_OF_LOOK(k, 0)))
	needs(n <= 2 || GREEN_NOTED(b, l, wide, loaded, k, 2, SIZE_OF_LOOK(k, 0) + SIZE_OF_LOOK(k, 1)))
	needs(n <= 3 || GREEN_NOTED(b, l, wide, loaded, k, 3, SIZE_OF_LOOK(k, 0) + SIZE_OF_LOOK(k, 1) + SIZE_OF_LOOK(k, 2)))
	needs(FOLLOWS && GREEN_STATE(s, b, l->fresh, out, start))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || GREEN_STATE(s, b, l->fresh, out + FIRST_LOOKS(k, n, PIXELS_OF_LOOK), start + FIRST_LOOKS(k, n, SIZE_OF_LOOK))))
	gives(!FOLLOWS || n <= 0 || GREEN_RESULT(s, b, before(steps.done), k, 0))
	gives(!FOLLOWS || n <= 1 || GREEN_RESULT(s, b, before(steps.done), k, 1))
	gives(!FOLLOWS || n <= 2 || GREEN_RESULT(s, b, before(steps.done), k, 2))
	gives(!FOLLOWS || n <= 3 || GREEN_RESULT(s, b, before(steps.done), k, 3))
)
{
	uint32_t used = 0, to = out;
	(void) bits_at(data, start);
#define GREEN_STEP(i) if (n > (i) && FOLLOWS) { \
		green_lookup(s, b, l, wide, data, start, loaded, used, k->entry[i], k->value[i], l->fresh, to); \
		used += SIZE_OF_LOOK(k, i); \
		to += PIXELS_OF_LOOK(k, i); \
	}
	GREEN_STEP(0) GREEN_STEP(1) GREEN_STEP(2) GREEN_STEP(3)
#undef GREEN_STEP
}


/* A literal in a green loop also changes the cache. The three
 * codewords behind the green part have width zero. */
#define GREEN_VALUE(s, symbol) ((s)->constant | (uint32_t) (symbol) << 8)

/* Proof: closed-tables; separate */
static void
green_literal(const Symbols *s, const Buffers *b, const Place *l, int wide, uint32_t at, uint32_t symbol, uint32_t end, uint32_t full)
PROMISE(
	needs(LOOK_TABLES_RIGHT(s, b, l, GREEN_AND_CACHE, wide) && !tables_lost && PLACE_SINGLES(s, b, l, GREEN_AND_CACHE, wide))
	needs(LOOP_BITS(b, DATA_SIZE(s), at) && (at >> 3) + 48 <= DATA_SIZE(s) && (s->limit >> 3) <= 1 << 28 && at <= (1u << 31) + 440)
	needs(CACHE_THERE(s, b->cache) && symbol < LITERALS && FOLLOWS && PLACES_HAVE(b->cache))
	needs(full == GREEN_VALUE(s, symbol))
	needs(steps.at == bits_before + at && steps.part == STEP_GREEN && steps.cache_bits == HASH_BITS(s))
	needs(LOOP_TAKES(b->data, l->group, GREEN, at, symbol, end))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || (steps.at == bits_before + end && steps.part == STEP_GREEN && steps.done == before(steps.done) + 1 && steps.done <= steps.all)))
	gives(!FOLLOWS || (picture[before(steps.done)] == GREEN_VALUE(s, symbol) && PLACES_AHEAD(b->cache, full)))
)
{
	constants_known(s, b, l, GREEN_AND_CACHE, wide, bits_at(b->data, end));
	const LookEnds ends = { .first = end, .second = end, .third = end };
	loop_color(s, b, l->group, at, full, end, &ends);
}
