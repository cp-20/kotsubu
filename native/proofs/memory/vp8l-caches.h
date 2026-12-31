/* The same as vp8l-loops.h for loops with a color cache */
#pragma once

/* A look-up has the codewords of the file for red, blue and alpha. */
/* Proof: z3; closed-tables */
static void
others_there(const Symbols *s, const Buffers *b, const Place *l, int wide, uint32_t at, uint32_t next, uint32_t word, LookEnds *ends)
PROMISE(
	needs(object(ends, sizeof(LookEnds)))
	needs(LOOK_TABLES_RIGHT(s, b, l, COLORS_AND_CACHE, wide) && LOOP_BITS(b, DATA_SIZE(s), at) && LOW_BITS(next, bits_at(b->data, at), wide))
	needs(!tables_lost && s->w >= 1 && s->w <= 1 << 14 && PLACE_SAYS(s, b, l, COLORS_AND_CACHE, wide))
	needs(word == WORD_AT(b->tables + l->tables + (4u << wide), next & ((1u << wide) - 1)) && word != OTHERS_LONG)
	writes(*ends)
	gives(ends->first >= at && ends->first - at <= 10 && ends->second >= ends->first && ends->second - at <= 10 && ends->third >= ends->second && ends->third - at <= 10)
	gives(LOOP_TAKES(b->data, l->group, RED, at, word >> 16 & 255, ends->first) && LOOP_TAKES(b->data, l->group, BLUE, ends->first, word & 255, ends->second))
	gives(LOOP_TAKES(b->data, l->group, ALPHA, ends->second, word >> 24, ends->third) && ends->third == at + (word >> 8 & 255))
)
{
	const uint32_t size = DATA_SIZE(s), g = l->group;
	const uint64_t bits = bits_at(b->data, at);
	others_known(s, b, l, wide, next);
	const uint32_t red = RED_CODE(g, RED, next, wide) & 15, both = red + (BLUE_CODE(g, RED, next, wide) & 15);
	same_part(s, b, l, RED, COLORS_AND_CACHE, wide, next, bits);
	bits_follow(b->data, size, at, bits, LOADED_BITS, red);
	same_part(s, b, l, BLUE, COLORS_AND_CACHE, wide, next >> red, bits_at(b->data, at + red));
	bits_follow(b->data, size, at, bits, LOADED_BITS, both);
	same_part(s, b, l, ALPHA, COLORS_AND_CACHE, wide, next >> red >> (both - red), bits_at(b->data, at + both));
	ends->first = at + red;
	ends->second = at + both;
	ends->third = at + both + (ALPHA_CODE(g, RED, next, wide) & 15);
}

/* The last part of a color, which the program also puts into its cache. Nothing else changes there. */
#define STEPS_REMEMBER(color) (any_place < 0 || any_place >= 1 << MOST_CACHE_BITS || \
	steps_cache[STEP_CACHED + any_place] == ((uint32_t) any_place == HASHED(color, steps.cache_bits) ? (color) : before(steps_cache[STEP_CACHED + (any_place & 2047)])))
/* Proof: separate */
static void
loop_last_cached(const Buffers *b, uint32_t size, uint32_t group, uint32_t at, uint32_t color, uint32_t to)
PROMISE(
	needs(LOOP_DATA(b, size, at) && steps.cache_bits >= 1 && steps.cache_bits <= MOST_CACHE_BITS && FOLLOWS)
	needs(steps.at == bits_before + at && steps.part == ALPHA && steps.color == (color & 0xffffff) && LOOP_TAKES(b->data, group, ALPHA, at, color >> 24, to))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || (steps.at == bits_before + to && steps.part == STEP_GREEN && steps.done == before(steps.done) + 1 && steps.done <= steps.all && picture[before(steps.done)] == color)))
	gives(!FOLLOWS || STEPS_REMEMBER(color))
)
{
	follow_entry(bits_before + at, ALPHA, CODEWORD(CODE_OF(group, ALPHA), bits_at(b->data, at)), 0);
}

/* The program takes all codewords of a color. Then the loop puts it into its own cache. */
/* Proof: separate */
static void
loop_color(const Symbols *s, const Buffers *b, uint32_t group, uint32_t at, uint32_t full, uint32_t green_end, const LookEnds *ends)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(ends, sizeof(LookEnds)) && LOOP_DATA(b, DATA_SIZE(s), at) && FOLLOWS && (s->limit >> 3) <= 1 << 28)
	needs(green_end - at <= 15 && ends->first - green_end <= 15 && ends->second - ends->first <= 15 && ends->third - ends->second <= 15 && at <= (1u << 31) + 440 && (at >> 3) + 48 <= DATA_SIZE(s))
	needs(s->cache_shift < 32 && s->cache_shift >= 32 - MOST_CACHE_BITS && steps.at == bits_before + at && steps.part == STEP_GREEN && steps.cache_bits == HASH_BITS(s) && object(b->cache, 4 * CACHE_ENTRIES) && PLACES_HAVE(b->cache))
	needs(LOOP_TAKES(b->data, group, GREEN, at, full >> 8 & 255, green_end) && LOOP_TAKES(b->data, group, RED, green_end, full >> 16 & 255, ends->first))
	needs(LOOP_TAKES(b->data, group, BLUE, ends->first, full & 255, ends->second) && LOOP_TAKES(b->data, group, ALPHA, ends->second, full >> 24, ends->third))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || (steps.at == bits_before + ends->third && steps.part == STEP_GREEN && steps.done == before(steps.done) + 1 && steps.done <= steps.all && picture[before(steps.done)] == full)))
	gives(!FOLLOWS || PLACES_AHEAD(b->cache, full))
)
{
	const uint32_t size = DATA_SIZE(s);
	(void) bits_at(b->data, at);
	loop_part(b, size, group, at, GREEN, full >> 8 & 255, green_end);
	loop_part(b, size, group, green_end, RED, full >> 16 & 255, ends->first);
	loop_part(b, size, group, ends->first, BLUE, full & 255, ends->second);
	if (FOLLOWS)
		loop_last_cached(b, size, group, ends->second, full, ends->third);
}

/* The program takes the codeword for a place in the cache. The color there is known, so nothing changes. */
/* Proof: separate */
static void
loop_cached(const Symbols *s, const Buffers *b, const Place *l, Style style, uint32_t fresh, uint32_t out, uint32_t at, uint32_t i, uint32_t to)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(l, sizeof(Place)) && LOOP_DATA(b, DATA_SIZE(s), at) && object(b->cache, 4 * CACHE_ENTRIES) && FOLLOWS && CACHED(style))
	needs(s->cache_shift < 32 && s->cache_shift >= 32 - MOST_CACHE_BITS && i < 1u << HASH_BITS(s) && b->cache[1 + i] != UNWRITTEN && PLACES_HAVE(b->cache))
	needs(steps.all <= 1 << 28 && s->gone <= 1 << 30 && out <= (1 << 28) + 32 && out % PIXEL_SIZE(style) == 0 && steps.done == s->gone + out / PIXEL_SIZE(style) && RECENT_HAVE(s, style, b->cache, fresh, out) && RECENT_RIGHT(s, style, fresh, out))
	needs(steps.at == bits_before + at && steps.part == STEP_GREEN && steps.cache_bits == HASH_BITS(s) && LOOP_TAKES(b->data, l->group, GREEN, at, LITERALS + LENGTHS + i, to))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || (steps.at == bits_before + to && steps.part == STEP_GREEN && steps.done == before(steps.done) + 1 && steps.done <= steps.all && picture[before(steps.done)] == b->cache[1 + i])))
	gives(!FOLLOWS || (PLACES_HAVE(b->cache) && RECENT_HAVE(s, style, b->cache, fresh, out + PIXEL_SIZE(style)) && RECENT_RIGHT(s, style, fresh, out + PIXEL_SIZE(style))))
)
{
	(void) style, (void) fresh, (void) out;
	place_there(s, b->cache, i);
	follow_entry(bits_before + at, GREEN, CODEWORD(CODE_OF(l->group, GREEN), bits_at(b->data, at)), 0);
}

#define CACHE_SYMBOL(i) (LITERALS + LENGTHS + (i))
/* What the word of a look-up says about the codewords of the file from `at` on. `symbol` is the first one there. */
#define STOP_TAKES(data, group, at, word, symbol) (LOOP_TAKES(data, group, GREEN, at, symbol, (at) + ((word) & 15)) && \
	((word) & LITERAL ? (symbol) == (word) >> GREEN_PART : ((word) & COPY) && (symbol) >= LITERALS && (symbol) < LITERALS + LENGTHS && \
		(word) >> LEAST_LENGTH == LEAST_OF((symbol) - LITERALS) && ((word) >> EXTRA_BITS & 31) == EXTRA_OF((symbol) - LITERALS)))
#define WORD_TAKES(data, group, at, word, symbol, ends) (((word) & 15) <= 10 && ((word) == STOP ? 1 : (word) & STOP ? STOP_TAKES(data, group, at, word, symbol) : \
	LOOP_TAKES(data, group, GREEN, at, CACHE_SYMBOL((word) >> FIRST_PLACE & 2047), (ends)->first) && ((word) & TWO_PLACES ? \
		LOOP_TAKES(data, group, GREEN, (ends)->first, CACHE_SYMBOL((word) >> SECOND_PLACE), (ends)->second) && (ends)->second == (at) + ((word) & 63) : (ends)->first == (at) + ((word) & 63))))
/* Proof: z3; closed-tables */
static void
word_there(const Symbols *s, const Buffers *b, const Place *l, int wide, uint32_t at, uint32_t next, uint32_t word, uint32_t symbol, LookEnds *ends)
PROMISE(
	needs(object(ends, sizeof(LookEnds)))
	needs(LOOK_TABLES_RIGHT(s, b, l, COLORS_AND_CACHE, wide) && LOOP_BITS(b, DATA_SIZE(s), at) && LOW_BITS(next, bits_at(b->data, at), wide))
	needs(!tables_lost && s->w >= 1 && s->w <= 1 << 14 && PLACE_SAYS(s, b, l, COLORS_AND_CACHE, wide))
	needs(word == GREEN_WORD(b, l, wide, next) && symbol == CODEWORD(CODE_OF(l->group, GREEN), bits_at(b->data, at)) >> 4)
	writes(*ends)
	gives(ends->first >= at && ends->first - at <= 10 && ends->second >= ends->first && ends->second - at <= 10)
	gives(WORD_TAKES(b->data, l->group, at, word, symbol, ends))
)
{
	const uint32_t size = DATA_SIZE(s), g = l->group, first = GREEN_AFTER(g, next, wide) & 15, second = next >> first;
	const uint64_t bits = bits_at(b->data, at);
	(void) word, (void) symbol;
	places_known(s, b, l, wide, next);
	same_part(s, b, l, GREEN, COLORS_AND_CACHE, wide, next, bits);
	/* The word is only known if no code has other symbols. */
	same_part(s, b, l, GREEN, COLORS_AND_CACHE, wide, NEXT_AFTER(g, next, wide), NEXT_AFTER(g, next, wide));
	ends->first = ends->second = first == TOO_LONG ? at : at + first;
	if (first == TOO_LONG || (word & STOP) || !(word & TWO_PLACES))
		return;
	bits_follow(b->data, size, at, bits, LOADED_BITS, first);
	same_part(s, b, l, GREEN, COLORS_AND_CACHE, wide, second, bits_at(b->data, at + first));
	ends->second = at + first + (GREEN_AFTER(g, second, wide) & 15);
}

/* The same for a word that has no place in the cache */
/* Proof: closed-tables; separate */
static void
stop_there(const Symbols *s, const Buffers *b, const Place *l, int wide, uint32_t at, uint32_t next, uint32_t word, uint32_t symbol)
PROMISE(
	needs(LOOK_TABLES_RIGHT(s, b, l, COLORS_AND_CACHE, wide) && LOOP_BITS(b, DATA_SIZE(s), at) && LOW_BITS(next, bits_at(b->data, at), wide))
	needs(!tables_lost && s->w >= 1 && s->w <= 1 << 14 && PLACE_SAYS(s, b, l, COLORS_AND_CACHE, wide))
	needs(word == GREEN_WORD(b, l, wide, next) && (word & STOP) && word != STOP && symbol == CODEWORD(CODE_OF(l->group, GREEN), bits_at(b->data, at)) >> 4)
	writes()
	gives((word & 15) <= 10 && STOP_TAKES(b->data, l->group, at, word, symbol))
)
{
	(void) bits_at(b->data, at);
	LookEnds ends;
	word_there(s, b, l, wide, at, next, word, symbol, &ends);
}

/* The program takes one or two places in the cache, which are the pixels at the byte `out`. */
#define WORD_FOUND(s, b, word) (!((word) & STOP) && (b)->cache[1 + ((word) >> FIRST_PLACE & 2047)] != UNWRITTEN && (b)->cache[1 + ((word) >> SECOND_PLACE)] != UNWRITTEN)
#define WORD_PIXELS(word) ((word) & TWO_PLACES ? 2u : 1u)
/* Any pixel is the one with this number, or has another color than the one at the place of the word. */
#define WORD_SAME(b, word, n, from) (((n) < 1 || any_old < 0 || (uint32_t) any_old != (from) || picture[any_old] == (b)->cache[1 + ((word) >> FIRST_PLACE & 2047)]) && \
	((n) < 2 || any_old < 0 || (uint32_t) any_old != (from) + 1 || picture[any_old] == (b)->cache[1 + ((word) >> SECOND_PLACE)]))
/* Proof: closed-tables; separate */
static void
loop_word(const Symbols *s, const Buffers *b, const Place *l, int wide, const uint8_t *data, uint32_t start, uint64_t loaded, uint32_t used, uint32_t word, uint32_t fresh, uint32_t out, uint32_t n)
PROMISE(
	needs(LOOK_TABLES_RIGHT(s, b, l, COLORS_AND_CACHE, wide))
	needs(object(data, DATA_SIZE(s)) && points(b->data, data) && start <= (1u << 31) + 440 && ((start + used) >> 3) + 40 <= DATA_SIZE(s) && (s->limit >> 3) <= 1 << 28 && used <= 30)
	needs(object(b->cache, 4 * CACHE_ENTRIES) && s->cache_shift < 32 && s->cache_shift >= 32 - MOST_CACHE_BITS && s->green_room == GREEN_ROOM + (1 << HASH_BITS(s)))
	needs(FOLLOWS && !tables_lost && s->w >= 1 && s->w <= 1 << 14 && PLACE_SAYS(s, b, l, COLORS_AND_CACHE, wide) && loaded == bits_at(data, start))
	needs(word == GREEN_WORD(b, l, wide, (uint32_t) (loaded >> used)) && WORD_FOUND(s, b, word) && n >= 1 && n <= WORD_PIXELS(word))
	needs(steps.all <= 1 << 28 && s->gone <= 1 << 30 && out <= (1 << 28) + 16 && out % 4 == 0 && steps.at == bits_before + start + used && steps.part == STEP_GREEN && steps.cache_bits == HASH_BITS(s) && steps.done == s->gone + out / 4)
	needs(CACHE_FITS(s, COLORS_AND_CACHE, b->cache, fresh, out))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || (steps.part == STEP_GREEN && steps.done == before(steps.done) + n && steps.at - before(steps.at) <= 10 && (n < WORD_PIXELS(word) || steps.at == before(steps.at) + (word & 63)))))
	gives(!FOLLOWS || (WORD_SAME(b, word, n, before(steps.done)) && CACHE_FITS(s, COLORS_AND_CACHE, b->cache, fresh, out + 4 * n)))
	gives(!FOLLOWS || n > 1 || steps.at == before(steps.at) + (CODEWORD(CODE_OF(l->group, GREEN), bits_at(data, start + used)) & 15))
)
{
	const uint32_t at = start + used, next = loaded >> used, g = l->group;
	bits_follow(data, DATA_SIZE(s), start, loaded, LOADED_BITS, used);
	LookEnds ends;
	word_there(s, b, l, wide, at, next, word, CODEWORD(CODE_OF(g, GREEN), bits_at(b->data, at)) >> 4, &ends);
	same_part(s, b, l, GREEN, COLORS_AND_CACHE, wide, bits_at(b->data, at), bits_at(b->data, at));
	loop_cached(s, b, l, COLORS_AND_CACHE, fresh, out, at, word >> FIRST_PLACE & 2047, ends.first);
	if (n < 2 || !FOLLOWS)
		return;
	same_part(s, b, l, GREEN, COLORS_AND_CACHE, wide, bits_at(b->data, ends.first), bits_at(b->data, ends.first));
	loop_cached(s, b, l, COLORS_AND_CACHE, fresh, out + 4, ends.first, word >> SECOND_PLACE, ends.second);
}

/* The look-ups of look_up_places(), one after the other */
typedef struct {
	uint32_t word[3];
	int count;
} Words;
/* The word i was for the bits behind the first `used` ones. */
#define WORD_NOTED(s, b, l, wide, loaded, k, i, used) (((k)->word[i] & 63) <= 10 && (k)->word[i] == GREEN_WORD(b, l, wide, (uint32_t) ((loaded) >> (used))) && WORD_FOUND(s, b, (k)->word[i]))
#define SIZE_OF_WORD(k, i) ((k)->word[i] & 63)
/* If `one` is 1, the last of them only gives one pixel. */
#define TAKEN_OF_WORD(k, i, one) ((one) && (k)->count == (i) + 1 ? 1u : WORD_PIXELS((k)->word[i]))
#define PIXELS_UP_TO(k, i, one) (((i) > 0 && (k)->count > 0 ? TAKEN_OF_WORD(k, 0, one) : 0) + ((i) > 1 && (k)->count > 1 ? TAKEN_OF_WORD(k, 1, one) : 0) + ((i) > 2 && (k)->count > 2 ? TAKEN_OF_WORD(k, 2, one) : 0))
#define SIZES_UP_TO(k, i) (((i) > 0 && (k)->count > 0 ? SIZE_OF_WORD(k, 0) : 0) + ((i) > 1 && (k)->count > 1 ? SIZE_OF_WORD(k, 1) : 0) + ((i) > 2 && (k)->count > 2 ? SIZE_OF_WORD(k, 2) : 0))
/* The program takes all of them. The last one ends at `end`. */
/* Proof: closed-tables; separate */
static void
loop_words(const Symbols *s, const Buffers *b, const Place *l, int wide, const uint8_t *data, uint32_t start, uint64_t loaded, const Words *k, int one, uint32_t fresh, uint32_t out, uint32_t end)
PROMISE(
	needs(LOOK_TABLES_RIGHT(s, b, l, COLORS_AND_CACHE, wide) && object(k, sizeof(Words)) && k->count >= 0 && k->count <= 3 && (one == 0 || one == 1) && (!one || k->count > 0))
	needs(object(data, DATA_SIZE(s)) && points(b->data, data) && start <= (1u << 31) + 400 && ((start + 30) >> 3) + 40 <= DATA_SIZE(s) && (s->limit >> 3) <= 1 << 28)
	needs(object(b->cache, 4 * CACHE_ENTRIES) && s->cache_shift < 32 && s->cache_shift >= 32 - MOST_CACHE_BITS && s->green_room == GREEN_ROOM + (1 << HASH_BITS(s)))
	needs(FOLLOWS && !tables_lost && s->w >= 1 && s->w <= 1 << 14 && PLACE_SAYS(s, b, l, COLORS_AND_CACHE, wide) && loaded == bits_at(data, start))
	needs(k->count <= 0 || WORD_NOTED(s, b, l, wide, loaded, k, 0, 0))
	needs(k->count <= 1 || WORD_NOTED(s, b, l, wide, loaded, k, 1, SIZE_OF_WORD(k, 0)))
	needs(k->count <= 2 || WORD_NOTED(s, b, l, wide, loaded, k, 2, SIZE_OF_WORD(k, 0) + SIZE_OF_WORD(k, 1)))
	needs(!one || end == start + SIZES_UP_TO(k, k->count - 1) + (CODEWORD(CODE_OF(l->group, GREEN), bits_at(data, start + SIZES_UP_TO(k, k->count - 1))) & 15))
	needs(one || end == start + SIZES_UP_TO(k, k->count))
	needs(steps.all <= 1 << 28 && s->gone <= 1 << 30 && out <= 1 << 28 && out % 4 == 0 && steps.at == bits_before + start && steps.part == STEP_GREEN && steps.cache_bits == HASH_BITS(s) && steps.done == s->gone + out / 4)
	needs(CACHE_FITS(s, COLORS_AND_CACHE, b->cache, fresh, out))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || (steps.at == bits_before + end && steps.part == STEP_GREEN && steps.done == before(steps.done) + PIXELS_UP_TO(k, 3, one))))
	gives(!FOLLOWS || k->count <= 0 || WORD_SAME(b, k->word[0], TAKEN_OF_WORD(k, 0, one), before(steps.done)))
	gives(!FOLLOWS || k->count <= 1 || WORD_SAME(b, k->word[1], TAKEN_OF_WORD(k, 1, one), before(steps.done) + PIXELS_UP_TO(k, 1, one)))
	gives(!FOLLOWS || k->count <= 2 || WORD_SAME(b, k->word[2], TAKEN_OF_WORD(k, 2, one), before(steps.done) + PIXELS_UP_TO(k, 2, one)))
	gives(!FOLLOWS || CACHE_FITS(s, COLORS_AND_CACHE, b->cache, fresh, out + 4 * PIXELS_UP_TO(k, 3, one)))
)
{
	uint32_t used = 0, to = out;
	(void) bits_at(data, start), (void) end;
#define TAKE(i) if (k->count > i && FOLLOWS) { \
		loop_word(s, b, l, wide, data, start, loaded, used, k->word[i], fresh, to, TAKEN_OF_WORD(k, i, one)); \
		used += SIZE_OF_WORD(k, i); \
		to += 4 * TAKEN_OF_WORD(k, i, one); \
	}
	TAKE(0) TAKE(1) TAKE(2)
#undef TAKE
}

/* Where the codeword for a distance ends, and what the number behind it is */
typedef struct {
	uint32_t prefix, last, number;
} Far;
/* The word of a look-up has the distance of the file. */
/* Proof: z3; closed-tables */
static void
far_there(const Symbols *s, const Buffers *b, const Place *l, int wide, uint32_t at, uint64_t next, uint32_t word, Far *far)
PROMISE(
	needs(object(far, sizeof(Far)))
	needs(LOOK_TABLES_RIGHT(s, b, l, COLORS_AND_CACHE, wide) && LOOP_BITS(b, DATA_SIZE(s), at) && LOW_BITS(next, bits_at(b->data, at), LOADED_BITS - 10))
	needs(!tables_lost && s->w >= 1 && s->w <= 1 << 14 && PLACE_SAYS(s, b, l, COLORS_AND_CACHE, wide))
	needs(word == WORD_AT(b->tables + l->tables + (8u << wide), (uint32_t) next & ((1u << DISTANCE_BITS) - 1)) && (word & 31) != DISTANCE_LONG)
	writes(*far)
	gives(far->prefix < DISTANCES && LOOP_TAKES(b->data, l->group, DISTANCE, at, far->prefix, far->last) && far->number == LOOP_NUMBER(b->data, far->prefix, far->last))
	gives(far->last + EXTRA_OF(far->prefix) == at + (word & 31) + (word >> MORE_BITS & 31))
	gives((word >> LEAST_DISTANCE) + ((uint32_t) (next >> (word & 31)) & ((1u << (word >> MORE_BITS & 31)) - 1)) == (uint32_t) DISTANCE_OF(far->number, s->w))
)
{
	const uint64_t bits = bits_at(b->data, at);
	const uint32_t code = FAR_CODE(l->group, next);
	distance_known(s, b, l, wide, next);
	same_part(s, b, l, DISTANCE, COLORS_AND_CACHE, wide, next, bits);
	bits_follow(b->data, DATA_SIZE(s), at, bits, LOADED_BITS, code & 15);
	far->prefix = code >> 4;
	far->last = at + (code & 15);
	far->number = LOOP_NUMBER(b->data, code >> 4, at + (code & 15));
}
