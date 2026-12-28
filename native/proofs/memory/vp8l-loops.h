/* The same as vp8l-follow.h for the loops of ../../vp8l-symbols.c, which includes this in its middle: the program takes each codeword that a
 * loop reads. So far, that is only true for ONLY_GREEN. Before other loops, the program stops. */
#pragma once

/* This codeword begins at the bit `from` of the data of a loop. It has this symbol, and ends at `to`. */
#define LOOP_TAKES(data, group, part, from, symbol, to) ((to) - (from) <= 15 && CODEWORD(CODE_OF(group, part), bits_at(data, from)) == ((uint32_t) (symbol) << 4 | ((to) - (from))))
#define LOOP_NUMBER(data, prefix, from) (LEAST_OF(prefix) + ((uint32_t) bits_at(data, from) & ((1u << EXTRA_OF(prefix)) - 1)))
/* The data has the bits of a codeword from there on, and of a number behind it. */
#define LOOP_BITS(b, size, at) ((size) <= 1 << 30 && object((b)->data, size) && (at) <= (1u << 31) + 512 && ((at) >> 3) + 32 <= (size))
#define LOOP_DATA(b, size, at) (object(b, sizeof(Buffers)) && LOOP_BITS(b, size, at))
/* The color of a pixel in the memory of a loop */
#define LOOP_COLOR(s, style, pixels, i) ((s)->constant | (uint32_t) (pixels)[i] << 8)
/* Any pixel from the byte `noted` up to `out` has the color of the picture, see NOTED_SAME() for those in front of it. */
#define NEW_SAME(s, style, pixels, noted, out) (any_old < 0 || (uint32_t) any_old < (s)->gone + (noted) / PIXEL_SIZE(style) || (uint32_t) any_old >= (s)->gone + (out) / PIXEL_SIZE(style) || \
	LOOP_COLOR(s, style, pixels, (uint32_t) any_old - (s)->gone) == picture[any_old])
#define LOOP_FOLLOWED(s, b, l, style, bit, out) (!FOLLOWS || ((style) == ONLY_GREEN && !tables_lost && (s)->green_room == GREEN_ROOM && LOOP_AT(s, style, bit, out) && steps.part == STEP_GREEN && \
	NOTED_SAME(s, style, (l)->noted) && NEW_SAME(s, style, (b)->pixels, (l)->noted, out)))

/* After the look-ups of a segment, the program has only taken what belongs to it. The last look-up can have begun in front of its end and end behind it. */
#define LOOKED_TOO_FAR(l, style) (ONE_BYTE(style) && (l)->out > (l)->stop)
#define KNOWN_AT(l, style) ((l)->at - (LOOKED_TOO_FAR(l, style) ? (l)->entry & 15 : 0))
#define KNOWN_OUT(l, style) ((l)->out - (LOOKED_TOO_FAR(l, style) ? (l)->entry >> 5 : 0))
#define LOOKS_FOLLOWED(s, b, l, style, wide) (LOOP_FOLLOWED(s, b, l, style, KNOWN_AT(l, style), KNOWN_OUT(l, style)) && \
	(!FOLLOWS || !LOOKED_TOO_FAR(l, style) || (KNOWN_OUT(l, style) < (l)->stop && !((l)->entry & SPECIAL) && LOW_BITS((l)->looked, bits_at((b)->data, KNOWN_AT(l, style)), wide) && \
		(l)->entry == ((b)->tables + (l)->tables)[(l)->looked & ((1u << (wide)) - 1)])))

/* The program takes the codeword for a part of a color that isn't the last one. */
/* Proof: separate */
static void
loop_part(const Buffers *b, uint32_t size, uint32_t group, uint32_t at, int part, uint32_t symbol, uint32_t to)
PROMISE(
	needs(LOOP_DATA(b, size, at) && part >= GREEN && part <= BLUE && symbol < LITERALS)
	needs(!FOLLOWS || (steps.at == bits_before + at && steps.part == part && LOOP_TAKES(b->data, group, part, at, symbol, to)))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || (steps.at == bits_before + to && steps.part == part + 1 && steps.done == before(steps.done))))
	gives(!FOLLOWS || steps.color == (part == GREEN ? symbol << 8 : before(steps.color) | symbol << (part == RED ? 16 : 0)))
)
{
	follow_entry(bits_before + at, part, CODEWORD(CODE_OF(group, part), bits_at(b->data, at)), 0);
}

/* And the last one. Then the pixel is complete. */
/* Proof: separate */
static void
loop_last_part(const Buffers *b, uint32_t size, uint32_t group, uint32_t at, uint32_t color, uint32_t to)
PROMISE(
	needs(LOOP_DATA(b, size, at) && steps.cache_bits == 0)
	needs(!FOLLOWS || (steps.at == bits_before + at && steps.part == ALPHA && steps.color == (color & 0xffffff) && LOOP_TAKES(b->data, group, ALPHA, at, color >> 24, to)))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || (steps.at == bits_before + to && steps.part == STEP_GREEN && steps.done == before(steps.done) + 1 && picture[before(steps.done)] == color)))
)
{
	follow_entry(bits_before + at, ALPHA, CODEWORD(CODE_OF(group, ALPHA), bits_at(b->data, at)), 0);
}

/* What is true for any bits is true for these. */
/* Proof: choose */
static void
constant_there(uint32_t constant, uint32_t group, int part, uint32_t next)
PROMISE(
	needs(IS_COLOR(part) && choose(any_next, next & 0x7fff))
	needs(!FIFTEEN(any_next) || (CODEWORD(CODE_OF(group, part), any_next) == CONSTANT_ENTRY(constant, part) && (constant & 0xff00) == 0))
	writes()
	gives(CODEWORD(CODE_OF(group, part), next) == CONSTANT_ENTRY(constant, part) && (constant & 0xff00) == 0)
)
{
	(void) constant, (void) group, (void) part, (void) next;
}

/* The parts that aren't green have codewords without bits. */
/* Proof: closed-tables */
static void
constants_known(const Symbols *s, const Buffers *b, const Place *l, Style style, int wide, uint32_t next)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && LOOP_RIGHT(style, wide) && l->tables <= s->last_group && s->last_group <= 1 << 23)
	needs(s->green_room >= GREEN_ROOM && s->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object(b->tables, s->last_group + GROUP_SIZE(style, wide, s->green_room)))
	needs(!tables_lost && ONE_BYTE(style) && PLACE_SINGLES(s, b, l, style, wide))
	writes()
	gives(CODEWORD(CODE_OF(l->group, RED), next) == CONSTANT_ENTRY(s->constant, RED) && CODEWORD(CODE_OF(l->group, BLUE), next) == CONSTANT_ENTRY(s->constant, BLUE))
	gives(CODEWORD(CODE_OF(l->group, ALPHA), next) == CONSTANT_ENTRY(s->constant, ALPHA) && (s->constant & 0xff00) == 0)
)
{
	code_known(s, b, l, RED, style, wide);
	constant_there(s->constant, l->group, RED, next);
	code_known(s, b, l, BLUE, style, wide);
	constant_there(s->constant, l->group, BLUE, next);
	code_known(s, b, l, ALPHA, style, wide);
	constant_there(s->constant, l->group, ALPHA, next);
}

/* The program takes the codewords for a pixel whose other parts are constant. */
/* Proof: closed-tables; separate */
static void
loop_pixel(const Symbols *s, const Buffers *b, const Place *l, Style style, int wide, uint32_t at, uint32_t symbol, uint32_t to)
PROMISE(
	needs(object(s, sizeof(Symbols)) && object(l, sizeof(Place)) && LOOP_RIGHT(style, wide) && l->tables <= s->last_group && s->last_group <= 1 << 23 && (s->limit >> 3) <= 1 << 28)
	needs(LOOP_DATA(b, DATA_SIZE(s), at) && to >= at && to - at <= 15 && (to >> 3) + 32 <= DATA_SIZE(s) && ONE_BYTE(style) && symbol < LITERALS && steps.cache_bits == 0)
	needs(s->green_room >= GREEN_ROOM && s->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object(b->tables, s->last_group + GROUP_SIZE(style, wide, s->green_room)))
	needs(!tables_lost && PLACE_SINGLES(s, b, l, style, wide))
	needs(!FOLLOWS || (steps.at == bits_before + at && steps.part == STEP_GREEN && LOOP_TAKES(b->data, l->group, GREEN, at, symbol, to)))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || (steps.at == bits_before + to && steps.part == STEP_GREEN && steps.done == before(steps.done) + 1)))
	gives(!FOLLOWS || picture[before(steps.done)] == (s->constant | symbol << 8))
)
{
	const uint32_t size = DATA_SIZE(s), group = l->group, constant = s->constant;
	(void) bits_at(b->data, at);
	constants_known(s, b, l, style, wide, bits_at(b->data, to));
	loop_part(b, size, group, at, GREEN, symbol, to);
	loop_part(b, size, group, to, RED, constant >> 16 & 255, to);
	loop_part(b, size, group, to, BLUE, constant & 255, to);
	loop_last_part(b, size, group, to, constant | symbol << 8, to);
}

#define LOOK_TABLES_RIGHT(s, b, l, style, wide) (object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && LOOP_RIGHT(style, wide) && (l)->tables <= (s)->last_group && (s)->last_group <= 1 << 23 && \
	(s)->green_room >= GREEN_ROOM && (s)->green_room <= GREEN_ROOM + (1 << MOST_CACHE_BITS) && object((b)->tables, (s)->last_group + GROUP_SIZE(style, wide, (s)->green_room)))
/* This entry of a table is the one for the bits `next`. */
#define LOOKED_AT(s, b, l, style, wide, next, entry) (!tables_lost && (style) == ONLY_GREEN && PLACE_SAYS(s, b, l, style, wide) && (entry) == ((b)->tables + (l)->tables)[(next) & ((1u << (wide)) - 1)] && !((entry) & SPECIAL))
/* Where the codewords of the last look-up end */
typedef struct {
	uint32_t first, second, third;
} LookEnds;
/* The codewords from `at` on have these pixels. */
#define LOOK_TAKES(data, group, at, count, value, ends) ((count) >= 1 && (count) <= 3 && LOOP_TAKES(data, group, GREEN, at, (value) & 255, ends->first) && \
	((count) < 2 || LOOP_TAKES(data, group, GREEN, ends->first, (value) >> 8 & 255, ends->second)) && \
	((count) < 3 || LOOP_TAKES(data, group, GREEN, ends->second, (value) >> 16 & 255, ends->third)))
/* A look-up has the codewords of the file. Their number is `entry >> 5`, and they have `entry & 15` bits together. */
/* Proof: z3; closed-tables */
static void
greens_there(const Symbols *s, const Buffers *b, const Place *l, Style style, int wide, uint32_t at, uint32_t next, uint32_t entry, uint32_t value, LookEnds *ends)
PROMISE(
	needs(object(ends, sizeof(LookEnds)))
	needs(LOOK_TABLES_RIGHT(s, b, l, style, wide) && LOOP_BITS(b, DATA_SIZE(s), at) && LOW_BITS(next, bits_at(b->data, at), wide) && LOOKED_AT(s, b, l, style, wide, next, entry))
	needs(value == VALUE_THERE(b->tables + l->tables, wide, 1u, 0, next & ((1u << wide) - 1)))
	writes(*ends)
	gives(ends->first >= at && ends->first - at <= 10 && ends->second >= ends->first && ends->second - at <= 10 && ends->third >= ends->second && ends->third - at <= 10)
	gives(LOOK_TAKES(b->data, l->group, at, entry >> 5, value, ends))
	gives((entry >> 5 == 1 ? ends->first : entry >> 5 == 2 ? ends->second : ends->third) == at + (entry & 15))
)
{
	const uint32_t size = DATA_SIZE(s), g = l->group, first = GREEN_AFTER(g, next, wide) & 15, count = entry >> 5;
	const uint64_t bits = bits_at(b->data, at);
	pixels_known(s, b, l, style, wide, next);
	same_part(s, b, l, GREEN, style, wide, next, bits);
	ends->first = ends->second = ends->third = at + first;
	if (count < 2)
		return;
	const uint32_t second = next >> first, both = first + (GREEN_AFTER(g, second, wide) & 15);
	bits_follow(b->data, size, at, bits, LOADED_BITS, first);
	same_part(s, b, l, GREEN, style, wide, second, bits_at(b->data, at + first));
	ends->second = ends->third = at + both;
	if (count < 3)
		return;
	bits_follow(b->data, size, at, bits, LOADED_BITS, both);
	same_part(s, b, l, GREEN, style, wide, second >> (both - first), bits_at(b->data, at + both));
	ends->third = at + both + (GREEN_AFTER(g, second >> (both - first), wide) & 15);
}

/* The program takes the codewords of a look-up. All of its pixels belong to the segment. The bits come from a load, behind its first `used` bits.
 * `data` is b->data. */
/* Proof: closed-tables; separate */
static void
loop_look(const Symbols *s, const Buffers *b, const Place *l, Style style, int wide, const uint8_t *data, uint32_t start, uint64_t loaded, uint32_t used, uint32_t next, uint32_t entry, uint32_t value)
PROMISE(
	needs(LOOK_TABLES_RIGHT(s, b, l, style, wide))
	needs(object(data, DATA_SIZE(s)) && points(b->data, data) && start <= (1u << 31) + 440 && ((start + used) >> 3) + 40 <= DATA_SIZE(s) && (s->limit >> 3) <= 1 << 28 && used <= 30)
	needs(LOOKED_AT(s, b, l, style, wide, next, entry))
	needs(loaded == bits_at(data, start) && next == (uint32_t) (loaded >> used))
	needs(value == VALUE_THERE(b->tables + l->tables, wide, 1u, 0, next & ((1u << wide) - 1)))
	needs(!FOLLOWS || (steps.at == bits_before + start + used && steps.part == STEP_GREEN && steps.cache_bits == 0))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && entry >> 5 >= 1 && entry >> 5 <= 3)
	gives(!FOLLOWS || (steps.at == bits_before + start + used + (entry & 15) && steps.part == STEP_GREEN && steps.done == before(steps.done) + (entry >> 5)))
	gives(!FOLLOWS || any_old < 0 || (uint32_t) any_old < before(steps.done) || (uint32_t) any_old - before(steps.done) >= entry >> 5 || \
		picture[any_old] == (s->constant | (value >> 8 * ((uint32_t) any_old - before(steps.done)) & 255) << 8))
)
{
	const uint32_t at = start + used, count = entry >> 5;
	bits_follow(data, DATA_SIZE(s), start, loaded, LOADED_BITS, used);
	(void) bits_at(data, start);
	LookEnds ends;
	greens_there(s, b, l, style, wide, at, next, entry, value, &ends);
	if (FOLLOWS)
		loop_pixel(s, b, l, style, wide, at, value & 255, ends.first);
	if (FOLLOWS && count > 1)
		loop_pixel(s, b, l, style, wide, ends.first, value >> 8 & 255, ends.second);
	if (FOLLOWS && count > 2)
		loop_pixel(s, b, l, style, wide, ends.second, value >> 16 & 255, ends.third);
}

/* The look-ups with the bits of the same load, one after the other: what the tables had there */
typedef struct {
	uint32_t entry[4], value[4];
	int count;
} Looks;
#define SIZE_OF_LOOK(k, i) ((k)->entry[i] & 15)
#define PIXELS_OF_LOOK(k, i) ((k)->entry[i] >> 5)
#define FIRST_LOOKS(k, n, one) (((n) > 0 ? one(k, 0) : 0) + ((n) > 1 ? one(k, 1) : 0) + ((n) > 2 ? one(k, 2) : 0) + ((n) > 3 ? one(k, 3) : 0))
/* The look-up i was for the bits behind the first `used` ones. */
#define LOOK_NOTED(b, l, wide, loaded, k, i, used) (SIZE_OF_LOOK(k, i) <= 10 && !((k)->entry[i] & SPECIAL) && (k)->entry[i] == ((b)->tables + (l)->tables)[(uint32_t) ((loaded) >> (used)) & ((1u << (wide)) - 1)] && \
	(k)->value[i] == VALUE_THERE((b)->tables + (l)->tables, wide, 1u, 0, (uint32_t) ((loaded) >> (used)) & ((1u << (wide)) - 1)))
/* The picture has its pixels, which begin with the one at `from`. */
#define LOOK_SAME(s, k, i, from) (PIXELS_OF_LOOK(k, i) <= 3 && (any_old < 0 || (uint32_t) any_old < (from) || (uint32_t) any_old - (from) >= PIXELS_OF_LOOK(k, i) || \
	picture[any_old] == ((s)->constant | ((k)->value[i] >> 8 * (((uint32_t) any_old - (from)) & 3) & 255) << 8)))
/* The program takes the codewords of the first n look-ups. A call for each one in look_up_symbols() would need 13 GB there. */
/* Proof: closed-tables; separate */
static void
loop_looks(const Symbols *s, const Buffers *b, const Place *l, Style style, int wide, const uint8_t *data, uint32_t start, uint64_t loaded, const Looks *k, int n)
PROMISE(
	needs(LOOK_TABLES_RIGHT(s, b, l, style, wide) && object(k, sizeof(Looks)) && n >= 0 && n <= 4 && !tables_lost && style == ONLY_GREEN && PLACE_SAYS(s, b, l, style, wide))
	needs(object(data, DATA_SIZE(s)) && points(b->data, data) && start <= (1u << 31) + 440 && ((start + 30) >> 3) + 40 <= DATA_SIZE(s) && (s->limit >> 3) <= 1 << 28 && loaded == bits_at(data, start))
	needs(n <= 0 || LOOK_NOTED(b, l, wide, loaded, k, 0, 0))
	needs(n <= 1 || LOOK_NOTED(b, l, wide, loaded, k, 1, SIZE_OF_LOOK(k, 0)))
	needs(n <= 2 || LOOK_NOTED(b, l, wide, loaded, k, 2, SIZE_OF_LOOK(k, 0) + SIZE_OF_LOOK(k, 1)))
	needs(n <= 3 || LOOK_NOTED(b, l, wide, loaded, k, 3, SIZE_OF_LOOK(k, 0) + SIZE_OF_LOOK(k, 1) + SIZE_OF_LOOK(k, 2)))
	needs(!FOLLOWS || (steps.at == bits_before + start && steps.part == STEP_GREEN && steps.cache_bits == 0))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || (steps.at == bits_before + start + FIRST_LOOKS(k, n, SIZE_OF_LOOK) && steps.part == STEP_GREEN && steps.done == before(steps.done) + FIRST_LOOKS(k, n, PIXELS_OF_LOOK))))
	gives(!FOLLOWS || n <= 0 || LOOK_SAME(s, k, 0, before(steps.done)))
	gives(!FOLLOWS || n <= 1 || LOOK_SAME(s, k, 1, before(steps.done) + PIXELS_OF_LOOK(k, 0)))
	gives(!FOLLOWS || n <= 2 || LOOK_SAME(s, k, 2, before(steps.done) + PIXELS_OF_LOOK(k, 0) + PIXELS_OF_LOOK(k, 1)))
	gives(!FOLLOWS || n <= 3 || LOOK_SAME(s, k, 3, before(steps.done) + PIXELS_OF_LOOK(k, 0) + PIXELS_OF_LOOK(k, 1) + PIXELS_OF_LOOK(k, 2)))
)
{
	uint32_t used = 0;
	(void) bits_at(data, start);
#define TAKE(i) if (n > i) { \
		loop_look(s, b, l, style, wide, data, start, loaded, used, loaded >> used, k->entry[i], k->value[i]); \
		used += SIZE_OF_LOOK(k, i); \
	}
	TAKE(0) TAKE(1) TAKE(2) TAKE(3)
#undef TAKE
}

/* The program takes the codeword for the length of a copy, whose other bits begin at `more` and end at `next`. */
/* Proof: z3; separate */
static void
loop_length(const Buffers *b, uint32_t size, uint32_t group, uint32_t begin, uint32_t length, uint32_t more, uint32_t next, uint32_t count)
PROMISE(
	needs(LOOP_DATA(b, size, begin) && (more >> 3) + 16 <= size && length < LENGTHS && count == LOOP_NUMBER(b->data, length, more) && next == more + EXTRA_OF(length))
	needs(!FOLLOWS || (steps.at == bits_before + begin && steps.part == STEP_GREEN && LOOP_TAKES(b->data, group, GREEN, begin, LITERALS + length, more)))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && count >= 1 && count <= LONGEST_COPY)
	gives(!FOLLOWS || (steps.at == bits_before + next && steps.done == before(steps.done) && steps.part == STEP_DISTANCE && steps.copied == 0 && steps.count == count))
)
{
	follow_entry(bits_before + begin, GREEN, CODEWORD(CODE_OF(group, GREEN), bits_at(b->data, begin)), bits_at(b->data, more));
}

/* And the one for its distance, whose other bits begin at `last` and end at `end` */
/* Proof: z3; separate */
static void
loop_distance(const Buffers *b, uint32_t size, uint32_t group, uint32_t next, uint32_t prefix, uint32_t last, uint32_t end, uint32_t number, uint32_t w, uint32_t distance)
PROMISE(
	needs(LOOP_DATA(b, size, next) && (last >> 3) + 16 <= size && prefix < DISTANCES && number == LOOP_NUMBER(b->data, prefix, last) && end == last + EXTRA_OF(prefix))
	needs(w >= 1 && w <= 1 << 14 && distance == (uint32_t) DISTANCE_OF(number, w))
	needs(!FOLLOWS || (steps.at == bits_before + next && steps.part == STEP_DISTANCE && steps.w == w && LOOP_TAKES(b->data, group, DISTANCE, next, prefix, last)))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && distance >= 1 && distance <= FARTHEST && steps.copied == before(steps.copied) && steps.count == before(steps.count))
	gives(!FOLLOWS || (steps.at == bits_before + end && steps.done == before(steps.done) && steps.part == STEP_COPY && steps.distance == distance && distance <= steps.done))
)
{
	if (FOLLOWS)
		follow_entry(bits_before + next, DISTANCE, CODEWORD(CODE_OF(group, DISTANCE), bits_at(b->data, next)), bits_at(b->data, last));
}

/* A copy was put at `out`, and nothing was new in front of it. Each byte is the one of its source: an old pixel, or one of the same copy. */
#define LOOP_COPIED(s, b, l, style, out, count, distance) (object(s, sizeof(Symbols)) && object(b, sizeof(Buffers)) && object(l, sizeof(Place)) && ONE_BYTE(style) && \
	object((b)->pixels, PIXELS_ROOM(s) + BYTES_BEHIND) && GONE_RIGHT(style, (s)->gone, (s)->lap, out) && (s)->end <= 1 << 28 && (s)->lap <= 1 << 24 && (l)->noted == (out) && \
	(count) >= 1 && (count) <= LONGEST_COPY && (out) <= (s)->end && (count) <= (s)->end - (out) && (distance) >= 1 && (distance) <= FARTHEST && (distance) <= (s)->gone + (out) && \
	COPIES_OLD(style, (b)->pixels, (s)->gone, (s)->lap, out, out, count, distance) && \
	((distance) > (out) || any_pixel < 0 || any_source < 0 || (uint32_t) any_pixel < (out) || (uint32_t) any_pixel - (out) >= (count) || (uint32_t) any_source != (uint32_t) any_pixel - (distance) || \
		(b)->pixels[any_pixel] == (b)->pixels[any_source]))
/* So the i-th one has the color of the picture where the copy comes from. */
/* Proof: choose; separate */
static void
loop_copy_known(const Symbols *s, const Buffers *b, const Place *l, Style style, uint32_t out, uint32_t i, uint32_t count, uint32_t distance)
PROMISE(
	needs(LOOP_COPIED(s, b, l, style, out, count, distance) && i < count)
	needs(choose(any_old, s->gone + out + i - distance) && choose(any_channel, 0) && choose(any_pixel, out + i) && choose(any_source, out + i - distance + (distance > out ? s->lap : 0)))
	needs(NOTED_SAME(s, style, out) && NEW_SAME(s, style, b->pixels, out, out + i))
	writes()
	gives(LOOP_COLOR(s, style, b->pixels, out + i) == picture[s->gone + out + i - distance])
)
{
	(void) s, (void) b, (void) l, (void) style, (void) out, (void) i, (void) count, (void) distance;
}

/* The program takes all pixels of the copy. */
/* Proof: separate */
static void
loop_copy(const Symbols *s, const Buffers *b, const Place *l, Style style, uint32_t out, uint32_t count, uint32_t distance)
PROMISE(
	needs(!FOLLOWS || (LOOP_COPIED(s, b, l, style, out, count, distance) && NOTED_SAME(s, style, out)))
	needs(!FOLLOWS || (steps.cache_bits == 0 && steps.done == s->gone + out && steps.part == STEP_COPY && steps.copied == 0 && steps.count == count && steps.distance == distance))
	writes(STEPS_CHANGE)
	gives(STEPS_KEPT && (!FOLLOWS || (steps.at == before(steps.at) && steps.done == s->gone + out + count && steps.part == STEP_GREEN && NEW_SAME(s, style, b->pixels, out, out + count))))
)
{
	for (uint32_t i = 0; i < count && FOLLOWS; i++)
	LOOP(
		writes(i, STEPS_CHANGE)
		keeps(i <= count && steps.w == entered(steps.w) && steps.all == entered(steps.all) && steps.cache_bits == entered(steps.cache_bits) && (!entered(steps.wrong) || steps.wrong))
		keeps(!FOLLOWS || (steps.at == entered(steps.at) && steps.done == s->gone + out + i && steps.part == (i < count ? STEP_COPY : STEP_GREEN) && steps.count == count && steps.distance == distance && \
			(i == count || steps.copied == i) && NEW_SAME(s, style, b->pixels, out, out + i)))
		lessens(count - i)
	)
	{
		loop_copy_known(s, b, l, style, out, i, count, distance);
		follow_copied();
	}
}

/* What is true for any near pixel is true for this one. */
/* Proof: choose */
static void
near_there(const uint32_t *near, uint32_t each, uint32_t w, uint32_t number)
PROMISE(
	needs(object(near, 512) && w >= 1 && w <= 1 << 14 && (each == 1 || each == 4) && number >= 1 && number <= 128 && NEAR_SAYS(near, each, w) && choose(any_near, number))
	writes()
	gives(near[number & 127] == each * (uint32_t) DISTANCE_OF(number, w))
)
{
	(void) near, (void) each, (void) w, (void) number;
}
