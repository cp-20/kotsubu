#include "vp8l.h"
#include <stdlib.h>
#include <string.h>
#include "changes.h"
#include "lines.h"
#include "simd.h"
#include "vp8l-writer.h"

enum {
	/* A color table with more than 16 entries has one byte per index. This
	 * is smaller than several indices in a byte without a search. */
	COLORS_MIN = 17,
	/* The colors take less than this, and everything before the tokens. */
	COLORS_ROOM = 4096,
	HEAD = 5120,
	/* More room than the tokens need, so that many of them surely fit until
	 * the end */
	SPARE = 256,
	SLACK = 32,                /* readable bytes behind a plane */
	/* The tokens for this many pixels of an alpha plane are kept. If there
	 * are more pixels, their tokens are found twice. */
	GROUP = 1 << 18,
	MANY_TOKENS = 1 << 20,     /* the most for one alpha plane of a still picture */
	FEW_PIXELS = 1 << 14,      /* for a smaller plane, a second attempt takes little time */
	APART = 1 << 16,           /* pixels: a second search in such a picture is worth its time */
	/* Bytes of a file for each color: with fewer, the colors are so even that
	 * their table is short, and with more, it is a small part of the file. */
	SHORT_TABLE = 4,
	SMALL_TABLE = 12,
	/* A file without its table is shorter by at most the table. So this is worth trying only if the table is
	 * at least one of so many parts. */
	TABLE_PART = 6,
};

int
buffer_reserve(Buffer *b, size_t more)
{
	if (more <= b->room - b->size)
		return 1;
	if (more > MOST_BUFFER - b->size)
		return 0;
	size_t room = b->room + b->room / 2;
	if (room < b->size + more)
		room = b->size + more;
	if (room > MOST_BUFFER)
		room = MOST_BUFFER;
	uint8_t *data = realloc(b->data, room);
	if (!data)
		return 0;
	b->data = data;
	b->room = room;
	return 1;
}

Vp8l *
vp8l_new(int ignore_hidden, enum Effort effort)
{
	Vp8l *const v = calloc(1, sizeof(Vp8l));
	if (v) {
		v->effort = effort;
		v->clear_below = ignore_hidden ? 1u << 24 : 0;
	}
	return v;
}

void
vp8l_trim(Vp8l *v)
{
	free(v->tokens);
	free(v->scratch);
	free(v->above);
	free(v->left);
	v->tokens = NULL;
	v->scratch = v->above = v->left = NULL;
	v->tokens_room = v->scratch_room = v->mask_size = 0;
}

void
vp8l_free(Vp8l *v)
{
	if (!v)
		return;
	vp8l_trim(v);
	free(v);
}

/* For vp8l-table.c: any place in a picture */
#ifdef COLORS_SAYS
anything(any_row);
anything(any_column);
#define IS_PLACE(w, h) (any_row >= 0 && any_row < (h) && any_column >= 0 && any_column < (w))
/* It is number `here` of the n pixels without what is between the rows, and `there` with that. A loop over the rows counts y. */
#define ROWS_BEGIN(stride, w, h, n) \
	int y = 0; \
	const int inside = IS_PLACE(w, h), row = inside ? any_row : 0; \
	const size_t here = inside ? PRODUCT(any_row, w) + any_column : 0, there = inside ? PRODUCT(any_row, stride) + any_column : 0; \
	(void) product(0, w); (void) product(0, stride); (void) product(1, w); (void) product(1, stride); (void) product(h, w); (void) product((h) - 1, stride); \
	is_product(w, h, n); exchanged(w, h); is_product((h) - 1, stride, ((size_t) (h) - 1) * (stride)); adds_up((h) - 1, 1, h, w); \
	(void) product(row, w); (void) product(row, stride); lines_apart(row, (h) - 1, w); lines_apart(row, (h) - 1, stride);
#define ROWS_NEXT(stride, w, h) \
	adds_up(y, 1, y + 1, stride); adds_up(y, 1, y + 1, w); lines_apart(row, y, w); lines_apart(y, (h) - 1, stride); (void) product(y, w); (void) product(y, stride);
/* The loop doesn't end before the last row. */
#define ROWS_END(stride, w, h) lines_apart(y, (h) - 1, stride); lines_apart(y, (h) - 1, w);
#define ROWS_THERE(stride, w, h, from, to) (y >= 0 && y <= (h) && (from) == PRODUCT(y, stride) && (to) == PRODUCT(y, w))
/* It is the same in both. */
#define SAME_PLACE(copy, pixels, stride, w, h) (!IS_PLACE(w, h) || (copy)[PRODUCT(any_row, w) + any_column] == (pixels)[PRODUCT(any_row, stride) + any_column])
#endif

/* The copies whose size isn't constant. Next to calls that return new memory,
 * a proof about them would take very long. */
INLINE void
copy_data(void *to, const void *from, size_t n)
PROMISE(
	needs(object(to, n) && object(from, n))
	writes(bytes(to, n))
	COLORS_MEANS(gives(any_column < 0 || (size_t) any_column >= n / 4 || ((const uint32_t *) to)[any_column] == ((const uint32_t *) from)[any_column]))
	COLORS_MEANS(gives((size_t) any_column >= n || ((const uint8_t *) to)[(size_t) any_column] == ((const uint8_t *) from)[(size_t) any_column]))
)
{
	memcpy(to, from, n);
}

/* ---- Matches ---- */

typedef struct {
	size_t tokens;
	size_t more;               /* all the bits after the codes */
	uint32_t uses[GREENS];
} Parsed;

/* In promises: v has the masks for n elements, and there is room for this
 * many tokens. */
#define MASKED(v, n) (object((v)->above, (v)->mask_size) && object((v)->left, (v)->mask_size) && \
	(v)->mask_size >= MASK(n) && (v)->mask_size <= VP8L_AREA)
#define TOKENS(v, n) (object((v)->tokens, sizeof(uint32_t) * (v)->tokens_room) && \
	(v)->tokens_room >= (n) && (v)->tokens_room <= VP8L_AREA + 9)
/* The bits behind the code of a token have the length which it says. */
#define TOKEN_RIGHT(token) IN_BITS((token) >> TOKEN_BITS, (token) >> TOKEN_MORE & 15)
#define SYMBOL_OF(token) ((token) & ((1 << TOKEN_MORE) - 1))
/* This is so for each of n tokens, */
anything(any_token);
#define TOKENS_RIGHT(tokens, n) whichever(any_token, n, TOKEN_RIGHT((tokens)[any_token]))
/* and of n tokens in the middle of others. */
anything(any_next);
#define NEXT_RIGHT(tokens, n) whichever(any_next, n, TOKEN_RIGHT((tokens)[any_next]))
/* The token of a distance follows that of its length, so there is none behind the last one. */
#define NO_LENGTH_LAST(tokens, n) ((n) == 0 || SYMBOL_OF((tokens)[(n) - 1]) < LITERALS)
/* For vp8l-table.c: any token, and the pixels from which on it and the next one stand for some */
#ifdef COLORS_SAYS
anything(any_spot);
static size_t spot_begin, spot_end;
/* any symbol, and how many tokens have it */
anything(any_symbol);
static uint32_t symbol_uses;
#define SPOTS , spot_begin, spot_end, symbol_uses
#define NO_USES(uses) (any_symbol < 0 || any_symbol >= GREENS || (uses)[any_symbol] == 0)
#define USES_SAY(uses, count) (symbol_uses <= (count) && (any_symbol < 0 || any_symbol >= GREENS || (uses)[any_symbol] == symbol_uses))
/* The token of a copy, as parse() makes it */
#define COPY_BITS(length) (30 - __builtin_clz((length) - 1))
#define COPY_TOKEN(length, left) ((LITERALS + 2 * COPY_BITS(length) + (((length) - 1) >> COPY_BITS(length))) | (COPY_BITS(length) + 1) << TOKEN_MORE | \
	((((length) - 1) & ((1u << COPY_BITS(length)) - 1)) | (unsigned) (left) << COPY_BITS(length)) << TOKEN_BITS)
#define COPIES(token, pixels, n, w) (spot_end > spot_begin + 2 && spot_end - spot_begin <= LENGTH_MAX && \
	(((token) == COPY_TOKEN((unsigned) (spot_end - spot_begin), 0) && COPIED(pixels, w)) || ((token) == COPY_TOKEN((unsigned) (spot_end - spot_begin), 1) && COPIED(pixels, 1))))
#define COPIED(pixels, d) (any_pixel < 0 || (size_t) any_pixel < spot_begin || (size_t) any_pixel >= spot_end || SAME_AS(pixels, d, (size_t) any_pixel))
/* The first one begins with the first pixel, the last one ends behind the last pixel, and each one is the index of a new pixel, or a copy. */
#define SPOT_SAYS(v, pixels, n, w, count, at) (any_spot < 0 || (size_t) any_spot >= (count) || (spot_begin < spot_end && spot_end <= (at) && (at) <= (n) && \
	(any_spot != 0 || spot_begin == 0) && ((size_t) any_spot + 1 != (count) || spot_end == (at)) && \
	((spot_end == spot_begin + 1 && (v)->tokens[any_spot] < LITERALS && INDEX_RIGHT(v, (int) (v)->tokens[any_spot], (pixels)[spot_begin])) || COPIES((v)->tokens[any_spot], pixels, n, w))))
#endif
#define READY(v, n, tokens) needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v)) needs(MASKED(v, n)) needs(TOKENS(v, tokens))

/* In writes(): what find_color() changes, and as its last part, the same for
 * scratch() with everything in this memory */
#define FOUND(v) (v)->count, (v)->hidden, (v)->far, (v)->moves, (v)->factor, bytes((v)->colors, sizeof((v)->colors)), bytes((v)->slots, sizeof((v)->slots))
#define SCRATCH(v) pointer((v)->scratch), (v)->scratch_room; (v)->scratch != NULL: whole((v)->scratch)

/* In promises: this picture has a color already, or no slot has its number, which isn't 0. */
#define COLORS_KNOWN(v) ((v)->picture >= 1 && ((v)->count >= 1 || whichever(any_slot, VP8L_SLOTS, (v)->slots[any_slot] >> 40 != (v)->picture)))

/* For vp8l-table.c: a slot of this picture has a color and its index, */
#define SLOT_RIGHT(v, slot) ((slot) >> 40 != (v)->picture || ((int) ((slot) & 255) < (v)->count && (v)->colors[(slot) & 255] == (uint32_t) ((slot) >> 8)))
/* as all slots do, */
#define SLOTS_RIGHT(v) whichever(any_slot, VP8L_SLOTS, SLOT_RIGHT(v, (v)->slots[any_slot]))
/* and this is the index of a pixel. */
#define INDEX_RIGHT(v, index, pixel) ((index) >= 0 && (index) < (v)->count && (v)->colors[(index) & 255] == ((pixel) < (v)->clear_below ? 0 : (pixel)))
/* The color with this index is still there, if it isn't -1. */
#define INDEX_KEPT(v, index) ((index) < 0 || ((index) < (v)->count && (v)->colors[(index) & 255] == before((v)->colors[(index) & 255])))

/* Proof: choose
 * Meaning: choose */
INLINE uint64_t
slot_at(const Vp8l *v, uint32_t i)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && i < VP8L_SLOTS && COLORS_KNOWN(v) && choose(any_slot, i))
	COLORS_MEANS(needs(VP8L_COUNT(v) && SLOTS_RIGHT(v)))
	writes()
	gives(v->count >= 1 || returned >> 40 != v->picture)
	COLORS_MEANS(gives(SLOT_RIGHT(v, returned)))
)
{
	return v->slots[i];
}

/* Enter all colors of this picture where another factor puts them. */
INLINE void
enter_colors(Vp8l *v)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v) && v->picture >= 1)
	writes(v->far, bytes(v->slots, sizeof(v->slots)))
	gives(VP8L_COUNT(v))
	COLORS_MEANS(gives(SLOTS_RIGHT(v)))
)
{
	v->far = 0;
	memset(v->slots, 0, sizeof(v->slots));
	for (int index = 0; index < v->count; index++)
	LOOP(
		writes(index, v->far, bytes(v->slots, sizeof(v->slots)))
		keeps(index >= 0 && index <= v->count && VP8L_COUNT(v))
		COLORS_MEANS(keeps(SLOTS_RIGHT(v)))
		lessens(v->count - index)
	) {
		const uint32_t first = color_place(v->colors[index], v->factor, 10);
		uint32_t i = first;
		/* Most slots are free. */
		for (int left = VP8L_SLOTS; left && v->slots[i]; left--)
		LOOP(writes(left, i) keeps(left >= 0 && i < VP8L_SLOTS) lessens(left))
			i = (i + 1) % VP8L_SLOTS;
		v->slots[i] = ((uint64_t) v->picture << 32 | v->colors[index]) << 8 | index;
		v->far |= (i - first) % VP8L_SLOTS >= FAR_PLACE;
	}
}

/* Do that until none is far from its place. */
static __attribute__((noinline)) void
move_colors(Vp8l *v)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v) && v->picture >= 1)
	COLORS_MEANS(needs(SLOTS_RIGHT(v)))
	writes(v->far, v->moves, v->factor, bytes(v->slots, sizeof(v->slots)))
	gives(VP8L_COUNT(v) && v->far == 0)
	COLORS_MEANS(gives(SLOTS_RIGHT(v)))
)
{
	for (; v->far && v->moves < MOST_MOVES; v->moves++)
	LOOP(
		writes(v->far, v->moves, v->factor, bytes(v->slots, sizeof(v->slots)))
		keeps(VP8L_COUNT(v))
		COLORS_MEANS(keeps(SLOTS_RIGHT(v)))
		lessens(MOST_MOVES - v->moves)
	) {
		v->factor = NEXT_FACTOR(v->factor);
		enter_colors(v);
	}
	v->far = 0;
}

/* Give a color the next index, and this slot. Returns -1 for one too many. */
static __attribute__((noinline)) int
new_color(Vp8l *v, uint32_t i, uint32_t distance, uint32_t color COLORS_MEANS(, int kept, int also_kept, int third_kept))
PROMISE(
	needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v) && COLORS_KNOWN(v) && i < VP8L_SLOTS)
	COLORS_MEANS(needs(SLOTS_RIGHT(v) && (color == 0 || color >= v->clear_below) && kept < v->count && also_kept < v->count && third_kept < v->count))
	writes(v->count, v->far, bytes(v->colors, sizeof(v->colors)), bytes(v->slots, sizeof(v->slots)))
	gives(VP8L_COUNT(v) && returned >= -1 && returned < LITERALS && v->count >= 1)
	COLORS_MEANS(gives(SLOTS_RIGHT(v)) gives(returned < 0 || INDEX_RIGHT(v, returned, color)) gives(INDEX_KEPT(v, kept) && INDEX_KEPT(v, also_kept) && INDEX_KEPT(v, third_kept)))
)
{
	if (v->count == LITERALS)
		return -1;
	v->slots[i] = ((uint64_t) v->picture << 32 | color) << 8 | v->count;
	v->colors[v->count] = color;
	v->far |= distance >= FAR_PLACE;
	return v->count++;
}

/* The index of a color in this picture, with the factor of v. Returns -1 for one too many. */
INLINE int
find_color(Vp8l *v, uint32_t factor, uint32_t color COLORS_MEANS(, int kept, int also_kept, int third_kept))
PROMISE(
	needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v) && COLORS_KNOWN(v))
	COLORS_MEANS(needs(SLOTS_RIGHT(v) && kept < v->count && also_kept < v->count && third_kept < v->count))
	writes(FOUND(v))
	gives(VP8L_COUNT(v) && v->count >= 1 && returned >= -1 && returned < LITERALS)
	COLORS_MEANS(gives(SLOTS_RIGHT(v)) gives(returned < 0 || INDEX_RIGHT(v, returned, color)) gives(INDEX_KEPT(v, kept) && INDEX_KEPT(v, also_kept) && INDEX_KEPT(v, third_kept)))
)
{
	if (color < v->clear_below) {
		v->hidden |= color;
		color = 0;
	}
	const uint64_t key = (uint64_t) v->picture << 32 | color;
	const uint32_t first = color_place(color, factor, 10);
	int again = 0;             /* did it go on with the first slot? */
	for (uint32_t i = first;;)
	LOOP(
		writes(i, again)
		keeps(i < VP8L_SLOTS && (again == 0 || again == 1) && ((i == entered(i) && !again) || v->count >= 1))
		lessens((again ? 1 : 2) * VP8L_SLOTS - i)
	)
	{
		const uint64_t slot = slot_at(v, i);
		if (slot >> 8 == key)
			return slot & 255;
		if (slot >> 40 != v->picture) {
			return new_color(v, i, (i - first) % VP8L_SLOTS, color COLORS_MEANS(, kept, also_kept, third_kept));
		}
		if (++i == VP8L_SLOTS) {
			if (again)               /* never, since most slots are free */
				return -1;
			again = 1;
			i = 0;
		}
	}
}

/* The number of bits which are set from bit i, up to LENGTH_MAX */
INLINE unsigned
mask_run(const uint8_t *mask, size_t i COLORS_MEANS(, size_t end))
PROMISE(
	needs(object(mask, MASK(i)) && i < VP8L_AREA)
	writes()
	gives(returned <= LENGTH_MAX)
	COLORS_MEANS(gives(RUN_SAYS(mask, i, returned, (size_t) any_pixel, any_pixel >= 0) && RUN_SAYS(mask, i, returned, end, 1)))
)
{
	const unsigned n = run_at(mask, i);
	return __builtin_expect(n > 56, 0) ? long_run(mask, i COLORS_MEANS(, end)) : n;
}

/* Find the tokens for a part of a plane, or of pixels if it is NULL. */
INLINE int
parse(Vp8l *v, const uint8_t *plane, const uint32_t *pixels, size_t from, size_t to, Parsed *result COLORS_MEANS(, int w))
{
	const uint8_t *const above = v->above, *const left = v->left;
	uint32_t *token = v->tokens;
	uint32_t *const uses = result->uses;
	size_t more = 0;
	COLORS_MEANS(symbol_uses = 0;)
	for (size_t i = from; i < to;)
	LOOP(
		writes(i, token, more, whole(v->tokens), bytes(result->uses, sizeof(result->uses)) COLORS_MEANS(SPOTS), FOUND(v))
		keeps(i >= from && i <= to + LENGTH_MAX && VP8L_COUNT(v) && (plane || COLORS_KNOWN(v)))
		keeps(together(token, v->tokens) && moved(token, v->tokens) <= sizeof(uint32_t) * ((i < to ? i : to) - from))
		keeps(moved(token, v->tokens) % sizeof(*token) == 0 && TOKENS_RIGHT(v->tokens, moved(token, v->tokens) / sizeof(*token)))
		COLORS_MEANS(keeps(plane || (SLOTS_RIGHT(v) && i <= to && SPOT_SAYS(v, pixels, to, w, moved(token, v->tokens) / sizeof(*token), i) && (token != v->tokens || i == from) && USES_SAY(result->uses, moved(token, v->tokens) / sizeof(*token)))))
		lessens(to + LENGTH_MAX - i)
	)
	{
		remember(token, v->tokens);
		COLORS_MEANS(const int spot = token - v->tokens == any_spot, kept = any_spot >= 0 && token - v->tokens > any_spot && v->tokens[any_spot] < LITERALS ? (int) v->tokens[any_spot] : -1;)
		COLORS_MEANS(if (spot) spot_begin = i;)
		const unsigned a = mask_run(above, i COLORS_MEANS(, to)), b = mask_run(left, i COLORS_MEANS(, to));
		const unsigned length = a > b ? a : b;
		if (length < 3) {
			const int symbol = plane ? plane[i] : find_color(v, v->factor, pixels[i] COLORS_MEANS(, kept, -1, -1));
			if (!plane && symbol < 0)
				return 415;
			if (!plane && v->far)
				move_colors(v);
			uses[symbol]++;
			*token++ = symbol;
			i++;
			COLORS_MEANS(symbol_uses += symbol == any_symbol;)
			COLORS_MEANS(if (spot) spot_end = i;)
			continue;
		}
		/* The prefix has the position of the first bit, and the second. */
		const unsigned x = length - 1, bits = 30 - __builtin_clz(x);
		const unsigned symbol = LITERALS + 2 * bits + (x >> bits);
		const unsigned rest = (x & ((1u << bits) - 1)) | (unsigned) (b > a) << bits;
		uses[symbol]++;
		*token++ = symbol | (bits + 1) << TOKEN_MORE | rest << TOKEN_BITS;
		more += bits + 1;
		i += length;
		COLORS_MEANS(symbol_uses += (int) symbol == any_symbol;)
		COLORS_MEANS(if (spot) spot_end = i;)
	}
	result->tokens = token - v->tokens;
	result->more += more;
	return 0;
}

static __attribute__((noinline)) int
parse_plane(Vp8l *v, const uint8_t *plane, size_t from, size_t to, Parsed *result)
PROMISE(
	READY(v, to, to - from)
	needs(object(plane, to) && object(result, sizeof(Parsed)) && from < to && to <= VP8L_AREA)
	writes(whole(v->tokens), FOUND(v), *result COLORS_MEANS(SPOTS))
	gives(returned == 0 && result->tokens <= to - from && VP8L_COUNT(v) && TOKENS_RIGHT(v->tokens, result->tokens))
)
{
	return parse(v, plane, NULL, from, to, result COLORS_MEANS(, 1));
}

/* Meaning: z3 */
static __attribute__((noinline)) int
parse_pixels(Vp8l *v, const uint32_t *pixels, size_t n, Parsed *result COLORS_MEANS(, int w))
PROMISE(
	READY(v, n, n)
	needs(COLORS_KNOWN(v) && object(pixels, sizeof(uint32_t) * n) && object(result, sizeof(Parsed)) && n >= 1 && n <= VP8L_AREA)
	COLORS_MEANS(needs(SLOTS_RIGHT(v) && w >= 1 && w <= n && MASK_SAYS(v->above, pixels, n, (size_t) w) && MASK_SAYS(v->left, pixels, n, (size_t) 1) && NO_USES(result->uses)))
	writes(whole(v->tokens), FOUND(v), *result COLORS_MEANS(SPOTS))
	gives(VP8L_COUNT(v) && ((returned == 0 && result->tokens <= n) || returned == 415))
	gives(returned || TOKENS_RIGHT(v->tokens, result->tokens))
	COLORS_MEANS(gives(returned || (SPOT_SAYS(v, pixels, n, w, result->tokens, n) && USES_SAY(result->uses, result->tokens))))
)
{
	return parse(v, NULL, pixels, 0, n, result COLORS_MEANS(, w));
}

/* ---- Search ---- */

enum { FARTHEST = 1 << 17 };     /* so that the bits of a distance fit into its token */

/* How many bytes from i equal those from j, which is before it: up to most.
 * It reads up to 15 bytes more. */
INLINE unsigned
equal_bytes(const uint8_t *plane, size_t i, size_t j, unsigned most)
PROMISE(
	needs(object(plane, i + most + 15) && j < i && i < VP8L_AREA && most >= 1 && most <= LENGTH_MAX)
	writes()
	gives(returned <= most)
)
{
	const uint8_t *const a = plane + i, *const b = plane + j;
	unsigned n = 0;
	for (;;)
	LOOP(
		writes(n)
		keeps(n % 16 == 0 && n < most)
		lessens(most - n)
	)
	{
		const unsigned other = wasm_i8x16_bitmask(wasm_i8x16_ne(wasm_v128_load(a + n), wasm_v128_load(b + n)));
		if (other) {
			n += __builtin_ctz(other);
			break;
		}
		n += 16;
		if (n >= most)
			break;
	}
	return n < most ? n : most;
}

/* How many bytes are equal, and the code for their distance */
typedef struct {
	unsigned length, code;
} Match;

/* How far to the left the pixels around those above are: four in the line above,
 * and three in the one before it. Then the codes of their distances */
static const int8_t near_dx[7] = { 1, -1, 2, -2, 0, 1, -1 };
static const uint8_t near_code[7] = { 3, 4, 9, 10, 5, 7, 8 };

/* Compare four bytes with those around the pixels above. */
INLINE Match
match_near(const uint8_t *plane, size_t i, int w, unsigned most, Match m)
PROMISE(
	needs(object(plane, i + most + 15) && i >= 2 * (size_t) w + 2 && i < VP8L_AREA && most >= 4 && most <= LENGTH_MAX)
	needs(w > 4 && w <= 8192 && m.length <= LENGTH_MAX && m.code >= 1 && m.code <= NEAR_CODES)
	writes()
	gives(returned.length <= LENGTH_MAX && returned.code >= 1 && returned.code <= NEAR_CODES)
)
{
	const uint8_t *const p = plane + i;
	const vec bytes = wasm_v128_load32_splat(p);
	const vec first = wasm_v128_load(p - w - 2), second = wasm_v128_load(p - 2 * w - 2);
	unsigned hits = wasm_i32x4_bitmask(wasm_i32x4_eq(bytes,
		pick8(first, 1, 2, 3, 4, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 7)));
	hits |= wasm_i32x4_bitmask(wasm_i32x4_eq(bytes,
		pick8(second, 2, 3, 4, 5, 1, 2, 3, 4, 3, 4, 5, 6, 3, 4, 5, 6))) << 4 & 0x70;
	for (; hits; hits &= hits - 1)
	LOOP(
		writes(hits, m)
		keeps(hits < 0x80 && m.length <= LENGTH_MAX && m.code >= 1 && m.code <= NEAR_CODES)
		lessens(hits)
	)
	{
		const int k = __builtin_ctz(hits);
		const unsigned other = equal_bytes(plane, i, i - (k < 4 ? w : 2 * w) - near_dx[k], most);
		if (other > m.length + 2) {
			m.length = other;
			m.code = near_code[k];
		}
	}
	return m;
}

/* Compare with the last place that had the same sixteen bytes. The differences
 * in a smooth alpha plane are often only zeros and ones, so it takes so many
 * of them to tell the patterns of its steps apart. */
INLINE Match
match_far(int32_t *recent, const uint8_t *plane, size_t i, int w, unsigned most, Match m)
PROMISE(
	needs(object(recent, sizeof(int32_t) * VP8L_PLACES) && object(plane, i + most + 15))
	needs(i < VP8L_AREA && most >= 4 && most <= LENGTH_MAX)
	needs(w >= 1 && w <= 8192 && m.length <= LENGTH_MAX && m.code >= 1 && m.code <= FARTHEST)
	writes(bytes(recent, sizeof(int32_t) * VP8L_PLACES))
	gives(returned.length <= LENGTH_MAX && returned.code >= 1 && returned.code <= FARTHEST)
)
{
	uint64_t a, b;
	memcpy(&a, plane + i, 8);
	memcpy(&b, plane + i + 8, 8);
	const uint32_t slot = (a * 0x9e3779b97f4a7c15u + b * 0xc2b2ae3d27d4eb4fu) >> 52;
	const size_t last = recent[slot];
	recent[slot] = i;
	/* There is none if it is -1. */
	if (last < i) {
		const unsigned other = equal_bytes(plane, i, last, most);
		/* A distance without a short code takes more bits. */
		if (other > m.length + 2) {
			const unsigned far = distance_code(i - last, w);
			if (far <= NEAR_CODES || (far <= FARTHEST && other > m.length + 4 && other > 6)) {
				m.length = other;
				m.code = far;
			}
		}
	}
	return m;
}

/* Find the tokens for the differences in a smooth alpha plane, with matches at
 * any distance. The token of the distance follows that of the length. There
 * are no tokens if they take more than `room`. */
STEP void
find_matches(Vp8l *v, const uint8_t *plane, int w, size_t n, size_t room, Parsed *result, uint32_t *distances)
PROMISE(
	needs(room >= 1 && room <= MANY_TOKENS)
	READY(v, n, room + 1)
	needs(object(plane, n) && object(result, sizeof(Parsed)) && object(distances, sizeof(uint32_t) * DISTANCES))
	needs(w >= 1 && w <= 8192 && n >= 1 && n <= VP8L_AREA)
	writes(whole(v->tokens), bytes(v->recent, sizeof(v->recent)), *result, whole(distances))
	gives(result->tokens <= room + 1 && TOKENS_RIGHT(v->tokens, result->tokens) && NO_LENGTH_LAST(v->tokens, result->tokens))
)
{
	const uint8_t *const above = v->above, *const left = v->left;
	uint32_t *token = v->tokens;
	uint32_t *const uses = result->uses;
	int32_t *const recent = v->recent;
	size_t more = 0;
	memset(recent, 0xff, sizeof(v->recent));
	for (size_t i = 0; i < n;)
	LOOP(
		writes(i, token, more, whole(v->tokens), bytes(v->recent, sizeof(v->recent)), result->tokens, bytes(result->uses, sizeof(result->uses)), whole(distances))
		keeps(i <= n + LENGTH_MAX && together(token, v->tokens) && moved(token, v->tokens) <= sizeof(uint32_t) * (i <= n ? i : n + 1))
		keeps(moved(token, v->tokens) % sizeof(*token) == 0 && TOKENS_RIGHT(v->tokens, moved(token, v->tokens) / sizeof(*token)))
		keeps(token == v->tokens || SYMBOL_OF(token[-1]) < LITERALS)
		keeps(moved(token, v->tokens) <= sizeof(uint32_t) * (room + 1))
		lessens(n + LENGTH_MAX - i)
	)
	{
		remember(token, v->tokens);
		if ((size_t) (token - v->tokens) >= room) {
			result->tokens = 0;
			return;
		}
		Match m = { run_at(above, i), 1 };
		unsigned other = run_at(left, i);
		if (m.length > 56)
			m.length = long_run(above, i COLORS_MEANS(, n));
		if (other > 56)
			other = long_run(left, i COLORS_MEANS(, n));
		if (other > m.length)
			m = (Match) { other, 2 };
		/* There is no memory behind the plane, so its last bytes only
		 * have runs. */
		enum { BEHIND = 15 };
		const size_t rest = n - i;
		if (m.length < 32 && rest >= 4 + BEHIND) {
			const unsigned most = rest - BEHIND < LENGTH_MAX ? rest - BEHIND : LENGTH_MAX;
			if (w > 4 && i >= 2 * (size_t) w + 2)
				m = match_near(plane, i, w, most, m);
			m = match_far(recent, plane, i, w, most, m);
		}
		if (m.length < 3) {
			uses[plane[i]]++;
			*token++ = plane[i];
			i++;
			continue;
		}
		token[0] = prefix_token(m.length, LITERALS);
		token[1] = prefix_token(m.code, 0);
		uses[token[0] & 511]++;
		distances[token[1] & 511]++;
		more += (token[0] >> TOKEN_MORE & 15) + (token[1] >> TOKEN_MORE & 15);
		token += 2;
		i += m.length;
	}
	result->tokens = token - v->tokens;
	result->more = more;
}

int
make_tables(Vp8l *v, size_t n, size_t tokens)
{
	if (tokens > v->tokens_room) {
		free(v->tokens);
		v->tokens = malloc(tokens * sizeof(*v->tokens));
		v->tokens_room = v->tokens ? tokens : 0;
	}
	const size_t bytes = MASK(n);
	if (bytes > v->mask_size) {
		free(v->above);
		free(v->left);
		v->above = malloc(bytes);
		v->left = v->above ? malloc(bytes) : NULL;
		if (!v->left) {
			free(v->above);
			v->above = NULL;
		}
		v->mask_size = v->left ? bytes : 0;
	}
	return v->tokens_room >= tokens && v->mask_size >= bytes;
}

static void *
scratch(Vp8l *v, size_t bytes)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && bytes >= 1 && bytes <= 4 * VP8L_AREA)
	needs(VP8L_SCRATCH(v))
	writes(pointer(v->scratch), v->scratch_room, heap)
	frees(v->scratch)
	gives(VP8L_SCRATCH_THEN(v))
	gives(points(returned, v->scratch) && (returned == NULL || v->scratch_room >= bytes))
)
{
	if (bytes > v->scratch_room) {
		free(v->scratch);
		v->scratch = malloc(bytes);
		v->scratch_room = v->scratch ? bytes : 0;
	}
	return v->scratch;
}

/* ---- Tokens ---- */

/* Codes of only zeros for the other channels, and a code for two distances: 0
 * is the pixel above, and 1 the left one. */
static void
put_near_codes(Bits *b)
{
	put_zeros(b);
	put(b, 3 | 1 << 4, 12);
	spill(b);
}

/* Read one of n tokens. This is another case for "choose" in contracts.h.
 * Proof: choose */
INLINE uint32_t
token_at(const uint32_t *token, const uint32_t *tokens, size_t n)
PROMISE(
	needs(n >= 1 && n <= VP8L_AREA + 1 && object(tokens, sizeof(*tokens) * n) && within(tokens, token, tokens + (n - 1)))
	needs(moved(token, tokens) % sizeof(*token) == 0 && NEXT_RIGHT(tokens, n) && choose(any_next, moved(token, tokens) / sizeof(*token)))
	writes()
	gives(returned == *token && TOKEN_RIGHT(returned))
)
{
	(void) tokens, (void) n;
	return *token;
}

/* A token has at most 30 bits. So it completes at most four bytes. */
STEP void
write_tokens(Bits *b, const uint32_t *tokens, size_t n, const uint32_t *codes)
PROMISE(
	needs(object(b, sizeof(Bits)) && object(b->out, 4 * n + 8) && PENDING(b, 7) && n >= 1 && n <= VP8L_AREA + 1)
	needs(object(tokens, sizeof(*tokens) * n) && NEXT_RIGHT(tokens, n))
	needs(object(codes, sizeof(*codes) * SYMBOLS) && CODES_RIGHT(codes, SYMBOLS, 15))
	writes(*b, whole(b->out))
	gives(WROTE(b, 4 * n))
)
{
	uint8_t *out = b->out;
	uint64_t bits = b->bits;
	unsigned used = b->used;
	for (size_t i = 0; i < n; i++)
	LOOP(
		writes(i, out, bits, used, whole(b->out))
		keeps(i <= n && used <= 7 && IN_BITS(bits, used) && together(out, b->out) && moved(out, b->out) <= 4 * i)
		lessens(n - i)
	)
	{
		remember(out, b->out);
		const uint32_t token = token_at(tokens + i, tokens, n);
		const uint32_t code = code_at(codes, token & ((1 << TOKEN_MORE) - 1), SYMBOLS, 15);
		const uint32_t x = (code & 0xffff) | token >> TOKEN_BITS << (code >> 16);
		WORD_CHECK(used <= 7 && IN_BITS(bits, used) && IN_BITS(x, (code >> 16) + (token >> TOKEN_MORE & 15)), "a token gives clean bits");
		WORD_CHECK(IN_BITS(code & 0xffff, code >> 16) && TOKEN_RIGHT(token), "its code and the others don't overlap");
		bits |= (uint64_t) x << used;
		used += (code >> 16) + (token >> TOKEN_MORE & 15);
		memcpy(out, &bits, 8);
		out += used / 8;
		bits >>= used & 56;
		used &= 7;
	}
	*b = (Bits) { out, bits, used };
}

/* The same for the tokens of find_matches(). If the last one is a length, the
 * token of its distance follows. Returns the number of all of them. */
STEP size_t
write_searched(Bits *b, const uint32_t *tokens, size_t n, const uint32_t *codes, const uint32_t *distances)
PROMISE(
	needs(object(b, sizeof(Bits)) && object(b->out, 4 * n + 12) && PENDING(b, 7) && n >= 1 && n <= VP8L_AREA + 1)
	needs(object(tokens, sizeof(*tokens) * (n + 1)) && NEXT_RIGHT(tokens, n))
	needs(SYMBOL_OF(tokens[n - 1]) < LITERALS || TOKEN_RIGHT(tokens[n]))
	needs(object(codes, sizeof(*codes) * SYMBOLS) && CODES_RIGHT(codes, SYMBOLS, 15))
	needs(object(distances, sizeof(*distances) * SYMBOLS) && CODES_RIGHT(distances, SYMBOLS, 15))
	writes(*b, whole(b->out))
	gives(WROTE(b, 4 * n + 4) && returned >= n && returned <= n + 1)
)
{
	Bits t = *b;
	const uint32_t *token = tokens;
	for (const uint32_t *const end = tokens + n; token < end;)
	LOOP(
		writes(token, t, whole(b->out))
		keeps(together(token, tokens) && moved(token, tokens) % sizeof(*token) == 0 && moved(token, tokens) <= sizeof(*token) * (n + 1))
		keeps(PENDING(&t, 7) && together(t.out, b->out) && moved(t.out, b->out) <= moved(token, tokens))
		lessens(sizeof(*token) * (n + 1) - moved(token, tokens))
	)
	{
		remember(token, tokens);
		remember(t.out, b->out);
		const uint32_t first = token_at(token, tokens, n);
		const unsigned symbol = first & ((1 << TOKEN_MORE) - 1);
		const uint32_t code = code_at(codes, symbol, SYMBOLS, 15);
		put(&t, code & 0xffff, code >> 16);
		put(&t, first >> TOKEN_BITS, first >> TOKEN_MORE & 15);
		token++;
		if (symbol >= LITERALS) {
			spill(&t);
			const uint32_t second = token < end ? token_at(token, tokens, n) : *token;
			const uint32_t distance = code_at(distances, second & ((1 << TOKEN_MORE) - 1), SYMBOLS, 15);
			put(&t, distance & 0xffff, distance >> 16);
			put(&t, second >> TOKEN_BITS, second >> TOKEN_MORE & 15);
			token++;
		}
		spill(&t);
	}
	*b = t;
	return token - tokens;
}

/* Facts for a proof: `now` tokens from the i-th on, and the one behind them
 * Proof: choose */
INLINE void
tokens_from(const uint32_t *tokens, size_t n, size_t i, size_t now)
PROMISE(
	needs(n <= VP8L_AREA + 1 && object(tokens, sizeof(*tokens) * (n + 1)) && i < n && now >= 1 && now <= n - i)
	needs(TOKENS_RIGHT(tokens, n) && choose(any_token, i + any_next))
	writes()
	gives(NEXT_RIGHT(tokens + i, now))
)
{
	(void) tokens, (void) n, (void) i, (void) now;
}

/* Proof: choose */
INLINE void
token_behind(const uint32_t *tokens, size_t n, size_t i, size_t now)
PROMISE(
	needs(n <= VP8L_AREA + 1 && object(tokens, sizeof(*tokens) * (n + 1)) && i < n && now >= 1 && now <= n - i)
	needs(TOKENS_RIGHT(tokens, n) && NO_LENGTH_LAST(tokens, n) && choose(any_token, i + now))
	writes()
	gives(SYMBOL_OF(tokens[i + now - 1]) < LITERALS || TOKEN_RIGHT(tokens[i + now]))
)
{
	(void) tokens, (void) n, (void) i, (void) now;
}

/* Write all tokens to a place with this much room, with codes for the
 * distances after a search. The sum of their bits made sure that they fit. But a proof
 * can't know this, so each step only gets as many as fit in any case.
 * Returns 0 if some are left, which never happens. */
static int
write_all(Bits *b, size_t room, const uint32_t *tokens, size_t n, const uint32_t *codes, const uint32_t *distances)
PROMISE(
	needs(object(b, sizeof(Bits)) && object(b->out, room) && PENDING(b, 7) && room >= 8 && room <= MOST_BUFFER)
	needs(object(tokens, sizeof(*tokens) * (n + 1)) && n <= VP8L_AREA + 1 && TOKENS_RIGHT(tokens, n))
	needs(object(codes, sizeof(*codes) * SYMBOLS) && CODES_RIGHT(codes, SYMBOLS, 15))
	needs(missing(distances) || (object(distances, sizeof(*distances) * SYMBOLS) && CODES_RIGHT(distances, SYMBOLS, 15)))
	needs(distances == NULL || NO_LENGTH_LAST(tokens, n))
	writes(*b, whole(b->out))
	gives(WROTE(b, room - 8))
)
{
	uint8_t *const start = b->out;
	for (size_t i = 0; i < n;)
	LOOP(
		writes(i, *b, whole(start))
		keeps(i <= n + 1 && PENDING(b, 7) && together(b->out, start) && moved(b->out, start) <= room - 8)
		lessens(n + 1 - i)
	)
	{
		remember(b->out, start);
		const size_t left = room - (b->out - start);
		if (left < 16)
			return 0;
		const size_t fit = left / 4 - 3, now = fit < n - i ? fit : n - i;
		tokens_from(tokens, n, i, now);
		if (distances) {
			token_behind(tokens, n, i, now);
			i += write_searched(b, tokens + i, now, codes, distances);
		}
		else {
			write_tokens(b, tokens + i, now, codes);
			i += now;
		}
	}
	return 1;
}

/* Append the bytes before b, and all tokens. They have this number of bits.
 * The distances have codes after a search. Returns 0 if memory runs out. */
static int
append_tokens(const Vp8l *v, const Parsed *p, size_t bits, const uint32_t *codes, const uint32_t *distances,
	const uint8_t *head, Bits b, Buffer *out)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && object(p, sizeof(Parsed)) && TOKENS(v, p->tokens + 1) && p->tokens <= VP8L_AREA + 1)
	needs(TOKENS_RIGHT(v->tokens, p->tokens))
	needs(object(codes, sizeof(*codes) * SYMBOLS) && CODES_RIGHT(codes, SYMBOLS, 15))
	needs(missing(distances) || (object(distances, sizeof(*distances) * SYMBOLS) && CODES_RIGHT(distances, SYMBOLS, 15)))
	needs(distances == NULL || NO_LENGTH_LAST(v->tokens, p->tokens))
	needs(object(head, HEAD) && within(head, b.out, head + HEAD) && PENDING(&b, 7))
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(heap, BUFFER_ALL(out))
	frees(out->data)
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
)
{
	const size_t start = b.out - head;
	if (!buffer_reserve(out, start + bits / 8 + SPARE))
		return 0;
	uint8_t *const to = out->data + out->size;
	copy_data(to, head, start);
	b.out = to + start;
	if (!write_all(&b, out->room - out->size - start, v->tokens, p->tokens, codes, distances))
		return 0;
	out->size = b.out - out->data + (b.used > 0);
	return 1;
}

/* ---- Alpha planes ---- */

enum { NO_FILTER = 0, HORIZONTAL = 1, GRADIENT = 3 };

/* The end of the group that begins at i */
#define GROUP_END(i, n) ((n) - (i) < GROUP ? (n) : (i) + GROUP)

/* Find the runs of a plane. They end with their group. */
static void
mark_runs(Vp8l *v, const uint8_t *plane, int w, size_t n)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && MASKED(v, n))
	needs(object(plane, n) && w >= 1 && w <= n && n <= VP8L_AREA)
	writes(whole(v->above), whole(v->left))
)
{
	uint8_t *const above = v->above, *const left = v->left;
	compare_bytes(plane, n, w, above);
	compare_bytes(plane, n, 1, left);
	for (size_t i = 0; i < n; i += GROUP)
	LOOP(
		writes(i, whole(v->above), whole(v->left))
		keeps(i <= n + GROUP)
		lessens(n + GROUP - i)
	)
	{
		above[i / 8] &= ~1;
		left[i / 8] &= ~1;
	}
}

/* Find the tokens of one group after the other. Those of the last one stay,
 * and p gets the uses from all of them. */
static void
parse_groups(Vp8l *v, const uint8_t *plane, size_t n, Parsed *p)
PROMISE(
	READY(v, n, GROUP_END(0, n) + 1)
	needs(object(plane, n) && object(p, sizeof(Parsed)) && n >= 1 && n <= VP8L_AREA && p->tokens <= GROUP_END(0, n))
	writes(whole(v->tokens), FOUND(v), *p)
	gives(VP8L_COUNT(v) && p->tokens <= GROUP_END(0, n) && TOKENS_RIGHT(v->tokens, p->tokens))
)
{
	for (size_t i = 0; i < n; i += GROUP)
	LOOP(
		writes(i, whole(v->tokens), FOUND(v), *p)
		keeps(i <= n + GROUP && VP8L_COUNT(v) && p->tokens <= GROUP_END(0, n) && (i == 0 || TOKENS_RIGHT(v->tokens, p->tokens)))
		lessens(n + GROUP - i)
	)
		parse_plane(v, plane, i, GROUP_END(i, n), p);
}

/* Write the tokens of all groups to a place with this much room. If there are
 * several groups, they are found again. Returns 0 if some are left, which
 * never happens. */
static int
write_groups(Vp8l *v, const uint8_t *plane, size_t n, Parsed *p, const uint32_t *codes, Bits *b, size_t room)
PROMISE(
	READY(v, n, GROUP_END(0, n) + 1)
	needs(object(plane, n) && object(p, sizeof(Parsed)) && n >= 1 && n <= VP8L_AREA && p->tokens <= GROUP_END(0, n))
	needs(TOKENS_RIGHT(v->tokens, p->tokens))
	needs(object(codes, sizeof(*codes) * SYMBOLS) && CODES_RIGHT(codes, SYMBOLS, 15))
	needs(object(b, sizeof(Bits)) && object(b->out, room) && PENDING(b, 7) && room >= 8 && room <= MOST_BUFFER)
	writes(whole(v->tokens), FOUND(v), *p, *b, whole(b->out))
	gives(VP8L_COUNT(v))
)
{
	uint8_t *const start = b->out;
	for (size_t i = 0; i < n; i += GROUP)
	LOOP(
		writes(i, whole(v->tokens), FOUND(v), *p, *b, whole(start))
		keeps(i <= n + GROUP && VP8L_COUNT(v) && p->tokens <= GROUP_END(0, n) && TOKENS_RIGHT(v->tokens, p->tokens))
		keeps(PENDING(b, 7) && together(b->out, start) && moved(b->out, start) <= room - 8)
		lessens(n + GROUP - i)
	)
	{
		remember(b->out, start);
		if (n > GROUP)
			parse_plane(v, plane, i, GROUP_END(i, n), p);
		if (!write_all(b, room - (b->out - start), v->tokens, p->tokens, codes, NULL))
			return 0;
	}
	return 1;
}

/* Append a plane, unless this takes more than `most` bytes. */
static int
add_plane(Vp8l *v, const uint8_t *plane, int w, size_t n, int filter, size_t most, Buffer *out)
PROMISE(
	READY(v, n, GROUP_END(0, n) + 1)
	needs(object(plane, n) && w >= 1 && w <= n && n <= VP8L_AREA && (filter == NO_FILTER || filter == HORIZONTAL || filter == GRADIENT))
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(whole(v->above), whole(v->left), whole(v->tokens), FOUND(v), heap, BUFFER_ALL(out))
	frees(out->data)
	gives(BUFFER_THEN(out) && out->size >= before(out->size))
	gives(VP8L_COUNT(v) && (returned == 0 || returned == 413))
)
{
	Parsed p = { 0 };
	uint32_t codes[SYMBOLS] = { 0 };
	uint8_t head[CODE_ROOM + 16];
	mark_runs(v, plane, w, n);
	parse_groups(v, plane, n, &p);

	/* Compressed. Then no transform, no color cache and no groups of codes. */
	Bits b = { head, 0, 0 };
	put(&b, 1 | filter << 2, 8 + 3);
	const size_t bits = p.more + write_token_code(&b, p.uses, GREENS, codes);
	put_near_codes(&b);
	const size_t start = b.out - head;
	const size_t size = start + (b.used + bits + 7) / 8, stored = n + 1;
	if ((size < stored ? size : stored) > most)
		return 0;
	if (!buffer_reserve(out, size < stored ? size + SPARE : stored))
		return 413;
	uint8_t *const to = out->data + out->size;
	if (size >= stored) {
		to[0] = filter << 2;
		copy_data(to + 1, plane, n);
		out->size += stored;
		return 0;
	}
	copy_data(to, head, start);
	b.out = to + start;
	if (!write_groups(v, plane, n, &p, codes, &b, out->room - out->size - start))
		return 413;
	out->size += size;
	return 0;
}

/* 16 values without what the left ones, those above, and those above the left
 * ones say: left + up - corner, but within a byte */
INLINE vec
less_gradient(vec now, vec left, vec up, vec corner)
{
	const vec low = wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(left), wasm_i16x8_sub(wasm_u16x8_extend_low_u8x16(up), wasm_u16x8_extend_low_u8x16(corner)));
	const vec high = wasm_i16x8_add(wasm_u16x8_extend_high_u8x16(left), wasm_i16x8_sub(wasm_u16x8_extend_high_u8x16(up), wasm_u16x8_extend_high_u8x16(corner)));
	return wasm_i8x16_sub(now, wasm_u8x16_narrow_i16x8(low, high));
}

/* Replace the values of a row by the differences to those which continue the
 * gradient, or to the left ones. The first value has the one above it on its
 * left. The first row has none above it. */
INLINE void
filter_row(const uint8_t *row, const uint8_t *above, int w, uint8_t *out, int horizontal)
PROMISE(
	needs(object(row, w) && object(out, w) && w >= 1 && w <= 8192)
	needs(missing(above) || object(above, w))
	writes(whole(out))
)
{
	if (above)
		out[0] = row[0] - above[0];
	if (horizontal)
		above = NULL;
	int x = 1;
	for (; x + 16 <= w; x += 16)
	COUNTS(x, w, whole(out))
	{
		const vec none = wasm_i8x16_splat(0), up = above ? wasm_v128_load(above + x) : none, corner = above ? wasm_v128_load(above + x - 1) : none;
		wasm_v128_store(out + x, less_gradient(wasm_v128_load(row + x), wasm_v128_load(row + x - 1), up, corner));
	}
	for (; x < w; x++)
	COUNTS(x, w, whole(out))
	{
		const int guess = above ? row[x - 1] + above[x] - above[x - 1] : row[x - 1];
		out[x] = row[x] - (guess < 0 ? 0 : guess > 255 ? 255 : guess);
	}
}

/* The same for all rows. line has the original one meanwhile. */
STEP void
filter_gradient(uint8_t *plane, int w, size_t n, uint8_t *line, int horizontal)
PROMISE(
	needs(object(plane, n) && object(line, w) && w >= 1 && w <= 8192 && w <= n && n <= VP8L_AREA)
	writes(whole(plane), whole(line))
)
{
	/* From the last row to the first */
	for (size_t at = n; at >= (size_t) w;)
	LOOP(
		writes(at, whole(plane), whole(line))
		keeps(at <= n)
		lessens(at)
	)
	{
		at -= w;
		uint8_t *const out = plane + at;
		copy_data(line, out, w);
		filter_row(line, at >= (size_t) w ? out - w : NULL, w, out, horizontal);
	}
}

/* Is there a small change within four pixels, as in a gradient? */
INLINE int
alpha_step(const uint8_t *plane, int w, int h, int k)
PROMISE(
	needs(object(plane, (size_t) w * h) && VP8L_SIDES(w, h) && w >= 8 && h >= 8 && k >= 0 && k < 16)
	writes()
	gives(returned == 0 || returned == 1)
)
{
	const int x = 4 + (k * 5 % 16) * (w - 4) / 16, y = 4 + k * (h - 4) / 16;
	const size_t i = (size_t) y * w + x;
	/* This never happens, but a proof can't know it. */
	if (i < 4 * (size_t) w || i >= (size_t) w * h)
		return 0;
	const int value = plane[i], dx = abs(value - plane[i - 4]), dy = abs(value - plane[i - 4 * w]);
	return value > 0 && value < 255 && dx <= 8 && dy <= 8 && dx + dy > 0;
}

/* Is nearly all of a plane a gradient? Look at 16 pixels in different rows and
 * columns, which aren't on one line: a gradient can wrap there.
 * Proof: unwind smooth_alpha.0:17 */
static int
smooth_alpha(const uint8_t *plane, int w, int h)
PROMISE(
	needs(object(plane, (size_t) w * h) && VP8L_SIDES(w, h))
	writes()
)
{
	if (w < 8 || h < 8)
		return 0;
	int slopes = 0;
	for (int k = 0; k < 16; k++)
		slopes += alpha_step(plane, w, h, k);
	return slopes >= 12;
}

/* The differences of a plane with a filter. The steps of a slanted gradient are
 * the same again several rows further, so look for matches. If there are more
 * than `room` tokens, only runs remain after the horizontal filter, and nothing
 * is added after the other one. */
STEP int
add_matches(Vp8l *v, const uint8_t *plane, int w, size_t n, int filter, size_t room, size_t most, Buffer *out)
PROMISE(
	needs(filter == HORIZONTAL ? room >= GROUP_END(0, n) : filter == GRADIENT && room >= 1)
	needs(room <= MANY_TOKENS)
	READY(v, n, room + 2)
	needs(object(plane, n) && w >= 1 && w <= 8192 && w <= n && n <= VP8L_AREA)
	needs(object(out, sizeof(Buffer)) && BUFFER(out))
	writes(whole(v->above), whole(v->left), whole(v->tokens), FOUND(v), bytes(v->recent, sizeof(v->recent)), heap, BUFFER_ALL(out))
	frees(out->data)
	gives(VP8L_COUNT(v))
	gives(BUFFER_THEN(out) && out->size >= before(out->size) && (returned == 0 || returned == 413))
)
{
	Parsed p = { 0 };
	uint32_t distances[DISTANCES] = { 0 }, codes[SYMBOLS] = { 0 }, distance_codes[SYMBOLS] = { 0 };
	mark_runs(v, plane, w, n);
	find_matches(v, plane, w, n, room, &p, distances);
	if (!p.tokens)
		return filter == HORIZONTAL ? add_plane(v, plane, w, n, filter, most, out) : 0;
	uint8_t head[HEAD];
	Bits b = { head, 0, 0 };
	put(&b, 1 | filter << 2, 8 + 3);
	size_t bits = p.more + write_token_code(&b, p.uses, GREENS, codes);
	put_zeros(&b);
	bits += write_token_code(&b, distances, DISTANCES, distance_codes);
	if ((b.out - head) + (b.used + bits + 7) / 8 > most)
		return 0;
	return append_tokens(v, &p, bits, codes, distance_codes, head, b, out) ? 0 : 413;
}

/* Proof: parts 3 */
int
vp8l_alpha(Vp8l *v, uint8_t *plane, int w, int h, int search, Buffer *out)
{
	const size_t n = (size_t) w * h, start = out->size;
	const int smooth = search && smooth_alpha(plane, w, h);
	v->intact = !smooth;
	if (!make_tables(v, n, GROUP_END(0, n) + 1 + smooth))
		return 413;
	int status = add_plane(v, plane, w, n, NO_FILTER, n + 1, out);
	const size_t size = out->size - start;
	/* Edges are smaller without a filter, but smooth transitions are not. */
	if (status || !search || (!smooth && 16 * size < 5 * n))
		return status;
	v->intact = 0;
	uint8_t *const line = scratch(v, w);
	if (!line)
		return 413;
	filter_gradient(plane, w, n, line, smooth);
	/* A smaller one takes the place of the first. */
	out->size = start;
	status = smooth ? add_matches(v, plane, w, n, HORIZONTAL, GROUP_END(0, n), size - 1, out) : add_plane(v, plane, w, n, GRADIENT, size - 1, out);
	if (out->size == start)
		out->size += size;
	return status;
}

void
vp8l_alpha_again(Vp8l *v, uint8_t *plane, int w, int h, Buffer *out)
{
	/* If there is a token for every other pixel, like for dots, it would only take time. */
	const size_t n = (size_t) w * h, most = n < FEW_PIXELS ? n : n / 2, room = most < MANY_TOKENS ? most : MANY_TOKENS, first = out->size;
	if (!v->intact || !first || !make_tables(v, n, room + 2))
		return;
	uint8_t *const line = scratch(v, w);
	if (!line)
		return;
	v->intact = 0;
	filter_gradient(plane, w, n, line, 0);
	/* The second payload is behind the first one until it is complete. */
	const int status = add_matches(v, plane, w, n, GRADIENT, room, first - 1, out);
	const size_t size = out->size - first;
	const int shorter = !status && size && size < first;
	if (shorter)
		memmove(out->data, out->data + first, size);
	out->size = shorter ? size : first;
}

/* ---- Pictures with few colors ---- */

/* Green, red, blue and alpha of a pixel, in the order of their codes */
static const uint8_t channel_shift[4] = { 8, 16, 0, 24 };

/* Write the codes for the differences of colors, one for each channel.
 * Proof: unwind write_color_codes.1:5 */
static void
write_color_codes(Bits *b, const uint32_t *colors, int n, uint32_t codes[4][LITERALS])
PROMISE(
	needs(BITS(b, 4 * CODE_ROOM))
	needs(object(colors, sizeof(*colors) * n) && object(codes, 4 * sizeof(codes[0])) && n >= 0 && n <= LITERALS)
	writes(*b, whole(b->out), whole(codes))
	gives(WROTE(b, 4 * (CODE_ROOM - 8)))
	gives(CODES_RIGHT(codes[0], LITERALS, 15) && CODES_RIGHT(codes[1], LITERALS, 15))
	gives(CODES_RIGHT(codes[2], LITERALS, 15) && CODES_RIGHT(codes[3], LITERALS, 15))
)
{
	uint32_t uses[4][LITERALS] = { { 0 } };
	memset(codes, 0, 4 * sizeof(codes[0]));
	for (int c = 0; c < 4; c++) {
		uint32_t last = 0;
		for (int i = 0; i < n; i++)
		COUNTS(i, n, last, whole(uses))
		{
			const uint32_t x = colors[i] >> channel_shift[c];
			uses[c][(x - last) & 255]++;
			last = x;
		}
		write_byte_code(b, uses[c], codes[c]);
	}
}

/* Write the colors as the differences to the one before. */
STEP void
write_colors(Bits *b, const uint32_t *colors, int n)
PROMISE(
	needs(BITS(b, COLORS_ROOM))
	needs(object(colors, sizeof(*colors) * n) && n >= 0 && n <= LITERALS)
	writes(*b, whole(b->out))
	gives(WROTE(b, COLORS_ROOM - 8))
)
{
	uint32_t codes[4][LITERALS];
	write_color_codes(b, colors, n, codes);
	PUT_ZERO(b);
	Bits t = *b;
	uint32_t last = 0;
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, t, last, whole(b->out))
		keeps(i >= 0 && i <= n && t.used <= 7 + 15 && GOT(t, b->out, 7 + 4 + 60 * (unsigned) i))
		lessens(n - i)
	)
	{
		for (int c = 0; c < 4; c++)
		LOOP(
			writes(c, t, whole(b->out))
			keeps(c >= 0 && c <= 4 && t.used <= 7 + 15 && GOT(t, b->out, 7 + 4 + 60 * (unsigned) i + 15 * (unsigned) c))
			lessens(4 - c)
		)
		{
			const uint32_t code = code_at(codes[c], ((colors[i] >> channel_shift[c]) - (last >> channel_shift[c])) & 255, LITERALS, 15);
			remember(t.out, b->out);
			spill(&t);
			put(&t, code & 0xffff, code >> 16 & 15);
		}
		last = colors[i];
	}
	remember(t.out, b->out);
	spill(&t);
	*b = t;
}

/* In promises of functions that go through all rows. Only the first one of them
 * has to find out how large this product can be. */
#define ROWS(pixels, stride, w, h) (VP8L_PICTURE(pixels, stride, w, h) && VP8L_REACH(stride, w, h) <= VP8L_AREA)
/* The same without a product: how far the rows reach is an argument. */
#define REACHING(pixels, reach, stride, w) (object(pixels, sizeof(uint32_t) * (reach)) && \
	(w) >= 1 && (w) <= (stride) && (stride) <= 8192 && (reach) >= (w) && (reach) <= VP8L_AREA)

/* Copy the rows of a picture without what is between them. */
static void
join_rows(const uint32_t *pixels, int stride, int w, int h, uint32_t *copy)
PROMISE(
	needs(object(copy, sizeof(*copy) * ((size_t) w * h)) && ROWS(pixels, stride, w, h))
	writes(whole(copy))
	COLORS_MEANS(gives(SAME_PLACE(copy, pixels, stride, w, h)))
)
{
	const size_t n = (size_t) w * h, last = VP8L_REACH(stride, w, h) - w;
	COLORS_MEANS(ROWS_BEGIN(stride, w, h, n))
	/* All rows are within n pixels, but a proof can't know this. */
	for (size_t from = 0, to = 0; from <= last && to <= n - w; from += stride, to += w COLORS_MEANS(, y++))
	LOOP(
		writes(from, to, whole(copy) COLORS_MEANS(, y))
		keeps(from <= last + stride && to <= n)
		COLORS_MEANS(keeps(ROWS_THERE(stride, w, h, from, to)) keeps(!inside || any_row >= y || copy[here] == pixels[there]))
		lessens(n - to)
	)
	{
		COLORS_MEANS(ROWS_NEXT(stride, w, h))
		copy_data(copy + to, pixels + from, w * sizeof(*copy));
	}
	COLORS_MEANS(ROWS_END(stride, w, h))
}

static const uint32_t *
remove_padding(Vp8l *v, const uint32_t *pixels, int stride, int w, int h)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && VP8L_SCRATCH(v))
	needs(ROWS(pixels, stride, w, h))
	writes(heap, SCRATCH(v))
	frees(v->scratch)
	gives(VP8L_SCRATCH_THEN(v))
	gives(points(returned, (uint32_t *) v->scratch) && (returned == NULL || v->scratch_room >= sizeof(uint32_t) * ((size_t) w * h)))
	COLORS_MEANS(gives(returned == NULL || SAME_PLACE((const uint32_t *) v->scratch, pixels, stride, w, h)))
)
{
	uint32_t *const copy = scratch(v, sizeof(*copy) * ((size_t) w * h));
	if (copy)
		join_rows(pixels, stride, w, h, copy);
	return copy;
}

/* Replace 16 pixels by the indices of their colors. They begin and end with the last
 * color and its index. The next 16 bytes can change, too. Returns 0 for one color
 * too many. Meaning: values; bytewise */
INLINE int
index_sixteen(Vp8l *v, uint32_t factor, const uint32_t *pixels, uint8_t *plane, uint32_t *last, int *index COLORS_MEANS(, int spot, int kept, int also_kept))
PROMISE(
	needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v) && v->count >= 1 && v->picture >= 1)
	needs(object(pixels, sizeof(*pixels) * 16) && object(plane, SLACK) && object(last, sizeof(*last)) && object(index, sizeof(*index)))
	COLORS_MEANS(needs(SLOTS_RIGHT(v) && INDEX_RIGHT(v, *index, *last) && kept < v->count && also_kept < v->count))
	writes(FOUND(v), bytes(plane, SLACK), *last, *index)
	gives(VP8L_COUNT(v) && v->count >= 1)
	/* The pixel at `spot` gets the right index, and two others from before stay right. */
	COLORS_MEANS(gives(!returned || (SLOTS_RIGHT(v) && INDEX_RIGHT(v, *index, *last))) gives(!returned || (INDEX_KEPT(v, kept) && INDEX_KEPT(v, also_kept))))
	COLORS_MEANS(gives(!returned || spot < 0 || spot >= 16 || INDEX_RIGHT(v, plane[spot], pixels[spot])))
)
{
	COLORS_MEANS(int done = 0;)     /* how many of the pixels are behind the last new color, or are it */
	wasm_v128_store(plane, wasm_i8x16_splat(*index));
	/* Each new color goes on up to the next one. */
	for (uint32_t others = changes(pixels, *last COLORS_MEANS(, spot)) COLORS_MEANS(, all = others); others; others &= others - 1)
	LOOP(
		writes(others, FOUND(v), bytes(plane, SLACK), *last, *index COLORS_MEANS(, done))
		keeps(others >> 16 == 0 && VP8L_COUNT(v) && v->count >= 1)
		COLORS_MEANS(keeps(SLOTS_RIGHT(v) && INDEX_RIGHT(v, *index, *last)))
		COLORS_MEANS(keeps(kept < 0 || (kept < v->count && v->colors[kept & 255] == entered(v->colors[kept & 255]))))
		COLORS_MEANS(keeps(also_kept < 0 || (also_kept < v->count && v->colors[also_kept & 255] == entered(v->colors[also_kept & 255]))))
		COLORS_MEANS(keeps(done >= 0 && done <= 16 && others == all >> done << done))
		COLORS_MEANS(keeps(spot < 0 || spot >= 16 || UP_TO(spot, others) || INDEX_RIGHT(v, plane[spot], pixels[spot])))
		lessens(others)
	)
	{
		const int at = __builtin_ctz(others);
		*last = pixels[at];
		*index = find_color(v, factor, *last COLORS_MEANS(, kept, also_kept, spot >= 0 && spot < at ? plane[spot] : -1));
		if (*index < 0)
			return 0;
		wasm_v128_store(plane + at, wasm_i8x16_splat(*index));
		COLORS_MEANS(done = at + 1;)
	}
	return 1;
}

/* In promises: a whole row gets the indices of its colors. */
#define ROW_GETS_INDICES PROMISE( \
	needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v) && v->count >= 1 && v->picture >= 1 && w >= 1 && w <= 8192) \
	needs(object(pixels, sizeof(*pixels) * w) && object(plane, w + SLACK) && object(last, sizeof(*last)) && object(index, sizeof(*index))) \
	COLORS_MEANS(needs(SLOTS_RIGHT(v) && INDEX_RIGHT(v, *index, *last) && kept < v->count)) \
	writes(FOUND(v), bytes(plane, w + SLACK), *last, *index) \
	gives(VP8L_COUNT(v) && v->count >= 1) \
	/* The pixel at `spot` gets the right index, and `kept` stays right for one before the row. */ \
	COLORS_MEANS(gives(!returned || (SLOTS_RIGHT(v) && INDEX_RIGHT(v, *index, *last))) gives(!returned || INDEX_KEPT(v, kept))) \
	COLORS_MEANS(gives(!returned || spot < 0 || spot >= w || INDEX_RIGHT(v, plane[spot], pixels[spot]))) \
)
/* Replace the pixels of a row by the indices of their colors. It begins and
 * ends with the last color and its index, and can write behind the row. Returns 0 for one color too many. */
INLINE int
index_row(Vp8l *v, const uint32_t *pixels, int w, uint8_t *plane, uint32_t *last, int *index COLORS_MEANS(, int spot, int kept))
ROW_GETS_INDICES
{
	const uint32_t factor = v->factor;
	int x = 0;
	for (; x + 16 <= w; x += 16)
	LOOP(
		writes(x, FOUND(v), bytes(plane, w + SLACK), *last, *index)
		keeps(x >= 0 && x <= w && VP8L_COUNT(v) && v->count >= 1)
		COLORS_MEANS(keeps(SLOTS_RIGHT(v) && INDEX_RIGHT(v, *index, *last)) keeps(kept < 0 || (kept < v->count && v->colors[kept & 255] == entered(v->colors[kept & 255]))))
		COLORS_MEANS(keeps(spot < 0 || spot >= x || INDEX_RIGHT(v, plane[spot], pixels[spot])))
		lessens(w - x)
	)
	{
		if (!index_sixteen(v, factor, pixels + x, plane + x, last, index COLORS_MEANS(, spot >= x && spot < x + 16 ? spot - x : -1, kept, spot >= 0 && spot < x ? plane[spot] : -1)))
			return 0;
	}
	for (; x < w; x++)
	LOOP(
		writes(x, FOUND(v), bytes(plane, w + SLACK), *last, *index)
		keeps(x >= entered(x) && x <= w && VP8L_COUNT(v) && v->count >= 1)
		COLORS_MEANS(keeps(SLOTS_RIGHT(v) && INDEX_RIGHT(v, *index, *last)) keeps(kept < 0 || (kept < v->count && v->colors[kept & 255] == entered(v->colors[kept & 255]))))
		COLORS_MEANS(keeps(spot < 0 || spot >= x || INDEX_RIGHT(v, plane[spot], pixels[spot])))
		lessens(w - x)
	)
	{
		if (pixels[x] != *last) {
			*last = pixels[x];
			*index = find_color(v, factor, *last COLORS_MEANS(, kept, spot >= 0 && spot < x ? plane[spot] : -1, -1));
			if (*index < 0)
				return 0;
		}
		plane[x] = *index;
	}
	return 1;
}

/* The same, and then colors that are far from their place move. This doesn't change their indices. The loop over the rows has a much faster proof if both
 * are one step there. */
INLINE int
index_and_move(Vp8l *v, const uint32_t *pixels, int w, uint8_t *plane, uint32_t *last, int *index COLORS_MEANS(, int spot, int kept))
ROW_GETS_INDICES
{
	if (!index_row(v, pixels, w, plane, last, index COLORS_MEANS(, spot, kept)))
		return 0;
	if (v->far)
		move_colors(v);
	return 1;
}

/* The same for all pixels. In vp8l-table.c, this is about the one in any row and any column. */
STEP int
index_pixels(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, uint8_t *plane)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && object(plane, (size_t) w * h + SLACK) && VP8L_COUNT(v) && COLORS_KNOWN(v))
	COLORS_MEANS(needs(SLOTS_RIGHT(v)))
	needs(ROWS(pixels, stride, w, h))
	writes(FOUND(v), whole(plane))
	gives(VP8L_COUNT(v) && v->count >= 1)
	COLORS_MEANS(gives(!returned || !IS_PLACE(w, h) ||
		INDEX_RIGHT(v, plane[PRODUCT(any_row, w) + any_column], pixels[PRODUCT(any_row, stride) + any_column])))
)
{
	uint32_t last = pixels[0];
	int index = find_color(v, v->factor, last COLORS_MEANS(, -1, -1, -1));
	if (index < 0)
		return 0;
	const size_t n = (size_t) w * h, end = VP8L_REACH(stride, w, h) - w;
	COLORS_MEANS(ROWS_BEGIN(stride, w, h, n))
	for (size_t from = 0, to = 0; from <= end && to <= n - w; from += stride, to += w COLORS_MEANS(, y++))
	LOOP(
		writes(from, to, last, index, FOUND(v), whole(plane) COLORS_MEANS(, y))
		keeps(from <= end + stride && to <= n && VP8L_COUNT(v) && v->count >= 1)
		COLORS_MEANS(keeps(ROWS_THERE(stride, w, h, from, to)))
		COLORS_MEANS(keeps(SLOTS_RIGHT(v) && INDEX_RIGHT(v, index, last)) keeps(!inside || any_row >= y || INDEX_RIGHT(v, plane[here], pixels[there])))
		lessens(n - to)
	)
	{
		COLORS_MEANS(ROWS_NEXT(stride, w, h))
		if (!index_and_move(v, pixels + from, w, plane + to, &last, &index COLORS_MEANS(, inside && any_row == y ? any_column : -1, inside && any_row < y ? plane[here] : -1)))
			return 0;
	}
	COLORS_MEANS(ROWS_END(stride, w, h))
	return 1;
}

#ifdef COLORS_SAYS
/* The two indices of an arbitrary visible output byte. The high
 * index of the last pair is zero on an odd row. */
#define PACK_HALF(w) (((w) + 1) / 2)
#define PAIR_AT(w) (PRODUCT(any_row, w) + 2 * any_column)
#define PAIR_LOW(in, w) ((in)[PAIR_AT(w)])
#define PAIR_HIGH(in, w) (2 * any_column + 1 < (w) ? (in)[PAIR_AT(w) + 1] : 0)
#define PAIR_FITS(in, w, bits) (PAIR_LOW(in, w) < 1 << (bits) && PAIR_HIGH(in, w) < 1 << (bits))
#define PAIR_VALUE(in, w, bits) (PAIR_LOW(in, w) + (PAIR_HIGH(in, w) << (bits)))
#define PAIR_IN(out, w) ((out)[PRODUCT(any_row, PACK_HALF(w)) + any_column])
#endif

/* Join each two neighbors of a row in one byte. The left one gets the lower
 * bits. What follows the last row can have any value. Returns the size of
 * the result, which is at most n. Meaning: values; separate; z3 */
STEP size_t
join_indices(const uint8_t *in, int w, int h, int bits, uint8_t *out, size_t n)
PROMISE(
	needs(object(in, n + SLACK) && object(out, n + SLACK) && w <= n && n <= VP8L_AREA)
	needs(VP8L_SIDES(w, h) && (bits == 1 || bits == 2 || bits == 4))
	writes(whole(out))
	gives(returned >= ((size_t) w + 1) / 2 && returned <= n)
	COLORS_MEANS(
		gives(PRODUCT(h, w) > n || returned == PRODUCT(h, PACK_HALF(w)))
		gives(PRODUCT(h, w) > n || !IS_PLACE(PACK_HALF(w), h) || !PAIR_FITS(in, w, bits) ||
			PAIR_IN(out, w) == PAIR_VALUE(in, w, bits))
	)
)
{
	const vec low = SPLAT16(0xff);
	const size_t half = ((size_t) w + 1) / 2;
	size_t from = 0, to = 0;
	COLORS_MEANS(
		const int full = PRODUCT(h, w) <= n;
		(void) product(0, w); (void) product(0, half);
		(void) product(1, w); (void) product(1, half);
		(void) product(h, w); (void) product(h, half);
		grows(h, half, h, w);
		const int inside = full && IS_PLACE((int) half, h), row = inside ? any_row : 0;
		(void) product(row, w); (void) product(row, half);
		lines_apart(row, h, w); lines_apart(row, h, half);
		const int watch = inside && PAIR_FITS(in, w, bits);
		const int column = watch ? 2 * any_column : 0, expected = watch ? PAIR_VALUE(in, w, bits) : 0;
		const size_t byte = watch ? PRODUCT(row, half) + column / 2 : 0;
		const int mask = column + 1 < w ? 255 : (1 << bits) - 1;
	)
	for (int y = 0; y < h && from <= n - w && to <= n - half; y++)
	LOOP(
		writes(y, from, to, whole(out))
		keeps(y >= 0 && y <= h && from <= n && to <= n && (y == 0 ? from == 0 && to == 0 : to >= half))
		COLORS_MEANS(
			keeps(!full || (from == PRODUCT(y, w) && to == PRODUCT(y, half)))
			keeps(!full || y == h || (from <= n - w && to <= n - half))
			keeps(!watch || row >= y || out[byte] == expected)
		)
		lessens(h - y)
	)
	{
		COLORS_MEANS(
			adds_up(y, 1, y + 1, w); adds_up(y, 1, y + 1, half);
			(void) product(y, half); lines_apart(row, y, half);
			(void) product(y + 1, w); (void) product(y + 1, half);
			lines_apart(y + 1, h, w); lines_apart(y + 1, h, half);
		)
		for (int x = 0; x < w; x += 16)
		LOOP(
			writes(x, whole(out))
			keeps(x >= 0 && x <= w + 15 && x % 16 == 0)
			COLORS_MEANS(keeps(!watch || row > y || (row == y && column >= x) ||
				(out[byte] & (row == y ? mask : 255)) == expected))
			lessens(w + 15 - x)
		)
		{
			const vec v = wasm_v128_load(in + from + x);
			const vec both = wasm_v128_and(wasm_v128_or(v, wasm_u16x8_shr(v, 8 - bits)), low);
			wasm_v128_store64_lane(out + to + x / 2, wasm_u8x16_narrow_i16x8(both, both), 0);
		}
		from += w;
		to += half;
		if (w & 1)
			out[to - 1] &= (1 << bits) - 1;
	}
	return to;
}

/* Join the indices of a picture until their bytes are full. `other` has as much
 * room as the plane. *row becomes the number of bytes in a row, and the result
 * is that of all rows. Meaning: separate */
static size_t
pack_indices(uint8_t *plane, uint8_t *other, int *row, int h, int bits, size_t n)
PROMISE(
	needs(object(plane, n + SLACK) && object(other, n + SLACK) && object(row, sizeof(*row)))
	needs(VP8L_SIDES(*row, h) && *row <= n && n <= VP8L_AREA && (bits == 1 || bits == 2 || bits == 4 || bits == 8))
	writes(whole(plane), whole(other), *row)
	gives(*row >= 1 && *row <= 8192 && *row <= returned && returned <= n)
	COLORS_MEANS(gives(PRODUCT(h, before(*row)) != n || returned == PRODUCT(h, *row)))
)
{
	size_t size = n;
	int joined = 0;              /* are they in the other plane? */
	for (; bits < 8; bits *= 2)
	LOOP(
		writes(bits, size, joined, *row, whole(plane), whole(other))
		keeps((bits == 1 || bits == 2 || bits == 4 || bits == 8) && *row >= 1 && *row <= 8192 && *row <= size && size <= n)
		COLORS_MEANS(keeps(PRODUCT(h, entered(*row)) != n || size == PRODUCT(h, *row)))
		lessens(8 - bits)
	)
	{
		size = join_indices(joined ? other : plane, *row, h, bits, joined ? plane : other, n);
		joined = !joined;
		*row = (*row + 1) / 2;
	}
	COLORS_MEANS(const int keep = (size_t) any_column < size;
		const uint8_t final = keep ? (joined ? other : plane)[any_column] : 0;)
	if (joined)
		copy_data(plane, other, size);
	COLORS_MEANS(__CPROVER_assert(!keep || plane[any_column] == final, "the last plane keeps each packed byte");)
	return size;
}

/* In a steady slope across the rows or columns even the first row or
 * column has runs after prediction. A palette would spell out each color.
 * The indices here are still in order of first use, starting at zero. */
static int
steady_slope(const Vp8l *v, const uint8_t *plane, int w, int h)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v))
	needs(object(plane, (size_t) w * h) && VP8L_SIDES(w, h))
	writes()
)
{
	const int last = v->count - 1;
	if (last < 63 || w < 8 || h < 8)
		return 0;
	const size_t n = (size_t) w * h;
	if (plane[n - 1] != last || !((!plane[w - 1] && plane[n - w] == last) || (!plane[n - w] && plane[w - 1] == last)))
		return 0;
	const uint32_t first = v->colors[0], step = v->colors[1] - first;
	return v->colors[last / 2] == first + step * (last / 2) && v->colors[last] == first + step * last;
}

/* Make green values of indices. Meaning: values; bytewise; separate; z3 */
STEP void
spread_indices(const uint8_t *plane, size_t n, uint32_t *to)
PROMISE(
	needs(n >= 1 && n <= VP8L_AREA && object(plane, n + SLACK) && object(to, sizeof(uint32_t) * (n + 8)))
	writes(whole(to))
	COLORS_MEANS(gives((size_t) any_column >= n || to[any_column] == (uint32_t) plane[any_column] << 8))
)
{
	for (size_t i = 0; i < n; i += 8)
	LOOP(
		writes(i, whole(to))
		keeps(i % 8 == 0 && i <= n + 7)
		COLORS_MEANS(keeps((size_t) any_column >= i || to[any_column] == (uint32_t) plane[any_column] << 8))
		lessens(n + 7 - i)
	)
	{
		/* Each in the upper half of 16 bits, and these in the lower half of 32 */
		const vec x = wasm_u16x8_extend_low_u8x16(wasm_v128_load64_zero(plane + i)), y = wasm_i16x8_shl(x, 8);
		wasm_v128_store(to + i, wasm_u32x4_extend_low_u16x8(y));
		wasm_v128_store(to + i + 4, wasm_u32x4_extend_high_u16x8(y));
	}
}

/* Are all colors gray and opaque? */
static int
only_gray(const Vp8l *v)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v))
	writes()
)
{
	uint32_t others = 0;
	for (int i = 0; i < v->count; i++)
	COUNTS(i, v->count, others)
		others |= v->colors[i] ^ (0xff000000 | (v->colors[i] & 255) * 0x10101u);
	return !others;
}

/* Find the indices of all pixels, and put them into v->tokens as green values.
 * There can be several in one, so `row` becomes the length of a row. The
 * result is an HTTP status, or 0. Zero `bits` per index ask for predictions. */
static int
index_colors(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, int *bits, int *row, size_t *size)
PROMISE(
	READY(v, (size_t) w * h, (size_t) w * h + SLACK / 4)
	needs(COLORS_KNOWN(v) && VP8L_SCRATCH(v))
	needs(ROWS(pixels, stride, w, h))
	needs(object(bits, sizeof(int)) && object(row, sizeof(int)) && object(size, sizeof(size_t)))
	writes(FOUND(v), whole(v->tokens), *bits, *row, *size, heap, SCRATCH(v))
	frees(v->scratch)
	gives(VP8L_SCRATCH_THEN(v))
	gives(VP8L_COUNT(v) && (returned == 0 || returned == 413 || returned == 415))
	gives(returned || !*bits || *bits == 1 || *bits == 2 || *bits == 4 || *bits == 8)
	gives(returned || !*bits || (*row >= 1 && *row <= 8192 && (size_t) *row <= *size && *size <= (size_t) w * h))
)
{
	const size_t n = (size_t) w * h;
	uint8_t *const plane = scratch(v, n + SLACK);
	if (!plane)
		return 413;
	if (!index_pixels(v, pixels, stride, w, h, plane))
		return 415;
	/* A small photo with few colors is smaller with a table of them. */
	if (steady_slope(v, plane, w, h) || (v->count > 64 && n > 1024 && vp8l_is_photo(pixels, stride, w, h, only_gray(v)))) {
		*bits = 0;
		return 0;
	}
	*bits = v->count <= 2 ? 1 : v->count <= 4 ? 2 : v->count <= 16 ? 4 : 8;
	*row = w;
	/* There are no tokens yet, so their memory is free. */
	*size = pack_indices(plane, (uint8_t *) v->tokens, row, h, *bits, n);
	spread_indices(plane, *size, v->tokens);
	return 0;
}

/* Find the tokens of a picture in one pass. Nothing is between its rows. */
INLINE int
parse_packed(Vp8l *v, const uint32_t *pixels, int w, int h, Parsed *p)
PROMISE(
	READY(v, (size_t) w * h, (size_t) w * h)
	needs(COLORS_KNOWN(v))
	needs(VP8L_SIDES(w, h) && (size_t) w * h <= VP8L_AREA && object(pixels, sizeof(uint32_t) * ((size_t) w * h)))
	needs(object(p, sizeof(Parsed)))
	COLORS_MEANS(needs(SLOTS_RIGHT(v) && NO_USES(p->uses)))
	writes(FOUND(v), whole(v->tokens), whole(v->above), whole(v->left), *p COLORS_MEANS(SPOTS))
	gives(VP8L_COUNT(v) && (returned == 0 || returned == 415))
	gives(returned || (p->tokens <= (size_t) w * h && TOKENS_RIGHT(v->tokens, p->tokens)))
	COLORS_MEANS(gives(returned || (SPOT_SAYS(v, pixels, (size_t) w * h, w, p->tokens, (size_t) w * h) && USES_SAY(p->uses, p->tokens))))
)
{
	const size_t n = (size_t) w * h;
	compare_pixels(pixels, n, w, v->above);
	compare_pixels(pixels, n, 1, v->left);
	return parse_pixels(v, pixels, n, p COLORS_MEANS(, w));
}

/* The same, also with something between the rows. The tokens are about the copy then. A promise with both cases takes too
 * much memory for a proof, so only remove_padding() and parse_packed() say that. */
static int
parse_colors(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, Parsed *p)
PROMISE(
	READY(v, (size_t) w * h, (size_t) w * h)
	needs(COLORS_KNOWN(v) && VP8L_SCRATCH(v))
	needs(ROWS(pixels, stride, w, h))
	needs(object(p, sizeof(Parsed)))
	COLORS_MEANS(needs(SLOTS_RIGHT(v) && NO_USES(p->uses)))
	writes(FOUND(v), whole(v->tokens), whole(v->above), whole(v->left), *p COLORS_MEANS(SPOTS), heap, SCRATCH(v))
	frees(v->scratch)
	gives(VP8L_SCRATCH_THEN(v))
	gives(VP8L_COUNT(v) && (returned == 0 || returned == 413 || returned == 415))
	gives(returned || (p->tokens <= (size_t) w * h && TOKENS_RIGHT(v->tokens, p->tokens)))
	COLORS_MEANS(gives(returned || stride != w || (SPOT_SAYS(v, pixels, (size_t) w * h, w, p->tokens, (size_t) w * h) && USES_SAY(p->uses, p->tokens))))
)
{
	if (stride != w)
		pixels = remove_padding(v, pixels, stride, w, h);
	return pixels ? parse_packed(v, pixels, w, h, p) : 413;
}

/* For the proof that no color gets lost while a table changes its order: this one had the number `color` at first. A
 * table right for it has its value at each place with this number, and there is such a place. */
#ifdef CBMC
anything(any_color);
#define ONE_COLOR , uint32_t value, int color
#define THIS_COLOR , value, color
#define COLOR_KEPT(n, number, color_at) (color < 0 || color >= LITERALS || (every(i_, LITERALS, i_ >= (n) || (number) != (uint32_t) color || (color_at) == value) && \
	!every(i_, LITERALS, i_ >= (n) || (number) != (uint32_t) color)))
#else
#define ONE_COLOR
#define THIS_COLOR
#endif
/* Both parts of a table that is divided: those in front are done, and the others are left. */
#define NOT_LOST(done, number, color_at, left, number2, color2_at) (color < 0 || color >= LITERALS || \
	(every(i_, LITERALS, i_ >= (done) || (number) != (uint32_t) color || (color_at) == value) && every(i_, LITERALS, i_ >= (left) || (number2) != (uint32_t) color || (color2_at) == value) && \
	(!every(i_, LITERALS, i_ >= (done) || (number) != (uint32_t) color) || !every(i_, LITERALS, i_ >= (left) || (number2) != (uint32_t) color))))
/* The same for numbers with 64 bits, which have the color above its number. x is at place `hole`. */
#define ORDER_KEPT(a, n, hole, x) COLOR_KEPT(n, (uint8_t) (i_ == (hole) ? (x) : (a)[i_]), (i_ == (hole) ? (x) : (a)[i_]) >> 32)

/* A tracked color survives sorting. In the other direction a fully
 * opaque table cannot pick up a new transparent color in a shift. */
#define OPAQUE_COLORS(p, n) every(j_, LITERALS, j_ >= (n) || ((p)[j_] >> 24) == 255)
#define OPAQUE_ORDER(a, n, hole, x) every(j_, LITERALS, j_ >= (n) || ((j_ == (hole) ? (x) : (a)[j_]) >> 56) == 255)
#define SORTING(a, n, hole, x) (ORDER_KEPT(a, n, hole, x) && (!OPAQUE_COLORS(original, n) || OPAQUE_ORDER(a, n, hole, x)))

static const uint8_t gaps[] = { 57, 23, 10, 4, 1 };

/* Move each number in front of the larger ones, in steps that get smaller.
 * Proof: z3 */
STEP void
sort(uint64_t *a, int n ONE_COLOR only_proof(, const uint32_t *original))
PROMISE(
	needs(object(original, sizeof(*original) * LITERALS))
	needs(object(a, sizeof(*a) * LITERALS) && n >= 0 && n <= LITERALS && SORTING(a, n, -1, 0))
	writes(whole(a))
	gives(SORTING(a, n, -1, 0))
)
{
	for (int g = 0; g < 5; g++)
	LOOP(writes(g, whole(a)) keeps(g >= 0 && g <= 5 && SORTING(a, n, -1, 0)) lessens(5 - g))
		for (int gap = gaps[g], i = gap; i < n; i++)
		LOOP(writes(i, whole(a)) keeps(i >= gap && SORTING(a, n, -1, 0)) lessens(i < n ? n - i : 0))
		{
			const uint64_t x = a[i];
			int k = i;
			for (; k >= gap && a[k - gap] > x; k -= gap)
			LOOP(writes(k, whole(a)) keeps(k >= 0 && k <= i && SORTING(a, n, k, x)) lessens(k))
				a[k] = a[k - gap];
			a[k] = x;
		}
}

/* The nearest color to `last` of those that are left.
 * Transparency counts less than the colors, since only few values of it are used. */
INLINE int
nearest_color(uint32_t *rest, int left, uint32_t last)
PROMISE(
	needs(object(rest, sizeof(uint32_t) * (LITERALS + 4)) && left >= 1 && left <= LITERALS)
	writes(rest[left], rest[left + 1], rest[left + 2])
	gives(returned >= 0 && returned < left)
)
{
	/* The lanes behind the end have the last color again. The first of two equal ones wins. */
	rest[left] = rest[left + 1] = rest[left + 2] = rest[left - 1];
	v128_t least = wasm_i32x4_splat(INT32_MAX), at = wasm_i32x4_const(0, 1, 2, 3);
	for (int k = 0; k < left; k += 4)
	LOOP(writes(k, least, at) keeps(k >= 0 && k <= left + 3 && k % 4 == 0) lessens(left + 3 - k))
	{
		const v128_t far = wasm_i8x16_abs(wasm_i8x16_sub(wasm_v128_load(rest + k), wasm_i32x4_splat(last)));
		const v128_t rgb = wasm_v128_and(far, wasm_i32x4_splat(0xffffff));
		const v128_t sum = wasm_u32x4_extadd_pairwise_u16x8(wasm_u16x8_extadd_pairwise_u8x16(rgb));
		const v128_t all = wasm_i32x4_add(wasm_i32x4_add(wasm_i32x4_shl(sum, 3), sum), wasm_u32x4_shr(far, 24));
		least = wasm_i32x4_min(least, wasm_v128_or(wasm_i32x4_shl(all, 9), at));
		at = wasm_i32x4_add(at, wasm_i32x4_splat(4));
	}
	least = wasm_i32x4_min(least, wasm_i32x4_shuffle(least, least, 2, 3, 0, 1));
	least = wasm_i32x4_min(least, wasm_i32x4_shuffle(least, least, 1, 0, 3, 2));
	/* It is one of those that are left, but a proof can't know this. */
	const int found = wasm_i32x4_extract_lane(least, 0) & (LITERALS - 1);
	return found < left ? found : left - 1;
}

/* Take the nearest color to `last` from those that are left, and put the last one of them in its place.
 * Proof: z3 */
INLINE void
take_color(uint32_t *colors, uint8_t *from, int done, uint32_t *rest, uint8_t *places, int left, uint32_t last ONE_COLOR)
PROMISE(
	needs(object(colors, sizeof(uint32_t) * LITERALS) && object(from, LITERALS) && object(rest, sizeof(uint32_t) * (LITERALS + 4)) && object(places, LITERALS))
	needs(done >= 0 && left >= 1 && left <= LITERALS - done && NOT_LOST(done, from[i_], colors[i_], left, places[i_], rest[i_]))
	writes(whole(colors), whole(from), whole(rest), whole(places))
	gives(NOT_LOST(done + 1, from[i_], colors[i_], left - 1, places[i_], rest[i_]))
)
{
	const int best = nearest_color(rest, left, last);
	colors[done] = rest[best];
	from[done] = places[best];
	rest[best] = rest[left - 1];
	places[best] = places[left - 1];
}

/* Begin with black, and go on with the nearest color that is left each time.
 * Proof: z3 */
static void
chain_colors(uint32_t *colors, uint8_t *from, int count ONE_COLOR)
PROMISE(
	needs(count >= 1 && count <= LITERALS && object(colors, sizeof(uint32_t) * LITERALS) && object(from, LITERALS) && COLOR_KEPT(count, from[i_], colors[i_]))
	writes(whole(colors), whole(from))
	gives(COLOR_KEPT(count, from[i_], colors[i_]))
)
{
	uint32_t rest[LITERALS + 4], last = 0;
	uint8_t places[LITERALS];
	/* All of them, since a fixed number of bytes is faster, and easier to prove. */
	memcpy(rest, colors, sizeof(uint32_t) * LITERALS);
	memcpy(places, from, LITERALS);
	for (int done = 0; done < count; done++)
	LOOP(
		writes(done, last, whole(rest), whole(places), whole(colors), whole(from))
		keeps(done >= 0 && done <= count)
		keeps(NOT_LOST(done, from[i_], colors[i_], count - done, places[i_], rest[i_]))
		lessens(count - done)
	)
	{
		take_color(colors, from, done, rest, places, count - done, last THIS_COLOR);
		last = colors[done];
	}
}

/* How many bits a table of these colors takes */
static size_t
table_bits(const uint32_t *colors, int count)
PROMISE(needs(object(colors, sizeof(*colors) * count) && count >= 0 && count <= LITERALS) writes())
{
	uint8_t room[COLORS_ROOM];
	Bits b = { room, 0, 0 };
	write_colors(&b, colors, count);
	return 8 * (size_t) (b.out - room) + b.used;
}

/* The colors of a picture with their numbers, as sort() needs them
 * Proof: z3 */
INLINE void
list_colors(const Vp8l *v, uint64_t *order ONE_COLOR)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && VP8L_COUNT(v) && object(order, sizeof(*order) * LITERALS) && (color < 0 || (color < v->count && value == v->colors[color])))
	writes(whole(order))
	gives(ORDER_KEPT(order, v->count, -1, 0))
	gives(!OPAQUE_COLORS(v->colors, v->count) || OPAQUE_ORDER(order, v->count, -1, 0))
)
{
	const int count = v->count;
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, whole(order))
		keeps(i >= 0 && i <= count && (color < 0 || color >= i || order[color] == ((uint64_t) value << 32 | (uint32_t) color)))
		keeps(color < 0 || every(i_, LITERALS, i_ >= i || (uint8_t) order[i_] != color || order[i_] >> 32 == value))
		keeps(!OPAQUE_COLORS(v->colors, count) || OPAQUE_ORDER(order, i, -1, 0))
		lessens(count - i)
	)
		order[i] = (uint64_t) v->colors[i] << 32 | i;
}

/* Divide them into colors and numbers. Returns 255 if all of them are opaque.
 * Proof: z3 */
INLINE uint32_t
divide_order(const uint64_t *order, int count, uint32_t *colors, uint8_t *from ONE_COLOR)
PROMISE(
	needs(count >= 0 && count <= LITERALS && object(order, sizeof(*order) * LITERALS) && object(colors, sizeof(*colors) * LITERALS) && object(from, LITERALS))
	needs(ORDER_KEPT(order, count, -1, 0))
	writes(whole(colors), whole(from))
	gives(COLOR_KEPT(count, from[i_], colors[i_]))
	gives((returned == 255) == OPAQUE_ORDER(order, count, -1, 0))
	gives(returned != 255 || color < 0 || color >= LITERALS || (value >> 24) == 255)
)
{
	uint32_t opaque = 255;
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, opaque, whole(colors), whole(from))
		keeps(i >= 0 && i <= count && every(i_, LITERALS, i_ >= i || (colors[i_] == order[i_] >> 32 && from[i_] == (uint8_t) order[i_])))
		keeps(opaque <= 255 && (opaque == 255) == OPAQUE_ORDER(order, i, -1, 0))
		lessens(count - i)
	)
	{
		colors[i] = order[i] >> 32;
		opaque &= colors[i] >> 24;
		from[i] = (uint32_t) order[i] % LITERALS;
	}
	return opaque;
}

/* Find the place of each number.
 * Proof: z3 */
INLINE void
rank_colors(const uint32_t *colors, const uint8_t *from, int count, uint8_t *ranks ONE_COLOR)
PROMISE(
	needs(count >= 0 && count <= LITERALS && object(colors, sizeof(*colors) * LITERALS) && object(from, LITERALS) && object(ranks, LITERALS))
	needs(COLOR_KEPT(count, from[i_], colors[i_]))
	writes(whole(ranks))
	gives(color < 0 || color >= LITERALS || (ranks[color] < count && colors[ranks[color]] == value))
	gives(whichever(any_color, LITERALS, ranks[any_color] < count || ranks[any_color] == before(ranks[any_color])))
)
{
	(void) colors;
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, whole(ranks))
		keeps(i >= 0 && i <= count)
		keeps(whichever(any_color, LITERALS, ranks[any_color] < i || ranks[any_color] == entered(ranks[any_color])))
		keeps(color < 0 || color >= LITERALS || every(i_, LITERALS, i_ >= i || from[i_] != color) || (ranks[color] < i && colors[ranks[color]] == value))
		lessens(count - i)
	)
		ranks[from[i]] = i;
}

/* Put the colors of a picture in an order with small differences, and find the
 * rank of each one. They are sorted, or with `near` each one can also be next to
 * the nearest, if this makes the table shorter. For each frame of an animation
 * that takes too long. Returns 255 if all of them are opaque.
 * Proof: z3 */
static uint32_t
sort_colors(const Vp8l *v, int near, uint32_t *colors, uint8_t *ranks)
PROMISE(
	needs(object(v, sizeof(Vp8l)) && object(colors, sizeof(*colors) * LITERALS) && object(ranks, LITERALS) && VP8L_COUNT(v))
	writes(whole(colors), whole(ranks))
	gives(whichever(any_color, v->count, ranks[any_color] < v->count && colors[ranks[any_color]] == v->colors[any_color]))
	gives(!OPAQUE_COLORS(v->colors, v->count) || returned == 255)
	gives(returned != 255 || whichever(any_color, v->count, (v->colors[any_color] >> 24) == 255))
	gives(whichever(any_color, LITERALS, ranks[any_color] < v->count || ranks[any_color] == before(ranks[any_color])))
)
{
	uint64_t order[LITERALS];
	uint32_t other[LITERALS];
	uint8_t from[LITERALS], places[LITERALS];
	const int count = v->count;
	only_proof(const int color = any_color < count ? any_color : -1;)
	only_proof(const uint32_t value = color < 0 ? 0 : v->colors[color];)
	list_colors(v, order THIS_COLOR);
	sort(order, count THIS_COLOR only_proof(, v->colors));
	const uint32_t opaque = divide_order(order, count, colors, from THIS_COLOR);
	if (near && count > 2) {
		memcpy(other, colors, sizeof(other));
		memcpy(places, from, sizeof(places));
		chain_colors(other, places, count THIS_COLOR);
		if (table_bits(other, count) < table_bits(colors, count)) {
			memcpy(colors, other, sizeof(other));
			memcpy(from, places, sizeof(places));
		}
	}
	rank_colors(colors, from, count, ranks THIS_COLOR);
	return opaque;
}

/* The same symbol after sorting the colors. It has several indices of a few
 * bits, or one of 8 bits. */
INLINE unsigned
sorted_symbol(unsigned symbol, const uint8_t *ranks, int bits)
PROMISE(
	needs(object(ranks, LITERALS) && symbol < GREENS && (bits == 1 || bits == 2 || bits == 4 || bits == 8))
	writes()
	gives(returned < GREENS)
)
{
	if (symbol >= LITERALS)
		return symbol;
	unsigned x = 0;
	for (int i = 0; i < 8; i += bits)
	LOOP(
		writes(i, x)
		keeps(i >= 0 && i <= 8 && i % bits == 0)
		lessens(8 - i)
	)
		x |= ranks[symbol >> i & ((1 << bits) - 1)] << i;
	return x % LITERALS;
}

/* Repeat the last color until each index of the table is a byte. The result is
 * the number of colors. */
STEP int
repeat_last(uint32_t *colors, int count)
PROMISE(
	needs(object(colors, sizeof(*colors) * LITERALS) && count >= 0 && count <= LITERALS)
	writes(whole(colors))
	gives(returned == (count < COLORS_MIN ? COLORS_MIN : count))
	/* The others stay. */
	COLORS_MEANS(gives(any_color < 0 || any_color >= count || colors[any_color & 255] == before(colors[any_color & 255])))
)
{
	const uint32_t last = colors[count ? count - 1 : 0];
	for (; count < COLORS_MIN; count++)
	LOOP(
		writes(count, whole(colors))
		keeps(count >= entered(count) && (count <= COLORS_MIN || count == entered(count)))
		COLORS_MEANS(keeps(any_color < 0 || any_color >= entered(count) || colors[any_color & 255] == entered(colors[any_color & 255])))
		lessens(LITERALS - count)
	)
		colors[count] = last;
	return count;
}

/* A file begins with its size and a table of colors. */
static void
write_table_head(Bits *b, int w, int h, int opaque, const uint32_t *colors, int count)
PROMISE(
	needs(BITS(b, COLORS_ROOM + 64) && PENDING(b, 7) && VP8L_SIDES(w, h) && object(colors, sizeof(*colors) * count) && count >= 1 && count <= LITERALS)
	writes(*b, whole(b->out))
	gives(WROTE(b, COLORS_ROOM + 56))
)
{
	put(b, 0x2f, 8);
	put(b, w - 1, 14);
	put(b, h - 1, 14);
	put(b, !opaque, 4);
	spill(b);
	/* A color table, and no color cache in it. */
	put(b, 1 | 3 << 1 | (count - 1u) << 3, 12);
	spill(b);
	write_colors(b, colors, count);
}

/* All of a file in front of the codes for its indices. An index of `bits` bits
 * is the first use of its color. symbols: the same indices with the places of the
 * colors in the table. */
static void
write_index_head(Bits *b, int w, int h, int opaque, const uint32_t *colors, int count, const uint8_t *ranks, int bits, uint8_t *symbols)
PROMISE(
	needs(BITS(b, COLORS_ROOM + 64) && PENDING(b, 7) && VP8L_SIDES(w, h) && object(colors, sizeof(*colors) * count) && count >= 1 && count <= LITERALS)
	needs(object(ranks, LITERALS) && object(symbols, LITERALS) && (bits == 1 || bits == 2 || bits == 4 || bits == 8))
	writes(*b, whole(b->out), whole(symbols))
	gives(WROTE(b, COLORS_ROOM + 57))
)
{
	write_table_head(b, w, h, opaque, colors, count);
	for (int i = 0; i < LITERALS; i++)
	COUNTS(i, LITERALS, whole(symbols))
		symbols[i] = sorted_symbol(i, ranks, bits);
	/* No other transform and no color cache */
	put(b, 0, 2);
	spill(b);
}

/* All of a file with a table of colors in front of its tokens, and the codes for
 * these. An index is the first use of its color, but the codes in the file are in
 * the order of the table. Copies are only from the row above or from the left. The
 * result is the bits of all codes. */
static size_t
write_token_head(Bits *b, int w, int h, int opaque, const uint32_t *colors, int count, const uint8_t *ranks, int bits, const uint32_t *uses, uint32_t *codes)
PROMISE(
	needs(BITS(b, HEAD) && PENDING(b, 7) && VP8L_SIDES(w, h) && object(colors, sizeof(*colors) * count) && count >= 1 && count <= LITERALS)
	needs(object(ranks, LITERALS) && object(uses, sizeof(*uses) * GREENS) && (bits == 1 || bits == 2 || bits == 4 || bits == 8))
	needs(object(codes, sizeof(*codes) * SYMBOLS) && CODES_RIGHT(codes, SYMBOLS, 15))
	writes(*b, whole(b->out), whole(codes))
	gives(WROTE(b, HEAD - 8) && CODES_RIGHT(codes, SYMBOLS, 15))
)
{
	uint32_t sorted_uses[GREENS] = { 0 }, sorted_codes[SYMBOLS] = { 0 };
	for (int i = 0; i < GREENS; i++)
	COUNTS(i, GREENS, whole(sorted_uses))
		if (uses[i])
			sorted_uses[sorted_symbol(i, ranks, bits)] = uses[i];
	write_table_head(b, w, h, opaque, colors, count);
	/* No other transform, no color cache and no groups of codes. */
	put(b, 0, 3);
	const size_t size = write_token_code(b, sorted_uses, GREENS, sorted_codes);
	put_near_codes(b);
	for (int i = 0; i < GREENS; i++)
	LOOP(
		writes(i, whole(codes))
		keeps(i >= 0 && i <= GREENS && CODES_RIGHT(codes, SYMBOLS, 15))
		lessens(GREENS - i)
	)
		if (uses[i])
			codes[i] = code_at(sorted_codes, sorted_symbol(i, ranks, bits), SYMBOLS, 15);
	return size;
}

/* The same for a picture whose colors aren't sorted yet */
static size_t
write_start(Bits *b, const Vp8l *v, int w, int h, int bits, const uint32_t *uses, uint32_t *codes)
PROMISE(
	needs(BITS(b, HEAD) && PENDING(b, 7))
	needs(object(v, sizeof(Vp8l)) && object(uses, sizeof(*uses) * GREENS) && VP8L_COUNT(v))
	needs(object(codes, sizeof(*codes) * SYMBOLS) && CODES_RIGHT(codes, SYMBOLS, 15))
	needs(VP8L_SIDES(w, h) && (bits == 1 || bits == 2 || bits == 4 || bits == 8))
	writes(*b, whole(b->out), whole(codes))
	gives(WROTE(b, HEAD - 8) && CODES_RIGHT(codes, SYMBOLS, 15))
)
{
	/* Colors in order have small differences. The tokens keep the indices
	 * by the first use. Only their codes are different ones. */
	uint32_t colors[LITERALS];
	uint8_t ranks[LITERALS];
	const uint32_t opaque = sort_colors(v, 0, colors, ranks);
	const int count = repeat_last(colors, v->count);
	return write_token_head(b, w, h, opaque == 255, colors, count, ranks, bits, uses, codes);
}

/* Write the indices in v->tokens. The result is an HTTP status, or 0. It is
 * 415 if the file takes more than `most` bytes. table: how many of them are
 * in front of the indices. */
static int
write_indices(Vp8l *v, int w, int h, int bits, int row, size_t size, size_t most, size_t *table, Buffer *out)
PROMISE(
	READY(v, (size_t) w * h, (size_t) w * h + SLACK / 4)
	needs(VP8L_SIDES(w, h) && (size_t) w * h <= VP8L_AREA && (bits == 1 || bits == 2 || bits == 4 || bits == 8))
	needs(row >= 1 && row <= 8192 && (size_t) row <= size && size <= (size_t) w * h && object(out, sizeof(Buffer)) && BUFFER(out) && object(table, sizeof(size_t)) && most <= 5 * (size_t) VP8L_AREA)
	writes(whole(v->above), whole(v->left), *table, heap, BUFFER_ALL(out))
	frees(out->data)
	gives(BUFFER_THEN(out) && out->size >= before(out->size) && (returned == 0 || returned == 413 || returned == 415))
	gives(returned ? out->size == before(out->size) : out->size - before(out->size) <= most)
)
{
	const size_t start = out->size;
	*table = 0;
	/* A picture has colors, but a proof can't know this. */
	if (!v->count)
		return 415;
	if (!buffer_reserve(out, COLORS_ROOM + 64))
		return 413;
	/* Colors in order have small differences, and so do the symbols of their indices. */
	uint32_t colors[LITERALS];
	uint8_t ranks[LITERALS] = { 0 }, symbols[LITERALS];
	const uint32_t opaque = sort_colors(v, 1, colors, ranks);
	only_proof(__CPROVER_assert(whichever(any_color, LITERALS, ranks[any_color] < v->count),
		"the sort leaves even unassigned indices in the color table");)
	Bits b = { out->data + start, 0, 0 };
	const int count = bits == 8 ? repeat_last(colors, v->count) : v->count;
	write_index_head(&b, w, h, opaque == 255, colors, count, ranks, bits, symbols);
	const size_t head = b.out - (out->data + start);
	*table = head;
	out->size = start + head;
	const int status = vp8l_indices(v, size, row, bits == 8 ? h : 0, symbols, b, head, most, out);
	if (status)
		out->size = start;
	return status;
}

/* Several indices in a byte can hide that pixels are the same as others. So give
 * each pixel an index of its own, and keep the file for these if it is shorter
 * than the one that begins at `start`. If memory runs out, that one stays. */
static void
try_apart(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, size_t start, Buffer *out)
PROMISE(
	READY(v, (size_t) w * h, (size_t) w * h + SLACK / 4)
	needs(COLORS_KNOWN(v) && VP8L_SCRATCH(v))
	needs(ROWS(pixels, stride, w, h) && VP8L_SIDES(w, h) && (size_t) w * h <= VP8L_AREA)
	needs(object(out, sizeof(Buffer)) && BUFFER(out) && start <= out->size && out->size - start <= 5 * (size_t) VP8L_AREA)
	writes(FOUND(v), whole(v->tokens), whole(v->above), whole(v->left), heap, SCRATCH(v); BUFFER_ALL(out))
	frees(v->scratch, out->data)
	gives(VP8L_SCRATCH_THEN(v) && VP8L_COUNT(v))
	gives(BUFFER_THEN(out) && out->size >= start && out->size <= before(out->size))
)
{
	const size_t n = (size_t) w * h, first = out->size;
	size_t table;
	uint8_t *const plane = scratch(v, n + SLACK);
	if (!plane || !index_pixels(v, pixels, stride, w, h, plane))
		return;
	spread_indices(plane, n, v->tokens);
	if (write_indices(v, w, h, 8, w, n, 4 * n + VP8L_MORE, &table, out))
		return;
	const size_t size = out->size - first;
	const int shorter = size < first - start;
	if (shorter)
		memmove(out->data + start, out->data + first, size);
	out->size = shorter ? start + size : first;
}

int
vp8l_colors(Vp8l *v, const uint32_t *pixels, int stride, int w, int h, int search, Buffer *out)
{
	const size_t n = (size_t) w * h;
	Parsed p = { 0 };
	uint32_t codes[SYMBOLS] = { 0 };
	const int bits = 8;          /* per index */
	/* The numbers in the slots have 24 bits. */
	if (++v->picture >> 24) {
		memset(v->slots, 0, sizeof(v->slots));
		v->picture = 1;
	}
	v->count = v->far = v->moves = 0;
	v->factor = FIRST_FACTOR;
	/* Room for a small file comes before the memory of scratch(), so that
	 * everything behind it is free afterwards. */
	if (!make_tables(v, n, n + SLACK / 4) || !buffer_reserve(out, COLORS_ROOM))
		return 413;
	if (VP8L_SEARCH) {
		int per_index = 0, row = w;
		size_t size = 0, table = 0;
		const int status = index_colors(v, pixels, stride, w, h, &per_index, &row, &size);
		if (status)
			return status;
		if (!per_index)
			return vp8l_any(v, pixels, stride, w, h, 0, out);
		const size_t start = out->size;
		const int written = write_indices(v, w, h, per_index, row, size, 4 * n + VP8L_MORE, &table, out);
		const size_t apart = v->effort == EFFORT_SMALL ? 4 * APART : APART;
		if (!written && per_index < 8 && v->count > 1 && n <= apart)
			try_apart(v, pixels, stride, w, h, start, out);
		/* If the table is a large part of the file, most colors are in few pixels. */
		const size_t bytes = out->size - start, colors = v->count;
		if (!written && colors > 16 && n <= apart && bytes >= SHORT_TABLE * colors && bytes < SMALL_TABLE * colors && bytes <= TABLE_PART * table)
			vp8l_without_table(v, pixels, stride, w, h, start, out);
		return written;
	}
	const int status = parse_colors(v, pixels, stride, w, h, &p);
	if (status)
		return status;
	uint8_t head[HEAD];
	Bits b = { head, 0, 0 };
	const size_t size = p.more + write_start(&b, v, w, h, bits, p.uses, codes);
	/* The table and the codes of a small picture can take more than they save. */
	if ((b.out - head) + (b.used + size + 7) / 8 > 4 * n + VP8L_MORE)
		return 415;
	const size_t start = out->size;
	if (!append_tokens(v, &p, size, codes, NULL, head, b, out))
		return 413;
	/* It is as large as planned, but a proof can't know this. */
	if (out->size - start <= 4 * n + VP8L_MORE)
		return 0;
	out->size = start;
	return 415;
}

/* ---- Any picture, in a simple way ---- */

/* The difference of each channel */
INLINE uint32_t
subtract(uint32_t a, uint32_t b)
{
	const uint32_t high = (a | 0x00ff00ff) - (b & 0xff00ff00), low = (a | 0xff00ff00) - (b & 0x00ff00ff);
	return (high & 0xff00ff00) | (low & 0x00ff00ff);
}

/* A pixel after the transform that subtracts its green from red and blue */
INLINE uint32_t
less_green(uint32_t pixel)
{
	return subtract(pixel, (pixel >> 8 & 255) * 0x00010001);
}

/* The difference to the average of the left pixel and the one above */
INLINE uint32_t
less_near(const uint32_t *p, int stride, int x, int y)
{
	const uint32_t left = x ? less_green(p[-1]) : 0, above = y ? less_green(p[-stride]) : 0;
	const uint32_t near = !x && !y ? 0xff000000 : !y ? left : !x ? above :
		((left ^ above) >> 1 & 0x7f7f7f7f) + (left & above);
	return subtract(less_green(*p), near);
}

/* Count the values of a row. It begins with this pixel. */
INLINE void
count_row(const uint32_t *pixels, size_t at, int stride, int w, uint32_t uses[4][LITERALS], uint32_t *opaque)
PROMISE(
	needs(object(pixels, sizeof(*pixels) * (at + w)) && object(uses, 4 * sizeof(uses[0])) && object(opaque, sizeof(*opaque)))
	needs(w >= 1 && w <= stride && stride <= 8192 && at <= VP8L_AREA && (at == 0 || at >= stride))
	writes(whole(uses), *opaque)
)
{
	const uint32_t *const row = pixels + at;
	for (int x = 0; x < w; x++)
	COUNTS(x, w, whole(uses), *opaque)
	{
		const uint32_t rest = less_near(row + x, stride, x, at > 0);
		*opaque &= row[x] >> 24;
		uses[0][rest >> channel_shift[0] & 255]++;
		uses[1][rest >> channel_shift[1] & 255]++;
		uses[2][rest >> channel_shift[2] & 255]++;
		uses[3][rest >> channel_shift[3] & 255]++;
	}
}

/* The same for all rows. Returns 255 if all pixels are opaque. */
static uint32_t
count_rows(const uint32_t *pixels, size_t reach, int stride, int w, uint32_t uses[4][LITERALS])
PROMISE(
	needs(object(uses, 4 * sizeof(uses[0])) && REACHING(pixels, reach, stride, w))
	writes(whole(uses))
)
{
	uint32_t opaque = 255;
	for (size_t at = 0; at <= reach - w; at += stride)
	LOOP(
		writes(at, opaque, whole(uses))
		keeps(at <= reach - w + stride && (at == 0 || at >= stride))
		lessens(reach - w + stride - at)
	)
		count_row(pixels, at, stride, w, uses, &opaque);
	return opaque;
}

/* The bits that write_flat_code() writes, for green or another channel */
#define FLAT_BITS(green) ((green) ? 53 : 42)

/* The same as write_byte_code() for bytes that all have a code with 8 bits. This has
 * the shortest description: the code for their lengths has a single symbol,
 * which takes no bits. */
static void
write_flat_code(Bits *b, int green, uint32_t *codes)
PROMISE(
	needs(BITS(b, 16) && object(codes, sizeof(*codes) * LITERALS))
	writes(*b, whole(b->out), bytes(codes, sizeof(*codes) * LITERALS))
	gives(WROTE(b, 9) && 8 * moved(b->out, before(b->out)) + b->used == before(b->used) + FLAT_BITS(green))
	gives(CODES_RIGHT(codes, LITERALS, 8))
)
{
	spill(b);
	/* Of the lengths in length_order, the twelfth is for the symbol 8. */
	put(b, (12 - 4) << 1, 5);
	put(b, (uint64_t) 1 << 33, 36);
	/* The green channel has more symbols, but only these are used. */
	put(b, green ? 1 | 3 << 1 | (LITERALS - 2) << 4 : 0, green ? 12 : 1);
	spill(b);
	for (int i = 0; i < LITERALS; i++)
	LOOP(
		writes(i, bytes(codes, sizeof(*codes) * LITERALS))
		keeps(i >= 0 && i <= LITERALS && CODES_RIGHT(codes, i, 8))
		lessens(LITERALS - i)
	)
		codes[i] = ordered(i, 8);
}

/* The head ends behind these bits, and so many follow for the pixels. */
INLINE void
end_head(Plain *p, const uint8_t *head, Bits b, size_t pixels)
{
	PUT_ZERO(&b);
	spill(&b);
	p->start = b.out - head;
	p->bits = b.bits;
	p->used = b.used;
	p->size = p->start + (b.used + pixels + 7) / 8;
}

/* Proof: unwind vp8l_plan_plain.0:5; unwind vp8l_plan_plain.1:5 */
void
vp8l_plan_plain(Plain *p, const uint32_t *pixels, int stride, int w, int h)
{
	enum { AVERAGE = 7, BLOCK = 9 };
	uint32_t uses[4][LITERALS] = { { 0 } };
	const uint32_t opaque = count_rows(pixels, VP8L_REACH(stride, w, h), stride, w, uses);

	uint8_t head[sizeof(p->head)] = { 0 };
	Bits b = { head, 0, 0 };
	put(&b, 0x2f, 8);
	put(&b, w - 1, 14);
	put(&b, h - 1, 14);
	put(&b, opaque != 255, 4);
	spill(&b);
	/* Subtract green, then predict. The picture with the predictors has the
	 * same one everywhere. */
	put(&b, 1 | 2 << 1, 3);
	put(&b, 1 | 0 << 1 | (BLOCK - 2) << 3, 6);
	put(&b, 0, 1);
	put(&b, 1 | 1 << 2 | AVERAGE << 3, 11);
	put_zeros(&b);
	PUT_ZERO(&b);
	spill(&b);
	/* No other transform, no color cache and no groups of codes */
	put(&b, 0, 3);
	const Bits before_codes = b;
	const size_t raw = 4 * ((size_t) w * h);
	size_t bits = 0;
	memset(p->codes, 0, sizeof(p->codes));
	for (int c = 0; c < 4; c++) {
		bits += write_byte_code(&b, uses[c], p->codes[c]);
	}
	end_head(p, head, b, bits);
	if (p->size > raw + VP8L_MORE) {
		/* The codes for noise take more space than they save. */
		b = before_codes;
		for (int c = 0; c < 4; c++)
			write_flat_code(&b, !c, p->codes[c]);
		end_head(p, head, b, 8 * raw);
	}
	p->alpha = opaque != 255;
	memcpy(p->head, head, sizeof(head));
}

/* Write the pixels of a row from x to end. Each of them has at most 60 bits.
 * The row begins with the pixel `at`. Returns the number of complete bytes. */
INLINE size_t
write_pixels(Bits *b, const Plain *p, const uint32_t *pixels, size_t at, int stride, int x, int end)
PROMISE(
	needs(object(b, sizeof(Bits)) && object(b->out, 8 * ((size_t) end - x) + 8) && PENDING(b, 7))
	needs(object(p, sizeof(Plain)) && object(pixels, sizeof(*pixels) * (at + end)) && PLAIN(p))
	needs(x >= 0 && x < end && end <= stride && stride <= 8192 && at <= VP8L_AREA && (at == 0 || at >= stride))
	writes(*b, whole(b->out))
	gives(PENDING(b, 7) && returned <= 8 * ((size_t) end - x))
)
{
	const uint32_t *const row = pixels + at;
	uint8_t *const start = b->out;
	for (; x < end; x++)
	LOOP(
		writes(x, *b, whole(start))
		keeps(x >= entered(x) && x <= end && PENDING(b, 7) && together(b->out, start) && moved(b->out, start) <= 8 * (unsigned) (x - entered(x)))
		lessens(end - x)
	)
	{
		remember(b->out, start);
		const uint32_t rest = less_near(row + x, stride, x, at > 0);
		const uint32_t green = code_at(p->codes[0], rest >> channel_shift[0] & 255, LITERALS, 15), red = code_at(p->codes[1], rest >> channel_shift[1] & 255, LITERALS, 15);
		const uint32_t blue = code_at(p->codes[2], rest >> channel_shift[2] & 255, LITERALS, 15), alpha = code_at(p->codes[3], rest >> channel_shift[3] & 255, LITERALS, 15);
		put(b, green & 0xffff, green >> 16);
		put(b, red & 0xffff, red >> 16);
		spill(b);
		put(b, blue & 0xffff, blue >> 16);
		put(b, alpha & 0xffff, alpha >> 16);
		spill(b);
	}
	return b->out - start;
}

/* Append a row, which begins with this pixel. Returns 0 if memory runs out. */
static int
write_row(Output *out, Bits *b, const Plain *p, const uint32_t *pixels, size_t at, int stride, int w)
PROMISE(
	needs(object(out, sizeof(Output)) && object(b, sizeof(Bits)) && object(p, sizeof(Plain)) && PENDING(b, 7) && PLAIN(p))
	needs(object(pixels, sizeof(*pixels) * (at + w)) && w >= 1 && w <= stride && stride <= 8192)
	needs(at <= VP8L_AREA && (at == 0 || at >= stride))
	writes(*out, *b, heap)
	gives(PENDING(b, 7) && OUTPUT_ADDED(out, before))
)
{
	/* The last bits of a piece stay unused. */
	enum { PIECE = 128 };
	for (int x = 0; x < w;)
	LOOP(
		writes(x, *out, *b, heap)
		keeps(x >= 0 && x <= w && PENDING(b, 7) && OUTPUT_ADDED(out, entered))
		lessens(w - x)
	)
	{
		size_t room;
		b->out = output_space(out, 8 * PIECE + 8, &room);
		if (!b->out)
			return 0;
		const int end = w - x < PIECE ? w : x + PIECE;
		const uint8_t *const start = b->out;
		const size_t n = write_pixels(b, p, pixels, at, stride, x, end);
		output_used(out, n);
		only_proof(output_notes(out, start, n);)
		(void) start; /* only for the proof */
		x = end;
	}
	return 1;
}

/* The same for all rows */
static int
write_rows(Output *out, Bits *b, const Plain *p, const uint32_t *pixels, size_t reach, int stride, int w)
PROMISE(
	needs(object(out, sizeof(Output)) && object(b, sizeof(Bits)) && object(p, sizeof(Plain)) && PENDING(b, 7) && PLAIN(p))
	needs(REACHING(pixels, reach, stride, w))
	writes(*out, *b, heap)
	gives(PENDING(b, 7) && OUTPUT_ADDED(out, before))
)
{
	for (size_t at = 0; at <= reach - w; at += stride)
	LOOP(
		writes(at, *out, *b, heap)
		keeps(at <= reach - w + stride && (at == 0 || at >= stride) && PENDING(b, 7) && OUTPUT_ADDED(out, entered))
		lessens(reach - w + stride - at)
	)
		if (!write_row(out, b, p, pixels, at, stride, w))
			return 0;
	return 1;
}

int
vp8l_write_plain(const Plain *p, const uint32_t *pixels, int stride, int w, int h, Output *out)
{
	Bits b = { NULL, p->bits, p->used };
	const size_t start = out->size;
	if (!output_write(out, p->head, p->start) || !write_rows(out, &b, p, pixels, VP8L_REACH(stride, w, h), stride, w))
		return 0;
	const uint8_t rest = b.bits;
	return output_write(out, &rest, b.used > 0) && out->size - start == p->size;
}
