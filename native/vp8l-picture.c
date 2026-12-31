#define KNOWS_TABLES
#define KNOWS_STEPS
#define KNOWS_GROUPS
#include "vp8l-picture.h"
#include <stdlib.h>
#include <string.h>

/* The tables of all groups have so many bytes at most. A file can have 65536 groups. */
#ifndef GROUPS_ROOM
#define GROUPS_ROOM (4 << 20)
#endif
_Static_assert((int) PICTURE_ROWS * VP8L_MOST_SIDE + (1 << 20) + 4 * (int) LONGEST_COPY <= 1 << 21, "the room for a lap is too large");

void
free_picture(Vp8lPicture *p)
{
	free(p->cache);
	free(p->colors);
	free(p->groups.index);
	free(p->groups.tables);
	free(p->groups.slot);
	free(p->groups.group);
	free(p->pixels);
	free(p->segments);
	*p = (Vp8lPicture) { 0 };
}

/* ---- Codes ---- */

static int
cached_colors(const Vp8lPicture *p)
{
	return CACHED_COLORS(p);
}

/* In promises: what reading and using the codes of a group needs */
#define CODES_OF(p) (object(p, sizeof(Vp8lPicture)) && (p)->cache_bits >= 0 && (p)->cache_bits <= MOST_CACHE_BITS && \
	(p)->style >= SIMPLE && (p)->style <= GREEN_AND_CACHE && LOOK_UP_RIGHT(p))
#define TABLES_SIZE(p) ((p)->groups.loop_size + 2 * (CODES_ROOM + CACHED_COLORS(p)))
#define LOOP_SIZE_RIGHT(p) ((p)->groups.loop_size <= 20 << MOST_LOOP_BITS && (p)->groups.loop_size % 2 == 0 && \
	((p)->style == SIMPLE || (p)->groups.loop_size == LOOP_TABLES_SIZE((p)->style, (p)->look_up)))

/* Read the codes of a group. Returns 0 if the data is damaged. In proofs, this is where each code gets its number. */
/* Proof: unwind read_group_codes.0:6 */
static int
read_group_codes(Vp8lBits *b, const Vp8lPicture *p, PrefixCode codes[CODES] only_proof(, uint32_t group, uint32_t begin))
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && CODES_OF(p) && object(codes, CODES * sizeof(PrefixCode)))
	needs(begin == b->at)
	needs(p->colors == NULL || object(p->colors, 1024))
	writes(b->at, whole(codes))
	gives(!returned || (CODES_RIGHT(codes) && ITS_CODES(codes, group)))
)
{
	for (int i = 0; i < CODES; i++) {
		only_proof(__CPROVER_assert(i || b->at == begin, "the first code begins at the recorded bit");)
		if (!read_prefix_code(b, &codes[i], i == GREEN ? LITERALS + LENGTHS + cached_colors(p) : i == DISTANCE ? DISTANCES : LITERALS))
			return 0;
#ifdef CBMC
		codes[i].number = CODE_OF(group, i);
#endif
	}
	uint16_t *const entries = codes[GREEN].entries;
	for (int i = 0, count = codes[GREEN].count; p->colors && i < count; i++)
	COUNTS(i, count, bytes(entries, sizeof(codes[GREEN].entries)))
	{
		const uint32_t symbol = entries[i] >> 4;
		if (symbol < LITERALS)
			entries[i] = (p->colors[symbol] >> 8 & 255) << 4 | (entries[i] & 15);
	}
	return 1;
}

#ifdef CBMC
/* The codewords with the numbers of these three codes are their single symbols. */
/* Proof: z3 */
static void
constant_known(const PrefixCode codes[CODES], uint32_t constant, uint32_t group)
PROMISE(
	needs(object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes) && ITS_CODES(codes, group) && ONE_COLOR(codes) && CONSTANT_OF(codes) == constant)
	writes()
	gives(CONSTANTS_SAY(constant, group))
)
{
	(void) constant;
	code_defined(&codes[RED], CODE_OF(group, RED), LITERALS);
	code_defined(&codes[BLUE], CODE_OF(group, BLUE), LITERALS);
	code_defined(&codes[ALPHA], CODE_OF(group, ALPHA), LITERALS);
}
#endif

#ifdef CBMC
/* The tables of the first parts say what their codes do. A constant part has none. */
#define PARTS_BUILT(p, all, group, i) (any_part < 0 || any_part >= (i) || !FIFTEEN(any_next) || (NO_TABLES(p) && IS_COLOR(any_part)) || \
	(CODEWORDS_RIGHT(CODE_OF(group, any_part), ALPHABET(any_part, CACHED_COLORS(p))) && \
		TABLE_SAYS((all) + places[any_part], rooms[any_part] + (any_part == GREEN ? CACHED_COLORS(p) : 0), CODE_OF(group, any_part), any_next)))
#endif
/* The tables for a single symbol. Returns 0 if there isn't enough room, which doesn't happen. */
/* Proof: separate */
INLINE int
build_codes(const Vp8lPicture *p, uint16_t *all, const PrefixCode codes[CODES] only_proof(, uint32_t group, uint32_t size))
PROMISE(
	needs(CODES_OF(p) && size == 2 * (CODES_ROOM + CACHED_COLORS(p)) && object(all, size) && object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes) && ITS_CODES(codes, group))
	needs(tables_lost || CONSTANT_RIGHT(p, codes))
	writes(bytes(all, size) ALSO(codes_say))
	gives(!returned || tables_lost || CLOSED(codes_say, CODES_SAY(all, CACHED_COLORS(p), NO_TABLES(p), p->constant, group)))
)
{
	/* With one group a constant channel has no bits to read. */
	const int plain = p->style == SIMPLE && !p->groups.tiles && p->plain;
	for (int i = 0; i < CODES; i++)
	LOOP(
		writes(i, bytes(all, size))
		keeps(i >= 0 && i <= CODES && PARTS_BUILT(p, all, group, i))
		lessens(CODES - i)
	)
		if ((!plain || i == GREEN || i == DISTANCE) &&
				!build_table(all + places[i], rooms[i] + (i == GREEN ? cached_colors(p) : 0), &codes[i] only_proof(, CODE_OF(group, i), ALPHABET(i, CACHED_COLORS(p)))))
			return 0;
#ifdef CBMC
	if (NO_TABLES(p) && !tables_lost) {
		constant_known(codes, p->constant, group);
		if (IS_COLOR(any_part))
			code_defined(&codes[any_part], CODE_OF(group, any_part), LITERALS);
	}
#endif
	return 1;
}

/* Returns 0 if there isn't enough room, which doesn't happen. */
/* Proof: separate */
static int
build_group_tables(const Vp8lPicture *p, uint8_t *tables, const PrefixCode codes[CODES] only_proof(, uint32_t group))
PROMISE(
	needs(CODES_OF(p) && LOOP_SIZE_RIGHT(p) && (p->style == SIMPLE || NEAR_RIGHT(p)))
	needs(p->groups.slot_size == TABLES_SIZE(p))
	needs(object(tables, p->groups.slot_size) && object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes) && ITS_CODES(codes, group))
	needs(tables_lost || CONSTANT_RIGHT(p, codes))
	writes(bytes(tables, p->groups.slot_size) ALSO(codes_say) ALSO(loop_says))
	gives(!returned || tables_lost || CLOSED(codes_say, CODES_SAY((const uint16_t *) (tables + p->groups.loop_size), CACHED_COLORS(p), NO_TABLES(p), p->constant, group)))
	gives(p->style == SIMPLE || CLOSED(loop_says, LOOP_SAYS(tables, p->style, p->look_up, group, p->w)))
	gives(tables_lost || !HAS_GREEN(p) || CONSTANTS_SAY(p->constant, group))
)
{
	if (p->style != SIMPLE)
		build_loop_tables(tables, p->style, p->look_up, codes, p->symbols.near only_proof(, group, p->w));
#ifdef CBMC
	if (HAS_GREEN(p) && !tables_lost)
		constant_known(codes, p->constant, group);
#endif
	return build_codes(p, (uint16_t *) (tables + p->groups.loop_size), codes only_proof(, group, p->groups.slot_size - p->groups.loop_size));
}

/* Do all pixels of a group have the same red, blue and alpha? */
INLINE int
only_green(const PrefixCode codes[CODES])
{
	return codes[RED].count == 1 && codes[BLUE].count == 1 && codes[ALPHA].count == 1;
}

INLINE uint32_t
constant_of(const PrefixCode codes[CODES])
{
	return (uint32_t) (codes[ALPHA].entries[0] >> 4) << 24 | (uint32_t) (codes[RED].entries[0] >> 4) << 16 | codes[BLUE].entries[0] >> 4;
}

/* ---- Distances ---- */

/* How far above, and how far to the left plus 7 */
#define N(x, y) (uint8_t) ((y) << 4 | ((x) + 7))
#define P(x, y) N(x, y), N(-x, y)
static const uint8_t nearby[120] = {
	N(0, 1), N(1, 0), P(1, 1), N(0, 2), N(2, 0), P(1, 2), P(2, 1), P(2, 2), N(0, 3), N(3, 0), P(1, 3), P(3, 1),
	P(2, 3), P(3, 2), N(0, 4), N(4, 0), P(1, 4), P(4, 1), P(3, 3), P(2, 4), P(4, 2), N(0, 5), P(3, 4), P(4, 3),
	N(5, 0), P(1, 5), P(5, 1), P(2, 5), P(5, 2), P(4, 4), P(3, 5), P(5, 3), N(0, 6), N(6, 0), P(1, 6), P(6, 1),
	P(2, 6), P(6, 2), P(4, 5), P(5, 4), P(3, 6), P(6, 3), N(0, 7), N(7, 0), P(1, 7), P(5, 5), P(7, 1), P(4, 6),
	P(6, 4), P(2, 7), P(7, 2), P(3, 7), P(7, 3), P(5, 6), P(6, 5), N(8, 0), P(4, 7), P(7, 4), N(8, 1), N(8, 2),
	P(6, 6), N(8, 3), P(5, 7), P(7, 5), N(8, 4), P(6, 7), P(7, 6), N(8, 5), P(7, 7), N(8, 6), N(8, 7),
};
#undef P
#undef N

/* The first distances stand for pixels nearby. */
/* Proof: z3 */
INLINE uint32_t
real_distance(uint32_t distance, int w)
PROMISE(
	needs(w >= 1 && w <= VP8L_MOST_SIDE)
	writes()
	gives(returned >= 1 && (distance < 1 || distance > 1 << 21 || returned == (uint32_t) DISTANCE_OF(distance, w)))
)
{
	if (distance - 1 >= 120)
		return distance - 120;
	const int place = nearby[distance - 1], pixels = (place >> 4) * w + (place & 15) - 7;
	return pixels < 1 ? 1 : pixels;
}

/* ---- Groups ---- */

#ifdef CBMC
/* The slots don't overlap. */
static void
slots_apart(uint32_t a, uint32_t b, uint32_t size)
PROMISE(
	needs(a <= 1 << 12 && b <= 1 << 12 && size <= 1 << 16)
	writes()
	gives(a >= b || PRODUCT(a, size) + size <= PRODUCT(b, size))
)
{
	(void) product(1, size);
	if (a < b)
		inside(a, 1, b, size);
}
#endif

#ifdef CBMC
#include "proofs/memory/vp8l-tiles.h"
anything(any_tile_table);
#define WATCH_GROUP(g) ((unsigned) any_tile_table < (unsigned) (g)->count ? any_tile_table : 0)
#define WATCHED(g) (g)->group[WATCH_GROUP(g)]
#endif

/* Build the tables of a group in this slot. */
static int
fill_slot(Vp8lPicture *p, int slot, int group, const PrefixCode codes[CODES])
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)))
	TABLES_RIGHT(needs, p, 1)
	needs(slot >= 0 && slot < p->groups.slots && group >= 0 && group < p->groups.count)
	needs(object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes) && ITS_CODES(codes, group) && (tables_lost || CONSTANT_RIGHT(p, codes)))
	writes(whole(p->groups.tables), whole(p->groups.slot), whole(p->groups.group), its_group, its_byte, tables_lost ALSO(slot_codes) ALSO(slot_loops))
	gives(TABLE_STAYS(p) && (returned ? tables_lost == before(tables_lost) : tables_lost))
	/* Another slot doesn't change. */
	gives(any_slot == slot && any_byte >= 0 && (uint32_t) any_byte < p->groups.slot_size ? its_group == group : its_group == before(its_group))
	gives(!SLOT_IS_ANY(p) || any_slot == slot || p->groups.slot[any_slot].line == before(p->groups.slot[any_slot].line))
	gives(any_slot == slot || its_byte == before(its_byte))
	gives(p->groups.slot[slot].group == group)
	gives(p->groups.slot[slot].line == -1 && p->groups.group[group].slot == slot)
	gives(WATCHED(&p->groups).start == before(WATCHED(&p->groups).start))
	gives(WATCHED(&p->groups).slot == (WATCH_GROUP(&p->groups) == group ? slot : before(WATCHED(&p->groups).slot)))
)
{
	const Groups *const g = &p->groups;
	g->slot[slot] = (Slot) { group, -1 };
	g->group[group].slot = slot;
#ifdef CBMC
	if (SLOT_IS_ANY(p)) {
		slots_apart(slot, any_slot, g->slot_size);
		slots_apart(any_slot, slot, g->slot_size);
		(void) line_start(any_slot, g->slots, g->slot_size);
	}
#endif
	const int built = build_group_tables(p, g->tables + line_start(slot, g->slots, g->slot_size), codes only_proof(, group));
#ifdef CBMC
	if (!built)
		tables_lost = 1;
	if (any_slot == slot && any_byte >= 0 && (uint32_t) any_byte < g->slot_size) {
		its_group = group;
		its_byte = ANY_TABLE_BYTE(p);
	}
#endif
	return built;
}

#ifdef CBMC
#include "proofs/memory/vp8l-hand.h"
#endif

/* Find a slot for another group, which this line of tiles doesn't need. */
static int
free_slot(Vp8lPicture *p, int line)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)))
	TABLES_RIGHT(needs, p, 1)
	writes(p->groups.next, tables_lost)
	gives(returned >= 0 && returned < p->groups.slots && NEXT_RIGHT(p))
	gives(p->groups.next == SLOT_AFTER(p, returned))
	gives((!tables_lost) == (!before(tables_lost) && p->groups.slot[returned].line != line))
	gives(!SLOT_IS_ANY(p) || SLOT_ORDER(p, before(p->groups.next), any_slot, returned) || p->groups.slot[any_slot].line == line)
	gives(!before(tables_lost) || tables_lost)
	gives(tables_lost || p->groups.slot[returned].line != line)
	/* Only if all slots have this line */
	gives(!tables_lost || before(tables_lost) || !SLOT_IS_ANY(p) || p->groups.slot[any_slot].line == line)
)
{
	Groups *const g = &p->groups;
	int slot = g->next;
	only_proof(const int first = g->next;)
	for (int i = 0; i < g->slots && g->slot[slot].line == line; i++)
	LOOP(
		writes(i, slot)
		keeps(i >= 0 && i <= g->slots && slot >= 0 && slot < g->slots)
		keeps(first == g->next)
		keeps(slot == (g->next + i < g->slots ? g->next + i : g->next + i - g->slots))
		keeps(!SLOT_IS_ANY(p) || (any_slot >= g->next ? any_slot - g->next : any_slot - g->next + g->slots) >= i || g->slot[any_slot].line == line)
		lessens(g->slots - i)
	)
		slot = slot + 1 < g->slots ? slot + 1 : 0;
#ifdef CBMC
	__CPROVER_assert(g->slot[slot].line != line || slot == first,
		"a full lap returns to the slot at the hand");
	tables_lost |= g->slot[slot].line == line;
#endif
	g->next = slot + 1 < g->slots ? slot + 1 : 0;
	return slot;
}

/* In promises: what finding the tables of a group changes */
#define GROUP_CHANGES(b, p) (b)->at, (p)->groups.next, whole((p)->groups.tables), whole((p)->groups.slot), whole((p)->groups.group) TABLE_NOTES

/* The place of the tables of a group, for a tile in this line. Its codes were read before, so
 * there is no error. */
/* Proof: separate; cases OPAQUE:1 */
static uint32_t
find_group(Vp8lBits *b, Vp8lPicture *p, uint32_t i, int line)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)))
	TABLES_RIGHT(needs, p, 1)
	needs(p->colors == NULL || object(p->colors, 1024))
	writes(GROUP_CHANGES(b, p))
	gives(b->at == before(b->at) && NEXT_RIGHT(p))
	gives(returned <= PRODUCT(p->groups.slots, p->groups.slot_size) - p->groups.slot_size)
	gives(p->groups.slot_size <= PRODUCT(p->groups.slots, p->groups.slot_size))
	gives(TABLE_STAYS(p) && (!before(tables_lost) || tables_lost))
	/* The slot there has this group, and all others that this line needs stay. */
	gives(found_slot >= 0 && found_slot < p->groups.slots && returned == PRODUCT(found_slot, p->groups.slot_size))
	gives(!SLOT_IS_ANY(p) || any_slot != found_slot || (p->groups.slot[any_slot].line == line && (tables_lost || its_group == GROUP_NUMBER(p->groups, i))))
	gives(!SLOT_IS_ANY(p) || tables_lost || before(p->groups.slot[any_slot].line) != line || (p->groups.slot[any_slot].line == line && its_group == before(its_group)))
	gives(its_slot == before(its_slot) && its_number == before(its_number))
	/* A stale slot number is harmless. A live one must be reused.
	 * The beginning of each code group is kept in either case. */
	gives(WATCHED(&p->groups).start == before(WATCHED(&p->groups).start))
	gives(tables_lost || WATCHED(&p->groups).slot == (WATCH_GROUP(&p->groups) == GROUP_NUMBER(p->groups, i) ?
		found_slot : before(WATCHED(&p->groups).slot)))
	gives(!SLOT_IS_ANY(p) || any_slot == found_slot || (p->groups.slot[any_slot].line == before(p->groups.slot[any_slot].line) &&
		its_group == before(its_group)))
)
{
	const Groups *const g = &p->groups;
	const int group = i < (uint32_t) g->count ? i : 0;
	only_proof(
		const int key = tile_group(i, g->count), old = g->group[key].slot;
		const int present = old >= 0 && old < g->slots && g->slot[old].group == key;
		const uint32_t first_bit = g->group[key].start;
		const int hand = g->next, lost = tables_lost, previous = its_group, saved = its_byte;
		int retried = 0, taken = -1, exhausted = 0, read = 0, valid = 0, filled = 0;
	)
	int slot = g->group[group].slot;
	if (slot < 0 || slot >= g->slots || g->slot[slot].group != group) {
		only_proof(__CPROVER_assert(!present, "an existing group needs no re-read");)
		PrefixCode codes[CODES];
		const uint32_t at = b->at;
		slot = free_slot(p, line);
		only_proof(
			retried = 1;
			taken = slot;
			exhausted = g->slot[slot].line == line;
			__CPROVER_assert(!exhausted || lost || !SLOT_IS_ANY(p) || g->slot[any_slot].line == line,
				"a full table search cannot leave a slot of another line");
			__CPROVER_assert(!SLOT_IS_ANY(p) || SLOT_ORDER(p, hand, any_slot, slot) || g->slot[any_slot].line == line,
				"all slots skipped before the replacement belong to this line");
		)
		b->at = g->group[group].start;
		only_proof(__CPROVER_assert(b->at == first_bit, "a missing group starts at the bit of its first read");)
		const int there = read_group_codes(b, p, codes only_proof(, group, first_bit));
#ifdef CBMC
		read = !!there;
		valid = there && CONSTANT_RIGHT(p, codes);
		if (!there || !CONSTANT_RIGHT(p, codes))
			tables_lost = 1;
#endif
		if (there)
			only_proof(filled = ) fill_slot(p, slot, group, codes);
		b->at = at;
	}
	only_proof(__CPROVER_assert(present ? slot == old : tables_lost || g->slot[slot].group == key,
		"the hit or replacement belongs to the selected tile");)
	only_proof(
		__CPROVER_assert(present ? !retried && g->next == hand :
			(retried && slot == taken && g->next == SLOT_AFTER(p, taken)),
			"a hit keeps the hand and a miss advances past the chosen slot");
		__CPROVER_assert(!!tables_lost == (lost || (!present && (exhausted || !read || !valid || !filled))),
			"only a full lap or failure to reconstruct the requested group loses the tables");
		__CPROVER_assert((!present && any_slot == taken) || (its_group == previous && its_byte == saved),
			"hits and replacements of other slots keep the selected byte and group");
	)
	g->slot[slot].line = line;
#ifdef CBMC
	found_slot = slot;
#endif
	return line_start(slot, g->slots, g->slot_size);
}

/* The first distances in bytes, for the loops */
static void
near_distances(Vp8lPicture *p)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && p->w >= 1 && p->w <= VP8L_MOST_SIDE)
	writes(bytes(p->symbols.near, sizeof(p->symbols.near)))
	gives(NEAR_RIGHT(p))
)
{
	for (int i = 1; i <= 128; i++)
	LOOP(
		writes(i, bytes(p->symbols.near, sizeof(p->symbols.near)))
		keeps(i >= 1 && i <= 129 && (any_near >= i || NEAR_RIGHT(p)))
		lessens(129 - i)
	)
		p->symbols.near[i & 127] = (has_green(p) ? 1 : 4) * real_distance(i, p->w);
}

/* So many groups always have a slot. */
enum { FEW_GROUPS = 320 };
#define ENOUGH_SLOTS(p) ((p)->groups.slots == (p)->groups.count || (p)->groups.slots >= FEW_GROUPS)

#define EMPTY_BELOW(i) (any_slot < 0 || any_slot >= (i) || slot[any_slot].group == -1)
/* Reserve the tables of all groups, or of as many as there is room for, and find the
 * distances that they need. Returns 0 if there is not enough memory. */
/* Proof: products; cases OPAQUE:1 */
static int
reserve_tables(Vp8lPicture *p, Style style)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && p->cache_bits >= 0 && p->cache_bits <= MOST_CACHE_BITS && p->groups.count >= 1 && p->groups.count <= 1 << 16)
	needs(style >= SIMPLE && style <= GREEN_AND_CACHE && (style == SIMPLE || CACHED(style) == (p->cache_bits > 0)))
	needs(p->w >= 1 && p->w <= VP8L_MOST_SIDE)
	writes(p->style, p->look_up, p->groups.loop_size, p->groups.slot_size, p->groups.slots, p->groups.next, pointer(p->groups.tables), pointer(p->groups.slot), heap,
		bytes(p->symbols.near, sizeof(p->symbols.near)) TABLE_NOTES LITERAL_NOTE)
	gives(!returned || its_literal == UNSEEN)
	gives(!returned || (SLOTS_RIGHT(p) && TABLES_FIT(p)))
	gives(p->style == style)
	gives(returned ? object(p->groups.tables, PRODUCT(p->groups.slots, p->groups.slot_size)) : missing(p->groups.tables))
	gives(returned ? object(p->groups.slot, sizeof(Slot) * p->groups.slots) : missing(p->groups.slot))
	gives(!returned || (TABLE_STAYS(p) && its_group == -1 && !tables_lost))
	gives(returned ? ENOUGH_SLOTS(p) : heap_can_fail)
)
{
	Groups *const g = &p->groups;
	const uint32_t codes = 2 * (CODES_ROOM + cached_colors(p));
	/* Large tables only pay off with many pixels. */
	if (style != SIMPLE && p->all / 8000 >= (uint32_t) g->count && (uint32_t) g->count <= GROUPS_ROOM / (codes + LOOP_TABLES_SIZE(style, MOST_LOOP_BITS)))
		p->look_up = MOST_LOOP_BITS;
	else
		p->look_up = 8;
	p->style = style;
	g->loop_size = style == SIMPLE ? 0 : LOOP_TABLES_SIZE(style, p->look_up);
	g->slot_size = codes + g->loop_size;
	const uint32_t most = GROUPS_ROOM / g->slot_size;
	const int slots = (uint32_t) g->count < most ? g->count : (int) most;
	g->slots = slots;
	g->next = 0;
	Slot *const slot = malloc(sizeof(*slot) * slots);
	uint8_t *const tables = malloc(product(slots, g->slot_size));
	if (!slot || !tables) {
		free(slot);
		free(tables);
		g->slot = NULL;
		g->tables = NULL;
		return 0;
	}
	for (int i = 0; i < slots; i++)
	LOOP(writes(i, whole(slot)) keeps(i >= 0 && i <= slots && EMPTY_BELOW(i)) lessens(slots - i))
		slot[i] = (Slot) { -1, -1 };
#ifdef CBMC
	its_group = -1;
	its_literal = UNSEEN;
	tables_lost = 0;
#endif
	g->slot = slot;
	g->tables = tables;
	if (style != SIMPLE)
		near_distances(p);
	return 1;
}

#ifdef CBMC
/* Observe any one tile before and after compaction, and the relative
 * order of any two groups which will be read from the file. */
anything(any_compact_tile);
anything(other_tile_table);
#define SMALLER_INDEX(i, count) ((unsigned) (i) < (unsigned) (count) ? (unsigned) (i) : 0)
#define INDEX_SAVED(old) SMALLER_INDEX(old(index[SMALLER_INDEX(any_compact_tile, tiles)]), count)
#define LOWER_GROUP SMALLER_INDEX(any_tile_table, count)
#define HIGHER_GROUP SMALLER_INDEX(other_tile_table, count)
#define ORDERED_NUMBERS (LOWER_GROUP >= HIGHER_GROUP || numbers[LOWER_GROUP] < 0 || numbers[HIGHER_GROUP] < 0 || numbers[LOWER_GROUP] < numbers[HIGHER_GROUP])
#endif

/* Give new numbers to the groups that tiles have, and -1 to the others. Returns how many
 * these are. */
/* Proof: z3; separate */
static int
number_groups(uint16_t *index, uint32_t tiles, int *numbers, int count)
PROMISE(
	needs(count >= 1 && count <= 1 << 16 && object(numbers, sizeof(int) * count))
	needs(tiles <= 1 << 25 && (tiles ? object(index, sizeof(uint16_t) * tiles) : missing(index)))
	writes(whole(numbers); tiles != 0: whole(index))
	gives(returned >= 0 && returned <= count)
	gives(tiles || numbers[0] == 0)
	gives(ORDERED_NUMBERS)
	gives(numbers[LOWER_GROUP] >= -1 && numbers[LOWER_GROUP] < returned)
	gives(!tiles || (numbers[INDEX_SAVED(before)] >= 0 && numbers[INDEX_SAVED(before)] < returned &&
		index[SMALLER_INDEX(any_compact_tile, tiles)] == numbers[INDEX_SAVED(before)]))
)
{
	only_proof(
		const uint32_t watched = SMALLER_INDEX(any_compact_tile, tiles);
		const uint16_t original = tiles ? index[watched] : 0;
		const int key = tile_group(original, count);
	)
	numbers[0] = !tiles;
	for (uint32_t i = 0; i < tiles; i++)
	LOOP(
		writes(i, whole(numbers))
		keeps(i <= tiles && (tiles || numbers[0] == 1))
		keeps(watched >= i || numbers[key] == 1)
		lessens(tiles - i)
	)
	{
		const int group = any_at(&index[i]);
		numbers[group < count ? group : 0] = 1;
	}
	int used = 0;
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, used, whole(numbers))
		keeps(i >= 0 && i <= count && used >= 0 && used <= i)
		keeps(tiles || numbers[0] == (i == 0))
		keeps(!tiles || (key < i ? numbers[key] >= 0 && numbers[key] < used : numbers[key] == 1))
		keeps(LOWER_GROUP >= (unsigned) i || (numbers[LOWER_GROUP] >= -1 && numbers[LOWER_GROUP] < used))
		keeps(HIGHER_GROUP >= (unsigned) i || ORDERED_NUMBERS)
		lessens(count - i)
	)
		numbers[i] = numbers[i] ? used++ : -1;
	if (index)
		for (uint32_t i = 0; i < tiles; i++)
		LOOP(
			writes(i, whole(index))
			keeps(i <= tiles && (!tiles || index[watched] == (watched < i ? numbers[key] : original)))
			lessens(tiles - i)
		)
		{
			const int group = any_at(&index[i]);
			index[i] = any_at(&numbers[group < count ? group : 0]);
		}
	return used;
}

/* Are there enough slots for the groups of each line of tiles? If codes have to be read again,
 * this may only happen `*again` times. Each line does it once at most for each of its groups.
 * No picture from the encoder of libwebp has more than 2,600 tiles. */
/* Proof: separate; z3 */
static int
groups_fit(const Vp8lPicture *p, uint32_t *again)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && object(again, sizeof(uint32_t)))
	TABLES_RIGHT(needs, p, 1)
	needs(ENOUGH_SLOTS(p))
	needs(p->groups.tiles ? object(p->groups.index, sizeof(uint16_t) * p->groups.tiles) : missing(p->groups.index))
	writes(*again, whole(p->groups.group) GROUPS_NOTE ALSO(slot_codes) ALSO(slot_loops))
	gives(TABLE_STAYS(p))
	gives(returned || (TOO_MANY_GROUPS && p->groups.count > FEW_GROUPS))
	gives(WATCHED(&p->groups).start == before(WATCHED(&p->groups).start))
	gives(!returned || p->groups.count <= p->groups.slots || WATCHED(&p->groups).slot ==
		(WATCH_GROUP(&p->groups) < p->groups.slots ? WATCH_GROUP(&p->groups) : -1))
	gives(*again <= before(*again) && (returned && p->groups.count > p->groups.slots ? 1 : *again == before(*again)))
)
{
	const Groups *const g = &p->groups;
#ifdef CBMC
	many_groups = g->count > FEW_GROUPS;
	const int watched = WATCH_GROUP(g);
	const uint32_t bit = WATCHED(g).start, allowed = *again;
	TileTally tally;
	tile_begin(&tally);
#endif
	if (g->count <= g->slots)
		return 1;
	uint32_t all = 0;
	/* For now, the place of the slot tells the last line. */
	for (int i = 0; i < g->count; i++)
	LOOP(
		writes(i, whole(g->group))
		keeps(i >= 0 && i <= g->count && WATCHED(g).start == bit)
		keeps(watched >= i || WATCHED(g).slot == -1)
		lessens(g->count - i)
	)
		g->group[i].slot = -1;
	int line = 0, some = 0;
	for (uint32_t i = 0, x = 0; i < g->tiles; i++, x++)
	LOOP(
		writes(i, x, line, some, all, whole(g->group), tally)
		keeps(i <= g->tiles && x <= g->across && line >= 0 && (uint32_t) line <= i && some >= 0 && (uint32_t) some <= x && all <= i)
		keeps(WATCHED(g).start == bit && all <= *again && *again == allowed)
		keeps(tally.x == x && tally.line == line && tally.all == all && tally.some == some && !tally.refused)
		lessens(g->tiles - i)
	)
	{
		if (x == g->across) {
			line++;
			x = some = 0;
		}
		only_proof(
			const int key = tile_group(g->index[i], g->count);
			const int previous = WATCHED(g).slot;
			tile_take(&tally, g->across, g->slots, *again, g->group[key].slot);
		)
		const uint32_t tile = any_at(&g->index[i]);
		int *const last = &g->group[tile < (uint32_t) g->count ? tile : 0].slot;
		const int other = any_at(last) != line;
		*last = line;
		some += other;
		all += other;
		only_proof(
			__CPROVER_assert(WATCHED(g).slot == (key == watched ? tally.line : previous),
				"only the group of this tile gets the current line");
			__CPROVER_assert(all == tally.all && line == tally.line && x + 1 == tally.x && some == tally.some,
				"each line charges only the first use of each group");
		)
		if (some > g->slots || all > *again) {
			only_proof(__CPROVER_assert(tally.refused, "a refusal exceeds the slots or the re-read budget");)
			return 0;
		}
		only_proof(__CPROVER_assert(!tally.refused, "the charge fits both slots and the re-read budget");)
	}
	*again -= all;
	only_proof(__CPROVER_assert(*again == allowed - tally.all, "the budget loses exactly the charged groups");)
	/* The first groups are there. */
	for (int i = 0; i < g->count; i++)
	LOOP(
		writes(i, whole(g->group))
		keeps(i >= 0 && i <= g->count && WATCHED(g).start == bit)
		keeps(watched >= i || WATCHED(g).slot == (watched < g->slots ? watched : -1))
		lessens(g->count - i)
	)
		g->group[i].slot = i < g->slots ? i : -1;
	return 1;
}

/* Do the tables for a loop pay off? Those of a group take as long as so many pixels without them. */
#ifndef WORTH_TABLES
#define WORTH_TABLES 256
#endif
static int
worth_loop(const Vp8lPicture *p, uint32_t again)
{
	const uint32_t count = p->groups.count;
	return p->all / WORTH_TABLES >= (count <= FEW_GROUPS ? count : count + again);
}

/* The group with number n has these codes. Are its literals opaque, too? */
static void
look_at_literals(Vp8lPicture *p, const PrefixCode codes[CODES], const OpaqueLiterals *opaque, int n)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes))
	needs(opaque == NULL ? !p->opaque : OPAQUE_LITERALS(opaque))
	needs(OPAQUE_SO_FAR(p, opaque))
	writes(p->opaque LITERAL_NOTE)
	gives(OPAQUE_SO_FAR(p, opaque) && (before(p->opaque) || !p->opaque))
	gives(n == any_number && opaque != NULL ? its_literal == LITERAL_OF(codes, opaque) : its_literal == before(its_literal))
)
{
#ifdef CBMC
	if (n == any_number && opaque)
		its_literal = LITERAL_OF(codes, opaque);
#endif
	(void) n;
	const PrefixCode *const c = opaque && opaque->code == GREEN ? &codes[GREEN] : &codes[ALPHA];
	for (int k = 0; p->opaque && k < c->count; k++)
	LOOP(
		writes(k, p->opaque)
		keeps(k >= 0 && k <= c->count && (entered(p->opaque) || !p->opaque))
		keeps(!p->opaque || LITERAL_OPAQUE(its_literal, opaque) || (n == any_number && any_listed >= k))
		lessens(c->count - k)
	)
	{
		const uint32_t symbol = c->entries[k] >> 4;
		p->opaque = symbol >= LITERALS || opaque->there[symbol % LITERALS];
	}
}

/* A group has other colors than the style allows. */
enum { OTHER_STYLE = 1 };

anything(any_group);
/* Red, blue and alpha never change if this is also true for the next group. */
static void
stay_plain(Vp8lPicture *p, int plain)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)))
	TABLES_RIGHT(needs, p, 1)
	needs(p->groups.tiles || its_group == -1)
	writes(p->plain ALSO(slot_codes))
	gives(p->plain == (before(p->plain) & plain) && TABLE_STAYS(p))
)
{
	p->plain &= plain;
}

/* In promises: a picture without tiles has a single group. Its style and the constant parts are those of this group. */
#define FIRST_FITS(p, count, codes) ((p)->groups.tiles || ((count) == 1 && CONSTANT_OF(codes) == (p)->constant && ((p)->style == SIMPLE || HAS_GREEN(p) == ONE_COLOR(codes))))
/* Read the groups from i on, whose codes are there already, and build the tables of the first
 * ones that have a number. Returns 0, 422 or OTHER_STYLE. */
/* Proof: separate; cases OPAQUE:1 */
static int
build_groups(Vp8lBits *b, Vp8lPicture *p, const int *numbers, int i, int count, uint32_t start, PrefixCode codes[CODES], const OpaqueLiterals *opaque)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)))
	TABLES_RIGHT(needs, p, 1)
	needs(p->colors == NULL || object(p->colors, 1024))
	needs(count <= 1 << 16 && i >= 0 && i < count && object(numbers, sizeof(int) * count))
	needs(object(codes, CODES * sizeof(PrefixCode)) && CODES_RIGHT(codes) && ITS_CODES(codes, numbers[i]))
	needs(its_group == -1 && its_literal == UNSEEN && FIRST_FITS(p, count, codes) && (p->groups.tiles || numbers[i] == 0))
	needs(opaque == NULL ? !p->opaque : OPAQUE_LITERALS(opaque))
	writes(b->at, p->plain, p->opaque, whole(p->groups.tables), whole(p->groups.slot), whole(p->groups.group), bytes(codes, CODES * sizeof(PrefixCode)) TABLE_NOTES LITERAL_NOTE)
	/* It has looked at the group with any number, if there is one. */
	gives(OPAQUE_SO_FAR(p, opaque))
	gives(returned || opaque == NULL || any_group < i || any_group >= count || any_number < 0 || numbers[any_group] != any_number || its_literal != UNSEEN)
	gives(returned == 0 || returned == 422 || (returned == OTHER_STYLE && HAS_GREEN(p)))
	/* The first groups have the first slots. */
	gives(TABLE_STAYS(p) && (returned || tables_lost == before(tables_lost)) && (its_group == -1 || its_group == any_slot))
	gives(returned != OTHER_STYLE || p->groups.tiles)
	gives(returned || COLORS_READ(p))
	gives(returned || numbers[i] != 0 || !SLOT_IS_ANY(p) || any_slot != 0 || its_group == 0)
)
{
	/* libwebp looks at groups without tiles, too, if there are few. */
	const int all_count = count <= 1000 && (uint32_t) count <= p->all;
	/* Track the last update of a selected table. The order of
	 * number_groups gives each retained group a different number. */
	only_proof(
		const int watch = WATCH_GROUP(&p->groups);
		uint32_t recorded = 0;
		int placed = 0;
	)
	for (;;)
	LOOP(
		writes(i, start, recorded, placed, b->at, p->plain, p->opaque, whole(p->groups.tables), whole(p->groups.slot), whole(p->groups.group), bytes(codes, CODES * sizeof(PrefixCode)) TABLE_NOTES LITERAL_NOTE)
		keeps(OPAQUE_SO_FAR(p, opaque) && (opaque != NULL || !p->opaque))
		keeps(opaque == NULL || any_group < entered(i) || any_group >= i || any_number < 0 || numbers[any_group] != any_number || its_literal != UNSEEN)
		keeps(i >= 0 && i < count && CODES_RIGHT(codes) && ITS_CODES(codes, numbers[i]))
		keeps(TABLE_STAYS(p) && tables_lost == entered(tables_lost) && (its_group == -1 || its_group == any_slot))
		keeps(p->groups.tiles || (its_group == -1 && FIRST_FITS(p, count, codes) && numbers[i] == 0))
		keeps(i == entered(i) || numbers[entered(i)] != 0 || !SLOT_IS_ANY(p) || any_slot != 0 || its_group == 0)
		keeps(!placed || WATCHED(&p->groups).start == recorded)
		keeps(any_group < entered(i) || any_group >= i || numbers[any_group] != watch || placed)
		lessens(count - i)
	)
	{
		const int n = numbers[i], green = only_green(codes);
		stay_plain(p, green || (n < 0 && !all_count));
		if (n >= 0)
			look_at_literals(p, codes, opaque, n);
		if (n >= 0 && n < p->groups.count) {
			if (has_green(p) && (!green || constant_of(codes) != p->constant))
				return OTHER_STYLE;
			p->groups.group[n] = (Group) { start, -1 };
			only_proof(if (n == watch) { recorded = start; placed = 1; })
			if (n < p->groups.slots && !fill_slot(p, n, n, codes))
				return 422;
		}
		only_proof(__CPROVER_assert(!placed || WATCHED(&p->groups).start == recorded,
			"building a table keeps the first bit of its group");)
		if (++i == count)
			return 0;
		start = b->at;
		if (!read_group_codes(b, p, codes only_proof(, numbers[i], start)))
			return 422;
	}
}

/* Give new numbers to all groups, and read the codes of the first one that a tile has. It says whether some parts of a color
 * never change, and which values they have. The group i is that one, and its codes begin at `start`. Returns 0, 413 or 422. */
/* Proof: separate */
static int
begin_groups(Vp8lBits *b, Vp8lPicture *p, int count, int *numbers, PrefixCode codes[CODES], int *i, uint32_t *start)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)) && p->cache_bits >= 0 && p->cache_bits <= MOST_CACHE_BITS)
	needs(p->style == SIMPLE && p->look_up == 8)
	needs(p->groups.tiles <= 1 << 25 && count >= 1 && count <= 1 << 16 && object(numbers, sizeof(int) * count) && object(codes, CODES * sizeof(PrefixCode)))
	needs(p->groups.group == NULL && (p->colors == NULL || object(p->colors, 1024)) && object(i, sizeof(int)) && object(start, sizeof(uint32_t)))
	needs(p->groups.tiles ? object(p->groups.index, sizeof(uint16_t) * p->groups.tiles) : missing(p->groups.index) && count == 1)
	writes(b->at, p->plain, p->constant, p->groups.count, pointer(p->groups.group), heap, whole(numbers), bytes(codes, CODES * sizeof(PrefixCode)), *i, *start ALSO(slot_codes) ALSO(slot_loops); p->groups.index != NULL: whole(p->groups.index))
	gives(returned == 0 || (returned == 413 && heap_can_fail) || returned == 422)
	gives(returned || (p->groups.count >= 1 && p->groups.count <= count && p->constant == CONSTANT_OF(codes)))
	gives(returned ? p->groups.group == NULL || object(p->groups.group, 1) : object(p->groups.group, sizeof(Group) * p->groups.count))
	gives(returned || (*i >= 0 && *i < count && CODES_RIGHT(codes) && ITS_CODES(codes, numbers[*i])))
	gives(returned || (ORDERED_NUMBERS && (LOWER_GROUP >= (unsigned) *i || numbers[LOWER_GROUP] < 0)))
	gives(returned || p->groups.tiles || (*i == 0 && numbers[0] == 0))
)
{
	Groups *const g = &p->groups;
	uint32_t from = b->at;
	g->count = number_groups(g->index, g->tiles, numbers, count);
	if (!g->count)
		return 422;
	if (!(g->group = malloc(sizeof(*g->group) * g->count)))
		return 413;
	int right = read_group_codes(b, p, codes only_proof(, numbers[0], from)), plain = 1, k = 0;
	const int all_count = count <= 1000 && (uint32_t) count <= p->all;
	for (; right && numbers[k] < 0 && k < count - 1; k++)
	LOOP(
		writes(k, from, right, plain, b->at, bytes(codes, CODES * sizeof(PrefixCode)))
		keeps(k >= 0 && k < count && (!right || (CODES_RIGHT(codes) && ITS_CODES(codes, numbers[k]))))
		keeps(g->tiles || k == 0)
		keeps(LOWER_GROUP >= (unsigned) k || numbers[LOWER_GROUP] < 0)
		lessens(count - k)
	)
	{
		plain &= only_green(codes) || !all_count;
		from = b->at;
		right = read_group_codes(b, p, codes only_proof(, numbers[k + 1], from));
	}
	if (!right)
		return 422;
	p->plain = plain;
	p->constant = constant_of(codes);
	*i = k;
	*start = from;
	only_proof(__CPROVER_assert(*i == k && *start == from, "the first retained group keeps its number and bit");)
	return 0;
}

/* The tables are for another style, so others follow. */
static void
drop_tables(Vp8lPicture *p)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && OWNED(p->groups.tables) && OWNED(p->groups.slot))
	writes(heap ALSO(slot_codes) ALSO(slot_loops))
	frees(p->groups.tables, p->groups.slot)
)
{
	free(p->groups.tables);
	free(p->groups.slot);
}

/* Read all groups. The first one that a tile has tells which loop is likely the right one,
 * if there may be one. `again` is like for open_main_picture(). */
/* Proof: closed-tables; separate */
static int
read_groups(Vp8lBits *b, Vp8lPicture *p, int count, int loops, const OpaqueLiterals *opaque, uint32_t *again)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)) && p->cache_bits >= 0 && p->cache_bits <= MOST_CACHE_BITS)
	needs(object(again, sizeof(uint32_t)))
	needs(p->style == SIMPLE && p->look_up == 8 && TILES_KNOWN(p) && count >= 1 && count <= 1 << 16 && p->w >= 1 && p->w <= VP8L_MOST_SIDE)
	needs(p->groups.tables == NULL && p->groups.slot == NULL && p->groups.group == NULL)
	needs(p->colors == NULL || object(p->colors, 1024))
	needs(p->groups.tiles ? object(p->groups.index, sizeof(uint16_t) * p->groups.tiles) : missing(p->groups.index) && count == 1)
	needs(opaque == NULL ? !p->opaque : OPAQUE_LITERALS(opaque))
	writes(b->at, *again, p->plain, p->opaque, p->constant, p->style, p->look_up, heap, p->groups.count, p->groups.loop_size, p->groups.slot_size, p->groups.slots, p->groups.next,
		bytes(p->symbols.near, sizeof(p->symbols.near)),
		pointer(p->groups.tables), pointer(p->groups.slot), pointer(p->groups.group) TABLE_NOTES LITERAL_NOTE GROUPS_NOTE; p->groups.index != NULL: whole(p->groups.index))
	gives(returned == 0 || (returned == 413 && (heap_can_fail || (TOO_MANY_GROUPS && count > FEW_GROUPS))) || returned == 422)
	gives(loops || returned || p->style == SIMPLE)
	gives(returned || OPAQUE_SO_FAR(p, opaque))
	gives(returned || (SLOTS_RIGHT(p) && TABLES_FIT(p) && COLORS_READ(p)))
	gives(!returned || p->groups.tables == NULL || object(p->groups.tables, 1))
	gives(!returned || p->groups.slot == NULL || object(p->groups.slot, 1))
	gives(!returned || p->groups.group == NULL || object(p->groups.group, 1))
	gives(returned || object(p->groups.tables, PRODUCT(p->groups.slots, p->groups.slot_size)))
	gives(returned || object(p->groups.slot, sizeof(Slot) * p->groups.slots))
	gives(returned || object(p->groups.group, sizeof(Group) * p->groups.count))
	gives(returned || (TABLE_STAYS(p) && !tables_lost))
	/* A picture without tiles has a single group, in slot 0. */
	gives(returned || p->groups.tiles || !SLOT_IS_ANY(p) || SLOT_HAS(0, 0))
)
{
	PrefixCode codes[CODES];
	int *const numbers = calloc(count, sizeof(*numbers));
	if (!numbers)
		return 413;
	int i;
	uint32_t start;
	int status = begin_groups(b, p, count, numbers, codes, &i, &start);
	if (status)
		goto done;
	const uint32_t next = b->at;
	loops &= worth_loop(p, *again);
	const Style style = p->cache_bits ? COLORS_AND_CACHE : WHOLE_COLORS, green = p->cache_bits ? GREEN_AND_CACHE : ONLY_GREEN;
	status = 413;
	if (!reserve_tables(p, !loops ? SIMPLE : only_green(codes) ? green : style))
		goto done;
	status = build_groups(b, p, numbers, i, count, start, codes, opaque);
	if (status == OTHER_STYLE) {
		drop_tables(p);
		status = 413;
		if (!reserve_tables(p, style))
			goto done;
		b->at = start;
		status = read_group_codes(b, p, codes only_proof(, numbers[i], start)) && b->at == next ? build_groups(b, p, numbers, i, count, start, codes, opaque) : 422;
		if (status == OTHER_STYLE)
			status = 422;
	}
	if (!status && !groups_fit(p, again))
		status = 413;
done:
	free(numbers);
	return status;
}

/* ---- Symbols ---- */

/* Read the number that belongs to the prefix of a length or a distance. */
INLINE uint32_t
read_prefixed(Vp8lBits *b, uint32_t prefix)
{
	if (prefix < 4)
		return prefix + 1;
	const int extra = (prefix - 2) >> 1 & 31;
	return ((2 + (prefix & 1)) << extra) + take_bits(b, extra) + 1;
}

/* Copy pixels that came before to p->at, one after the other, because they can overlap. The proofs also know the picture and the
 * distance. */
static void
copy_pixels(uint32_t *pixels, uint32_t to, uint32_t from, uint32_t count only_proof(, const Vp8lPicture *p, uint32_t distance))
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && p->style == SIMPLE && !p->narrow && PLACES_RIGHT(p) && PROGRESS_RIGHT(p) && p->done <= 1 << 30 && p->room <= 1 << 26)
	needs(object(p->pixels, PIXEL_BYTES(p) + BYTES_BEHIND) && points(pixels, (uint32_t *) p->pixels) && to == p->at && PIXELS_STAY(p))
	needs(count <= p->room - p->at && count <= p->room && from <= p->room - count)
	needs(distance >= 1 && distance <= p->done && from == (p->at < distance ? p->at + (p->lap - distance) : p->at - distance))
	writes(whole(p->pixels))
	gives(OLD_STAYS(SIMPLE, p->pixels, GONE(p), LAP_NOW(p), 4 * p->at, 4 * (p->at + count)))
	gives(COPIES_OLD(SIMPLE, p->pixels, GONE(p), LAP_NOW(p), 4 * p->at, 4 * p->at, 4 * count, 4 * distance))
	/* Each byte is the one that the distance leads to, also if the copy has written that itself. */
	gives(COPIED(before, p->pixels, 4 * p->at, 4 * from, 4 * count))
)
{
#ifdef CBMC
	const uint32_t here = OLD_PLACE(SIMPLE, GONE(p)), behind = here + LAP_NOW(p), room = PIXEL_BYTES(p);
#endif
	for (uint32_t i = 0; i < count; i++)
	LOOP(
		writes(i, whole(pixels))
		keeps(i <= count && COPIED(entered, p->pixels, 4 * to, 4 * from, 4 * i))
		keeps(from < to || any_source < 0 || (uint32_t) any_source < 4 * (from + i) || (uint32_t) any_source >= 4 * (from + count) || p->pixels[any_source] == entered(p->pixels[any_source]))
		keeps(BOTH_STAY(entered, p->pixels, 4 * to, 4 * (to + count), room))
		lessens(count - i)
	)
		pixels[to + i] = pixels[from + i];
}

#ifdef CBMC
/* After a copy, this byte of the i-th new pixel is that of the picture where the copy comes from. */
/* Proof: choose; separate */
static void
copy_known(const Vp8lPicture *p, uint32_t i, uint32_t channel, uint32_t count, uint32_t distance)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && p->style == SIMPLE && !p->narrow && PLACES_RIGHT(p) && PROGRESS_RIGHT(p) && p->done <= 1 << 30 && p->room <= 1 << 26)
	needs(object(p->pixels, PIXEL_BYTES(p) + BYTES_BEHIND) && i < count && channel < 4)
	needs(choose(any_old, p->done - count + i - distance) && choose(any_channel, channel) && choose(any_pixel, 4 * (p->at - count + i) + channel))
	needs(choose(any_source, 4 * (p->at - count + i - distance + (p->at - count < distance ? p->lap : 0)) + channel))
	needs(COPY_FACTS(p, count, distance) && OLD_FOLLOWED(p->done - count + i))
	writes()
	gives(p->pixels[4 * (p->at - count + i) + channel] == (uint8_t) (picture[p->done - count + i - distance] >> 8 * channel))
)
{
	(void) p, (void) i, (void) channel, (void) count, (void) distance;
}

/* The program takes the i-th new pixel, too. */
/* Proof: separate */
static void
follow_pixel(const Vp8lPicture *p, uint32_t i, uint32_t count)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && p->style == SIMPLE && !p->narrow && PLACES_RIGHT(p) && PROGRESS_RIGHT(p) && p->done <= 1 << 30 && p->room <= 1 << 26)
	needs(object(p->pixels, PIXEL_BYTES(p) + BYTES_BEHIND) && i < count && FOLLOWS && steps.part == STEP_COPY && steps.count == count && steps.copied == i)
	needs(steps.done == p->done - count + i && steps.cache_bits >= 0 && steps.cache_bits <= MOST_CACHE_BITS)
	needs(COPY_FACTS(p, count, steps.distance) && OLD_FOLLOWED(p->done - count + i))
	writes(STEPS_CHANGE)
	gives(steps.at == before(steps.at) && steps.w == before(steps.w) && steps.all == before(steps.all) && steps.cache_bits == before(steps.cache_bits) && steps.distance == before(steps.distance))
	gives(steps.done == before(steps.done) + 1 && steps.part == (i + 1 == count ? STEP_GREEN : STEP_COPY) && steps.copied == i + 1 && steps.count == count)
	gives(steps.wrong || OLD_FOLLOWED(p->done - count + i + 1))
	gives(any_place < 0 || any_place >= 1 << MOST_CACHE_BITS || steps_cache[STEP_CACHED + any_place] == \
		(steps.cache_bits && (uint32_t) any_place == HASHED(((const uint32_t *) p->pixels)[p->at - count + i], steps.cache_bits) ? ((const uint32_t *) p->pixels)[p->at - count + i] : before(steps_cache[STEP_CACHED + (any_place & 2047)])))
)
{
	const uint32_t distance = steps.distance;
	copy_known(p, i, 0, count, distance);
	copy_known(p, i, 1, count, distance);
	copy_known(p, i, 2, count, distance);
	copy_known(p, i, 3, count, distance);
	__CPROVER_assert(((const uint32_t *) p->pixels)[p->at - count + i] == picture[steps.done - distance], "the pixel has the color of the picture where it comes from");
	follow_copied();
}

/* The program takes the pixels of a copy in a picture without a cache. */
/* Proof: separate */
static void
follow_pixels(const Vp8lBits *b, const Vp8lPicture *p, uint32_t count)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && object(p, sizeof(Vp8lPicture)) && p->style == SIMPLE && !p->narrow && PLACES_RIGHT(p) && PROGRESS_RIGHT(p) && p->done <= 1 << 30 && p->room <= 1 << 26)
	needs(object(p->pixels, PIXEL_BYTES(p) + BYTES_BEHIND) && !p->cache_bits && COPY_FOLLOWED(b, p, 0, count) && (!FOLLOWS || COPY_FACTS(p, count, steps.distance)))
	writes(STEPS_CHANGE)
	gives(FOLLOWED(b, p))
)
{
	for (uint32_t i = 0; i < count && FOLLOWS; i++)
	LOOP(
		writes(i, STEPS_CHANGE)
		keeps(i <= count && COPY_FOLLOWED(b, p, i, count) && (!FOLLOWS || steps.distance == entered(steps.distance)))
		lessens(count - i)
	)
		follow_pixel(p, i, count);
}
#endif

/* The cache of a picture without a loop begins with the place 0. In proofs, the program takes the pixels of a copy here. It has already
 * taken a single one. */
/* Proof: separate */
static void
remember_pixels(const Vp8lPicture *p, uint32_t from, uint32_t count only_proof(, const Vp8lBits *b, int copied))
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && object(p, sizeof(Vp8lPicture)) && p->style == SIMPLE && !p->narrow && PLACES_RIGHT(p) && PROGRESS_RIGHT(p) && p->done <= 1 << 30 && p->room <= 1 << 26)
	needs(p->cache_bits >= 1 && p->cache_bits <= MOST_CACHE_BITS && object(p->cache, 4 * CACHE_ENTRIES) && object(p->pixels, PIXEL_BYTES(p) + BYTES_BEHIND))
	needs(count >= 1 && count <= p->at && from == p->at - count && (copied || count == 1))
	needs(copied ? COPY_FOLLOWED(b, p, 0, count) && (!FOLLOWS || COPY_FACTS(p, count, steps.distance)) : ONE_FOLLOWED(b, p))
	writes(whole(p->cache), STEPS_CHANGE ALSO(green_says) ALSO(recent_says))
	gives(FOLLOWED(b, p))
)
{
	const uint32_t *const pixels = (const uint32_t *) p->pixels + from;
	uint32_t *const cache = p->cache;
	const int shift = 32 - p->cache_bits;
	for (uint32_t i = 0; i < count; i++)
	LOOP(
		writes(i, whole(cache), STEPS_CHANGE ALSO(green_says) ALSO(recent_says))
		keeps(i <= count && (copied ? COPY_FOLLOWED(b, p, i, count) && (!FOLLOWS || steps.distance == entered(steps.distance)) : i ? FOLLOWED(b, p) : ONE_FOLLOWED(b, p)) && (!entered(steps.wrong) || steps.wrong))
		lessens(count - i)
	)
	{
#ifdef CBMC
		if (copied && FOLLOWS)
			follow_pixel(p, i, count);
#endif
		cache[HASH_PLACE(pixels[i], shift)] = pixels[i];
	}
}

/* The group of the pixel at x and y */
INLINE uint32_t
group_of(const Groups *g, uint32_t x, uint32_t y)
{
	if (!g->tiles)
		return 0;
	const uint32_t tile = product(y >> g->shift, g->across) + (x >> g->shift);
	return g->index[tile < g->tiles ? tile : 0];
}

#ifdef CBMC
/* If so many rows have x pixels behind row y, they end with the picture or before. */
static void
rows_inside(uint32_t rows, uint32_t x, uint32_t y, uint32_t w, uint32_t h)
PROMISE(
	needs(w >= 1 && w <= VP8L_MOST_SIDE && h <= VP8L_MOST_SIDE && y <= h && x <= 1 << 30 && PRODUCT(y, w) + x <= PRODUCT(h, w))
	needs(PRODUCT(rows, w) <= x && (rows <= 1 << 15 || x >= PRODUCT(1 << 15, w)))
	writes()
	gives(PRODUCT(y + rows, w) == PRODUCT(y, w) + PRODUCT(rows, w) && rows <= h && y + rows <= h)
)
{
	(void) product(y, w);
	(void) product(h, w);
	adds_up(y, rows, y + rows, w);
	if (rows > 1 << 15)
		lines_apart(h, 1 << 15, w);
	else {
		lines_apart(h, rows, w);
		if (y + rows <= 1 << 15)
			lines_apart(h, y + rows, w);
	}
}

/* The next codeword is read with the tables at this place. They are those of the group of the tile that has the next pixel, and that
 * one is in the picture. */
static void
check_tile(const Vp8lPicture *p, uint32_t offset, uint32_t x, uint32_t y)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && PICTURE_SIDES(p) && TABLES_KNOWN(p) && x < (uint32_t) p->w && y < (uint32_t) p->h && PRODUCT(y, p->w) + x == p->done)
	needs(p->groups.tiles == 0 || object(p->groups.index, sizeof(uint16_t) * p->groups.tiles))
	needs(p->groups.tiles == 0 || PRODUCT(y >> p->groups.shift, p->groups.across) + (x >> p->groups.shift) < p->groups.tiles)
	needs(p->groups.tiles ? offset == PRODUCT(found_slot, p->groups.slot_size) && \
		SLOT_HAS(found_slot, GROUP_NUMBER(p->groups, p->groups.index[PRODUCT(y >> p->groups.shift, p->groups.across) + (x >> p->groups.shift)])) : offset == 0 && SLOT_HAS(0, 0))
	writes()
)
{
	(void) p, (void) offset, (void) x, (void) y;
}

/* The tables that begin at `all` say what the codes of this group do. */
#define GROUP_TABLES(p, slot) ((const uint16_t *) ((p)->groups.tables + PRODUCT(slot, (p)->groups.slot_size) + (p)->groups.loop_size))
#define TABLES_OF(all, cached, plain, constant, group) CLOSED(group_says, tables_lost || CODES_SAY(all, cached, plain, constant, group))
/* That is true for a slot which was built for it. A proof with "closed-tables" doesn't see which tables such a fact is about. So these have the
 * same name wherever it is used. */
/* Proof: choose; cases OPAQUE:1 */
static void
group_known(const Vp8lPicture *p, int slot, const uint16_t *tables, uint32_t group)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)))
	TABLES_RIGHT(needs, p, 1)
	needs(slot >= 0 && slot < p->groups.slots && group <= 1 << 16 && tables == GROUP_TABLES(p, slot))
	needs(choose(any_slot, slot) && choose(any_byte, 0) && SLOT_HAS(slot, (int) group))
	writes()
	gives(TABLES_OF(tables, CACHED_COLORS(p), NO_TABLES(p), p->constant, group))
)
{
	(void) p, (void) tables, (void) group;
	(void) line_start(slot, p->groups.slots, p->groups.slot_size);
}

#define ROOM_OF(part, cached) ((part) == GREEN ? GREEN_ROOM + (cached) : rooms[part])
/* What is true for any part is true for this one. */
/* Proof: z3; choose */
static void
part_known(const uint16_t *all, int cached, int plain, uint32_t constant, uint32_t group, int part)
PROMISE(
	needs(cached >= 0 && cached <= 1 << MOST_CACHE_BITS && object(all, 2 * (CODES_ROOM + cached)) && group <= 1 << 16)
	needs(part >= GREEN && part <= DISTANCE && !tables_lost && choose(any_part, part) && TABLES_OF(all, cached, plain, constant, group))
	writes()
	gives(CODEWORDS_RIGHT(CODE_OF(group, part), ALPHABET(part, cached)))
	gives(!FIFTEEN(any_next) || (plain && IS_COLOR(part) ? CODEWORD(CODE_OF(group, part), any_next) == CONSTANT_ENTRY(constant, part) && (constant & 0xff00) == 0 : \
		TABLE_SAYS(all + places[part], ROOM_OF(part, cached), CODE_OF(group, part), any_next)))
)
{
	(void) all, (void) plain, (void) constant, (void) group, (void) part;
}

/* A part with a single value has no bits, and the code of the group says the same. */
/* Proof: choose */
static void
same_constant(uint32_t constant, uint32_t group, int part, uint32_t next)
PROMISE(
	needs(IS_COLOR(part) && group <= 1 << 16 && choose(any_next, next & 0x7fff))
	needs(!FIFTEEN(any_next) || (CODEWORD(CODE_OF(group, part), any_next) == CONSTANT_ENTRY(constant, part) && (constant & 0xff00) == 0))
	writes()
	gives(CODEWORD(CODE_OF(group, part), next) == CONSTANT_ENTRY(constant, part) && (constant & 0xff00) == 0)
)
{
	(void) constant, (void) group, (void) part, (void) next;
}

/* What find_entry() finds there is the codeword that these bits begin with, in the code of this part of the group. Or the part has a single value. */
/* Proof: closed-tables */
static void
check_symbol(const uint16_t *all, int cached, int plain, uint32_t constant, uint32_t group, int part, uint32_t next)
PROMISE(
	needs(cached >= 0 && cached <= 1 << MOST_CACHE_BITS && object(all, 2 * (CODES_ROOM + cached)) && group <= 1 << 16)
	needs(part >= GREEN && part <= DISTANCE && TABLES_OF(all, cached, plain, constant, group))
	writes()
	gives(tables_lost || (plain && IS_COLOR(part) ? CODEWORD(CODE_OF(group, part), next) == CONSTANT_ENTRY(constant, part) && (constant & 0xff00) == 0 : \
		find_entry(all + places[part], ROOM_OF(part, cached), next) == CODEWORD(CODE_OF(group, part), next) && CODEWORD(CODE_OF(group, part), next) >> 4 < (uint32_t) ALPHABET(part, cached)))
)
{
	(void) find_entry(all + places[part], ROOM_OF(part, cached), next);
	if (tables_lost)
		return;
	part_known(all, cached, plain, constant, group, part);
	if (plain && IS_COLOR(part)) {
		same_constant(constant, group, part, next);
		return;
	}
	same_codeword(CODE_OF(group, part), ALPHABET(part, cached), next, next);
	entry_known(all + places[part], ROOM_OF(part, cached), CODE_OF(group, part), next);
}

/* These parts of a color have no codewords. Each one has a single value, which is in `constant`. */
/* Proof: closed-tables */
static void
check_constants(const uint16_t *tables, int cached, int plain, uint32_t constant, uint32_t group, uint32_t next)
PROMISE(
	needs(cached >= 0 && cached <= 1 << MOST_CACHE_BITS && object(tables, 2 * (CODES_ROOM + cached)) && group <= 1 << 16)
	needs(plain && TABLES_OF(tables, cached, plain, constant, group))
	writes()
	gives(tables_lost || (CODEWORD(CODE_OF(group, RED), next) == CONSTANT_ENTRY(constant, RED) && CODEWORD(CODE_OF(group, BLUE), next) == CONSTANT_ENTRY(constant, BLUE) && \
		CODEWORD(CODE_OF(group, ALPHA), next) == CONSTANT_ENTRY(constant, ALPHA) && (constant & 0xff00) == 0))
)
{
	check_symbol(tables, cached, plain, constant, group, RED, next);
	check_symbol(tables, cached, plain, constant, group, BLUE, next);
	check_symbol(tables, cached, plain, constant, group, ALPHA, next);
}
#endif

/* Read a symbol for this part with the tables of a group, which have `cached` symbols for the cache. If the group is `plain`, some parts have no
 * tables. */
/* Proof: closed-tables */
INLINE uint32_t
read_symbol_of(Vp8lBits *b, const uint16_t *tables, int part, int cached only_proof(, int plain, uint32_t constant, uint32_t group))
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b))
	needs(cached >= 0 && cached <= 1 << MOST_CACHE_BITS && object(tables, 2 * (CODES_ROOM + cached)) && group <= 1 << 16)
	needs(part >= GREEN && part <= DISTANCE && !(plain && IS_COLOR(part)) && TABLES_OF(tables, cached, plain, constant, group))
	writes(b->at)
	gives(returned <= 1 << 12 && b->at - before(b->at) <= 15)
	gives(tables_lost || (returned < (uint32_t) ALPHABET(part, cached) && TAKES(b, group, part, before(b->at), returned, b->at)))
)
{
#ifdef CBMC
	const uint32_t at = b->at, next = next_bits(b);
	check_symbol(tables, cached, plain, constant, group, part, next);
#endif
	const uint32_t symbol = read_symbol(b, tables + places[part], part == GREEN ? GREEN_ROOM + cached : rooms[part]);
#ifdef CBMC
	const uint32_t right = CODEWORD(CODE_OF(group, part), next);
	__CPROVER_assert(tables_lost || (symbol == right >> 4 && b->at == at + (right & 15)), "this is the codeword that the next bits begin with, and the next one begins behind it");
#endif
	return symbol;
}

#define READ(part) read_symbol_of(b, tables, part, cached_colors(p) only_proof(, NO_TABLES(p), p->constant, group))
#ifdef CBMC
/* The program takes the codeword for a part of a color that isn't the last one. */
/* Proof: separate */
static void
follow_part(const Vp8lBits *b, const Vp8lPicture *p, uint32_t group, uint32_t at, int part, uint32_t symbol, uint32_t to)
PROMISE(
	needs(STEPS_NEED(b, p) && part >= GREEN && part <= BLUE && symbol < LITERALS)
	needs(!FOLLOWS || (STEPS_AT(p, at, p->done) && steps.part == part && CACHE_FOLLOWED(p) && TAKES(b, group, part, at, symbol, to)))
	writes(STEPS_CHANGE)
	gives((!before(steps.wrong) || steps.wrong) && (!FOLLOWS || (STEPS_AT(p, to, p->done) && steps.part == part + 1 && CACHE_FOLLOWED(p))))
	gives(!FOLLOWS || steps.color == (part == GREEN ? symbol << 8 : before(steps.color) | symbol << (part == RED ? 16 : 0)))
)
{
	follow_codeword(b, at, part, group);
}

/* And the last one. Then the pixel is complete. */
/* Proof: separate */
static void
follow_last_part(const Vp8lBits *b, const Vp8lPicture *p, uint32_t group, uint32_t at, uint32_t color)
PROMISE(
	needs(STEPS_NEED(b, p))
	needs(!FOLLOWS || (STEPS_AT(p, at, p->done) && steps.part == ALPHA && CACHE_FOLLOWED(p) && steps.color == (color & 0xffffff) && TAKES(b, group, ALPHA, at, color >> 24, b->at)))
	writes(STEPS_CHANGE)
	gives(!before(steps.wrong) || steps.wrong)
	gives(NEXT_FOLLOWED(b, p, color))
)
{
	follow_codeword(b, at, ALPHA, group);
}

/* What is true for any place in the cache is true for this one. */
/* Proof: choose */
static void
cached_known(const Vp8lPicture *p, uint32_t place)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && p->cache_bits >= 1 && p->cache_bits <= MOST_CACHE_BITS && object(p->cache, 4 * CACHE_ENTRIES))
	needs(place < (uint32_t) CACHED_COLORS(p) && choose(any_place, place) && CACHE_FOLLOWED(p))
	writes()
	gives(p->cache[place] == steps_cache[STEP_CACHED + place])
)
{
	(void) p, (void) place;
}

/* The program takes the codeword for a color in the cache. */
/* Proof: separate */
static void
follow_cached(const Vp8lBits *b, const Vp8lPicture *p, uint32_t group, uint32_t begin, uint32_t place)
PROMISE(
	needs(STEPS_NEED(b, p) && (!FOLLOWS || (STEPS_BEGIN(p, begin) && place < (uint32_t) CACHED_COLORS(p) && TAKES(b, group, GREEN, begin, STEP_CACHED + place, b->at))))
	writes(STEPS_CHANGE)
	gives(!FOLLOWS || place < (uint32_t) CACHED_COLORS(p))
	gives(!before(steps.wrong) || steps.wrong)
	gives(NEXT_FOLLOWED(b, p, p->cache[place & ((1 << MOST_CACHE_BITS) - 1)]))
)
{
	if (FOLLOWS)
		cached_known(p, place);
	follow_codeword(b, begin, GREEN, group);
}

/* The program takes the codeword for the length of a copy, whose other bits begin at `more` and end at `next`. */
/* Proof: z3; separate */
static void
follow_length(const Vp8lBits *b, const Vp8lPicture *p, uint32_t group, uint32_t begin, uint32_t length, uint32_t more, uint32_t next, uint32_t count)
PROMISE(
	needs(STEPS_NEED(b, p) && length < LENGTHS && count == NUMBER_WITH(b, length, more) && next == more + EXTRA_BITS_OF(length))
	needs(!FOLLOWS || (STEPS_AT(p, begin, p->done) && steps.part == STEP_GREEN && CACHE_FOLLOWED(p) && TAKES(b, group, GREEN, begin, LITERALS + length, more)))
	writes(STEPS_CHANGE)
	gives((!before(steps.wrong) || steps.wrong) && count >= 1 && count <= LONGEST_COPY)
	gives(!FOLLOWS || (STEPS_AT(p, next, p->done) && steps.part == STEP_DISTANCE && steps.copied == 0 && steps.count == count && CACHE_FOLLOWED(p)))
)
{
	follow_codeword(b, begin, GREEN, group);
}

/* And the one for its distance, whose other bits begin at `last` */
/* Proof: z3; separate */
static void
follow_distance(const Vp8lBits *b, const Vp8lPicture *p, uint32_t group, uint32_t next, uint32_t prefix, uint32_t last, uint32_t number, uint32_t distance)
PROMISE(
	needs(STEPS_NEED(b, p) && prefix < DISTANCES && number == NUMBER_WITH(b, prefix, last) && distance == (uint32_t) DISTANCE_OF(number, p->w))
	needs(!FOLLOWS || (STEPS_AT(p, next, p->done) && steps.part == STEP_DISTANCE && CACHE_FOLLOWED(p) && TAKES(b, group, DISTANCE, next, prefix, last) && b->at == last + EXTRA_BITS_OF(prefix)))
	writes(STEPS_CHANGE)
	gives((!before(steps.wrong) || steps.wrong) && distance >= 1 && distance <= FARTHEST && steps.copied == before(steps.copied) && steps.count == before(steps.count))
	gives(!FOLLOWS || (STEPS_AT(p, b->at, p->done) && steps.part == STEP_COPY && steps.distance == distance && CACHE_FOLLOWED(p)))
)
{
	if (FOLLOWS)
		follow_codeword(b, next, DISTANCE, group);
}

/* The program begins with the first pixel of a picture, when the cache is still empty. A loop has UNWRITTEN there, or the color 0 where it belongs. */
/* Proof: separate */
static void
follow_picture(const Vp8lBits *b, const Vp8lPicture *p)
PROMISE(
	needs(STEPS_NEED(b, p) && p->done == 0 && IS_TOLD(p->style) && (!IN_CACHE(p) || (p->style == SIMPLE ? p->cache[any_place] == 0 : p->cache[1 + any_place] == UNWRITTEN || (any_place == 0 && p->cache[1] == 0))))
	needs(GREEN_SEED(p))
	needs(p->style == SIMPLE || (CACHED(p->style) == (p->cache_bits > 0) && p->at == 0 && p->symbols.fresh == 0 && p->symbols.cache_shift == 32 - p->cache_bits))
	writes(followed, STEPS_CHANGE)
	gives(followed && !steps.wrong && PICTURE_FOLLOWED(b, p))
)
{
	begin_following(b->at, p->w, p->all, p->cache_bits);
}
#endif

/* What these functions need: the tables of a group, and a green symbol that began at the bit `begin` */
#define SYMBOL_NEEDS(b, p, tables, symbol, group, begin) \
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)) && PICTURE_SIDES(p) && p->done < p->all && p->cache_bits >= 0 && p->cache_bits <= MOST_CACHE_BITS) \
	needs(p->cache_bits ? object(p->cache, 4 * CACHE_ENTRIES) : missing(p->cache)) \
	needs(object(tables, 2 * (CODES_ROOM + CACHED_COLORS(p))) && group <= 1 << 16 && symbol <= 1 << 12) \
	needs(TABLES_OF(tables, CACHED_COLORS(p), NO_TABLES(p), p->constant, group)) \
	needs(!followed || (!tables_lost && SYMBOL_FOLLOWS(b, p, symbol, group, begin)))

/* Read the next part of a color. In proofs, `color` has those in front of it, and the program takes the same codeword. */
/* Proof: closed-tables; separate */
INLINE uint32_t
read_color_part(Vp8lBits *b, const Vp8lPicture *p, const uint16_t *tables, int part only_proof(, uint32_t group, uint32_t color))
PROMISE(
	needs(STEPS_NEED(b, p) && object(tables, 2 * (CODES_ROOM + CACHED_COLORS(p))) && group <= 1 << 16 && IS_COLOR(part) && !NO_TABLES(p))
	needs(TABLES_OF(tables, CACHED_COLORS(p), NO_TABLES(p), p->constant, group) && (!followed || !tables_lost))
	needs(!FOLLOWS || (STEPS_AT(p, b->at, p->done) && steps.part == part && steps.color == color && color < 1 << 24 && CACHE_FOLLOWED(p)))
	writes(b->at, STEPS_CHANGE)
	gives((!before(steps.wrong) || steps.wrong) && (!followed || returned < LITERALS))
	gives(part == ALPHA || !FOLLOWS || (STEPS_AT(p, b->at, p->done) && steps.part == part + 1 && steps.color == (color | returned << (part == RED ? 16 : 0)) && CACHE_FOLLOWED(p)))
	gives(part != ALPHA || NEXT_FOLLOWED(b, p, color | returned << 24))
)
{
	only_proof(const uint32_t at = b->at; (void) next_bits(b);)
	const uint32_t symbol = READ(part);
#ifdef CBMC
	if (FOLLOWS && part != ALPHA)
		follow_part(b, p, group, at, part, symbol, b->at);
	else if (FOLLOWS)
		follow_last_part(b, p, group, at, color | symbol << 24);
#endif
	return symbol;
}

/* Read the other parts of the color that this green symbol begins. */
/* Proof: closed-tables; separate */
INLINE uint32_t
read_other_parts(Vp8lBits *b, const Vp8lPicture *p, const uint16_t *tables, uint32_t symbol only_proof(, uint32_t group, uint32_t begin))
PROMISE(
	SYMBOL_NEEDS(b, p, tables, symbol, group, begin)
	needs(symbol < LITERALS)
	writes(b->at, STEPS_CHANGE)
	gives(!before(steps.wrong) || steps.wrong)
	gives(NEXT_FOLLOWED(b, p, returned))
)
{
	uint32_t color = symbol << 8;
#ifdef CBMC
	(void) next_bits(b);
	if (FOLLOWS)
		follow_part(b, p, group, begin, GREEN, symbol, b->at);
#endif
	if (!p->groups.tiles && p->plain) {
#ifdef CBMC
		check_constants(tables, cached_colors(p), NO_TABLES(p), p->constant, group, next_bits(b));
		if (FOLLOWS) {
			follow_part(b, p, group, b->at, RED, p->constant >> 16 & 255, b->at);
			follow_part(b, p, group, b->at, BLUE, p->constant & 255, b->at);
			follow_last_part(b, p, group, b->at, color | p->constant);
		}
#endif
		color |= p->constant;
	}
	else {
		color |= read_color_part(b, p, tables, RED only_proof(, group, color)) << 16;
		color |= read_color_part(b, p, tables, BLUE only_proof(, group, color));
		color |= read_color_part(b, p, tables, ALPHA only_proof(, group, color)) << 24;
	}
	return color;
}

/* Read how many pixels the copy has that this green symbol begins, and how many pixels before them it comes from. */
/* Proof: closed-tables; separate */
INLINE uint32_t
read_copy_numbers(Vp8lBits *b, const Vp8lPicture *p, const uint16_t *tables, uint32_t symbol, uint32_t *distance only_proof(, uint32_t group, uint32_t begin))
PROMISE(
	SYMBOL_NEEDS(b, p, tables, symbol, group, begin)
	needs(symbol >= LITERALS && symbol < LITERALS + LENGTHS && object(distance, sizeof(uint32_t)))
	writes(b->at, *distance, STEPS_CHANGE)
	gives(*distance >= 1)
	gives(!before(steps.wrong) || steps.wrong)
	gives(!FOLLOWS || (STEPS_AT(p, b->at, p->done) && steps.part == STEP_COPY && steps.copied == 0 && steps.count == returned && steps.distance == *distance && CACHE_FOLLOWED(p)))
	gives(!FOLLOWS || (*distance <= FARTHEST && returned >= 1 && returned <= LONGEST_COPY))
)
{
	only_proof(const uint32_t more = b->at;)
	const uint32_t count = read_prefixed(b, symbol - LITERALS);
	only_proof(const uint32_t next = b->at;)
	const uint32_t prefix = READ(DISTANCE);
	only_proof(const uint32_t last = b->at;)
	const uint32_t number = read_prefixed(b, prefix);
	*distance = real_distance(number, p->w);
#ifdef CBMC
	if (FOLLOWS) {
		follow_length(b, p, group, begin, symbol - LITERALS, more, next, count);
		follow_distance(b, p, group, next, prefix, last, number, *distance);
	}
#endif
	return count;
}

/* These pixels are complete. In proofs, a copy came from `distance` pixels before, and `copied` is 0 for a single pixel. */
/* Proof: closed-tables; separate */
INLINE void
complete_pixels(Vp8lPicture *p, uint32_t count only_proof(, const Vp8lBits *b, int copied, uint32_t distance))
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && object(p, sizeof(Vp8lPicture)) && p->style == SIMPLE && !p->narrow && PLACES_RIGHT(p) && PROGRESS_RIGHT(p) && p->all <= 1 << 30 && p->room <= 1 << 26)
	needs(p->cache_bits >= 0 && p->cache_bits <= MOST_CACHE_BITS && object(p->pixels, 4 * p->room + BYTES_BEHIND) && (p->cache_bits ? object(p->cache, 4 * CACHE_ENTRIES) : missing(p->cache)))
	needs(count >= 1 && count <= p->all - p->done && count <= p->room - p->at && (copied || count == 1))
	needs(OLD_STAYS(SIMPLE, p->pixels, GONE(p), LAP_NOW(p), 4 * p->at, 4 * (p->at + count)))
	needs(copied || NEXT_FOLLOWED(b, p, ((const uint32_t *) p->pixels)[p->at]))
	needs(!copied || !FOLLOWS || (STEPS_AT(p, b->at, p->done) && steps.part == STEP_COPY && steps.copied == 0 && steps.count == count && steps.distance == distance && CACHE_FOLLOWED(p)))
	needs(!copied || !FOLLOWS || (distance >= 1 && distance <= FARTHEST && distance <= p->done && count <= LONGEST_COPY))
	needs(!copied || !FOLLOWS || COPIES_OLD(SIMPLE, p->pixels, GONE(p), LAP_NOW(p), 4 * p->at, 4 * p->at, 4 * count, 4 * distance))
	needs(!copied || !FOLLOWS || p->at < distance || !IS_COPIED(4 * p->at, 4 * (p->at - distance), 4 * count) || p->pixels[any_pixel] == p->pixels[any_source])
	needs(!FOLLOWS || OLD_FOLLOWED(p->done))
	writes(p->at, p->done PIXEL_NOTE ALSO(green_says) ALSO(recent_says); p->cache != NULL: whole(p->cache))
	gives(p->at == before(p->at) + count && p->done == before(p->done) + count && followed == before(followed) && PROGRESS_RIGHT(p) && PIXELS_STAY(p))
	gives(any_old < 0 || (uint32_t) any_old >= before(p->done) || its_color == before(its_color))
	gives(FOLLOWED(b, p))
)
{
#ifdef CBMC
	/* From here on, they are old ones. */
	if (any_old >= 0 && (uint32_t) any_old >= p->done && (uint32_t) any_old < p->done + count)
		its_color = ((const uint32_t *) p->pixels)[(uint32_t) any_old - GONE(p)];
#endif
	p->at += count;
	p->done += count;
	if (p->cache)
		remember_pixels(p, p->at - count, count only_proof(, b, copied));
#ifdef CBMC
	else if (copied)
		follow_pixels(b, p, count);
#endif
}

/* Read what belongs to this green symbol, and put its pixels behind the others. Returns how many there are, or 0 if the data is
 * damaged. */
/* Proof: closed-tables; separate */
INLINE uint32_t
place_pixels(Vp8lBits *b, Vp8lPicture *p, const uint16_t *tables, uint32_t symbol only_proof(, uint32_t group, uint32_t begin))
PROMISE(
	SYMBOL_NEEDS(b, p, tables, symbol, group, begin)
	needs(p->style == SIMPLE && !p->narrow && PLACES_RIGHT(p) && PROGRESS_RIGHT(p) && object(p->pixels, 4 * p->room + BYTES_BEHIND) && PIXELS_STAY(p))
	writes(b->at, p->at, p->done, whole(p->pixels) PIXEL_NOTE ALSO(green_says) ALSO(recent_says); p->cache != NULL: whole(p->cache))
	gives(followed == before(followed) && (!returned || FOLLOWED(b, p)))
	gives(p->at == before(p->at) + returned && p->done == before(p->done) + returned && PROGRESS_RIGHT(p) && returned <= p->all)
	gives(!returned || (PIXELS_STAY(p) && (any_old < 0 || (uint32_t) any_old >= before(p->done) || its_color == before(its_color))))
)
{
	uint32_t *const pixels = (uint32_t *) p->pixels, *const to = pixels + p->at;
	const uint32_t at = p->at, left = p->all - p->done, room = p->room - at;
	uint32_t count = 1;
	only_proof(uint32_t source = p->room, from_before = 0; (void) next_bits(b);)
	if (!room)
		return 0;
	if (symbol < LITERALS) {
		const uint32_t color = read_other_parts(b, p, tables, symbol only_proof(, group, begin));
		*to = color;
		only_proof(__CPROVER_assert(*to == color, "the pixel has the color of its codewords");)
	}
	else if (symbol < LITERALS + LENGTHS) {
		uint32_t distance;
		count = read_copy_numbers(b, p, tables, symbol, &distance only_proof(, group, begin));
		/* A part of the source can still be behind the last lap. */
		const uint32_t from = at < distance ? at + (p->lap - distance) : at - distance;
		if (distance > p->done || !count || count > left || count > room || from > p->room - count)
			return 0;
#ifdef CBMC
		source = from;
		from_before = distance;
		const uint8_t its_source = any_source >= 0 && (uint32_t) any_source < 4 * p->room ? p->pixels[any_source] : 0;
#endif
		copy_pixels(pixels, at, from, count only_proof(, p, distance));
		only_proof(__CPROVER_assert(!IS_COPIED(4 * at, 4 * source, 4 * count) || p->pixels[any_pixel] == (source < at ? p->pixels[any_source] : its_source), "each pixel of the copy has the color of its source");)
	}
	else {
		only_proof(follow_cached(b, p, group, begin, symbol - LITERALS - LENGTHS);)
		if (p->cache)
			*to = p->cache[(symbol - LITERALS - LENGTHS) & ((1 << MOST_CACHE_BITS) - 1)];
	}
	complete_pixels(p, count only_proof(, b, source != p->room, from_before));
	return count;
}
#undef READ

/* Read the next symbol, which begins with the pixel at x and y. Returns how many pixels it has, or 0 if the data is damaged. */
/* Proof: closed-tables; separate */
INLINE uint32_t
read_simple_next(Vp8lBits *b, Vp8lPicture *p, uint32_t x, uint32_t y)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)) && p->style == SIMPLE)
	PICTURE_RIGHT(needs, p, 1)
	COLORS_RIGHT(needs, p, 1)
	needs(p->done < p->all && x < (uint32_t) p->w && y <= (uint32_t) p->h && PRODUCT(y, p->w) + x == p->done && FOLLOWED(b, p))
	writes(b->at, p->at, p->done, whole(p->pixels), p->groups.next, whole(p->groups.tables), whole(p->groups.slot), whole(p->groups.group) TABLE_NOTES PIXEL_NOTE ALSO(green_says) ALSO(recent_says); p->cache != NULL: whole(p->cache))
	gives(TABLE_STAYS(p) && returned <= p->all && p->done == before(p->done) + returned && p->at == before(p->at) + returned)
	gives(!returned || (PIXELS_STAY(p) && COLOR_SAME(p) && SINGLE_RIGHT(p) && PROGRESS_RIGHT(p) && NEXT_RIGHT(p) && FOLLOWED(b, p)))
	gives((!before(followed) || followed || tables_lost) && (!before(tables_lost) || tables_lost) && (p->groups.tiles || tables_lost == before(tables_lost)))
)
{
	const Groups *const g = &p->groups;
	if (too_far(b))
		return 0;
#ifdef CBMC
	if (g->tiles)
		inside(y >> g->shift, 1, LINES_OF_TILES(p), g->across);
#endif
	const uint32_t offset = g->tiles ? find_group(b, p, group_of(g, x, y), y >> g->shift) : line_start(0, g->slots, g->slot_size);
#ifdef CBMC
	(void) product(0, g->slot_size);
	check_tile(p, offset, x, y);
	const int slot = g->tiles ? found_slot : 0;
	const uint32_t tile_group = group_of(g, x, y), its = GROUP_NUMBER(*g, tile_group);
#endif
	const uint16_t *const found = (const uint16_t *) (g->tables + offset + g->loop_size);
#ifdef CBMC
	group_known(p, slot, found, its);
#endif
#ifdef CBMC
	const uint32_t begin = b->at;
	(void) next_bits(b);
	if (tables_lost)
		stop_following();
#endif
	const uint32_t symbol = read_symbol_of(b, found, GREEN, cached_colors(p) only_proof(, NO_TABLES(p), p->constant, its));
	return place_pixels(b, p, found, symbol only_proof(, its, begin));
}

/* Read symbols until there are so many pixels. A copy can add more. This knows all
 * pictures, but it isn't fast. */
/* Proof: closed-tables; separate */
static int
read_simple(Vp8lBits *b, Vp8lPicture *p, uint32_t until)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)) && p->style == SIMPLE)
	PICTURE_RIGHT(needs, p, 1)
	COLORS_RIGHT(needs, p, 1)
	needs(until <= p->all && FOLLOWED(b, p))
	writes(b->at, p->at, p->done, whole(p->pixels), p->groups.next, whole(p->groups.tables), whole(p->groups.slot), whole(p->groups.group) TABLE_NOTES PIXEL_NOTE ALSO(green_says) ALSO(recent_says); p->cache != NULL: whole(p->cache))
	gives(TABLE_STAYS(p) && (!returned || (PIXELS_STAY(p) && COLOR_SAME(p) && SINGLE_RIGHT(p))))
	gives(!returned || (PROGRESS_RIGHT(p) && NEXT_RIGHT(p) && p->done >= until && p->done - p->at == before(p->done) - before(p->at) && FOLLOWED(b, p)))
	gives((!before(followed) || followed || tables_lost) && (!before(tables_lost) || tables_lost) && (p->groups.tiles || tables_lost == before(tables_lost)))
)
{
	const uint32_t w = p->w;
	uint32_t y = whole_lines(p->done, w);
#ifdef CBMC
	(void) product(0, w);
	rows_inside(y, p->done, 0, w, p->h);
#endif
	uint32_t x = p->done - product(y, w);
	while (p->done < until)
	LOOP(
		writes(x, y, b->at, p->at, p->done, whole(p->pixels), p->groups.next, whole(p->groups.tables), whole(p->groups.slot), whole(p->groups.group) TABLE_NOTES PIXEL_NOTE ALSO(green_says) ALSO(recent_says); p->cache != NULL: whole(p->cache))
		keeps(x < w && y <= (uint32_t) p->h && PRODUCT(y, w) + x == p->done)
		keeps(TABLE_STAYS(p) && SINGLE_RIGHT(p) && PIXELS_STAY(p) && (any_old < 0 || (uint32_t) any_old >= entered(p->done) || its_color == entered(its_color)))
		keeps(PROGRESS_RIGHT(p) && NEXT_RIGHT(p) && p->done >= entered(p->done) && p->done - p->at == entered(p->done) - entered(p->at))
		keeps(FOLLOWED(b, p) && (!entered(followed) || followed || tables_lost) && (!entered(tables_lost) || tables_lost) && (p->groups.tiles || tables_lost == entered(tables_lost)))
		lessens(p->all - p->done)
	)
	{
		const uint32_t count = read_simple_next(b, p, x, y);
		if (!count)
			return 0;
		x += count;
		if (x >= w) {
			const uint32_t rows = whole_lines(x, w);
#ifdef CBMC
			rows_inside(rows, x, y, w, p->h);
#endif
			y += rows;
			x -= product(rows, w);
		}
	}
	return 1;
}

/* ---- Loops ---- */

/* Prepare the loop that reads the picture. Returns 0 if there is not enough memory. */
/* Proof: separate; cases OPAQUE:1 */
static int
start_loop(Vp8lPicture *p)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && p->cache_bits >= 0 && p->cache_bits <= MOST_CACHE_BITS && p->w >= 1 && p->w <= VP8L_MOST_SIDE)
	needs(p->style != SIMPLE && SLOTS_RIGHT(p) && TABLES_FIT(p) && p->groups.across >= 1 && p->groups.across <= 1 << 12)
	TABLES_THERE(needs, p, 1)
	needs(p->groups.tiles || !SLOT_IS_ANY(p) || SLOT_HAS(0, 0))
	needs(p->cache_bits ? object(p->cache, 4 * CACHE_ENTRIES) : missing(p->cache))
	writes(bytes(&p->symbols, sizeof(Symbols)), pointer(p->segments), p->line, heap TABLE_NOTES TILE_NOTES CACHE_CHANGES ALSO(green_says) ALSO(recent_says); p->cache != NULL: whole(p->cache))
	gives(returned ? object(p->segments, sizeof(Segment) * p->groups.across) : missing(p->segments) && heap_can_fail)
	gives(!returned || LOOP_NUMBERS(p))
	/* Nobody has written to the cache. The color 0 belongs to the first place, unless no pixel can have it. */
	gives(!returned || !p->cache || !IN_CACHE(p) || p->cache[1 + any_place] == (any_place == 0 && !p->never_zero && !(HAS_GREEN(p) && p->constant) ? 0 : UNWRITTEN))
	gives(!returned || p->symbols.fresh == 0)
	gives(!returned || (p->line == -1 && SEGMENTS_RIGHT(p) && NUMBER_RIGHT(p)))
	gives(TABLE_STAYS(p) && its_group == before(its_group) && its_byte == before(its_byte) && tables_lost == before(tables_lost))
)
{
	Symbols *const s = &p->symbols;
	if (!(p->segments = malloc(sizeof(*p->segments) * p->groups.across)))
		return 0;
	uint32_t *const cache = p->cache;
	const int count = cached_colors(p);
	if (cache) {
		for (int i = 1; i <= count; i++)
		LOOP(
			writes(i, whole(cache))
			keeps(i >= 1 && i <= count + 1 && (any_place < 0 || any_place >= i - 1 || cache[1 + any_place] == UNWRITTEN))
			lessens(count + 1 - i)
		)
			cache[i] = UNWRITTEN;
		if ((!has_green(p) || !p->constant) && !p->never_zero)
			cache[1] = 0;
	}
	const Groups *const g = &p->groups;
	s->at = s->limit = s->out = s->stop = s->end = s->lap = s->fresh = 0;
	s->last_group = line_start(g->slots - 1, g->slots, g->slot_size);
	s->count = 1;
	s->next = 0;
	s->green_room = GREEN_ROOM + count;
	s->constant = p->constant;
	s->cache_shift = 32 - p->cache_bits;
	(void) product(0, g->slot_size);
	p->segments[0] = (Segment) { 0 };
	p->line = -1;
#ifdef CBMC
	(void) product(1, g->slot_size);
	adds_up(g->slots - 1, 1, g->slots, g->slot_size);
	s->w = p->w;
	s->shift = TILE_SHIFT(p);
	tile_tables[0] = tile_groups[0] = segment_groups[0] = segment_begins[0] = 0;
	segment_begins[1] = PIXEL_SIZE(p->style) * p->w;
	tiled = (__typeof__(tiled)) { .w = p->w, .each = PIXEL_SIZE(p->style), .shift = s->shift, .columns = p->w, .count = 1, .single = 1, .last_group = s->last_group };
#endif
	return 1;
}

/* This slot has the group with this number, and is kept for this line. */
#define SLOT_IN_LINE(k, i) (!SLOT_IS_ANY(p) || tables_lost || any_slot != (k) || (its_group == GROUP_NUMBER(p->groups, i) && p->groups.slot[any_slot].line == (int) line))
/* Two functions change the segments of a line. Everybody else only passes on what is true about them. This one puts an empty
 * segment behind the others. */
INLINE void
begin_segment(Segment *segments, int count, uint32_t group only_proof(, uint32_t room))
PROMISE(
	needs(ROW_NUMBERS && count == tiled.count && (uint32_t) count < room && room <= 1 << 12 && object(segments, sizeof(Segment) * room) && SEGMENTS_SAY(segments))
	writes(whole(segments) ALSO(segments_say))
	gives(SEGMENTS_SAY(segments) && segments[count].length == 0 && segments[count].group == group)
)
{
	segments[count] = (Segment) { 0, group };
}

#ifdef CBMC
/* There is no segment yet. */
static void
no_segments(Segment *segments, uint32_t w, uint32_t each, int shift, uint32_t last_group, uint32_t room)
PROMISE(
	needs(w >= 1 && w <= 1 << 14 && (each == 1 || each == 4) && shift >= 2 && shift <= 14 && (w - 1) >> shift < 1 << 12 && room >= 1 && room <= 1 << 12)
	needs(object(segments, sizeof(Segment) * room))
	writes(whole(segment_begins), tiled ALSO(segments_say))
	gives(ROW_NUMBERS && tiled.w == w && tiled.each == each && tiled.shift == shift && tiled.last_group == last_group && !tiled.single && !tiled.count && !tiled.columns)
	gives(SEGMENTS_SAY(segments))
)
{
	(void) segments, (void) room;
	tiled = (__typeof__(tiled)) { .w = w, .each = each, .shift = shift, .last_group = last_group };
	segment_begins[0] = 0;
}
#endif

/* The last segment also gets the next tile, which has so many bytes of the row, and the same group. */
INLINE void
widen_segment(Segment *segments, int last, uint32_t length only_proof(, uint32_t tile, uint32_t group, uint32_t room))
PROMISE(
	needs(ROW_NUMBERS && !tiled.single && last >= 0 && (uint32_t) last < room && room <= 1 << 12 && object(segments, sizeof(Segment) * room) && SEGMENTS_SAY(segments))
	needs(last == tiled.count ? segments[last].length == 0 && segments[last].group <= tiled.last_group : last == tiled.count - 1 && segment_groups[last] == group)
	needs(tile < 1 << 12 && tiled.columns == tile << tiled.shift && tiled.columns < tiled.w)
	needs(length == tiled.each * ((tiled.w - tiled.columns < 1u << tiled.shift ? tiled.w : tiled.columns + (1 << tiled.shift)) - tiled.columns))
	writes(whole(segments), whole(tile_tables), whole(tile_groups), whole(segment_groups), whole(segment_begins), tiled.columns, tiled.count ALSO(segments_say))
	gives(SEGMENTS_SAY(segments) && tiled.count == last + 1 && tiled.columns == before(tiled.columns) + length / tiled.each)
	gives(segments[last].group == before(segments[last].group) && tile_tables[tile] == segments[last].group && tile_groups[tile] == group && segment_groups[last] == group)
	gives(any_tile < 0 || any_tile >= 1 << 12 || (uint32_t) any_tile == tile || (tile_tables[any_tile] == before(tile_tables[any_tile & 4095]) && tile_groups[any_tile] == before(tile_groups[any_tile & 4095])))
)
{
	segments[last].length += length;
#ifdef CBMC
	tile_tables[tile] = segments[last].group;
	tile_groups[tile] = segment_groups[last] = group;
	tiled.count = last + 1;
	tiled.columns += length / tiled.each;
	segment_begins[last + 1] = tiled.each * tiled.columns;
#endif
}

/* In promises: `tiled` is about this picture. */
#define LINE_OF_PICTURE(p) (tiled.w == (uint32_t) (p)->w && tiled.each == PIXEL_SIZE((p)->style) && tiled.shift == (p)->groups.shift && !tiled.single && \
	tiled.last_group == PRODUCT((p)->groups.slots, (p)->groups.slot_size) - (p)->groups.slot_size)
/* So many segments have the first i tiles of this line. Each tile leads to the tables of its group, and none of these went to another group meanwhile. */
#define TILES_DONE(p, line, i, n) (NEXT_RIGHT(p) && TABLE_STAYS(p) && ROW_NUMBERS && LINE_OF_PICTURE(p) && \
	tiled.columns == ((i) < (p)->groups.across ? (i) << (p)->groups.shift : (uint32_t) (p)->w) && tiled.count == (n) && SEGMENTS_SAY((p)->segments) && \
	(any_tile < 0 || (uint32_t) any_tile >= (i) || (TILE_AT(p, its_slot) && tile_groups[any_tile] == (uint32_t) its_number && its_number == TILE_GROUP((p)->groups, line) && SLOT_IN_LINE(its_slot, its_number))) && \
	(!(i) || (SEGMENT_AT(p, (n) - 1, found_slot) && segment_groups[((n) - 1) & 4095] == (uint32_t) GROUP_NUMBER((p)->groups, (p)->groups.index[FIRST_TILE((p)->groups, line) + (i) - 1]) && SLOT_IN_LINE(found_slot, (p)->groups.index[FIRST_TILE((p)->groups, line) + (i) - 1]))))
/* Put the next tile of a line into the segments, of which there are `count`. Returns how many there are then. */
/* Proof: closed-tables; separate */
INLINE int
add_tile(Vp8lBits *b, Vp8lPicture *p, const uint16_t *tiles, Segment *segments, uint32_t i, uint32_t line, int count, uint32_t w, uint32_t each)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)) && PICTURE_SIDES(p) && p->groups.tiles >= 1)
	TABLES_RIGHT(needs, p, 1)
	COLORS_RIGHT(needs, p, 1)
	needs(object(p->groups.index, sizeof(uint16_t) * p->groups.tiles) && object(p->segments, sizeof(Segment) * p->groups.across))
	needs(FIRST_TILE(p->groups, line) <= p->groups.tiles - p->groups.across && points(tiles, p->groups.index + FIRST_TILE(p->groups, line)))
	needs(points(segments, p->segments) && w == (uint32_t) p->w && each == PIXEL_SIZE(p->style))
	needs(p->style >= WHOLE_COLORS && i < p->groups.across && count >= (i > 0) && (uint32_t) count <= i && TILES_DONE(p, line, i, count))
	writes(whole(p->segments), GROUP_CHANGES(b, p) TILE_NOTES)
	gives(b->at == before(b->at) && (!before(tables_lost) || tables_lost) && returned >= 1 && (uint32_t) returned <= i + 1)
	gives(TILES_DONE(p, line, i + 1, returned))
)
{
	const Groups *const g = &p->groups;
	const uint32_t start = i << g->shift, end = start + (1 << g->shift) < w ? start + (1 << g->shift) : w;
	if (!i || tiles[i] != tiles[i - 1])
		begin_segment(segments, count++, find_group(b, p, tiles[i], line) only_proof(, g->across));
	widen_segment(segments, count - 1, each * (end - start) only_proof(, i, GROUP_NUMBER(*g, tiles[i]), g->across));
#ifdef CBMC
	if (i == (uint32_t) any_tile) {
		its_slot = found_slot;
		its_number = GROUP_NUMBER(*g, tiles[i]);
	}
#endif
	return count;
}

/* Find the segments of a line of tiles. All of its rows have the same ones. Returns how
 * many. */
/* Proof: closed-tables; separate */
static int
find_segments(Vp8lBits *b, Vp8lPicture *p, uint32_t line)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)) && PICTURE_SIDES(p) && p->groups.tiles >= 1)
	TABLES_RIGHT(needs, p, 1)
	COLORS_RIGHT(needs, p, 1)
	needs(object(p->groups.index, sizeof(uint16_t) * p->groups.tiles))
	needs(object(p->segments, sizeof(Segment) * p->groups.across))
	needs(line < LINES_OF_TILES(p) && p->style >= WHOLE_COLORS)
	writes(whole(p->segments), GROUP_CHANGES(b, p) TILE_NOTES)
	gives(returned >= 1 && returned <= (int) p->groups.across && b->at == before(b->at) && (!before(tables_lost) || tables_lost))
	gives(TILES_DONE(p, line, p->groups.across, returned))
)
{
	const Groups *const g = &p->groups;
	const uint32_t first = product(line, g->across), across = g->across, w = p->w;
#ifdef CBMC
	inside(line, 1, LINES_OF_TILES(p), across);
	no_segments(p->segments, p->w, PIXEL_SIZE(p->style), g->shift, PRODUCT(g->slots, g->slot_size) - g->slot_size, across);
#endif
	const uint16_t *const tiles = g->index + (first <= g->tiles - across ? first : 0);
	const uint32_t each = has_green(p) ? 1 : 4;
	Segment *const segments = p->segments;
	int count = 0;
	for (uint32_t i = 0; i < across; i++)
	LOOP(
		writes(i, count, whole(segments), GROUP_CHANGES(b, p) TILE_NOTES)
		keeps(i <= across && count >= (i > 0) && (uint32_t) count <= i && b->at == entered(b->at) && (!entered(tables_lost) || tables_lost))
		keeps(TILES_DONE(p, line, i, count))
		lessens(across - i)
	)
		count = add_tile(b, p, tiles, segments, i, line, count, w, each);
	return count;
}

/* Find the segment that has the pixel x. */
/* Proof: closed-tables; separate */
INLINE void
find_column(Symbols *s, const Segment *segments, uint32_t x, uint32_t each only_proof(, uint32_t y, Style style))
PROMISE(
	needs(object(s, sizeof(Symbols)) && s->count >= 1 && s->count <= 1 << 12 && object(segments, sizeof(Segment) * s->count) && style >= WHOLE_COLORS && style <= GREEN_AND_CACHE)
	needs(SEGMENTS_KNOWN(s, segments, style) && x < s->w && each == PIXEL_SIZE(style) && each * x <= s->out && s->out <= 1 << 28)
	writes(s->next, s->stop, s->row, s->y)
	/* This is where the row begins and where the segment of the pixel ends. */
	gives(s->y == y && s->row == s->out - each * x && s->next >= 0 && s->next < s->count)
	gives(HAS_COLUMN(s->next, x) && (s->count == 1 || s->stop == s->row + SEGMENT_END(s->next)))
)
{
	uint32_t stop = s->out - each * x + segments[0].length;
	int next = 0;
#ifdef CBMC
	s->row = s->out - each * x;
	s->y = y;
	segment_known(segments, 0);
#endif
	while (stop <= s->out && next < s->count - 1)
	LOOP(
		writes(stop, next)
		keeps(next >= 0 && next < s->count && SEGMENT_BEGIN(next) <= each * x && SEGMENT_BEGIN(next) < SEGMENT_END(next))
		keeps(tiled.single || stop == s->row + SEGMENT_END(next))
		keeps(next < s->count - 1 || SEGMENT_END(next) == each * tiled.w)
		lessens(s->count - next)
	)
	{
#ifdef CBMC
		segment_known(segments, next + 1);
#endif
		stop += segments[++next].length;
	}
	s->stop = stop;
	s->next = next;
}

/* Find the segments for a row, and the one that has the pixel x. */
/* Proof: closed-tables; separate */
static void
enter_row(Vp8lBits *b, Vp8lPicture *p, uint32_t x, uint32_t y)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)) && PICTURE_SIDES(p) && p->groups.tiles >= 1)
	TABLES_RIGHT(needs, p, 1)
	COLORS_RIGHT(needs, p, 1)
	needs(object(p->groups.index, sizeof(uint16_t) * p->groups.tiles))
	needs(object(p->segments, sizeof(Segment) * p->groups.across) && p->symbols.count >= 1 && p->symbols.count <= (int) p->groups.across)
	needs(y < (uint32_t) p->h && x < (uint32_t) p->w && p->style >= WHOLE_COLORS && PIXEL_SIZE(p->style) * x <= p->symbols.out && p->symbols.out <= 1 << 28)
	needs(p->symbols.last_group == PRODUCT(p->groups.slots, p->groups.slot_size) - p->groups.slot_size)
	needs(SEGMENTS_RIGHT(p) && NUMBER_RIGHT(p))
	writes(p->line, p->symbols.count, p->symbols.next, p->symbols.stop, p->symbols.row, p->symbols.y, whole(p->segments), GROUP_CHANGES(b, p) TILE_NOTES)
	gives(p->symbols.y == y && p->symbols.row == p->symbols.out - PIXEL_SIZE(p->style) * x)
	gives(HAS_COLUMN(p->symbols.next, x) && (p->symbols.count == 1 || p->symbols.stop == p->symbols.row + SEGMENT_END(p->symbols.next)))
	gives(b->at == before(b->at) && NEXT_RIGHT(p) && (!before(tables_lost) || tables_lost))
	gives(p->symbols.count >= 1 && p->symbols.count <= (int) p->groups.across && p->symbols.next >= 0 && p->symbols.next < p->symbols.count)
	gives(TABLE_STAYS(p) && SEGMENTS_RIGHT(p) && NUMBER_RIGHT(p) && (uint32_t) p->line == y >> p->groups.shift)
)
{
	Symbols *const s = &p->symbols;
	const uint32_t line = y >> p->groups.shift, each = has_green(p) ? 1 : 4;
	if ((uint32_t) p->line != line) {
		p->line = line;
		s->count = find_segments(b, p, line);
#ifdef CBMC
		segment_known(p->segments, 0);
#endif
	}
	find_column(s, p->segments, x, each only_proof(, y, p->style));
}

/* Continue with the simple function, which has other pixels. Its cache starts with the
 * place 0, and has zeros where nobody has written. */
static void
leave_loop(Vp8lPicture *p)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && CACHED(p->style) && p->room <= 1 << 26 && p->at <= p->room)
	needs(object(p->pixels, 4 * p->room) && object(p->cache, 4 * CACHE_ENTRIES))
	needs(PROGRESS_RIGHT(p) && PLACES_RIGHT(p) && PIXELS_STAY(p))
	needs(!FOLLOWS || (p->cache_bits >= 1 && p->cache_bits <= MOST_CACHE_BITS && p->symbols.cache_shift == 32 - p->cache_bits && steps.cache_bits == p->cache_bits && PLACES_HAVE(p->cache)))
	writes(p->style, p->repeats, whole(p->pixels), whole(p->cache), its_color CACHE_CHANGES ALSO(green_says) ALSO(recent_says) ALSO(slot_loops))
	gives(p->style == SIMPLE && PIXELS_STAY(p) && COLOR_SAME(p))
	gives(!FOLLOWS || CACHE_FOLLOWED(p))
)
{
	uint32_t *const cache = p->cache;
#ifdef CBMC
#define PLACE (any_place & 2047)
	const uint32_t there = cache[1 + PLACE];
#endif
	for (int i = 0; i < 1 << MOST_CACHE_BITS; i++)
	LOOP(
		writes(i, whole(cache))
		keeps(i >= 0 && i <= 1 << MOST_CACHE_BITS && (PLACE < i ? cache[PLACE] == (there == UNWRITTEN ? 0 : there) : cache[1 + PLACE] == there))
		lessens((1 << MOST_CACHE_BITS) - i)
	)
		cache[i] = cache[i + 1] == UNWRITTEN ? 0 : cache[i + 1];
	if (p->style == GREEN_AND_CACHE) {
		/* From the end on, so that no byte is lost. The last lap can still be needed. */
		uint8_t *const green = p->pixels;
		uint32_t *const colors = (uint32_t *) p->pixels;
#ifdef CBMC
		const uint32_t here = OLD_PLACE(GREEN_AND_CACHE, GONE(p)), behind = here + LAP_NOW(p), known = IS_OLD(GONE(p), p->at);
		const int is_here = known && (uint32_t) any_old >= GONE(p), is_behind = known && IS_BEHIND(GREEN_AND_CACHE, GONE(p), LAP_NOW(p), p->at);
		const uint32_t whole_color = p->constant | (its_color & 255) << 8;
#define MADE(is, place) (!(is) || (i > (place) ? green[place] == (uint8_t) its_color : green[4 * (place) + (any_channel & 3)] == (uint8_t) (whole_color >> 8 * (any_channel & 3))))
#endif
		for (uint32_t i = p->at == p->done ? p->at : p->room; i > 0; i--)
		LOOP(writes(i, whole(green)) keeps(i <= p->room && MADE(is_here, here) && MADE(is_behind, behind)) lessens(i))
			colors[i - 1] = p->constant | (uint32_t) green[i - 1] << 8;
#ifdef CBMC
		its_color = whole_color;
#undef MADE
#undef PLACE
#endif
	}
	p->repeats.from = p->repeats.to = 0;
	p->style = SIMPLE;
}

/* In promises: what a loop knows about places, in bytes */
#define LOOP_STATE(p) (LOOP_NUMBERS(p) && (p)->symbols.out <= (p)->symbols.end && (p)->symbols.end <= PIXEL_BYTES(p) && \
	PIXELS_ROOM(&(p)->symbols) <= PIXEL_BYTES(p) && (p)->symbols.lap <= 1 << 24 && \
	GONE_RIGHT((p)->style, (p)->symbols.gone, (p)->symbols.lap, (p)->symbols.out))
#define LOOP_KNOWN(p) STAYS_KNOWN(&(p)->symbols, (p)->pixels, (p)->style, (p)->symbols.out, (p)->symbols.out)
/* The program is at the same bit, and at the pixel that the loop reads next. */
#define LOOP_IS_FOLLOWED(b, p) (!FOLLOWS || (IS_TOLD((p)->style) && (p)->symbols.cache_shift == 32 - (p)->cache_bits && steps.at == (b)->at && steps.done == (p)->symbols.gone + (p)->symbols.out / PIXEL_SIZE((p)->style) && steps.w == (p)->symbols.w && \
	steps.all == (p)->symbols.all && steps.cache_bits == (p)->cache_bits && LOOP_PART((p)->pixels, (p)->style, (p)->symbols.out) && NOTED_SAME(&(p)->symbols, (p)->style, (p)->symbols.out) && \
	CACHE_FITS(&(p)->symbols, (p)->style, (p)->cache, (p)->symbols.fresh, (p)->symbols.out)))

#ifdef CBMC
/* The tables of each tile of the line say what the codes of its group do. This follows from what is true about the slots. */
/* Proof: choose; cases OPAQUE:1 */
static void
tile_tables_right(const Vp8lPicture *p)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && p->style != SIMPLE && p->h >= 1 && TABLES_KNOWN(p))
	TABLES_THERE(needs, p, 1)
	EXTRAS_RIGHT(needs, p, 1)
	needs(choose(any_slot, p->groups.tiles ? its_slot : 0) && choose(any_byte, 0) && PICTURE_SIDES(p) && LOOP_NUMBERS(p) && COLORS_READ(p))
	needs((p->groups.tiles ? p->line >= 0 : tile_tables[0] == 0 && tile_groups[0] == 0))
	needs(p->symbols.w == (uint32_t) p->w && p->symbols.shift == TILE_SHIFT(p) && TABLES_FOUND(p))
	writes()
	gives(TILES_SAY(&p->symbols, p->groups.tables, p->style, p->look_up))
)
{
	(void) product(0, p->groups.slot_size);
	if (SLOT_IS_ANY(p))
		(void) line_start(any_slot, p->groups.slots, p->groups.slot_size);
}
#endif
#ifdef CBMC
/* From any bit of the copy on, a loop finds the same bits as the simple function, see bits_from(). It counts them from another place on. */
/* Proof: separate */
static void
same_end(const Vp8lBits *b, uint32_t bit)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && bit >> 3 >= b->size - b->kept && bit >> 3 <= b->size)
	writes()
	gives(COPIED_BITS(b, (b->size - (bit >> 3)), bit & 7) == bits_at(b->last, bit - 8 * (b->size - b->kept)))
)
{
	(void) bits_at(b->last, bit - 8 * (b->size - b->kept));
}
#endif
/* Let the loop read until the byte `goal`. Returns what it returns, but the bits at the end
 * of the data continue in the copy with zeros behind them. */
/* Proof: separate; z3; cases OPAQUE:1 */
static int
read_with_loop(Vp8lBits *b, Vp8lPicture *p, uint32_t goal)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)) && p->style != SIMPLE)
	PICTURE_RIGHT(needs, p, 1)
	COLORS_RIGHT(needs, p, 1)
	needs(TILES_READ(&p->symbols, p->segments, goal, p->style) && SEGMENTS_RIGHT(p) && (p->groups.tiles == 0 || p->line >= 0))
	/* The picture bound proved by below_limit in read_part also applies to the loop's pixel count. */
	needs(p->symbols.all == p->all && p->symbols.all <= 1u << 28)
	needs(LOOP_IS_FOLLOWED(b, p))
	needs(p->style != WHOLE_COLORS || p->symbols.count != 1 || p->symbols.stop >= goal)
	needs(LOOP_STATE(p) && LOOP_KNOWN(p) && goal <= p->symbols.end && (p->style != COLORS_AND_CACHE || p->symbols.out % 4 == 0))
	writes(b->at, p->symbols, p->repeats, whole(p->pixels) PIXEL_NOTE ALSO(green_says) ALSO(recent_says) ALSO(segments_say); p->cache != NULL: whole(p->cache))
	gives(SEGMENTS_KNOWN(&p->symbols, p->segments, p->style))
	gives(returned == DAMAGED || LOOP_IS_FOLLOWED(b, p))
	gives(STILL_FOLLOWED(before, p->style) && p->symbols.all == before(p->symbols.all))
	gives(p->symbols.w == before(p->symbols.w) && p->symbols.shift == before(p->symbols.shift))
	gives(p->symbols.gone == before(p->symbols.gone) && p->symbols.lap == before(p->symbols.lap) && (returned == DAMAGED || LOOP_KNOWN(p)))
	gives(any_old < 0 || (uint32_t) any_old >= p->symbols.gone + before(p->symbols.out) / PIXEL_SIZE(p->style) || its_color == before(its_color))
	gives(returned != FINISHED || p->symbols.out >= goal)
	gives(returned != FINISHED || p->style != WHOLE_COLORS || !FOLLOWS || p->symbols.out % 4 == 0)
	gives(returned != UNUSUAL || CACHED(p->style))
	gives(returned == DAMAGED || p->style != COLORS_AND_CACHE || p->symbols.out % 4 == 0)
	gives(returned == DAMAGED || (p->symbols.out >= BYTES_KEPT(p->style, before(p->symbols.out)) && p->symbols.out <= p->symbols.end))
	gives(returned >= FINISHED && returned <= UNUSUAL && returned != OUT_OF_BITS)
	gives(LOOP_NUMBERS(p) && p->symbols.end == before(p->symbols.end) && p->symbols.count == before(p->symbols.count))
)
{
#ifdef CBMC
	tile_tables_right(p);
	if (tables_lost)
		stop_following();
#endif
	Symbols *const s = &p->symbols;
	const Buffers part = { b->data, p->groups.tables, p->segments, p->pixels, p->cache, &p->repeats };
	int status = OUT_OF_BITS;
	if (b->size > SPARE_BYTES && b->at <= 8 * (b->size - SPARE_BYTES)) {
		s->at = b->at;
		s->limit = 8 * (b->size - SPARE_BYTES);
		only_proof(count_from(0);)
		status = read_loop(s, &part, goal, p->style, p->look_up);
		b->at = s->at;
	}
	if (status != OUT_OF_BITS)
		return status;
	if (too_far(b))
		return DAMAGED;
	const uint32_t before_ = 8 * (b->size - b->kept);
	const Buffers last = { b->last, p->groups.tables, p->segments, p->pixels, p->cache, &p->repeats };
	s->at = b->at - before_;
	s->limit = last_bit(b) - before_;
#ifdef CBMC
	count_from(before_);
	(void) bits_at(b->last, 0);
	const uint32_t bit = any_pixel;
	if (bit >> 3 >= b->size - b->kept && bit >> 3 <= b->size)
		same_end(b, bit);
#endif
	status = read_loop(s, &last, goal, p->style, p->look_up);
	b->at = s->at + before_;
	return status == OUT_OF_BITS ? DAMAGED : status;
}

/* Let the loop read the picture to the end of this line of tiles, or until there are so many pixels. Returns what it returns. */
/* Proof: cases OPAQUE:1; separate; closed-tables; z3 */
INLINE int
read_part(Vp8lBits *b, Vp8lPicture *p, uint32_t until, uint32_t each, uint32_t w only_proof(, uint32_t first_row))
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)) && p->style != SIMPLE)
	PICTURE_RIGHT(needs, p, 1)
	COLORS_RIGHT(needs, p, 1)
	needs(p->done < until && until <= p->all && each == PIXEL_SIZE(p->style) && w == (uint32_t) p->w && PICTURE_FOLLOWED(b, p))
	/* This row and everything behind it is in memory. */
	needs(first_row < 1 << 15 && PRODUCT(first_row, p->w) <= p->done && p->done - PRODUCT(first_row, p->w) <= p->at)
	writes(GROUP_CHANGES(b, p), p->at, p->done, p->line, p->symbols, p->repeats, whole(p->pixels), whole(p->segments) TILE_NOTES PIXEL_NOTE ALSO(green_says) ALSO(recent_says); p->cache != NULL: whole(p->cache))
	gives(TABLE_STAYS(p) && (returned == FINISHED || returned == DAMAGED || (returned == UNUSUAL && CACHED(p->style))))
	gives(returned == DAMAGED || (PIXELS_STAY(p) && (any_old < 0 || (uint32_t) any_old >= before(p->done) || its_color == before(its_color))))
	gives(returned == DAMAGED || (SEGMENTS_RIGHT(p) && NUMBER_RIGHT(p)))
	gives(returned == DAMAGED || (PROGRESS_RIGHT(p) && NEXT_RIGHT(p) && LOOP_NUMBERS(p) && p->done >= before(p->done) && p->done - p->at == before(p->done) - before(p->at)))
	gives(returned != FINISHED || p->done > before(p->done))
	gives(returned == DAMAGED || PICTURE_FOLLOWED(b, p))
	gives(STILL_FOLLOWED(before, p->style))
)
{
	Symbols *const s = &p->symbols;
	const Groups *const g = &p->groups;
	const uint32_t start = each * p->at, left = p->all - p->done, room = p->room - p->at;
	uint32_t count = until - p->done;
	s->out = start;
	s->end = start + each * (left < room ? left : room);
	s->lap = p->done > p->at ? each * p->lap : 0;
#ifdef CBMC
	s->gone = GONE(p);
	s->all = p->all;
	below_limit(p->h, w);
	s->low = 0;
	s->high = p->h;
	(void) product(0, w);
	(void) product(1, w);
#endif
	if (g->tiles) {
		const uint32_t y = line_of(p->done, w only_proof(, first_row, p->h)), more = product(((y >> g->shift) + 1) << g->shift, w) - p->done;
		count = more - 1 < count ? more : count;
#ifdef CBMC
		lines_apart(first_row, y, w);
		s->low = y >> g->shift << g->shift;
		s->high = s->low + (1 << g->shift);
		(void) product(s->low, w);
		lines_apart(s->low, y, w);
		lines_apart(y, s->high, w);
#endif
		enter_row(b, p, p->done - product(y, w), y);
	}
	if (count > room)
		return DAMAGED;
	/* A single segment lasts until the end. */
	const uint32_t goal = start + each * count;
	if (s->count == 1)
		s->stop = goal;
	const int status = read_with_loop(b, p, goal);
	if (status != DAMAGED) {
		count = (s->out - start) / each;
		p->at += count;
		p->done += count;
	}
	return status;
}

/* Let a loop read the picture until there are so many pixels. */
/* Proof: cases OPAQUE:1; separate; closed-tables */
static int
read_fast(Vp8lBits *b, Vp8lPicture *p, uint32_t until only_proof(, uint32_t first_row))
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)) && p->style != SIMPLE)
	PICTURE_RIGHT(needs, p, 1)
	COLORS_RIGHT(needs, p, 1)
	needs(until <= p->all && PICTURE_FOLLOWED(b, p))
	needs(first_row < 1 << 15 && PRODUCT(first_row, p->w) <= p->done && p->done - PRODUCT(first_row, p->w) <= p->at)
	writes(b->at; PICTURE_CHANGES(p, 1))
	gives(TABLE_STAYS(p) && (!returned || (PIXELS_STAY(p) && COLOR_SAME(p) && SINGLE_RIGHT(p))))
	gives(!returned || p->style == SIMPLE || (SEGMENTS_RIGHT(p) && NUMBER_RIGHT(p)))
	gives(!returned || (PICTURE_STATE(p) && p->done >= until && p->done - p->at == before(p->done) - before(p->at)))
	gives(!returned || PICTURE_FOLLOWED(b, p))
	gives(STILL_FOLLOWED(before, before(p->style)))
)
{
	const uint32_t each = has_green(p) ? 1 : 4, w = p->w;
	while (p->done < until)
	LOOP(
		writes(GROUP_CHANGES(b, p), p->at, p->done, p->line, p->symbols, p->repeats, whole(p->pixels), whole(p->segments) TILE_NOTES PIXEL_NOTE ALSO(green_says) ALSO(recent_says); p->cache != NULL: whole(p->cache))
		keeps(PIXELS_STAY(p) && (any_old < 0 || (uint32_t) any_old >= entered(p->done) || its_color == entered(its_color)))
		keeps(TABLE_STAYS(p) && SEGMENTS_RIGHT(p) && NUMBER_RIGHT(p))
		keeps(PROGRESS_RIGHT(p) && NEXT_RIGHT(p) && LOOP_NUMBERS(p) && p->done >= entered(p->done) && p->done - p->at == entered(p->done) - entered(p->at))
		keeps(PICTURE_FOLLOWED(b, p) && STILL_FOLLOWED(entered, p->style))
		lessens(p->all - p->done)
	)
	{
		const int status = read_part(b, p, until, each, w only_proof(, first_row));
		if (status == DAMAGED)
			return 0;
		if (status == UNUSUAL) {
			leave_loop(p);
			return read_simple(b, p, until);
		}
	}
	return 1;
}

/* Move n bytes to the front of the pixels. All bytes behind them stay. */
/* Proof: z3 */
INLINE void
move_to_front(uint8_t *pixels, size_t n, size_t by PLACES only_proof(, uint32_t room))
PROMISE(
	needs(room <= 1 << 25 && by >= 1 && by <= room && n <= room - by && object(pixels, room))
	writes(whole(pixels))
	gives(here >= n || pixels[here] == before(pixels[here + by]))
	gives(behind < n || behind >= room || pixels[behind] == before(pixels[behind]))
)
{
	memmove(pixels, pixels + by, n);
}

/* Everything in front of the first pixel that nobody has taken is only there for copies. So make room for the next ones.
 * The old places stay as they are until somebody writes there. */
INLINE void
start_lap(Vp8lPicture *p, uint32_t each)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && PLACES_RIGHT(p) && PROGRESS_RIGHT(p) && p->style >= SIMPLE && p->style <= GREEN_AND_CACHE)
	needs(!!p->narrow == (p->style == ONLY_GREEN) && object(p->pixels, PIXEL_BYTES(p) + BYTES_BEHIND) && PIXELS_STAY(p))
	needs(p->lap && p->at >= p->lap + LONGEST_COPY && each == PIXEL_SIZE(p->style))
	writes(p->at, p->symbols.fresh, p->repeats, whole(p->pixels))
	gives(p->at == before(p->at) - p->lap && p->symbols.fresh == before(p->symbols.fresh) - each * p->lap && PIXELS_STAY(p))
)
{
	p->at -= p->lap;
	p->symbols.fresh -= each * p->lap;
	p->repeats.from = p->repeats.from > each * p->lap ? p->repeats.from - each * p->lap : 0;
	p->repeats.to = p->repeats.to > each * p->lap ? p->repeats.to - each * p->lap : 0;
#ifdef CBMC
	const uint32_t here = OLD_PLACE(p->style, GONE(p)), behind = here + LAP_NOW(p);
#endif
	move_to_front(p->pixels, (size_t) each * p->at, (size_t) each * p->lap THESE_PLACES only_proof(, PIXEL_BYTES(p) + BYTES_BEHIND));
}

/* Proof: closed-tables; separate; batch 48 */
int
read_picture_rows(Vp8lBits *b, Vp8lPicture *p, int y, int count)
{
	const uint32_t w = p->w, start = product(y, w), each = has_green(p) ? 1 : 4;
	inside(y, count, p->h, w);
	if (p->lap && p->at >= p->lap + LONGEST_COPY + (p->done - start))
		start_lap(p, each);
	const uint32_t until = start + product(count, w);
	p->repeats = (Repeats) { .size = each * w, .first = each * (p->at - (p->done - start)), .from = p->repeats.from, .to = p->repeats.to };
	note_repeated_rows(&p->repeats);
	if (!(p->style == SIMPLE ? read_simple(b, p, until) : read_fast(b, p, until only_proof(, y))))
		return -1;
	/* The loop can have been left. */
	return (has_green(p) ? 1 : 4) * (p->at - (p->done - start));
}

/* ---- The start ---- */

/* Read how many bits the places in the cache have, and reserve it. Returns 0, 413 or
 * 422. */
static int
open_cache(Vp8lBits *b, Vp8lPicture *p)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)) && p->cache_bits == 0 && p->cache == NULL)
	writes(b->at, p->cache_bits, pointer(p->cache), heap ALSO(slot_codes) ALSO(slot_loops) CACHE_CHANGES ALSO(green_says) ALSO(recent_says))
	gives(returned == 0 || (returned == 413 && heap_can_fail) || returned == 422)
	gives(returned ? missing(p->cache) : p->cache_bits >= 0 && p->cache_bits <= MOST_CACHE_BITS)
	gives(returned || (p->cache_bits ? object(p->cache, 4 * CACHE_ENTRIES) : missing(p->cache)))
	gives(returned || !IN_CACHE(p) || p->cache[any_place] == 0)
)
{
	if (!take_bits(b, 1))
		return 0;
	const int bits = take_bits(b, 4);
	if (bits < 1 || bits > MOST_CACHE_BITS)
		return 422;
	/* Loops can look at all places, if there are fewer or not. They have another
	 * one in front of them. */
	if (!(p->cache = calloc(CACHE_ENTRIES, sizeof(*p->cache))))
		return 413;
	p->cache_bits = bits;
	return 0;
}

/* Proof: closed-tables; separate */
uint32_t *
read_small_picture(Vp8lBits *b, int w, int h, int *status)
{
	Vp8lPicture small = { .w = w, .h = h, .all = product(h, w), .look_up = 8 };
	uint32_t none = 0;
	small.groups.across = 1;
	small.room = small.all;
	*status = open_cache(b, &small);
	if (!*status)
		*status = read_groups(b, &small, 1, 0, NULL, &none);
	if (!*status && !(small.pixels = malloc(4 * (size_t) small.room + BYTES_BEHIND)))
		*status = 413;
#ifdef CBMC
	if (!*status)
		follow_picture(b, &small);
#endif
	if (!*status && !read_simple(b, &small, small.all))
		*status = 422;
	uint32_t *const pixels = *status ? NULL : (uint32_t *) small.pixels;
	if (pixels)
		small.pixels = NULL;
	free_picture(&small);
	return pixels;
}

/* Read which group each tile has, and return how many there are at least. The numbers
 * take the place of the pixels of a small picture. */
/* Proof: any-loads */
static int
read_tiles(Vp8lBits *b, Vp8lPicture *p, int *status)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(p, sizeof(Vp8lPicture)) && object(status, sizeof(int)))
	needs(p->w >= 1 && p->w <= VP8L_MOST_SIDE && p->h >= 1 && p->h <= VP8L_MOST_SIDE)
	writes(b->at, *status, p->groups.shift, p->groups.across, p->groups.tiles, pointer(p->groups.index), heap TABLE_NOTES LITERAL_NOTE PIXEL_NOTE GROUPS_NOTE)
	gives(returned >= 1 && returned <= 1 << 16 && (*status == 0 || (*status == 413 && heap_can_fail) || *status == 422))
	gives(*status ? missing(p->groups.index) : TILES_KNOWN(p) && p->groups.tiles >= 1)
	gives(*status || object(p->groups.index, sizeof(uint16_t) * p->groups.tiles))
)
{
	Groups *const g = &p->groups;
	g->shift = 2 + take_bits(b, 3);
	const int across = (p->w + (1 << g->shift) - 1) >> g->shift, down = (p->h + (1 << g->shift) - 1) >> g->shift;
	const uint32_t tiles = product(down, across);
	uint32_t *const pixels = read_small_picture(b, across, down, status);
	uint16_t *const index = (uint16_t *) pixels;
	int count = 1;
	g->index = index;
	if (!index)
		return count;
	g->across = across;
	g->tiles = tiles;
	for (uint32_t i = 0; i < tiles; i++)
	LOOP(writes(i, count, whole(index)) keeps(i <= tiles && count >= 1 && count <= 1 << 16) lessens(tiles - i))
	{
		const int group = any_at(&pixels[i]) >> 8 & 0xffff;
		index[i] = group;
		if (group >= count)
			count = group + 1;
	}
	return count;
}

/* A picture that has no codes and no pixels yet */
/* Proof: separate */
static void
begin_picture(Vp8lPicture *p, int w, int h, int opaque)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && w >= 1 && w <= VP8L_MOST_SIDE && h >= 1 && h <= VP8L_MOST_SIDE)
	writes(*p ALSO(slot_codes) ALSO(slot_loops) ALSO(segments_say) CACHE_CHANGES ALSO(green_says) ALSO(recent_says))
	gives(PICTURE_SIDES(p) && p->w == w && p->h == h && p->look_up == 8 && p->opaque == opaque && p->style == SIMPLE && !p->plain && !p->never_zero && !p->cache_bits)
	gives(p->at == 0 && p->done == 0 && p->groups.tiles == 0 && p->groups.across == 1 && p->groups.shift == 0)
	gives(PICTURE_BLOCKS(missing, p))
)
{
	*p = (Vp8lPicture) { .w = w, .h = h, .all = product(h, w), .look_up = 8, .opaque = opaque };
	p->groups.across = 1;
}

/* Reserve the memory for the pixels, and for what the loop needs. Returns 0 if there isn't enough. */
/* Proof: separate; cases OPAQUE:1 */
static int
reserve_pixels(Vp8lPicture *p)
PROMISE(
	needs(object(p, sizeof(Vp8lPicture)) && PICTURE_SIDES(p) && TABLES_KNOWN(p) && p->at == 0 && p->done == 0 && p->pixels == NULL && p->segments == NULL)
	TABLES_THERE(needs, p, 1)
	needs(p->groups.tiles || !SLOT_IS_ANY(p) || SLOT_HAS(0, 0))
	needs(p->cache_bits ? object(p->cache, 4 * CACHE_ENTRIES) : missing(p->cache))
	writes(p->lap, p->room, p->narrow, pointer(p->pixels), bytes(&p->symbols, sizeof(Symbols)), pointer(p->segments), p->line, heap TABLE_NOTES TILE_NOTES CACHE_CHANGES ALSO(green_says) ALSO(recent_says); p->style != SIMPLE && p->cache != NULL: whole(p->cache))
	gives(returned || heap_can_fail)
	gives(returned ? object(p->pixels, PIXEL_BYTES(p) + BYTES_BEHIND) : p->pixels == NULL || object(p->pixels, 1))
	gives(returned && p->style != SIMPLE ? object(p->segments, sizeof(Segment) * p->groups.across) : missing(p->segments))
	gives(!returned || (PLACES_RIGHT(p) && !!p->narrow == (p->style == ONLY_GREEN) && PIXELS_STAY(p)))
	gives(!returned || p->style == SIMPLE || (LOOP_NUMBERS(p) && SEGMENTS_RIGHT(p) && NUMBER_RIGHT(p)))
	gives(!returned || p->style == SIMPLE || !IN_CACHE(p) || p->cache[1 + any_place] == UNWRITTEN || (any_place == 0 && p->cache[1] == 0))
	gives(!returned || GREEN_SEED(p))
	gives(!returned || p->style == SIMPLE || p->symbols.fresh == 0)
	gives(TABLE_STAYS(p) && SINGLE_RIGHT(p) && its_group == before(its_group) && its_byte == before(its_byte) && tables_lost == before(tables_lost))
)
{
	/* No distance is larger than a lap. Behind it, there is always room for the
	 * next rows and for a copy, which the next lap may copy again. */
	const uint32_t lap = 1 << 20, room = lap + 4 * LONGEST_COPY + PICTURE_ROWS * p->w;
	p->lap = p->all > room ? lap : 0;
	p->room = p->lap ? room : p->all;
	/* Whoever leaves a loop with a cache needs all bytes of the colors. */
	p->narrow = p->style == ONLY_GREEN;
	return (p->pixels = malloc((size_t) PIXEL_BYTES(p) + BYTES_BEHIND)) && (p->style == SIMPLE || start_loop(p));
}

/* Proof: closed-tables; separate */
int
open_main_picture(Vp8lBits *b, Vp8lPicture *p, int w, int h, uint32_t *colors, const OpaqueLiterals *opaque, uint32_t *again)
{
	begin_picture(p, w, h, opaque != NULL);
	int status = open_cache(b, p), count = 1;
	/* The numbers of colors are also places in the cache, so this needs a picture
	 * without one. */
	uint32_t *const replaced = p->cache_bits ? NULL : colors;
	p->colors = replaced;
	if (!status && take_bits(b, 1))
		count = read_tiles(b, p, &status);
	if (!status)
		status = read_groups(b, p, count, 1, opaque, again);
	p->never_zero = !status && p->opaque && !opaque->there[0];
	if (!status && !reserve_pixels(p))
		status = 413;
#ifdef CBMC
	if (!status && IS_TOLD(p->style))
		follow_picture(b, p);
	else
		stop_following();
#endif
	if (status) {
		p->colors = NULL;
		free_picture(p);
	}
	return status;
}
