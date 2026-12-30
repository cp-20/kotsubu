/* The count in groups_fit. Slots are reused between lines of tiles.
 * An event has the index of this tile, and the line last marked in
 * that group's slot. The first line has number zero. The initial
 * mark is -1. See Spec/Vp8lTiles.lean. */
#pragma once

typedef struct {
	uint32_t x, all;
	int line, some, refused;
} TileTally;

static int
tile_group(uint32_t tile, int groups)
{
	return tile < (uint32_t) groups ? (int) tile : 0;
}

static void
tile_begin(TileTally *t)
{
	t->x = 0;
	t->line = 0;
	t->some = 0;
	t->all = 0;
	t->refused = 0;
}

static void
tile_take(TileTally *t, uint32_t across, int slots, uint32_t allowed, int previous)
{
	const int next = t->x == across;
	t->line += next;
	const int other = previous != t->line;
	t->some = (next ? 0 : t->some) + other;
	t->all += other;
	t->refused = t->some > slots || t->all > allowed;
	t->x = (next ? 0 : t->x) + 1;
}
