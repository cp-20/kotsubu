/* Which samples each macroblock is drawn from, and where it goes, for the proofs in ../../vp8/samples.c.
 *
 * said_around is `sides` in ../Spec/Vp8Sides.lean, for any sample of each side: a second program that only
 * knows what was drawn, and that Lean compares with the definition (../Spec/Vp8DrawnAround.lean). The reader has to
 * have the same samples there. The compiler doesn't see this program, and nothing else changes its variables.
 *
 * What the functions for drawing and smoothing do with their arguments is the subject of test/formulas.mjs. */
#pragma once

/* Any plane, which is brightness, u or v, and any column of macroblocks, or the one behind the last */
anything(any_plane);
anything(any_column);
/* Any sample of a side, and any row in a macroblock. The first one is also any block with a mode of its own. */
anything(any_sample);
anything(any_row);
/* Any sample of the picture: its place in the planes */
anything(any_stored);

/* What Modes has as `brightness` if each block has a mode of its own: MODE_SMALL */
enum { VP8_SMALL = 10 };

/* Macroblocks have so many rows and columns in this plane. */
#define VP8_WIDE (any_plane ? 8 : 16)
#define VP8_HAS_SAMPLE (any_plane >= 0 && any_plane <= 2 && any_sample >= 0 && any_sample < VP8_WIDE)
#define VP8_HAS_ROW (VP8_HAS_SAMPLE && any_row >= 0 && any_row < VP8_WIDE)
/* Sample k of a side, a corner, and a sample of a macroblock that was drawn */
#define VP8_BESIDE(border, k) ((const uint8_t *) (border))[(any_plane ? 8 + 8 * VP8_PLANE : 0) + (k)]
#define VP8_CORNER_OF(corner) ((const uint8_t *) (corner))[VP8_PLANE]
#define VP8_IN_BLOCKS(blocks, column, row) ((const uint8_t *) (blocks))[PLACE_IN_BLOCKS(VP8_PLANE, column, row)]
/* The same numbers where they are used as places. If they are too large, nobody looks at what is there. */
#define VP8_PLANE (any_plane & 3)
#define VP8_K (any_sample & 15)
#define VP8_ROW (any_row & 15)
#define VP8_IS_NEXT(a, b) ((unsigned) (a) + 1 == (unsigned) (b))

/* ---- The program ---- */

/* The next macroblock, and what is around it. `end` is the last sample above any_column, or above the last column if
 * any_column is the one behind that. */
static struct {
	int x, y;
	int above, end, left, corner;
} said_around;
/* What was drawn: any_sample of the last row, its last one, and any_sample of the last column */
static struct {
	int below, end, right;
} said_drawn;
/* So many macroblocks of this row are in the picture. */
static uint32_t said_placed;

/* The picture begins, with 127 above it. */
static void
vp8_says_picture(void)
{
	said_around.x = said_around.y = 0;
	said_around.above = said_around.end = 127;
}

/* A row begins. On its left is 129. Behind the last column, the last sample above it goes on. */
static void
vp8_says_around_row(int across)
{
	said_around.x = 0;
	said_placed = 0;
	said_around.left = 129;
	said_around.corner = said_around.y ? 129 : 127;
	if (any_column == across && said_around.y)
		said_around.above = said_around.end;
}

/* The next macroblock was drawn. The corner is what was above it before. */
static void
vp8_says_around_next(int across)
{
	said_around.corner = said_around.end;
	if (said_around.x == any_column)
		said_around.above = said_drawn.below;
	if (said_around.x == (any_column == across ? across - 1 : any_column))
		said_around.end = said_drawn.end;
	said_around.left = said_drawn.right;
	said_around.x++;
}

static void
vp8_says_around_end(int across)
{
	__CPROVER_assert(said_around.x == across && said_placed == across, "each macroblock of the row was drawn and put into the picture");
	said_around.y++;
}

/* ---- The reader ---- */

/* The program knows the corner behind any_column, and the one at the start of a row. */
#define VP8_KNOWS_CORNER (said_around.x == 0 || VP8_IS_NEXT(any_column, said_around.x))
#define VP8_IN_ROW(d) (any_column >= 0 && any_column < (d)->across)
#define VP8_ANY_ABOVE(d) (d)->above[any_column >= 0 && any_column <= (d)->across ? any_column : 0]
/* Behind the last column, only four samples of brightness count. */
#define VP8_HAS_ABOVE(d) (VP8_IN_ROW(d) || (any_column == (d)->across && any_plane == 0 && any_sample < 4))
#define VP8_SAMPLE_ABOVE(d) VP8_BESIDE(&VP8_ANY_ABOVE(d).samples, VP8_K)
/* The last sample above this column */
#define VP8_END_ABOVE(d) VP8_BESIDE(&(d)->above[VP8_IN_ROW(d) ? any_column : (d)->across - 1].samples, VP8_WIDE - 1)
#define VP8_KNOWN_ABOVE(d) (!VP8_HAS_SAMPLE || any_column < 0 || any_column > (d)->across || \
	((!VP8_HAS_ABOVE(d) || VP8_SAMPLE_ABOVE(d) == said_around.above) && VP8_END_ABOVE(d) == said_around.end))
/* Before the first row, the first x columns already have 127 there. */
#define VP8_STARTED_ABOVE(d, x) (!VP8_HAS_SAMPLE || any_column < 0 || any_column > (d)->across || \
	((any_column >= (x) || VP8_SAMPLE_ABOVE(d) == 127) && ((VP8_IN_ROW(d) ? any_column : (d)->across - 1) >= (x) || VP8_END_ABOVE(d) == 127)))
/* Between two rows */
#define VP8_KNOWN_SAMPLES(d) (VP8_KNOWN_ABOVE(d) && said_around.y == (d)->next)
#define VP8_KNOWN_LEFT(d) (!VP8_HAS_SAMPLE || (VP8_BESIDE(&(d)->left.samples, VP8_K) == said_around.left && \
	(!VP8_KNOWS_CORNER || VP8_CORNER_OF(&(d)->corner) == said_around.corner)))
/* All of this while a row is read and drawn */
#define VP8_AROUND(d) (VP8_KNOWN_ABOVE(d) && VP8_KNOWN_LEFT(d) && said_around.y == (d)->next)

/* The modes of any_column in this row, and which parts of it get something from its levels */
static struct {
	int segment, brightness, color, small, parts;
} said_mode;
#define VP8_KNOWN_MODE(d) (!VP8_IN_ROW(d) || (VP8_ANY_ABOVE(d).next.segment == said_mode.segment && VP8_ANY_ABOVE(d).next.brightness == said_mode.brightness && \
	VP8_ANY_ABOVE(d).next.color == said_mode.color && VP8_ANY_ABOVE(d).next.small[VP8_K] == said_mode.small))
#define VP8_ANY_CHANGES(d) (d)->changes[VP8_IN_ROW(d) ? any_column : 0]
#define VP8_KNOWN_CHANGED(d, x) (!VP8_IN_ROW(d) || any_column >= (x) || VP8_ANY_CHANGES(d).parts == said_mode.parts)
#define VP8_KNOWN_ALL(d) (VP8_AROUND(d) && VP8_KNOWN_MODE(d) && VP8_KNOWN_CHANGED(d, (d)->across))
/* These are the modes and parts of the next macroblock, if that is in any_column. */
#define VP8_IS_MODE(m, parts_) (said_around.x != any_column || ((m)->segment == said_mode.segment && (m)->brightness == said_mode.brightness && \
	(m)->color == said_mode.color && (m)->small[VP8_K] == said_mode.small && (parts_) == said_mode.parts))

static void
vp8_says_row_modes(const Vp8Reader *d)
{
	if (!VP8_IN_ROW(d))
		return;
	const Modes *const m = &VP8_ANY_ABOVE(d).next;
	said_mode.segment = m->segment;
	said_mode.brightness = m->brightness;
	said_mode.color = m->color;
	said_mode.small = m->small[VP8_K];
}

static void
vp8_says_row_parts(const Vp8Reader *d, int x)
{
	if (x == any_column)
		said_mode.parts = d->changes[x].parts;
}

/* ---- Drawing ---- */

/* The functions for drawing get what is around the next macroblock, */
#define VP8_GETS_SIDES(above, left, corner) (!VP8_HAS_SAMPLE || ((said_around.x != any_column || VP8_BESIDE(above, VP8_K) == said_around.above) && \
	VP8_BESIDE(left, VP8_K) == said_around.left && (!VP8_KNOWS_CORNER || VP8_CORNER_OF(corner) == said_around.corner)))
#define VP8_GETS_RIGHT(right) (any_plane != 0 || any_sample < 0 || any_sample > 3 || !VP8_IS_NEXT(said_around.x, any_column) || (right)[any_sample & 3] == said_around.above)
/* where it is in the picture, */
#define VP8_GETS_EDGES(has_above, has_left) ((has_above) == (said_around.y > 0) && (has_left) == (said_around.x > 0))
/* its modes, and whether it gets something from its levels. */
#define VP8_GETS_MODE(...) (said_around.x != any_column || (__VA_ARGS__))

/* The samples that are followed, in what was drawn. They wait there until the macroblock is put into the picture. */
#define VP8_WATCHED(blocks, F) (!VP8_HAS_SAMPLE || (F(VP8_IN_BLOCKS(blocks, VP8_K, VP8_WIDE - 1)) && F(VP8_IN_BLOCKS(blocks, VP8_WIDE - 1, VP8_WIDE - 1)) && \
	F(VP8_IN_BLOCKS(blocks, VP8_WIDE - 1, VP8_K)) && (!VP8_HAS_ROW || F(VP8_IN_BLOCKS(blocks, VP8_K, VP8_ROW)))))
#define VP8_IS_BEFORE(...) (__VA_ARGS__) == before(__VA_ARGS__)
static int said_waits;               /* This sample of any_column has to wait. */
#define VP8_WAITS_IN(blocks) (!VP8_HAS_ROW || VP8_IN_BLOCKS(blocks, VP8_K, VP8_ROW) == said_waits)
/* It does so from macroblock `from` up to the one before `to`. */
#define VP8_KNOWN_WAITING(d, from, to) (any_column < (from) || any_column >= (to) || VP8_WAITS_IN(&(d)->blocks[any_column & 15]))
/* Another macroblock was drawn, and this one still waits. */
#define VP8_WAITING_STAYS(d, x) (any_column == (x) ? VP8_WAITS_IN(&(d)->blocks[(x) % 16]) : said_waits == before(said_waits) && (!VP8_HAS_ROW || \
	(any_column & 15) == (x) % 16 || VP8_IN_BLOCKS(&(d)->blocks[any_column & 15], VP8_K, VP8_ROW) == before(VP8_IN_BLOCKS(&(d)->blocks[any_column & 15], VP8_K, VP8_ROW))))

/* At the end of the functions for drawing: these are the samples, for brightness or for both colors. That is what test/formulas.mjs
 * proves about the same functions. */
#define VP8_IS_DRAWN(b) (!VP8_HAS_SAMPLE || (said_drawn.below == VP8_IN_BLOCKS(b, VP8_K, VP8_WIDE - 1) && said_drawn.end == VP8_IN_BLOCKS(b, VP8_WIDE - 1, VP8_WIDE - 1) && \
	said_drawn.right == VP8_IN_BLOCKS(b, VP8_WIDE - 1, VP8_K) && (said_around.x != any_column || VP8_WAITS_IN(b))))
#define VP8_DRAWS(b, colors) ((any_plane > 0) == (colors) ? VP8_IS_DRAWN(b) : \
	said_drawn.below == before(said_drawn.below) && said_drawn.end == before(said_drawn.end) && said_drawn.right == before(said_drawn.right))
#define VP8_DRAWS_ONLY(colors) (((any_plane > 0) == (colors) && said_around.x == any_column) || said_waits == before(said_waits))
static void
vp8_says_plane(const Blocks *b, int colors)
{
	if (!VP8_HAS_SAMPLE || colors != (any_plane > 0))
		return;
	said_drawn.below = VP8_IN_BLOCKS(b, VP8_K, VP8_WIDE - 1);
	said_drawn.end = VP8_IN_BLOCKS(b, VP8_WIDE - 1, VP8_WIDE - 1);
	said_drawn.right = VP8_IN_BLOCKS(b, VP8_WIDE - 1, VP8_K);
	if (VP8_HAS_ROW && said_around.x == any_column)
		said_waits = VP8_IN_BLOCKS(b, VP8_K, VP8_ROW);
}

/* keep_sides() has these samples. */
#define VP8_KEEPS_SIDES(b, above, left, corner) (!VP8_HAS_SAMPLE || ( \
	VP8_BESIDE(above, VP8_K) == VP8_IN_BLOCKS(b, VP8_K, VP8_WIDE - 1) && VP8_BESIDE(above, VP8_WIDE - 1) == VP8_IN_BLOCKS(b, VP8_WIDE - 1, VP8_WIDE - 1) && \
	VP8_BESIDE(left, VP8_K) == VP8_IN_BLOCKS(b, VP8_WIDE - 1, VP8_K) && VP8_CORNER_OF(corner) == before(VP8_BESIDE(above, VP8_WIDE - 1))))

/* ---- The picture ---- */

/* What put_smoothed() has to get for a macroblock */
static struct {
	int x, row;                  /* its row among those in memory */
	int room, stride;
	const Smoothing *smoothing;
	int left, above, inside, colors;
} said_put;

static void
vp8_says_put(const Vp8Reader *d, int x)
{
	__CPROVER_assert(x != any_column || VP8_WAITS_IN(&d->blocks[x % 16]), "this macroblock was drawn there");
	const Modes *const m = &d->above[x].next;
	const int small = m->brightness == VP8_SMALL;
	const Smoothing *const s = &d->smoothing[m->segment & 3][small];
	__CPROVER_assert(x != any_column || (m->segment == said_mode.segment && m->brightness == said_mode.brightness && d->changes[x].parts == said_mode.parts),
		"these are the modes and parts that it was drawn with");
	said_put.x = x;
	said_put.row = said_around.y - d->first;
	said_put.room = d->room;
	said_put.stride = d->rows.stride;
	said_put.smoothing = s;
	/* A level of 0 leaves everything as it is. Without levels, the edges in a macroblock with one prediction stay. */
	said_put.left = s->level != 0 && x > 0;
	said_put.above = s->level != 0 && said_around.y > 0;
	said_put.inside = s->level != 0 && (small || d->changes[x].parts != 0);
	said_put.colors = d->simple == 0;
}

/* The places of brightness and of both colors in memory. See `place_right` in ../Spec/Vp8DrawnAround.lean. */
#define VP8_PUT_PLACE (16 * PRODUCT(said_put.row, said_put.stride) + 16 * (uint32_t) said_put.x)
#define VP8_PUT_COLOR (16 * PRODUCT(said_put.room, said_put.stride) + 4 * PRODUCT(said_put.row, said_put.stride) + 8 * (uint32_t) said_put.x)
#define VP8_PUT_APART (4 * PRODUCT(said_put.room, said_put.stride))
#define VP8_GETS_BLOCKS(blocks) (said_put.x != any_column || VP8_WAITS_IN(blocks))
#define VP8_GETS_PLACE(place, color, apart, stride_) ((place) == VP8_PUT_PLACE && (color) == VP8_PUT_COLOR && (apart) == VP8_PUT_APART && (stride_) == said_put.stride)
/* It's the next one of this row. */
#define VP8_GETS_NEXT (said_put.x == said_placed)
#define VP8_GETS_SEAMS(at) ((at).left == said_put.left && (at).above == said_put.above && (at).inside == said_put.inside && (at).colors == said_put.colors)

/* ---- The rows of the picture that are in memory ---- */

/* The place of any_stored, and where its plane begins. So many rows of macroblocks are in front of it in this plane if each
 * one has 16 rows of brightness, or as many bytes as 4 of these for a color. */
#define VP8_SAMPLE ((uint32_t) any_stored)
#define VP8_PLANE_ROWS(d) PRODUCT((d)->room, (d)->rows.stride)
#define VP8_IN_PLANES(d) (VP8_SAMPLE < 24 * VP8_PLANE_ROWS(d))
#define VP8_OF_BRIGHTNESS(d) (VP8_SAMPLE < 16 * VP8_PLANE_ROWS(d))
#define VP8_PLANE_OF_SAMPLE(d) (VP8_OF_BRIGHTNESS(d) ? 0 : VP8_SAMPLE < 20 * VP8_PLANE_ROWS(d) ? 16 * VP8_PLANE_ROWS(d) : 20 * VP8_PLANE_ROWS(d))
#define VP8_BYTES_OF_ROWS(d, n) ((VP8_OF_BRIGHTNESS(d) ? 16 : 4) * PRODUCT(n, (d)->rows.stride))
/* It's in the rows that are in memory and before row `next`. */
#define VP8_IN_ROWS(d, next) (VP8_IN_PLANES(d) && VP8_SAMPLE - VP8_PLANE_OF_SAMPLE(d) < VP8_BYTES_OF_ROWS(d, (next) - (d)->first))
/* It is finished: the edges of later macroblocks only reach into the last eight rows of brightness, or four of each color. */
#define VP8_FINISHED(d, next) (VP8_IN_ROWS(d, next) && \
	VP8_SAMPLE - VP8_PLANE_OF_SAMPLE(d) + (VP8_OF_BRIGHTNESS(d) ? 8 : 2) * (d)->rows.stride < VP8_BYTES_OF_ROWS(d, (next) - (d)->first))
/* So many rows of macroblocks go away before the next one gets room. */
#define VP8_ROWS_GONE(d) ((d)->next - (d)->first < (d)->room ? 0 : (d)->next - (d)->first - (d)->kept - 1)
/* Where any_stored was before that. This is only asked for the rows that stay. */
#define VP8_SAMPLE_BEFORE(d) (VP8_ROWS_GONE(d) == 0 ? VP8_SAMPLE : VP8_SAMPLE - VP8_PLANE_OF_SAMPLE(d) < VP8_BYTES_OF_ROWS(d, (d)->kept + 1) ? VP8_SAMPLE + VP8_BYTES_OF_ROWS(d, VP8_ROWS_GONE(d)) : 0)
/* The same for one move of all planes: whether any_stored is in one of the rows that move, and how far it comes */
#define VP8_IN_PLANE(first, size) (VP8_SAMPLE >= (first) && VP8_SAMPLE - (first) < (size))
#define VP8_MOVES(plane, size) (VP8_IN_PLANE(0, 16 * (size)) || VP8_IN_PLANE(16 * (plane), 4 * (size)) || VP8_IN_PLANE(20 * (plane), 4 * (size)))
#define VP8_MOVE_SIZE(size, from) ((VP8_SAMPLE < 16 * (size) ? 16 : 4) * (from))
#define VP8_SAMPLE_IN(d) (d)->planes[VP8_IN_PLANES(d) ? VP8_SAMPLE : 0]
#define VP8_MOVED_SAMPLE(d) (d)->planes[VP8_IN_PLANES(d) ? VP8_SAMPLE_BEFORE(d) : 0]
/* A finished sample is as it was at `first`. */
#define VP8_FINISHED_STAY(d, first) (!VP8_FINISHED(d, (d)->next) || VP8_SAMPLE_IN(d) == first(VP8_SAMPLE_IN(d)))

/* What the picture has to have at any_stored: `came` is from before the rows moved, and `value` is what moving them or put_smoothed() has left there.
 * Nobody else may change a sample, also of a row that isn't finished. */
static struct {
	int came, value;
	uint32_t at;                 /* its place, or 0 if it isn't in the planes */
} said_stored;
#define VP8_STORED(d) (said_stored.at == (VP8_IN_PLANES(d) ? VP8_SAMPLE : 0) && VP8_SAMPLE_IN(d) == said_stored.value)

static void
vp8_says_stored(const Vp8Reader *d)
{
	said_stored.value = VP8_SAMPLE_IN(d);
}

static void
vp8_says_placed(const Vp8Reader *d)
{
	said_placed++;
	vp8_says_stored(d);
}

/* The call that puts the next macroblock into the picture. It starts from all samples that the calls before have left there,
 * and nothing can come between it and the note of what it leaves. */
#define VP8_PLACES(d, call) do { \
	__CPROVER_assert(VP8_STORED(d), "nothing else has changed a sample"); \
	call; \
	vp8_says_placed(d); \
} while (0)

/* The rows that stay are in memory. The promises need this fact about products before the rows move. */
static void
vp8_says_moved(const Vp8Reader *d)
{
	const int gone = VP8_ROWS_GONE(d);
	if (gone)
		inside(gone, d->kept + 1, d->room, d->rows.stride);
	(void) product(d->room, d->rows.stride);
	said_stored.at = VP8_IN_PLANES(d) ? VP8_SAMPLE : 0;
	said_stored.came = VP8_MOVED_SAMPLE(d);
}
