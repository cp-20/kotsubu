/* What a GIF file says, for the proofs of ../../gif-reader.c.
 *
 * gif_says_block(), gif_says_more() and gif_says_last() are Walk.step() in ../Spec/GifPlaces.lean, and
 * gif_says_start() is Walk.start().
 * WALK_COLOR() and gif_says_drawn() are Pixel.draw(). The joined sub-blocks are in lzw.h.
 * lean.mjs translates these functions, and ../Spec/GifSame.lean proves that they are the
 * same. test/readers/gif.mjs compares them, too. */
#pragma once

enum { WALK_BLOCK, WALK_EXTENSION, WALK_IMAGE, WALK_ENDED, WALK_DAMAGED };
enum { AFTER_KEEP = 1, AFTER_CLEAR, AFTER_RESTORE };

typedef struct {
	int transparent, after;    /* no color is transparent if this is -1. */
	uint32_t delay;
} WalkControl;

typedef struct {
	int status;
	uint32_t at;               /* the next block or sub-block */
	uint32_t from;             /* the last block */
	uint32_t table, colors;    /* the global ones */
	WalkControl control;       /* for the next image */
	/* The last image. Place 0 stands for our own two colors. */
	struct {
		WalkControl control;
		uint32_t x, y, w, h;
		int interlaced;
		uint32_t table, colors, bits, data;
	} image;
	uint32_t images, plays;    /* that are complete, and how often they play */
	int scans;                 /* Somebody wants to know the plays. */
	/* The file, as numbers: its bytes begin here, and so many are there. */
	uint64_t data;
	uint32_t size;
} Walk;
static Walk walk;

/* The file ends with zeros. */
#define WALK_AT(f, size, i) ((i) < (size) ? (f)[i] : 0u)
#define WALK_TWO(f, size, i) (WALK_AT(f, size, i) + 256 * WALK_AT(f, size, (i) + 1))
#define WALK_COLORS(packed) (2u << (packed) % 8)
static const WalkControl walk_usual = { -1, AFTER_KEEP, 10 };

static void
gif_says_start(const uint8_t *f, uint32_t size)
{
	const uint32_t packed = WALK_AT(f, size, 10u);
	walk = (Walk) { .status = WALK_BLOCK, .at = 13, .colors = 2, .control = walk_usual, .plays = 1 };
	if (packed >= 128) {
		walk.at = 13 + 3 * WALK_COLORS(packed);
		walk.table = 13;
		walk.colors = WALK_COLORS(packed);
	}
	if (size < walk.at)
		walk.status = WALK_DAMAGED;
}

/* The eight characters before "2.0" or "1.0" */
#define WALK_NAME(p, a, b, c, d, e, f, g, h) ((p)[0] == a && (p)[1] == b && (p)[2] == c && (p)[3] == d && (p)[4] == e && (p)[5] == f && (p)[6] == g && (p)[7] == h)
#define WALK_LOOP(p) ((p)[9] == '.' && (p)[10] == '0' && ((p)[8] == '2' ? WALK_NAME(p, 'N', 'E', 'T', 'S', 'C', 'A', 'P', 'E') : \
	(p)[8] == '1' && WALK_NAME(p, 'A', 'N', 'I', 'M', 'E', 'X', 'T', 'S')))
/* Whether the extension with its label at this place says how often to play */
#define WALK_PLAYS(f, size, i) (WALK_AT(f, size, i) == 0xff && WALK_AT(f, size, (i) + 1) == 11 && (i) + 13 <= (size) && WALK_LOOP((f) + (i) + 2) && \
	WALK_AT(f, size, (i) + 13) == 3 && WALK_AT(f, size, (i) + 14) == 1)
#define WALK_TIMES(f, size, i) (WALK_TWO(f, size, (i) + 15) ? WALK_TWO(f, size, (i) + 15) + 1 : 0)

static int
walk_plays(const uint8_t *label, uint32_t rest)
{
	return WALK_PLAYS(label, rest, 0u);
}

/* A step for a sub-block with bytes, or for the end of the file */
static void
gif_says_more(const uint8_t *f, uint32_t size)
{
	const uint32_t i = walk.at;
	if (size <= i)
		walk.status = WALK_DAMAGED;
	else
		walk.at = i + 1 + f[i];
}

/* The sub-block without bytes is the last. Then an extension is complete, and can say how often to
 * play. Its label and what follows are here. In a valid file, it doesn't end inside of that. */
static void
gif_says_last(const uint8_t *label, uint32_t rest)
{
	if (walk.status == WALK_EXTENSION && walk_plays(label, rest)) {
		if (rest < 17) {
			walk.status = WALK_DAMAGED;
			return;
		}
		walk.plays = WALK_TIMES(label, rest, 0u);
	}
	walk.images += walk.status == WALK_IMAGE;
	walk.status = WALK_BLOCK;
	walk.at++;
}

static void
gif_says_block(const uint8_t *f, uint32_t size)
{
	const uint32_t i = walk.at;
	if (size <= i)
		walk.status = WALK_DAMAGED;
	else if (f[i] == 0x3b)
		walk.status = WALK_ENDED;
	else if (f[i] == 0x21) {
		const uint32_t label = WALK_AT(f, size, i + 1), packed = WALK_AT(f, size, i + 3);
		const int method = packed / 4 % 8;
		walk.status = WALK_EXTENSION;
		walk.from = i;
		walk.at = i + 2;
		if (label == 0xf9) {
			walk.control.transparent = packed % 2 ? (int) WALK_AT(f, size, i + 6) : -1;
			walk.control.after = method == 2 ? AFTER_CLEAR : method == 3 || method == 4 ? AFTER_RESTORE : AFTER_KEEP;
			walk.control.delay = WALK_TWO(f, size, i + 4);
		} else if (label < 0x80)
			walk.control = walk_usual;
	} else if (f[i] == 0x2c) {
		const uint32_t packed = WALK_AT(f, size, i + 9), behind = i + 10 + (packed >= 128 ? 3 * WALK_COLORS(packed) : 0);
		walk.status = WALK_IMAGE;
		walk.from = i;
		walk.at = behind + 1;
		walk.image.control = walk.control;
		walk.control = walk_usual;
		walk.image.x = WALK_TWO(f, size, i + 1);
		walk.image.y = WALK_TWO(f, size, i + 3);
		walk.image.w = WALK_TWO(f, size, i + 5);
		walk.image.h = WALK_TWO(f, size, i + 7);
		walk.image.interlaced = packed / 64 % 2;
		walk.image.table = packed >= 128 ? i + 10 : walk.table;
		walk.image.colors = packed >= 128 ? WALK_COLORS(packed) : walk.colors;
		walk.image.bits = WALK_AT(f, size, behind);
		walk.image.data = behind + 1;
	} else
		walk.status = WALK_DAMAGED;
}

/* ---- The walk of our reader ----
 * The reader calls these functions. Nobody else changes the variables, see lzw.h. */
#define WALK_WHERE(p) ((uint64_t) (p))
#define WALK_FILE(data_, size_) (walk.data == WALK_WHERE(data_) && walk.size == (uint32_t) (size_))

/* From now on, the steps read this file. It can have grown. */
static void
walk_file(const uint8_t *data, uint32_t size)
{
	walk.data = WALK_WHERE(data);
	walk.size = size;
}

static void
walk_begin(const uint8_t *data, uint32_t size)
{
	gif_says_start(data, size);
	walk_file(data, size);
}

/* A step for a block. The reader says which kind of a step comes next. */
static void
walk_block(const uint8_t *data, uint32_t size)
{
	__CPROVER_assert(WALK_FILE(data, size), "this is the file");
	__CPROVER_assert(walk.status == WALK_BLOCK || walk.status == WALK_DAMAGED, "a block is next");
	if (walk.status == WALK_BLOCK)
		gif_says_block(data, size);
}

/* A step for a sub-block that isn't the last */
static void
walk_part(const uint8_t *data, uint32_t size)
{
	__CPROVER_assert(WALK_FILE(data, size), "this is the file");
	if (walk.status == WALK_DAMAGED)
		return;
	__CPROVER_assert(walk.status == WALK_EXTENSION || walk.status == WALK_IMAGE, "a sub-block is next");
	__CPROVER_assert(size <= walk.at || data[walk.at], "it has bytes");
	gif_says_more(data, size);
}

/* A step for any sub-block, but without the plays. The reader of the frames doesn't need them. */
static void
walk_end(const uint8_t *data, uint32_t size)
{
	__CPROVER_assert(WALK_FILE(data, size), "this is the file");
	if (walk.status == WALK_DAMAGED)
		return;
	__CPROVER_assert(walk.status == WALK_EXTENSION || walk.status == WALK_IMAGE, "a sub-block is next");
	__CPROVER_assert(!walk.scans, "nobody wants the plays");
	if (size <= walk.at || data[walk.at])
		gif_says_more(data, size);
	else
		gif_says_last(data, 0);
}

#ifdef CBMC
/* A scan can begin before all of the file is there. The rest of the color table can follow later. */
static void
walk_scan(const uint8_t *data, uint32_t size)
{
	walk_begin(data, size);
	walk.status = WALK_BLOCK;
	walk.scans = 1;
}

/* A step for the last sub-block of an image */
static void
walk_end_image(const uint8_t *data, uint32_t size)
{
	__CPROVER_assert(WALK_FILE(data, size), "this is the file");
	if (walk.status == WALK_DAMAGED)
		return;
	__CPROVER_assert(walk.status == WALK_IMAGE && walk.at < size && !data[walk.at], "the last sub-block is next");
	gif_says_last(data, 0);
}

/* The same for an extension with its label at this place */
static void
walk_end_extension(const uint8_t *label, const uint8_t *data, uint32_t size)
{
	__CPROVER_assert(WALK_FILE(data, size), "this is the file");
	if (walk.status == WALK_DAMAGED)
		return;
	__CPROVER_assert(walk.status == WALK_EXTENSION && walk.at < size && !data[walk.at], "the last sub-block is next");
	__CPROVER_assert(walk.from < size && WALK_WHERE(label) == walk.data + walk.from + 1, "this is the label");
	gif_says_last(label, size - walk.from - 1);
}

/* Whether the image that comes next counts with this place in the sum of all frames, and whether it is taken away before
 * another one is drawn. An image without pixels counts like one pixel that stays. */
static int
gif_says_counts(const uint8_t *f, uint32_t size, int x, int y, int w, int h, int gone)
{
	const uint32_t i = walk.at, across = WALK_TWO(f, size, i + 5), down = WALK_TWO(f, size, i + 7);
	return across == 0 || down == 0 ? x == 0 && y == 0 && w == 1 && h == 1 && gone == 0 :
		x == (int) WALK_TWO(f, size, i + 1) && y == (int) WALK_TWO(f, size, i + 3) && w == (int) across && h == (int) down &&
		(gone == 0) == (walk.control.after == AFTER_KEEP);
}

/* A valid file never has a control extension without any data. The scan doesn't look at the bytes behind it, but a
 * step does. */
static void
walk_scan_block(const uint8_t *data, uint32_t size)
{
	walk_block(data, size);
	if (walk.status == WALK_EXTENSION && WALK_AT(data, size, walk.from + 1) == 0xf9 && WALK_AT(data, size, walk.from + 2) == 0)
		walk.status = WALK_DAMAGED;
}
#endif

/* ---- A pixel of the screen ---- */

/* The row of the data that belongs to row y of an image */
#define WALK_ROW(y, h, interlaced) (!(interlaced) ? (y) : (y) % 8 == 0 ? (y) / 8 : (y) % 8 == 4 ? ((h) + 7) / 8 + (y) / 8 : \
	(y) % 4 == 2 ? ((h) + 7) / 8 + ((h) + 3) / 8 + (y) / 4 : ((h) + 7) / 8 + ((h) + 3) / 8 + ((h) + 1) / 4 + (y) / 2)

/* An entry of the color table at a place: blue, green, red and 255, or red first in the canvas
 * for some callers */
#define WALK_RGB(f, size, i, rgba) (0xff000000 + 256 * WALK_AT(f, size, (i) + 1) + \
	((rgba) ? WALK_AT(f, size, i) + 65536 * WALK_AT(f, size, (i) + 2) : 65536 * WALK_AT(f, size, i) + WALK_AT(f, size, (i) + 2)))
#define WALK_ENTRY(f, size, table, colors, index, rgba) ((colors) <= (uint32_t) (index) ? 0 : (table) ? WALK_RGB(f, size, (table) + 3 * (uint32_t) (index), rgba) : \
	(index) ? 0xffffffff : 0xff000000)
/* The color of an index, or 0 if it's transparent */
#define WALK_COLOR(s, f, size, index, rgba) ((int) (index) == (s)->image.control.transparent ? 0 : \
	WALK_ENTRY(f, size, (s)->image.table, (s)->image.colors, index, rgba))

/* Any pixel, what somebody sees there, and what the next image is drawn on */
typedef struct {
	uint32_t shown, below;
	/* The place of its index in the data of the last image, this index, and its color, or 0. gif-canvas.h
	 * remembers them until the image is drawn. */
	uint32_t from;
	int entry;
	uint32_t color;
	/* So many images have been read, and drawn. gif-canvas.h counts them. */
	uint32_t read, drawn;
} Seen;
static Seen seen;

static int
walk_has(uint32_t x, uint32_t y)
{
	return walk.image.x <= x && x < walk.image.x + walk.image.w && walk.image.y <= y && y < walk.image.y + walk.image.h;
}

/* The place of its index in the data */
static uint32_t
walk_index(uint32_t x, uint32_t y)
{
	return WALK_ROW(y - walk.image.y, walk.image.h, walk.image.interlaced) * walk.image.w + (x - walk.image.x);
}

/* `color` is the one of an image there, or 0. */
static void
gif_says_drawn(int inside, uint32_t color)
{
	const int after = walk.image.control.after;
	const uint32_t below = seen.below;
	seen.shown = color ? color : below;
	seen.below = after == AFTER_KEEP ? seen.shown : after == AFTER_RESTORE ? below : inside ? 0 : seen.shown;
}
