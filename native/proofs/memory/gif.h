/* What a GIF file says, for the proofs of ../../gif-reader.c.
 *
 * gif_says() is Walk.step() in ../Spec/GifPlaces.lean, line by line, and gif_says_start() is
 * Walk.start(). The plays have a function of their own, because the reader of the frames doesn't
 * need them. WALK_COLOR() and gif_says_drawn() are Pixel.draw(). The joined sub-blocks are in
 * lzw.h. test/readers/gif.mjs compares both programs. */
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
	/* The file, as numbers: its bytes begin here, and so many are there. */
	uint64_t data;
	uint32_t size;
} Walk;

/* The file ends with zeros. */
#define WALK_AT(f, size, i) ((i) < (size) ? (f)[i] : 0u)
#define WALK_TWO(f, size, i) (WALK_AT(f, size, i) + 256 * WALK_AT(f, size, (i) + 1))
#define WALK_COLORS(packed) (2u << (packed) % 8)
static const WalkControl walk_usual = { -1, AFTER_KEEP, 10 };

static void
gif_says_start(Walk *s, const uint8_t *f, uint32_t size)
{
	const uint32_t packed = WALK_AT(f, size, 10u);
	*s = (Walk) { .status = WALK_BLOCK, .at = 13, .colors = 2, .control = walk_usual, .plays = 1 };
	if (packed >= 128) {
		s->at = 13 + 3 * WALK_COLORS(packed);
		s->table = 13;
		s->colors = WALK_COLORS(packed);
	}
	if (size < s->at)
		s->status = WALK_DAMAGED;
}

/* The eight characters before "2.0" or "1.0" */
#define WALK_NAME(p, a, b, c, d, e, f, g, h) ((p)[0] == a && (p)[1] == b && (p)[2] == c && (p)[3] == d && (p)[4] == e && (p)[5] == f && (p)[6] == g && (p)[7] == h)
#define WALK_LOOP(p) ((p)[9] == '.' && (p)[10] == '0' && ((p)[8] == '2' ? WALK_NAME(p, 'N', 'E', 'T', 'S', 'C', 'A', 'P', 'E') : \
	(p)[8] == '1' && WALK_NAME(p, 'A', 'N', 'I', 'M', 'E', 'X', 'T', 'S')))
/* Whether the extension with its label at this place says how often to play */
#define WALK_PLAYS(f, size, i) (WALK_AT(f, size, i) == 0xff && WALK_AT(f, size, (i) + 1) == 11 && (i) + 13 <= (size) && WALK_LOOP((f) + (i) + 2) && \
	WALK_AT(f, size, (i) + 13) == 3 && WALK_AT(f, size, (i) + 14) == 1)
#define WALK_TIMES(f, size, i) (WALK_TWO(f, size, (i) + 15) ? WALK_TWO(f, size, (i) + 15) + 1 : 0)

/* The plays after the next step */
static void
gif_says_plays(Walk *s, const uint8_t *f, uint32_t size)
{
	const uint32_t i = s->at;
	if (s->status == WALK_BLOCK && WALK_AT(f, size, i) == 0x21 && WALK_PLAYS(f, size, i + 1))
		s->plays = WALK_TIMES(f, size, i + 1);
}

/* A step for a sub-block. The one without bytes is the last. */
static void
gif_says_part(Walk *s, const uint8_t *f, uint32_t size)
{
	const uint32_t i = s->at;
	if (s->status == WALK_DAMAGED)
		return;
	if (size <= i)
		s->status = WALK_DAMAGED;
	else if (f[i])
		s->at = i + 1 + f[i];
	else {
		s->images += s->status == WALK_IMAGE;
		s->status = WALK_BLOCK;
		s->at = i + 1;
	}
}

static void
gif_says(Walk *s, const uint8_t *f, uint32_t size)
{
	const uint32_t i = s->at;
	if (s->status == WALK_ENDED || s->status == WALK_DAMAGED)
		return;
	if (s->status != WALK_BLOCK)
		gif_says_part(s, f, size);
	else if (size <= i)
		s->status = WALK_DAMAGED;
	else if (f[i] == 0x3b)
		s->status = WALK_ENDED;
	else if (f[i] == 0x21) {
		const uint32_t label = WALK_AT(f, size, i + 1), packed = WALK_AT(f, size, i + 3);
		const int method = packed / 4 % 8;
		s->status = WALK_EXTENSION;
		s->at = i + 2;
		if (label == 0xf9) {
			s->control.transparent = packed % 2 ? (int) WALK_AT(f, size, i + 6) : -1;
			s->control.after = method == 2 ? AFTER_CLEAR : method == 3 || method == 4 ? AFTER_RESTORE : AFTER_KEEP;
			s->control.delay = WALK_TWO(f, size, i + 4);
		} else if (label < 0x80)
			s->control = walk_usual;
	} else if (f[i] == 0x2c) {
		const uint32_t packed = WALK_AT(f, size, i + 9), behind = i + 10 + (packed >= 128 ? 3 * WALK_COLORS(packed) : 0);
		s->status = WALK_IMAGE;
		s->at = behind + 1;
		s->image.control = s->control;
		s->control = walk_usual;
		s->image.x = WALK_TWO(f, size, i + 1);
		s->image.y = WALK_TWO(f, size, i + 3);
		s->image.w = WALK_TWO(f, size, i + 5);
		s->image.h = WALK_TWO(f, size, i + 7);
		s->image.interlaced = packed / 64 % 2;
		s->image.table = packed >= 128 ? i + 10 : s->table;
		s->image.colors = packed >= 128 ? WALK_COLORS(packed) : s->colors;
		s->image.bits = WALK_AT(f, size, behind);
		s->image.data = behind + 1;
	} else
		s->status = WALK_DAMAGED;
}

/* ---- The walk of our reader ----
 * The reader calls these functions. Nobody else changes the variables, see lzw.h. */
static Walk walk;
static uint32_t walk_from;     /* the block in front of walk.at, for the scan in gif.c */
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
	gif_says_start(&walk, data, size);
	walk_file(data, size);
}

static void
walk_step(const uint8_t *data, uint32_t size)
{
	__CPROVER_assert(WALK_FILE(data, size), "this is the file");
	gif_says(&walk, data, size);
}

/* A step for a sub-block */
static void
walk_part(const uint8_t *data, uint32_t size)
{
	__CPROVER_assert(WALK_FILE(data, size), "this is the file");
	gif_says_part(&walk, data, size);
}

#ifdef CBMC
/* A scan can begin before all of the file is there. The rest of the color table can follow later. */
static void
walk_scan(const uint8_t *data, uint32_t size)
{
	walk_begin(data, size);
	walk.status = WALK_BLOCK;
}

/* A step for a block, whose place is still known behind it */
static void
walk_block(const uint8_t *data, uint32_t size)
{
	walk_from = walk.at;
	walk_step(data, size);
}

/* The plays of an extension that is complete. gif_says_plays() looks for them where the extension
 * begins, but the bytes are the same. These are the ones from its label on. If the file ends inside
 * of the plays, the next steps would find that. */
static void
walk_plays(const uint8_t *label, uint32_t size)
{
	if (walk.status == WALK_DAMAGED)
		return;
	__CPROVER_assert(WALK_WHERE(label) == walk.data + walk_from + 1 && size == walk.size - walk_from - 1, "this is the label");
	if (!WALK_PLAYS(label, size, 0u))
		return;
	walk.plays = WALK_TIMES(label, size, 0u);
	if (size < 17)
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

static int
walk_has(const Walk *s, uint32_t x, uint32_t y)
{
	return s->image.x <= x && x < s->image.x + s->image.w && s->image.y <= y && y < s->image.y + s->image.h;
}

/* The place of its index in the data */
static uint32_t
walk_index(const Walk *s, uint32_t x, uint32_t y)
{
	return WALK_ROW(y - s->image.y, s->image.h, s->image.interlaced) * s->image.w + (x - s->image.x);
}

/* `color` is the one of an image there, or 0. */
static void
gif_says_drawn(Seen *s, const Walk *walk, int inside, uint32_t color)
{
	const int after = walk->image.control.after;
	const uint32_t below = s->below;
	s->shown = color ? color : below;
	s->below = after == AFTER_KEEP ? s->shown : after == AFTER_RESTORE ? below : inside ? 0 : s->shown;
}
