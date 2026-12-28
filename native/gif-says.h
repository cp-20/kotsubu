/* What the proofs of gif-reader.c know about the file and about one pixel. The compiler sees nothing of
 * it: these functions and variables only exist for CBMC. See proofs/memory/gif.h for what they say. */
#pragma once
#include "lines.h"
#include "marks.h"

/* What the proofs compare with. The compiler sees nothing of it. */
#if defined(CBMC) || defined(LZW_SAYS)
#include "proofs/memory/gif.h"
#else
#define walk_file(data, size) ((void) 0)
#define walk_begin(data, size) ((void) 0)
#define walk_block(data, size) ((void) 0)
#define walk_part(data, size) ((void) 0)
#define walk_end(data, size) ((void) 0)
#endif
#ifdef CBMC
#include "proofs/memory/gif-canvas.h"
#else
#define walk_codes() ((void) 0)
#endif
anything(any_color);

#define GIF_VARIABLES , whole(palette), LZW_VARIABLES, whole(&walk), whole(&seen), whole(&spot)
#define GIF_FOLLOWS , spot.now, spot.kept
/* The walk went through this file. */
#define GIF_WALKED(data, size) WALK_FILE(data, size)
/* In promises: the file may be damaged, or the walk through it comes to the next block at the place
 * where the reader goes on. It has read all images in front of that. */
#define WALK_LOST (walk.status == WALK_DAMAGED)
#define WALK_USUAL(c) ((c).transparent == -1 && (c).after == AFTER_KEEP && (c).delay == 10)
#define GIF_NEXT(g, data, size) (WALK_LOST || (walk.status == WALK_BLOCK && !walk.scans && walk.at == (uint32_t) (g)->position && WALK_USUAL(walk.control) && seen.read == walk.images && \
	WALK_TABLE(walk) && (g)->colors == walk.colors && \
	whichever(any_color, COLORS, (g)->global[any_color] == WALK_ENTRY(data, (uint32_t) (size), walk.table, walk.colors, any_color, (g)->pixels == GIF_RGBA))))
/* A new reader begins with the first image, and each call reads the next one, with its time. */
#define GIF_AT_START (WALK_LOST || walk.images == 0)
#define GIF_ONE_MORE (WALK_LOST || walk.images == before(walk.images) + 1)
#define GIF_TIMED(frame) (WALK_LOST || (frame)->delay == walk.image.control.delay)
/* It only fails for a damaged file. */
#define GIF_FAILS(g, data, size) (WALK_LOST || REFUSED(g, data, size))
/* The pixel of the canvas is that of the definition. What changed has a mark. */
#define GIF_CHANGED(g, changed) (!FOLLOWED(g) || CHANGE_MARKED(g, changed))
/* The first image without a canvas, and its rows */
#define GIF_FIRST(g) (!FOLLOWED(g) || (HAS_COLOR(g) && g->written == g->header.pixels))
#define GIF_DRAWN(g, y, row) (!FOLLOWED(g) || (y) != any_row || ((const uint32_t *) (row))[any_column] == seen.color)
#define WALK_TABLE(s) ((s).table <= 13 && (s).colors >= 2 && (s).colors <= 256)

/* The next image has what the walk knows. One without pixels has no place. */
#define KNOWN_AFTER(own) ((own).after >= AFTER_KEEP && (own).after <= AFTER_RESTORE)
#define SAME_CONTROL(c, own) (KNOWN_AFTER(own) && (c).transparent == (own).transparent && (c).disposal == (own).after && (c).delay == (own).delay)
#define WALK_EMPTY (walk.image.w == 0 || walk.image.h == 0)
#define SAME_HEADER(head) (KNOWN_AFTER(walk.image.control) && (head).control.transparent == walk.image.control.transparent && (head).control.delay == walk.image.control.delay && \
	(head).colors == walk.image.colors && (head).bits == walk.image.bits && (uint32_t) (head).data == walk.image.data && !(head).interlace == !walk.image.interlaced && \
	(WALK_EMPTY ? (head).control.disposal == KEEP && (head).pixels == 0 && (head).rect.x == 0 && (head).rect.y == 0 && (head).rect.w == 0 && (head).rect.h == 0 : \
	(head).control.disposal == walk.image.control.after && (uint32_t) (head).rect.x == walk.image.x && (uint32_t) (head).rect.y == walk.image.y && \
	(uint32_t) (head).rect.w == walk.image.w && (uint32_t) (head).rect.h == walk.image.h))
/* Why a file can be refused. FromFile says that these are damaged. */
#define REFUSED(g, data, size) (walk.status == WALK_BLOCK ? (uint32_t) (size) < walk.at + 12 || ((data)[walk.at] != 0x21 && (data)[walk.at] != 0x2c) : \
	walk.image.x + walk.image.w > (uint32_t) (g)->width || walk.image.y + walk.image.h > (uint32_t) (g)->height || \
	walk.image.bits < 1 || walk.image.bits > 8 || walk.image.data >= (uint32_t) (size))

/* ---- Any pixel, for the proofs ----
 * A proof follows one pixel of the canvas. What is true for any one is true for all. */
#ifdef CBMC
static struct {
	uint32_t place;             /* in the canvas */
	uint32_t now, kept;         /* the pixel of the canvas, and of the saved one */
	uint32_t old, base, next;   /* the pixel of the canvas, of the one without the last frame, and of the next one */
	int lane;                   /* its column behind the pointers of a function, or not there */
	int done;                   /* It's the next one already. */
	int marked;                 /* and has its mark */
	int drawn;                  /* Its row of the canvas is drawn. */
	int here;                   /* The palette has its color. */
	int span;                   /* its first byte behind the pointers of a function */
} spot;
/* All that proofs know about video_color(): it gives the same word for the same color. Nobody ever writes
 * to this endless table, so what is true for it is true for the real words. */
static uint32_t video_words[__CPROVER_constant_infinity_uint];
#define gif_says_lane(by) ((void) (spot.lane += (by)))
#define gif_says_done(when) ((void) (spot.done = (when)))
#define gif_says_marked(when) ((void) (spot.marked = (when)))
#define gif_says_rows(when) ((void) (spot.drawn = (when)))
#define gif_says_empty() ((void) (spot.now = 0))
#define gif_says_saved() ((void) (spot.kept = spot.base))
#define gif_says_here(when) ((void) (spot.here = (when)))
#define gif_says_span(bytes) ((void) (spot.span = (bytes)))
#define gif_says_moved(by) ((void) (spot.span += (by)))
/* Row y is one of those that a function draws now. */
#define gif_says_row(g, y) ((void) (spot.lane = FOLLOWED(g) && (y) == any_row ? any_column : -1))
#define gif_says_place(g) gif_says_place_(g)
#define gif_says_sum(a, b, size) adds_up(a, b, (a) + (b), size)
/* CBMC takes the parts of an unknown vector for different numbers. Only this one counts. */
#define gif_says_words(v) ((void) ((v) = EXACT(4, w, (v).w[i])))
#define gif_says_bytes(v) ((void) ((v) = EXACT(16, b, (v).b[i])))
#else
#define gif_says_lane(by) ((void) 0)
#define gif_says_done(when) ((void) 0)
#define gif_says_marked(when) ((void) 0)
#define gif_says_rows(when) ((void) 0)
#define gif_says_span(bytes) ((void) 0)
#define gif_says_here(when) ((void) 0)
#define gif_says_moved(by) ((void) 0)
#define gif_says_row(g, y) ((void) 0)
#define gif_says_place(g) ((void) 0)
#define gif_says_words(v) ((void) 0)
#define gif_says_bytes(v) ((void) 0)
#define gif_says_color(g, data, size) ((void) 0)
#define gif_says_numbers(g, last) ((void) 0)
#define gif_says_image(g) ((void) 0)
#define gif_says_words_of(g) ((void) 0)
#define gif_says_kept(g) ((void) 0)
#define gif_says_empty() ((void) 0)
#define gif_says_saved() ((void) 0)
#define gif_says_apart(a, b, all, size) ((void) 0)
#define gif_says_sum(a, b, size) ((void) 0)
#endif

/* In promises: the pixel is on the canvas, and the file isn't damaged. */
#define IN_VIEW(g) (any_column >= 0 && any_column < (g)->width && any_row >= 0 && any_row < (g)->height)
#define FOLLOWED(g) (IN_VIEW(g) && !WALK_LOST)
#define HIT(r) (any_column >= (r).x && any_column < (r).x + (r).w && any_row >= (r).y && any_row < (r).y + (r).h)
#define PIXEL(g, block) (GIF_INDEXED(g) ? (block)[spot.place] : ((const uint32_t *) (block))[spot.place])
#define PIXEL_MARKED(g) MARKED((g)->marks + PRODUCT(any_row, MARK_WORDS((g)->width)), any_column)
#define AT_PLACE(g) (spot.place == PRODUCT(any_row, (g)->width) + (uint32_t) any_column && spot.place < (g)->count)
#define VIDEO(color) video_words[(uint32_t) (color)]
/* The word of a color in the palette of a canvas with indices: in one that may become BGRA, it's the color itself. */
#define WORD_OF(g, color) ((g)->pixels == GIF_SHARED ? (uint32_t) (color) : VIDEO(color))
/* What stands for a color in a canvas of each kind */
#define STANDS(g, value, color) ((g)->kind == GIF_COLORS ? (value) == (color) : (color) != 0 && ((g)->kind == GIF_WORDS ? (value) == VIDEO(color) : \
	(value) < COLORS && (g)->known[(value) & 255] == (color) && (g)->words[(value) & 255] == WORD_OF(g, color)))
/* What seen_index() changes */
#define SEEN_INDEX seen.read, seen.from, seen.color, seen.entry
/* The index of the pixel in the last image that was read, and its color. The second one is for the
 * palette of the canvas. */
#define FROM(g, r) (GIF_FRONT + PRODUCT(WALK_ROW(any_row - (r).y, (r).h, (g)->header.interlace), (r).w) + (uint32_t) (any_column - (r).x))
#define HAS_INDEX(g) (HIT((g)->header.rect) ? seen.from >= GIF_FRONT && seen.from == FROM(g, (g)->header.rect) && seen.from < GIF_FRONT + (g)->header.pixels && seen.entry == (g)->indices[seen.from] && \
	(seen.color == 0) == (seen.entry == (g)->header.control.transparent || (unsigned) seen.entry >= (g)->header.colors) : seen.color == 0)
#define FEW_BITS(g) ((g)->header.bits > 8 || seen.entry >> (g)->header.bits == 0)
#define ANY_ENTRY (seen.entry >= 0 && seen.entry < COLORS)
#define HAS_COLOR(g) (HAS_INDEX(g) && (!HIT((g)->header.rect) || palette[seen.entry] == seen.color))
#define HAS_ENTRY(g) (HAS_INDEX(g) && (!HIT((g)->header.rect) || ((g)->kind == GIF_COLORS ? palette[seen.entry] == seen.color : \
	(g)->kind == GIF_WORDS ? palette[seen.entry] == (seen.color ? VIDEO(seen.color) : 0) && (seen.color == 0 || VIDEO(seen.color) != 0) : \
	seen.entry == (g)->header.control.transparent || (seen.color != 0 && STANDS(g, seen.entry, seen.color)))))
/* All words are those of the colors. */
#define HAS_WORDS(g) ((g)->kind != GIF_INDICES || whichever(any_color, COLORS, (g)->words[any_color] == WORD_OF(g, (g)->known[any_color])))
/* Each pixel is only read here. Many places in memory cost the proofs a lot. */
#define HAS_PIXELS(g) (((g)->canvas_room == 0 || PIXEL(g, (g)->canvas) == spot.now) && ((g)->saved_room == 0 || PIXEL(g, (g)->saved) == spot.kept))
/* The last frame can be removed: the definition's screen without it is there. */
#define IN_SPAN(span, y) ((y) >= (span).start && (y) < (span).end)
#define CLEARED(g, last) ((g)->disposal == BACKGROUND && HIT(last))
#define HAS_BELOW(g, last) ((g)->disposal == PREVIOUS ? (g)->saved_room && STANDS(g, spot.kept, seen.below) && (HIT(last) || spot.kept == spot.now) : \
	seen.below == (CLEARED(g, last) ? 0 : seen.shown) && \
	((g)->saved_room == 0 || IN_SPAN((g)->stale, any_row) || (!CLEARED(g, last) && spot.kept == spot.now)))
/* Only a canvas for video or with shared colors has other numbers than colors. */
#define RIGHT_KIND(g) ((g)->pixels == GIF_VIDEO ? (g)->canvas_room == 0 || (g)->kind != GIF_COLORS : \
	(g)->pixels == GIF_SHARED ? (g)->canvas_room == 0 || (g)->kind == GIF_INDICES : (g)->kind == GIF_COLORS && !(g)->replaced)
/* Between two frames, the canvas shows what the definition says. */
#define HAS_SCREEN(g, last) (AT_PLACE(g) && HAS_PIXELS(g) && (!(g)->empty || seen.below == 0) && RIGHT_KIND(g) && ((g)->canvas_room ? \
	STANDS(g, spot.now, seen.shown) && HAS_BELOW(g, last) : \
	(g)->kind == GIF_COLORS && seen.shown == 0 && seen.below == 0 && (g)->empty && (g)->disposal <= KEEP))
/* A canvas without memory is a new one. */
#define NEW_OR_THERE(g) ((g)->canvas_room || (g)->kind == GIF_COLORS)
#define GIF_SEEN(g) (HAS_WORDS(g) && NEW_OR_THERE(g) && ALL_DRAWN && (!FOLLOWED(g) || HAS_SCREEN(g, (g)->header.rect)))
/* No image is missing on the canvas, or only the last one. */
#define ALL_DRAWN (WALK_LOST || seen.drawn == walk.images)
#define NEXT_TO_DRAW (WALK_LOST || (seen.read == walk.images && seen.drawn + 1 == walk.images))
/* The next frame can be drawn. If it replaces all of the canvas, that can have other colors. A canvas for
 * video has no transparent pixels. */
#define CAN_DRAW(g, last) (AT_PLACE(g) && HAS_PIXELS(g) && (!(g)->empty || seen.below == 0) && HAS_ENTRY(g) && \
	((g)->replaced ? (g)->kind == GIF_INDICES && seen.color != 0 && HIT((g)->header.rect) && ((g)->header.control.disposal != PREVIOUS || (g)->empty) : \
	(g)->canvas_room ? STANDS(g, spot.now, seen.shown) && HAS_BELOW(g, last) : \
	(g)->kind == GIF_COLORS && seen.shown == 0 && seen.below == 0 && (g)->empty && (g)->disposal <= KEEP) && \
	RIGHT_KIND(g) && ((g)->kind == GIF_COLORS || seen.below != 0 || (seen.color != 0 && ((g)->header.control.disposal != PREVIOUS || (g)->empty))))
/* The same in numbers of the canvas */
#define HAS_NUMBERS(g, last) (AT_PLACE(g) && ((g)->disposal == PREVIOUS && (g)->saved_room ? PIXEL(g, (g)->saved) == spot.base : spot.base == (CLEARED(g, last) ? 0 : spot.old)) && \
	(HIT((g)->header.rect) ? seen.from >= GIF_FRONT && seen.from == FROM(g, (g)->header.rect) && seen.from < GIF_FRONT + (g)->header.pixels && \
	seen.entry == (g)->indices[seen.from] && (GIF_INDEXED(g) ? spot.next == (seen.entry != (g)->header.control.transparent ? (uint32_t) seen.entry : spot.base) : \
	OVER(palette[seen.entry])) : spot.next == spot.base))
#define HAS_ROOM(outer, r) ((r).w == 0 || ((outer).x <= (r).x && (outer).y <= (r).y && (outer).x + (outer).w >= (r).x + (r).w && (outer).y + (outer).h >= (r).y + (r).h))
#define NO_COLOR(transparent) ((transparent) >= -1 && (transparent) <= 255 && ((transparent) < 0 || palette[transparent] == 0))

#define MARKED(marks, column) ((marks)[(column) / GROUP] >> (column) % GROUP & 1)
/* A pixel that is another one than before has a mark. */
#define CHANGE_MARKED(g, changed) (HIT(changed) && PIXEL_MARKED(g) || (!(g)->replaced && spot.old == spot.next))

#include "gif-reader.h"

#ifdef CBMC
/* These functions do nothing but change what the proofs know. */

/* One line is behind the other, and inside of all. */
#define IN_FRONT(a, b, size) ((size) <= PRODUCT(b, size) && PRODUCT(a, size) <= PRODUCT(b, size) - (size))
static void
gif_says_apart(uint32_t a, uint32_t b, uint32_t all, uint32_t size)
PROMISE(
	needs(all <= 1 << 14 && size <= 1 << 14)
	writes()
	gives(a >= b || b > all || IN_FRONT(a, b, size))
	gives(b >= a || a > all || IN_FRONT(b, a, size))
	gives(a >= all || IN_FRONT(a, all, size))
)
{
	(void) product(1, size);
	(void) product(all, size);
	if (a < all) {
		(void) product(a, size);
		(void) product(a + 1, size);
		adds_up(a, 1, a + 1, size);
		adds_up(a + 1, all - a - 1, all, size);
		(void) product(all - a - 1, size);
	}
	if (a < b && b <= all) {
		(void) product(a, size);
		(void) product(a + 1, size);
		adds_up(a, 1, a + 1, size);
		adds_up(a + 1, b - a - 1, b, size);
		(void) product(b, size);
		(void) product(b - a - 1, size);
	}
	if (b < a && a <= all) {
		(void) product(b, size);
		(void) product(b + 1, size);
		adds_up(b, 1, b + 1, size);
		adds_up(b + 1, a - b - 1, a, size);
		(void) product(a, size);
		(void) product(a - b - 1, size);
	}
}

/* Nothing is on the canvas of a new Gif. */
static void
gif_says_place_(const Gif *g)
{
	seen_begin();
	spot.place = IN_VIEW(g) ? line_start(any_row, g->height, g->width) + any_column : 0;
}

/* The indices of an image were read. Proof: choose; separate */
static void
gif_says_color(const Gif *g, const uint8_t *data, int size)
PROMISE(
	needs(GIF(g) && GIF_STATE(g) && size >= 0 && size <= GIF_LARGEST && object(data, size))
	needs(WALK_FILE(data, size))
	needs(WALK_LOST || (SAME_HEADER(g->header) && walk.image.table <= GIF_LARGEST && NO_COLOR(g->header.control.transparent)))
	needs(WALK_LOST || whichever(any_color, COLORS, palette[any_color] == WALK_COLOR(&walk, data, (uint32_t) size, any_color, g->pixels == GIF_RGBA)))
	needs(WALK_LOST || (seen.read + 1 == walk.images && (WALK_EMPTY || SEEN_DECODED(g->indices))))
	needs(choose(any_color, FOLLOWED(g) && HIT(g->header.rect) ? g->indices[FROM(g, g->header.rect)] : 0))
	writes(SEEN_INDEX, walk.status)
	gives(WALK_LOST || seen.read == walk.images)
	gives(ANY_ENTRY && (walk.status == before(walk.status) || WALK_LOST) && (!FOLLOWED(g) || (HAS_COLOR(g) && FEW_BITS(g))))
)
{
	const Rect r = g->header.rect;
	if (!WALK_LOST && HIT(r))
		(void) line_start(WALK_ROW(any_row - r.y, r.h, g->header.interlace), r.h, r.w);
	seen_index(g->indices, data, size, g->pixels == GIF_RGBA);
}

/* The numbers of the canvas before a frame is drawn */
static void
gif_says_numbers(const Gif *g, Rect last)
{
	if (!FOLLOWED(g))
		return;
	spot.old = spot.now;
	spot.base = g->disposal == PREVIOUS && g->saved_room ? spot.kept : CLEARED(g, last) ? 0 : spot.old;
	spot.next = spot.base;
	if (HIT(g->header.rect) && (g->kind == GIF_INDICES ? seen.entry != g->header.control.transparent : palette[seen.entry] != 0))
		spot.next = g->kind == GIF_INDICES ? (uint32_t) seen.entry : palette[seen.entry];
}

/* The canvas has words for its indices now. */
static void
gif_says_words_of(const Gif *g)
{
	spot.now = g->words[spot.now & 255];
	spot.kept = g->words[spot.kept & 255];
}

/* There is another saved canvas. */
static void
gif_says_kept(const Gif *g)
{
	if (IN_VIEW(g) && spot.place < g->count)
		spot.kept = PIXEL(g, g->saved);
}

/* The frame is drawn. */
static void
gif_says_image(const Gif *g)
{
	if (WALK_LOST)
		return;
	seen_image();
	if (IN_VIEW(g))
		spot.now = spot.next;
}
#endif

/* In promises: the pixel isn't in these columns. */
#define NOT_IN(x, end) (spot.lane < (x) || spot.lane >= (end))
/* The lane of a vector, from any column on */
#define LANE(v, column) (((column) & 3) == 0 ? (v).w[0] : ((column) & 3) == 1 ? (v).w[1] : ((column) & 3) == 2 ? (v).w[2] : (v).w[3])
/* What the pixel becomes: the color of its index, or what is below that. Without an index, that is always so. */
#define OVER(color) (spot.next == ((color) ? (color) : spot.base))
#define OVER_COLOR(index, x) OVER((index) ? palette[(index)[spot.lane - (x)]] : 0)
#define OVER_INDEX(index, x, transparent) (spot.next == ((index) && (index)[spot.lane - (x)] != (transparent) ? (index)[spot.lane - (x)] : spot.base))
/* Before and after a function that draws the pixels of these columns, which can be there already. Then a
 * row that is its own base has them, too. */
#define PIXEL_BEFORE(dst, under, x, end) (NOT_IN(x, end) || (spot.done ? (dst)[spot.lane] == spot.next : (dst)[spot.lane] == spot.old) && \
	((under)[spot.lane] == spot.base || (spot.done && (under)[spot.lane] == spot.next)))
#define PIXEL_AFTER(dst, marks, x, end) (NOT_IN(x, end) || ((dst)[spot.lane] == spot.next && (spot.done || spot.old == spot.next || MARKED(marks, spot.lane))))
/* A mark stays there if its word is one of these. */
#define STAYS_MARKED(marks, x, end) (!spot.marked || !NOT_IN(x, end) || spot.lane / GROUP < (x) / GROUP || spot.lane / GROUP >= MARK_WORDS(end) || spot.lane < 0 || MARKED(marks, spot.lane))
