#include <stdlib.h>
#include <string.h>
#include "gif-lzw.h"
#include "planned.h"
#include "simd.h"

/* For the last frame that was read, as BGRA or as words if the canvas has
 * these. A transparent color is zero. Its place is constant, because look_up()
 * needs less time then. */
static uint32_t palette[256] __attribute__((aligned(16)));

enum {
	COLORS = 256,
	KEEP = 1, BACKGROUND = 2, PREVIOUS = 3,
	GROUP = 16,                /* pixels with one word of marks */
};
#include "gif-says.h"
_Static_assert(COLORS == GIF_PALETTE && GIF_MORE == LZW_ROOM && GIF_FRONT == LZW_FRONT, "these are the same");

/* Without such an extension */
static const Control usual = { -1, KEEP, 10 };

static unsigned
little(const uint8_t *p)
{
	return p[0] | p[1] << 8;
}

/* Eleven characters */
static int
same_text(const uint8_t *p, const char *text)
{
	int same = 1;
	for (int i = 0; i < 11; i++)
		same &= p[i] == text[i];
	return same;
}

int
gif_plays(const uint8_t *p, size_t size)
{
	if (size < 17 || p[0] != 255 || p[1] != 11 || p[13] != 3 || p[14] != 1 || !(same_text(p + 2, "NETSCAPE2.0") || same_text(p + 2, "ANIMEXTS1.0")))
		return -1;
	/* The file counts the repetitions after the first play. */
	unsigned repeats = little(p + 15);
	return repeats ? repeats + 1 : 0;
}

/* Some files use 4 for "restore to previous". */
static int
disposal_of(uint8_t flags)
{
	const int value = flags >> 2 & 7;
	return value == PREVIOUS || value == 4 ? PREVIOUS : value == BACKGROUND ? BACKGROUND : KEEP;
}

int
gif_disposal(const uint8_t *p, size_t size)
{
	/* A block with text is a graphic, too. The control was for it, and not for the next image. */
	if (size && p[0] < 0x80)
		return GIF_STAYS;
	if (size < 3 || p[0] != 0xf9)
		return GIF_SAYS_NOTHING;
	const int disposal = disposal_of(p[2]);
	return disposal == PREVIOUS ? GIF_RESTORES : disposal == BACKGROUND ? GIF_CLEARS : GIF_STAYS;
}

STEP void
read_colors(uint32_t *colors, const uint8_t *rgb, unsigned count, int rgba)
PROMISE(
	needs(count <= COLORS && object(colors, 4 * COLORS) && object(rgb, 3 * count))
	writes(bytes(colors, 4 * COLORS))
	gives(whichever(any_color, COLORS, colors[any_color] == (any_color < (int) count ? WALK_RGB(rgb, 3 * count, 3 * (uint32_t) any_color, rgba) : 0)))
)
{
	for (unsigned i = 0; i < count; i++)
	LOOP(
		writes(i, bytes(colors, 4 * COLORS))
		keeps(i <= count && whichever(any_color, (int) i, colors[any_color] == WALK_RGB(rgb, 3 * count, 3 * (uint32_t) any_color, rgba)))
		lessens(count - i)
	)
	{
		const uint8_t *const p = rgb + 3 * i;
		colors[i] = 0xff000000 | p[1] << 8 | (rgba ? p[0] | p[2] << 16 : p[2] | p[0] << 16);
	}
	memset(colors + count, 0, (COLORS - count) * 4);
}

Gif *
gif_new(const uint8_t *data, size_t size, int w, int h, GifPixels pixels)
{
	const int rgba = pixels == GIF_RGBA || pixels == GIF_SHARED_RGBA;
	const uint32_t count = product(h, w);
	(void) product(h, MARK_WORDS(w));
	(void) product(0, 0);
	Gif *const g = calloc(1, planned_constant(sizeof(*g), PLAN_GIF));
	if (!g)
		return NULL;
	*g = (Gif) { .width = w, .height = h, .file_w = w, .file_h = h, .count = count, .colors = 2, .pixels = pixels == GIF_SHARED_RGBA ? GIF_SHARED : pixels, .rgba = rgba, .empty = 1, .position = 13 };
	walk_begin(data, size);
	const unsigned colors = size >= 13 && data[10] & 128 ? 2 << (data[10] & 7) : 0;
	if (colors && size >= 13 + 3 * colors) {
		g->colors = colors;
		read_colors(g->global, data + 13, colors, rgba);
		g->position += 3 * colors;
	}
	else {
		static const uint8_t two[] = { 0, 0, 0, 255, 255, 255 };
		read_colors(g->global, two, 2, rgba);
	}
	g->indices = malloc(planned(GIF_FRONT + count + GIF_MORE, PLAN_GIF_INDICES(count)));
	if (!g->indices) {
		gif_free(g);
		return NULL;
	}
	gif_says_place(g);
	return g;
}

int
gif_part(Gif *g, int file_w, int file_h, int left, int top)
{
	/* A frame can have as many pixels as the canvas in the file. */
	const uint32_t count = product(file_h, file_w);
	free(g->indices);
	g->indices = malloc(planned(GIF_FRONT + count + GIF_MORE, PLAN_GIF_INDICES(count)));
	g->file_w = file_w;
	g->file_h = file_h;
	g->left = left;
	g->top = top;
	return g->indices != NULL;
}

void
gif_free(Gif *g)
{
	if (!g)
		return;
	free(g->indices);
	free(g->marks);
	free(g->canvas);
	free(g->line);
	free(g->saved);
	free(g);
}

/* The canvas and what every frame needs with it. Without enough memory, there
 * is nothing of it. */
static int
reserve_canvas(Gif *g)
PROMISE(
	GIF_NEEDS(g)
	needs(g->pixels != GIF_SHARED || g->kind == GIF_INDICES)
	needs(!g->reserved)
	writes(spot.now, g->reserved, g->canvas_room, pointer(g->line), pointer(g->marks), pointer(g->canvas), heap)
	GIF_GIVES(g)
	gives(returned == 0 || (returned == 413 && heap_can_fail))
	gives(returned || g->canvas_room)
	gives(returned || (spot.now == 0 && (spot.place >= g->count || PIXEL(g, g->canvas) == 0)))
)
{
	const uint32_t room = GIF_BYTES(g) + GIF_BEHIND;
	exchanged(g->height, MARK_WORDS(g->width));
	uint8_t *const canvas = calloc(1, planned(room, PLAN_GIF_CANVAS(g->count))), *const line = malloc(planned(4 * g->width, PLAN_GIF_LINE(g->width)));
	uint16_t *const marks = malloc(planned(2 * product(g->height, MARK_WORDS(g->width)) + 16, PLAN_GIF_MARKS(g->width, g->height)));
	if (!canvas || !line || !marks) {
		free(canvas);
		free(line);
		free(marks);
		return 413;
	}
	g->canvas = canvas;
	g->canvas_room = room;
	g->line = line;
	g->marks = marks;
	g->reserved = 1;
	gif_says_empty();
	return 0;
}

static int
reserve_saved(Gif *g)
PROMISE(
	GIF_NEEDS(g)
	needs(g->canvas_room && !g->saved_room)
	writes(spot.kept, g->saved_room, g->stale, pointer(g->saved), heap)
	GIF_GIVES(g)
	gives(returned || (g->stale.start == 0 && g->stale.end == g->height && (!IN_VIEW(g) || spot.place >= g->count || PIXEL(g, g->saved) == spot.kept)))
	gives(returned == 0 || (returned == 413 && heap_can_fail))
	gives(returned || g->saved_room)
)
{
	const uint32_t room = GIF_BYTES(g);
	uint8_t *const saved = malloc(planned(room, PLAN_GIF_CANVAS(g->count)));
	if (!saved)
		return 413;
	g->saved = saved;
	g->saved_room = room;
	g->stale = (Span) { 0, g->height };
	gif_says_kept(g);
	return 0;
}

int
gif_reserve(Gif *g, int restores)
{
	const int status = g->reserved ? 0 : reserve_canvas(g);
	return status || !restores || g->saved_room ? status : reserve_saved(g);
}

/* ---- Rows ---- */

/* Interlaced data has every eighth row first, then more and more of those in
 * between. This is where to find a row of the picture. */
static int
data_row(int y, int height, int interlace)
PROMISE(needs(height >= 1 && height <= MOST_SAMPLES && y >= 0 && y < height) writes() gives(returned == WALK_ROW(y, height, interlace) && returned < height))
{
	if (!interlace)
		return y;
	int before = 0;
	for (int pass = 0; pass < 4; pass++)
	LOOP(
		writes(pass, before)
		keeps(pass >= 0 && pass <= 4 && before == (pass > 0 ? (height + 7) / 8 : 0) + (pass > 1 ? (height + 3) / 8 : 0) + (pass > 2 ? (height + 1) / 4 : 0))
		keeps((pass < 1 || y % 8 != 0) && (pass < 2 || y % 8 != 4) && (pass < 3 || y % 4 != 2) && pass < 4)
		lessens(4 - pass)
	)
	{
		/* Every eighth row, those in the middle of them, and so on */
		const int step = pass ? 16 >> pass : 8, start = pass ? 8 >> pass : 0;
		if (y % step == start)
			/* There are never more. This is what makes sure of it. */
			return between(0, before + y / step, height - 1);
		before += (height + step - 1 - start) / step;
	}
	return y;
}

/* The pixels of the frame in row y of the canvas: where they are in g->indices,
 * and how many there are in the file */
static Span
row_indices(const Gif *g, int y)
PROMISE(
	needs(GIF(g) && GIF_STATE(g) && y >= 0 && y < g->height)
	writes()
	gives(returned.start >= 0 && returned.start <= returned.end && returned.end <= GIF_FRONT + g->count && returned.end - returned.start <= g->header.rect.w)
	gives(!FOLLOWED(g) || y != any_row || g->written != g->header.pixels || (y >= g->header.rect.y && y < g->header.rect.y + g->header.rect.h ?
		returned.end - returned.start == g->header.rect.w &&
		(uint32_t) returned.start == GIF_FRONT + PRODUCT(WALK_ROW(y - g->header.rect.y, g->header.rect.h, g->header.interlace), g->header.rect.w) :
		returned.end == returned.start))
)
{
	const Rect r = g->header.rect;
	if (y < r.y || y >= r.y + r.h)
		return (Span) { 0 };
	const Header *const h = &g->header;
	const uint32_t at = line_start(data_row(y - r.y + h->top, h->file_h, h->interlace), h->file_h, h->file_w) + h->left;
	if (at >= g->written)
		return (Span) { 0 };
	const uint32_t left = g->written - at;
	return (Span) { GIF_FRONT + at, GIF_FRONT + at + (left < (uint32_t) r.w ? left : (uint32_t) r.w) };
}

/* Four pixels */
INLINE vec
look_up(uint32_t indices)
PROMISE(writes() gives(LANE(returned, spot.lane) == palette[indices >> 8 * (spot.lane & 3) & 255]))
{
#define COLOR(byte) ((const char *) palette + (((byte) ? indices >> (8 * (byte) - 2) : indices << 2) & 0x3fc))
	vec colors = wasm_v128_load32_zero(COLOR(0));
	colors = wasm_v128_load32_lane(COLOR(1), colors, 1);
	colors = wasm_v128_load32_lane(COLOR(2), colors, 2);
	return wasm_v128_load32_lane(COLOR(3), colors, 3);
#undef COLOR
}

/* The colors of the indices in a lane of a vector */
#define LOOK_UP(indices, lane) look_up((uint32_t) wasm_i32x4_extract_lane(indices, lane))

/* Transparent colors show the pixels below them. */
INLINE vec
blend(vec colors, vec base)
PROMISE(writes() gives(LANE(returned, spot.lane) == (LANE(colors, spot.lane) ? LANE(colors, spot.lane) : LANE(base, spot.lane))))
{
	vec below = wasm_v128_and(base, wasm_i32x4_eq(colors, wasm_i32x4_const_splat(0)));
	IN_ORDER(below);
	return wasm_v128_or(colors, below);
}

/* Store 16 pixels, and return their marks. Proof: values */
INLINE unsigned
put_group(uint32_t *dst, vec a, vec b, vec c, vec d)
PROMISE(
	needs(object(dst, 4 * GROUP))
	needs(NOT_IN(0, GROUP) || ((spot.done || dst[spot.lane] == spot.old) && spot.next == (spot.lane < 4 ? LANE(a, spot.lane) : spot.lane < 8 ? LANE(b, spot.lane) : spot.lane < 12 ? LANE(c, spot.lane) : LANE(d, spot.lane))))
	writes(bytes(dst, 4 * GROUP))
	gives(returned <= 0xffff)
	gives(NOT_IN(0, GROUP) || dst[spot.lane] == spot.next)
	gives(NOT_IN(0, GROUP) || spot.done || spot.old == spot.next || (returned >> spot.lane & 1))
)
{
	gif_says_words(a);
	gif_says_words(b);
	gif_says_words(c);
	gif_says_words(d);
	const vec old3 = wasm_v128_load(dst + 12), old0 = wasm_v128_load(dst);
	const vec old1 = wasm_v128_load(dst + 4), old2 = wasm_v128_load(dst + 8);
	const vec low = wasm_i16x8_narrow_i32x4(wasm_i32x4_eq(a, old0), wasm_i32x4_eq(b, old1));
	const vec high = wasm_i16x8_narrow_i32x4(wasm_i32x4_eq(c, old2), wasm_i32x4_eq(d, old3));
	wasm_v128_store(dst + 12, d);
	wasm_v128_store(dst, a);
	wasm_v128_store(dst + 4, b);
	wasm_v128_store(dst + 8, c);
	return wasm_i8x16_bitmask(wasm_i8x16_narrow_i16x8(low, high)) ^ 0xffff;
}

/* What functions write that draw these columns of a row */
#define ROW_WRITES(dst, x, end, marks) bytes((dst) + (x), sizeof(*(dst)) * ((end) - (x))), bytes((marks) + (x) / GROUP, 2 * (MARK_WORDS(end) - (x) / GROUP))
/* The promise of a function which writes row `dst` of a canvas from x to `end`,
 * and marks what changed. base is the same row without the last frame, which can
 * be that row itself. */
#define ON_ROW(dst, base, x, end, bytes_, marks) \
	needs(spot.lane >= -1 && spot.lane < MOST_SAMPLES && (x) >= 0 && (x) <= (end) && (end) <= MOST_SAMPLES && object(dst, (bytes_) * (end)) && object(marks, 2 * MARK_WORDS(end))) \
	needs(points(base, dst) || object(base, (bytes_) * (end))) \
	needs(PIXEL_BEFORE(dst, base, x, end) && STAYS_MARKED(marks, x, end)) \
	writes(ROW_WRITES(dst, x, end, marks)) \
	gives(PIXEL_AFTER(dst, marks, x, end) && STAYS_MARKED(marks, x, end))
#define ON_GROUPS(dst, base, groups, bytes_, marks) \
	needs((groups) >= 1 && (groups) <= MOST_SAMPLES / GROUP && object(dst, (bytes_) * GROUP * (groups)) && object(marks, 2 * (groups))) \
	needs(points(base, dst) || object(base, (bytes_) * GROUP * (groups))) \
	needs(!spot.done && spot.lane >= -MOST_SAMPLES && spot.lane < MOST_SAMPLES && PIXEL_BEFORE(dst, base, 0, GROUP * (groups))) \
	writes(bytes(dst, (bytes_) * GROUP * (groups)), bytes(marks, 2 * (groups))) \
	gives(PIXEL_AFTER(dst, marks, 0, GROUP * (groups)))

#define ALL_BYTES(v, x) ((v).b[0] == (x) && (v).b[1] == (x) && (v).b[2] == (x) && (v).b[3] == (x) && (v).b[4] == (x) && (v).b[5] == (x) && (v).b[6] == (x) && (v).b[7] == (x) && \
	(v).b[8] == (x) && (v).b[9] == (x) && (v).b[10] == (x) && (v).b[11] == (x) && (v).b[12] == (x) && (v).b[13] == (x) && (v).b[14] == (x) && (v).b[15] == (x))
/* This is 64. If CBMC knew it, a loop that changes 64 bytes would need much more memory: it would look at each of them. */
#define FOUR_GROUPS (PRODUCT(4, GROUP) == 4 * GROUP)
/* In promises: what 16 pixels need, and what they give. Marks are in the number that is returned. */
#define ON_GROUP(dst, base, bytes_, room) \
	needs(object(dst, (bytes_) * GROUP) && FOUR_GROUPS) \
	needs(points(base, dst) || object(base, (bytes_) * GROUP)) \
	needs(PIXEL_BEFORE(dst, base, 0, GROUP)) \
	writes(bytes(dst, room)) \
	gives(returned <= 0xffff && (NOT_IN(0, GROUP) || ((dst)[spot.lane] == spot.next && (spot.done || spot.old == spot.next || (returned >> spot.lane & 1)))))

/* One group of draw_colors(). `hidden` and `all` come from the transparent color. */
INLINE unsigned
draw_colors_group(uint32_t *dst, const uint32_t *base, const uint8_t *index, int transparent, vec hidden, int all, const int in_place)
PROMISE(
	ON_GROUP(dst, base, 4, PRODUCT(4, GROUP))
	needs(object(index, GROUP) && !in_place == (base != dst) && !spot.done)
	needs(transparent >= -1 && transparent <= 255 && (transparent < 0 || palette[transparent] == 0))
	needs(ALL_BYTES(hidden, (uint8_t) transparent) && all == (transparent >= 0 ? 0xffff : 0x10000))
	needs(NOT_IN(0, GROUP) || OVER_COLOR(index, 0))
)
{
	(void) transparent;
	gif_says_bytes(hidden);
	const vec indices = wasm_v128_load(index);
	const int nothing = (int) wasm_i8x16_bitmask(wasm_i8x16_eq(indices, hidden)) == all;
	if (nothing && in_place)
		return 0;
	vec c0, c1, c2, c3;
	if (nothing)
		c0 = c1 = c2 = c3 = wasm_i32x4_const_splat(0);
	else if (wasm_i8x16_bitmask(wasm_i8x16_eq(indices, wasm_i8x16_splat(*index))) == 0xffff)
		c0 = c1 = c2 = c3 = wasm_i32x4_splat(palette[*index]);
	else {
		c0 = LOOK_UP(indices, 0);
		c1 = LOOK_UP(indices, 1);
		c2 = LOOK_UP(indices, 2);
		c3 = LOOK_UP(indices, 3);
	}
	if (in_place) {
		const vec old3 = wasm_v128_load(dst + 12), old0 = wasm_v128_load(dst);
		const vec old1 = wasm_v128_load(dst + 4), old2 = wasm_v128_load(dst + 8);
		c0 = blend(c0, old0);
		c1 = blend(c1, old1);
		c2 = blend(c2, old2);
		c3 = blend(c3, old3);
	}
	else {
		c3 = blend(c3, wasm_v128_load(base + 12));
		c0 = blend(c0, wasm_v128_load(base));
		c1 = blend(c1, wasm_v128_load(base + 4));
		c2 = blend(c2, wasm_v128_load(base + 8));
	}
	return put_group(dst, c0, c1, c2, c3);
}

/* Draw groups of 16 pixels over a row of the canvas. base is the same row
 * without the last frame, which stays if they are the same. */
INLINE void
draw_colors(uint32_t *dst, const uint32_t *base, const uint8_t *index, int groups, uint16_t *marks, int transparent, const int in_place)
PROMISE(
	ON_GROUPS(dst, base, groups, 4, marks)
	needs(object(index, GROUP * groups) && !in_place == (base != dst))
	needs(transparent >= -1 && transparent <= 255 && (transparent < 0 || palette[transparent] == 0))
	needs(NOT_IN(0, GROUP * groups) || OVER_COLOR(index, 0))
	writes(spot.lane)
	gives(spot.lane == before(spot.lane))
)
{
	(void) product(4, GROUP);
	const vec hidden = wasm_i8x16_splat(transparent);
	/* No bits at all if there is no transparent color. */
	const int all = transparent >= 0 ? 0xffff : 0x10000;
	WALKS(dst);
	WALKS(base);
	WALKS(index);
	WALKS(marks);
#ifdef CBMC
	const int first = groups;
#define SO_MANY (first - groups)
#endif
/* The row from its start on, after n groups */
#define SO_FAR(n) (NOT_IN(0, GROUP * entered(groups)) || (spot.lane < GROUP * (n) ? dst_began[spot.lane] == spot.next && \
		(spot.old == spot.next || MARKED(marks_began, spot.lane)) : dst_began[spot.lane] == spot.old && base_began[spot.lane] == spot.base))
#define WALKED_ALL(n) (WALKED(dst, 4 * GROUP * (n)) && WALKED(base, 4 * GROUP * (n)) && WALKED(index, GROUP * (n)) && WALKED(marks, 2 * (n)))
	for (; groups > 0; groups--, dst += GROUP, base += GROUP, index += GROUP, marks++)
	LOOP(
		writes(groups, dst, base, index, marks, whole(dst), whole(marks), spot.lane)
		keeps(spot.lane == entered(spot.lane))
		keeps(groups >= 0 && groups <= entered(groups) && WALKED_ALL(entered(groups) - groups))
		keeps(SO_FAR(entered(groups) - groups))
		lessens(groups)
	)
	{
		AGAIN(dst);
		AGAIN(base);
		AGAIN(index);
		AGAIN(marks);
		gif_says_lane(-GROUP * SO_MANY);
		*marks = draw_colors_group(dst, base, index, transparent, hidden, all, in_place);
		gif_says_lane(GROUP * SO_MANY);
	}
#undef SO_MANY
#undef WALKED_ALL
#undef SO_FAR
}

/* Add the marks of 16 pixels from any column on. */
INLINE void
add_marks(uint16_t *marks, int x, unsigned bits)
{
	marks[x / GROUP] |= bits << x % GROUP;
	if (x % GROUP)
		marks[x / GROUP + 1] |= bits >> (GROUP - x % GROUP);
}

INLINE unsigned
draw_group(uint32_t *dst, const uint32_t *base, const uint8_t *index)
PROMISE(ON_GROUP(dst, base, 4, PRODUCT(4, GROUP)) needs(object(index, GROUP) && (NOT_IN(0, GROUP) || OVER_COLOR(index, 0))))
{
	const vec indices = wasm_v128_load(index);
	const vec a = blend(LOOK_UP(indices, 0), wasm_v128_load(base)), b = blend(LOOK_UP(indices, 1), wasm_v128_load(base + 4));
	const vec c = blend(LOOK_UP(indices, 2), wasm_v128_load(base + 8)), d = blend(LOOK_UP(indices, 3), wasm_v128_load(base + 12));
	return put_group(dst, a, b, c, d);
}

/* The same for 16 of the n pixels from some column on. */
INLINE unsigned
draw_some(uint32_t *dst, const uint32_t *base, const uint8_t *index, int x, int n)
PROMISE(
	needs(n >= GROUP && n <= MOST_SAMPLES && x >= 0 && x <= n - GROUP && object(dst, 4 * n) && object(index, n) && spot.lane >= -MOST_SAMPLES && spot.lane < MOST_SAMPLES)
	needs(points(base, dst) || object(base, 4 * n))
	needs(PIXEL_BEFORE(dst, base, 0, n) && (NOT_IN(0, n) || OVER_COLOR(index, 0)))
	writes(bytes(dst, 4 * n), spot.lane)
	gives(spot.lane == before(spot.lane) && returned <= 0xffff)
	gives(NOT_IN(0, n) || dst[spot.lane] == (spot.done || !NOT_IN(x, x + GROUP) ? spot.next : spot.old))
	gives(NOT_IN(x, x + GROUP) || spot.done || spot.old == spot.next || (returned >> (spot.lane - x) & 1))
)
{
	(void) product(n > 0 ? 4 : 0, GROUP);
	gif_says_lane(-x);
	const unsigned marks = draw_group(dst + x, base + x, index + x);
	gif_says_lane(x);
	return marks;
}

/* The group of the pixel is drawn already. */
#define IN_GROUPS(x, end) (spot.lane >= ((x) + GROUP - 1) / GROUP * GROUP && spot.lane < (end) / GROUP * GROUP)
/* Draw the first and the last 16 of these pixels, if there are some before or behind the
 * groups. Those that belong to a group are the same already, so they get no marks. */
STEP void
draw_ends(uint32_t *row, const uint32_t *base, const uint8_t *index, int x, int end, uint16_t *marks)
PROMISE(
	ON_ROW(row, base, x, end, 4, marks)
	needs(end - x >= GROUP && object(index, end - x) && !spot.done == !IN_GROUPS(x, end))
	writes(spot.lane, spot.done)
	gives(spot.lane == before(spot.lane) && !spot.done == !before(spot.done))
	needs(NOT_IN(x, end) || (OVER_COLOR(index, x) && (!spot.done || spot.old == spot.next || MARKED(marks, spot.lane))))
	gives(NOT_IN(x, end) || spot.old == spot.next || MARKED(marks, spot.lane))
)
{
	const int last = end - GROUP;
	if (x % GROUP) {
		gif_says_lane(-x);
		const unsigned bits = draw_some(row + x, base + x, index, 0, end - x);
		gif_says_lane(x);
		add_marks(marks, x, bits);
		gif_says_done(IN_GROUPS(x, end) || !NOT_IN(x, x + GROUP));
	}
	if (end % GROUP) {
		gif_says_lane(-x);
		const unsigned bits = draw_some(row + x, base + x, index, last - x, end - x);
		gif_says_lane(x);
		add_marks(marks, last, bits);
	}
	gif_says_done(IN_GROUPS(x, end));
}

STEP void
draw_groups(uint32_t *dst, const uint8_t *index, int groups, uint16_t *marks, int transparent)
{
	draw_colors(dst, dst, index, groups, marks, transparent, 1);
}

STEP void
draw_groups_over(uint32_t *dst, const uint32_t *base, const uint8_t *index, int groups, uint16_t *marks, int transparent)
{
	draw_colors(dst, base, index, groups, marks, transparent, 0);
}

INLINE unsigned
restore_group(uint32_t *dst, const uint32_t *base)
PROMISE(ON_GROUP(dst, base, 4, PRODUCT(4, GROUP)) needs(!spot.done && (NOT_IN(0, GROUP) || spot.next == spot.base)))
{
	const vec b3 = wasm_v128_load(base + 12), b0 = wasm_v128_load(base), b1 = wasm_v128_load(base + 4), b2 = wasm_v128_load(base + 8);
	return put_group(dst, b0, b1, b2, b3);
}

STEP void
restore_groups(uint32_t *dst, const uint32_t *base, int groups, uint16_t *marks)
PROMISE(ON_GROUPS(dst, base, groups, 4, marks) needs(NOT_IN(0, GROUP * groups) || spot.next == spot.base) writes(spot.lane) gives(spot.lane == before(spot.lane)))
{
	(void) product(4, GROUP);
	for (int i = 0; i < groups; i++)
	LOOP(
		writes(i, spot.lane, whole(dst), whole(marks))
		keeps(i >= 0 && i <= groups && spot.lane == entered(spot.lane))
		keeps(NOT_IN(0, GROUP * i) || (dst[spot.lane] == spot.next && (spot.old == spot.next || MARKED(marks, spot.lane))))
		keeps(NOT_IN(GROUP * i, GROUP * groups) || PIXEL_BEFORE(dst, base, 0, GROUP * groups))
		lessens(groups - i)
	)
	{
		gif_says_lane(-GROUP * i);
		marks[i] = restore_group(dst + GROUP * i, base + GROUP * i);
		gif_says_lane(GROUP * i);
	}
}

/* The same for any pixels of a row, from column x to `end`. Without an index
 * for each, they are not part of the frame. Proof: parts 3 */
static void
draw_pixels(uint32_t *row, const uint32_t *base, const uint8_t *index, int x, int end, uint16_t *marks)
PROMISE(
	ON_ROW(row, base, x, end, 4, marks)
	needs(missing(index) || object(index, end - x))
	needs(!spot.done && (NOT_IN(x, end) || OVER_COLOR(index, x)))
)
{
	for (int i = 0; i < end - x; i++)
	LOOP(
		writes(i, ROW_WRITES(row, x, end, marks))
		keeps(i >= 0 && i <= end - x && STAYS_MARKED(marks, x, end))
		keeps(PIXEL_AFTER(row, marks, x, x + i) && (NOT_IN(x + i, end) || PIXEL_BEFORE(row, base, x, end)))
		lessens(end - x - i)
	)
	{
		const int at = x + i;
		const uint32_t color = index ? palette[index[i]] : 0, new = color ? color : base[at];
		marks[at / GROUP] |= (new != row[at]) << at % GROUP;
		row[at] = new;
	}
}

/* 16 pixels or more */
INLINE void
draw_wide_part(uint32_t *row, const uint32_t *base, const uint8_t *index, int x, int end, uint16_t *marks, int transparent)
PROMISE(
	ON_ROW(row, base, x, end, 4, marks)
	needs(end - x >= GROUP && object(index, end - x) && transparent >= -1 && transparent <= 255 && (transparent < 0 || palette[transparent] == 0))
	needs(!spot.done && (NOT_IN(x, end) || OVER_COLOR(index, x)))
	writes(spot.lane, spot.done)
	gives(spot.lane == before(spot.lane) && !spot.done)
)
{
	const int first = (x + GROUP - 1) / GROUP, groups = end / GROUP - first, start = GROUP * first;
	gif_says_lane(-start);
	if (groups > 0 && row == base)
		draw_groups(row + start, index + (start - x), groups, marks + first, transparent);
	else if (groups > 0)
		draw_groups_over(row + start, base + start, index + (start - x), groups, marks + first, transparent);
	gif_says_lane(start);
	gif_says_done(IN_GROUPS(x, end));
	draw_ends(row, base, index, x, end, marks);
	gif_says_done(0);
}

/* Columns without the frame. There are whole groups in them. */
INLINE void
restore_part(uint32_t *row, const uint32_t *base, int x, int end, uint16_t *marks)
PROMISE(
	ON_ROW(row, base, x, end, 4, marks)
	needs((x + GROUP - 1) / GROUP < end / GROUP && !spot.done && (NOT_IN(x, end) || spot.next == spot.base))
	writes(spot.lane)
	gives(spot.lane == before(spot.lane))
)
{
	const int first = (x + GROUP - 1) / GROUP, groups = end / GROUP - first, start = GROUP * first, stop = GROUP * (first + groups);
	draw_pixels(row, base, NULL, x, start, marks);
	gif_says_lane(-start);
	restore_groups(row + start, base + start, groups, marks + first);
	gif_says_lane(start);
	draw_pixels(row, base, NULL, stop, end, marks);
}

static void
draw_frame_part(uint32_t *row, const uint32_t *base, const uint8_t *index, Span columns, uint16_t *marks, int transparent)
PROMISE(
	ON_ROW(row, base, columns.start, columns.end, 4, marks)
	needs(missing(index) || object(index, columns.end - columns.start))
	needs(transparent >= -1 && transparent <= 255 && (transparent < 0 || palette[transparent] == 0))
	needs(!spot.done && (NOT_IN(columns.start, columns.end) || OVER_COLOR(index, columns.start)))
	writes(spot.lane, spot.done)
	gives(spot.lane == before(spot.lane) && !spot.done)
)
{
	const int x = columns.start, end = columns.end, first = (x + GROUP - 1) / GROUP, groups = end / GROUP - first;
	if (!index && row == base)
		return;
	if (index && end - x >= GROUP)
		draw_wide_part(row, base, index, x, end, marks, transparent);
	else if (index || groups <= 0)
		draw_pixels(row, base, index, x, end, marks);
	else
		restore_part(row, base, x, end, marks);
}

/* ---- Rows of bytes ---- */

/* In promises: `color` and `any` are HIDING(transparent). */
#define HIDES(color, any, transparent) (ALL_BYTES(color, (uint8_t) (transparent)) && ALL_BYTES(any, (transparent) >= 0 ? 255 : 0))
/* Proof: bytewise */
INLINE unsigned
draw_index_group(uint8_t *dst, const uint8_t *base, const uint8_t *index, vec color, vec any, int transparent)
PROMISE(
	ON_GROUP(dst, base, 1, GROUP)
	needs(object(index, GROUP) && transparent >= -1 && transparent <= 255 && HIDES(color, any, transparent))
	needs(NOT_IN(0, GROUP) || OVER_INDEX(index, 0, transparent))
)
{
	(void) transparent;
	gif_says_bytes(color);
	gif_says_bytes(any);
	const vec indices = wasm_v128_load(index), hidden = wasm_v128_and(wasm_i8x16_eq(indices, color), any);
	const vec new = wasm_v128_or(wasm_v128_andnot(indices, hidden), wasm_v128_and(wasm_v128_load(base), hidden));
	const unsigned marks = wasm_i8x16_bitmask(wasm_i8x16_eq(new, wasm_v128_load(dst))) ^ 0xffff;
	wasm_v128_store(dst, new);
	return marks;
}

/* Have all of these 64 pixels the same color? */
INLINE int
all_equal(const uint8_t *index, vec color)
{
	const vec a = wasm_v128_load(index), b = wasm_v128_load(index + 16), c = wasm_v128_load(index + 32), d = wasm_v128_load(index + 48);
	return wasm_i8x16_all_true(wasm_v128_and(wasm_v128_and(wasm_i8x16_eq(a, color), wasm_i8x16_eq(b, color)),
		wasm_v128_and(wasm_i8x16_eq(c, color), wasm_i8x16_eq(d, color))));
}

/* What hides the pixels of a transparent color, if there is one */
#define HIDING(transparent) const vec color = wasm_i8x16_splat(transparent), any = wasm_i8x16_splat((transparent) >= 0 ? -1 : 0)

/* Four groups, which are often transparent. */
INLINE void
draw_four_groups(uint8_t *dst, const uint8_t *base, const uint8_t *index, uint16_t *marks, vec color, vec any, int transparent, int in_place)
PROMISE(
	needs(object(dst, 4 * GROUP) && object(index, 4 * GROUP) && object(marks, 8) && transparent >= -1 && transparent <= 255 && HIDES(color, any, transparent))
	needs(points(base, dst) || object(base, 4 * GROUP))
	needs((!in_place || (base == dst && transparent >= 0)) && !spot.done && spot.lane >= -2 * MOST_SAMPLES && spot.lane < MOST_SAMPLES)
	needs(PIXEL_BEFORE(dst, base, 0, 4 * GROUP) && (NOT_IN(0, 4 * GROUP) || OVER_INDEX(index, 0, transparent)))
	needs(FOUR_GROUPS)
	writes(bytes(dst, PRODUCT(4, GROUP)), bytes(marks, 8), spot.lane)
	gives(PIXEL_AFTER(dst, marks, 0, 4 * GROUP) && spot.lane == before(spot.lane))
)
{
	gif_says_bytes(color);
	if (in_place && all_equal(index, color)) {
		wasm_v128_store64_lane(marks, wasm_i32x4_const_splat(0), 0);
		return;
	}
#define DRAW(k) do { \
		gif_says_lane(-GROUP * (k)); \
		marks[k] = draw_index_group(dst + GROUP * (k), base + GROUP * (k), index + GROUP * (k), color, any, transparent); \
		gif_says_lane(GROUP * (k)); \
	} while (0)
	DRAW(0);
	DRAW(1);
	DRAW(2);
	DRAW(3);
#undef DRAW
}

/* Like draw_colors(), for a canvas with an index for each pixel. Many frames are mostly
 * transparent, in long runs. Proof: parts 3 */
STEP void
draw_indices(uint8_t *dst, const uint8_t *base, const uint8_t *index, int groups, uint16_t *marks, int transparent)
PROMISE(
	ON_GROUPS(dst, base, groups, 1, marks)
	needs(object(index, GROUP * groups) && transparent >= -1 && transparent <= 255)
	needs(NOT_IN(0, GROUP * groups) || OVER_INDEX(index, 0, transparent))
	writes(spot.lane)
	gives(spot.lane == before(spot.lane))
)
{
	(void) product(4, GROUP);
	HIDING(transparent);
	const int in_place = base == dst && transparent >= 0;
	int i = 0;
#define GROUPS_DRAWN LOOP( \
		writes(i, spot.lane, whole(dst), whole(marks)) \
		keeps(i >= 0 && i <= groups && spot.lane == entered(spot.lane)) \
		keeps(NOT_IN(0, GROUP * i) || (dst[spot.lane] == spot.next && (spot.old == spot.next || MARKED(marks, spot.lane)))) \
		keeps(NOT_IN(GROUP * i, GROUP * groups) || PIXEL_BEFORE(dst, base, 0, GROUP * groups)) \
		lessens(groups - i) \
	)
	for (; i + 4 <= groups; i += 4)
	GROUPS_DRAWN
	{
		gif_says_lane(-GROUP * i);
		draw_four_groups(dst + GROUP * i, base + GROUP * i, index + GROUP * i, marks + i, color, any, transparent, in_place);
		gif_says_lane(GROUP * i);
	}
	for (; i < groups; i++)
	GROUPS_DRAWN
	{
		gif_says_lane(-GROUP * i);
		marks[i] = draw_index_group(dst + GROUP * i, base + GROUP * i, index + GROUP * i, color, any, transparent);
		gif_says_lane(GROUP * i);
	}
#undef GROUPS_DRAWN
}

/* Like draw_ends(). */
STEP void
draw_index_ends(uint8_t *row, const uint8_t *base, const uint8_t *index, int x, int end, uint16_t *marks, int transparent)
PROMISE(
	ON_ROW(row, base, x, end, 1, marks)
	needs(end - x >= GROUP && object(index, end - x) && !spot.done == !IN_GROUPS(x, end) && transparent >= -1 && transparent <= 255)
	needs(NOT_IN(x, end) || (OVER_INDEX(index, x, transparent) && (!spot.done || spot.old == spot.next || MARKED(marks, spot.lane))))
	gives(NOT_IN(x, end) || spot.old == spot.next || MARKED(marks, spot.lane))
	writes(spot.lane, spot.done)
	gives(spot.lane == before(spot.lane) && !spot.done == !before(spot.done))
)
{
	(void) product(4, GROUP);
	HIDING(transparent);
	const int last = end - GROUP;
	if (x % GROUP) {
		gif_says_lane(-x);
		const unsigned bits = draw_index_group(row + x, base + x, index, color, any, transparent);
		gif_says_lane(x);
		add_marks(marks, x, bits);
		gif_says_done(IN_GROUPS(x, end) || !NOT_IN(x, x + GROUP));
	}
	if (end % GROUP) {
		gif_says_lane(-last);
		const unsigned bits = draw_index_group(row + last, base + last, index + (last - x), color, any, transparent);
		gif_says_lane(last);
		add_marks(marks, last, bits);
	}
	gif_says_done(IN_GROUPS(x, end));
}

/* Proof: separate */
static void
draw_single_indices(uint8_t *row, const uint8_t *base, const uint8_t *index, int x, int end, uint16_t *marks, int transparent)
PROMISE(
	ON_ROW(row, base, x, end, 1, marks)
	needs(missing(index) || object(index, end - x))
	needs(!spot.done && (NOT_IN(x, end) || OVER_INDEX(index, x, transparent)))
)
{
	for (int i = 0; i < end - x; i++)
	LOOP(
		writes(i, ROW_WRITES(row, x, end, marks))
		keeps(i >= 0 && i <= end - x && STAYS_MARKED(marks, x, end))
		keeps(PIXEL_AFTER(row, marks, x, x + i) && (NOT_IN(x + i, end) || PIXEL_BEFORE(row, base, x, end)))
		lessens(end - x - i)
	)
	{
		const int at = x + i;
		const uint8_t new = !index || index[i] == transparent ? base[at] : index[i];
		marks[at / GROUP] |= (new != row[at]) << at % GROUP;
		row[at] = new;
	}
}

/* Proof: bytewise */
INLINE unsigned
restore_index_group(uint8_t *dst, const uint8_t *base)
PROMISE(ON_GROUP(dst, base, 1, GROUP) needs(!spot.done && (NOT_IN(0, GROUP) || spot.next == spot.base)))
{
	const vec new = wasm_v128_load(base);
	const unsigned marks = wasm_i8x16_bitmask(wasm_i8x16_eq(new, wasm_v128_load(dst))) ^ 0xffff;
	wasm_v128_store(dst, new);
	return marks;
}

/* The row becomes the one below, where the frame has no pixels. */
STEP void
restore_indices(uint8_t *dst, const uint8_t *base, int groups, uint16_t *marks)
PROMISE(ON_GROUPS(dst, base, groups, 1, marks) needs(NOT_IN(0, GROUP * groups) || spot.next == spot.base) writes(spot.lane) gives(spot.lane == before(spot.lane)))
{
	(void) product(4, GROUP);
	for (int i = 0; i < groups; i++)
	LOOP(
		writes(i, spot.lane, whole(dst), whole(marks))
		keeps(i >= 0 && i <= groups && spot.lane == entered(spot.lane))
		keeps(NOT_IN(0, GROUP * i) || (dst[spot.lane] == spot.next && (spot.old == spot.next || MARKED(marks, spot.lane))))
		keeps(NOT_IN(GROUP * i, GROUP * groups) || PIXEL_BEFORE(dst, base, 0, GROUP * groups))
		lessens(groups - i)
	)
	{
		gif_says_lane(-GROUP * i);
		marks[i] = restore_index_group(dst + GROUP * i, base + GROUP * i);
		gif_says_lane(GROUP * i);
	}
}

INLINE void
draw_wide_indices(uint8_t *row, const uint8_t *base, const uint8_t *index, int x, int end, uint16_t *marks, int transparent)
PROMISE(
	ON_ROW(row, base, x, end, 1, marks)
	needs(end - x >= GROUP && object(index, end - x) && transparent >= -1 && transparent <= 255)
	needs(!spot.done && (NOT_IN(x, end) || OVER_INDEX(index, x, transparent)))
	writes(spot.lane, spot.done)
	gives(spot.lane == before(spot.lane) && !spot.done)
)
{
	const int first = (x + GROUP - 1) / GROUP, groups = end / GROUP - first, start = GROUP * first;
	gif_says_lane(-start);
	if (groups > 0)
		draw_indices(row + start, base + start, index + (start - x), groups, marks + first, transparent);
	gif_says_lane(start);
	gif_says_done(IN_GROUPS(x, end));
	draw_index_ends(row, base, index, x, end, marks, transparent);
	gif_says_done(0);
}

INLINE void
restore_part_indices(uint8_t *row, const uint8_t *base, int x, int end, uint16_t *marks)
PROMISE(
	ON_ROW(row, base, x, end, 1, marks)
	needs((x + GROUP - 1) / GROUP < end / GROUP && !spot.done && (NOT_IN(x, end) || spot.next == spot.base))
	writes(spot.lane)
	gives(spot.lane == before(spot.lane))
)
{
	const int first = (x + GROUP - 1) / GROUP, groups = end / GROUP - first, start = GROUP * first, stop = GROUP * (first + groups);
	draw_single_indices(row, base, NULL, x, start, marks, -1);
	gif_says_lane(-start);
	restore_indices(row + start, base + start, groups, marks + first);
	gif_says_lane(start);
	draw_single_indices(row, base, NULL, stop, end, marks, -1);
}

static void
draw_part_indices(uint8_t *row, const uint8_t *base, const uint8_t *index, Span columns, uint16_t *marks, int transparent)
PROMISE(
	ON_ROW(row, base, columns.start, columns.end, 1, marks)
	needs(missing(index) || object(index, columns.end - columns.start))
	needs(transparent >= -1 && transparent <= 255)
	needs(!spot.done && (NOT_IN(columns.start, columns.end) || OVER_INDEX(index, columns.start, transparent)))
	writes(spot.lane, spot.done)
	gives(spot.lane == before(spot.lane) && !spot.done)
)
{
	const int x = columns.start, end = columns.end, first = (x + GROUP - 1) / GROUP, groups = end / GROUP - first;
	if (!index && row == base)
		return;
	if (index && end - x >= GROUP)
		draw_wide_indices(row, base, index, x, end, marks, transparent);
	else if (index || groups <= 0)
		draw_single_indices(row, base, index, x, end, marks, transparent);
	else
		restore_part_indices(row, base, x, end, marks);
}

/* ---- Frames ---- */

#define IN_PARTS (walk.status == WALK_EXTENSION || walk.status == WALK_IMAGE)
/* Behind the sub-blocks from a place on */
static int
skip_blocks(const uint8_t *data, int size, int at)
PROMISE(
	needs(size >= 0 && size <= GIF_LARGEST && object(data, size) && at >= 0 && at <= GIF_LARGEST + 2)
	needs(WALK_FILE(data, size) && (WALK_LOST || (IN_PARTS && walk.at == (uint32_t) at && !walk.scans)))
	writes(walk.status, walk.at, walk.images)
	gives(returned > at && returned <= GIF_LARGEST + 256)
	gives(WALK_LOST || (before(walk.status) != WALK_DAMAGED && walk.status == WALK_BLOCK && walk.at == (uint32_t) returned &&
		walk.images == before(walk.images) + (before(walk.status) == WALK_IMAGE)))
)
{
	while (at < size && data[at])
	LOOP(
		writes(at, walk.status, walk.at)
		keeps(at >= entered(at) && at <= GIF_LARGEST + 255)
		keeps(walk.status == entered(walk.status) && (WALK_LOST || (IN_PARTS && walk.at == (uint32_t) at)))
		lessens(GIF_LARGEST + 256 - at)
	)
	{
		walk_part(data, size);
		at += data[at] + 1;
	}
	walk_end(data, size);
	return at + 1;
}

/* What stays the same up to the end of an image */
#define WALK_SAME (walk.images == before(walk.images) && walk.table == before(walk.table) && walk.colors == before(walk.colors))
/* Read the header of the next frame, and its palette. */
static int
read_header(Gif *g, const uint8_t *data, int size)
PROMISE(
	needs(GIF(g) && g->position >= 0 && g->position <= GIF_LARGEST + 256)
	needs(size >= 0 && size <= GIF_LARGEST && object(data, size))
	needs(GIF_NEXT(g, data, size) && WALK_FILE(data, size))
	writes(g->header, whole(palette), whole(&walk))
	gives(WALK_FILE(data, size))
	gives(GIF_HEADER(g, g->header))
	gives(returned == 0 || returned == 422)
	gives(returned || (NO_COLOR(g->header.control.transparent) && (WALK_LOST || walk.image.table <= GIF_LARGEST)))
	gives(returned || WALK_LOST || WALK_EMPTY || g->header.pixels != 0)
	gives(before(walk.status) != WALK_DAMAGED || WALK_LOST)
	gives(WALK_LOST || (WALK_SAME && (returned ? REFUSED(g, data, size) : walk.status == WALK_IMAGE && walk.at == walk.image.data && !walk.scans && WALK_USUAL(walk.control) &&
		SAME_HEADER(g->header) && whichever(any_color, COLORS, palette[any_color] == WALK_COLOR(&walk, data, (uint32_t) size, any_color, g->rgba)))))
	gives(returned || (g->header.data <= size && (g->header.pixels == 0 || (g->header.bits >= 1 && g->header.bits <= LZW_INDEX))))
)
{
	Header *const h = &g->header;
	int at = g->position;
	*h = (Header) { .control = usual };
	(void) product(0, 0);
	while (size - at > 10 && data[at] == 0x21)
	LOOP(
		writes(at, h->control, walk.status, walk.at, walk.from, walk.images, walk.control)
		keeps(at >= 0 && at <= GIF_LARGEST + 256 && h->control.transparent >= -1 && h->control.transparent <= 255)
		keeps(WALK_LOST || (walk.status == WALK_BLOCK && walk.at == (uint32_t) at && walk.images == entered(walk.images) && SAME_CONTROL(h->control, walk.control)))
		keeps(entered(walk.status) != WALK_DAMAGED || WALK_LOST)
		lessens(GIF_LARGEST + 256 - at)
	)
	{
		const uint8_t *const p = data + at;
		walk_block(data, size);
		if (p[1] == 0xf9) {
			h->control.delay = little(p + 4);
			h->control.transparent = p[3] & 1 ? p[6] : -1;
			h->control.disposal = disposal_of(p[3]);
		}
		else if (p[1] < 0x80)
			/* This block is a graphic, too. The control was for it, and
			 * not for the next image. */
			h->control = usual;
		at = skip_blocks(data, size, at + 2);
	}
	if (size - at < 12 || data[at] != 0x2c)
		return 422;
	walk_block(data, size);
	const uint8_t *const p = data + at;
	const Rect r = { little(p + 1), little(p + 3), little(p + 5), little(p + 7) };
	if (r.x + r.w > g->file_w || r.y + r.h > g->file_h)
		return 422;
	h->interlace = p[9] & 64;
	h->colors = g->colors;
	at += 10;
	if (p[9] & 128) {
		h->colors = 2 << (p[9] & 7);
		if (size - at < 3 * (int) h->colors + 2)
			return 422;
		read_colors(palette, data + at, h->colors, g->rgba);
		at += 3 * h->colors;
	}
	else
		memcpy(palette, g->global, sizeof(g->global));
	if (h->control.transparent >= 0) {
		h->hidden = palette[h->control.transparent];
		palette[h->control.transparent] = 0;
	}
	h->bits = data[at];
	h->data = at + 1;
	const Rect part = rect_inside((Rect) { r.x - g->left, r.y - g->top, r.w, r.h }, g->width, g->height);
	if (rect_empty(r) || rect_empty(part)) {
		/* Such an image only takes its time. */
		h->control.disposal = KEEP;
		return 0;
	}
	if (h->bits < 1 || h->bits > LZW_INDEX)
		return 422;
	/* No more than the canvas has */
	inside(r.y, r.h, g->file_h, g->file_w);
	exchanged(r.h, g->file_w);
	inside(r.x, r.w, g->file_w, r.h);
	exchanged(r.w, r.h);
	h->rect = part;
	h->file_w = r.w;
	h->file_h = r.h;
	h->left = part.x + g->left - r.x;
	h->top = part.y + g->top - r.y;
	/* Nobody needs the rows below the part. */
	h->pixels = product(h->interlace ? r.h : h->top + part.h, r.w);
	return 0;
}

/* What read_indices() promises. faults.c has a wrong one. */
#define READS_INDICES PROMISE( \
	needs(GIF(g) && GIF_STATE(g) && size >= 0 && size <= GIF_LARGEST && object(data, size)) \
	needs(GIF_NEXT(g, data, size) && WALK_FILE(data, size)) \
	gives(WALK_FILE(data, size)) \
	writes(g->header, g->written, g->position, whole(g->indices), whole(palette), LZW_VARIABLES, whole(&walk), SEEN_INDEX) \
	gives(returned == 0 || returned == 422) \
	gives(returned || ANY_ENTRY) \
	gives(returned || !FOLLOWED(g) || (HAS_COLOR(g) && FEW_BITS(g))) \
	gives(returned || (NO_COLOR(g->header.control.transparent) && (WALK_LOST || walk.image.table <= GIF_LARGEST))) \
	gives(GIF_STATE(g)) \
	gives(before(walk.status) != WALK_DAMAGED || WALK_LOST) \
	gives(WALK_LOST || (returned ? WALK_SAME && REFUSED(g, data, size) : g->written == g->header.pixels && walk.images == before(walk.images) + 1 && \
		SAME_HEADER(g->header) && walk.table == before(walk.table) && walk.colors == before(walk.colors) && GIF_NEXT(g, data, size))) \
	gives(returned || WALK_LOST || whichever(any_color, COLORS, palette[any_color] == WALK_COLOR(&walk, data, (uint32_t) size, any_color, g->rgba))) \
)

/* Read the next frame without its place on the canvas. */
static int
read_indices(Gif *g, const uint8_t *data, int size)
READS_INDICES
{
	const int status = read_header(g, data, size);
	g->written = 0;
	if (status)
		return status;
	const Header *const h = &g->header;
	if (h->pixels) {
		g->written = lzw_decode(data, h->data, size, h->bits, g->indices, h->pixels);
		walk_codes();
	}
	g->position = skip_blocks(data, size, h->data);
	gif_says_color(g, data, size);
	return 0;
}

/* In promises: byte k of the pixel is one of the first n, and this is true for it. */
#define SPAN_BYTE(k, n, ...) (spot.span + (k) < 0 || spot.span + (k) >= (n) || (__VA_ARGS__))
#define SPAN(n, dst, src) (SPAN_BYTE(0, n, (dst)[spot.span] == (src)[spot.span]) && SPAN_BYTE(1, n, (dst)[spot.span + 1] == (src)[spot.span + 1]) && \
	SPAN_BYTE(2, n, (dst)[spot.span + 2] == (src)[spot.span + 2]) && SPAN_BYTE(3, n, (dst)[spot.span + 3] == (src)[spot.span + 3]))
#define EMPTY_SPAN(n, dst) (SPAN_BYTE(0, n, (dst)[spot.span] == 0) && SPAN_BYTE(1, n, (dst)[spot.span + 1] == 0) && \
	SPAN_BYTE(2, n, (dst)[spot.span + 2] == 0) && SPAN_BYTE(3, n, (dst)[spot.span + 3] == 0))
#define SPAN_KNOWN (spot.span >= -(1 << 30) && spot.span <= 1 << 30)
/* 16 bytes. Proof: bytewise */
INLINE void
copy_some(uint8_t *dst, const uint8_t *src)
PROMISE(needs(object(dst, 16) && object(src, 16) && spot.span > INT32_MIN && spot.span < INT32_MAX - 4) writes(bytes(dst, 16)) gives(SPAN(16, dst, src)))
{
	wasm_v128_store(dst, wasm_v128_load(src));
}

/* Proof: bytewise */
INLINE void
clear_some(uint8_t *dst, vec zero)
PROMISE(
	needs(object(dst, 16) && ALL_BYTES(zero, 0) && spot.span > INT32_MIN && spot.span < INT32_MAX - 4)
	writes(bytes(dst, 16))
	gives(EMPTY_SPAN(16, dst))
)
{
	wasm_v128_store(dst, zero);
}

/* Proof: separate */
static void
copy_span(uint8_t *dst, const uint8_t *src, int n)
PROMISE(needs(SPAN_KNOWN && n >= 0 && n <= 1 << 28 && object(dst, n) && object(src, n)) writes(bytes(dst, n), spot.span) gives(SPAN(n, dst, src) && spot.span == before(spot.span)))
{
	int i = 0;
	for (; i + 16 <= n; i += 16)
	LOOP(writes(i, bytes(dst, n), spot.span) keeps(i >= 0 && i <= n && spot.span == entered(spot.span) && SPAN(i, dst, src)) lessens(n - i))
	{
		gif_says_moved(-i);
		copy_some(dst + i, src + i);
		gif_says_moved(i);
	}
	WIDE_LOOP
	for (; i < n; i++)
	LOOP(writes(i, bytes(dst, n)) keeps(i >= 0 && i <= n && SPAN(i, dst, src)) lessens(n - i))
		dst[i] = src[i];
}

/* Proof: separate */
static void
clear_span(uint8_t *dst, int n)
PROMISE(needs(SPAN_KNOWN && n >= 0 && n <= 1 << 28 && object(dst, n)) writes(bytes(dst, n), spot.span) gives(EMPTY_SPAN(n, dst) && spot.span == before(spot.span)))
{
	vec zero = wasm_i32x4_const_splat(0);
	int i = 0;
	for (; i + 16 <= n; i += 16)
	LOOP(writes(i, bytes(dst, n), spot.span) keeps(i >= 0 && i <= n && spot.span == entered(spot.span) && EMPTY_SPAN(i, dst)) lessens(n - i))
	{
		IN_ORDER(zero);
		gif_says_moved(-i);
		clear_some(dst + i, zero);
		gif_says_moved(i);
	}
	for (; i < n; i++)
	LOOP(writes(i, bytes(dst, n)) keeps(i >= 0 && i <= n && EMPTY_SPAN(i, dst)) lessens(n - i))
		dst[i] = 0;
}

/* The words of a row for these columns. What follows them can become zero,
 * too. */
static void
clear_marks(uint16_t *row, Span columns)
PROMISE(
	needs(columns.start >= 0 && columns.start <= columns.end && columns.end <= MOST_SAMPLES && object(row, 2 * MARK_WORDS(columns.end) + 16))
	writes(bytes(row, 2 * MARK_WORDS(columns.end) + 16))
)
{
	vec zero = wasm_i32x4_const_splat(0);
	const int end = MARK_WORDS(columns.end);
	for (int i = columns.start / GROUP; i < end; i += 8)
	LOOP(writes(i, bytes(row, 2 * MARK_WORDS(columns.end) + 16)) keeps(i >= 0 && i <= end + 7) lessens(end + 7 - i))
	{
		/* The compiler would make a slow call of this loop. */
		IN_ORDER(zero);
		wasm_v128_store(row + i, zero);
	}
}

static void
mark_all(const Gif *g)
PROMISE(
	needs(object(g, sizeof(Gif)) && GIF_SIZES(g) && object(g->marks, 2 * GIF_WORDS_OF(g) + 16))
	writes(whole(g->marks))
	gives(!IN_VIEW(g) || PIXEL_MARKED(g))
)
{
#define WORD (PRODUCT(any_row, words) + (uint32_t) any_column / GROUP)
	const int words = MARK_WORDS(g->width), rest = g->width % GROUP;
	gif_says_apart(any_row, any_row, g->height, words);
	const uint32_t all = product(g->height, words);
	uint16_t *const marks = g->marks;
	for (uint32_t i = 0; i < all; i += 8)
	LOOP(writes(i, whole(marks)) keeps(i <= all + 7 && (!IN_VIEW(g) || WORD >= i || marks[WORD] == 0xffff)) lessens(all + 7 - i))
		wasm_v128_store(marks + i, wasm_i32x4_const_splat(-1));
	for (int y = 0; rest && y < g->height; y++)
	LOOP(writes(y, whole(marks)) keeps(y >= 0 && y <= g->height && (!IN_VIEW(g) || (marks[WORD] >> any_column % GROUP & 1))) lessens(g->height - y))
	{
		gif_says_apart(y, any_row, g->height, words);
		marks[line_start(y, g->height, words) + words - 1] = (1 << rest) - 1;
	}
#undef WORD
}

/* What is there while a frame is drawn */
#define GIF_DRAWS(g) needs(GIF(g) && GIF_STATE(g) && g->canvas_room) \
	needs(object(g->line, 4 * g->width) && object(g->marks, 2 * GIF_WORDS_OF(g) + 16)) \
	needs(object(g->canvas, g->canvas_room)) \
	needs(g->saved_room ? object(g->saved, g->saved_room) : missing(g->saved))

/* Copy the canvas without the last frame, for a frame which will be replaced
 * by it. */
static void
save_canvas(Gif *g, Rect last)
PROMISE(
	GIF_DRAWS(g)
	needs(g->saved_room && IN_CANVAS(last, g->width, g->height) && g->disposal != PREVIOUS)
	needs(!FOLLOWED(g) || (AT_PLACE(g) && PIXEL(g, g->canvas) == spot.old && spot.base == (CLEARED(g, last) ? 0 : spot.old) &&
		(IN_SPAN(g->stale, any_row) || PIXEL(g, g->saved) == spot.old)))
	writes(whole(g->saved), g->stale, spot.span, spot.kept)
	gives(g->stale.start == 0 && g->stale.end == 0)
	gives(!FOLLOWED(g) || (PIXEL(g, g->saved) == spot.base && spot.kept == spot.base))
)
{
	const int size = GIF_PIXEL(g), w = g->width, h = g->height, rows = g->stale.end - g->stale.start;
	const uint32_t from = size * lines_start(g->stale.start, rows, h, w);
	gif_says_apart(any_row, g->stale.start, h, w);
	gif_says_apart(any_row, g->stale.end, h, w);
	gif_says_sum(g->stale.start, rows, w);
	gif_says_span(FOLLOWED(g) ? size * (int) spot.place - (int) from : -9);
	uint8_t *const saved = g->saved;
	copy_span(saved + from, g->canvas + from, size * product(rows, w));
	if (g->disposal == BACKGROUND)
		for (int y = last.y; y < last.y + last.h; y++)
		LOOP(
			writes(y, whole(saved), spot.span)
			keeps(y >= last.y && y <= last.y + last.h && (!FOLLOWED(g) || PIXEL(g, saved) == (HIT(last) && any_row < y ? 0 : spot.old)))
			lessens(last.y + last.h - y)
		)
		{
			const uint32_t start = size * (line_start(y, h, w) + last.x);
			gif_says_apart(any_row, y, h, w);
			gif_says_span(FOLLOWED(g) ? size * (int) spot.place - (int) start : -9);
			clear_span(saved + start, size * last.w);
		}
	gif_says_saved();
	g->stale = (Span) { 0 };
}

/* A row of the canvas without the last frame, at least in these columns,
 * which contain it */
#define ROW_PIXEL(g, row) (GIF_INDEXED(g) ? (row)[any_column] : ((const uint32_t *) (row))[any_column])
#define BASE_SAVED(g) ((g)->disposal == PREVIOUS && (g)->saved_room)
#define BASE_LINE(g, y, last) (!BASE_SAVED(g) && (g)->disposal == BACKGROUND && (y) >= (last).y && (y) < (last).y + (last).h)
static const uint8_t *
base_row(const Gif *g, int y, Rect last, Span columns)
PROMISE(
	GIF_DRAWS(g)
	needs(y >= 0 && y < g->height && GIF_RECT(last, g->width, g->height))
	needs(columns.start >= 0 && columns.start <= columns.end && columns.end <= g->width)
	needs(last.w == 0 || (columns.start <= last.x && columns.end >= last.x + last.w))
	needs(!FOLLOWED(g) || y != any_row || (AT_PLACE(g) && PIXEL(g, g->canvas) == spot.old && spot.base == (BASE_SAVED(g) ? PIXEL(g, g->saved) : CLEARED(g, last) ? 0 : spot.old)))
	writes(whole(g->line), spot.span)
	gives(!BASE_SAVED(g) || points(returned, g->saved + GIF_PIXEL(g) * PRODUCT(y, g->width)))
	gives(!BASE_LINE(g, y, last) || points(returned, g->line))
	gives(BASE_SAVED(g) || BASE_LINE(g, y, last) || points(returned, g->canvas + GIF_PIXEL(g) * PRODUCT(y, g->width)))
	gives(!BASE_LINE(g, y, last) || !FOLLOWED(g) || y != any_row || !IN_SPAN(columns, any_column) || ROW_PIXEL(g, g->line) == spot.base)
)
{
	const int size = GIF_PIXEL(g);
	const uint32_t at = size * line_start(y, g->height, g->width);
	if (g->disposal == PREVIOUS && g->saved_room)
		return g->saved + at;
	if (g->disposal != BACKGROUND || y < last.y || y >= last.y + last.h)
		return g->canvas + at;
	const int behind = last.x + last.w;
	gif_says_span(FOLLOWED(g) ? size * (any_column - columns.start) : -9);
	copy_span(g->line + size * columns.start, g->canvas + at + size * columns.start, size * (last.x - columns.start));
	gif_says_span(FOLLOWED(g) ? size * (any_column - last.x) : -9);
	clear_span(g->line + size * last.x, size * last.w);
	gif_says_span(FOLLOWED(g) ? size * (any_column - behind) : -9);
	copy_span(g->line + size * behind, g->canvas + at + size * behind, size * (columns.end - behind));
	return g->line;
}

/* ---- Colors of video ---- */

/* BT.601, with 219 steps for the brightness and 224 for the others */
#define BRIGHT(x) (16 * (x) * 219 / 255)
#define TINT(x) (4 * (x) * 224 / 255)

#ifdef CBMC
/* The scalar calculation converts unsigned bytes and puts the constants of
 * the products first. The vector calculation converts signed words. */
#define BYTE_LEVEL(c, k) ((float) ((uint32_t) (c) >> (k) & 255))
#define SCALAR_LIGHT(c) (0.299f * BYTE_LEVEL(c, 16) + 0.587f * BYTE_LEVEL(c, 8) + 0.114f * BYTE_LEVEL(c, 0))
#define SAME_DIFFERENCE(c, k) (GIF_CHANNEL(c, k) - GIF_LIGHT(c) == BYTE_LEVEL(c, k) - SCALAR_LIGHT(c))

/* The bounds on the two differences allow a little more than a yellow or
 * cyan pixel can give. Even then, adding half a step keeps the result positive. */
#define GIF_MEASURED(x, red, blue) ((x) >= 0 && (x) <= 255.01f && (red) >= -178.875f && (red) <= 178.875f && \
	(blue) >= -226 && (blue) <= 226 && ((x) >= 1 || (blue) >= -1))
static inline void
video_differences(uint32_t bgra)
PROMISE(
	writes()
	gives(GIF_MEASURED(GIF_LIGHT(bgra), GIF_CHANNEL(bgra, 16) - GIF_LIGHT(bgra), GIF_CHANNEL(bgra, 0) - GIF_LIGHT(bgra)))
	gives(GIF_LIGHT(bgra) == SCALAR_LIGHT(bgra) && SAME_DIFFERENCE(bgra, 16) && SAME_DIFFERENCE(bgra, 0))
)
{
	(void) bgra;
}

/* A transparent palette entry gets the word zero. No opaque color can have
 * it. For a very dark one, the blue difference is close enough to gray. */
#define GIF_FITS(x, bound) ((x) >= 0 && (x) < (bound))
#define GIF_LEVELS(y, u, v) (GIF_FITS(y, 3505) && GIF_FITS(u, 897) && GIF_FITS(v, 897) && ((y) >= 1 || (u) >= 1))
static inline void
video_levels(float light, float red, float blue)
PROMISE(
	needs(GIF_MEASURED(light, red, blue))
	writes()
	gives(GIF_LEVELS(GIF_LEVEL(light), GIF_SHADE(blue, 1.772f), GIF_SHADE(red, 1.402f)))
)
{
	(void) light, (void) red, (void) blue;
}

/* Within these limits the two conversions to integers coincide and none saturates. */
#define EXACT_LEVEL(x) (GIF_INTEGER(x) == (uint32_t) (int32_t) (x) && (x) > -2147483648.f && (x) < 2147483648.f)
static inline void
video_packing(float y, float u, float v)
PROMISE(
	needs(GIF_LEVELS(y, u, v))
	writes()
	gives(EXACT_LEVEL(y) && EXACT_LEVEL(u) && EXACT_LEVEL(v))
	gives(GIF_PACK(GIF_INTEGER(y), GIF_INTEGER(u), GIF_INTEGER(v)) != 0)
)
{
	(void) y, (void) u, (void) v;
}

#define GIF_BOUNDS(c) video_differences(c); video_levels(GIF_LIGHT(c), GIF_CHANNEL(c, 16) - GIF_LIGHT(c), GIF_CHANNEL(c, 0) - GIF_LIGHT(c)); \
	video_packing(GIF_Y(c), GIF_U(c), GIF_V(c))

/* Moving the constants to the other side of a product doesn't change a level. */
static inline void
video_scalar(float light, float red, float blue, float y, float r, float b)
PROMISE(
	needs(GIF_MEASURED(light, red, blue))
	needs(light == y && red == r && blue == b)
	writes()
	gives(light * 16 == 16 * y && blue * 4 == 4 * b && red * 4 == 4 * r)
)
{
	(void) light, (void) red, (void) blue, (void) y, (void) r, (void) b;
}
#endif

uint32_t
video_color(uint32_t bgra)
{
	only_proof(GIF_BOUNDS(bgra);)
	only_proof(video_scalar(GIF_LIGHT(bgra), GIF_CHANNEL(bgra, 16) - GIF_LIGHT(bgra), GIF_CHANNEL(bgra, 0) - GIF_LIGHT(bgra),
		SCALAR_LIGHT(bgra), BYTE_LEVEL(bgra, 16) - SCALAR_LIGHT(bgra), BYTE_LEVEL(bgra, 0) - SCALAR_LIGHT(bgra));)
	const float r = bgra >> 16 & 255, g = bgra >> 8 & 255, b = bgra & 255;
	const float light = 0.299f * r + 0.587f * g + 0.114f * b;
	const unsigned y = BRIGHT(light) + 0.5f;
	const unsigned u = 4 * 112 + TINT(b - light) / 1.772f + 0.5f, v = 4 * 112 + TINT(r - light) / 1.402f + 0.5f;
	return y >> 6 << 26 | u << 16 | (y & 63) << 10 | v;
}

/* The same for four colors. Only this proof needs the calculation. The callers use the
 * result for any table, in particular the one with GIF_WORD(c) at c. Proof: values; separate; floats */
#ifdef VALUES
#define WORD_AT(c) GIF_WORD(c)
#else
#define WORD_AT(c) VIDEO(c)
#endif
#define WORDS_ARE(v, bgra, i) ((v).w[i] == WORD_AT((bgra).w[i]) && (v).w[i] != 0)
INLINE vec
video_colors(vec bgra)
PROMISE(writes() gives(WORDS_ARE(returned, bgra, 0)) gives(WORDS_ARE(returned, bgra, 1)) gives(WORDS_ARE(returned, bgra, 2)) gives(WORDS_ARE(returned, bgra, 3)))
{
	gif_says_words(bgra);
	only_proof(GIF_BOUNDS(bgra.w[0]); GIF_BOUNDS(bgra.w[1]); GIF_BOUNDS(bgra.w[2]); GIF_BOUNDS(bgra.w[3]);)
	const vec low = SPLAT32(255), r = wasm_f32x4_convert_i32x4(wasm_v128_and(wasm_u32x4_shr(bgra, 16), low));
	const vec g = wasm_f32x4_convert_i32x4(wasm_v128_and(wasm_u32x4_shr(bgra, 8), low)), b = wasm_f32x4_convert_i32x4(wasm_v128_and(bgra, low));
#define TIMES(v, x) wasm_f32x4_mul(v, SPLATF(x))
/* x * most / 255 */
#define SCALED(v, x, most) wasm_f32x4_div(TIMES(TIMES(v, x), most), SPLATF(255))
#define ROUNDED(v) wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(v, SPLATF(0.5f)))
	const vec light = wasm_f32x4_add(wasm_f32x4_add(TIMES(r, 0.299f), TIMES(g, 0.587f)), TIMES(b, 0.114f));
#define DISTANCE(v, by) ROUNDED(wasm_f32x4_add(SPLATF(4 * 112), wasm_f32x4_div(SCALED(wasm_f32x4_sub(v, light), 4, 224), SPLATF(by))))
	const vec y = ROUNDED(SCALED(light, 16, 219)), u = DISTANCE(b, 1.772f), v = DISTANCE(r, 1.402f);
#undef DISTANCE
#undef ROUNDED
#undef SCALED
#undef TIMES
	const vec upper = wasm_v128_or(wasm_i32x4_shl(wasm_u32x4_shr(y, 6), 26), wasm_i32x4_shl(u, 16));
	return wasm_v128_or(upper, wasm_v128_or(wasm_i32x4_shl(wasm_v128_and(y, SPLAT32(63)), 10), v));
}

/* Whether a frame has an index behind its palette */
static int
misses_colors(const Gif *g)
PROMISE(
	needs(GIF(g) && GIF_STATE(g))
	needs(!FOLLOWED(g) || g->header.bits > 8 || seen.entry >> g->header.bits == 0)
	writes()
	gives(returned || !FOLLOWED(g) || !HIT(g->header.rect) || seen.from < GIF_FRONT || seen.from - GIF_FRONT >= g->written || seen.entry != g->indices[seen.from] ||
		(unsigned) seen.entry < g->header.colors)
)
{
	const unsigned colors = g->header.colors;
	if (g->header.bits < 9 && 1u << g->header.bits <= colors)
		return 0;
	for (uint32_t i = 0; i < g->written; i++)
	LOOP(
		writes(i)
		keeps(i <= g->written && (seen.from < GIF_FRONT || seen.from - GIF_FRONT >= i || g->indices[seen.from] < colors))
		lessens(g->written - i)
	)
		if (g->indices[GIF_FRONT + i] >= colors)
			return 1;
	return 0;
}

anything(any_found);
/* Are all pixels of the frame opaque? Proof: choose */
static int
has_no_holes(const Gif *g)
PROMISE(
	needs(GIF(g) && GIF_STATE(g))
	needs(!FOLLOWED(g) || (HAS_INDEX(g) && ANY_ENTRY && FEW_BITS(g)))
	needs(choose(any_found, FOLLOWED(g) && HIT(g->header.rect) ? seen.from - GIF_FRONT : 0))
	writes()
	gives(!returned || (g->written == g->header.pixels && (!FOLLOWED(g) || !HIT(g->header.rect) || seen.color != 0)))
)
{
	const uint32_t all = g->header.pixels;
	const int transparent = g->header.control.transparent;
	return g->written == all && !misses_colors(g) && (transparent < 0 || !memchr(g->indices + GIF_FRONT, transparent, all));
}

/* Does the frame replace all of the canvas? */
static int
covers_all(const Gif *g)
{
	return g->header.rect.w == g->width && g->header.rect.h == g->height && has_no_holes(g);
}

/* The state of a Gif which only changes its palette */
#define GIF_COLORED(g) needs(object(g, sizeof(Gif)) && g->header.control.transparent >= -1 && g->header.control.transparent <= 255)

/* In promises: entry i of the palette has its word, if it's one of the first n. The proofs need it for four of them. */
#define VIDEO_UP_TO(g, i, n) ((i) < 0 || (i) >= (n) || (g)->words[(i) & 255] == VIDEO((g)->known[(i) & 255]))
#define ALL_VIDEO(g, n) (whichever(any_color, n, (g)->words[any_color] == VIDEO((g)->known[any_color])) && VIDEO_UP_TO(g, seen.entry, n) && \
	VIDEO_UP_TO(g, (int) (spot.now & 255), n) && VIDEO_UP_TO(g, (int) (spot.kept & 255), n))
static void
set_words(Gif *g)
PROMISE(
	needs(object(g, sizeof(Gif)))
	writes(bytes(g->words, sizeof(g->words)))
	gives(ALL_VIDEO(g, COLORS))
)
{
	for (int i = 0; i < COLORS; i += 4)
	LOOP(
		writes(i, bytes(g->words, sizeof(g->words)))
		keeps(i >= 0 && i <= COLORS && i % 4 == 0 && ALL_VIDEO(g, i))
		lessens(COLORS - i)
	)
	{
		vec words = video_colors(wasm_v128_load(g->known + i));
		gif_says_words(words);
		wasm_v128_store(g->words + i, words);
	}
}

/* Take the palette of the frame for a canvas of indices. */
static void
set_colors(Gif *g)
PROMISE(
	GIF_COLORED(g)
	needs(ANY_ENTRY)
	writes(bytes(g->known, sizeof(g->known)), bytes(g->words, sizeof(g->words)))
	gives(seen.entry == g->header.control.transparent || g->known[seen.entry] == palette[seen.entry])
	gives(g->words[seen.entry] == WORD_OF(g, g->known[seen.entry]))
	gives(whichever(any_color, COLORS, g->words[any_color] == WORD_OF(g, g->known[any_color])))
)
{
	const int transparent = g->header.control.transparent;
	memcpy(g->known, palette, sizeof(palette));
	if (transparent >= 0)
		g->known[transparent] = g->header.hidden;
	if (g->pixels == GIF_SHARED)
		memcpy(g->words, g->known, sizeof(g->words));
	else
		set_words(g);
}

static int
same_colors(const Gif *g)
PROMISE(GIF_COLORED(g) needs(ANY_ENTRY) writes() gives(!returned || palette[seen.entry] == g->known[seen.entry] || palette[seen.entry] == 0))
{
	const int transparent = g->header.control.transparent;
	for (int i = 0; i < COLORS; i += 4)
	LOOP(
		writes(i)
		keeps(i >= 0 && i <= COLORS && i % 4 == 0 && (seen.entry >= i || palette[seen.entry] == g->known[seen.entry] || palette[seen.entry] == 0))
		lessens(COLORS - i)
	)
	{
		vec equal = wasm_i32x4_eq(wasm_v128_load(palette + i), wasm_v128_load(g->known + i));
		if (transparent >= 0 && transparent / 4 == i / 4)
			equal = wasm_v128_or(equal, wasm_i32x4_eq(wasm_v128_load(palette + i), wasm_i32x4_const_splat(0)));
		if (!wasm_i32x4_all_true(equal))
			return 0;
	}
	return 1;
}

/* Does this frame have the same colors as the canvas, except for transparent ones?
 * Proof: choose */
static int
keeps_colors(const Gif *g)
PROMISE(
	needs(GIF(g) && GIF_STATE(g) && ANY_ENTRY && g->kind == GIF_INDICES && HAS_WORDS(g) && choose(any_color, seen.entry))
	needs(!FOLLOWED(g) || (HAS_COLOR(g) && g->written == g->header.pixels && FEW_BITS(g)))
	writes()
	gives(!returned || !FOLLOWED(g) || HAS_ENTRY(g))
)
{
	return same_colors(g) && !misses_colors(g);
}

/* In promises: the word at spot.place is there, if it is one of the first n. */
#define WORDS_UP_TO(n) (spot.place >= (n) || out[spot.place] == words[indices[spot.place]])
/* The words of these indices. Proof: values; separate */
static void
write_words(const uint32_t words[COLORS], const uint8_t *indices, uint32_t *out, uint32_t count)
PROMISE(
	needs(count <= 1 << 26 && object(words, 4 * COLORS) && object(indices, count) && object(out, 4 * count))
	writes(whole(out))
	gives(spot.place >= count || out[spot.place] == words[indices[spot.place]])
)
{
	uint32_t i = 0;
	for (; i + GROUP <= count; i += GROUP)
	LOOP(writes(i, whole(out)) keeps(i <= count && WORDS_UP_TO(i)) lessens(count - i))
	{
		const uint8_t *const from = indices + i;
		/* Much of a recording has a single color. */
		if (wasm_i8x16_all_true(wasm_i8x16_eq(wasm_v128_load(from), wasm_i8x16_splat(*from)))) {
			const vec word = wasm_v128_load32_splat(words + *from);
			for (int k = 0; k < GROUP; k += 4)
			LOOP(writes(k, whole(out)) keeps(k >= 0 && k % 4 == 0 && k <= GROUP && WORDS_UP_TO(i + k)) lessens(GROUP - k))
				wasm_v128_store(out + i + k, word);
			continue;
		}
		for (int k = 0; k < GROUP; k += 4)
		LOOP(writes(k, whole(out)) keeps(k >= 0 && k % 4 == 0 && k <= GROUP && WORDS_UP_TO(i + k)) lessens(GROUP - k))
		{
			vec v = wasm_v128_load32_zero(words + from[k]);
			v = wasm_v128_load32_lane(words + from[k + 1], v, 1);
			v = wasm_v128_load32_lane(words + from[k + 2], v, 2);
			wasm_v128_store(out + i + k, wasm_v128_load32_lane(words + from[k + 3], v, 3));
		}
	}
	for (; i < count; i++)
	LOOP(writes(i, whole(out)) keeps(i <= count && WORDS_UP_TO(i)) lessens(count - i))
		out[i] = words[indices[i]];
}

/* From now on, the canvas has a word for each pixel instead of an index. Both are there for a moment. Only the plan for AVIF files has room for that:
 * a careful attempt for the others never comes here. */
static int
use_words(Gif *g)
PROMISE(
	GIF_NEEDS(g)
	needs(g->kind == GIF_INDICES && g->pixels != GIF_SHARED && g->canvas_room)
	needs(!FOLLOWED(g) || (AT_PLACE(g) && HAS_PIXELS(g)))
	writes(spot.now, spot.kept)
	writes(g->kind, g->canvas_room, g->saved_room, pointer(g->canvas), pointer(g->saved), heap)
	frees(g->canvas, g->saved)
	GIF_GIVES(g)
	gives(returned == 0 || (returned == 413 && heap_can_fail))
	gives(g->canvas_room && (g->saved_room == 0) == (before(g->saved_room) == 0))
	gives(g->kind == (returned ? GIF_INDICES : GIF_WORDS))
	gives(returned || (g->kind == GIF_WORDS && (!FOLLOWED(g) || (HAS_PIXELS(g) && spot.now == g->words[before(spot.now) & 255] && spot.kept == g->words[before(spot.kept) & 255]))))
)
{
	const uint32_t count = g->count;
	uint32_t *const canvas = malloc(planned(4 * count + GIF_BEHIND, PLAN_GIF_CANVAS(count)));
	uint32_t *const saved = g->saved_room ? malloc(planned(4 * count, PLAN_GIF_CANVAS(count))) : NULL;
	if (!canvas || (g->saved_room && !saved)) {
		free(canvas);
		free(saved);
		return 413;
	}
	write_words(g->words, g->canvas, canvas, count);
	free(g->canvas);
	g->canvas = (uint8_t *) canvas;
	g->canvas_room = 4 * count + GIF_BEHIND;
	if (saved) {
		write_words(g->words, g->saved, saved, count);
		free(g->saved);
		g->saved = (uint8_t *) saved;
		g->saved_room = 4 * count;
	}
	g->kind = GIF_WORDS;
	gif_says_words_of(g);
	return 0;
}

/* From now on, the palette has words. */
static void
use_word_palette(int transparent)
PROMISE(
	needs(ANY_ENTRY && NO_COLOR(transparent) && (!spot.here || palette[seen.entry] == seen.color))
	writes(whole(palette))
	gives(NO_COLOR(transparent) && (!spot.here || (palette[seen.entry] == (seen.color ? VIDEO(seen.color) : 0) && (seen.color == 0 || VIDEO(seen.color) != 0))))
)
{
	(void) transparent;
	for (int i = 0; i < COLORS; i += 4)
	LOOP(
		writes(i, whole(palette))
		keeps(i >= 0 && i <= COLORS && i % 4 == 0 && NO_COLOR(transparent))
		keeps(!spot.here || (seen.entry >= i ? palette[seen.entry] == seen.color :
			palette[seen.entry] == (seen.color ? VIDEO(seen.color) : 0) && (seen.color == 0 || VIDEO(seen.color) != 0)))
		lessens(COLORS - i)
	)
	{
		const vec colors = wasm_v128_load(palette + i), none = wasm_i32x4_eq(colors, wasm_i32x4_const_splat(0));
		vec words = video_colors(colors);
		gif_says_words(words);
		wasm_v128_store(palette + i, wasm_v128_andnot(words, none));
	}
}

/* From now on, the canvas of GIF_SHARED has colors. */
static int
use_colors(Gif *g)
PROMISE(
	GIF_NEEDS(g)
	needs(g->pixels == GIF_SHARED && g->kind == GIF_INDICES && g->canvas_room)
	needs(!FOLLOWED(g) || (AT_PLACE(g) && HAS_PIXELS(g)))
	writes(spot.now, spot.kept)
	writes(g->pixels, g->kind, g->canvas_room, g->saved_room, pointer(g->canvas), pointer(g->saved), heap)
	frees(g->canvas, g->saved)
	GIF_GIVES(g)
	gives(returned == 0 || (returned == 413 && heap_can_fail))
	gives(g->canvas_room && (g->saved_room == 0) == (before(g->saved_room) == 0))
	gives(g->pixels == GIF_BGRA && (returned || g->kind == GIF_COLORS))
	gives(returned || !FOLLOWED(g) || (HAS_PIXELS(g) && spot.now == g->words[before(spot.now) & 255] && spot.kept == g->words[before(spot.kept) & 255]))
)
{
	/* If this fails, nobody goes on with the canvas. */
	g->pixels = GIF_BGRA;
	const int status = use_words(g);
	if (status)
		return status;
	g->kind = GIF_COLORS;
	return 0;
}

/* Prepare the canvas and the palette for the next frame of an opaque
 * animation. Proof: separate */
static int
prepare_video(Gif *g, Rect last)
PROMISE(
	GIF_NEEDS(g)
	needs(IN_CANVAS(last, g->width, g->height) && ANY_ENTRY && NO_COLOR(g->header.control.transparent) && HAS_WORDS(g) && NEW_OR_THERE(g) && (g->pixels == GIF_VIDEO || g->pixels == GIF_SHARED))
	writes(spot.here)
	gives(returned == 0 || (returned == 413 && heap_can_fail) || (returned == GIF_OTHER && before(g->pixels) == GIF_VIDEO))
	needs(!FOLLOWED(g) || (HAS_SCREEN(g, last) && HAS_COLOR(g) && g->written == g->header.pixels && FEW_BITS(g)))
	writes(g->replaced, g->pixels, g->kind, g->canvas_room, g->saved_room, pointer(g->canvas), pointer(g->saved), heap, whole(palette), spot.now, spot.kept)
	GIF_GIVES(g)
	gives(g->pixels != GIF_RGBA && (returned || !FOLLOWED(g) || g->pixels == GIF_BGRA || g->kind != GIF_COLORS))
	gives(returned || g->pixels != GIF_SHARED || g->kind == GIF_INDICES)
	gives(before(g->pixels) == GIF_SHARED || (g->pixels != GIF_SHARED && (before(g->kind) == GIF_COLORS || g->kind != GIF_COLORS)))
	gives(returned || (NO_COLOR(g->header.control.transparent) && HAS_WORDS(g) && (!FOLLOWED(g) || CAN_DRAW(g, last))))
	writes(bytes(g->known, sizeof(g->known)), bytes(g->words, sizeof(g->words)))
	frees(g->canvas, g->saved)
	gives((g->saved_room == 0) == (before(g->saved_room) == 0) && (before(g->canvas_room) == 0 || g->canvas_room))
)
{
	const Control control = g->header.control;
	g->replaced = 0;
	if (!g->canvas_room) {
		if (!covers_all(g)) {
			g->pixels = GIF_BGRA;
			return 0;
		}
		g->kind = GIF_INDICES;
		set_colors(g);
		g->replaced = 1;
		return 0;
	}
	/* The pixels of the last frame become transparent, unless this one
	 * replaces them for ever. */
	if (g->disposal == BACKGROUND && !rect_empty(last) && (gif_uncovers(g->header.rect, control.disposal == PREVIOUS, last) || !has_no_holes(g)))
		return g->pixels == GIF_SHARED ? use_colors(g) : GIF_OTHER;
	if (g->kind == GIF_INDICES) {
		if (keeps_colors(g))
			return 0;
		/* With other colors, all indices would count as changes. */
		if (g->pixels == GIF_SHARED)
			return use_colors(g);
		if (control.disposal != PREVIOUS && covers_all(g)) {
			set_colors(g);
			g->replaced = 1;
			return 0;
		}
		const int status = use_words(g);
		if (status)
			return status;
	}
	gif_says_here(FOLLOWED(g) && HIT(g->header.rect));
	use_word_palette(control.transparent);
	return 0;
}

/* The canvas for the next frame, without its pixels. Proof: separate */
static int
prepare_canvas(Gif *g, Rect last)
PROMISE(
	GIF_NEEDS(g)
	needs(IN_CANVAS(last, g->width, g->height) && ANY_ENTRY && NO_COLOR(g->header.control.transparent) && HAS_WORDS(g) && NEW_OR_THERE(g))
	needs(!FOLLOWED(g) || (HAS_SCREEN(g, last) && HAS_COLOR(g) && g->written == g->header.pixels && FEW_BITS(g)))
	writes(g->replaced, g->pixels, g->kind, GIF_BLOCKS(g), whole(palette), spot.now, spot.kept, spot.here)
	GIF_GIVES(g)
	gives(returned == 0 || (returned == 413 && heap_can_fail) || (returned == GIF_OTHER && before(g->pixels) == GIF_VIDEO))
	gives(returned || (NO_COLOR(g->header.control.transparent) && HAS_WORDS(g) && (!FOLLOWED(g) || CAN_DRAW(g, last))))
	writes(bytes(g->known, sizeof(g->known)), bytes(g->words, sizeof(g->words)))
	frees(g->canvas, g->saved)
	gives((g->saved_room == 0) == (before(g->saved_room) == 0) && (before(g->canvas_room) == 0 || g->canvas_room))
	gives(returned || g->canvas_room)
	gives(before(g->pixels) == GIF_VIDEO || before(g->pixels) == GIF_SHARED ? g->pixels != GIF_RGBA : g->pixels == before(g->pixels) && g->kind == before(g->kind))
	gives(before(g->pixels) == GIF_SHARED || (g->pixels != GIF_SHARED && (before(g->kind) == GIF_COLORS || g->kind != GIF_COLORS)))
)
{
	const int status = g->pixels == GIF_VIDEO || g->pixels == GIF_SHARED ? prepare_video(g, last) : 0;
	return status || g->reserved ? status : reserve_canvas(g);
}

/* ---- Canvases ---- */

/* Draw the pixels of a row, over the canvas without the last frame. Proof: separate */
#define ROW_BEFORE(g, row, base, columns) (GIF_INDEXED(g) ? PIXEL_BEFORE(row, base, (columns).start, (columns).end) : \
	PIXEL_BEFORE((const uint32_t *) (row), (const uint32_t *) (base), (columns).start, (columns).end))
#define ROW_AFTER(g, row, columns, marks) (GIF_INDEXED(g) ? PIXEL_AFTER(row, marks, (columns).start, (columns).end) : \
	PIXEL_AFTER((const uint32_t *) (row), marks, (columns).start, (columns).end))
static void
draw_row(const Gif *g, int size, uint8_t *row, const uint8_t *base, const uint8_t *index, Span columns, uint16_t *marks)
PROMISE(
	needs(object(g, sizeof(Gif)) && NO_COLOR(g->header.control.transparent) && !spot.done && spot.lane >= -1 && spot.lane < MOST_SAMPLES)
	needs(columns.start >= 0 && columns.start <= columns.end && columns.end <= MOST_SAMPLES)
	needs(size == GIF_PIXEL(g) && object(row, size * columns.end) && object(marks, 2 * MARK_WORDS(columns.end)))
	needs(points(base, row) || object(base, size * columns.end))
	needs(missing(index) || object(index, columns.end - columns.start))
	needs(ROW_BEFORE(g, row, base, columns) && STAYS_MARKED(marks, columns.start, columns.end))
	needs(NOT_IN(columns.start, columns.end) || (GIF_INDEXED(g) ? OVER_INDEX(index, columns.start, g->header.control.transparent) : OVER_COLOR(index, columns.start)))
	writes(bytes(row + size * columns.start, size * (columns.end - columns.start)), spot.lane, spot.done)
	writes(bytes(marks + columns.start / GROUP, 2 * (MARK_WORDS(columns.end) - columns.start / GROUP)))
	gives(ROW_AFTER(g, row, columns, marks) && STAYS_MARKED(marks, columns.start, columns.end))
	gives(spot.lane == before(spot.lane) && !spot.done)
)
{
	(void) size;
	const int transparent = g->header.control.transparent;
	if (g->kind == GIF_INDICES)
		draw_part_indices(row, base, index, columns, marks, transparent);
	else
		draw_frame_part((uint32_t *) row, (const uint32_t *) base, index, columns, marks, transparent);
}

/* Draw `count` pixels of a row from column x on. In the other columns, the last frame has to go
 * if it doesn't stay. */
static void
draw_columns(const Gif *g, int size, uint8_t *row, const uint8_t *base, const uint8_t *index, Span columns, int x, int count, uint16_t *marks)
PROMISE(
	needs(object(g, sizeof(Gif)) && NO_COLOR(g->header.control.transparent) && !spot.done && !spot.marked && spot.lane >= -1 && spot.lane < MOST_SAMPLES)
	needs(columns.start >= 0 && columns.start <= x && columns.end >= 0 && columns.end <= MOST_SAMPLES && count >= 0 && x <= columns.end - count)
	needs(size == GIF_PIXEL(g) && object(row, size * columns.end) && object(marks, 2 * MARK_WORDS(columns.end)))
	needs(points(base, row) || object(base, size * columns.end))
	needs(object(index, count))
	needs(ROW_BEFORE(g, row, base, columns))
	needs(NOT_IN(columns.start, columns.end) || (NOT_IN(x, x + count) ? spot.next == spot.base && (g->disposal > KEEP || spot.next == spot.old) :
		GIF_INDEXED(g) ? OVER_INDEX(index, x, g->header.control.transparent) : OVER_COLOR(index, x)))
	writes(bytes(row + size * columns.start, size * (columns.end - columns.start)), spot.lane, spot.done, spot.marked)
	writes(bytes(marks + columns.start / GROUP, 2 * (MARK_WORDS(columns.end) - columns.start / GROUP)))
	gives(ROW_AFTER(g, row, columns, marks) && spot.lane == before(spot.lane) && !spot.done)
)
{
	if (g->disposal > KEEP) {
		draw_row(g, size, row, base, NULL, (Span) { columns.start, x }, marks);
		gif_says_marked(spot.old != spot.next && !NOT_IN(columns.start, x));
		draw_row(g, size, row, base, NULL, (Span) { x + count, columns.end }, marks);
		gif_says_marked(spot.old != spot.next && !NOT_IN(columns.start, columns.end) && NOT_IN(x, x + count));
	}
	draw_row(g, size, row, base, index, (Span) { x, x + count }, marks);
	gif_says_marked(0);
}

/* Draw row y of the frame, and remove the last one in these columns, which
 * contain both. Proof: cases FOR_INDICES */
static void
draw_frame_line(const Gif *g, int y, Rect last, Span columns)
PROMISE(
	GIF_DRAWS(g)
	needs(GIF_INDEXED(g) == (g->kind == GIF_INDICES))
	needs(y >= 0 && y < g->height && GIF_RECT(last, g->width, g->height))
	needs(columns.start >= 0 && columns.start <= columns.end && columns.end <= g->width)
	needs(last.w == 0 || (columns.start <= last.x && columns.end >= last.x + last.w))
	needs(g->header.rect.w == 0 || (columns.start <= g->header.rect.x && columns.end >= g->header.rect.x + g->header.rect.w))
	needs(NO_COLOR(g->header.control.transparent) && (!spot.drawn || any_row < y))
	needs(!FOLLOWED(g) || (HAS_NUMBERS(g, last) && g->written == g->header.pixels && PIXEL(g, g->canvas) == (spot.drawn ? spot.next : spot.old)))
	needs(!FOLLOWED(g) || !spot.drawn || spot.old == spot.next || PIXEL_MARKED(g))
	writes(whole(g->canvas), whole(g->line), whole(g->marks), spot.lane, spot.span, spot.done, spot.marked)
	gives(!FOLLOWED(g) || PIXEL(g, g->canvas) == (spot.drawn || (y == any_row && IN_SPAN(columns, any_column)) ? spot.next : spot.old))
	gives(!FOLLOWED(g) || !(spot.drawn || (y == any_row && IN_SPAN(columns, any_column))) || spot.old == spot.next || PIXEL_MARKED(g))
)
{
	uint16_t *const marks = g->marks + line_start(y, g->height, MARK_WORDS(g->width));
	const int size = GIF_PIXEL(g);
	uint8_t *const row = g->canvas + size * line_start(y, g->height, g->width);
	const uint8_t *const base = base_row(g, y, last, columns);
	const Span from = row_indices(g, y);
	const int count = from.end - from.start, x = count ? g->header.rect.x : columns.start;
	gif_says_apart(any_row, y, g->height, g->width);
	gif_says_apart(any_row, y, g->height, MARK_WORDS(g->width));
	gif_says_row(g, y);
	gif_says_done(0);
	gif_says_marked(0);
	clear_marks(marks, columns);
	draw_columns(g, size, row, base, g->indices + from.start, columns, x, count, marks);
}

/* Draw the frame. This rectangle contains it, and the last one if that has to
 * be removed. Proof: separate */
static void
draw_on_canvas(const Gif *g, Rect last, Rect all)
PROMISE(
	GIF_DRAWS(g)
	needs(GIF_RECT(last, g->width, g->height) && IN_CANVAS(all, g->width, g->height) && NO_COLOR(g->header.control.transparent))
	needs((g->disposal <= KEEP || HAS_ROOM(all, last)) && HAS_ROOM(all, g->header.rect))
	needs(!FOLLOWED(g) || (HAS_NUMBERS(g, last) && g->written == g->header.pixels && PIXEL(g, g->canvas) == spot.old && (g->disposal != PREVIOUS || HIT(all) || spot.base == spot.old)))
	writes(whole(g->canvas), whole(g->line), whole(g->marks), spot.lane, spot.span, spot.done, spot.marked, spot.drawn)
	gives(!FOLLOWED(g) || PIXEL(g, g->canvas) == spot.next)
	gives(!FOLLOWED(g) || (g->replaced ? PIXEL_MARKED(g) : spot.old == spot.next || (HIT(all) && PIXEL_MARKED(g))))
)
{
	for (int y = all.y; y < all.y + all.h; y++)
	LOOP(
		writes(y, whole(g->canvas), whole(g->line), whole(g->marks), spot.lane, spot.span, spot.done, spot.marked, spot.drawn)
		keeps(y >= all.y && y <= all.y + all.h)
		keeps(!FOLLOWED(g) || PIXEL(g, g->canvas) == (HIT(all) && any_row < y ? spot.next : spot.old))
		keeps(!FOLLOWED(g) || !(HIT(all) && any_row < y) || spot.old == spot.next || PIXEL_MARKED(g))
		lessens(all.y + all.h - y)
	)
	{
		gif_says_rows(HIT(all) && any_row < y);
		draw_frame_line(g, y, g->disposal > KEEP ? last : g->header.rect, (Span) { all.x, all.x + all.w });
	}
	/* The same indices are other colors now. */
	if (g->replaced)
		mark_all(g);
}

/* What draw_next_frame() promises. faults.c has a wrong one. */
#define DRAWS_FRAME PROMISE( \
	GIF_NEEDS(g) \
	needs(g->canvas_room && GIF_RECT(last, g->width, g->height) && object(frame, sizeof(GifFrame)) && NO_COLOR(g->header.control.transparent)) \
	needs(NEXT_TO_DRAW && (WALK_LOST || SAME_HEADER(g->header))) \
	needs(!FOLLOWED(g) || (CAN_DRAW(g, last) && g->written == g->header.pixels)) \
	writes(whole(&seen), whole(&spot)) \
	GIF_GIVES(g) \
	gives(returned == 0 || (returned == 413 && heap_can_fail)) \
	gives(returned || (ALL_DRAWN && seen.read == before(seen.read) && GIF_TIMED(frame))) \
	gives(returned || !FOLLOWED(g) || (HAS_SCREEN(g, g->header.rect) && CHANGE_MARKED(g, frame->changed))) \
	writes(g->disposal, g->empty, g->stale, g->saved_room, pointer(g->saved), heap, *frame) \
	writes(whole(g->canvas), whole(g->line), whole(g->marks); g->saved != NULL: whole(g->saved)) \
	gives(returned || IN_CANVAS(frame->changed, g->width, g->height)) \
)

/* Draw the frame whose indices are there, after the one with this rectangle. Proof: separate */
static int
draw_next_frame(Gif *g, Rect last, GifFrame *frame)
DRAWS_FRAME
{
	const Rect r = g->header.rect, all = g->disposal > KEEP ? rect_join(r, last) : r;
	const Control control = g->header.control;
	/* There is nothing to restore. */
	const int disposal = g->empty && control.disposal == PREVIOUS ? BACKGROUND : control.disposal;
	gif_says_numbers(g, last);
	if (disposal == PREVIOUS && g->disposal != PREVIOUS) {
		if (!g->saved_room && reserve_saved(g))
			return 413;
		save_canvas(g, last);
	}

	draw_on_canvas(g, last, all);

	/* What differs from the saved canvas now */
	if (g->disposal == PREVIOUS)
		g->stale = (Span) { 0 };
	if (g->stale.start >= g->stale.end)
		g->stale.start = g->stale.end = r.y;
	if (r.y < g->stale.start)
		g->stale.start = r.y;
	if (r.y + r.h > g->stale.end)
		g->stale.end = r.y + r.h;
	gif_says_image(g);
	g->empty = g->empty && disposal != KEEP;
	g->disposal = disposal;
	*frame = (GifFrame) { control.delay, all };
	return 0;
}

/* Read a frame, and make the canvas ready for it. Proof: separate */
static int
read_next_frame(Gif *g, const uint8_t *data, int size, Rect last)
PROMISE(
	GIF_NEEDS(g)
	needs(size >= 0 && size <= GIF_LARGEST && object(data, size) && IN_CANVAS(last, g->width, g->height))
	needs(GIF_NEXT(g, data, size) && WALK_FILE(data, size) && HAS_WORDS(g) && NEW_OR_THERE(g) && ALL_DRAWN && (!FOLLOWED(g) || HAS_SCREEN(g, last)))
	writes(whole(&walk), whole(&spot), SEEN_INDEX)
	gives(WALK_FILE(data, size))
	GIF_GIVES(g)
	gives(before(walk.status) != WALK_DAMAGED || WALK_LOST)
	gives(returned || (GIF_NEXT(g, data, size) && NO_COLOR(g->header.control.transparent) && HAS_WORDS(g)))
	gives(!returned || (returned == 413 && heap_can_fail) || (returned == GIF_OTHER && before(g->pixels) == GIF_VIDEO) || (returned == 422 && GIF_FAILS(g, data, size)))
	gives(returned || (GIF_ONE_MORE && NEXT_TO_DRAW && (WALK_LOST || SAME_HEADER(g->header))))
	gives(returned || !FOLLOWED(g) || (CAN_DRAW(g, last) && g->written == g->header.pixels))
	writes(g->header, g->written, g->position, whole(g->indices), LZW_VARIABLES)
	writes(g->replaced, g->pixels, g->kind, GIF_BLOCKS(g), whole(palette))
	writes(bytes(g->known, sizeof(g->known)), bytes(g->words, sizeof(g->words)))
	frees(g->canvas, g->saved)
	gives((g->saved_room == 0) == (before(g->saved_room) == 0) && (before(g->canvas_room) == 0 || g->canvas_room))
	gives(returned || g->canvas_room)
	gives(before(g->pixels) == GIF_VIDEO || before(g->pixels) == GIF_SHARED ? g->pixels != GIF_RGBA : g->pixels == before(g->pixels) && g->kind == before(g->kind))
	gives(before(g->pixels) == GIF_SHARED || (g->pixels != GIF_SHARED && (before(g->kind) == GIF_COLORS || g->kind != GIF_COLORS)))
)
{
	const int status = read_indices(g, data, size);
	return status ? status : prepare_canvas(g, last);
}

int
gif_to_video(Gif *g)
{
	if (g->pixels != GIF_SHARED || g->kind != GIF_INDICES)
		return 0;
	g->pixels = GIF_VIDEO;
	set_words(g);
	return 1;
}

int
gif_read(Gif *g, const uint8_t *data, size_t size, GifFrame *frame)
{
	const Rect last = g->header.rect;
	walk_file(data, size);
	const int status = read_next_frame(g, data, size, last);
	return status ? status : draw_next_frame(g, last, frame);
}

/* ---- Stills ---- */

/* Proof: separate */
int
gif_read_rows(Gif *g, const uint8_t *data, size_t size)
{
	walk_file(data, size);
	return read_indices(g, data, size);
}

unsigned
gif_colors(const Gif *g)
{
	uint8_t used[COLORS] = { 0 };
	unsigned n = 0;
	for (uint32_t i = 0; i < g->written; i++)
	COUNTS(i, g->written, whole(used))
		used[g->indices[GIF_FRONT + i]] = 1;
	if (g->file_w != g->width || g->file_h != g->height) {
		/* Only the part that stays counts. */
		memset(used, 0, sizeof(used));
		for (int y = 0; y < g->height; y++) LOOP() {
			const Span row = row_indices(g, y);
			for (int i = row.start; i < row.end; i++) LOOP()
				used[g->indices[i]] = 1;
		}
	}
	for (int i = 0; i < COLORS; i++)
	COUNTS(i, COLORS, n)
	{
		int first = used[i] && palette[i];
		for (int j = 0; j < i && first; j++)
		COUNTS(j, i, first)
			first = !used[j] || palette[j] != palette[i];
		n += first;
	}
	return n;
}

/* The colors of 16 indices. */
INLINE void
write_colors(uint32_t *to, const uint8_t *index)
PROMISE(
	needs(object(to, 4 * GROUP) && object(index, GROUP) && FOUR_GROUPS)
	writes(bytes(to, PRODUCT(4, GROUP)))
	gives(NOT_IN(0, GROUP) || to[spot.lane] == palette[index[spot.lane]])
)
{
	const vec indices = wasm_v128_load(index);
	wasm_v128_store(to, LOOK_UP(indices, 0));
	wasm_v128_store(to + 4, LOOK_UP(indices, 1));
	wasm_v128_store(to + 8, LOOK_UP(indices, 2));
	wasm_v128_store(to + 12, LOOK_UP(indices, 3));
}

void
gif_row(const Gif *g, int y, uint8_t *row)
{
	uint32_t *const out = (uint32_t *) row;
	const Span from = row_indices(g, y);
	gif_says_row(g, y);
	(void) product(4, GROUP);
	const uint8_t *const index = g->indices + from.start;
	const int count = from.end - from.start, x = count ? g->header.rect.x : 0, end = x + count;
	/* Transparent colors are zero, and so is the canvas below them. */
	gif_says_span(spot.lane < 0 ? -9 : 4 * spot.lane);
	clear_span(row, 4 * x);
	gif_says_span(spot.lane < 0 ? -9 : 4 * (spot.lane - end));
	clear_span(row + 4 * end, 4 * (g->width - end));
	int i = 0;
	gif_says_lane(-x);
#define ROW_DRAWN LOOP( \
		writes(i, bytes(out + x, 4 * count), spot.lane) \
		keeps(spot.lane == entered(spot.lane) && i >= 0 && i <= count && (NOT_IN(0, i) || (out + x)[spot.lane] == palette[index[spot.lane]])) \
		lessens(count - i) \
	)
	for (; i + GROUP <= count; i += GROUP)
	ROW_DRAWN
	{
		gif_says_lane(-i);
		write_colors(out + x + i, index + i);
		gif_says_lane(i);
	}
	for (; i < count; i++)
	ROW_DRAWN
		out[x + i] = palette[index[i]];
#undef ROW_DRAWN
}
