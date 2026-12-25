#include <stdlib.h>
#include <string.h>
#include "gif-lzw.h"
#include "simd.h"

/* For the last frame that was read, as BGRA or as words if the canvas has
 * these. A transparent color is zero. Its place is constant, because look_up()
 * needs less time then. */
static uint32_t palette[256] __attribute__((aligned(16)));

#define GIF_VARIABLES , whole(palette), LZW_VARIABLES
#include "gif-reader.h"
_Static_assert(GIF_MORE == LZW_ROOM && GIF_FRONT == LZW_FRONT, "these are the same");

enum {
	COLORS = GIF_PALETTE,
	KEEP = 1, BACKGROUND = 2, PREVIOUS = 3,
	GROUP = 16,                /* pixels with one word of marks */
};

/* Without such an extension */
static const Control usual = { -1, KEEP, 10 };

static unsigned
little(const uint8_t *p)
{
	return p[0] | p[1] << 8;
}

int
gif_plays(const uint8_t *p, size_t size)
{
	if (size < 17 || p[0] != 255 || p[1] != 11 || p[13] != 3 || p[14] != 1 ||
		(memcmp(p + 2, "NETSCAPE2.0", 11) && memcmp(p + 2, "ANIMEXTS1.0", 11)))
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
gif_restores(const uint8_t *p, size_t size)
{
	return size > 2 && p[0] == 0xf9 && disposal_of(p[2]) == PREVIOUS;
}

STEP void
read_colors(uint32_t *colors, const uint8_t *rgb, unsigned count, int rgba)
PROMISE(
	needs(count <= COLORS && object(colors, 4 * COLORS) && object(rgb, 3 * count))
	writes(bytes(colors, 4 * COLORS))
)
{
	for (unsigned i = 0; i < count; i++)
	COUNTS(i, count, bytes(colors, 4 * COLORS))
	{
		const uint8_t *const p = rgb + 3 * i;
		colors[i] = 0xff000000 | p[1] << 8 | (rgba ? p[0] | p[2] << 16 : p[2] | p[0] << 16);
	}
	memset(colors + count, 0, (COLORS - count) * 4);
}

Gif *
gif_new(const uint8_t *data, size_t size, int w, int h, GifPixels pixels)
{
	const int rgba = pixels == GIF_RGBA;
	const uint32_t count = product(h, w);
	(void) product(h, MARK_WORDS(w));
	(void) product(0, 0);
	Gif *const g = calloc(1, sizeof(*g));
	if (!g)
		return NULL;
	*g = (Gif) { .width = w, .height = h, .count = count, .colors = 2, .pixels = pixels, .empty = 1, .position = 13 };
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
	g->indices = malloc(GIF_FRONT + count + GIF_MORE);
	if (!g->indices) {
		gif_free(g);
		return NULL;
	}
	return g;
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
	needs(!g->reserved)
	writes(g->reserved, g->canvas_room, pointer(g->line), pointer(g->marks), pointer(g->canvas), heap)
	GIF_GIVES(g)
	gives(returned == 0 || returned == 413)
	gives(returned || g->canvas_room)
)
{
	const uint32_t room = GIF_BYTES(g) + GIF_BEHIND;
	uint8_t *const canvas = calloc(1, room), *const line = malloc(4 * g->width);
	uint16_t *const marks = malloc(2 * product(g->height, MARK_WORDS(g->width)) + 16);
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
	return 0;
}

static int
reserve_saved(Gif *g)
PROMISE(
	GIF_NEEDS(g)
	needs(g->canvas_room && !g->saved_room)
	writes(g->saved_room, g->stale, pointer(g->saved), heap)
	GIF_GIVES(g)
	gives(returned == 0 || returned == 413)
	gives(returned || g->saved_room)
)
{
	const uint32_t room = GIF_BYTES(g);
	uint8_t *const saved = malloc(room);
	if (!saved)
		return 413;
	g->saved = saved;
	g->saved_room = room;
	g->stale = (Span) { 0, g->height };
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
PROMISE(needs(height >= 1 && height <= MOST_SAMPLES && y >= 0 && y < height) writes() gives(returned >= 0 && returned < height))
{
	if (!interlace)
		return y;
	int before = 0;
	for (int pass = 0; pass < 4; pass++)
	LOOP(writes(pass, before) keeps(pass >= 0 && pass <= 4 && before >= 0 && before <= pass << 13) lessens(4 - pass))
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
)
{
	const Rect r = g->header.rect;
	if (y < r.y || y >= r.y + r.h)
		return (Span) { 0 };
	const uint32_t at = line_start(data_row(y - r.y, r.h, g->header.interlace), r.h, r.w);
	if (at >= g->written)
		return (Span) { 0 };
	const uint32_t left = g->written - at;
	return (Span) { GIF_FRONT + at, GIF_FRONT + at + (left < (uint32_t) r.w ? left : (uint32_t) r.w) };
}

/* Four pixels */
INLINE vec
look_up(uint32_t indices)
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
{
	vec below = wasm_v128_and(base, wasm_i32x4_eq(colors, wasm_i32x4_const_splat(0)));
	IN_ORDER(below);
	return wasm_v128_or(colors, below);
}

/* Store 16 pixels, and return their marks. */
INLINE unsigned
put_group(uint32_t *dst, vec a, vec b, vec c, vec d)
{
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

/* The promise of a function which writes row `dst` of a canvas from x to `end`,
 * and marks what changed. base is the same row without the last frame, which can
 * be that row itself. */
#define ON_ROW(dst, base, x, end, bytes_, marks) \
	needs((x) >= 0 && (x) <= (end) && (end) <= MOST_SAMPLES && object(dst, (bytes_) * (end)) && object(marks, 2 * MARK_WORDS(end))) \
	needs(points(base, dst) || object(base, (bytes_) * (end))) \
	writes(whole(dst), whole(marks))
#define ON_GROUPS(dst, base, groups, bytes_, marks) \
	needs((groups) >= 1 && (groups) <= MOST_SAMPLES / GROUP && object(dst, (bytes_) * GROUP * (groups)) && object(marks, 2 * (groups))) \
	needs(points(base, dst) || object(base, (bytes_) * GROUP * (groups))) \
	writes(whole(dst), whole(marks))

/* Draw groups of 16 pixels over a row of the canvas. base is the same row
 * without the last frame, which stays if they are the same. Proof: any-loads */
INLINE void
draw_colors(uint32_t *dst, const uint32_t *base, const uint8_t *index, int groups, uint16_t *marks, int transparent, const int in_place)
PROMISE(
	ON_GROUPS(dst, base, groups, 4, marks)
	needs(object(index, GROUP * groups) && !in_place == (base != dst))
)
{
	const vec hidden = wasm_i8x16_splat(transparent);
	/* No bits at all if there is no transparent color. */
	const int all = transparent >= 0 ? 0xffff : 0x10000;
	WALKS(dst);
	WALKS(base);
	WALKS(index);
	WALKS(marks);
#define WALKED_ALL(n) (WALKED(dst, 4 * GROUP * (n)) && WALKED(base, 4 * GROUP * (n)) && WALKED(index, GROUP * (n)) && WALKED(marks, 2 * (n)))
	for (; groups > 0; groups--, dst += GROUP, base += GROUP, index += GROUP, marks++)
	LOOP(
		writes(groups, dst, base, index, marks, whole(dst), whole(marks))
		keeps(groups >= 0 && groups <= entered(groups) && WALKED_ALL(entered(groups) - groups))
		lessens(groups)
	)
	{
		AGAIN(dst);
		AGAIN(base);
		AGAIN(index);
		AGAIN(marks);
		const vec indices = wasm_v128_load(index);
		const int nothing = (int) wasm_i8x16_bitmask(wasm_i8x16_eq(indices, hidden)) == all;
		if (nothing && in_place) {
			*marks = 0;
			continue;
		}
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
		*marks = put_group(dst, c0, c1, c2, c3);
	}
#undef WALKED_ALL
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
{
	const vec indices = wasm_v128_load(index);
	const vec a = blend(LOOK_UP(indices, 0), wasm_v128_load(base)), b = blend(LOOK_UP(indices, 1), wasm_v128_load(base + 4));
	const vec c = blend(LOOK_UP(indices, 2), wasm_v128_load(base + 8)), d = blend(LOOK_UP(indices, 3), wasm_v128_load(base + 12));
	return put_group(dst, a, b, c, d);
}

/* Draw the first and the last 16 of these pixels, if there are some before or behind the
 * groups. Those that belong to a group are the same already, so they get no marks. */
STEP void
draw_ends(uint32_t *row, const uint32_t *base, const uint8_t *index, int x, int end, uint16_t *marks)
PROMISE(
	ON_ROW(row, base, x, end, 4, marks)
	needs(end - x >= GROUP && object(index, end - x))
)
{
	const int last = end - GROUP;
	if (x % GROUP)
		add_marks(marks, x, draw_group(row + x, base + x, index));
	if (end % GROUP)
		add_marks(marks, last, draw_group(row + last, base + last, index + (last - x)));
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

STEP void
restore_groups(uint32_t *dst, const uint32_t *base, int groups, uint16_t *marks)
PROMISE(ON_GROUPS(dst, base, groups, 4, marks))
{
	for (int i = 0; i < groups; i++)
	COUNTS(i, groups, whole(dst), whole(marks))
	{
		const uint32_t *const b = base + GROUP * i;
		const vec b3 = wasm_v128_load(b + 12), b0 = wasm_v128_load(b), b1 = wasm_v128_load(b + 4), b2 = wasm_v128_load(b + 8);
		marks[i] = put_group(dst + GROUP * i, b0, b1, b2, b3);
	}
}

/* The same for any pixels of a row, from column x to `end`. Without an index
 * for each, they are not part of the frame. */
static void
draw_pixels(uint32_t *row, const uint32_t *base, const uint8_t *index, int x, int end, uint16_t *marks)
PROMISE(
	ON_ROW(row, base, x, end, 4, marks)
	needs(missing(index) || object(index, end - x))
)
{
	for (int i = 0; i < end - x; i++)
	COUNTS(i, end - x, whole(row), whole(marks))
	{
		const int at = x + i;
		const uint32_t color = index ? palette[index[i]] : 0, new = color ? color : base[at];
		marks[at / GROUP] |= (new != row[at]) << at % GROUP;
		row[at] = new;
	}
}

static void
draw_frame_part(uint32_t *row, const uint32_t *base, const uint8_t *index, Span columns, uint16_t *marks, int transparent)
PROMISE(
	ON_ROW(row, base, columns.start, columns.end, 4, marks)
	needs(missing(index) || object(index, columns.end - columns.start))
)
{
	const int x = columns.start, end = columns.end, first = (x + GROUP - 1) / GROUP, groups = end / GROUP - first;
	if (!index && row == base)
		return;
	const int start = GROUP * first, stop = GROUP * (first + groups);
	if (index && end - x >= GROUP) {
		if (groups > 0 && row == base)
			draw_groups(row + start, index + (start - x), groups, marks + first, transparent);
		else if (groups > 0)
			draw_groups_over(row + start, base + start, index + (start - x), groups, marks + first, transparent);
		draw_ends(row, base, index, x, end, marks);
	}
	else if (index || groups <= 0)
		draw_pixels(row, base, index, x, end, marks);
	else {
		draw_pixels(row, base, NULL, x, start, marks);
		restore_groups(row + start, base + start, groups, marks + first);
		draw_pixels(row, base, NULL, stop, end, marks);
	}
}

/* ---- Rows of bytes ---- */

INLINE unsigned
draw_index_group(uint8_t *dst, const uint8_t *base, const uint8_t *index, vec color, vec any)
{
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

/* Like draw_colors(), for a canvas with an index for each pixel. Many frames are mostly
 * transparent, in long runs. */
STEP void
draw_indices(uint8_t *dst, const uint8_t *base, const uint8_t *index, int groups, uint16_t *marks, int transparent)
PROMISE(
	ON_GROUPS(dst, base, groups, 1, marks)
	needs(object(index, GROUP * groups))
)
{
	HIDING(transparent);
	const int in_place = base == dst && transparent >= 0;
	int i = 0;
#define DRAW(k) marks[i + (k)] = draw_index_group(dst + GROUP * (i + (k)), base + GROUP * (i + (k)), index + GROUP * (i + (k)), color, any)
	for (; i + 4 <= groups; i += 4)
	COUNTS(i, groups, whole(dst), whole(marks))
	{
		if (in_place && all_equal(index + GROUP * i, color)) {
			wasm_v128_store64_lane(marks + i, wasm_i32x4_const_splat(0), 0);
			continue;
		}
		DRAW(0);
		DRAW(1);
		DRAW(2);
		DRAW(3);
	}
	for (; i < groups; i++)
	COUNTS(i, groups, whole(dst), whole(marks))
		DRAW(0);
#undef DRAW
}

/* Like draw_ends() */
STEP void
draw_index_ends(uint8_t *row, const uint8_t *base, const uint8_t *index, int x, int end, uint16_t *marks, int transparent)
PROMISE(
	ON_ROW(row, base, x, end, 1, marks)
	needs(end - x >= GROUP && object(index, end - x))
)
{
	HIDING(transparent);
	const int last = end - GROUP;
	if (x % GROUP)
		add_marks(marks, x, draw_index_group(row + x, base + x, index, color, any));
	if (end % GROUP)
		add_marks(marks, last, draw_index_group(row + last, base + last, index + (last - x), color, any));
}

static void
draw_single_indices(uint8_t *row, const uint8_t *base, const uint8_t *index, int x, int end, uint16_t *marks, int transparent)
PROMISE(
	ON_ROW(row, base, x, end, 1, marks)
	needs(missing(index) || object(index, end - x))
)
{
	for (int i = 0; i < end - x; i++)
	COUNTS(i, end - x, whole(row), whole(marks))
	{
		const int at = x + i;
		const uint8_t new = !index || index[i] == transparent ? base[at] : index[i];
		marks[at / GROUP] |= (new != row[at]) << at % GROUP;
		row[at] = new;
	}
}

/* The row becomes the one below, where the frame has no pixels. */
STEP void
restore_indices(uint8_t *dst, const uint8_t *base, int groups, uint16_t *marks)
PROMISE(ON_GROUPS(dst, base, groups, 1, marks))
{
	for (int i = 0; i < groups; i++)
	COUNTS(i, groups, whole(dst), whole(marks))
	{
		const int at = GROUP * i;
		const vec new = wasm_v128_load(base + at);
		marks[i] = wasm_i8x16_bitmask(wasm_i8x16_eq(new, wasm_v128_load(dst + at))) ^ 0xffff;
		wasm_v128_store(dst + at, new);
	}
}

static void
draw_part_indices(uint8_t *row, const uint8_t *base, const uint8_t *index, Span columns, uint16_t *marks, int transparent)
PROMISE(
	ON_ROW(row, base, columns.start, columns.end, 1, marks)
	needs(missing(index) || object(index, columns.end - columns.start))
)
{
	const int x = columns.start, end = columns.end, first = (x + GROUP - 1) / GROUP, groups = end / GROUP - first;
	if (!index && row == base)
		return;
	const int start = GROUP * first, stop = GROUP * (first + groups);
	if (index && end - x >= GROUP) {
		if (groups > 0)
			draw_indices(row + start, base + start, index + (start - x), groups, marks + first, transparent);
		draw_index_ends(row, base, index, x, end, marks, transparent);
	}
	else if (index || groups <= 0)
		draw_single_indices(row, base, index, x, end, marks, transparent);
	else {
		draw_single_indices(row, base, NULL, x, start, marks, transparent);
		restore_indices(row + start, base + start, groups, marks + first);
		draw_single_indices(row, base, NULL, stop, end, marks, transparent);
	}
}

/* ---- Frames ---- */

/* Behind the sub-blocks from a place on */
static int
skip_blocks(const uint8_t *data, int size, int at)
PROMISE(
	needs(size >= 0 && size <= GIF_LARGEST && object(data, size) && at >= 0 && at <= GIF_LARGEST + 2)
	writes()
	gives(returned > at && returned <= GIF_LARGEST + 256)
)
{
	while (at < size && data[at])
	LOOP(writes(at) keeps(at >= entered(at) && at <= GIF_LARGEST + 255) lessens(GIF_LARGEST + 256 - at))
		at += data[at] + 1;
	return at + 1;
}

/* Read the header of the next frame, and its palette. */
static int
read_header(Gif *g, const uint8_t *data, int size)
PROMISE(
	needs(GIF(g) && g->position >= 0 && g->position <= GIF_LARGEST + 256)
	needs(size >= 0 && size <= GIF_LARGEST && object(data, size))
	writes(g->header, whole(palette))
	gives(GIF_HEADER(g, g->header))
	gives(returned || (g->header.data <= size && (g->header.pixels == 0 || (g->header.bits >= 1 && g->header.bits < LZW_BITS))))
)
{
	Header *const h = &g->header;
	int at = g->position;
	*h = (Header) { .control = usual };
	(void) product(0, 0);
	while (size - at > 10 && data[at] == 0x21)
	LOOP(
		writes(at, h->control)
		keeps(at >= 0 && at <= GIF_LARGEST + 256 && h->control.transparent >= -1 && h->control.transparent <= 255)
		lessens(GIF_LARGEST + 256 - at)
	)
	{
		const uint8_t *const p = data + at;
		if (p[1] == 0xf9) {
			h->control.delay = little(p + 4);
			if (p[3] & 1)
				h->control.transparent = p[6];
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
	const uint8_t *const p = data + at;
	const Rect r = { little(p + 1), little(p + 3), little(p + 5), little(p + 7) };
	if (r.x + r.w > g->width || r.y + r.h > g->height)
		return 422;
	h->interlace = p[9] & 64;
	h->colors = g->colors;
	at += 10;
	if (p[9] & 128) {
		h->colors = 2 << (p[9] & 7);
		if (size - at < 3 * (int) h->colors + 2)
			return 422;
		read_colors(palette, data + at, h->colors, g->pixels == GIF_RGBA);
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
	if (rect_empty(r)) {
		/* Such an image only takes its time. */
		h->control.disposal = KEEP;
		return 0;
	}
	if (h->bits < 1 || h->bits >= LZW_BITS)
		return 422;
	/* No more than the canvas has */
	inside(r.y, r.h, g->height, g->width);
	exchanged(r.h, g->width);
	inside(r.x, r.w, g->width, r.h);
	exchanged(r.w, r.h);
	h->rect = r;
	h->pixels = product(r.h, r.w);
	return 0;
}

/* Read the next frame without its place on the canvas. */
static int
read_indices(Gif *g, const uint8_t *data, int size)
PROMISE(
	needs(GIF(g) && GIF_STATE(g) && size >= 0 && size <= GIF_LARGEST && object(data, size))
	writes(g->header, g->written, g->position, whole(g->indices), whole(palette), LZW_VARIABLES)
	gives(GIF_STATE(g))
)
{
	const int status = read_header(g, data, size);
	g->written = 0;
	if (status)
		return status;
	const Header *const h = &g->header;
	if (h->pixels)
		g->written = lzw_decode(data, h->data, size, h->bits, g->indices, h->pixels);
	g->position = skip_blocks(data, size, h->data);
	return 0;
}

static void
copy_span(uint8_t *dst, const uint8_t *src, int n)
PROMISE(needs(n >= 0 && n <= 1 << 28 && object(dst, n) && object(src, n)) writes(bytes(dst, n)))
{
	int i = 0;
	for (; i + 16 <= n; i += 16)
	COUNTS(i, n, bytes(dst, n))
		wasm_v128_store(dst + i, wasm_v128_load(src + i));
	for (; i < n; i++)
	COUNTS(i, n, bytes(dst, n))
		dst[i] = src[i];
}

static void
clear_span(uint8_t *dst, int n)
PROMISE(needs(n >= 0 && n <= 1 << 28 && object(dst, n)) writes(bytes(dst, n)))
{
	vec zero = wasm_i32x4_const_splat(0);
	int i = 0;
	for (; i + 16 <= n; i += 16)
	COUNTS(i, n, bytes(dst, n))
	{
		IN_ORDER(zero);
		wasm_v128_store(dst + i, zero);
	}
	for (; i < n; i++)
	COUNTS(i, n, bytes(dst, n))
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
)
{
	const int words = MARK_WORDS(g->width), rest = g->width % GROUP;
	memset(g->marks, 0xff, 2 * product(g->height, words));
	for (int y = 0; rest && y < g->height; y++)
	COUNTS(y, g->height, whole(g->marks))
		g->marks[line_start(y, g->height, words) + words - 1] = (1 << rest) - 1;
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
	needs(g->saved_room && IN_CANVAS(last, g->width, g->height))
	writes(whole(g->saved), g->stale)
	gives(g->stale.start == 0 && g->stale.end == 0)
)
{
	const int size = GIF_PIXEL(g), w = g->width, h = g->height, rows = g->stale.end - g->stale.start;
	const uint32_t from = size * lines_start(g->stale.start, rows, h, w);
	copy_span(g->saved + from, g->canvas + from, size * product(rows, w));
	if (g->disposal == BACKGROUND)
		for (int y = last.y; y < last.y + last.h; y++)
		COUNTS(y, last.y + last.h, whole(g->saved))
			clear_span(g->saved + size * (line_start(y, h, w) + last.x), size * last.w);
	g->stale = (Span) { 0 };
}

/* A row of the canvas without the last frame, at least in these columns,
 * which contain it */
static const uint8_t *
base_row(const Gif *g, int y, Rect last, Span columns)
{
	const int size = GIF_PIXEL(g);
	const uint32_t at = size * line_start(y, g->height, g->width);
	if (g->disposal == PREVIOUS && g->saved_room)
		return g->saved + at;
	if (g->disposal != BACKGROUND || y < last.y || y >= last.y + last.h)
		return g->canvas + at;
	const int behind = last.x + last.w;
	copy_span(g->line + size * columns.start, g->canvas + at + size * columns.start, size * (last.x - columns.start));
	clear_span(g->line + size * last.x, size * last.w);
	copy_span(g->line + size * behind, g->canvas + at + size * behind, size * (columns.end - behind));
	return g->line;
}

/* ---- Colors of video ---- */

/* BT.601, with 219 steps for the brightness and 224 for the others */
#define BRIGHT(x) (16 * (x) * 219 / 255)
#define TINT(x) (4 * (x) * 224 / 255)

uint32_t
video_color(uint32_t bgra)
{
	const float r = bgra >> 16 & 255, g = bgra >> 8 & 255, b = bgra & 255;
	const float light = 0.299f * r + 0.587f * g + 0.114f * b;
	const unsigned y = BRIGHT(light) + 0.5f;
	const unsigned u = 4 * 112 + TINT(b - light) / 1.772f + 0.5f, v = 4 * 112 + TINT(r - light) / 1.402f + 0.5f;
	return y >> 6 << 26 | u << 16 | (y & 63) << 10 | v;
}

/* Whether a frame has an index behind its palette */
static int
misses_colors(const Gif *g)
PROMISE(needs(GIF(g) && GIF_STATE(g)) writes())
{
	const unsigned colors = g->header.colors;
	if (g->header.bits < 9 && 1u << g->header.bits <= colors)
		return 0;
	for (uint32_t i = 0; i < g->written; i++)
	COUNTS(i, g->written)
		if (g->indices[GIF_FRONT + i] >= colors)
			return 1;
	return 0;
}

/* Are all pixels of the frame opaque? */
static int
has_no_holes(const Gif *g)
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

/* Take the palette of the frame for a canvas of indices. */
static void
set_colors(Gif *g)
PROMISE(GIF_COLORED(g) writes(bytes(g->known, sizeof(g->known)), bytes(g->words, sizeof(g->words))))
{
	const int transparent = g->header.control.transparent;
	memcpy(g->known, palette, sizeof(palette));
	if (transparent >= 0)
		g->known[transparent] = g->header.hidden;
	for (int i = 0; i < COLORS; i++)
	COUNTS(i, COLORS, bytes(g->words, sizeof(g->words)))
		g->words[i] = video_color(g->known[i]);
}

static int
same_colors(const Gif *g)
PROMISE(GIF_COLORED(g) writes())
{
	const int transparent = g->header.control.transparent;
	for (int i = 0; i < COLORS; i += 4)
	LOOP(writes(i) keeps(i >= 0 && i <= COLORS && i % 4 == 0) lessens(COLORS - i))
	{
		vec equal = wasm_i32x4_eq(wasm_v128_load(palette + i), wasm_v128_load(g->known + i));
		if (transparent >= 0 && transparent / 4 == i / 4)
			equal = wasm_v128_or(equal, wasm_i32x4_eq(wasm_v128_load(palette + i), wasm_i32x4_const_splat(0)));
		if (!wasm_i32x4_all_true(equal))
			return 0;
	}
	return 1;
}

/* The words of these indices */
static void
write_words(const uint32_t words[COLORS], const uint8_t *indices, uint32_t *out, uint32_t count)
PROMISE(
	needs(count <= 1 << 26 && object(words, 4 * COLORS) && object(indices, count) && object(out, 4 * count))
	writes(whole(out))
)
{
	for (uint32_t i = 0; i < count; i++)
	COUNTS(i, count, whole(out))
		out[i] = words[indices[i]];
}

/* From now on, the canvas has a word for each pixel instead of an index. */
static int
use_words(Gif *g)
PROMISE(
	GIF_NEEDS(g)
	needs(g->kind == GIF_INDICES && g->canvas_room)
	writes(g->kind, g->canvas_room, g->saved_room, pointer(g->canvas), pointer(g->saved), heap)
	frees(g->canvas, g->saved)
	GIF_GIVES(g)
	gives(returned == 0 || returned == 413)
	gives(g->canvas_room && (g->saved_room == 0) == (before(g->saved_room) == 0))
)
{
	const uint32_t count = g->count;
	uint32_t *const canvas = malloc(4 * count + GIF_BEHIND), *const saved = g->saved_room ? malloc(4 * count) : NULL;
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
	return 0;
}

/* Prepare the canvas and the palette for the next frame of an opaque
 * animation. Proof: no-tables */
static int
prepare_video(Gif *g, Rect last)
PROMISE(
	GIF_NEEDS(g)
	needs(IN_CANVAS(last, g->width, g->height))
	writes(g->replaced, g->pixels, g->kind, g->canvas_room, g->saved_room, pointer(g->canvas), pointer(g->saved), heap, whole(palette))
	writes(bytes(g->known, sizeof(g->known)), bytes(g->words, sizeof(g->words)))
	frees(g->canvas, g->saved)
	GIF_GIVES(g)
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
	if (g->disposal == BACKGROUND && !rect_empty(last) &&
		(control.disposal == PREVIOUS || !rect_contains(g->header.rect, last) || !has_no_holes(g)))
		return GIF_OTHER;
	if (g->kind == GIF_INDICES) {
		if (same_colors(g) && !misses_colors(g))
			return 0;
		if (control.disposal != PREVIOUS && covers_all(g)) {
			set_colors(g);
			g->replaced = 1;
			return 0;
		}
		const int status = use_words(g);
		if (status)
			return status;
	}
	for (int i = 0; i < COLORS; i++)
	COUNTS(i, COLORS, whole(palette))
		palette[i] = palette[i] ? video_color(palette[i]) : 0;
	return 0;
}

/* The canvas for the next frame, without its pixels */
static int
prepare_canvas(Gif *g, Rect last)
PROMISE(
	GIF_NEEDS(g)
	needs(IN_CANVAS(last, g->width, g->height))
	writes(g->replaced, g->pixels, g->kind, GIF_BLOCKS(g), whole(palette))
	writes(bytes(g->known, sizeof(g->known)), bytes(g->words, sizeof(g->words)))
	frees(g->canvas, g->saved)
	GIF_GIVES(g)
	gives((g->saved_room == 0) == (before(g->saved_room) == 0) && (before(g->canvas_room) == 0 || g->canvas_room))
	gives(returned || g->canvas_room)
	gives(before(g->pixels) == GIF_VIDEO || (g->pixels == before(g->pixels) && g->kind == before(g->kind)))
)
{
	const int status = g->pixels == GIF_VIDEO ? prepare_video(g, last) : 0;
	return status || g->reserved ? status : reserve_canvas(g);
}

/* ---- Canvases ---- */

/* Draw the pixels of a row, over the canvas without the last frame. */
static void
draw_row(const Gif *g, uint8_t *row, const uint8_t *base, const uint8_t *index, Span columns, uint16_t *marks)
{
	const int transparent = g->header.control.transparent;
	if (g->kind == GIF_INDICES)
		draw_part_indices(row, base, index, columns, marks, transparent);
	else
		draw_frame_part((uint32_t *) row, (const uint32_t *) base, index, columns, marks, transparent);
}

/* Draw row y of the frame, and remove the last one in these columns, which
 * contain both. */
static void
draw_frame_line(const Gif *g, int y, Rect last, Span columns)
PROMISE(
	GIF_DRAWS(g)
	needs(y >= 0 && y < g->height && GIF_RECT(last, g->width, g->height))
	needs(columns.start >= 0 && columns.start <= columns.end && columns.end <= g->width)
	needs(last.w == 0 || (columns.start <= last.x && columns.end >= last.x + last.w))
	needs(g->header.rect.w == 0 || (columns.start <= g->header.rect.x && columns.end >= g->header.rect.x + g->header.rect.w))
	writes(whole(g->canvas), whole(g->line), whole(g->marks))
)
{
	uint16_t *const marks = g->marks + line_start(y, g->height, MARK_WORDS(g->width));
	uint8_t *const row = g->canvas + GIF_PIXEL(g) * line_start(y, g->height, g->width);
	const uint8_t *const base = base_row(g, y, last, columns);
	const Span from = row_indices(g, y);
	const int count = from.end - from.start, x = count ? g->header.rect.x : columns.start;
	clear_marks(marks, columns);
	if (g->disposal > KEEP) {
		draw_row(g, row, base, NULL, (Span) { columns.start, x }, marks);
		draw_row(g, row, base, NULL, (Span) { x + count, columns.end }, marks);
	}
	draw_row(g, row, base, g->indices + from.start, (Span) { x, x + count }, marks);
}

/* Draw the frame. This rectangle contains it, and the last one if that has to
 * be removed. */
static void
draw_on_canvas(const Gif *g, Rect last, Rect all)
PROMISE(
	GIF_DRAWS(g)
	needs(GIF_RECT(last, g->width, g->height) && IN_CANVAS(all, g->width, g->height))
	needs(g->disposal <= KEEP || last.w == 0 || (all.x <= last.x && all.x + all.w >= last.x + last.w))
	needs(g->header.rect.w == 0 || (all.x <= g->header.rect.x && all.x + all.w >= g->header.rect.x + g->header.rect.w))
	writes(whole(g->canvas), whole(g->line), whole(g->marks))
)
{
	for (int y = all.y; y < all.y + all.h; y++)
	COUNTS(y, all.y + all.h, whole(g->canvas), whole(g->line), whole(g->marks))
		draw_frame_line(g, y, g->disposal > KEEP ? last : g->header.rect, (Span) { all.x, all.x + all.w });
	/* The same indices are other colors now. */
	if (g->replaced)
		mark_all(g);
}

/* Draw the frame whose indices are there, after the one with this rectangle. */
static int
draw_next_frame(Gif *g, Rect last, GifFrame *frame)
PROMISE(
	GIF_NEEDS(g)
	needs(g->canvas_room && GIF_RECT(last, g->width, g->height) && object(frame, sizeof(GifFrame)))
	writes(g->disposal, g->empty, g->stale, g->saved_room, pointer(g->saved), heap, *frame)
	writes(whole(g->canvas), whole(g->line), whole(g->marks); g->saved != NULL: whole(g->saved))
	GIF_GIVES(g)
	gives(returned || IN_CANVAS(frame->changed, g->width, g->height))
)
{
	const Rect r = g->header.rect, all = g->disposal > KEEP ? rect_join(r, last) : r;
	const Control control = g->header.control;
	/* There is nothing to restore. */
	const int disposal = g->empty && control.disposal == PREVIOUS ? BACKGROUND : control.disposal;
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
	g->empty = g->empty && disposal != KEEP;
	g->disposal = disposal;
	*frame = (GifFrame) { control.delay, all };
	return 0;
}

/* Read a frame, and make the canvas ready for it. */
static int
read_next_frame(Gif *g, const uint8_t *data, int size, Rect last)
PROMISE(
	GIF_NEEDS(g)
	needs(size >= 0 && size <= GIF_LARGEST && object(data, size) && IN_CANVAS(last, g->width, g->height))
	writes(g->header, g->written, g->position, whole(g->indices), LZW_VARIABLES)
	writes(g->replaced, g->pixels, g->kind, GIF_BLOCKS(g), whole(palette))
	writes(bytes(g->known, sizeof(g->known)), bytes(g->words, sizeof(g->words)))
	frees(g->canvas, g->saved)
	GIF_GIVES(g)
	gives((g->saved_room == 0) == (before(g->saved_room) == 0) && (before(g->canvas_room) == 0 || g->canvas_room))
	gives(returned || g->canvas_room)
	gives(before(g->pixels) == GIF_VIDEO || (g->pixels == before(g->pixels) && g->kind == before(g->kind)))
)
{
	const int status = read_indices(g, data, size);
	return status ? status : prepare_canvas(g, last);
}

/* Proof: no-tables */
int
gif_read(Gif *g, const uint8_t *data, size_t size, GifFrame *frame)
{
	const Rect last = g->header.rect;
	const int status = read_next_frame(g, data, size, last);
	return status ? status : draw_next_frame(g, last, frame);
}

/* ---- Stills ---- */

int
gif_read_rows(Gif *g, const uint8_t *data, size_t size)
{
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

void
gif_row(const Gif *g, int y, uint8_t *row)
{
	uint32_t *const out = (uint32_t *) row;
	const Span from = row_indices(g, y);
	const uint8_t *const index = g->indices + from.start;
	const int count = from.end - from.start, x = count ? g->header.rect.x : 0, end = x + count;
	/* Transparent colors are zero, and so is the canvas below them. */
	clear_span(row, 4 * x);
	clear_span(row + 4 * end, 4 * (g->width - end));
	int i = 0;
	for (; i + GROUP <= count; i += GROUP)
	COUNTS(i, count, whole(row))
	{
		const vec indices = wasm_v128_load(index + i);
		uint32_t *const to = out + x + i;
		wasm_v128_store(to, LOOK_UP(indices, 0));
		wasm_v128_store(to + 4, LOOK_UP(indices, 1));
		wasm_v128_store(to + 8, LOOK_UP(indices, 2));
		wasm_v128_store(to + 12, LOOK_UP(indices, 3));
	}
	for (; i < count; i++)
	COUNTS(i, count, whole(row))
		out[x + i] = palette[index[i]];
}
