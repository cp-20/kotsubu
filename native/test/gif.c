/* gif-reader.c: animations from random frames, whose canvases are known */
#include "../gif-reader.h"
#include "../marks.h"
#include "check.h"

typedef struct {
	uint8_t *data;
	size_t size, room;
} File;

typedef struct {
	Rect at;
	int delay, disposal, transparent, interlaced;
	uint32_t colors[256];          /* zero for a transparent pixel */
	size_t data;                   /* where the codes start in the file */
	uint32_t *pixels;
} Frame;

static long frames, indexed, worded, recolored;

static void
put(File *f, const void *data, size_t n)
{
	if (f->size + n > f->room) {
		f->room = 2 * (f->size + n);
		f->data = realloc(f->data, f->room);
	}
	memcpy(f->data + f->size, data, n);
	f->size += n;
}

static void
put8(File *f, int v)
{
	const uint8_t b = v;
	put(f, &b, 1);
}

static void
put16(File *f, int v)
{
	put8(f, v);
	put8(f, v >> 8);
}

/* ---- LZW ---- */

typedef struct {
	File *out;
	uint8_t block[256];
	int filled, count;
	uint32_t bits;
} Codes;

static void
end_block(Codes *c)
{
	put8(c->out, c->filled);
	put(c->out, c->block, c->filled);
	c->filled = 0;
}

static void
put_code(Codes *c, int code, int width)
{
	c->bits |= (uint32_t) code << c->count;
	for (c->count += width; c->count >= 8; c->count -= 8, c->bits >>= 8) {
		c->block[c->filled++] = c->bits;
		/* Encoders can end a block at any time. */
		if (c->filled == 255 || !some(2000))
			end_block(c);
	}
}

/* A full table is cleared, or stays in use, which is sure for large frames. */
static void
compress(File *f, const uint8_t *p, size_t n, int size)
{
	enum { MOST = 4096 };
	static int16_t next[MOST][256];
	const int clear = 1 << size, large = n > 1000000, keep = large || some(3), early = large || some(4) ? 0 : 300 + some(3000);
	put8(f, size);
	Codes c = { .out = f };
	int entries = clear + 2, width = size + 1, current = -1;
	memset(next, -1, entries * sizeof(next[0]));
	put_code(&c, clear, width);
	for (size_t i = 0; i < n; i++) {
		if (current < 0) {
			current = p[i];
			continue;
		}
		if (next[current][p[i]] >= 0) {
			current = next[current][p[i]];
			continue;
		}
		put_code(&c, current, width);
		if (entries < MOST) {
			memset(next[entries], -1, sizeof(next[0]));
			next[current][p[i]] = entries++;
			/* The decoder is one entry behind. */
			if (entries - 1 == 1 << width && width < 12)
				width++;
		}
		if ((entries == MOST && !keep) || (early && entries > early)) {
			put_code(&c, clear, width);
			entries = clear + 2;
			memset(next, -1, entries * sizeof(next[0]));
			width = size + 1;
		}
		current = p[i];
	}
	if (n)
		put_code(&c, current, width);
	put_code(&c, clear + 1, width);
	if (c.count)
		put_code(&c, 0, 8 - c.count);
	if (c.filled)
		end_block(&c);
	put8(f, 0);
}

/* Returns the number of pixels, or -1 for an impossible code. */
static long
decompress(const uint8_t *p, const uint8_t *end, uint8_t *out, size_t n)
{
	/* An entry is another one and the pixel behind it. */
	static struct {
		int start, last;
	} entry[4096];
	const int size = *p++, clear = 1 << smaller(size, 12);
	/* Indices have at most eight bits. */
	if (size < 1 || size > 8)
		return -1;
	size_t done = 0;
	uint32_t bits = 0;
	int count = 0, block = 0, entries = clear + 2, width = size + 1, before = -1;
	while (done < n) {
		for (; count < width; count += 8, block--) {
			if (!block && p < end)
				block = *p++;
			if (!block || p >= end)
				return done;
			bits |= (uint32_t) *p++ << count;
		}
		const int code = bits & ((1 << width) - 1);
		bits >>= width;
		count -= width;
		if (code == clear) {
			entries = clear + 2;
			width = size + 1;
			before = -1;
			continue;
		}
		if (code == clear + 1)
			return done;
		if (code > entries || (code > clear && before < 0))
			return -1;
		if (before >= 0 && entries < 4096) {
			int first = code == entries ? before : code;
			while (first > clear)
				first = entry[first].start;
			entry[entries].start = before;
			entry[entries++].last = first;
		}
		uint8_t string[4096];
		int length = 0;
		for (int k = code; ; k = entry[k].start) {
			string[length++] = k < clear ? k : entry[k].last;
			if (k < clear)
				break;
		}
		while (length && done < n)
			out[done++] = string[--length];
		before = code;
		if (entries == 1 << width && width < 12)
			width++;
	}
	return done;
}

/* ---- Files ---- */

/* The row of the picture for each row in the file: every eighth one at first,
 * then those in the middle, and so on */
static int
row_of(const Frame *f, int row)
{
	static const int start[] = { 0, 4, 2, 1 }, step[] = { 8, 8, 4, 2 };
	if (!f->interlaced)
		return row;
	for (int pass = 0; ; pass++)
		for (int y = start[pass]; y < f->at.h; y += step[pass])
			if (!row--)
				return y;
}

/* Set the pixels from the indices in the file. Those behind them stay
 * transparent. */
static void
set_pixels(Frame *f, const uint8_t *indices, size_t n)
{
	memset(f->pixels, 0, (size_t) f->at.w * f->at.h * 4);
	for (size_t i = 0; i < n; i++)
		f->pixels[row_of(f, i / f->at.w) * f->at.w + i % f->at.w] = f->colors[indices[i]];
}

static void
draw_indices(uint8_t *p, int w, int h, int colors, int key)
{
	const int kind = some(5), runs = 1 + some(60);
	int color = 0, left = 0;
	for (int i = 0; i < w * h; i++) {
		if (!left--) {
			/* Most of a recording is transparent, in long runs. */
			color = kind == 4 && color != key ? key : (int) some(colors);
			left = kind == 1 ? some(runs) : kind == 2 ? 100000 : kind == 4 ? some(color == key ? 300 : 20) : 0;
		}
		p[i] = kind == 3 ? (i % w / 3 + i / w) % colors : i >= w && kind == 1 && some(3) ? p[i - w] : color;
	}
}

static void
put_palette(File *f, uint32_t *colors, int depth)
{
	for (int i = 0; i < 1 << depth; i++) {
		const unsigned c = some(1 << 24);
		put8(f, c >> 16);
		put8(f, c >> 8);
		put8(f, c);
		colors[i] = c | 0xff000000;
	}
}

/* Returns the frame, and appends it to the file. */
static Frame
put_frame(File *f, int w, int h, const uint32_t *global, int global_depth, int opaque)
{
	Frame frame = { .at = { 0, 0, w, h }, .delay = some(20), .disposal = some(4), .transparent = some(2) };
	Rect *const at = &frame.at;
	/* The first frame covers the screen, and the others stay or go back. */
	if (opaque == 1)
		frame.transparent = !some(5);
	if (opaque && some(20))
		frame.disposal = some(2) * 3;
	if (opaque == 1 ? !some(20) : some(4)) {
		at->x = some(w);
		at->y = some(h);
		at->w = 1 + some(w - at->x);
		at->h = 1 + some(h - at->y);
	}
	if (!some(15)) {
		/* An image without pixels can be anywhere on the screen. */
		const int kind = some(3);
		*at = (Rect) { some(w + 1), some(h + 1), 0, 0 };
		if (kind)
			*at = kind == 1 ? (Rect) { at->x, 0, 0, h } : (Rect) { 0, at->y, w, 0 };
	}
	const size_t n = (size_t) at->w * at->h;
	const int own = !global || some(3) == 0, depth = own ? 1 + some(8) : global_depth;
	const int key = some(1 << depth), control = frame.transparent || frame.delay || frame.disposal;
	/* There can be codes for more colors, which are transparent. */
	const int bits = smaller(8, (depth < 2 ? 2 : depth) + !some(4)), colors = 1 << (some(6) ? depth : bits);
	/* Some files have a different number for the last way of disposal. Unknown
	 * ones mean nothing. */
	const int disposal = some(9) ? frame.disposal : frame.disposal == 3 ? 4 : frame.disposal == 1 ? 5 + (int) some(3) : frame.disposal;
	frame.interlaced = !some(4);
	if (control) {
		put(f, "\x21\xf9\4", 3);
		put8(f, disposal << 2 | frame.transparent);
		put16(f, frame.delay);
		put8(f, key);
		put8(f, 0);
	}
	else
		/* The usual delay without this extension */
		frame.delay = 10;
	if (!control || !some(8))
		put(f, "\x21\xfe\5hello\0", 9);
	if (!some(12)) {
		/* It was for another graphic, which has a label below 0x80. */
		frame.transparent = frame.disposal = 0;
		frame.delay = 10;
		put(f, some(2) ? "\x21\1\5hello\0" : "\x21\x7f\5hello\0", 9);
	}
	put8(f, 0x2c);
	put16(f, at->x);
	put16(f, at->y);
	put16(f, at->w);
	put16(f, at->h);
	put8(f, own << 7 | frame.interlaced << 6 | (own ? depth - 1 : 0));
	if (own)
		put_palette(f, frame.colors, depth);
	else
		memcpy(frame.colors, global, 4 << depth);
	if (frame.transparent)
		frame.colors[key] = 0;
	uint8_t *const indices = malloc(n);
	draw_indices(indices, at->w, at->h, colors, key);
	frame.data = f->size;
	compress(f, indices, n, bits);
	frame.pixels = malloc(4 * n);
	set_pixels(&frame, indices, n);
	free(indices);
	return frame;
}

/* ---- Comparison ---- */

/* Blue comes first unless it's RGBA. */
static uint32_t
order(uint32_t c, int rgba)
{
	return rgba ? (c & 0xff00ff00) | (c >> 16 & 255) | (c & 255) << 16 : c;
}

/* The rectangle and the marks tell what is different now. Indices can differ
 * for the same color. */
static void
check_changes(const char *name, int frame, const Gif *g, Rect r, const uint32_t *now, const uint32_t *last, int w, int h)
{
	const int words = MARK_WORDS(w);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < 16 * words; x++) {
			const int differs = x < w && now[y * w + x] != last[y * w + x];
			if (rect_contains(r, (Rect) { x, y, 1, 1 }) ? 0 : differs) {
				fail("%s: frame %d changes %d,%d outside of its rectangle", name, frame, x, y);
				return;
			}
			const int known = y >= r.y && y < r.y + r.h && r.w > 0 && x / 16 >= r.x / 16 && x / 16 <= (r.x + r.w - 1) / 16;
			if (known && (g->marks[y * words + x / 16] >> x % 16 & 1) != differs) {
				fail("%s: frame %d has a wrong mark for %d,%d", name, frame, x, y);
				return;
			}
		}
}

/* invalid: the last frame has an impossible code. It can show anything. */
static void
check_with(const char *name, const File *f, const Frame *list, int count, int invalid, int w, int h, GifPixels pixels)
{
	const int rgba = pixels == GIF_RGBA;
	uint32_t *const colors = malloc((size_t) w * h * 4), *const kinds = malloc((size_t) w * h * 4), *const earlier = calloc((size_t) w * h, 4);
	uint32_t *const canvas = calloc((size_t) w * h, 4), *const before = malloc((size_t) w * h * 4), *const last = calloc((size_t) w * h, 4);
	uint8_t *data = malloc(f->size);
	memcpy(data, f->data, f->size);
	uint32_t palette[256] = { 0 };
	GifCanvas kind = GIF_COLORS;
	Gif *const g = gif_new(data, f->size, w, h, pixels);
	for (int i = 0; i < count; i++) {
		const Frame *const frame = &list[i];
		const Rect at = frame->at;
		memcpy(before, canvas, (size_t) w * h * 4);
		for (int k = 0; k < at.w * at.h; k++)
			if (frame->pixels[k])
				canvas[(at.y + k / at.w) * w + at.x + k % at.w] = order(frame->pixels[k], rgba);
		/* The file can move between frames. */
		uint8_t *const copy = malloc(f->size);
		memcpy(copy, data, f->size);
		free(data);
		data = copy;
		GifFrame got;
		const int status = gif_read(g, data, f->size, &got);
		frames++;
		int empty = 0;
		for (int k = 0; k < w * h; k++)
			empty |= !canvas[k];
		/* This or a later frame can have transparent pixels, but only where
		 * the last one is removed. */
		if (status == GIF_OTHER && pixels == GIF_VIDEO && i && list[i - 1].disposal > 1)
			break;
		if (invalid && i == count - 1)
			break;
		if (status) {
			fail("%s: status %d for frame %d", name, status, i);
			break;
		}
		if (!i && (pixels == GIF_VIDEO || pixels == GIF_SHARED) && (g->kind == GIF_COLORS) != empty)
			fail("%s: the canvas has the wrong kind", name);
		if (empty && g->kind != GIF_COLORS)
			fail("%s: frame %d has transparent pixels", name, i);
		if (g->kind == GIF_INDICES)
			for (int k = 0; k < w * h; k++) {
				kinds[k] = g->canvas[k] + 1;
				colors[k] = g->known[g->canvas[k]];
				if (g->words[g->canvas[k]] != (pixels == GIF_SHARED ? colors[k] : video_color(colors[k])))
					fail("%s: a wrong word for a color", name);
			}
		for (int k = 0; k < w * h && g->kind == GIF_WORDS; k++)
			kinds[k] = colors[k] = video_color(canvas[k]);
		if (memcmp(g->kind == GIF_INDICES ? colors : (const uint32_t *) g->canvas, g->kind == GIF_WORDS ? colors : canvas, (size_t) w * h * 4))
			fail("%s: frame %d is different", name, i);
		indexed += g->kind == GIF_INDICES;
		recolored += pixels == GIF_SHARED && kind == GIF_INDICES && g->kind == GIF_COLORS;
		worded += g->kind == GIF_WORDS;
		if ((int) got.delay != frame->delay)
			fail("%s: frame %d has the delay %u, not %d", name, i, got.delay, frame->delay);
		if (g->kind == GIF_INDICES && memcmp(palette, g->known, sizeof(palette))) {
			/* The numbers have another meaning now. */
			memset(earlier, 0, (size_t) w * h * 4);
			memcpy(palette, g->known, sizeof(palette));
		}
		for (int k = 0; k < w * h && g->kind == GIF_WORDS && kind == GIF_INDICES; k++)
			earlier[k] = video_color(last[k]);
		kind = g->kind;
		if (kind != GIF_COLORS) {
			check_changes(name, i, g, got.changed, kinds, earlier, w, h);
			memcpy(earlier, kinds, (size_t) w * h * 4);
		}
		else
			check_changes(name, i, g, got.changed, canvas, last, w, h);
		memcpy(last, canvas, (size_t) w * h * 4);
		/* A canvas can change to one for video behind any frame. */
		if (pixels == GIF_SHARED && !some(4)) {
			const int indices = g->kind == GIF_INDICES;
			if (gif_to_video(g) != indices)
				fail("%s: the canvas doesn't change to video", name);
			if (indices)
				pixels = GIF_VIDEO;
		}
		if (frame->disposal == 3)
			memcpy(canvas, before, (size_t) w * h * 4);
		else if (frame->disposal == 2)
			for (int k = 0; k < at.w * at.h; k++)
				canvas[(at.y + k / at.w) * w + at.x + k % at.w] = 0;
	}
	gif_free(g);
	free(data);
	free(canvas);
	free(before);
	free(last);
	free(colors);
	free(kinds);
	free(earlier);
}

static void
check(const char *name, const File *f, const Frame *list, int count, int invalid, int w, int h)
{
	check_with(name, f, list, count, invalid, w, h, some(2) ? GIF_RGBA : GIF_BGRA);
	check_with(name, f, list, count, invalid, w, h, GIF_VIDEO);
	check_with(name, f, list, count, invalid, w, h, GIF_SHARED);
}

/* The first frame can also come row by row, without a canvas. */
static void
check_rows(const char *name, const File *f, const Frame *frame, int w, int h)
{
	const int rgba = some(2);
	const Rect at = frame->at;
	Gif *const g = gif_new(f->data, f->size, w, h, rgba ? GIF_RGBA : GIF_BGRA);
	uint32_t *const row = malloc(4 * w), colors[256];
	unsigned count = 0;
	if (gif_read_rows(g, f->data, f->size))
		fail("%s: no rows", name);
	for (int i = 0; i < w * h; i++) {
		const int x = i % w, y = i / w;
		if (!x)
			gif_row(g, y, (uint8_t *) row);
		const uint32_t c = rect_contains(at, (Rect) { x, y, 1, 1 }) ? frame->pixels[(y - at.y) * at.w + x - at.x] : 0;
		if (row[x] != order(c, rgba)) {
			fail("%s: the pixel %d,%d of a row is different", name, x, y);
			break;
		}
		unsigned k = 0;
		while (k < count && colors[k] != c)
			k++;
		if (c && k == count)
			colors[count++] = c;
	}
	if (gif_colors(g) != count)
		fail("%s: %u colors instead of %u", name, gif_colors(g), count);
	gif_free(g);
	free(row);
}

/* Damage the codes of a frame. Those in front of it stay the same. */
static void
check_damaged(const char *name, const File *f, Frame *list, int count, int w, int h)
{
	Frame *const frame = &list[some(count)];
	const size_t n = (size_t) frame->at.w * frame->at.h, room = f->size - frame->data;
	File damaged = { .data = malloc(f->size), .size = f->size };
	memcpy(damaged.data, f->data, f->size);
	uint8_t *const data = damaged.data + frame->data, *const indices = malloc(n);
	for (int i = 1 + some(3); i > 0; i--)
		data[some(smaller(room, some(2) ? 20 : 3000))] = some(256);
	/* Without any pixels, the codes don't matter. */
	const long size = n ? decompress(data, damaged.data + f->size, indices, n) : 0;
	if (size >= 0)
		set_pixels(frame, indices, size);
	check(name, &damaged, list, frame - list + 1, size < 0, w, h);
	free(indices);
	free(damaged.data);
}

/* Any other damage must not make it read or write outside of its memory. */
static void
survive(const File *f, size_t header, int count)
{
	uint8_t *const data = malloc(f->size);
	memcpy(data, f->data, f->size);
	for (int i = 1 + some(5); i > 0 && f->size > header; i--)
		data[header + some(f->size - header)] = some(256);
	const size_t size = some(3) ? f->size : header + some(f->size - header);
	Gif *const g = gif_new(data, size, data[6] | data[7] << 8, data[8] | data[9] << 8, (GifPixels[]) { GIF_VIDEO, GIF_SHARED, GIF_BGRA }[some(3)]);
	GifFrame got;
	for (int i = 0; i < count; i++)
		if (gif_read(g, data, size, &got))
			break;
	gif_free(g);
	free(data);
}

/* Only large frames which are not simply a part of the picture go through the
 * decoder that takes one code after the other. */
static void
check_large_frames(void)
{
	enum { W = 1200, H = 1000, KEY = 7 };
	File f = { 0 };
	Frame list[2];
	put(&f, "GIF89a", 6);
	put16(&f, W);
	put16(&f, H);
	put(&f, "\x77\0\0", 3);
	uint8_t *const indices = malloc(W * H);
	for (int k = 0; k < 2; k++) {
		Frame *const frame = &list[k];
		*frame = (Frame) { .at = { 0, 0, W, H }, .interlaced = k, .transparent = 1 };
		put(&f, "\x21\xf9\4\1\0\0", 6);
		put8(&f, KEY);
		put(&f, "\0\x2c\0\0\0\0", 6);
		put16(&f, W);
		put16(&f, H);
		put8(&f, 0x87 | k << 6);
		put_palette(&f, frame->colors, 8);
		frame->colors[KEY] = 0;
		for (int i = 0; i < W * H; i++)
			indices[i] = some(256);
		compress(&f, indices, W * H, 8);
		frame->pixels = malloc(W * H * 4);
		set_pixels(frame, indices, W * H);
	}
	free(indices);
	put8(&f, 0x3b);
	check("large frames", &f, list, 2, 0, W, H);
	check_rows("a large frame", &f, &list[0], W, H);
	for (int k = 0; k < 2; k++)
		free(list[k].pixels);
	free(f.data);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 500);
	for (int i = 0; i < n; i++) {
		char name[100];
		const int most = i % 15 ? 40 : 400, w = 1 + some(i % 3 ? most : 400), h = 1 + some(most), count = 1 + some(6);
		const int opaque = some(2), global = some(5) > 0, depth = 1 + some(8);
		File f = { 0 };
		Frame list[6];
		uint32_t colors[256];
		put(&f, "GIF89a", 6);
		put16(&f, w);
		put16(&f, h);
		put8(&f, global << 7 | (depth - 1));
		/* The background color doesn't matter. */
		put8(&f, some(1 << depth));
		put8(&f, 0);
		if (global)
			put_palette(&f, colors, depth);
		const size_t header = f.size;
		if (some(2))
			put(&f, "\x21\xff\x0bNETSCAPE2.0\3\1\0\0\0", 19);
		for (int k = 0; k < count; k++)
			list[k] = put_frame(&f, w, h, global ? colors : NULL, depth, opaque ? 1 + (k > 0) : 0);
		put8(&f, 0x3b);
		snprintf(name, sizeof(name), "round %d, %dx%d", i, w, h);
		check(name, &f, list, count, 0, w, h);
		check_rows(name, &f, &list[0], w, h);
		for (int k = 0; k < 4; k++)
			survive(&f, header, count);
		strcat(name, ", damaged");
		check_damaged(name, &f, list, count, w, h);
		for (int k = 0; k < count; k++)
			free(list[k].pixels);
		free(f.data);
	}
	check_large_frames();
	printf("gif: %ld frames, %ld of them with indices and %ld with words, %ld from indices to colors\n", frames, indexed, worded, recolored);
	if (!recolored)
		fail("no canvas of indices got colors");
	return finish();
}
