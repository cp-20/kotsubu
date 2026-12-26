/* What gif_says() knows after each block of a GIF file, for gif.mjs, and about one pixel of the
 * screen and one byte of the data of each image. Then our reader has to know the same. */
#include <stdio.h>
#include <stdlib.h>
#include "check.h"
static int any_pixel, any_byte;
#define LZW_SAYS
#define __CPROVER_assert(true, what) ((true) ? (void) 0 : fail("%s\n", what))
#include "gif-reader.c"
#include "proofs/memory/gif.h"

enum { MOST = 1 << 20 };

static const char *
name(int after)
{
	return after == AFTER_KEEP ? "keep" : after == AFTER_CLEAR ? "clear" : "restore";
}

static void
print_control(const WalkControl *c)
{
	if (c->transparent < 0)
		printf("- %s %u", name(c->after), c->delay);
	else
		printf("%d %s %u", c->transparent, name(c->after), c->delay);
}

static const char *const status_names[] = { "block", "extension", "image", "ended", "damaged" };

/* Go on to the end of an image, or of the file. */
static void
follow(Walk *walk, const uint8_t *f, uint32_t size, int print)
{
	const uint32_t images = walk->images;
	while (walk->status < WALK_ENDED && walk->images == images) {
		const int before = walk->status;
		gif_says_plays(walk, f, size);
		gif_says(walk, f, size);
		if (!print)
			continue;
		printf("%s %u ", status_names[walk->status], walk->at);
		print_control(&walk->control);
		printf(" %u %u\n", walk->images, walk->plays);
		if (before != WALK_BLOCK || walk->status != WALK_IMAGE)
			continue;
		printf("image ");
		print_control(&walk->image.control);
		printf(" %u %u %u %u %s %u %u %u %u\n", walk->image.x, walk->image.y, walk->image.w, walk->image.h, walk->image.interlaced ? "true" : "false",
			walk->image.table, walk->image.colors, walk->image.bits, walk->image.data);
		memset(&said, 0, sizeof(said));
		lzw_says_begin(1, 1, f, size, walk->image.data);
		while (!said.ended)
			lzw_says_block(f);
		printf("data %u %u %u\n", said.at, said.size, (uint32_t) any_byte < said.size ? said.place : 0);
	}
}

/* Print what the programs say. */
static void
print(const uint8_t *f, uint32_t size, uint32_t x, uint32_t y)
{
	Walk walk;
	Seen seen = { 0 };
	gif_says_start(&walk, f, size);
	printf("%u %u %s %u %u %u\n", WALK_TWO(f, size, 6u), WALK_TWO(f, size, 8u), status_names[walk.status], walk.at, walk.table, walk.colors);
	for (;;) {
		follow(&walk, f, size, 1);
		if (walk.status >= WALK_ENDED)
			return;
		const uint64_t count = (uint64_t) walk.image.w * walk.image.h;
		uint8_t *const out = count < MOST ? malloc(LZW_FRONT + count + LZW_ROOM) : NULL;
		if (!out || walk.image.bits < 1 || walk.image.bits > 8 || (count && lzw_decode(f, walk.image.data, size, walk.image.bits, out, count) != count)) {
			free(out);
			puts("no indices");
			return;
		}
		const int inside = walk_has(&walk, x, y);
		gif_says_drawn(&seen, &walk, inside, inside ? WALK_COLOR(&walk, f, size, out[LZW_FRONT + walk_index(&walk, x, y)], 0) : 0);
		printf("pixel %u %u\n", seen.shown, seen.below);
		free(out);
	}
}

static int
same_header(const Gif *g, const Walk *walk)
{
	const Header *const h = &g->header;
	const int empty = !walk->image.w || !walk->image.h;
	return h->control.transparent == walk->image.control.transparent && h->control.delay == walk->image.control.delay &&
		h->control.disposal == (empty ? KEEP : walk->image.control.after) &&
		h->rect.x == (empty ? 0 : (int) walk->image.x) && h->rect.y == (empty ? 0 : (int) walk->image.y) &&
		h->rect.w == (empty ? 0 : (int) walk->image.w) && h->rect.h == (empty ? 0 : (int) walk->image.h) &&
		!h->interlace == !walk->image.interlaced && h->colors == walk->image.colors && h->bits == walk->image.bits &&
		(uint32_t) h->data == walk->image.data && (uint32_t) g->position == walk->at;
}

/* Whether a pixel of the canvas stands for this color */
static int
stands(const Gif *g, uint32_t i, uint32_t color)
{
	const uint32_t value = g->kind == GIF_INDICES ? g->canvas[i] : ((const uint32_t *) g->canvas)[i];
	if (g->kind == GIF_COLORS)
		return value == color;
	if (color >> 24 != 255)
		return 0;
	return g->kind == GIF_WORDS ? value == video_color(color) : g->known[value] == color && g->words[value] == video_color(color);
}

/* Read the same file. After each frame, all pixels have to be those of gif_says_drawn(), and
 * those that aren't the same as before have marks. */
static void
compare(const uint8_t *f, uint32_t size, GifPixels pixels)
{
	const uint32_t w = WALK_TWO(f, size, 6u), h = WALK_TWO(f, size, 8u);
	if (size < 13 || !w || !h || (uint64_t) w * h >= 1 << 14)
		return;
	Walk walk;
	gif_says_start(&walk, f, size);
	if (walk.at > size)
		return;
	Gif *const g = gif_new(f, size, w, h, pixels);
	Seen *const seen = calloc(w * h, sizeof(*seen));
	for (int number = 0;; number++) {
		GifFrame frame;
		const Walk before = walk;
		const int status = gif_read(g, f, size, &frame);
		follow(&walk, f, size, 0);
		if (status) {
			/* This one is for a canvas with colors. */
			if (status == GIF_OTHER && pixels == GIF_VIDEO)
				break;
			const Walk *const s = &walk;
			if (s->status == WALK_BLOCK && s->images > before.images && s->image.x + s->image.w <= w && s->image.y + s->image.h <= h && s->image.bits >= 1 && s->image.bits <= 8)
				fail("frame %d isn't read: %d\n", number, status);
			break;
		}
		if (walk.images != before.images + 1)
			break;
		if (!same_header(g, &walk))
			fail("frame %d has another header\n", number);
		if (frame.delay != walk.image.control.delay)
			fail("frame %d has another time\n", number);
		if (g->written < g->header.pixels)
			break;
		for (uint32_t y = 0; y < h; y++)
			for (uint32_t x = 0; x < w; x++) {
				Seen *const s = seen + y * w + x;
				const uint32_t was = s->shown;
				const int inside = walk_has(&walk, x, y);
				gif_says_drawn(s, &walk, inside, inside ? WALK_COLOR(&walk, f, size, g->indices[LZW_FRONT + walk_index(&walk, x, y)], 0) : 0);
				if (!stands(g, y * w + x, s->shown))
					fail("frame %d has another color at %u, %u, kind %d\n", number, x, y, g->kind);
				const Rect r = frame.changed;
				const int marked = (int) x >= r.x && (int) x < r.x + r.w && (int) y >= r.y && (int) y < r.y + r.h &&
					g->marks[y * MARK_WORDS(w) + x / GROUP] >> x % GROUP & 1;
				if (number && was != s->shown && !marked)
					fail("frame %d has no mark at %u, %u, kind %d\n", number, x, y, g->kind);
			}
	}
	free(seen);
	gif_free(g);
}

/* An image without a canvas */
static void
compare_rows(const uint8_t *f, uint32_t size)
{
	const uint32_t w = WALK_TWO(f, size, 6u), h = WALK_TWO(f, size, 8u);
	if (size < 13 || !w || !h || (uint64_t) w * h >= 1 << 14)
		return;
	Walk walk;
	gif_says_start(&walk, f, size);
	if (walk.at > size)
		return;
	Gif *const g = gif_new(f, size, w, h, GIF_BGRA);
	uint32_t *const row = malloc(4 * w);
	const int status = gif_read_rows(g, f, size);
	follow(&walk, f, size, 0);
	for (uint32_t y = 0; !status && walk.images && g->written == g->header.pixels && y < h; y++) {
		gif_row(g, y, (uint8_t *) row);
		for (uint32_t x = 0; x < w; x++) {
			Seen s = { 0 };
			const int inside = walk_has(&walk, x, y);
			gif_says_drawn(&s, &walk, inside, inside ? WALK_COLOR(&walk, f, size, g->indices[LZW_FRONT + walk_index(&walk, x, y)], 0) : 0);
			if (row[x] != s.shown)
				fail("the picture has another color at %u, %u\n", x, y);
		}
	}
	free(row);
	gif_free(g);
}

int
main(int argc, char **argv)
{
	if (argc < 4)
		return 2;
	any_byte = atoi(argv[3]);
	for (int i = 4; i < argc; i++) {
		FILE *const file = fopen(argv[i], "rb");
		if (!file)
			return 2;
		fseek(file, 0, SEEK_END);
		const uint32_t size = ftell(file);
		rewind(file);
		uint8_t *const f = malloc(size + 1);
		if (fread(f, 1, size, file) != size)
			return 2;
		fclose(file);
		print(f, size, atoi(argv[1]), atoi(argv[2]));
		compare(f, size, GIF_BGRA);
		compare(f, size, GIF_VIDEO);
		compare_rows(f, size);
		puts("");
		free(f);
	}
	return failures > 0;
}
