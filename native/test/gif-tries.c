/* gif.c: when does an animation begin again from its start? Only if a frame has holes where the one before it was cleared, because nobody
 * sees them without its pixels. Everything else is known from the first scan. The frames are those of gif.c in this folder, and nothing
 * writes the results. */
#define main gif_reader_main
#include "gif.c"
#undef main
static int counted_read(Gif *g, const uint8_t *data, size_t size, GifFrame *frame);
#define gif_read counted_read
#include "../gif.c"
#undef gif_read

static long files, second_tries, avoided, seen_frames, smaller_frames, same_frames;
static const Frame *all_frames;
static const char *file_name;
static unsigned next_frame, tries;

/* A frame that isn't complete doesn't count, so the frames of the file are those of the list. */
static int
counted_read(Gif *g, const uint8_t *data, size_t size, GifFrame *frame)
{
	if (!g->canvas_room)
		next_frame = 0, tries++;
	const unsigned k = next_frame++;
	const int status = gif_read(g, data, size, frame);
	seen_frames++;
	if (status != GIF_OTHER)
		return status;
	const Frame *const now = &all_frames[k], *const last = now - 1;
	int holes = 0;
	for (int i = 0; i < now->at.w * now->at.h; i++)
		holes |= !now->pixels[i];
	second_tries++;
	if (!k || now->disposal == 3 || rect_empty(now->at) || !rect_contains(now->at, last->at))
		fail("%s: a second try because of frame %u, but the first scan can know that", file_name, k);
	else if (!holes)
		fail("%s: a second try because of frame %u, which has no holes", file_name, k);
	return status;
}

/* What gif.c needs from the writer, and from codecs.c */
struct Movie {
	int losses;
};
Movie *movie_new(const Image *img, const Settings *config) { (void) img, (void) config; Movie *const m = malloc(sizeof(*m)); m->losses = some(4); return m; }
void movie_free(Movie *m) { free(m); }
int movie_add(Movie *m, const Image *img, unsigned duration, Rect changed, const uint16_t *marks, Rect squares) { (void) m, (void) img, (void) duration, (void) changed, (void) marks, (void) squares; return 0; }
int movie_add_planes(Movie *m, const Image *img, unsigned duration, Rect changed, const Vp8Planes *canvas, const uint16_t *marks) { (void) m, (void) img, (void) duration, (void) changed, (void) canvas, (void) marks; return 0; }
int movie_losses(Movie *m, int *losses) { *losses = m->losses; return 0; }
const uint32_t *movie_screen(Movie *m, const Image *img) { (void) m, (void) img; return NULL; }
int movie_finish(Movie *m, unsigned loops, Output *out) { (void) m, (void) loops, (void) out; return 0; }
int new_frame(Image *img) { img->frame = calloc((size_t) img->width * img->height, 4); return img->frame ? 0 : 413; }
int dimensions(Image *img, int w, int h) { img->source_w = w, img->source_h = h, img->width = smaller(w, img->bound_w), img->height = smaller(h, img->bound_h); return 0; }
int prepare(Image *img, int w, int h, int orientation, int alpha) { (void) img, (void) w, (void) h, (void) orientation, (void) alpha; return 413; }
int has_runs(const uint8_t *pixels, size_t count, unsigned percent) { (void) pixels, (void) count; return percent > 100; }
int vp8_step(int quality) { return quality < 90 ? 25 : 14; }

/* If the scan says that planes aren't enough, that has to be true: otherwise, files would lose them for nothing. */
static void
check_scan(const File *f, int w, int h)
{
	Image img = { .src = f->data, .len = f->size, .bound_w = w, .bound_h = h };
	GifScan s = { 0 };
	if (scan_gif(&img, &s) || !s.transparent)
		return;
	avoided++;
	Gif *const g = gif_new(f->data, f->size, w, h, GIF_VIDEO);
	GifFrame frame;
	int status = 0, holes = 0;
	for (unsigned k = 0; k < s.count && !status && !holes; k++) {
		status = gif_read(g, f->data, f->size, &frame);
		holes = !k && g->kind == GIF_COLORS;
	}
	if (status != GIF_OTHER && !holes)
		fail("%s: planes are enough, but the scan says something else", file_name);
	gif_free(g);
}

/* Frames for other modules: each one has to be the same as if the whole canvas got smaller at once. `count` is how many the file has,
 * or -1 if it's damaged. */
static void
check_source(const File *f, int count)
{
	/* The file stays where it is, and nothing behind it may be read. */
	uint8_t *const data = malloc(f->size);
	memcpy(data, f->data, f->size);
	const int w = data[6] | data[7] << 8, h = data[8] | data[9] << 8, kind = some(6);
	uint32_t meta[GIF_META], time = 0;
	const int x = !kind ? w : kind == 1 ? (w + 1) / 2 : 1 + some(w), y = !kind ? h : kind == 1 ? (h + 1) / 2 : 1 + some(kind == 2 ? 3 : h);
	GifSource *const s = gif_open(data, f->size, x, y, meta);
	if (!s) {
		if (count >= 0)
			fail("%s: status %u", file_name, meta[0]);
		free(data);
		return;
	}
	const int out_w = meta[4], out_h = meta[5];
	if ((int) meta[0] != w || (int) meta[1] != h || out_w != smaller(w, x) || out_h != smaller(h, y) || (count >= 0 && (int) meta[2] != count))
		fail("%s: %u frames of %u x %u, which become %d x %d", file_name, meta[2], meta[0], meta[1], out_w, out_h);
	const size_t size = (size_t) 4 * out_w * out_h;
	Gif *const g = gif_new(data, f->size, w, h, GIF_RGBA);
	Shrink *const all = shrink_new(w, h, out_w, out_h);
	uint16_t *const marks = all_marked(w, h);
	uint8_t *const expected = malloc(size);
	GifFrame frame;
	/* One more than there are */
	for (unsigned i = 0; i <= meta[2]; i++) {
		const uint8_t *const now = gif_next(s, i, &time);
		const int status = gif_read(g, data, f->size, &frame);
		if (!now) {
			if (!status || (int) time != status || (count >= 0 && (int) i < count))
				fail("%s: status %u for frame %u, and not %d", file_name, time, i, status);
			break;
		}
		if (status || time != frame.delay * 10) {
			fail("%s: frame %u takes %u ms", file_name, i, time);
			break;
		}
		if (s->shrink) {
			memset(expected, 0, size);
			shrink_update(all, g->canvas, NULL, (Rect) { 0, 0, w, h }, marks, expected);
			smaller_frames++;
		}
		else
			same_frames++;
		if (memcmp(now, s->shrink ? expected : g->canvas, size)) {
			fail("%s: frame %u is different with %d x %d pixels", file_name, i, out_w, out_h);
			break;
		}
	}
	free(expected);
	free(marks);
	shrink_free(all);
	gif_free(g);
	gif_close(s);
	free(data);
}

static void
check_sources(const File *f, size_t header, int count)
{
	check_source(f, count);
	File damaged = { .data = malloc(f->size), .size = f->size };
	for (int k = 0; k < 3; k++) {
		memcpy(damaged.data, f->data, f->size);
		for (int i = 1 + some(5); i > 0; i--)
			damaged.data[header + some(f->size - header)] = some(256);
		damaged.size = some(3) ? f->size : header + some(f->size - header);
		check_source(&damaged, -1);
	}
	free(damaged.data);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 4000);
	for (int i = 0; i < n; i++) {
		char name[100];
		const int w = 2 + some(40), h = 2 + some(40), count = 2 + some(7), global = some(5) > 0, depth = 5 + some(4);
		File f = { 0 };
		Frame list[8];
		uint32_t colors[256];
		put(&f, "GIF89a", 6);
		put16(&f, w);
		put16(&f, h);
		put8(&f, global << 7 | (depth - 1));
		put16(&f, 0);
		if (global)
			put_palette(&f, colors, depth);
		const size_t header = f.size;
		size_t end = 0;
		for (int k = 0; k < count; k++) {
			end = f.size;
			list[k] = put_frame(&f, w, h, global ? colors : NULL, depth, !k);
		}
		/* Without the end of the last frame, it doesn't count. */
		const int complete = some(4) > 0;
		if (!complete)
			f.size = end + some(f.size - end);
		else
			put8(&f, 0x3b);
		snprintf(name, sizeof(name), "round %d, %dx%d, %d frames", i, w, h, count);
		file_name = name, all_frames = list;
		for (int q = 0; q < 3; q++) {
			const Settings config = { .quality = q ? 90 : 80, .colors = q == 2 ? COLORS_SIMPLE : COLORS_AUTO };
			Image img = { .src = f.data, .len = f.size, .bound_w = 1 + some(w), .bound_h = 1 + some(h), .target = WEBP_OUT };
			tries = 0, files++;
			convert_gif(&img, &config, NULL);
			free(img.frame);
			if (tries > 2)
				fail("%s: %u tries", name, tries);
		}
		check_scan(&f, w, h);
		check_sources(&f, header, complete ? count : -1);
		for (int k = 0; k < count; k++)
			free(list[k].pixels);
		free(f.data);
	}
	printf("gif-tries: %ld files with %ld frames, %ld began again because of holes, and %ld scans have avoided that\n", files, seen_frames, second_tries, avoided);
	printf("gif-tries: %ld frames that got smaller for other modules, and %ld as large as before\n", smaller_frames, same_frames);
	if (!second_tries || !avoided)
		fail("the files have no such frames");
	return finish();
}
