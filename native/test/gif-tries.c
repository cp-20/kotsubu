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

static long files, second_tries, avoided, seen_frames;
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
		size_t end = 0;
		for (int k = 0; k < count; k++) {
			end = f.size;
			list[k] = put_frame(&f, w, h, global ? colors : NULL, depth, !k);
		}
		/* Without the end of the last frame, it doesn't count. */
		if (!some(4))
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
		for (int k = 0; k < count; k++)
			free(list[k].pixels);
		free(f.data);
	}
	printf("gif-tries: %ld files with %ld frames, %ld began again because of holes, and %ld scans have avoided that\n", files, seen_frames, second_tries, avoided);
	if (!second_tries || !avoided)
		fail("the files have no such frames");
	return finish();
}
