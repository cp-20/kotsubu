/* What png-writer.c writes against libpng and zlib */
#include <png.h>
#include <setjmp.h>
#include <zlib.h>
#include "../checksums.h"
#include "../geometry.h"
#include "../png-chunks.h"
#include "../png-writer.h"
#include "check.h"

/* New memory is full of negative numbers, so nobody uses it before writing to it. Without
 * this, only the first 4 KB of each block are. */
#if __has_feature(address_sanitizer)
const char *__asan_default_options(void);
const char *
__asan_default_options(void)
{
	return "max_malloc_fill_size=16777216:malloc_fill_byte=190";
}
#endif

static long files, kinds[7], huge_ones, profiles, written, raw, movies, frames, over;

/* ---- Checksums ---- */

/* The same as zlib, also when it continues */
static void
check_checksums(void)
{
	const size_t n = some(some(4) ? 300 : 20000), at = some(20), half = some(n + 1);
	uint8_t *const block = malloc(at + n), *const data = block + at;
	const int kind = some(3);
	for (size_t i = 0; i < n; i++)
		data[i] = kind == 0 ? 255 : kind == 1 ? some(256) : some(100) ? 0 : some(256);
	const uint32_t crc = some(2) ? some(1u << 31) : 0, adler = some(2) ? some(65521) << 16 | some(65521) : 1;
	if (crc_of(crc, data, n) != crc32(crc, data, n) || crc_of(crc_of(crc, data, half), data + half, n - half) != crc32(crc, data, n))
		fail("another CRC of %zu bytes", n);
	if (adler_of(adler, data, n) != adler32(adler, data, n) ||
		adler_of(adler_of(adler, data, half), data + half, n - half) != adler32(adler, data, n))
		fail("another Adler-32 of %zu bytes", n);
	free(block);
}

/* ---- Reading with libpng ---- */

typedef struct {
	const uint8_t *data;
	size_t size, at;
} File;

static jmp_buf broken;
static char why[200];

static void
stop(png_structp png, png_const_charp message)
{
	(void) png;
	snprintf(why, sizeof(why), "%s", message);
	longjmp(broken, 1);
}

/* libpng reads a profile in parts of 1024 bytes. If only the end of the data is
 * in the last one, it says that this is too much. check_chunks() looks at the
 * whole data. */
static void
warn(png_structp png, png_const_charp message)
{
	if (strcmp(message, "iCCP: extra compressed data"))
		stop(png, message);
}

static void
next_bytes(png_structp png, png_bytep to, size_t n)
{
	File *const f = png_get_io_ptr(png);
	if (f->size - f->at < n)
		png_error(png, "too short");
	memcpy(to, f->data + f->at, n);
	f->at += n;
}

/* The pixels as BGRA, and whether the profile is the same. Other warnings are
 * errors as well. */
static uint8_t *
read_file(File f, const PngPicture *p)
{
	uint8_t *const pixels = malloc((size_t) p->w * p->h * 4);
	png_structp png = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, stop, warn);
	png_infop info = png_create_info_struct(png);
	why[0] = 0;
	if (!setjmp(broken)) {
		png_set_read_fn(png, &f, next_bytes);
		png_set_crc_action(png, PNG_CRC_ERROR_QUIT, PNG_CRC_ERROR_QUIT);
		png_read_info(png, info);
		png_charp name;
		png_bytep profile;
		png_uint_32 size = 0;
		int method;
		png_get_iCCP(png, info, &name, &method, &profile, &size);
		if (size != p->profile_size || (size && memcmp(profile, p->profile, size)))
			fail("another profile with %u bytes", (unsigned) size);
		if ((int) png_get_image_width(png, info) != p->w || (int) png_get_image_height(png, info) != p->h)
			png_error(png, "another size");
		png_set_expand(png);
		png_set_gray_to_rgb(png);
		png_set_bgr(png);
		png_set_filler(png, 255, PNG_FILLER_AFTER);
		png_read_update_info(png, info);
		if (png_get_rowbytes(png, info) != (size_t) p->w * 4)
			png_error(png, "other rows");
		for (int y = 0; y < p->h; y++)
			png_read_row(png, pixels + (size_t) y * p->w * 4, NULL);
		png_read_end(png, NULL);
		if (f.at != f.size)
			png_error(png, "something is behind the end");
	}
	else
		fail("libpng: %s", why);
	png_destroy_read_struct(&png, &info, NULL);
	return pixels;
}

/* ---- The chunks ---- */

/* All of the data is there, with the right checksum and without anything
 * behind it. */
static void
check_stream(const uint8_t *data, size_t size, size_t expected)
{
	uint8_t *const bytes = malloc(expected + 1);
	z_stream z = { .next_in = (uint8_t *) data, .avail_in = size, .next_out = bytes, .avail_out = expected + 1 };
	inflateInit(&z);
	const int status = inflate(&z, Z_FINISH);
	if (status != Z_STREAM_END || z.total_out != expected || z.avail_in)
		fail("inflate: status %d (%s), %lu bytes instead of %zu, %u left", status, z.msg ? z.msg : "", z.total_out, expected, z.avail_in);
	inflateEnd(&z);
	free(bytes);
}

static void
check_chunks(const uint8_t *data, size_t size, const PngPicture *p)
{
	static const char order[] = "IHDR iCCP PLTE tRNS IDAT IEND ";
	const uint8_t channels[7] = { 1, 0, 3, 1, 2, 0, 4 };
	int before = -1, colors = 0, bits = 0;
	size_t at = 8;
	if (size < 8 || memcmp(data, "\211PNG\r\n\032\n", 8))
		fail("no signature");
	for (size_t n; (n = chunk_size(data, size, at)); at += n) {
		const uint8_t *const c = data + at, *const d = c + 8;
		char name[6] = { c[4], c[5], c[6], c[7], ' ' };
		const char *const found = strstr(order, name);
		const int place = found ? (int) (found - order) / 5 : -1;
		if (place <= before)
			fail("%s is at a wrong place", name);
		before = place;
		if (big32(c + n - 4) != crc32(0, c + 4, n - 8))
			fail("%s: a wrong checksum", name);
		if (chunk_type(c) == IHDR) {
			bits = d[8] * channels[d[9]];
			if (n != 25 || d[10] || d[11] || d[12])
				fail("a wrong header");
			kinds[d[9]]++;
		}
		else if (chunk_type(c) == ICCP) {
			if (n < 17 || memcmp(d, "ICC\0", 5))
				fail("a wrong start of the profile");
			check_stream(d + 5, n - 17, p->profile_size);
		}
		else if (chunk_type(c) == PLTE)
			colors = (n - 12) / 3;
		else if (chunk_type(c) == TRNS && ((int) n - 12 > colors || c[n - 5] == 255))
			fail("%zu alpha values for %d colors", n - 12, colors);
		else if (chunk_type(c) == IDAT)
			check_stream(d, n - 12, p->h * (((size_t) p->w * bits + 7) / 8 + 1));
	}
	if (at != size || before != 5)
		fail("%zu bytes behind the last chunk", size - at);
}

static uint8_t *
in_one_piece(const Output *out)
{
	uint8_t *const data = malloc(out->size), *to = data;
	for (const Piece *q = out->first; q; to += q->size, q = q->next)
		memcpy(to, q->data, q->size);
	return data;
}

static void
check(const PngPicture *p)
{
	Output out = { 0 };
	if (!png_write(p, &out))
		fail("no memory for %dx%d", p->w, p->h);
	uint8_t *const data = in_one_piece(&out);
	check_chunks(data, out.size, p);
	uint8_t *const back = read_file((File) { data, out.size, 0 }, p);
	if (memcmp(back, p->pixels, (size_t) p->w * p->h * 4))
		fail("%dx%d: different pixels", p->w, p->h);
	/* Data that can't be compressed gets hardly larger. */
	const size_t most = ((size_t) p->w * 4 + 1) * p->h;
	if (out.size > most + most / 100 + p->profile_size + p->profile_size / 50 + 300)
		fail("%dx%d: %zu bytes", p->w, p->h, out.size);
	files++;
	written += out.size;
	raw += most;
	profiles += p->profile_size != 0;
	free(back);
	free(data);
	output_clear(&out);
}

/* ---- Pictures ---- */

static uint32_t
any_color(void)
{
	return some(65536) << 16 | some(65536);
}

/* Something for a pixel, next to those around it */
static uint32_t
draw_pixel(int kind, int x, int y, uint32_t left, uint32_t above, const uint32_t *palette, int colors)
{
	switch (kind) {
	case 0: return any_color();
	case 1: return palette[some(colors)];
	case 2: return some(12) ? some(3) ? left : above : palette[some(colors)];
	case 3: {                  /* like a photo */
		uint32_t color = 0;
		for (int i = 0; i < 4; i++)
			color |= (uint32_t) (uint8_t) (((left >> 8 * i & 255) + (above >> 8 * i & 255)) / 2 + some(5) - 2) << 8 * i;
		return color;
	}
	case 4: return (uint32_t) (x * 3 + y * 2) * 0x10101 | 255u << 24;
	case 5: return palette[(x / 5 + y / 7) % colors] + (some(30) ? 0 : some(4));
	case 6: return palette[(x % 11 * (y % 13)) % colors];
	/* Noise with some copies, which hardly save anything */
	case 7: return some(20) ? any_color() : some(2) ? above : left;
	default: return some(200) ? above : any_color();
	}
}

static void
restrict_colors(uint32_t *pixels, size_t n, int how)
{
	for (size_t i = 0; i < n; i++) {
		const uint32_t gray = (pixels[i] & 255) * 0x10101;
		switch (how) {
		case 0: pixels[i] |= 255u << 24; break;
		case 1: pixels[i] = gray | 255u << 24; break;
		case 2: pixels[i] = gray | (pixels[i] & 255u << 24); break;
		case 3: pixels[i] = pixels[i] >> 31 ? pixels[i] | 255u << 24 : 0; break;
		}
	}
}

static void
check_picture(void)
{
	/* Huge pictures get another search and fewer blocks, see WIDE and LARGE in png-writer.c. */
	const int large = !some(20), huge = !some(80), wide = !some(40), high = !wide && !some(40);
	const int w = huge ? 450 + some(300) : wide ? 8192 - some(9) : 1 + some(high ? 9 : large ? 500 : 70);
	const int h = huge ? 450 + some(300) : high ? 8192 - some(9) : 1 + some(wide ? 9 : large ? 500 : 50);
	const size_t n = (size_t) w * h;
	huge_ones += huge;
	uint32_t palette[256], *const pixels = malloc(4 * n);
	const int colors = 1 + some(some(2) ? 256 : 20);
	for (int i = 0; i < 256; i++)
		palette[i] = any_color();
	/* Some have a palette also if they are huge, and some have many rows that are the same as the one above. */
	const int few = !some(3), same = !some(4), calm[] = { 1, 2, 6 };
	int kind = few ? calm[some(3)] : some(9);
	for (size_t i = 0; i < n; i++) {
		if (!some(5000))
			kind = few ? calm[some(3)] : some(9);          /* several in the same picture */
		if (same && i >= (size_t) w && i % w == 0 && some(9)) {
			memcpy(pixels + i, pixels + i - w, 4 * w);
			i += w - 1;
			continue;
		}
		pixels[i] = draw_pixel(kind, i % w, i / w, i ? pixels[i - 1] : 0, i >= (size_t) w ? pixels[i - w] : 0, palette, colors);
	}
	restrict_colors(pixels, n, some(8));
	PngPicture p = { .pixels = (uint8_t *) pixels, .w = w, .h = h, .effort = some(3) };
	uint8_t *profile = NULL;
	if (!some(5)) {
		/* libpng only reads one that looks right, and not if it gets very
		 * small. */
		p.profile_size = 200 + 4 * some(some(4) ? 300 : 40000);
		p.profile = profile = calloc(1, p.profile_size);
		put_big32(profile, p.profile_size);
		memcpy(profile + 8, "\2\x10", 2);
		memcpy(profile + 12, "mntrRGB XYZ ", 12);
		memcpy(profile + 36, "acsp", 4);
		memcpy(profile + 68, "\0\0\xf6\xd6\0\1\0\0\0\0\xd3\x2d", 12);
		const int noise = some(2);
		for (size_t i = 132; i < p.profile_size; i++)
			profile[i] = noise || i < 200 ? some(256) : i / 7;
	}
	check(&p);
	free(profile);
	free(pixels);
}

/* The most careful search can give up at any time, also when the window moves and while rows repeat. So these are
 * larger than the window, and get noisier at some place. */
static void
check_small(void)
{
	const int w = 200 + some(500), h = (130000 + some(500000)) / w, noisy = some(200000 / w), repeats = some(9), colors = 2 + some(254);
	uint8_t *const pixels = calloc(w * h, 4);
	uint32_t palette[256], *const to = (uint32_t *) pixels;
	for (int i = 0; i < 256; i++)
		palette[i] = any_color();
	for (int y = 0; y < h; y++) {
		const int same = y && (int) some(10) < (y < noisy ? 9 : repeats), part = some(w + 1);
		for (int x = 0; x < w; x++)
			to[y * w + x] = same ? to[(y - 1) * w + x] : palette[y >= noisy || x < part ? some(colors) : 0];
	}
	const PngPicture p = { .pixels = pixels, .w = w, .h = h, .effort = EFFORT_SMALL };
	check(&p);
	free(pixels);
}

/* ---- Animations ---- */

/* What a frame should be: the rectangle, the time and the canvas after it */
typedef struct {
	Rect rect;
	unsigned duration;
	uint32_t *canvas;
} Expected;

/* Undo the filters of 32-bit pixels, and put them on a canvas. */
static void
put_frame(const uint8_t *data, size_t size, Rect r, int over, uint32_t *canvas, int w)
{
	const size_t row = 4 * (size_t) r.w + 1, all = row * r.h;
	uint8_t *const bytes = calloc(1, all + row), *const rows = bytes + row;
	z_stream z = { .next_in = (uint8_t *) data, .avail_in = size, .next_out = rows, .avail_out = all };
	inflateInit(&z);
	if (inflate(&z, Z_FINISH) != Z_STREAM_END || z.total_out != all || z.avail_in)
		fail("a broken stream in a frame with %dx%d", r.w, r.h);
	inflateEnd(&z);
	for (int y = 0; y < r.h; y++) {
		uint8_t *const here = rows + y * row + 1, *const above = here - row;
		for (size_t i = 0; i + 1 < row; i++) {
			const int a = i < 4 ? 0 : here[i - 4], b = above[i], c = i < 4 ? 0 : above[i - 4];
			const int from_a = abs(b - c), from_b = abs(a - c), from_c = abs(a + b - 2 * c);
			const int paeth = from_a <= from_b && from_a <= from_c ? a : from_b <= from_c ? b : c;
			here[i] += (const int[]) { 0, a, b, (a + b) / 2, paeth }[here[-1] % 5];
		}
		for (int x = 0; x < r.w; x++) {
			const uint8_t *const p = here + 4 * x;
			if (over && p[3] != 255 && (p[0] | p[1] | p[2] | p[3]))
				fail("a pixel that is neither opaque nor empty lies over another one");
			if (!over || p[3])
				canvas[(size_t) (r.y + y) * w + r.x + x] = p[2] | p[1] << 8 | p[0] << 16 | (uint32_t) p[3] << 24;
		}
	}
	free(bytes);
}

static void
check_movie_file(const uint8_t *data, size_t size, const PngPicture *p, const Expected *e, int n, unsigned loops)
{
	uint32_t *const canvas = calloc(p->w * p->h, 4), number = 0;
	int frame = -1, place = 0, front = 0;
	Rect r = { 0 };
	size_t at = 8, from = 0;
	for (size_t length; (length = chunk_size(data, size, at)); at += length, place++) {
		const uint8_t *const c = data + at, *const d = c + 8;
		const uint32_t type = chunk_type(c);
		if (big32(c + length - 4) != crc32(0, c + 4, length - 8))
			fail("a wrong checksum in an animation");
		if (place == 0 && (type != IHDR || big32(d) != (unsigned) p->w || big32(d + 4) != (unsigned) p->h || d[8] != 8 || d[9] != 6))
			fail("a wrong header of an animation");
		if (place == 1 && (type != ACTL || length != 20 || big32(d) != (unsigned) n || big32(d + 4) != (loops < 0x7fffffff ? loops : 0x7fffffff)))
			fail("a wrong start of an animation");
		if (type == FCTL) {
			const Expected *const want = e + ++frame;
			r = (Rect) { big32(d + 12), big32(d + 16), big32(d + 4), big32(d + 8) };
			const Rect whole = { 0, 0, p->w, p->h }, one = { 0, 0, 1, 1 };
			const Rect right = !frame ? whole : rect_empty(want->rect) ? one : want->rect;
			if (frame >= n || length != 38 || big32(d) != number++ || memcmp(&r, &right, sizeof(r)) || d[24] || d[25] > (frame > 0))
				fail("frame %d has a wrong header", frame);
			front = d[25];
			over += front;
			const double time = 1000. * (d[20] << 8 | d[21]) / (d[22] << 8 | d[23]), unit = 1000. / (d[22] << 8 | d[23]);
			if (time - want->duration > unit / 2 || want->duration - time > unit / 2 || (want->duration <= 65535 && time != want->duration))
				fail("frame %d takes %.1f ms instead of %u", frame, time, want->duration);
			from = at;
		}
		if (type == IDAT || type == FDAT) {
			const int more = type == FDAT ? 4 : 0;
			if (!frame != !more || (more && big32(d) != number++))
				fail("wrong data for frame %d", frame);
			put_frame(d + more, length - 12 - more, r, front, canvas, p->w);
			if (memcmp(canvas, e[frame].canvas, (size_t) p->w * p->h * 4))
				fail("frame %d has other pixels", frame);
			const size_t most = ((size_t) r.w * 4 + 1) * r.h;
			if (at + length - from > most + most / 100 + 256)
				fail("frame %d has %zu bytes for %dx%d", frame, at + length - from, r.w, r.h);
		}
		if (type == IEND && length != 12)
			fail("a wrong end");
	}
	if (at != size || frame + 1 != n || place != 3 + 2 * n)
		fail("%d of %d frames, %zu bytes behind them", frame + 1, n, size - at);
	free(canvas);
}

/* Mark what changed, and some other pixels. There are no marks outside of the rectangle, and nobody knows
 * the bits behind the last column. */
static uint16_t *
draw_marks(const uint32_t *canvas, const uint32_t *old, int w, int h, Rect r)
{
	const int words = MARK_WORDS(w), more = some(3) ? 0 : 1 + some(20);
	uint16_t *const marks = calloc(words * h + 1, 2);
	for (int y = r.y; y < r.y + r.h; y++) {
		for (int x = r.x; x < r.x + r.w; x++)
			if (canvas[y * w + x] != old[y * w + x] || (more && !some(more)))
				marks[y * words + x / 16] |= 1 << x % 16;
		if (w % 16)
			marks[y * words + words - 1] |= some(65536) << w % 16;
	}
	marks[words * h] = some(65536);
	return marks;
}

static void
check_movie(void)
{
	const int w = 1 + some(some(3) ? 40 : 300), h = 1 + some(some(3) ? 40 : 200), n = 2 + some(6);
	const unsigned loops = some(3) ? some(5) : some(2) ? 0x7fffffff : UINT32_MAX - some(3);
	uint32_t *const canvas = calloc(w * h, 4), palette[256];
	/* In a busy picture, a frame with few changes often lies over the last one. */
	const int busy = some(2);
	for (int i = 0; i < 256; i++)
		palette[i] = any_color() | (busy ? 0xffu << 24 : 0);
	const PngPicture p = { .pixels = (uint8_t *) canvas, .w = w, .h = h, .effort = some(3) };
	Expected all[8];
	Output out = { 0 };
	PngMovie *const m = png_movie_new(&p);
	if (!m)
		fail("no memory for an animation");
	for (int i = 0; i < n; i++) {
		Rect r = { 0 };
		if (busy && (!i || some(2)))
			r = (Rect) { 0, 0, w, h };
		else if (some(5)) {
			r.x = some(w), r.y = some(h);
			r.w = 1 + some(w - r.x), r.h = 1 + some(h - r.y);
		}
		const int kind = busy && some(4) ? 0 : some(9), rare = busy ? i ? 2 + some(60) : 1 : some(2) ? 1 : 2 + some(60), solid = some(9);
		uint32_t *const old = malloc(4 * w * h);
		memcpy(old, canvas, 4 * w * h);
		for (int y = r.y; y < r.y + r.h; y++)
			for (int x = r.x; x < r.x + r.w; x++) {
				uint32_t *const q = canvas + y * w + x;
				if (!some(rare))
					*q = draw_pixel(kind, x, y, x ? q[-1] : 0, y ? q[-w] : 0, palette, 20) | (solid ? 0xffu << 24 : 0);
			}
		uint16_t *const marks = some(5) ? draw_marks(canvas, old, w, h, r) : NULL;
		all[i] = (Expected) { r, some(3) ? some(1000) : some(2) ? some(65536) : some(1 << 24), malloc(4 * w * h) };
		memcpy(all[i].canvas, canvas, 4 * w * h);
		if (!png_movie_add(m, &p, all[i].duration, r, marks, &out))
			fail("no memory for a frame");
		free(old);
		free(marks);
	}
	if (!png_movie_finish(m, loops, &out))
		fail("no memory for the end");
	uint8_t *const data = in_one_piece(&out);
	const size_t size = out.size;
	/* The output is ours now. The movie may not write there again. */
	output_clear(&out);
	if (png_movie_finish(m, loops, &out) || out.size)
		fail("a movie has two ends");
	png_movie_free(m);
	check_movie_file(data, size, &p, all, n, loops);
	movies++;
	frames += n;
	for (int i = 0; i < n; i++)
		free(all[i].canvas);
	free(data);
	free(canvas);
}

/* Files have a largest size, and the rest isn't calculated. */
static void
check_limit(void)
{
	enum { SIDE = 1024 };
	uint32_t *const canvas = malloc(4 * SIDE * SIDE);
	const PngPicture p = { .pixels = (uint8_t *) canvas, .w = SIDE, .h = SIDE };
	Output out = { 0 };
	PngMovie *const m = png_movie_new(&p);
	int n = 0;
	do
		for (int i = 0; i < SIDE * SIDE; i++)
			canvas[i] = any_color();
	while (png_movie_add(m, &p, 10, (Rect) { 0, 0, SIDE, SIDE }, NULL, &out) && ++n < 9);
	if (n != 2 || out.size > MOST_MOVIE + (1 << 18))
		fail("%d frames with noise have %zu bytes", n, out.size);
	png_movie_free(m);
	output_clear(&out);
	free(canvas);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 1500);
	check_limit();
	for (int i = 0; i < n; i++) {
		check_checksums();
		check_picture();
		check_movie();
		if (i % 10 == 0)
			check_small();
	}
	printf("png-writer: %ld files (%ld gray, %ld RGB, %ld palette, %ld gray with alpha, %ld RGBA, %ld with a profile, %ld huge), %.1f %% of the pixels\n",
		files, kinds[0], kinds[2], kinds[3], kinds[4], kinds[6], profiles, huge_ones, 100. * written / raw);
	printf("png-writer: %ld animations with %ld frames, %ld of them over the last one\n", movies, frames, over);
	return finish();
}
