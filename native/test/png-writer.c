/* What png-writer.c writes against libpng and zlib */
#include <png.h>
#include <setjmp.h>
#include <zlib.h>
#include "../checksums.h"
#include "../png-chunks.h"
#include "../png-writer.h"
#include "check.h"

static long files, kinds[7], profiles, written, raw;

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
			if (n != 25 || d[10] || d[11] || d[12] || (p->channels && bits != 32))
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

static void
check(const PngPicture *p)
{
	Output out = { 0 };
	if (!png_write(p, &out))
		fail("no memory for %dx%d", p->w, p->h);
	uint8_t *const data = malloc(out.size), *to = data;
	for (const Piece *q = out.first; q; to += q->size, q = q->next)
		memcpy(to, q->data, q->size);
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
	const int large = !some(20), wide = !some(40), high = !wide && !some(40);
	const int w = wide ? 8192 - some(9) : 1 + some(high ? 9 : large ? 500 : 70);
	const int h = high ? 8192 - some(9) : 1 + some(wide ? 9 : large ? 500 : 50);
	const size_t n = (size_t) w * h;
	uint32_t palette[256], *const pixels = malloc(4 * n);
	const int colors = 1 + some(some(2) ? 256 : 20);
	for (int i = 0; i < 256; i++)
		palette[i] = any_color();
	int kind = some(8);
	for (size_t i = 0; i < n; i++) {
		if (!some(5000))
			kind = some(8);          /* several in the same picture */
		pixels[i] = draw_pixel(kind, i % w, i / w, i ? pixels[i - 1] : 0, i >= (size_t) w ? pixels[i - w] : 0, palette, colors);
	}
	restrict_colors(pixels, n, some(8));
	PngPicture p = { .pixels = (uint8_t *) pixels, .w = w, .h = h, .channels = !some(6) };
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

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 1500);
	for (int i = 0; i < n; i++) {
		check_checksums();
		check_picture();
	}
	printf("png-writer: %ld files (%ld gray, %ld RGB, %ld palette, %ld gray with alpha, %ld RGBA, %ld with a profile), %.1f %% of the pixels\n",
		files, kinds[0], kinds[2], kinds[3], kinds[4], kinds[6], profiles, 100. * written / raw);
	return finish();
}
