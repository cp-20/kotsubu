/* png-reader.c against libpng: random files with every type of pixel, some
 * of them damaged, at once and as streams */
#include <png.h>
#include <zlib.h>
#include "../png-reader.h"
#include "check.h"

/* ---- What the reader needs from codecs.c ---- */

struct Filter {
	int stride, rows;
};

int
exif_orientation(const uint8_t *p, size_t n)
{
	return n && p[0] >= 1 && p[0] <= 8 ? p[0] : 1;
}

void
resize_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	for (int i = 0; i < count; i++)
		memcpy(out + f->rows++ * f->stride, rows + i * stride, f->stride);
}

int
save_profile(Image *img, const uint8_t *profile, size_t size)
{
	uint8_t *const copy = malloc(size);
	memcpy(copy, profile, size);
	free((void *) img->profile.bytes);
	img->profile = (WebPData) { copy, size };
	return 0;
}

int
dimensions_limit(Image *img, int w, int h, int pixels)
{
	if (w > 8192 || h > 8192 || w * h > pixels)
		return 413;
	img->source_w = w;
	img->source_h = h;
	return 0;
}

/* Whether the reader announced transparent pixels */
static int transparent;

int
prepare(Image *img, int w, int h, int orientation, int alpha)
{
	(void) orientation;
	transparent = alpha;
	img->frame = malloc((size_t) w * h * 4);
	img->filter = malloc(sizeof(Filter));
	*img->filter = (Filter) { 4 * w, 0 };
	return 0;
}

int
from_pixels(Image *img, int w, int h, int orientation, int alpha)
{
	(void) w;
	(void) h;
	(void) orientation;
	transparent = alpha;
	img->frame = img->scratch;
	img->scratch = NULL;
	return 0;
}

/* ---- libpng ---- */

typedef struct {
	const uint8_t *data;
	size_t left;
} Input;

typedef struct {
	int status, w, h, alpha;
	size_t profile;
	uint8_t *pixels;
} Reference;

static void
read_input(png_structp png, png_bytep out, png_size_t n)
{
	Input *const in = png_get_io_ptr(png);
	if (n > in->left)
		png_error(png, "truncated");
	memcpy(out, in->data, n);
	in->data += n;
	in->left -= n;
}

static void
stop(png_structp png, png_const_charp message)
{
	(void) message;
	png_longjmp(png, 1);
}

static void
ignore(png_structp png, png_const_charp message)
{
	(void) png;
	(void) message;
}

/* The settings of read_png() in codecs.c */
static Reference
reference(const uint8_t *file, size_t size)
{
	Reference r = { .status = 422 };
	Input in = { file, size };
	png_structp png = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, stop, ignore);
	png_infop info = png_create_info_struct(png);
	uint8_t *volatile pixels = NULL;
	if (setjmp(png_jmpbuf(png))) {
		free(pixels);
		png_destroy_read_struct(&png, &info, NULL);
		return r;
	}
	png_set_read_fn(png, &in, read_input);
	png_set_chunk_malloc_max(png, 1 << 20);
	png_read_info(png, info);
	r.w = png_get_image_width(png, info);
	r.h = png_get_image_height(png, info);
	if (r.w > 8192 || r.h > 8192 || r.w * r.h > 12000000)
		stop(png, NULL);
	png_charp name;
	png_bytep profile;
	png_uint_32 length;
	int method;
	double gamma;
	if (png_get_iCCP(png, info, &name, &method, &profile, &length))
		r.profile = memcmp(profile + 16, "RGB ", 4) ? 0 : length;
	else if (png_get_gAMA(png, info, &gamma) && gamma > 0)
		png_set_gamma(png, 2.2, gamma);
	const int type = png_get_color_type(png, info);
	r.alpha = (type & PNG_COLOR_MASK_ALPHA) || png_get_valid(png, info, PNG_INFO_tRNS);
	png_set_benign_errors(png, 0);
	png_set_check_for_invalid_index(png, 0);
	png_set_crc_action(png, PNG_CRC_ERROR_QUIT, PNG_CRC_ERROR_QUIT);
	png_set_expand(png);
	if (png_get_bit_depth(png, info) == 16)
		png_set_strip_16(png);
	if (!(type & PNG_COLOR_MASK_COLOR))
		png_set_gray_to_rgb(png);
	if (!r.alpha)
		png_set_add_alpha(png, 255, PNG_FILLER_AFTER);
	png_set_bgr(png);
	const int passes = png_set_interlace_handling(png);
	png_read_update_info(png, info);
	pixels = calloc(r.h, 4 * r.w);
	for (int i = 0; i < passes; i++)
		for (int y = 0; y < r.h; y++)
			png_read_row(png, pixels + (size_t) y * 4 * r.w, NULL);
	png_read_end(png, NULL);
	png_destroy_read_struct(&png, &info, NULL);
	r.pixels = pixels;
	r.status = 0;
	return r;
}

/* ---- Comparison ---- */

static long runs, accepted, left_to_libpng;

/* What may differ from libpng. The checksum behind the pixels or a profile
 * is not verified, so damage with a valid CRC can stay unnoticed there. */
enum Damage { INTACT, DAMAGED, DAMAGED_WITH_CRC, DAMAGED_PROFILE };

typedef struct {
	uint8_t *data;
	size_t size;
	int usual;                 /* nothing that is left to libpng */
} File;

static void
compare(const char *name, const File *f, const Reference *r, int stream, int resized, enum Damage damage)
{
	Image img = { .resized = resized };
	PngReader *const reader = png_reader_new();
	size_t have = stream ? 8 : 0;
	int status = PNG_MORE;
	/* The data moves when more arrives, and nothing is behind it. */
	while (status == PNG_MORE && have < f->size) {
		const size_t left = f->size - have, more = !stream ? left : 1 + some(some(3) ? left / 4 + 2 : 40);
		have += more < left ? more : left;
		free(img.src);
		img.src = malloc(have);
		memcpy(img.src, f->data, have);
		img.len = have;
		status = png_reader_push(reader, &img, !stream);
	}
	png_reader_free(reader);
	runs++;
	accepted += !status;
	left_to_libpng += status == 415;
	if (status == PNG_MORE)
		status = 422;
	if (status == 415) {
		if (!stream && (img.frame || img.scratch || img.filter || img.profile.size))
			fail("%s: changed before it was left to libpng", name);
		if (f->usual && !damage)
			fail("%s: left to libpng", name);
	}
	else if (status != r->status) {
		if (!damage)
			fail("%s: status %d, libpng %d", name, status, r->status);
	}
	else if (!status) {
		int see_through = 0;
		for (int i = 0; i < r->w * r->h; i++)
			see_through |= r->pixels[4 * i + 3] != 255;
		if (img.source_w != r->w || img.source_h != r->h)
			fail("%s: %dx%d, libpng %dx%d", name, img.source_w, img.source_h, r->w, r->h);
		else if (memcmp(img.frame, r->pixels, 4 * (size_t) r->w * r->h) && damage != DAMAGED_PROFILE)
			fail("%s: different pixels", name);
		else if (img.profile.size != r->profile && !damage)
			fail("%s: a profile of %zu bytes, libpng %zu", name, img.profile.size, r->profile);
		/* Rows are announced before they are read. */
		else if (transparent != (img.filter ? r->alpha : see_through))
			fail("%s: wrong about transparent pixels", name);
	}
	free(img.src);
	free(img.frame);
	free(img.scratch);
	free(img.filter);
	free((void *) img.profile.bytes);
}

static void
check(const char *name, const File *f, enum Damage damage)
{
	Reference r = reference(f->data, f->size);
	for (int i = 0; i < 4; i++)
		compare(name, f, &r, i & 1, i >> 1, damage);
	free(r.pixels);
}

/* ---- Files ---- */

static void
put(File *f, const void *data, size_t n)
{
	f->data = realloc(f->data, f->size + n + 1);
	memcpy(f->data + f->size, data, n);
	f->size += n;
}

static void
put_chunk(File *f, const char *name, const void *data, size_t n)
{
	uint8_t word[4];
	png_save_uint_32(word, n);
	put(f, word, 4);
	put(f, name, 4);
	put(f, n ? data : "", n);
	png_save_uint_32(word, crc32(0, f->data + f->size - n - 4, n + 4));
	put(f, word, 4);
}

static void
put_profile(File *f, int gray)
{
	const size_t n = 300 + 4 * some(some(4) ? 300 : 30000);
	uint8_t *const profile = calloc(1, n);
	png_save_uint_32(profile, n);
	memcpy(profile + 8, "\2\x10", 2);
	memcpy(profile + 12, gray ? "mntrGRAYXYZ " : "mntrRGB XYZ ", 12);
	memcpy(profile + 36, "acsp", 4);
	memcpy(profile + 68, "\0\0\xf6\xd6\0\1\0\0\0\0\xd3\x2d", 12);
	for (size_t i = 132; i < n; i++)
		profile[i] = 7 * i;
	uLongf size = compressBound(n);
	uint8_t *const data = malloc(5 + size);
	memcpy(data, "icc\0\0", 5);
	compress(data + 5, &size, profile, n);
	put_chunk(f, "iCCP", data, 5 + size);
	free(profile);
	free(data);
}

/* The bytes of all rows without filters. indices: how many a palette may use */
static uint8_t *
draw(int h, int bytes, int step, int indices, int depth)
{
	uint8_t *const p = malloc(h * bytes);
	const int kind = some(4);
	for (int y = 0; y < h; y++) {
		uint8_t *const row = p + y * bytes;
		for (int x = 0; x < bytes; x++) {
			const uint8_t left = x >= step ? row[x - step] : 7, above = y ? row[x - bytes] : 9;
			switch (kind) {
			case 0: row[x] = some(256); break;
			case 1: row[x] = x / step * 3 + 2 * y + x % step * 40; break;
			case 2: row[x] = some(9) ? left : some(256); break;
			default: row[x] = some(20) ? above + some(3) : some(256);
			}
		}
		for (int x = 0; indices && x < bytes; x++) {
			unsigned packed = 0;
			for (int i = 0; i < 8 / depth; i++)
				packed = packed << depth | (row[x] >> i) % indices;
			row[x] = packed;
		}
	}
	return p;
}

static uint8_t
predict(int filter, int left, int above, int corner)
{
	const int e = left + above - corner, a = abs(e - left), b = abs(e - above), c = abs(e - corner);
	switch (filter) {
	case 1: return left;
	case 2: return above;
	case 3: return (left + above) / 2;
	case 4: return a <= b && a <= c ? left : b <= c ? above : corner;
	default: return 0;
	}
}

static uint8_t *
filter_rows(const uint8_t *p, int h, int bytes, int step)
{
	uint8_t *const out = malloc(h * (bytes + 1));
	/* Often the same filter for most rows */
	const int usual = some(7);
	for (int y = 0; y < h; y++) {
		const uint8_t *const row = p + y * bytes;
		uint8_t *const to = out + y * (bytes + 1);
		to[0] = usual < 5 && some(12) ? usual : (int) some(5);
		for (int x = 0; x < bytes; x++) {
			const int left = x >= step ? row[x - step] : 0, above = y ? row[x - bytes] : 0;
			to[1 + x] = row[x] - predict(to[0], left, above, x >= step && y ? row[x - step - bytes] : 0);
		}
	}
	return out;
}

/* A chunk that makes one color transparent, often one from the picture */
static void
put_key(File *f, const uint8_t *pixels, size_t count, int channels, int depth)
{
	uint8_t key[6] = { 0 };
	const uint8_t *const p = pixels + some(count) * channels * (depth / 8 + !(depth / 8));
	for (int i = 0; i < channels; i++)
		if (depth == 16)
			memcpy(key + 2 * i, p + 2 * i, 2);
		else
			key[2 * i + 1] = p[i] >> (8 - depth);
	if (!some(4))
		key[0] = some(256);
	put_chunk(f, "tRNS", key, 2 * channels);
}

static File
make(char *name, size_t room)
{
	static const uint8_t channels[7] = { 1, 0, 3, 1, 2, 0, 4 }, types[5] = { 0, 2, 3, 4, 6 };
	/* The longest rows have more bytes than the history of a zlib stream. */
	const int type = types[some(5)], large = !some(12), wide = !some(15);
	const int depth = type == 3 ? 1 << some(4) : type ? 8 << !some(wide ? 2 : 4) : 1 << some(5);
	const int w = wide ? 8192 - some(9) : 1 + some(large ? 700 : 70), h = 1 + some(wide ? 6 : large ? 500 : 40);
	const int bits = channels[type] * depth, step = (bits + 7) / 8, entries = type != 3 ? 0 : some(3) ? 1 << depth : 1 + some(1 << depth);
	const int bytes = (w * bits + 7) / 8;
	/* An index can be behind the palette. */
	const int indices = entries && !some(4) ? 1 << depth : entries;
	uint8_t *const pixels = draw(h, bytes, step, indices, depth), *const rows = filter_rows(pixels, h, bytes, step);
	File f = { 0 };
	put(&f, "\211PNG\r\n\032\n", 8);
	/* Those with several passes are left to libpng. It's enough to say so in
	 * the header, even if the rows don't fit. */
	const int passes = !some(15);
	uint8_t head[13] = { [8] = depth, [9] = type, [12] = passes };
	png_save_uint_32(head, w);
	png_save_uint_32(head + 4, h);
	put_chunk(&f, "IHDR", head, 13);
	const int profile = !some(8), extra = some(8);
	f.usual = (profile || extra != 1) && !passes;
	if (profile)
		put_profile(&f, !(type & 2));
	/* The usual gamma, and one which takes a conversion */
	if (extra == 0)
		put_chunk(&f, "gAMA", "\0\0\xb1\x8f", 4);
	else if (extra == 1)
		put_chunk(&f, "gAMA", "\0\1\x86\xa0", 4);
	else if (extra == 2)
		put_chunk(&f, "sRGB", "\0", 1);
	else if (extra == 3)
		put_chunk(&f, "tEXt", "a\0b", 3);
	uint8_t palette[768];
	for (int i = 0; i < 768; i++)
		palette[i] = some(256);
	if (type == 3)
		put_chunk(&f, "PLTE", palette, 3 * entries);
	else if (type & 2 && !some(6))
		put_chunk(&f, "PLTE", palette, 3 * (1 + some(256)));
	if (type == 3 && some(2)) {
		for (int i = 0; i < entries; i++)
			palette[i] = some(3) ? 255 : some(256);
		put_chunk(&f, "tRNS", palette, 1 + some(entries));
	}
	else if ((type == 0 || type == 2) && !some(3))
		put_key(&f, pixels, h * bytes / (channels[type] * (depth / 8 + !(depth / 8))), channels[type], depth);
	uLongf size = compressBound(h * (bytes + 1));
	uint8_t *const data = malloc(size);
	compress2(data, &size, rows, h * (bytes + 1), some(10));
	/* Any number of chunks, also empty and very short ones */
	for (size_t at = 0, n; at < size; at += n) {
		n = some(3) ? size - at : some(4) ? some(size - at + 1) : some(size - at < 5 ? size - at + 1 : 5);
		put_chunk(&f, "IDAT", data + at, n);
	}
	if (!some(6))
		put_chunk(&f, "tEXt", "b\0c", 3);
	put_chunk(&f, "IEND", NULL, 0);
	if (!some(8))
		put(&f, "trailing", 1 + some(8));
	snprintf(name, room, "%dx%d, type %d, depth %d%s", w, h, type, depth, profile ? ", profile" : "");
	free(pixels);
	free(rows);
	free(data);
	return f;
}

/* Visit the chunks to correct their CRC. Returns whether this byte belongs
 * to a color profile. */
static int
repair(uint8_t *p, size_t size, size_t damaged)
{
	int in_profile = 0;
	for (size_t at = 8; at + 12 <= size;) {
		const uint32_t n = png_get_uint_32(p + at);
		if (n > size - at - 12)
			break;
		png_save_uint_32(p + at + 8 + n, crc32(0, p + at + 4, n + 4));
		in_profile |= damaged >= at && damaged < at + n + 12 && !memcmp(p + at + 4, "iCCP", 4);
		at += n + 12;
	}
	return in_profile;
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 800);
	for (int i = 0; i < n; i++) {
		char name[100], other[200];
		File f = make(name, sizeof(name));
		check(name, &f, INTACT);
		for (int k = 0; i % 3 == 0 && k < 3; k++) {
			File g = { malloc(f.size), f.size, 0 };
			memcpy(g.data, f.data, f.size);
			const size_t at = 8 + some(f.size - 8);
			g.data[at] ^= 1 << some(8);
			snprintf(other, sizeof(other), "%s, damaged at %zu", name, at);
			if (k == 1)
				g.size = 40 + some(f.size - 40);
			check(other, &g, k < 2 ? DAMAGED : repair(g.data, g.size, at) ? DAMAGED_PROFILE : DAMAGED_WITH_CRC);
			free(g.data);
		}
		free(f.data);
	}
	printf("png: %ld runs, %ld accepted, %ld left to libpng\n", runs, accepted, left_to_libpng);
	return finish();
}
