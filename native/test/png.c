/* png-reader.c against libpng: random files with every type of pixel, some
 * of them damaged, at once and as streams */
#include <math.h>
#include <png.h>
#include <zlib.h>
#include "../png-reader.h"
#include "check.h"

/* ---- What the reader needs from codecs.c ---- */

int
exif_orientation(const uint8_t *p, size_t n)
{
	return n && p[0] >= 1 && p[0] <= 8 ? p[0] : 1;
}

void
resize_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	for (int i = 0; i < count; i++)
		memcpy(out + 4 * f->fed++ * f->w, rows + i * stride, 4 * f->w);
}

int
save_profile(Image *img, const uint8_t *profile, size_t size)
{
	uint8_t *const copy = malloc(size);
	memcpy(copy, profile, size);
	free(img->profile.bytes);
	img->profile = (Profile) { copy, size };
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
	*img->filter = (Filter) { .w = w };
	return 0;
}

void
resize_free(Filter *f)
{
	free(f);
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

/* The nearest levels for all samples with 16 bits, if there is this gamma value */
static const uint8_t *
levels_for(uint32_t gamma)
{
	static uint8_t levels[65536];
	static uint32_t last = -1;
	for (int v = 0; gamma != last && v < 65536; v++)
		levels[v] = 255 * (gamma ? powl(v / 65535.L, 100000 / (gamma * 2.2L)) : v / 65535.L) + 0.5L;
	last = gamma;
	return levels;
}

/* The pixels as libpng reads them, with 16 bits. We choose the levels, because libpng uses
 * small tables for a gamma value, and isn't sure whether to use it if there is an sRGB
 * chunk. */
static Reference
reference(const uint8_t *file, size_t size)
{
	Reference r = { .status = 422 };
	Input in = { file, size };
	png_structp png = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, stop, ignore);
	png_infop info = png_create_info_struct(png);
	uint8_t *volatile kept = NULL;
	if (setjmp(png_jmpbuf(png))) {
		free(kept);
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
	png_fixed_point gamma = 0;
	if (png_get_iCCP(png, info, &name, &method, &profile, &length))
		r.profile = memcmp(profile + 16, "RGB ", 4) ? 0 : length;
	else if (!png_get_sRGB(png, info, &method))
		png_get_gAMA_fixed(png, info, &gamma);
	if (gamma < 1000 || (gamma > 43181 && gamma < 47848) || gamma > 10000000)
		gamma = 0;
	const int type = png_get_color_type(png, info);
	r.alpha = (type & PNG_COLOR_MASK_ALPHA) || png_get_valid(png, info, PNG_INFO_tRNS);
	png_set_benign_errors(png, 0);
	png_set_check_for_invalid_index(png, 0);
	png_set_crc_action(png, PNG_CRC_ERROR_QUIT, PNG_CRC_ERROR_QUIT);
	png_set_expand_16(png);
	if (!(type & PNG_COLOR_MASK_COLOR))
		png_set_gray_to_rgb(png);
	if (!r.alpha)
		png_set_add_alpha(png, 65535, PNG_FILLER_AFTER);
	png_set_bgr(png);
	const int passes = png_set_interlace_handling(png);
	png_read_update_info(png, info);
	uint8_t *const pixels = kept = calloc(r.h, 8 * r.w);
	for (int i = 0; i < passes; i++)
		for (int y = 0; y < r.h; y++)
			png_read_row(png, pixels + (size_t) y * 8 * r.w, NULL);
	png_read_end(png, NULL);
	png_destroy_read_struct(&png, &info, NULL);
	const uint8_t *const levels = levels_for(gamma);
	for (int i = 0; i < 4 * r.w * r.h; i++) {
		const int v = pixels[2 * i] << 8 | pixels[2 * i + 1];
		pixels[i] = i % 4 == 3 ? (v + 128) / 257 : levels[v];
	}
	r.pixels = pixels;
	r.status = 0;
	return r;
}

/* ---- Comparison ---- */

static long runs, accepted;

typedef struct {
	uint8_t *data;
	size_t size;
} File;

/* Give a file to the reader, at once or in parts. */
static int
decode(Image *img, const File *f, int stream)
{
	PngReader *const reader = png_reader_new();
	size_t have = stream ? 8 : 0;
	int status = PNG_MORE;
	/* The data moves when more arrives, and nothing is behind it. */
	while (status == PNG_MORE && have < f->size) {
		const size_t left = f->size - have, more = !stream ? left : 1 + some(some(3) ? left / 4 + 2 : 40);
		have += more < left ? more : left;
		free(img->src);
		img->src = malloc(have);
		memcpy(img->src, f->data, have);
		img->len = have;
		status = png_reader_push(reader, img, !stream);
	}
	png_reader_free(reader);
	runs++;
	accepted += !status;
	return status == PNG_MORE ? 422 : status;
}

static void
release(Image *img)
{
	free(img->src);
	free(img->frame);
	free(img->scratch);
	free(img->filter);
	free((void *) img->profile.bytes);
}

static void
compare(const char *name, const File *f, const Reference *r, int stream, int resized)
{
	Image img = { .resized = resized };
	const int status = decode(&img, f, stream);
	if (status != r->status)
		fail("%s: status %d, libpng %d", name, status, r->status);
	else if (!status) {
		int see_through = 0;
		for (int i = 0; i < r->w * r->h; i++)
			see_through |= r->pixels[4 * i + 3] != 255;
		if (img.source_w != r->w || img.source_h != r->h)
			fail("%s: %dx%d, libpng %dx%d", name, img.source_w, img.source_h, r->w, r->h);
		else if (memcmp(img.frame, r->pixels, 4 * (size_t) r->w * r->h))
			fail("%s: different pixels", name);
		else if (img.profile.size != r->profile)
			fail("%s: a profile of %zu bytes, libpng %zu", name, img.profile.size, r->profile);
		/* Rows are announced before they are read. */
		else if (transparent != (img.filter ? r->alpha : see_through))
			fail("%s: wrong about transparent pixels", name);
	}
	release(&img);
}

static void
check(const char *name, const File *f)
{
	Reference r = reference(f->data, f->size);
	for (int i = 0; i < 4; i++)
		compare(name, f, &r, i & 1, i >> 1);
	free(r.pixels);
}

/* It doesn't matter what a damaged file gives, but the reader has to end and stay inside of
 * its memory. */
static void
check_damaged(const File *f)
{
	for (int i = 0; i < 4; i++) {
		Image img = { .resized = i >> 1 };
		decode(&img, f, i & 1);
		release(&img);
	}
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

/* Some profiles have no room for the table of their parts, so they don't count. */
static void
put_profile(File *f, int gray)
{
	const int n = 300 + 4 * some(some(4) ? 300 : 30000), most = (n - 132) / 12, parts = some(4) ? some(most + 1) : most + some(2);
	uint8_t *const profile = calloc(1, n);
	png_save_uint_32(profile, n);
	memcpy(profile + 8, "\2\x10", 2);
	memcpy(profile + 12, gray ? "mntrGRAYXYZ " : "mntrRGB XYZ ", 12);
	memcpy(profile + 36, "acsp", 4);
	memcpy(profile + 68, "\0\0\xf6\xd6\0\1\0\0\0\0\xd3\x2d", 12);
	png_save_uint_32(profile + 128, parts);
	/* All parts are empty. libpng ignores chunks with less than 92 bytes, so
	 * there has to be something in the header, too. */
	for (int i = 84; i < n; i++)
		if (i < 128 || i >= 132 + 12 * parts)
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
	const int kind = some(4), new = some(2) ? 1 : 2 + some(9), empty = !some(3);
	for (int y = 0; y < h; y++) {
		uint8_t *const row = p + y * bytes;
		/* Many pictures have rows that are the same as the one above them. */
		if (y && some(new)) {
			memcpy(row, row - bytes, bytes);
			continue;
		}
		/* The same as what the first row is compared to */
		if (!y && empty) {
			memset(row, 0, bytes);
			continue;
		}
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

/* any: whether pixels can have all values. Then some rows get the same data as the row above
 * them, which gives other pixels for most filters. */
static uint8_t *
filter_rows(uint8_t *p, int h, int bytes, int step, int any)
{
	uint8_t *const out = malloc(h * (bytes + 1));
	const int new = any && !some(3) ? 2 + some(9) : 1;
	/* Often the same filter for most rows */
	const int usual = some(7);
	for (int y = 0; y < h; y++) {
		uint8_t *const row = p + y * bytes;
		uint8_t *const to = out + y * (bytes + 1);
		const int again = y && some(new);
		to[0] = again ? to[-bytes - 1] : usual < 5 && some(12) ? usual : (int) some(5);
		for (int x = 0; x < bytes; x++) {
			const int left = x >= step ? row[x - step] : 0, above = y ? row[x - bytes] : 0;
			const uint8_t guess = predict(to[0], left, above, x >= step && y ? row[x - step - bytes] : 0);
			if (again)
				row[x] = (to[1 + x] = to[x - bytes]) + guess;
			else
				to[1 + x] = row[x] - guess;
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
	/* With a side of more than 512 pixels, the resizer takes the rows. */
	const int narrow = some(3);
	const int depth = type == 3 ? 1 << some(4) : type ? 8 << !some(wide ? 2 : 4) : 1 << some(5);
	const int w = wide ? 8192 - some(9) : (narrow == 0 ? 500 : 1) + some(large ? 700 : 70);
	const int h = (narrow == 1 && !wide ? 500 : 1) + some(wide ? 6 : large ? 500 : 40);
	const int bits = channels[type] * depth, step = (bits + 7) / 8, entries = type != 3 ? 0 : some(3) ? 1 << depth : 1 + some(1 << depth);
	/* An index can be behind the palette. */
	const int indices = entries && !some(4) ? 1 << depth : entries;
	/* Each pass of an interlaced file is a picture of its own. */
	const int interlaced = !some(3);
	uint8_t *pixels = NULL;
	size_t count = 0;
	File f = { 0 }, all = { 0 };
	for (int i = interlaced ? 0 : 6; i < 7; i++) {
		const int across = interlaced ? PNG_PASS_COLS(w, i) : w, down = interlaced ? PNG_PASS_ROWS(h, i) : h;
		const int bytes = (across * bits + 7) / 8;
		if (!across || !down)
			continue;
		free(pixels);
		pixels = draw(down, bytes, step, indices, depth);
		uint8_t *const rows = filter_rows(pixels, down, bytes, step, !indices);
		put(&all, rows, down * (bytes + 1));
		free(rows);
		count = down * bytes / (channels[type] * (depth / 8 + !(depth / 8)));
	}
	put(&f, "\211PNG\r\n\032\n", 8);
	uint8_t head[13] = { [8] = depth, [9] = type, [12] = interlaced };
	png_save_uint_32(head, w);
	png_save_uint_32(head + 4, h);
	put_chunk(&f, "IHDR", head, 13);
	const int profile = !some(8), extra = some(8);
	if (profile)
		put_profile(&f, !(type & 2));
	/* The usual gamma, and one which takes a conversion */
	if (extra == 0)
		put_chunk(&f, "gAMA", "\0\0\xb1\x8f", 4);
	else if (extra == 1) {
		static const uint8_t gammas[4][4] = { { 0, 1, 0x86, 0xa0 }, { 0, 0, 0x4e, 0x20 }, { 0, 0, 3, 0xe8 }, { 0, 0x98, 0x96, 0x80 } };
		put_chunk(&f, "gAMA", gammas[some(4)], 4);
	}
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
		put_key(&f, pixels, count, channels[type], depth);
	uLongf size = compressBound(all.size);
	uint8_t *const data = malloc(size);
	compress2(data, &size, all.data, all.size, some(10));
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
	snprintf(name, room, "%dx%d, type %d, depth %d%s%s", w, h, type, depth, interlaced ? ", interlaced" : "", profile ? ", profile" : "");
	free(pixels);
	free(all.data);
	free(data);
	return f;
}

/* ---- Unusual files ---- */

/* A small picture, which has the same pixels for each type and depth */
enum { W = 9, H = 5 };

static File
start(int type, int depth)
{
	File f = { 0 };
	const uint8_t head[13] = { [3] = W, [7] = H, [8] = depth, [9] = type };
	put(&f, "\211PNG\r\n\032\n", 8);
	put_chunk(&f, "IHDR", head, 13);
	return f;
}

/* more: how many bytes are behind the rows */
static File
end(File f, int more)
{
	static const uint8_t channels[7] = { 1, 0, 3, 1, 2, 0, 4 };
	const int bytes = 1 + (W * channels[f.data[25]] * f.data[24] + 7) / 8, n = H * bytes + more;
	uint8_t *const rows = malloc(n);
	for (int i = 0; i < n; i++)
		rows[i] = i % bytes ? 37 * i : 0;
	uLongf size = compressBound(n);
	uint8_t *const data = malloc(size);
	compress(data, &size, rows, n);
	put_chunk(&f, "IDAT", data, size);
	put_chunk(&f, "IEND", NULL, 0);
	free(rows);
	free(data);
	return f;
}

/* A file which should have this result, and the same pixels as another one */
static void
expect(const char *name, File f, int status, File other)
{
	for (int stream = 0; stream < 2; stream++) {
		Image a = { 0 }, b = { 0 };
		const int got = decode(&a, &f, stream);
		const int turned = a.transpose, see_through = transparent;
		if (decode(&b, &other, 0))
			fail("%s: the usual file is wrong", name);
		else if (got != status)
			fail("%s: status %d instead of %d", name, got, status);
		else if (!got && (memcmp(a.frame, b.frame, 4 * W * H) || turned != b.transpose || see_through != transparent))
			fail("%s: another picture", name);
		else if (!got && a.profile.size != b.profile.size)
			fail("%s: a profile of %zu bytes instead of %zu", name, a.profile.size, b.profile.size);
		release(&a);
		release(&b);
	}
	free(f.data);
	free(other.data);
}

/* The same picture with other colors, which the comparison with libpng knows */
static void
expect_correction(const char *name, File f)
{
	check(name, &f);
	free(f.data);
}

static File
with(File f, const char *name, const void *data, size_t n)
{
	put_chunk(&f, name, data, n);
	return f;
}

static File
with_gamma(File f, uint32_t gamma)
{
	uint8_t data[4];
	png_save_uint_32(data, gamma);
	return with(f, "gAMA", data, 4);
}

/* A profile of 144 bytes, which has room for one part in its table. Its
 * compressed data misses some bytes at the end. */
static File
with_profile(File f, const char *space, const char *signature, int parts, int missing)
{
	uint8_t profile[144] = { [3] = 144, [131] = parts }, data[300] = "icc";
	memcpy(profile + 16, space, 4);
	memcpy(profile + 36, signature, 4);
	uLongf size = sizeof(data) - 5;
	compress(data + 5, &size, profile, sizeof(profile));
	return with(f, "iCCP", data, 5 + size - missing);
}

/* Valid files which break the rules for chunks that a decoder can ignore, or
 * which are for others than libpng */
static void
check_unusual_files(void)
{
#define RGB(depth) start(2, depth)
#define PLAIN(depth) end(RGB(depth), 0)
	for (int more = 1; more < 100000; more *= 7)
		expect("more data than the rows need", end(RGB(8), more), 0, PLAIN(8));

	/* A gamma counts if nothing else says what the samples mean. */
	static const struct { uint32_t gamma; int counts; } gammas[] = {
		{ 0, 0 }, { 999, 0 }, { 1000, 1 }, { 43181, 1 }, { 43182, 0 }, { 47728, 0 }, { 47847, 0 }, { 47848, 1 },
		{ 10000000, 1 }, { 10000001, 0 }, { 0xffffffff, 0 },
	};
	for (size_t i = 0; i < sizeof(gammas) / sizeof(*gammas); i++)
		for (int depth = 8; depth <= 16; depth *= 2)
			if (gammas[i].counts)
				expect_correction("a gamma", end(with_gamma(RGB(depth), gammas[i].gamma), 0));
			else
				expect("a gamma without a use", end(with_gamma(RGB(depth), gammas[i].gamma), 0), 0, PLAIN(depth));
#define ODD(f) with_gamma(f, 100000)
	expect("sRGB and a gamma", end(with(ODD(RGB(8)), "sRGB", "\3", 1), 0), 0, PLAIN(8));
	expect("a gamma and sRGB", end(ODD(with(RGB(8), "sRGB", "", 1)), 0), 0, PLAIN(8));
	expect_correction("sRGB with a wrong number", end(ODD(with(RGB(8), "sRGB", "\4", 1)), 0));
	expect_correction("sRGB with two bytes", end(ODD(with(RGB(8), "sRGB", "\0", 2)), 0));

#define PROFILED end(with_profile(RGB(8), "RGB ", "acsp", 0, 0), 0)
	expect("a profile and a gamma", end(with_profile(ODD(RGB(8)), "RGB ", "acsp", 0, 0), 0), 0, PROFILED);
	expect("a gray profile and a gamma", end(ODD(with_profile(start(0, 8), "GRAY", "acsp", 0, 0)), 0), 0, end(start(0, 8), 0));
	expect("a profile for other samples", end(with_profile(start(0, 8), "RGB ", "acsp", 0, 0), 0), 0, end(start(0, 8), 0));
	expect_correction("a profile for other samples and a gamma", end(ODD(with_profile(start(0, 8), "RGB ", "acsp", 0, 0)), 0));
	expect_correction("a gray profile for colors and a gamma", end(ODD(with_profile(RGB(8), "GRAY", "acsp", 0, 0)), 0));
	expect_correction("a profile without its signature and a gamma", end(ODD(with_profile(RGB(8), "RGB ", "nope", 0, 0)), 0));
	expect("a profile with one part", end(with_profile(RGB(8), "RGB ", "acsp", 1, 0), 0), 0, PROFILED);
	expect("a profile without room for its parts", end(with_profile(RGB(8), "RGB ", "acsp", 2, 0), 0), 0, PLAIN(8));
	expect_correction("a profile without room for its parts and a gamma", end(ODD(with_profile(RGB(8), "RGB ", "acsp", 2, 0)), 0));
	expect("a profile without a checksum", end(with_profile(RGB(8), "RGB ", "acsp", 0, 4), 0), 0, PROFILED);
	expect("half of a profile", end(with_profile(RGB(8), "RGB ", "acsp", 0, 14), 0), 0, PLAIN(8));

	/* EXIF data with only an orientation, as exif_orientation() reads it here */
	File behind = PLAIN(8);
	put_chunk(&behind, "eXIf", "\6", 1);
	expect("EXIF data behind the end", behind, 0, PLAIN(8));

	/* Without a palette, the order of these chunks doesn't matter. */
#define KEYED(f) with(f, "tRNS", "\0\x25\0\x4a\0\x6f", 6)
	expect("a transparent color in front of sRGB", end(with(KEYED(RGB(8)), "sRGB", "", 1), 0), 0, end(KEYED(RGB(8)), 0));
	expect_correction("a transparent color in front of a gamma", end(ODD(KEYED(RGB(8))), 0));
	expect("a transparent color in front of a profile", end(with_profile(KEYED(RGB(8)), "RGB ", "acsp", 0, 0), 0), 0,
		end(KEYED(with_profile(RGB(8), "RGB ", "acsp", 0, 0)), 0));

	uint8_t colors[48], alphas[16];
	for (int i = 0; i < 48; i++)
		colors[i] = 91 * i;
	for (int i = 0; i < 16; i++)
		alphas[i] = 50 * i;
#define FOUR(colors) with(start(3, 2), "PLTE", colors, sizeof(colors))
	expect("no alpha values", end(with(FOUR(colors), "tRNS", "", 0), 0), 0, end(FOUR(colors), 0));
	for (int n = 5; n <= 16; n++)
		expect("more alpha values than indices", end(with(FOUR(colors), "tRNS", alphas, n), 0), 0, end(with(FOUR(colors), "tRNS", alphas, 4), 0));

	static const uint8_t one[8] = { [3] = 1 }, two[8] = { [3] = 2 }, frame[26] = { [7] = W, [11] = H };
#define CONTROL(f) with(f, "fcTL", frame, 26)
	expect("the picture is the only frame", end(CONTROL(with(RGB(8), "acTL", one, 8)), 0), 0, PLAIN(8));
	expect("a frame in front of acTL", end(with(CONTROL(RGB(8)), "acTL", one, 8), 0), 0, PLAIN(8));
	expect("the only frame isn't the picture", end(with(RGB(8), "acTL", one, 8), 0), 416, PLAIN(8));
	expect("two frames", end(CONTROL(with(RGB(8), "acTL", two, 8)), 0), 416, PLAIN(8));
	expect("a frame, but no animation", end(CONTROL(RGB(8)), 0), 0, PLAIN(8));
}

/* Profiles that say they are complete, but are not. The definition of the format has found the first two files: the
 * reader ignores their gamma because of the profile, although it cannot use that. */
static void
check_damaged_profiles(void)
{
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wc23-extensions"
	static uint8_t cut[] = {
#embed "readers/profiles/gray-breaks-off.png"
	}, longer[] = {
#embed "readers/profiles/gray-longer.png"
	};
#pragma clang diagnostic pop
	check_damaged(&(File) { cut, sizeof(cut) });
	check_damaged(&(File) { longer, sizeof(longer) });
	for (int gray = 0; gray < 2; gray++) {
		int size = 1;
		/* Up to one that has nothing but its name */
		for (int missing = 0; size; missing++) {
			File head = with_gamma(start(gray ? 0 : 2, 8), 100000);
			const size_t before = head.size;
			head = with_profile(head, gray ? "GRAY" : "RGB ", "acsp", 0, missing);
			size = head.size - before > 12 + 5;
			const File f = end(head, 0);
			check_damaged(&f);
			free(f.data);
		}
	}
}

/* All readers share the levels for a gamma value. So two files that arrive at the same time
 * have to get the right ones again and again. */
static void
check_two_readers(void)
{
	static const struct { uint32_t gamma; int type, depth; } kinds[] = {
		{ 0, 2, 8 }, { 100000, 2, 8 }, { 100000, 2, 16 }, { 20000, 2, 8 }, { 20000, 0, 16 }, { 1000, 6, 16 }, { 30000, 0, 4 },
	};
	const int count = sizeof(kinds) / sizeof(*kinds);
	for (int i = 0; i < count * count; i++) {
		File f[2];
		Image img[2] = { 0 };
		PngReader *reader[2];
		int status[2] = { PNG_MORE, PNG_MORE };
		for (int k = 0; k < 2; k++) {
			const int j = k ? i / count : i % count;
			const File head = start(kinds[j].type, kinds[j].depth);
			f[k] = end(kinds[j].gamma ? with_gamma(head, kinds[j].gamma) : head, 0);
			reader[k] = png_reader_new();
		}
		for (size_t have = 8; status[0] == PNG_MORE || status[1] == PNG_MORE; have += 5)
			for (int k = 0; k < 2; k++) {
				if (status[k] != PNG_MORE)
					continue;
				img[k].src = f[k].data;
				img[k].len = have < f[k].size ? have : f[k].size;
				status[k] = png_reader_push(reader[k], &img[k], have >= f[k].size);
			}
		for (int k = 0; k < 2; k++) {
			Reference r = reference(f[k].data, f[k].size);
			if (status[k] || memcmp(img[k].frame, r.pixels, 4 * W * H))
				fail("two readers at the same time, %d: the picture %d is wrong", i, k);
			free(r.pixels);
			png_reader_free(reader[k]);
			release(&img[k]);
		}
	}
}

/* Long runs of zeros, with changes on either side of a group of 16.
 * Check single rows and pairs, also when the ring wraps around. */
static void
check_flat_rows(void)
{
	enum { WIDE = 65, HIGH = 17, ROW = 4 * WIDE + 1 };
	for (int filter = 1; filter <= 4; filter++) {
		uint8_t rows[HIGH][ROW] = { 0 };
		for (int y = 0; y < HIGH; y++) {
			rows[y][0] = y ? filter : 1;
			for (int c = 0; c < 4; c++) {
				const int value = 55 * c + 23;
				if (!y || filter == 1)
					rows[y][1 + c] = value;
				else if (filter == 3)
					rows[y][1 + c] = (value + 1) / 2;
			}
			if (y >= 4)
				rows[y][1 + 4 * (16 * (1 + y % 3) + y / 3 % 3 - 1) + y % 4] = 255;
		}
		File f = { 0 };
		const uint8_t head[13] = { [3] = WIDE, [7] = HIGH, [8] = 8, [9] = 6 };
		put(&f, "\211PNG\r\n\032\n", 8);
		put_chunk(&f, "IHDR", head, 13);
		uLongf size = compressBound(sizeof(rows));
		uint8_t *const data = malloc(size);
		compress(data, &size, rows[0], sizeof(rows));
		put_chunk(&f, "IDAT", data, size);
		put_chunk(&f, "IEND", NULL, 0);
		check("flat rows", &f);
		free(data);
		free(f.data);
	}
}

/* All values of a 16-bit sample, each as the upper and the lower bytes of a pixel */
static void
check_all_samples(void)
{
	enum { ROW = 1 + 4 * 256 };
	uint8_t *const rows = calloc(256, ROW);
	for (int v = 0; v < 65536; v++) {
		uint8_t *const p = rows + (v >> 8) * ROW + 1 + 4 * (v & 255);
		p[0] = v >> 8;
		p[1] = v;
		p[2] = ~v >> 8;
		p[3] = ~v;
	}
	File f = { 0 };
	put(&f, "\211PNG\r\n\032\n", 8);
	put_chunk(&f, "IHDR", "\0\0\1\0\0\0\1\0\20\4\0\0", 13);
	uLongf size = compressBound(256 * ROW);
	uint8_t *const data = malloc(size);
	compress(data, &size, rows, 256 * ROW);
	put_chunk(&f, "IDAT", data, size);
	put_chunk(&f, "IEND", NULL, 0);
	Image img = { 0 };
	if (decode(&img, &f, 0))
		fail("all samples: not accepted");
	else
		for (int v = 0; v < 65536; v++) {
			const uint8_t *const p = img.frame + 4 * v;
			/* The nearest level. No sample is in the middle between two of them. */
			const int gray = (v + 128) / 257, alpha = (65535 - v + 128) / 257;
			if (p[0] != gray || p[1] != gray || p[2] != gray || p[3] != alpha) {
				fail("sample %d: %d %d, not %d %d", v, p[0], p[3], gray, alpha);
				break;
			}
		}
	release(&img);
	free(f.data);
	free(rows);
	free(data);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 800);
	check_unusual_files();
	check_damaged_profiles();
	check_flat_rows();
	check_two_readers();
	check_all_samples();
	for (int i = 0; i < n; i++) {
		char name[100];
		File f = make(name, sizeof(name));
		check(name, &f);
		for (int k = 0; i % 3 == 0 && k < 3; k++) {
			File g = { malloc(f.size), f.size };
			memcpy(g.data, f.data, f.size);
			g.data[8 + some(f.size - 8)] ^= 1 << some(8);
			if (k == 1)
				g.size = 40 + some(f.size - 40);
			check_damaged(&g);
			free(g.data);
		}
		free(f.data);
	}
	printf("png: %ld runs, %ld accepted\n", runs, accepted);
	return finish();
}
