/* webp-reader.c and the patches for libwebp's decoder against the decoder as it
 * is: random lossless streams with every feature of the format, lossy pictures
 * with such streams for the transparency, and damaged files. vp8.c has more kinds
 * of lossy pictures. The limits for the memory are much lower here, so that
 * small pictures reach them. */
#include <webp/decode.h>
#include <webp/encode.h>
#include <webp/demux.h>
#include <math.h>
#include "check.h"

static unsigned window, added, groups_size;
#define PIXELS_KEPT window
#define PIXELS_ADDED added
#define GROUPS_SIZE ((int) groups_size)

/* The library keeps its own functions for the comparison. */
#define VP8LNew our_new
#define VP8LDelete our_delete
#define VP8LDecodeHeader our_header
#define VP8LDecodeImage our_image
#define VP8LDecodeAlphaHeader our_alpha_header
#define VP8LDecodeAlphaImageStream our_alpha_rows
#define VP8LCheckSignature our_signature
#define VP8LGetInfo our_info
#define ReadHuffmanCodesHelper our_codes
#define WebPGetDecoderVersion our_version
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-function"
#include "vp8l_dec.c"
#include "../webp-reader.c"
#pragma clang diagnostic pop
#include "vp8.h"

/* ---- What the reader needs from the other files ---- */

int
save_profile(Image *img, const uint8_t *profile, size_t size)
{
	return WebPDataCopy(&(WebPData) { profile, size }, &img->profile) ? 0 : 413;
}

/* ---- A writer that takes random decisions ---- */

static uint8_t *file;
static size_t room, bits;            /* the number of bits so far */

static void
put(uint32_t value, int count)
{
	if (bits / 8 + 8 > room)
		file = realloc(file, room = 2 * room + 64);
	uint8_t *const p = file + bits / 8;
	uint64_t next = (uint64_t) value << bits % 8;
	if (bits % 8)
		next |= *p;
	memcpy(p, &next, 8);
	bits += count;
}

typedef struct {
	int count;                   /* of the symbols with a code */
	uint16_t symbol[2328], code[2328];
	uint8_t length[2328];
} Code;

/* Codes for the symbols, which are in order, if the lengths are complete */
static void
number(Code *c)
{
	int next = 0;
	for (int length = 1; length <= 15; length++, next <<= 1)
		for (int i = 0; i < c->count; i++)
			if (c->length[i] == length) {
				int code = next++, turned = 0;
				for (int k = 0; k < length; k++, code >>= 1)
					turned = turned << 1 | (code & 1);
				c->code[i] = turned;
			}
}

static void
put_symbol(const Code *c, int i)
{
	if (c->count > 1)
		put(c->code[i], c->length[i]);
}

/* Some of the symbols of an alphabet, always one below 256 */
static void
choose(Code *c, int alphabet, int most)
{
	const int count = 1 + some(smaller(most, alphabet));
	uint8_t used[2328] = { 0 };
	used[some(smaller(alphabet, 256))] = 1;
	for (int i = 1; i < count; i++)
		used[some(alphabet)] = 1;
	c->count = 0;
	for (int s = 0; s < alphabet; s++)
		if (used[s])
			c->symbol[c->count++] = s;
	/* Split a leaf of the tree until there are enough. */
	uint8_t length[2328] = { 1, 1 };
	for (int n = 2; n < c->count;) {
		const int i = some(3) ? n - 1 : (int) some(n);
		if (length[i] == 15)
			continue;
		length[n++] = ++length[i];
	}
	for (int i = c->count - 1; i >= 0; i--) {
		const int k = some(i + 1);
		c->length[i] = length[k];
		length[k] = length[i];
	}
	number(c);
}

static void
put_code(const Code *c, int alphabet)
{
	if (c->count <= 2 && c->symbol[c->count - 1] < 256 && some(4)) {
		const int wide = c->symbol[0] > 1 || some(2);
		put(1 | (c->count - 1) << 1 | wide << 2, 3);
		put(c->symbol[0], wide ? 8 : 1);
		if (c->count == 2)
			put(c->symbol[1], 8);
		return;
	}
	/* The lengths have codes with four bits, or five for the last six: these
	 * are 13 to 15, repetition, and two kinds of zeros. */
	Code lengths = { .count = 19 };
	for (int i = 0; i < 19; i++) {
		lengths.symbol[i] = i;
		lengths.length[i] = i < 13 ? 4 : 5;
	}
	number(&lengths);
	put(15 << 1, 5);
	for (int i = 0; i < 19; i++)
		put(lengths.length[kCodeLengthCodeOrder[i]], 3);
	put(0, 1);
	for (int s = 0, i = 0, last = 8; s < alphabet;) {
		const int next = i < c->count ? c->symbol[i] : alphabet;
		if (s < next) {
			const int zeros = smaller(next - s, 138);
			if (zeros >= 11) {
				put_symbol(&lengths, 18);
				put(zeros - 11, 7);
				s += zeros;
			}
			else if (zeros >= 3) {
				put_symbol(&lengths, 17);
				put(zeros - 3, 3);
				s += zeros;
			}
			else {
				put_symbol(&lengths, 0);
				s++;
			}
			continue;
		}
		int run = 0;
		while (run < 6 && i + run < c->count && c->symbol[i + run] == s + run && c->length[i + run] == last)
			run++;
		if (run >= 3) {
			put_symbol(&lengths, 16);
			put(run - 3, 2);
			s += run;
			i += run;
		}
		else {
			put_symbol(&lengths, last = c->length[i++]);
			s++;
		}
	}
}

/* Random extra bits for the prefix of a length or distance */
static int
extra(int prefix, uint32_t *value, int *count)
{
	*count = prefix < 4 ? 0 : (prefix - 2) >> 1;
	*value = some(1 << *count);
	return prefix < 4 ? prefix + 1 : ((2 + (prefix & 1)) << *count) + *value + 1;
}

typedef struct {
	Code code[5];
} Group;

static long copies, far_copies, many_groups;

/* A picture with random symbols. Only green counts if plain is set. */
static void
put_picture(int w, int h, int top, int plain, int most_groups)
{
	const int cache = !plain && some(3) == 0 ? 1 + some(11) : 0;
	put(!!cache, 1);
	if (cache)
		put(cache, 4);
	int groups = 1, shift = 0, across = 0;
	uint16_t *index = NULL;
	if (top) {
		const int meta = most_groups > 1;
		put(meta, 1);
		if (meta) {
			shift = 2 + some(5);
			across = VP8LSubSampleSize(w, shift);
			const int n = across * VP8LSubSampleSize(h, shift);
			index = malloc(n * sizeof(*index));
			put(shift - 2, 3);
			/* One group with all 256 symbols for red and green */
			put(0, 1);
			for (int i = 0; i < 5; i++) {
				if (i == 0 || i == 1) {
					/* All of the first 256 lengths are 8, the others 0. */
					put(12 << 1, 5);
					for (int k = 0; k < 16; k++)
						put(kCodeLengthCodeOrder[k] == 8 || kCodeLengthCodeOrder[k] == 0, 3);
					put(0, 1);
					for (int s = 0; s < (i ? 256 : 280); s++)
						put(s < 256, 1);
				}
				else
					put(1, 4);
			}
			for (int i = 0; i < n; i++) {
				index[i] = some(3) ? some(most_groups) : i % most_groups;
				if (index[i] >= groups)
					groups = index[i] + 1;
				const int turn[2] = { index[i] & 255, index[i] >> 8 };
				for (int k = 0; k < 2; k++)
					for (int b = 7; b >= 0; b--)
						put(turn[k] >> b & 1, 1);
			}
		}
	}
	many_groups += groups > NumSlots(cache);
	Group *const g = malloc(groups * sizeof(*g));
	const int alphabet[5] = { 280 + (cache ? 1 << cache : 0), 256, 256, 256, 40 };
	const int most = 1 + some(some(4) ? 12 : 400);
	for (int i = 0; i < groups; i++)
		for (int k = 0; k < 5; k++) {
			choose(&g[i].code[k], alphabet[k], plain && k >= 1 && k <= 3 ? 1 : most);
			put_code(&g[i].code[k], alphabet[k]);
		}
	const int n = w * h;
	for (int pos = 0; pos < n;) {
		const Group *const t = &g[index ? index[(pos / w >> shift) * across + (pos % w >> shift)] : 0];
		const Code *const green = &t->code[0], *const far = &t->code[4];
		int i = some(green->count), length = 0;
		if (green->symbol[i] >= 256 && green->symbol[i] < 280) {
			uint32_t value, further;
			int count, more;
			length = extra(green->symbol[i] - 256, &value, &count);
			const int d = some(far->count);
			const int distance = PlaneCodeToDistance(w, extra(far->symbol[d], &further, &more));
			if (length <= n - pos && distance <= pos && distance <= (int) window) {
				put_symbol(green, i);
				put(value, count);
				put_symbol(far, d);
				put(further, more);
				pos += length;
				copies++;
				far_copies += distance > (int) window / 2;
				continue;
			}
			/* There is always a color. */
			i = 0;
		}
		put_symbol(green, i);
		if (green->symbol[i] < 256)
			for (int k = 1; k < 4; k++)
				put_symbol(&t->code[k], some(t->code[k].count));
		pos++;
	}
	free(g);
	free(index);
}

static void
put_stream(int w, int h, int plain, int most_groups)
{
	int left = 15;
	for (int transforms = plain ? 1 : some(5); transforms--;) {
		const int kind = plain ? 3 : some(4);
		if (!(left >> kind & 1))
			continue;
		left ^= 1 << kind;
		put(1 | kind << 1, 3);
		if (kind < 2) {
			const int shift = 2 + some(8);
			put(shift - 2, 3);
			put_picture(VP8LSubSampleSize(w, shift), VP8LSubSampleSize(h, shift), 0, 0, 1);
		}
		else if (kind == 3) {
			const int colors = 1 + some(some(2) ? 256 : 17);
			put(colors - 1, 8);
			put_picture(colors, 1, 0, 0, 1);
			w = VP8LSubSampleSize(w, colors > 16 ? 0 : colors > 4 ? 1 : colors > 2 ? 2 : 3);
		}
	}
	put(0, 1);
	put_picture(w, h, 1, plain, most_groups);
	bits = (bits + 7) / 8 * 8;
}

/* ---- Files ---- */

static void
put_chunk(uint8_t **to, const char *name, const uint8_t *data, size_t size)
{
	memcpy(*to, name, 4);
	memcpy(*to + 4, &(uint32_t) { size }, 4);
	memcpy(*to + 8, data, size);
	(*to)[8 + size] = 0;
	*to += 8 + size + (size & 1);
}

typedef struct {
	uint8_t *data;
	size_t size;
} File;

static File
finish_file(uint8_t *data, const uint8_t *end)
{
	memcpy(data, "RIFF", 4);
	memcpy(data + 4, &(uint32_t) { end - data - 8 }, 4);
	memcpy(data + 8, "WEBP", 4);
	return (File) { data, end - data };
}

static File
lossless(int w, int h, int most_groups)
{
	bits = 0;
	put(0x2f, 8);
	put(w - 1, 14);
	put(h - 1, 14);
	put(some(2), 4);
	put_stream(w, h, 0, most_groups);
	uint8_t *const data = malloc(bits / 8 + 32), *to = data + 12;
	put_chunk(&to, "VP8L", file, bits / 8);
	return finish_file(data, to);
}

static long plain_alpha, small_alpha;

static File
lossy(int w, int h, int most_groups)
{
	uint8_t *const pixels = malloc((size_t) 3 * w * h), *part = NULL;
	const int noise = 1 + some(256), slope = some(6);
	for (int i = 0; i < w * h * 3; i++)
		pixels[i] = i / 3 % w * slope + some(noise);
	WebPConfig config;
	WebPPicture picture;
	WebPMemoryWriter writer;
	WebPMemoryWriterInit(&writer);
	if (!WebPConfigInit(&config) || !WebPPictureInit(&picture))
		abort();
	config.method = some(3);
	config.quality = some(101);
	config.filter_type = some(2);
	config.filter_strength = some(3) ? some(101) : 0;
	config.filter_sharpness = some(8);
	config.partitions = some(4);
	picture.width = w;
	picture.height = h;
	picture.writer = WebPMemoryWrite;
	picture.custom_ptr = &writer;
	if (!WebPPictureImportRGB(&picture, pixels, 3 * w) || !WebPEncode(&config, &picture))
		abort();
	WebPPictureFree(&picture);
	free(pixels);
	part = writer.mem;
	if (some(4) == 0)
		return (File) { part, writer.size };
	bits = 0;
	const int raw = some(4) == 0, plain = some(2);
	put(!raw | some(4) << 2 | some(2) << 4, 8);
	if (raw)
		for (int i = 0; i < w * h; i++)
			put(some(256), 8);
	else
		put_stream(w, h, plain, most_groups);
	plain_alpha += raw;
	small_alpha += !raw && plain;
	uint8_t *const data = malloc(bits / 8 + writer.size + 64), *to = data + 12;
	uint8_t head[10] = { 16 };
	head[4] = w - 1;
	head[5] = (w - 1) >> 8;
	head[7] = h - 1;
	head[8] = (h - 1) >> 8;
	put_chunk(&to, "VP8X", head, 10);
	put_chunk(&to, "ALPH", file, bits / 8);
	memcpy(to, part + 12, writer.size - 12);
	to += writer.size - 12;
	free(part);
	return finish_file(data, to);
}

/* ---- The comparison ---- */

typedef struct {
	uint8_t *pixels;
	int w, h, y;
} Taken;

static void
take(void *to, const uint8_t *rows, int stride, int count)
{
	Taken *const t = to;
	if (count < 1 || count > MOST_ROWS || t->y + count > t->h) {
		fail("%d rows after %d of %d", count, t->y, t->h);
		return;
	}
	for (int i = 0; i < count; i++, t->y++)
		memcpy(t->pixels + (size_t) 4 * t->w * t->y, rows + (size_t) i * stride, 4 * t->w);
}

static long accepted, refused, unclear;
static double farthest;

/* A color at pixel (x, y), with 9, 3, 3 and 1 / 16 of the next samples */
static double
color_at(const uint8_t *plane, int stride, int w, int h, int x, int y)
{
	const int cw = (w + 1) / 2, ch = (h + 1) / 2, column = x / 2, row = y / 2;
	const int column2 = nearest(x & 1 ? column + 1 : column - 1, 0, cw - 1), row2 = nearest(y & 1 ? row + 1 : row - 1, 0, ch - 1);
	const uint8_t *const near = plane + row * stride, *const far = plane + row2 * stride;
	return (9 * near[column] + 3 * near[column2] + 3 * far[column] + far[column2]) / 16.;
}

/* The library rounds the colors twice, and has less exact factors. So the pixels of
 * lossy pictures are compared with fractions. They may only be rounded at the end,
 * where a level can be off by a few hundredths. Returns the first other pixel. */
static size_t
other_color(File f, const uint8_t *expected, const uint8_t *found)
{
	int w, h, stride, color_stride;
	uint8_t *u, *v, *const light = WebPDecodeYUV(f.data, f.size, &w, &h, &u, &v, &stride, &color_stride);
	size_t i = 0;
	for (; light && i < (size_t) w * h; i++) {
		const int x = i % w, y = i / w;
		const double gray = (light[y * stride + x] - 16) * 255. / 219;
		const double blue = (color_at(u, color_stride, w, h, x, y) - 128) * 255 / 224, red = (color_at(v, color_stride, w, h, x, y) - 128) * 255 / 224;
		const double bgr[3] = { gray + 1.772 * blue, gray - 0.114 * 1.772 / 0.587 * blue - 0.299 * 1.402 / 0.587 * red, gray + 1.402 * red };
		double most = 0;
		for (int k = 0; k < 3; k++) {
			const double exact = bgr[k] < 0 ? 0 : bgr[k] > 255 ? 255 : bgr[k], off = fabs(found[4 * i + k] - exact);
			most = off > most ? off : most;
		}
		farthest = most > farthest ? most : farthest;
		if (most > 0.55 || expected[4 * i + 3] != found[4 * i + 3])
			break;
	}
	WebPFree(light);
	return i;
}

/* libwebp goes on behind the end of a chunk if its data aren't complete. It also refuses
 * reserved bits in the header of the transparency, which readers must ignore (RFC 9649,
 * 2.7.1.2). So it gets a copy that ends with the picture and doesn't have these bits. */
static File
for_library(File f, const WebpPicture *p)
{
	const size_t size = p->data.at + p->data.size;
	const File copy = { malloc(size), size };
	memcpy(copy.data, f.data, size);
	memcpy(copy.data + 4, &(uint32_t) { size - 8 }, 4);
	if (p->alpha.size)
		copy.data[p->alpha.at] &= 0x1f;
	return copy;
}

/* Does a chunk go on behind the end? We refuse such a file, but libwebp doesn't look at what
 * is behind the picture. */
static int
incomplete(File f)
{
	uint32_t size;
	for (size_t at = 12; at + 8 <= f.size; at += 8 + size + (size & 1)) {
		memcpy(&size, f.data + at + 4, sizeof(size));
		if (size > f.size - at - 8)
			return 1;
	}
	return 0;
}

static void
check(File f, const char *name, int whole)
{
	int w, h;
	if (WebPGetInfo(f.data, f.size, &w, &h) && w <= 2048 && h <= 2048) {
		const size_t size = (size_t) 4 * w * h;
		uint8_t *const expected = malloc(size);
		Taken t = { malloc(size), w, h, 0 };
		WebpFile about;
		const int found = !webp_file(&about, f.data, f.size), status = found ? webp_read(f.data, &about.still, take, &t) : 422;
		const File known = found ? for_library(f, &about.still) : f;
		const int good = !!WebPDecodeBGRAInto(known.data, known.size, expected, size, 4 * w);
		if (found ? !about.still.lossless && !is_clear(f.data + about.still.data.at, about.still.data.size) : good && incomplete(f))
			unclear++;
		else if (status != (good ? 0 : 422))
			fail("%s, %d x %d: status %d, but libwebp %s it", name, w, h, status, good ? "reads" : "refuses");
		else if (good) {
			size_t at = 0;
			if (!about.still.lossless)
				at = other_color(known, expected, t.pixels);
			else
				while (at < size / 4 && !memcmp(expected + 4 * at, t.pixels + 4 * at, 4))
					at++;
			if (t.y != h || at < size / 4)
				fail("%s, %d x %d: other pixels from %d, %d on", name, w, h, (int) (at % w), (int) (at / w));
		}
		if (whole && !good)
			fail("%s, %d x %d: refused", name, w, h);
		accepted += good;
		refused += !good;
		if (found)
			free(known.data);
		free(expected);
		free(t.pixels);
	}
	else if (whole)
		fail("%s: no size", name);
}

/* ---- Planes ---- */

static long planes_read;

/* Reduce a plane that the library has decoded. */
static uint8_t *
reduce(const uint8_t *in, int stride, int color, const WebpPicture *p, int w, int h, int orientation, uint8_t *out, int out_stride)
{
	const int per = 1 + color, from_w = (p->w + color) / per, from_h = (p->h + color) / per, room = from_w + 15;
	uint8_t *const rows = calloc(from_h + 1, room);
	for (int y = 0; y < from_h; y++)
		memcpy(rows + (size_t) y * room, in + (size_t) y * stride, from_w);
	Plane *const plane = plane_new((Side) { p->w, w, 1, per, from_w }, (Side) { p->h, h, 1, per, from_h }, orientation, color, JPEG_RANGE, out, out_stride);
	plane_rows(plane, rows, room, 0, from_h);
	plane_free(plane);
	free(rows);
	return out + (size_t) out_stride * vp8_rows(orientation >= 5 ? w : h) / per;
}

/* Reduce a lossy picture without transparency to a random size, and compare it
 * with the planes from the library. */
static void
check_planes(File f)
{
	WebpFile about;
	const WebpPicture *const p = &about.still;
	if (webp_file(&about, f.data, f.size) || about.frames || p->lossless || p->translucent || p->w > 2048 || p->h > 2048 ||
		!is_clear(f.data + p->data.at, p->data.size))
		return;
	const int same = some(3) == 0, orientation = some(2) ? 1 : 1 + some(8), w = same ? p->w : 1 + (int) some(p->w), h = same ? p->h : 1 + (int) some(p->h);
	const int stride = vp8_stride(orientation >= 5 ? h : w);
	const size_t size = (size_t) stride * vp8_rows(orientation >= 5 ? w : h) / 2 * 3;
	uint8_t *const planes = malloc(size), *const expected = malloc(size);
	const int status = webp_read_planes(f.data, p, w, h, orientation, planes);
	int found_w, found_h, y_stride, color_stride;
	const File known = for_library(f, p);
	uint8_t *u, *v, *const y = WebPDecodeYUV(known.data, known.size, &found_w, &found_h, &u, &v, &y_stride, &color_stride);
	if (status != (y ? 0 : 422))
		fail("%d x %d: status %d for planes, but libwebp %s them", p->w, p->h, status, y ? "reads" : "refuses");
	else if (y) {
		uint8_t *to = reduce(y, y_stride, 0, p, w, h, orientation, expected, stride);
		to = reduce(u, color_stride, 1, p, w, h, orientation, to, stride / 2);
		reduce(v, color_stride, 1, p, w, h, orientation, to, stride / 2);
		if (memcmp(planes, expected, size))
			fail("%d x %d to %d x %d, orientation %d: other planes", p->w, p->h, w, h, orientation);
		planes_read++;
	}
	WebPFree(y);
	free(known.data);
	free(planes);
	free(expected);
}

/* ---- Animations ---- */

static long movies, blended;

/* A pixel in front of another one, with fractions until the end */
static uint32_t
mix(uint32_t top, uint32_t below)
{
	const double front = (top >> 24) / 255., behind = (below >> 24) / 255. * (1 - front), all = front + behind;
	if (!(top >> 24))
		return below;
	/* Halves become larger. All other fractions are further from the middle. */
	const double half = 0.5 + 1e-7;
	uint32_t pixel = (uint32_t) (255 * all + half) << 24;
	for (int i = 0; i < 24; i += 8)
		pixel |= (uint32_t) (((top >> i & 255) * front + (below >> i & 255) * behind) / all + half) << i;
	return pixel;
}

static void
check_over(void)
{
	for (uint32_t front = 0; front < 256; front++)
		for (uint32_t behind = 0; behind < 256; behind++)
			for (int i = 0; i < 40; i++) {
				const uint32_t top = front << 24 | some(1 << 24), below = behind << 24 | some(1 << 24);
				if (over(top, below) != mix(top, below))
					fail("%08x over %08x is %08x instead of %08x", top, below, over(top, below), mix(top, below));
				const uint32_t same = behind << 24 | (top & 0xffffff);
				if ((over(top, same) ^ top) & 0xffffff && front | behind)
					fail("%08x changes its color in front of itself", top);
			}
}

typedef struct {
	int x, y, w, h, gone, alone;
	int alpha; /* Does its header say that it has alpha? */
	int lossy;
	uint32_t *pixels;
} Frame;

/* The pixels of a file. The library has other colors for lossy pictures. So these
 * are our own, which check() compares with the exact ones. */
static uint32_t *
pixels_of(File f, int rgba, int *lossy)
{
	WebpFile about;
	if (webp_file(&about, f.data, f.size))
		abort();
	const int w = about.still.w, h = about.still.h;
	int ignored;
	*lossy = !about.still.lossless;
	if (!*lossy)
		return (uint32_t *) (rgba ? WebPDecodeRGBA : WebPDecodeBGRA)(f.data, f.size, &ignored, &ignored);
	check(f, "a frame", 1);
	uint32_t *const pixels = WebPMalloc((size_t) 4 * w * h);
	Taken t = { (uint8_t *) pixels, w, h, 0 };
	webp_read(f.data, &about.still, take, &t);
	for (int i = 0; rgba && i < w * h; i++)
		pixels[i] = (pixels[i] & 0xff00ff00) | (pixels[i] >> 16 & 255) | (pixels[i] & 255) << 16;
	return pixels;
}

/* Nobody sees the color of a transparent pixel. */
static int
alike(uint32_t p, uint32_t q)
{
	return p == q || !((p | q) >> 24);
}

/* The canvas after the next frame. Some pixels may be different in the player of
 * libwebp: it rounds mixed colors and those of lossy pictures in another way, and
 * believes a header that says there is no alpha, although this is only a hint. */
static void
show(uint32_t *canvas, uint8_t *other, int w, const Frame *last, const Frame *f)
{
	for (int i = 0; last && last->gone && i < last->w * last->h; i++) {
		const int at = (last->y + i / last->w) * w + last->x + i % last->w;
		canvas[at] = other[at] = 0;
	}
	for (int i = 0; i < f->w * f->h; i++) {
		const int at = (f->y + i / f->w) * w + f->x + i % f->w;
		const uint32_t p = f->pixels[i], below = canvas[at];
		canvas[at] = f->alone ? p : mix(p, below);
		if (f->alone || p >> 24 == 255)
			other[at] = f->lossy;
		else if (p >> 24 || !f->alpha)
			other[at] = 1;
	}
}

/* A file with frames anywhere on the canvas */
static void
check_movie(int w, int h, int count)
{
	uint8_t *data = malloc(256), *to;
	const int profile = some(2) ? 1 + some(40) : 0, orientation = some(2) ? 1 + some(8) : 0;
	uint8_t head[10] = { 18 | !!profile << 5 | !!orientation << 3 }, loops[6] = { some(256), some(256), some(256), some(256), some(4), 0 };
	uint8_t colors[40], about[26] = { 'I', 'I', '*', 0, 8, 0, 0, 0, 1, 0, 0x12, 1, 3, 0, 1, 0, 0, 0, orientation };
	for (int i = 0; i < profile; i++)
		colors[i] = some(256);
	head[4] = w - 1;
	head[5] = (w - 1) >> 8;
	head[7] = h - 1;
	head[8] = (h - 1) >> 8;
	to = data + 12;
	put_chunk(&to, "VP8X", head, 10);
	if (profile)
		put_chunk(&to, "ICCP", colors, profile);
	put_chunk(&to, "ANIM", loops, 6);
	size_t size = to - data;
	const int rgba = some(2);
	Frame frames[8];
	for (int i = 0; i < count; i++) {
		const int all = some(3) == 0;
		const int x = all ? 0 : some(w) / 2 * 2, y = all ? 0 : some(h) / 2 * 2;
		const int fw = all ? w : 1 + (int) some(w - x), fh = all ? h : 1 + (int) some(h - y);
		File f = some(2) ? lossless(fw, fh, 1 + some(4)) : lossy(fw, fh, 1);
		/* Without the header, and without the extended one */
		size_t from = 12;
		if (!memcmp(f.data + 12, "VP8X", 4))
			from += 18;
		const size_t part = f.size - from;
		data = realloc(data, size + 24 + part);
		to = data + size;
		memcpy(to, "ANMF", 4);
		memcpy(to + 4, &(uint32_t) { 16 + part }, 4);
		const int numbers[5] = { x / 2, y / 2, fw - 1, fh - 1, some(1000) };
		for (int k = 0; k < 5; k++)
			for (int b = 0; b < 3; b++)
				to[8 + 3 * k + b] = numbers[k] >> 8 * b;
		to[23] = some(4);
		blended += !(to[23] & 2);
		memcpy(to + 24, f.data + from, part);
		int is_lossy;
		uint32_t *const pixels = pixels_of(f, rgba, &is_lossy);
		WebPBitstreamFeatures about;
		if (WebPGetFeatures(f.data, f.size, &about) != VP8_STATUS_OK)
			abort();
		frames[i] = (Frame) { x, y, fw, fh, to[23] & 1, to[23] >> 1 & 1, about.has_alpha, is_lossy, pixels };
		size += 24 + part;
		free(f.data);
	}
	if (orientation) {
		data = realloc(data, size + 64);
		to = data + size;
		put_chunk(&to, "EXIF", about, sizeof(about));
		size = to - data;
	}
	const File file = finish_file(data, data + size);
	WebPAnimDecoderOptions options;
	if (!WebPAnimDecoderOptionsInit(&options))
		abort();
	options.color_mode = rgba ? MODE_RGBA : MODE_BGRA;
	WebPAnimDecoder *const d = WebPAnimDecoderNew(&(WebPData) { file.data, file.size }, &options);
	WebPAnimInfo info;
	Animation a;
	const int status = webp_open(&a, file.data, file.size, rgba);
	if (!d || status || !WebPAnimDecoderGetInfo(d, &info)) {
		fail("animation, %d x %d: status %d", w, h, status);
		return;
	}
	if (a.w != w || a.h != h || a.frames != count || a.plays != info.loop_count || a.background != info.bgcolor ||
		a.orientation != (orientation ? orientation : 1) || (int) a.profile.size != profile ||
		(profile && memcmp(a.profile.bytes, colors, profile)))
		fail("animation, %d x %d: other properties", w, h);
	uint32_t *const canvas = calloc((size_t) w * h, 4);
	uint8_t *const other = calloc(w, h);
	for (int i = 0, end, time = 0; i <= count; i++) {
		uint8_t *expected;
		int duration;
		const int good = WebPAnimDecoderGetNext(d, &expected, &end), got = webp_next(&a, &duration);
		if (good != !got || good != (i < count)) {
			fail("animation, %d x %d: status %d for frame %d of %d", w, h, got, i, count);
			break;
		}
		if (!good)
			break;
		time += duration;
		if (time != end)
			fail("animation, %d x %d: frame %d ends at %d instead of %d", w, h, i, time, end);
		show(canvas, other, w, i ? &frames[i - 1] : NULL, &frames[i]);
		int others = 0, first = 0;
		for (int k = 0; k < w * h; k++) {
			const uint32_t pixel = a.canvas[k], player = ((uint32_t *) expected)[k];
			if (!alike(pixel, canvas[k]) || (!other[k] && !alike(pixel, player)))
				first = others++ ? first : k;
		}
		if (others) {
			fail("animation, %d x %d: %d other pixels in frame %d, first at %d, %d: %08x instead of %08x (libwebp: %08x)",
				w, h, others, i, first % w, first / w, a.canvas[first], canvas[first], ((uint32_t *) expected)[first]);
			break;
		}
	}
	for (int i = 0; i < count; i++)
		WebPFree(frames[i].pixels);
	free(canvas);
	free(other);
	movies++;
	webp_close(&a);
	WebPAnimDecoderDelete(d);
	free(data);
}

static File (*const make[])(int, int, int) = { lossless, lossy };
static const char *const names[] = { "lossless", "lossy" };

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 150);
	/* The real limits, with a picture that is larger than the window */
	window = 1 << 20;
	added = window + 4096;
	groups_size = 4 << 20;
	check_over();
	use_exact_transforms();
	File big = lossless(2048, 1100 + some(300), 400 + some(200));
	check(big, "large", 1);
	free(big.data);
	for (int i = 0; i < count; i++) {
		const int kind = some(2), large = some(4) == 0;
		const int w = 1 + some(large ? 500 : 60), h = 1 + some(large ? 300 : 60);
		/* A place for a group has up to 21 KB. */
		window = 4096 + w + some(3) * some(3000);
		added = 4096 + w + some(3) * some(3000);
		groups_size = 22000 * (1 + some(6));
		const int groups = 1 + some(some(4) ? 12 : 100);
		File f = make[kind](w, h, groups);
		check(f, names[kind], 1);
		check_planes(f);
		/* With the real limits, as distances can be larger now */
		window = 1 << 20;
		added = window + 4096;
		uint32_t length;
		memcpy(&length, f.data + 4, sizeof(length));
		for (int k = 0; k < 3; k++) {
			for (int n = 1 + some(3); n--;)
				f.data[some(f.size)] ^= 1 << some(8);
			/* This one stays, because we don't refuse files that are shorter. */
			memcpy(f.data + 4, &length, sizeof(length));
			if (k == 2)
				f.size = some(f.size + 1);
			check(f, names[kind], 0);
			check_planes(f);
		}
		free(f.data);
		if (i % 2 == 0)
			check_movie(1 + some(80), 1 + some(80), 1 + some(7));
	}
	printf("animations: %ld, with %ld frames to blend\n", movies, blended);
	printf("webp: %ld files read, %ld refused, %ld unclear, %ld copies (%ld far), %ld files with too many groups\n",
		accepted, refused, unclear, copies, far_copies, many_groups);
	printf("colors: at most %.3f from the exact ones\n", farthest);
	printf("transparency: %ld not compressed, %ld with one byte per pixel\n", plain_alpha, small_alpha);
	printf("planes: %ld pictures reduced\n", planes_read);
	free(file);
	return finish();
}
