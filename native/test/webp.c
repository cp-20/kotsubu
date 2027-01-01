/* webp-reader.c and webp-animation.c against the decoder of libwebp: random lossless streams with every
 * feature of the format, lossy pictures with such streams for the transparency, and
 * damaged files. vp8.c has more kinds of lossy pictures, and vp8l-reader.c more kinds
 * of lossless ones. */
#include <webp/decode.h>
#include <webp/encode.h>
#include <webp/demux.h>
#include <math.h>
#include "vp8l-stream.h"
#include "../webp-reader.c"
#include "../webp-animation.c"
#include "vp8.h"
#include "alpha.h"

/* ---- What the reader needs from the other files ---- */

int
save_profile(Image *img, const uint8_t *profile, size_t size)
{
	img->profile = (Profile) { memcpy(malloc(size), profile, size), size };
	return 0;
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
	put_stream(w, h, &(Habits) { .groups = most_groups, .reach = 40 });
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
		put_stream(w, h, &(Habits) { .plain = plain, .groups = most_groups, .reach = 40 });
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
	int w, h, y, cut;
} Taken;

static void
take(Taken *t, const uint8_t *rows, int stride, int count)
{
	if (count < 1 || count > WEBP_MOST_ROWS || t->y + count > t->h) {
		fail("%d rows after %d of %d", count, t->y, t->h);
		return;
	}
	for (int i = 0; i < count; i++, t->y++)
		memcpy(t->pixels + (size_t) 4 * t->w * t->y, rows + (size_t) i * stride, 4 * t->w);
}

static int
read_all(File f, const WebpPicture *p, Taken *t)
{
	WebpReader r;
	uint32_t again = most_again(1 << 28, 1);
	int count, status = webp_start(&r, f.data, f.size, p, &again);
	if (status)
		return status;
	while (!status && r.y < r.h) {
		const uint8_t *const rows = webp_rows(&r, &count);
		if (rows)
			take(t, rows, r.step, count);
		else
			status = 422;
	}
	if (HAS_ALPHA(&r))
		t->cut = cut_alpha(r.alpha);
	webp_finish(&r);
	return status;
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
other_color(File f, const uint8_t *expected, const uint8_t *found, int alpha)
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
		if (most > 0.55 || (alpha && expected[4 * i + 3] != found[4 * i + 3]))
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
		Taken t = { malloc(size), w, h, 0, 0 };
		WebpFile about;
		const int found = !webp_file(&about, f.data, f.size), status = found ? read_all(f, &about.still, &t) : 422;
		const File known = found ? for_library(f, &about.still) : f;
		const int good = !!WebPDecodeBGRAInto(known.data, known.size, expected, size, 4 * w);
		/* If the transparency of a damaged file ends too early, any result is right. */
		const int short_alpha = found && !status && !good && t.cut && !whole;
		if (short_alpha || (found ? !about.still.lossless && !is_clear(f.data + about.still.data.at, about.still.data.size) : good && incomplete(f)))
			unclear++;
		else if (status != (good ? 0 : 422))
			fail("%s, %d x %d: status %d, but libwebp %s it", name, w, h, status, good ? "reads" : "refuses");
		else if (good) {
			size_t at = 0;
			if (!about.still.lossless)
				at = other_color(known, expected, t.pixels, whole || !t.cut);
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

static long planes_read, planes_plain;

/* Reduce a plane that the library has decoded. */
static uint8_t *
reduce(const uint8_t *in, int stride, int color, const WebpPicture *p, int w, int h, int orientation, enum PlanesFor use, int lobes, uint8_t *out, int out_stride)
{
	const int per = 1 + color, from_w = (p->w + color) / per, from_h = (p->h + color) / per, room = from_w + 15;
	uint8_t *const rows = calloc(from_h + 1, room);
	for (int y = 0; y < from_h; y++)
		memcpy(rows + (size_t) y * room, in + (size_t) y * stride, from_w);
	Plane *const plane = plane_new((Side) { p->w, w, 1, per, from_w }, (Side) { p->h, h, 1, per, from_h }, orientation, color && use == FOR_WEBP,
		use != FOR_JPEG ? JPEG_RANGE : color ? FROM_COLORS : FROM_BRIGHTNESS, lobes, NULL, out, out_stride);
	plane_rows(plane, rows, room, 0, from_h);
	plane_free(plane);
	free(rows);
	return out + (size_t) out_stride * vp8_rows(orientation >= 5 ? w : h) / (use == FOR_WEBP ? per : 1);
}

/* How many of the levels for smoothing are weaker than this. The file is right. */
static int
weaker_levels(const uint8_t *data, const WebpPicture *p, int level)
{
	Vp8Reader d;
	int n = 0;
	if (vp8_open(&d, data + p->data.at, p->data.size, p->w, p->h, 16))
		return 0;
	for (int i = 0; i < 8; i++)
		n += d.smoothing[i / 2][i % 2].level < level;
	vp8_close(&d);
	return n;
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
	/* Many get so small that the edges of blocks can stay. */
	const int same = some(3) == 0, small = some(2), orientation = some(2) ? 1 : 1 + some(8), lobes = 2 + some(2);
	const int w = same ? p->w : 1 + (int) some(small ? (2 * p->w + 4) / 5 : p->w), h = same ? p->h : 1 + (int) some(small ? (2 * p->h + 4) / 5 : p->h);
	const enum PlanesFor use = some(3);
	const int stride = vp8_stride(orientation >= 5 ? h : w), whole = use != FOR_WEBP, color_out = whole ? stride : stride / 2;
	const size_t size = (size_t) stride * vp8_rows(orientation >= 5 ? w : h) / 2 * (whole ? 6 : 3);
	uint8_t *const planes = malloc(size), *const expected = malloc(size);
	const int status = webp_read_planes(f.data, p, &(Reduced) { { 0, 0, p->w, p->h }, w, h }, orientation, use, lobes, planes);
	/* Both readers get just the VP8 chunk. The library may refuse the chunks before it. */
	WebPDecoderConfig c;
	if (!WebPInitDecoderConfig(&c))
		abort();
	c.output.colorspace = MODE_YUV;
	/* A picture that becomes much smaller keeps the edges of blocks, except for those with high levels.
	 * The library can only leave out all of them. */
	const int weak = 5 * w <= 2 * p->w && 5 * h <= 2 * p->h ? weaker_levels(f.data, p, 30) : 0, mixed = weak % 8 != 0;
	c.options.bypass_filtering = weak == 8;
	const int y = WebPDecode(f.data + p->data.at, p->data.size, &c) == VP8_STATUS_OK, found_w = c.output.width, found_h = c.output.height;
	const WebPYUVABuffer *const in = &c.output.u.YUVA;
	if (status != (y ? 0 : 422))
		fail("%d x %d: status %d for planes, but libwebp %s them", p->w, p->h, status, y ? "reads" : "refuses");
	else if (y && (found_w != p->w || found_h != p->h))
		fail("%d x %d: libwebp finds %d x %d", p->w, p->h, found_w, found_h);
	else if (y) {
		uint8_t *to = reduce(in->y, in->y_stride, 0, p, w, h, orientation, use, lobes, expected, stride);
		to = reduce(in->u, in->u_stride, 1, p, w, h, orientation, use, lobes, to, color_out);
		reduce(in->v, in->v_stride, 1, p, w, h, orientation, use, lobes, to, color_out);
		if (!mixed && memcmp(planes, expected, size))
			fail("%d x %d to %d x %d, orientation %d: other planes", p->w, p->h, w, h, orientation);
		planes_read += !mixed;
		planes_plain += weak == 8;
	}
	WebPFreeDecBuffer(&c.output);
	free(planes);
	free(expected);
}

/* Pixels from planes that have a color for each of them, compared with the exact ones */
static void
check_colored(void)
{
	const int w = 1 + some(70), h = 1 + some(5), stride = ((w + 15) & ~15) + 16 * some(2);
	const size_t size = (size_t) stride * (h + some(3)), count = (size_t) w * h;
	uint8_t *const planes = malloc(3 * size), *const out = malloc(4 * count);
	for (size_t i = 0; i < 3 * size; i++)
		planes[i] = some(256);
	vp8_colored_pixels(planes, size, stride, w, h, out);
	for (size_t i = 0; i < count; i++) {
		const size_t at = i / w * stride + i % w;
		const double y = (planes[at] - 16) * 255 / 219., u = (planes[size + at] - 128) * 255 / 224., v = (planes[2 * size + at] - 128) * 255 / 224.;
		const double red = y + 1.402 * v, blue = y + 1.772 * u, all[4] = { blue, (y - .299 * red - .114 * blue) / .587, red, 255 };
		for (int c = 0; c < 4; c++)
			if (fabs(fmin(fmax(all[c], 0), 255) - out[4 * i + c]) > .55)
				fail("%d x %d: %d instead of %.2f at %d", w, h, out[4 * i + c], all[c], (int) i);
	}
	free(planes);
	free(out);
}

/* An unknown chunk can come before the picture. libwebp doesn't expect it there. */
static void
check_prefix(void)
{
	uint8_t *picture;
	const size_t size = WebPEncodeRGB((const uint8_t[3]) { 0 }, 1, 1, 3, 80, &picture);
	if (!size)
		abort();
	uint8_t *const data = malloc(size + 8);
	memcpy(data + 12, "TEST\0\0\0\0", 8);
	memcpy(data + 20, picture + 12, size - 12);
	const long before = planes_read;
	check_planes(finish_file(data, data + size + 8));
	if (planes_read == before)
		fail("no planes after an unknown chunk");
	WebPFree(picture);
	free(data);
}

/* With these codes the last pixel needs the first bit of the last byte.
 * Check the complete alpha and the same stream a bit short. */
static void
check_alpha_end(void)
{
	bits = 0;
	put(1, 8);              /* Compressed, without a filter */
	put(7, 3);              /* A table of 33 colors, green 1 to 33 */
	put(32, 8);
	put(0, 1);
	put(9, 4);
	put(0x1111, 16);
	put(0, 3);              /* No more transforms, no cache, one group */
	put(3, 4);              /* Green takes one bit per pixel */
	put(1, 8);
	put(0x1111, 16);
	put(1023, 10);
	const uint8_t head[10] = { 16, [4] = 9 };
	uint8_t *picture;
	const size_t size = WebPEncodeRGB((const uint8_t[30]) { 0 }, 10, 1, 30, 80, &picture);
	if (!size)
		abort();
	uint8_t *const data = malloc(size + 64);
	for (int cut = 0; cut <= 1; cut++) {
		uint8_t *to = data + 12;
		put_chunk(&to, "VP8X", head, 10);
		put_chunk(&to, "ALPH", file, (bits + 7) / 8 - cut);
		memcpy(to, picture + 12, size - 12);
		check(finish_file(data, to + size - 12), "last alpha bit", !cut);
	}
	WebPFree(picture);
	free(data);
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

/* The same four pixels at once, for these colors in all combinations. Each number of a pixel has another one. */
static void
check_four(uint32_t front, uint32_t behind)
{
	static const uint8_t ends[] = { 0, 1, 127, 128, 254, 255 };
	enum { COUNT = sizeof(ends) };
	uint32_t top[COUNT * COUNT], below[COUNT * COUNT], four[4];
	for (int i = 0; i < COUNT * COUNT; i++) {
		const int a = i % COUNT, b = i / COUNT;
		top[i] = front << 24 | ends[a] << 16 | ends[(a + 1) % COUNT] << 8 | ends[(a + 3) % COUNT];
		below[i] = behind << 24 | ends[b] << 16 | ends[(b + 2) % COUNT] << 8 | ends[b];
	}
	for (int i = 0; i < COUNT * COUNT; i += 4) {
		wasm_v128_store(four, over_four(wasm_v128_load(top + i), wasm_v128_load(below + i)));
		for (int j = 0; j < 4; j++)
			if (four[j] != over(top[i + j], below[i + j]))
				fail("%08x over %08x is %08x in a group of four", top[i + j], below[i + j], four[j]);
	}
}

static void
check_over(void)
{
	for (uint32_t front = 0; front < 256; front++)
		for (uint32_t behind = 0; behind < 256; behind++) {
			check_four(front, behind);
			for (int i = 0; i < 40; i++) {
				const uint32_t top = front << 24 | some(1 << 24), below = behind << 24 | some(1 << 24);
				if (over(top, below) != mix(top, below))
					fail("%08x over %08x is %08x instead of %08x", top, below, over(top, below), mix(top, below));
				/* Four pixels at once, with the other kinds of alpha next to this one */
				uint32_t tops[4] = { some(256) << 24, UINT32_MAX, some(1 << 24), top }, belows[4] = { some(256) << 24 | 9, UINT32_MAX, UINT32_MAX, below };
				for (int j = 0; j < 3; j++)
					belows[j] |= behind == 255 ? 0xff000000 : 0, tops[j] ^= some(1 << 24);
				uint32_t four[4];
				wasm_v128_store(four, over_four(wasm_v128_load(tops), wasm_v128_load(belows)));
				for (int j = 0; j < 4; j++)
					if (four[j] != over(tops[j], belows[j]))
						fail("%08x over %08x is %08x next to others", tops[j], belows[j], four[j]);
				const uint32_t same = behind << 24 | (top & 0xffffff);
				if ((over(top, same) ^ top) & 0xffffff && front | behind)
					fail("%08x changes its color in front of itself", top);
			}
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
	Taken t = { (uint8_t *) pixels, w, h, 0, 0 };
	read_all(f, &about.still, &t);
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
	if (a.w != w || a.h != h || a.frames != count || a.plays != info.loop_count ||
		a.orientation != (orientation ? orientation : 1) || (int) a.profile.size != profile ||
		(profile && memcmp(a.profile.bytes, colors, profile)))
		fail("animation, %d x %d: other properties", w, h);
	/* As in the package. Only the first frame can do without marks, and only if blue comes first. */
	if (rgba || count > 1 || some(2))
		a.marks = calloc(h * MARK_WORDS(w) + 1, sizeof(*a.marks));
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
	animation_close(&a);
	WebPAnimDecoderDelete(d);
	free(data);
}

static File (*const make[])(int, int, int) = { lossless, lossy };
static const char *const names[] = { "lossless", "lossy" };

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 150);
	check_over();
	use_exact_transforms();
	/* Pictures with more groups have limits (vp8l-reader.c). */
	File big = lossless(2048, 1100 + some(300), 200 + some(121));
	check(big, "large", 1);
	free(big.data);
	for (int i = 0; i < count; i++) {
		const int kind = some(2), large = some(4) == 0;
		const int w = 1 + some(large ? 500 : 60), h = 1 + some(large ? 300 : 60);
		const int groups = 1 + some(some(4) ? 12 : 100);
		File f = make[kind](w, h, groups);
		check(f, names[kind], 1);
		check_planes(f);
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
	for (int i = 0; i < 20000; i++)
	check_prefix();
	for (int i = 0; i < 300; i++)
		check_colored();
	check_alpha_end();
	printf("animations: %ld, with %ld frames to blend\n", movies, blended);
	printf("webp: %ld files read, %ld refused, %ld unclear\n", accepted, refused, unclear);
	printf("colors: at most %.3f from the exact ones\n", farthest);
	printf("transparency: %ld not compressed, %ld with one byte per pixel\n", plain_alpha, small_alpha);
	printf("planes: %ld pictures reduced, %ld of them without smoothing\n", planes_read, planes_plain);
	free(file);
	return finish();
}
