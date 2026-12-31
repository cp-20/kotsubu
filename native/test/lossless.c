/* The writers of lossless pictures against the decoder of libwebp */
#include <webp/decode.h>
#include <webp/encode.h>
#include "../changes.h"
#include "../color-table.h"
#include "../vp8l.h"
#include "check.h"

static Vp8l *encoder;
static Buffer out;
static long colors, planes, raw_planes, filtered_planes, refused, plain, most_extra, any, larger, direct, apart, shorter, stayed;

static void
put32(uint8_t *p, uint32_t v)
{
	memcpy(p, &v, 4);
}

/* Append a chunk with its padding. Returns where the next one starts. */
static uint8_t *
chunk(uint8_t *p, const char *name, const uint8_t *data, size_t size)
{
	memcpy(p, name, 4);
	put32(p + 4, size);
	memcpy(p + 8, data, size);
	p[8 + size] = 0;
	return p + 8 + size + (size & 1);
}

static uint8_t *
decode(uint8_t *file, const uint8_t *end, int w, int h)
{
	memcpy(file, "RIFF", 4);
	put32(file + 4, end - file - 8);
	memcpy(file + 8, "WEBP", 4);
	int got_w, got_h;
	uint8_t *const pixels = WebPDecodeBGRA(file, end - file, &got_w, &got_h);
	if (pixels && (got_w != w || got_h != h)) {
		WebPFree(pixels);
		return NULL;
	}
	return pixels;
}

/* What stays of a pixel. One encoder doesn't keep the colors that nobody sees. */
static uint32_t
visible(uint32_t color)
{
	return color >> 24 || !encoder->clear_below ? color : 0;
}

static int
same_pixels(const uint8_t *back, const uint32_t *pixels, size_t n)
{
	size_t i = 0;
	/* Transparent black can have any color afterwards. */
	for (uint32_t x; i < n && (memcpy(&x, back + 4 * i, 4), visible(x) == visible(pixels[i]) || (!pixels[i] && !(x >> 24))); i++)
		;
	return i == n;
}

static void
check_payload(const char *name, const uint8_t *data, size_t size, const uint32_t *pixels, int w, int h)
{
	int transparent = 0;
	for (int i = 0; i < w * h; i++)
		transparent |= pixels[i] >> 24 != 255;
	uint8_t *const file = malloc(size + 32);
	const uint8_t *const end = chunk(file + 12, "VP8L", data, size);
	uint8_t *const back = decode(file, end, w, h);
	WebPBitstreamFeatures features;
	if (!back || !same_pixels(back, pixels, (size_t) w * h))
		fail("%s: %s", name, back ? "different pixels" : "not decodable");
	else if (WebPGetFeatures(file, end - file, &features) != VP8_STATUS_OK || features.has_alpha != transparent)
		fail("%s: wrong alpha flag", name);
	WebPFree(back);
	free(file);
}

/* A copy without anything behind the last pixel, and a stride that can be
 * larger than the width */
static uint32_t *
spread(const uint32_t *pixels, int w, int h, int *stride)
{
	*stride = w + some(5);
	uint32_t *const in = malloc(4 * ((size_t) *stride * (h - 1) + w));
	for (int y = 0; y < h; y++)
		memcpy(in + (size_t) y * *stride, pixels + (size_t) y * w, 4 * w);
	return in;
}

/* The simple way. The plans for the memory need its bound. */
static void
check_plain(const char *name, const uint32_t *pixels, int w, int h)
{
	int stride;
	uint32_t *const in = spread(pixels, w, h, &stride);
	Plain p;
	vp8l_plan_plain(&p, in, stride, w, h);
	Output file = { 0 };
	if (!vp8l_write_plain(&p, in, stride, w, h, &file) || file.size != p.size)
		fail("%s: %zu bytes instead of %zu", name, file.size, p.size);
	const long extra = (long) p.size - 4L * w * h;
	if (extra > VP8L_MORE)
		fail("%s: %zu bytes for %d pixels", name, p.size, w * h);
	most_extra = extra > most_extra ? extra : most_extra;
	uint8_t *const data = malloc(file.size), *to = data;
	for (const Piece *q = file.first; q; to += q->size, q = q->next)
		memcpy(to, q->data, q->size);
	check_payload(name, data, file.size, pixels, w, h);
	plain++;
	output_clear(&file);
	free(data);
	free(in);
}

/* The payload is appended to up to two other bytes. Returns how many. */
static size_t
start_output(void)
{
	out.size = 0;
	if (!buffer_reserve(&out, 2))
		fail("no memory");
	return out.size = some(3);
}

/* No way may write more than the simple one. */
static void
check_size(const char *name, size_t size, int w, int h)
{
	if (size > 4 * (size_t) w * h + VP8L_MORE)
		fail("%s: %zu bytes for %d pixels", name, size, w * h);
}

/* The way for any number of colors. Returns the size of the payload. */
static size_t
check_any(const char *name, const uint32_t *pixels, int w, int h)
{
	int stride;
	uint32_t *const in = spread(pixels, w, h, &stride);
	const size_t before = start_output();
	const int status = vp8l_any(encoder, in, stride, w, h, 0, &out);
	/* Hidden pixels get other colors for a prediction, and then the old ones again. */
	for (int i = 0; i < w * h; i++) {
		const uint32_t left = in[(size_t) (i / w) * stride + i % w];
		if (left != pixels[i])
			fail("%s: pixel %d is %08x afterwards, not %08x", name, i, left, pixels[i]);
	}
	free(in);
	if (status) {
		if (status != 415 || out.size != before)
			fail("%s: status %d, and %zu bytes", name, status, out.size - before);
		larger++;
		return SIZE_MAX;
	}
	any++;
	check_size(name, out.size - before, w, h);
	check_payload(name, out.data + before, out.size - before, pixels, w, h);
	return out.size - before;
}

static size_t
check_colors(const char *name, const uint32_t *pixels, int w, int h, int search)
{
	int stride;
	uint32_t *const in = spread(pixels, w, h, &stride);
	uint32_t seen[257];
	int count = 0;
	for (int i = 0; i < w * h; i++) {
		int k = 0;
		while (k < count && seen[k] != visible(pixels[i]))
			k++;
		if (k == count && count < 257)
			seen[count++] = visible(pixels[i]);
	}
	const size_t before = start_output();
	const int status = vp8l_colors(encoder, in, stride, w, h, search, &out);
	free(in);
	/* A few small pictures would be larger than in the simple way. */
	if (status != (count > 256 ? 415 : 0) && (status != 415 || w * h > 1024))
		fail("%s: status %d for %d colors", name, status, count);
	if (status) {
		refused++;
		return SIZE_MAX;
	}
	colors++;
	check_size(name, out.size - before, w, h);
	check_payload(name, out.data + before, out.size - before, pixels, w, h);
	/* Behind the size: is there a table first, and has it more colors than the picture, so that no indices share a byte? */
	const uint8_t *const head = out.data + before + 5;
	const int table = (head[0] & 7) == 7, entries = (head[0] >> 3 | (head[1] & 7) << 5) + 1;
	if (!search && !table)
		fail("%s: no table of colors", name);
	direct += count > 1 && !table && (head[0] == 0 || (head[0] & 63) == 5);
	apart += search && table && count <= 16 && entries > 16;
	return out.size - before;
}

/* Narrow pictures with a repeated block at many distances. */
static void
check_narrow_repeats(void)
{
	static const int counts[] = { 2, 4, 16, 300 };
	for (int w = 1; w <= 9; w++)
	for (int ci = 0; ci < 4; ci++) {
		const int many = counts[ci];
		for (int d = 1; d <= 300; d++) {
			const int h = d < 32 ? 32 : (d + 32 + w - 1) / w < 300 ? (d + 32 + w - 1) / w : 300;
			uint32_t palette[300], block[300];
			for (int i = 0; i < many; i++)
				palette[i] = 0xff000000u | (uint32_t) (i & 255) << 16 | (uint32_t) (i >> 8) * 17 << 8 | (uint32_t) (i * 3 & 255);
			for (int i = 0; i < d; i++)
				block[i] = palette[(i * 2654435761u >> 24) % many];
			uint32_t *const pixels = malloc((size_t) w * h * sizeof(uint32_t));
			for (int k = 0; k < w * h; k++)
				pixels[k] = block[k % d];
			char name[80];
			snprintf(name, sizeof(name), "narrow %dx%d, %d colors, repeat %d", w, h, many, d);
			if (many <= 256)
				check_colors(name, pixels, w, h, d & 1);
			else
				check_any(name, pixels, w, h);
			check_any(name, pixels, w, h);
			free(pixels);
		}
	}
}

/* An opaque lossy picture to go with an alpha plane */
static uint8_t *
background(int w, int h, size_t *size)
{
	uint8_t *const gray = calloc((size_t) w * h, 3), *file = NULL;
	*size = WebPEncodeRGB(gray, w, h, 3 * w, 1, &file);
	free(gray);
	return file;
}

/* Does a file with this ALPH chunk have the same alpha? */
static void
check_plane(const char *name, const uint8_t *data, size_t length, const uint8_t *plane, int w, int h)
{
	const size_t n = (size_t) w * h;
	size_t size;
	uint8_t *const lossy = background(w, h, &size), *const file = malloc(64 + length + size);
	uint8_t head[10] = { 16 };
	head[4] = w - 1;
	head[5] = (w - 1) >> 8;
	head[7] = h - 1;
	head[8] = (h - 1) >> 8;
	uint8_t *end = chunk(file + 12, "VP8X", head, 10);
	end = chunk(end, "ALPH", data, length);
	memcpy(end, lossy + 12, size - 12);
	uint8_t *const back = decode(file, end + size - 12, w, h);
	size_t same = 0;
	while (back && same < n && back[4 * same + 3] == plane[same])
		same++;
	if (same < n)
		fail("%s: %s", name, back ? "different alpha" : "not decodable");
	WebPFree(back);
	WebPFree(lossy);
	free(file);
}

static size_t
check_alpha(const char *name, const uint8_t *plane, int w, int h, int search)
{
	const size_t n = (size_t) w * h;
	uint8_t *const in = malloc(n);
	memcpy(in, plane, n);
	const size_t before = start_output();
	const int status = vp8l_alpha(encoder, in, w, h, search, &out);
	free(in);
	if (status) {
		fail("%s: status %d", name, status);
		return SIZE_MAX;
	}
	const uint8_t *const data = out.data + before;
	planes++;
	raw_planes += !(data[0] & 3);
	filtered_planes += data[0] >> 2 != 0;
	if (out.size - before > n + 1)
		fail("%s: larger than the plane", name);
	check_plane(name, data, out.size - before, plane, w, h);
	return out.size - before;
}

/* The second way for alpha, which may only replace a payload by a shorter one.
 * Returns how many bytes less there are. */
static size_t
check_again(const char *name, const uint8_t *plane, int w, int h)
{
	const size_t n = (size_t) w * h;
	uint8_t *const in = malloc(n), *const differences = malloc(n);
	memcpy(in, plane, n);
	Buffer alone = { 0 };
	if (vp8l_alpha(encoder, in, w, h, 1, &alone))
		fail("%s: no first alpha", name);
	const size_t first = alone.size;
	uint8_t *const before = malloc(first);
	memcpy(before, alone.data, first);
	/* The plane has differences after the first try, so the other one does nothing. */
	for (int i = 0; i < 2; i++) {
		const size_t last = alone.size;
		memcpy(differences, in, n);
		vp8l_alpha_again(encoder, in, w, h, &alone);
		if (alone.size > last || (i && alone.size < last))
			fail("%s: %zu bytes of alpha instead of %zu, try %d", name, alone.size, last, i + 1);
		if (i && memcmp(in, differences, n))
			fail("%s: the differences have a filter again", name);
	}
	const size_t less = first - alone.size;
	if (less ? alone.data[0] != (1 | 3 << 2) : memcmp(alone.data, before, first) != 0)
		fail("%s: another start of the alpha", name);
	shorter += less > 0;
	stayed += !less;
	check_plane(name, alone.data, alone.size, plane, w, h);
	vp8l_trim(encoder);
	free(alone.data);
	free(before);
	free(differences);
	free(in);
	return less;
}

/* Each value is the sum of one for its column and one for its row, and one of
 * `rare` is another one. The gradient continues all others. */
static void
check_sums(void)
{
	/* With few tokens, with more than those for a group of pixels, and with too many. Then without anything to find. */
	static const struct { int w, h, rare, wins; } examples[] = {
		{ 40, 30, 1000, 1 }, { 300, 200, 50, 1 }, { 1024, 1024, 12, 1 }, { 1600, 1500, 3, 0 }, { 900, 700, 1, 0 },
	};
	for (int i = 0; i < (int) (sizeof(examples) / sizeof(*examples)); i++) {
		const int w = examples[i].w, h = examples[i].h, rare = examples[i].rare;
		uint8_t *const plane = malloc((size_t) w * h), columns[1600];
		for (int x = 0; x < w; x++)
			columns[x] = 100 * some(2);
		for (int y = 0; y < h; y++)
			for (int x = 0, row = 100 * some(2); x < w; x++)
				plane[y * w + x] = rare == 1 ? 255 * some(2) : columns[x] + row + (some(rare) ? 0 : 50);
		char name[60];
		snprintf(name, sizeof(name), "alpha from sums, %dx%d, %d", w, h, rare);
		if ((check_again(name, plane, w, h) > 0) != examples[i].wins)
			fail("%s: the second way is%s shorter", name, examples[i].wins ? "n't" : "");
		free(plane);
	}
}

/* The alpha plane in a lossy picture. The steps of the slanted gradients
 * repeat beyond the two distances of an ordinary mask. */
static void
check_alpha_gradients(int count)
{
	/* The first ones are straight or slanted. Then one with long runs even
	 * without a filter, one pixel below and above a group of 2^18, and four
	 * groups with and without enough dither to run out of room for matches. */
	typedef struct { int w, h, dx, dy, step, offset, dither, most; } Slope;
	static const Slope examples[] = {
		{ 256, 256, 1, 0, 1, 0, 0, 128 }, { 256, 256, 0, 1, 1, 0, 0, 128 },
		{ 256, 256, 1, 1, 2, 0, 0, 128 }, { 321, 193, 11, 20, 32, 48, 0, 512 },
		{ 640, 480, 2, 6, 21, 420, 0, 1024 },
		{ 511, 513, 1, 1, 2, 0, 0, 1024 }, { 512, 512, 1, 1, 4, 0, 0, 1024 },
		{ 481, 545, 1, 1, 4, 0, 0, 1024 }, { 1024, 1024, 3, 2, 9, 0, 0, 4096 },
		{ 1024, 1024, 1, 1, 3, 0, 1, 300000 },
	};
	enum { EXAMPLES = sizeof(examples) / sizeof(*examples) };
	for (int i = 0; i < EXAMPLES + count; i++) {
		const Slope s = i < EXAMPLES ? examples[i] :
			(Slope) { 1 + some(650), 1 + some(650), some(8), some(8), 1 + some(24), 0, some(2), 0 };
		const int w = s.w, h = s.h;
		uint8_t *const plane = malloc(w * h);
		for (int y = 0; y < h; y++)
			for (int x = 0; x < w; x++)
				plane[y * w + x] = (x * s.dx + y * s.dy + s.offset) / s.step + (s.dither && some(2));
		char name[60];
		snprintf(name, sizeof(name), "alpha gradient %d, %dx%d", i, w, h);
		const size_t size = check_alpha(name, plane, w, h, 1);
		if (s.most && size > (size_t) s.most)
			fail("%s: %zu bytes for repeating errors", name, size);
		check_again(name, plane, w, h);
		free(plane);
	}
}

/* Pictures with runs, repeated rows, gradients and noise */
/* Make all pixels opaque but one. Its place is one that an encoder could forget, or any. Random pictures almost never have only one.
 * Returns the place. */
enum { PLACES = 12 };
static int
one_pixel(uint32_t *pixels, int w, int h, int i)
{
	const int n = w * h, places[PLACES] = { 0, 1, w - 1, w, 2 * w - 1, 15 * w + 15, 16 * w, 16 * w + 16, n - w, n - 1, some(n), some(n) };
	const int place = places[i] < n ? places[i] : n - 1;
	for (int k = 0; k < n; k++)
		pixels[k] |= 0xff000000;
	pixels[place] = i % 3 ? some(255) << 24 | 0x123456 : 0;
	return place;
}

static void
draw(uint32_t *pixels, int w, int h, int alpha)
{
	uint32_t palette[2000];
	const int n = 1 + some(some(3) ? 6 : some(2) ? 300 : 2000), runs = some(12), repeated = some(100), opaque = some(3);
	for (int i = 0; i < n; i++)
		palette[i] = some(1 << 24) | (opaque ? 255 : some(256)) << 24;
	const int gradient = alpha && !some(5), across = 1 + some(3), down = some(4);
	uint32_t color = 0;
	int left = 0;
	for (int i = 0; i < w * h; i++) {
		if (!left--) {
			color = palette[some(n)];
			left = runs ? some(runs * runs * runs) : 0;
		}
		pixels[i] = gradient ? (i % w * across + i / w * down + !some(50)) & 255 :
			i >= w && (int) some(100) < repeated ? pixels[i - w] : color;
	}
}

/* The number of uses grows like Fibonacci numbers, so that some codes would
 * become too long. */
static void
check_long_codes(void)
{
	enum { W = 1000, H = 600 };
	uint8_t *const plane = malloc(W * H);
	int filled = 0, a = 1, b = 1;
	for (int value = 0; filled < W * H; value++) {
		const int n = value < 29 ? smaller(a, W * H - filled) : W * H - filled, next = a + b;
		memset(plane + filled, value, n);
		filled += n;
		a = b;
		b = next;
	}
	for (int i = W * H - 1; i > 0; i--) {
		const int k = some(i + 1);
		const uint8_t value = plane[i];
		plane[i] = plane[k];
		plane[k] = value;
	}
	check_alpha("long codes", plane, W, H, 1);
	/* The same numbers as differences to the pixels next to them */
	uint32_t *const pixels = malloc(4 * W * H);
	for (int i = 0; i < W * H; i++) {
		const int left = i % W ? pixels[i - 1] & 255 : 0, above = i >= W ? pixels[i - W] & 255 : 0;
		const int near = i < W ? left : i % W ? (left + above) / 2 : above;
		pixels[i] = 0xff000000 | ((near + plane[i]) & 255) * 0x10101;
	}
	check_plain("long codes in the simple way", pixels, W, H);
	free(pixels);
	free(plane);
}

/* Random numbers have the largest files. The first picture has several pieces.
 * In the small ones, the codes take more than they save. */
static void
check_noise(void)
{
	enum { W = 317, H = 401 };
	uint32_t *const pixels = malloc(4 * W * H);
	for (int k = 0; k < 300; k++) {
		const int w = k ? 1 + some(40) : W, h = k ? 1 + some(40) : H;
		for (int i = 0; i < w * h; i++)
			pixels[i] = some(1 << 16) << 16 | some(1 << 16);
		check_plain("noise", pixels, w, h);
	}
	if (most_extra != VP8L_MORE)
		fail("noise needs %ld bytes more than its pixels instead of %d", most_extra, VP8L_MORE);
	free(pixels);
}

/* The tables of a small picture with many colors can take more than its pixels.
 * Then the simple way has to be used. */
static void
check_few_pixels(void)
{
	uint32_t pixels[32 * 32], palette[256];
	for (int k = 0; k < 2000; k++) {
		const int w = 1 + some(32), h = 1 + some(32), n = 1 + some(256), opaque = some(2);
		for (int i = 0; i < n; i++)
			palette[i] = some(1 << 24) | (opaque ? 255 : some(256)) << 24;
		for (int i = 0; i < w * h; i++)
			pixels[i] = palette[some(n)];
		check_colors("few pixels", pixels, w, h, some(2));
		check_any("few pixels, any colors", pixels, w, h);
	}
	/* The first of them is in the empty cache already. */
	memset(pixels, 0, sizeof(pixels));
	for (int k = 1; k <= 32; k++) {
		check_any("nothing at all", pixels, k, 1);
		check_any("nothing at all", pixels, 1, k);
	}
}

/* A number near zero. Large ones are rare, so they get long codes. */
static int
noise(int most)
{
	const int limit = !some(3) ? most : !some(200) ? 128 : most / 4, x = some(2 * limit + 1);
	return x - limit;
}

/* Gradients with more or less noise in each part, so that the tiles of a photo
 * are in several groups. Some parts have none, and some have it in alpha. */
static void
check_photos(int count)
{
	enum { MOST = 420, PART = 64 };
	static const int amounts[] = { 0, 1, 3, 8, 30, 90 };
	uint32_t *const pixels = malloc(MOST * MOST * sizeof(*pixels));
	for (int i = 0; i < count; i++) {
		const int w = 1 + some(MOST), h = 1 + some(MOST), kinds = 1 + some(6), first = some(6), alpha = some(3) ? 0 : amounts[some(6)];
		const uint32_t base = some(1 << 24);
		int most[(MOST / PART + 1) * (MOST / PART + 1)];
		for (int k = 0; k < (int) (sizeof(most) / sizeof(*most)); k++)
			most[k] = amounts[(first + some(kinds)) % 6];
		for (int y = 0; y < h; y++)
			for (int x = 0; x < w; x++) {
				const int now = most[y / PART * (MOST / PART + 1) + x / PART], same = now ? noise(now) : 0;
				uint32_t all = 0;
				for (int c = 0; c < 4; c++) {
					const int value = c == 3 ? 255 - (alpha == 90 ? (int) some(256) : abs(alpha ? noise(alpha) : 0))
						: (int) (base >> 8 * c & 255) + (x * (c + 1) + y * (3 - c)) / 8 % 160 - 40 + same + (now ? noise(now / 3 + 1) : 0);
					all |= (uint32_t) (value < 0 ? 0 : value > 255 ? 255 : value) << 8 * c;
				}
				pixels[y * w + x] = all;
			}
		char name[60];
		snprintf(name, sizeof(name), "photo %d, %dx%d", i, w, h);
		check_any(name, pixels, w, h);
	}
	free(pixels);
}

/* The colors can all be different even if the errors repeat. Only the edges
 * have errors in the first picture. Rounding leaves a pattern in the second.
 * In the third the estimate of bits for a drawing needs more than 32 bits.
 * Four vary in only one direction, with or without a palette. Then a
 * slope with random dither, a radial one whose colors often repeat,
 * and a strip above a pattern of gray marks. */
static void
check_gradients(int count)
{
	static const struct { int w, h, most; } examples[] = {
		{ 256, 256, 128 }, { 321, 193, 700 }, { 7800, 31, 4096 },
		{ 513, 257, 384 }, { 257, 513, 512 },
		{ 256, 256, 128 }, { 256, 256, 128 },
		{ 256, 256, 16384 }, { 320, 240, 20000 }, { 256, 256, 512 },
	};
	enum { SIDE = 400, EXAMPLES = sizeof(examples) / sizeof(*examples) };
	for (int i = 0; i < EXAMPLES + count; i++) {
		const int w = i < EXAMPLES ? examples[i].w : 1 + some(SIDE);
		const int h = i < EXAMPLES ? examples[i].h : 1 + some(SIDE);
		const int dx = 1 + some(5), dy = 1 + some(5), slope = 1 + some(16), kind = some(5);
		uint32_t *const pixels = malloc(w * h * sizeof(*pixels));
		for (int y = 0; y < h; y++)
			for (int x = 0; x < w; x++) {
				uint32_t r = x / dx, g = y / dy, b = (x + y) / slope, a = 255;
				if (!i)
					r = x, g = y, b = 101;
				else if (i == 1) {
					r = 8 + (3 * x + 2) / 4;
					g = 5 + (55 * y + 24) / 48;
					b = 100 + (15 * x + 25 * y + 48) / 96;
				}
				else if (i == 2)
					r = x, g = y, b = 2 * (x >> 8) + ((x ^ y) & 1);
				else if (i == 3 || i == 4) {
					const int t = i == 3 ? x : y;
					r = (255 * t + 256) / 512;
					g = (123 * t + 256) / 512;
					b = 17 + (128 * t + 256) / 512;
				}
				else if (i == 5 || i == 6)
					r = i == 5 ? x : 80, g = i == 6 ? y : 80, b = 101;
				else if (i == 7)
					r = x, g = y, b = 101 + some(2);
				else if (i == 8) {
					const double t = hypot(x - 150, y - 120);
					r = t + 0.5;
					g = 230.5 - 0.8 * t;
					b = 0.5 * t + 0.5;
				}
				else if (i == 9) {
					if (y < 32)
						r = x, g = y, b = 101;
					else
						r = g = b = x > 16 && x < 210 && y > 42 && y < 220 && x % 6 < 3 && y % 6 < 5 ? 85 : 255;
				}
				else if (kind == 0)
					b = 0;
				else if (kind == 1)
					a = (x + 2 * y) / slope;
				else if (kind == 2)
					b += (x ^ y) & 1;
				else if (kind == 3 && x > w / 3 && x < w / 2)
					r = g = b = 0;
				else if (kind == 4 && !some(100))
					a = some(256);
				pixels[y * w + x] = (a & 255) << 24 | (r & 255) << 16 | (g & 255) << 8 | (b & 255);
			}
		char name[60];
		snprintf(name, sizeof(name), "gradient %d, %dx%d", i, w, h);
		if (i >= EXAMPLES && !some(3))
			one_pixel(pixels, w, h, some(PLACES));
		const size_t size = i == 5 || i == 6 ? check_colors(name, pixels, w, h, 1) : check_any(name, pixels, w, h);
		if (i < EXAMPLES && size > (size_t) examples[i].most)
			fail("%s: %zu bytes for repeating errors", name, size);
		free(pixels);
	}
}

/* Drawings with a table of colors, and the most bytes that they may take:
 * rings and slanted bands with smooth edges, where each row is a bit beside
 * the ones above, and tiles that repeat. In the last one, a ring with other
 * colors in its right half is below a band with a pattern. There the careful
 * search compares many pixels, but few for the whole picture. So it must not
 * give up, neither in this band nor behind it. */
static void
check_drawings(void)
{
	static const struct { char kind; int side, a, b, c, most; } examples[] = {
		{ 'r', 360, 150, 150, 24, 2250 }, { 'r', 360, 170, 90, 12, 1470 },
		{ 's', 360, 5, 2, 0, 600 }, { 's', 360, 9, 4, 0, 500 }, { 's', 1000, 7, 3, 0, 1550 },
		{ 't', 360, 45, 45, 0, 1800 }, { 't', 360, 64, 48, 0, 2000 }, { 't', 1000, 90, 70, 0, 4250 },
		{ 'b', 400, 150, 150, 24, 2900 },
	};
	static const char pattern[] = "110343111003122313511151";
	for (size_t i = 0; i < sizeof(examples) / sizeof(*examples); i++) {
		const int kind = examples[i].kind, side = examples[i].side, a = examples[i].a, b = examples[i].b, c = examples[i].c;
		uint32_t *const pixels = malloc((size_t) side * side * 4);
		uint8_t tile[90 * 70];
		for (size_t k = 0; k < sizeof(tile); k++)
			tile[k] = some(8) ? 0 : some(24);
		for (int y = 0; y < side; y++)
			for (int x = 0; x < side; x++) {
				double shade;    /* 0 to 8 */
				if (kind == 'r' || kind == 'b')
					shade = 4 + 8 * (fabs(hypot((x - side / 2) / (double) a, (y - side / 2) / (double) b) - 1) * b - c / 2);
				else {
					const double at = (x * b + y * a) % (90 * b) / (double) b;
					shade = at < 40 ? at : 48 - at;
				}
				const int color = kind == 't' ? tile[y % b * a + x % a] * 10 : kind == 'b' && y < 24 ? (pattern[(y * side + x) % 24] - '0') * 31 + 15 : (int) (fmin(fmax(shade, 0), 8) + 0.5) * 31;
				pixels[y * side + x] = 0xff000000 + (color + (kind == 'b' && y >= 24 && x > side / 2 ? 5 : 0)) * 0x10101u;
			}
		char name[60];
		snprintf(name, sizeof(name), "drawing %zu", i);
		const size_t size = check_colors(name, pixels, side, side, 1);
		if (size > (size_t) examples[i].most)
			fail("%s: %zu bytes, and %d are enough", name, size, examples[i].most);
		free(pixels);
	}
}

/* Nine rings with smooth edges in so many colors */
static uint32_t *
draw_rings(int side, int colors)
{
	uint32_t *const pixels = malloc((size_t) side * side * 4);
	for (int y = 0; y < side; y++)
		for (int x = 0; x < side; x++) {
			double shade = 0;
			for (int k = 0; k < 9; k++) {
				const double across = x - side * (0.15 + 0.07 * (k * 7 % 10)), down = y - side * (0.15 + 0.07 * (k * 3 % 10));
				shade = fmax(shade, fmin(4 - fabs(hypot(across, down * 1.2) - side * (0.05 + 0.03 * (k % 4))), 1));
			}
			pixels[y * side + x] = 0xff000000 | (1 + (uint32_t) (shade * (colors - 1) + 0.5)) * 0x9e3779b1u >> 8;
		}
	return pixels;
}

/* Icons with few colors, and the most bytes that they may take: gray
 * noise, and rings. Most of them don't need a table of their colors,
 * or need one without several indices in a byte. */
static void
check_icons(void)
{
	static const struct { char kind; int side, colors, most; } examples[] = {
		{ 'n', 2, 2, 17 }, { 'n', 5, 25, 54 }, { 'n', 16, 40, 224 }, { 'n', 16, 12, 164 }, { 'n', 24, 200, 680 }, { 'n', 128, 3, 3380 },
		{ 'r', 24, 12, 160 }, { 'r', 48, 9, 298 }, { 'r', 96, 5, 573 }, { 'r', 96, 3, 448 }, { 'r', 256, 9, 2220 }, { 'r', 257, 9, 2180 },
	};
	for (size_t i = 0; i < sizeof(examples) / sizeof(*examples); i++) {
		const int side = examples[i].side, count = examples[i].colors;
		uint32_t *const pixels = draw_rings(side, count);
		for (int k = 0; examples[i].kind == 'n' && k < side * side; k++)
			pixels[k] = 0xff000000 | ((k < count ? k : some(count)) * 255 / (count - 1)) * 0x10101;
		char name[60];
		snprintf(name, sizeof(name), "icon %zu", i);
		const size_t size = check_colors(name, pixels, side, side, 1);
		if (size > (size_t) examples[i].most)
			fail("%s: %zu bytes, and %d are enough", name, size, examples[i].most);
		free(pixels);
	}
}

/* A larger drawing must not take many more bytes for each pixel. Its work has a
 * limit, but that is no limit for its size: with one for 160,000 indices, these
 * took 14 to 18 % more bytes with 4 % more pixels. Several indices share one
 * place with up to 16 and with up to 4 colors. */
static void
check_steps(void)
{
	static const struct { int colors, side; } examples[] = { { 200, 396 }, { 60, 396 }, { 16, 560 }, { 4, 792 } };
	for (size_t i = 0; i < sizeof(examples) / sizeof(*examples); i++) {
		size_t sizes[2];
		for (int k = 0; k < 2; k++) {
			const int side = examples[i].side * (50 + k) / 50;
			uint32_t *const pixels = draw_rings(side, examples[i].colors);
			char name[60];
			snprintf(name, sizeof(name), "%d colors, %dx%d", examples[i].colors, side, side);
			sizes[k] = check_colors(name, pixels, side, side, 1);
			free(pixels);
		}
		if (sizes[1] * 100 > sizes[0] * 105)
			fail("%d colors: %zu bytes, and %zu for 4 %% more pixels", examples[i].colors, sizes[0], sizes[1]);
	}
	/* Here the work isn't enough for all blocks. If the first ones get all that
	 * they can use, it takes 21032 bytes. */
	uint32_t *const pixels = draw_rings(1500, 200);
	const size_t size = check_colors("much work", pixels, 1500, 1500, 1);
	if (size > 20300)
		fail("much work: %zu bytes, and 20300 are enough", size);
	free(pixels);
}

/* A tile of a few colors that repeats. The quick search is better there: with the
 * careful one, the first takes 1268 bytes. */
static void
check_tiles(void)
{
	static const struct { int w, h, colors, most; } examples[] = { { 410, 287, 5, 760 }, { 410, 287, 12, 890 }, { 1000, 700, 5, 1290 }, { 1600, 1120, 5, 2010 } };
	for (size_t i = 0; i < sizeof(examples) / sizeof(*examples); i++) {
		const int w = examples[i].w, h = examples[i].h, count = examples[i].colors;
		uint32_t *const pixels = malloc((size_t) w * h * 4), tile[23][37];
		uint32_t seed = 1;
		for (int k = 0; k < 23 * 37; k++) {
			seed = seed * 1103515245 + 12345;
			tile[k / 37][k % 37] = 0xff000000 | (1 + (seed >> 16) % 3 / 2 * (seed >> 20) % count) * 0x9e3779b1u >> 8;
		}
		for (int k = 0; k < w * h; k++)
			pixels[k] = tile[k / w % 23][k % w % 37];
		char name[60];
		snprintf(name, sizeof(name), "tiles %zu", i);
		const size_t size = check_colors(name, pixels, w, h, 1);
		if (size > (size_t) examples[i].most)
			fail("%s: %zu bytes, and %d are enough", name, size, examples[i].most);
		free(pixels);
	}
}

/* Patterns where the same pixels come at several distances. Each digit is a
 * color, and there are others at the beginning. The careful search gives up in
 * most of them, and what the quick one adds must fit to that. */
static void
check_patterns(void)
{
	static const struct { const char *digits; int w, h, others, most; } examples[] = {
		{ "01012101112101", 400, 400, 20, 290 }, { "01230123120", 400, 400, 20, 290 },
		{ "10110111110131131", 14, 7796, 20, 240 }, { "110343111003122313511151", 45, 272, 20, 150 },
		{ "01012101112101", 400, 400, 300, 1350 }, { "10110111110131131", 14, 7796, 300, 1400 },
	};
	for (size_t i = 0; i < sizeof(examples) / sizeof(*examples); i++) {
		const int w = examples[i].w, h = examples[i].h, others = examples[i].others, all = strlen(examples[i].digits);
		uint32_t *const pixels = malloc((size_t) w * h * 4);
		for (int k = 0; k < w * h; k++)
			pixels[k] = 0xff000000 | (1 + (k < others ? 100 + k : examples[i].digits[k % all] - '0')) * 0x9e3779b1u >> 8;
		char name[60];
		snprintf(name, sizeof(name), "pattern %zu", i);
		const size_t size = others > 256 ? check_any(name, pixels, w, h) : check_colors(name, pixels, w, h, 1);
		if (size > (size_t) examples[i].most)
			fail("%s: %zu bytes, and %d are enough", name, size, examples[i].most);
		free(pixels);
	}
}

/* Repeat noise at about the longest distance that the encoder uses. */
static void
check_far_matches(void)
{
	enum { W = 700, H = 200, FAR = 1 << 17, PART = 60 };
	uint32_t *const pixels = malloc(W * H * 4);
	for (int i = 0; i < W * H; i++)
		pixels[i] = 0xff000000;
	/* The encoder forgets a position when many others follow. So there are
	 * only equal pixels between two copies. */
	for (int i = 0; i + 1 < W * H - FAR; i += 200)
		for (int k = 0, distance = FAR - 140 + i / 200; k < PART; k++)
			pixels[i + k] = pixels[i + distance + k] = 0xff000000 | some(250) * 0x10305;
	check_colors("far matches", pixels, W, H, 1);
	free(pixels);
}

/* Above a number of pixels, copies and codes are found in a quicker way, and above
 * 250,000 there is less time for that. */
static void
check_large(int n)
{
	for (int i = 0; i < n; i++) {
		const int w = 420 + some(400), h = (i % 4 == 3 ? 240000 : 160000) / w + 1 + some(60);
		uint32_t *const pixels = malloc((size_t) w * h * 4);
		char name[100];
		snprintf(name, sizeof(name), "large picture %d, %dx%d", i, w, h);
		draw(pixels, w, h, 0);
		check_colors(name, pixels, w, h, 1);
		check_any(name, pixels, w, h);
		free(pixels);
	}
}

/* A single pixel that isn't opaque in some opaque pictures, at each of these places */
static void
check_single_pixels(void)
{
	static const int sizes[][2] = { { 17, 17 }, { 256, 128 }, { 512, 64 }, { 45, 70 } };
	for (int k = 0; k < 4; k++) {
		const int w = sizes[k][0], h = sizes[k][1], n = w * h;
		uint32_t *const pixels = malloc(4 * (size_t) n);
		/* One color, more colors than a table has, a gradient, and noise */
		for (int kind = 0; kind < 4; kind++)
			for (int i = 0; i < PLACES; i++) {
				for (int j = 0; j < n; j++)
					pixels[j] = 0xff000000 | (kind == 0 ? 0 : kind == 1 ? j % 512 : kind == 2 ? (j % w * 255 / w) * 0x010101 : some(1 << 24));
				const int place = one_pixel(pixels, w, h, i);
				char name[100];
				snprintf(name, sizeof(name), "pixel %d of %dx%d isn't opaque, kind %d", place, w, h, kind);
				check_any(name, pixels, w, h);
				check_colors(name, pixels, w, h, i % 2);
				check_plain(name, pixels, w, h);
			}
		free(pixels);
	}
}

/* An encoder that doesn't keep the colors of transparent pixels. All others stay, even if one can hardly see them. */
static void
check_hidden(int count)
{
	static const uint8_t alphas[] = { 0, 0, 1, 2, 254, 255, 255, 255 };
	uint32_t pixels[60 * 60], palette[300];
	Vp8l *const usual = encoder;
	encoder = vp8l_new(1, EFFORT_BALANCED);
	for (int k = 0; k < count; k++) {
		const int w = 1 + some(60), h = 1 + some(60), n = 1 + some(some(2) ? 12 : 300);
		for (int i = 0; i < n; i++)
			palette[i] = some(1 << 24) | (uint32_t) alphas[some(8)] << 24;
		for (int i = 0; i < w * h; i++) {
			pixels[i] = palette[some(n)];
			if (!(pixels[i] >> 24) && some(2))
				pixels[i] = some(1 << 24);
		}
		check_colors("hidden colors", pixels, w, h, k % 2);
	}
	vp8l_free(encoder);
	encoder = usual;
}

/* Two pictures get the same number, because the encoder counts from 1 again after 2^24 of them. The second one
 * must not find the colors of the first one. */
static void
check_many_pictures(void)
{
	enum { SIDE = 40 };
	uint32_t pixels[SIDE * SIDE];
	Vp8l *const usual = encoder;
	for (int search = 0; search < 2; search++) {
		encoder = vp8l_new(0, EFFORT_BALANCED);
		for (int k = 0; k < 2; k++) {
			for (int i = 0; i < SIDE * SIDE; i++)
				pixels[i] = 0xff000000 | (k ? 199 - i % 150 : i % 200) * 0x030507;
			check_colors("after 2^24 pictures", pixels, SIDE, SIDE, search);
			encoder->picture = 0xffffff;
		}
		vp8l_free(encoder);
	}
	encoder = usual;
}

/* Photos where each channel makes random steps from pixel to pixel */
static void
check_walks(void)
{
	enum { W = 640, H = 640 };
	uint32_t *const pixels = malloc(4 * W * H);
	/* Every eighth row has no steps. The estimate of the size only looks at some rows, so the file needs more
	 * room than planned, and the writer goes on in a larger buffer. */
	int c[4] = { 128, 128, 128, 255 };
	for (int i = 0; i < W * H; i++) {
		for (int k = 0; k < 3 && i / W % 8; k++)
			c[k] = abs(c[k] + (int) some(41) - 20) % 256;
		pixels[i] = 0xff000000 | c[0] | c[1] << 8 | c[2] << 16;
	}
	/* With the memory of an earlier picture, there would be enough room. */
	free(out.data);
	out = (Buffer) { 0 };
	check_any("a photo with calm rows", pixels, W, H);
	/* One pixel isn't opaque, in a row that the look at the picture leaves out. So the writer only finds it later, and has to
	 * begin again. At first the left half has a single color. The last picture has no calm tiles, which is another way. */
	for (int k = 0; k < 3; k++) {
		for (int i = 0; i < W * H; i++) {
			for (int j = 0; j < 3; j++)
				c[j] = abs(c[j] + (int) some(41) - 20) % 256;
			pixels[i] = 0xff000000 | (k < 2 && i % W < W / 2 ? 0x336699 : c[0] | c[1] << 8 | c[2] << 16);
		}
		pixels[(16 * 5 + 3) * W + (k ? W / 2 + 151 : 101)] = 0x64336699;
		check_any("a photo with a pixel that isn't opaque", pixels, W, H);
	}
	/* The colors of a pixel are near its left one, and far from the one above. Alpha has a large step, except for eight pixels
	 * in one of eight rows. Only there, the colors have larger steps. When the encoder counts how frequent each step is, it
	 * leaves out these rows. So it gives them long codes, and one of these pixels takes more than the 51 bits that the writer
	 * can add at once. The sides fit to the tiles: what fills one at the edge has no steps. */
	int now[3] = { 0 }, from = 0;
	uint32_t alpha = 0;
	for (int i = 0; i < W * H; i++) {
		const int x = i % W, y = i / W;
		from = x ? from : 8 + 4 * (int) some(W / 4 - 8);
		const int rare = y % 8 == 4 && x >= from && x < from + 8;
		alpha += rare ? 0 : 20 + some(216);
		for (int k = 0; k < 3; k++) {
			const int step = k == 1 ? rare ? 28 + (int) some(4) : 1 + (int) some(20) : rare ? 12 + (int) some(4) : 1 + (int) some(8);
			now[k] += now[k] > 12 || (now[k] >= -12 && some(2)) ? -step : step;
		}
		/* green, and what blue and red have more */
		const uint32_t far = y % 2 * 128, green = 64 + far + now[1];
		pixels[i] = alpha << 24 | ((green + far + now[2]) & 255) << 16 | (green & 255) << 8 | ((green + far + now[0]) & 255);
	}
	check_any("a photo with rare steps", pixels, W, H);
	free(pixels);
}

/* Where the color changes in a row, one pixel after the other */
static void
color_changes(void)
{
	uint32_t row[40];
	const int count = 1 + (int) some(16), often = (int[]) { 1, 2, 10 }[some(3)];
	uint32_t last = some(3), before = last, exact = 0;
	for (int i = 0; i < 40; i++)
		/* Every bit of a color counts. */
		row[i] = some(often) ? i ? row[i - 1] : last : last ^ 1u << some(32);
	for (int i = 0; i < count; i++) {
		exact |= (uint32_t) (row[i] != before) << i;
		before = row[i];
	}
	/* Behind the row, there can be anything. */
	const uint32_t found = last_changes(row, last, count);
	if (found != exact)
		fail("changes in %d pixels: %x, not %x", count, found, exact);
}

/* 64 colors with equal steps, for all steps up to 4. With one factor for all of them, some would need 60 looks in the table. */
static void
check_ramps(void)
{
	for (int ramp = 0; ramp < 9 * 9 * 9 * 9; ramp++) {
		const int step[4] = { ramp % 9 - 4, ramp / 9 % 9 - 4, ramp / 81 % 9 - 4, ramp / 729 - 4 };
		uint32_t pixels[128] = { 0 };
		for (int i = 0; i < 128; i++)
			for (int c = 0; c < 4; c++)
				pixels[i] |= (uint32_t) ((step[c] < 0 || (c == 3 && !step[c]) ? 255 : c == 3) + step[c] * (i * 37 % 64)) << 8 * c;
		check_colors("ramp", pixels, 64, 2, 0);
		out.size = 0;
		if (vp8l_colors(encoder, pixels, 64, 64, 2, 0, &out))
			fail("ramp %d: refused", ramp);
		int found = 0;
		for (unsigned i = 0; i < VP8L_SLOTS; i++)
			if (encoder->slots[i] >> 40 == encoder->picture) {
				const uint32_t color = encoder->slots[i] >> 8;
				found++;
				if ((i - color_place(color, encoder->factor, 10)) % VP8L_SLOTS >= FAR_PLACE || encoder->colors[encoder->slots[i] & 255] != color)
					fail("ramp %d: a color is far from its place, or has another index", ramp);
			}
		if (found != encoder->count)
			fail("ramp %d: %d colors instead of %d", ramp, found, encoder->count);
	}
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 3000);
	encoder = vp8l_new(0, EFFORT_BALANCED);
	for (int i = 0; i < 20 * n; i++)
		color_changes();
	for (int i = 0; i < n; i++) {
		/* From 160,000 or 250,000 pixels on, the search for copies depends on the time. */
		const int large = !some(20), huge = !some(300), w = 1 + some(huge ? 1000 : large ? 700 : 40), h = 1 + some(huge ? 900 : large ? 90 : 40);
		const int alpha = some(2), search = some(2);
		encoder->effort = i % 3;
		/* Also with less time than usual, with more and without a limit */
		encoder->took = (Took) { some(3) * some(4), 0.00002f * some(8), (const float[]) { 0, -0.9f, 4, INFINITY }[i / 3 % 4] };
		char name[100];
		snprintf(name, sizeof(name), "picture %d, %dx%d, %s%s", i, w, h, alpha ? "alpha" : "colors", search ? ", search" : "");
		uint32_t *const pixels = malloc((size_t) w * h * 4);
		draw(pixels, w, h, alpha);
		if (alpha) {
			uint8_t *const plane = malloc((size_t) w * h);
			for (int k = 0; k < w * h; k++)
				plane[k] = pixels[k];
			check_alpha(name, plane, w, h, search);
			check_again(name, plane, w, h);
			free(plane);
		}
		else
			check_colors(name, pixels, w, h, search);
		check_any(name, pixels, w, h);
		check_plain(name, pixels, w, h);
		if (!some(4)) {
			snprintf(name, sizeof(name), "picture %d, %dx%d, one pixel isn't opaque%s", i, w, h, search ? ", search" : "");
			one_pixel(pixels, w, h, some(PLACES));
			check_colors(name, pixels, w, h, search);
			check_any(name, pixels, w, h);
			check_plain(name, pixels, w, h);
		}
		free(pixels);
	}
	check_long_codes();
	check_ramps();
	check_noise();
	check_few_pixels();
	check_far_matches();
	check_photos(n / 20 + 10);
	check_large(n / 100 + 5);
	check_narrow_repeats();
	check_drawings();
	check_icons();
	check_steps();
	check_tiles();
	check_patterns();
	check_gradients(n / 20);
	check_alpha_gradients(n / 100);
	check_sums();
	check_single_pixels();
	check_hidden(n / 5);
	check_many_pictures();
	check_walks();
	vp8l_free(encoder);
	free(out.data);
	if (!direct || !apart)
		fail("%ld files with colors instead of a table, and %ld with a byte for each index", direct, apart);
	printf("lossless: %ld pictures (%ld without their table, %ld with a byte for each index), %ld with too many colors, %ld with any number of colors, %ld larger than in the simple way, %ld alpha planes (%ld raw, %ld filtered, %ld shorter with another try, %ld not), %ld in the simple way with up to %ld bytes more than the pixels\n",
		colors, direct, apart, refused, any, larger, planes, raw_planes, filtered_planes, shorter, stayed, plain, most_extra);
	return finish();
}
