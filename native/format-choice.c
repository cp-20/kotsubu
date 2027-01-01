#include "format-choice.h"
#include "bytes.h"
#include <string.h>

enum { TINY_PHOTO = 4096, TINY_DRAWING = 8192, MOST_SIDE = 8192 };

/* ---- The size of the source ---- */

/* The frame header of a JPEG file. Its other parts say how long they are. */
static Sides
look_at_jpeg(const uint8_t *p, size_t n)
{
	size_t at = 2;
	while (at + 9 <= n && p[at] == 0xff) LOOP(writes(at) lessens(n + 65537 - at)) {
		const int marker = p[at + 1];
		if (marker == 0xff) {
			at++;
			continue;
		}
		/* C0 to CF, without the tables C4 and CC, and C8, which nobody uses */
		if (marker >= 0xc0 && marker <= 0xcf && marker != 0xc4 && marker != 0xc8 && marker != 0xcc)
			return (Sides) { p[at + 7] << 8 | p[at + 8], p[at + 5] << 8 | p[at + 6] };
		at += 2 + (p[at + 2] << 8 | p[at + 3]);
	}
	return (Sides) { 0 };
}

static Sides
look_at_webp(const uint8_t *p, size_t n)
{
	if (n < 30)
		return (Sides) { 0 };
	if (!memcmp(p + 12, "VP8X", 4))
		return (Sides) { (p[24] | p[25] << 8 | p[26] << 16) + 1, (p[27] | p[28] << 8 | p[29] << 16) + 1 };
	if (!memcmp(p + 12, "VP8L", 4)) {
		const unsigned bits = little32(p + 21);
		return (Sides) { (bits & 0x3fff) + 1, (bits >> 14 & 0x3fff) + 1 };
	}
	return (Sides) { little16(p + 26) & 0x3fff, little16(p + 28) & 0x3fff };
}

Sides
first_look(const uint8_t *p, size_t n)
{
	Sides s = { 0 };
	if (n >= 24 && p[0] == 0x89)
		s = (Sides) { big32(p + 16), big32(p + 20) };
	else if (n >= 2 && p[0] == 0xff && p[1] == 0xd8)
		s = look_at_jpeg(p, n);
	else if (n >= 12 && !memcmp(p, "RIFF", 4))
		s = look_at_webp(p, n);
	/* The readers refuse all others. */
	return s.w >= 1 && s.h >= 1 && s.w <= MOST_SIDE && s.h <= MOST_SIDE ? s : (Sides) { 0 };
}

/* ---- The time ---- */

/* What one conversion takes: some milliseconds, and more for each 100,000 bytes and each million pixels of the source, and for
 * each million pixels of the result. The numbers are for workerd on an AMD EPYC 9V74, from 370 pictures in up to four sizes. For 8
 * of 10 pictures, they are between 0.65 and 1.45 times the real time. Some of the time for AVIF was measured in Node.js there, with 60
 * pictures. Cloudflare takes about twice as long, see docs/limits.md. */
typedef struct {
	float all, bytes, source, result;
} Price;
typedef struct {
	int type;                    /* the first byte of the source */
	Price webp, avif;
} Prices;
static const Prices prices[] = {
	{ 0xff, { 0.9f, 0.38f, 0.12f, 15 }, { 1.1f, 0.39f, 0.1f, 28.5f } },
	{ 0x89, { 1.2f, 0.84f, 0.5f, 7.5f }, { 1.4f, 0.79f, 0.59f, 20.5f } },
	{ 'R', { 1.6f, 5.3f, 0.5f, 6.7f }, { 2, 4.7f, 1.1f, 21.5f } },
};
/* 10 ms on Cloudflare are 5 here. If a WebP file won't be ready in time either, nothing helps, so the smaller file is better. The
 * estimates are rough, so WebP has to have some time left. Then 16 of 23 pictures that become WebP for this reason need it. With 5
 * instead of 4, it's 31 of 83, and the files of all pictures together are 0.8 % larger. */
#define ENOUGH_TIME 5
#define SURE_TIME 4

static float
milliseconds(const Price *p, float bytes, float source, float result)
{
	return p->all + p->bytes * bytes / 1e5f + (p->source * source + p->result * result) / 1e6f;
}

int
must_hurry(int type, size_t length, Sides s, int bound_w, int bound_h, float more)
{
	if (!s.w)
		return 0;
	const float w = s.w, h = s.h;
	float scale = 1;
	if (bound_w && bound_w < scale * w)
		scale = bound_w / w;
	if (bound_h && bound_h < scale * h)
		scale = bound_h / h;
	for (size_t i = 0; i < sizeof(prices) / sizeof(*prices); i++)
		if (prices[i].type == type)
			return milliseconds(&prices[i].avif, length, w * h, w * h * scale * scale) > ENOUGH_TIME * TIMES_USUAL(more) &&
				milliseconds(&prices[i].webp, length, w * h, w * h * scale * scale) <= SURE_TIME * TIMES_USUAL(more);
	return 0;
}

int
drawing_must_hurry(uint64_t work, uint64_t rows, Sides result, float more)
{
	/* The pixels alone don't tell how long drawing took. Fitted to 118 SVG files with 700 to 1600 pixels: for others, this is on
	 * the wrong side of SURE_TIME for 38 of 412 results, and with only the pixels it was for 179. */
	const float pixels = (float) result.w * result.h, webp = 0.8f + (0.14f * work + 300 * rows + 1.7f * pixels) / 1e6f;
	return webp + 9 * pixels / 1e6f > ENOUGH_TIME * TIMES_USUAL(more) && webp <= SURE_TIME * TIMES_USUAL(more);
}

Took
time_for_file(int type, size_t length, Sides source, Sides result)
{
	/* Making the result smaller, and looking at it. Fitted to 260 screenshots, icons and charts */
	Price p = { 0, 0, 0, 1.73f };
	for (size_t i = 0; i < sizeof(prices) / sizeof(*prices); i++)
		if (prices[i].type == type)
			p.bytes = prices[i].webp.bytes, p.source = prices[i].webp.source;
	if (type && !p.source)
		return (Took) { 0 };
	return (Took) { .ms = milliseconds(&p, length, (float) source.w * source.h, (float) result.w * result.h), .each = 0.000019f };
}

Took
time_for_drawing(uint64_t work, uint64_t rows, Sides result)
{
	/* Fitted to 118 drawings with 700 to 1600 pixels. For 90 % of others that take less than 6 ms, this is
	 * between 0.6 ms too little and 0.5 ms too much. New pixels are edges, which somebody has to draw. */
	return (Took) { .ms = 0.09f + (0.135f * work + 177 * rows + 0.96f * result.w * result.h) / 1e6f, .each = 0.00015f };
}

/* Only for the file. For 118 results of drawings, screenshots and charts, and 516 on slower machines of the same kind */
static float
time_for_avif(int type, int area)
{
	return type == '<' ? 0.9f + 12.5f * area / 1e6f : 0.8f + 14 * area / 1e6f;
}

static float
time_for_lossless(int area, float bytes)
{
	return 0.3f + 1.5f * area / 1e6f + 6.3e-5f * bytes;
}

int
avif_is_late(int type, Took took, int area, float lossless)
{
	const float room = ENOUGH_TIME * TIMES_USUAL(took.more);
	return took.ms > 0 && took.ms + time_for_avif(type, area) > room && took.ms + time_for_lossless(area, lossless) < room;
}

/* These pixels take less than 0.1 ms. */
#define SMALL_PAGE (128 * 128)

int
has_time_for_blank(Took took, int w, int h)
{
	const float area = (float) w * h;
	/* What is left of the lossy file, and pixels from its planes for a lossless one: from 5 empty pages with 200 to 1000 pixels in width. Only the
	 * second part is new, and takes 5 ms for a million pixels. A page that was in time before never gets late: all below the limit
	 * took at most 3.2 ms. A small picture doesn't take long in any case, so its file doesn't depend on how many bytes the source has. */
	return area <= SMALL_PAGE || took.more == INFINITY || (took.ms > 0 && took.ms + 0.5f + 6.7f * area / 1e6f < TIME_LIMIT * TIMES_USUAL(took.more));
}

int
has_time_for_files(int type, Took took, int area, float lossless, int files)
{
	return !(took.ms > 0) || took.ms + time_for_avif(type, area) + files * time_for_lossless(area, lossless) < ENOUGH_TIME * TIMES_USUAL(took.more);
}

int
is_tiny(int type, int w, int h)
{
	return (int64_t) w * h <= (type == 0xff ? TINY_PHOTO : TINY_DRAWING);
}
