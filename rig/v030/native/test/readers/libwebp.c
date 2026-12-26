/* libwebp's decoder for WebP files, and its encoder with all settings. libwebp.mjs calls these functions. */
#include <emscripten.h>
#include <stdlib.h>
#include <string.h>
#include <webp/decode.h>
#include <webp/encode.h>

/* What each function returns: the size of a picture, and some bytes */
typedef struct {
	int w, h, size;
	uint8_t bytes[];
} Block;

static Block *
block(int w, int h, int size)
{
	Block *const b = malloc(sizeof(Block) + size);
	*b = (Block) { w, h, size };
	return b;
}

/* The pixels of a file as RGBA, or NULL */
EMSCRIPTEN_KEEPALIVE Block *
pixels_of(const uint8_t *file, int length)
{
	int w, h;
	uint8_t *const pixels = WebPDecodeRGBA(file, length, &w, &h);
	if (!pixels)
		return NULL;
	Block *const b = block(w, h, 4 * w * h);
	memcpy(b->bytes, pixels, b->size);
	WebPFree(pixels);
	return b;
}

/* The planes of a lossy file, without gaps between rows, or NULL */
EMSCRIPTEN_KEEPALIVE Block *
planes_of(const uint8_t *file, int length)
{
	int w, h, stride, color_stride;
	uint8_t *u, *v, *const y = WebPDecodeYUV(file, length, &w, &h, &u, &v, &stride, &color_stride);
	if (!y)
		return NULL;
	const int across = (w + 1) / 2, down = (h + 1) / 2;
	Block *const b = block(w, h, w * h + 2 * across * down);
	uint8_t *out = b->bytes;
	for (int i = 0; i < h; i++, out += w)
		memcpy(out, y + i * stride, w);
	for (int i = 0; i < 2 * down; i++, out += across)
		memcpy(out, (i < down ? u : v) + i % down * color_stride, across);
	WebPFree(y);
	return b;
}

/* A lossy file from RGB pixels, or NULL */
EMSCRIPTEN_KEEPALIVE Block *
file_of(const uint8_t *rgb, int w, int h, int quality, int method, int segments, int sns_strength, int filter_strength, int filter_sharpness,
	int filter_type, int autofilter, int partitions, int low_memory, int preprocessing, int partition_limit, int pass)
{
	WebPConfig c;
	WebPPicture picture;
	WebPMemoryWriter out;
	Block *b = NULL;
	if (!WebPConfigInit(&c) || !WebPPictureInit(&picture))
		return NULL;
	c.quality = quality;
	c.method = method;
	c.segments = segments;
	c.sns_strength = sns_strength;
	c.filter_strength = filter_strength;
	c.filter_sharpness = filter_sharpness;
	c.filter_type = filter_type;
	c.autofilter = autofilter;
	c.partitions = partitions;
	c.low_memory = low_memory;
	c.preprocessing = preprocessing;
	c.partition_limit = partition_limit;
	c.pass = pass;
	picture.width = w;
	picture.height = h;
	picture.writer = WebPMemoryWrite;
	picture.custom_ptr = &out;
	WebPMemoryWriterInit(&out);
	if (WebPValidateConfig(&c) && WebPPictureImportRGB(&picture, rgb, 3 * w) && WebPEncode(&c, &picture)) {
		b = block(w, h, out.size);
		memcpy(b->bytes, out.mem, out.size);
	}
	WebPPictureFree(&picture);
	WebPMemoryWriterClear(&out);
	return b;
}
