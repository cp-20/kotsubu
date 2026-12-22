/* Check the actual ALPH bitstream with the independent libwebp decoder.
 * Retain the VP8 payload of an opaque picture and attach the ALPH chunk
 * explicitly, so a generic encoder fallback cannot hide errors. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <webp/encode.h>
#include <webp/decode.h>

extern int live_alpha(const uint8_t *, int, int, uint8_t **, size_t *);

static void
word(uint8_t *p, unsigned n)
{
	for (int i = 0; i < 4; i++)
		p[i] = (uint8_t) (n >> (8 * i));
}

static unsigned seed = 328571, compressed = 0, stored = 0;
static uint8_t plane[65536], rgb[65536 * 3];

static void
check(int w, int h)
{
	const int n = w * h;
	uint8_t *base = NULL;
	size_t vp8 = WebPEncodeRGB(rgb, w, h, w * 3, 70, &base);
	assert(n > 0 && n <= 65536 && vp8 > 20 && !memcmp(base + 12, "VP8 ", 4));
	for (int mode = 0; mode < 11; mode++) {
		for (int i = 0; i < n; i++) {
			seed = seed * 1664525u + 1013904223u;
			unsigned color;
			switch (mode) {
			case 0: color = 0; break;
			case 1: color = 255; break;
			case 2: color = (i / w) & 1 ? 0 : 255; break;
			case 3: color = (i % w) * 255 / w; break;
			case 4: color = i == n / 2 ? 33 : 255; break;
			case 5: color = i % 251; break;
			case 6: color = seed >> 24; break;
			case 7: color = (seed >> 31) * 255; break;
			case 8: color = i < w || seed % 51 == 0 ? seed >> 24 : plane[i-w]; break;
			case 9: color = i / 4095; break;
			default: color = (i / 23) ^ (i / 7);
			}
			plane[i] = (uint8_t) color;
		}
		uint8_t *data = NULL;
		size_t length = 0;
		assert(live_alpha(plane, w, h, &data, &length));
		assert(length >= 2 && length <= (size_t) n + 1);
		assert(data[0] <= 1);
		if (data[0]) compressed++; else stored++;

		size_t start = 38 + length + (length & 1);
		size_t bytes = start + vp8 - 12;
		uint8_t *picture = calloc(1, bytes);
		assert(picture);
		memcpy(picture, "RIFF", 4);
		word(picture + 4, bytes - 8);
		memcpy(picture + 8, "WEBPVP8X", 8);
		word(picture + 16, 10);
		picture[20] = 16;
		word(picture + 24, w - 1);
		word(picture + 27, h - 1);
		memcpy(picture + 30, "ALPH", 4);
		word(picture + 34, length);
		memcpy(picture + 38, data, length);
		memcpy(picture + start, base + 12, vp8 - 12);

		int width = 0, height = 0;
		uint8_t *out = WebPDecodeRGBA(picture, bytes, &width, &height);
		assert(out && w == width && h == height);
		for (int i = 0; i < n; i++)
			assert(out[4 * i + 3] == plane[i]);
		WebPFree(out);
		WebPFree(data);
		free(picture);
	}
	WebPFree(base);
}

int
main(void)
{
	for (int w = 1; w <= 256; w++)
		check(w, 1 + ((w * 137) % 31));
	const int sides[] = { 1, 2, 3, 4, 15, 16, 17, 31, 32, 63, 64,
		65, 127, 128, 129, 255, 256, 257, 4094, 4095, 4096, 4097, 16383 };
	for (size_t i = 0; i < sizeof(sides) / sizeof(*sides); i++) {
		int k = sides[i];
		check(k, 1);
		check(1, k);
		if (k >= 5) check(k, 65536 / k);
	}
	uint8_t *data = NULL;
	size_t length = 0;
	assert(!live_alpha(plane, 257, 256, &data, &length));
	assert(!live_alpha(plane, 0, 0, &data, &length));
	assert(compressed && stored);
	printf("ALPH round trips with exact opacity: %u compressed, %u raw\n",
		compressed, stored);
	return 0;
}
