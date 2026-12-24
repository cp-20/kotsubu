#include "tiff-samples.h"
#include <math.h>
#include <string.h>
#include "bytes.h"
#include "simd.h"

size_t
tiff_line_bytes(const Tiff *t)
{
	return (size_t) t->part_w * tiff_step(t) * (t->colors == TIFF_LAB && t->bits == 16 ? 2 : 1);
}

/* ---- Samples with less than eight bits ---- */

/* Each row begins with a new byte. */
static void
unpack(const uint8_t *in, uint8_t *out, int count, int bits, int scale)
{
	const int last = (1 << bits) - 1, each = 8 / bits;
	for (int i = 0; i < count; i++)
		out[i] = (in[i / each] >> (8 - bits - i % each * bits) & last) * scale;
}

/* ---- Horizontal differences ---- */

/* The numbers at the same place of each pixel form a chain. */
static void
add_bytes(const uint8_t *in, uint8_t *out, int count, int step)
{
	memcpy(out, in, step);
	for (int i = step; i < count; i++)
		out[i] = in[i] + out[i - step];
}

static void
add_words(uint16_t *line, int count, int step)
{
	for (int i = step; i < count; i++)
		line[i] += line[i - step];
}

static void
add_longs(uint32_t *line, int count, int step)
{
	for (int i = step; i < count; i++)
		line[i] += line[i - step];
}

/* ---- 16 bits ---- */

/* The nearest of 256 levels: v / 257, rounded */
INLINE vec
narrowed(vec v)
{
	const vec half = wasm_u16x8_add_sat(v, SPLAT16(128));
	return wasm_u16x8_shr(wasm_i16x8_sub(half, wasm_u16x8_shr(half, 8)), 8);
}

#define SWAP16 KEPT8(1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14)

static void
narrow_words(const uint8_t *in, uint8_t *out, int count, int big)
{
	const vec order = big ? SWAP16 : KEPT8(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
	int i = 0;
	for (; i + 16 <= count; i += 16)
		wasm_v128_store(out + i, wasm_u8x16_narrow_i16x8(narrowed(wasm_i8x16_swizzle(wasm_v128_load(in + 2 * i), order)),
			narrowed(wasm_i8x16_swizzle(wasm_v128_load(in + 2 * i + 16), order))));
	for (; i < count; i++) {
		const unsigned v = big ? big16(in + 2 * i) : little16(in + 2 * i);
		out[i] = (v + 128) / 257;
	}
}

static void
order_words(const uint8_t *in, uint16_t *out, int count, int big)
{
	for (int i = 0; i < count; i++)
		out[i] = big ? big16(in + 2 * i) : little16(in + 2 * i);
}

/* ---- Floating point ---- */

static uint8_t
real_level(float v)
{
	return !(v > 0) ? 0 : v >= 1 ? 255 : (uint8_t) (255 * v + 0.5f);
}

static void
narrow_reals(const uint32_t *in, uint8_t *out, int count)
{
	for (int i = 0; i < count; i++) {
		float v;
		memcpy(&v, in + i, 4);
		out[i] = real_level(v);
	}
}

/* Technical note 3: the highest bytes of all numbers of a row come first, then the next ones.
 * All of them together are differences of bytes. */
static void
join_reals(const uint8_t *in, uint32_t *out, int count, int step)
{
	uint8_t *const line = (uint8_t *) out + 4 * (size_t) count;
	add_bytes(in, line, 4 * count, step);
	for (int i = 0; i < count; i++)
		out[i] = (uint32_t) line[i] << 24 | line[count + i] << 16 | line[2 * count + i] << 8 | line[3 * count + i];
}

/* ---- All of them ---- */

static int
prediction(const Tiff *t)
{
	return t->compression == TIFF_LZW || t->compression == TIFF_DEFLATE || t->compression == TIFF_OLD_DEFLATE ? t->predictor : 1;
}

const uint8_t *
tiff_shared_samples(const Tiff *t, const uint8_t *raw, uint8_t *line, size_t bytes, size_t *at)
{
	enum { STEP_BYTES = 3 };
	if (prediction(t) == 1)
		return raw;
	const size_t length = t->tiled ? 3 * (size_t) t->part_w : bytes / t->down_y;
	const uint8_t *const last = line + bytes - STEP_BYTES;
	for (size_t i = 0; i < bytes; i++, ++*at) {
		if (*at == length)
			*at = 0;
		line[i] = raw[i] + (*at < STEP_BYTES ? 0 : i < STEP_BYTES ? last[i] : line[i - STEP_BYTES]);
	}
	return line;
}

const uint8_t *
tiff_samples(const Tiff *t, const uint8_t *raw, uint8_t *line)
{
	const int step = tiff_step(t), count = t->part_w * step;
	const int predicted = prediction(t);
	if (t->bits == 8) {
		if (predicted == 1)
			return raw;
		add_bytes(raw, line, count, step);
		return line;
	}
	if (t->bits < 8) {
		unpack(raw, line, count, t->bits, t->colors == TIFF_PALETTE ? 1 : 255 / ((1 << t->bits) - 1));
		return line;
	}
	/* Wide samples are at the end of the line first. The narrow ones never get in front of
	 * what is left of them. */
	if (t->bits == 16) {
		const int wide = t->colors == TIFF_LAB;
		if (predicted == 1 && !wide) {
			narrow_words(raw, line, count, t->big);
			return line;
		}
		uint16_t *const words = (uint16_t *) line;
		order_words(raw, words, count, t->big);
		if (predicted != 1)
			add_words(words, count, step);
		if (!wide)
			narrow_words(line, line, count, 0);
		return line;
	}
	uint32_t *const longs = (uint32_t *) line;
	if (predicted == 3)
		join_reals(raw, longs, count, step);
	else
		for (int i = 0; i < count; i++)
			longs[i] = t->big ? big32(raw + 4 * i) : little32(raw + 4 * i);
	if (predicted == 2)
		add_longs(longs, count, step);
	narrow_reals(longs, line, count);
	return line;
}

/* ---- PixarLog ---- */

/* The numbers from 0 to 2047 begin with a line up to a factor of e, and go on with powers of about
 * 1.004. 1250 is white. Files with 16 bits or floating point have more precise colors, but what
 * they would become with eight bits is all that matters. */
void
tiff_pixar_table(const Tiff *t, uint8_t table[2048])
{
	const int linear = (int) (1 / log(1.004));
	const double c = 1.0 / linear, b = exp(-c * 1250), rise = b * c * exp(1);
	for (int i = 0; i < 2048; i++) {
		const float v = i < linear ? i * rise : b * exp(c * i);
		if (t->real)
			table[i] = real_level(v);
		else {
			const double most = t->bits == 16 ? 65535 : 255, level = (double) v * most + 0.5;
			const unsigned whole = level > most ? most : (unsigned) level;
			table[i] = t->bits == 16 ? (whole + 128) / 257 : whole;
		}
	}
}

void
tiff_pixar_samples(const Tiff *t, const uint8_t table[2048], const uint8_t *raw, uint8_t *line, size_t *at)
{
	const int step = tiff_step(t), count = t->part_w * step;
	/* The sums of the differences, behind the samples */
	uint16_t *const words = (uint16_t *) (line + ((count + 15) & ~15));
	const uint16_t *const last = words + count - step;
	/* libtiff counts the pixels of tiles as if they were rows of the picture. But it can't
	 * write tiles that are wider. */
	const size_t length = (size_t) (t->part_w < t->w ? t->w : t->part_w) * step;
	for (int i = 0; i < count; i++, ++*at) {
		const unsigned v = t->big ? big16(raw + 2 * i) : little16(raw + 2 * i);
		if (*at == length)
			*at = 0;
		words[i] = v + (*at < (size_t) step ? 0 : i < step ? last[i] : words[i - step]);
		line[i] = table[words[i] & 2047];
	}
}
