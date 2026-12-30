#include "tiff-samples.h"
#include <math.h>
#include <string.h>
#include "bytes.h"
#include "simd.h"

/* ---- Samples with less than eight bits ---- */

/* Each row begins with a new byte. This writes whole vectors. */
static void
unpack(const uint8_t *in, uint8_t *out, int count, int bits, int scale)
PROMISE(
	needs((bits == 1 || bits == 2 || bits == 4) && count >= 1 && count <= TIFF_MOST_LINE && scale >= 0 && scale <= 255)
	needs(object(in, TIFF_SAMPLE_BYTES(bits, count) + 16) && object(out, count + 16))
	writes(whole(out))
)
{
	const vec most = wasm_i8x16_splat((1 << bits) - 1), scales = wasm_i16x8_splat(scale);
	if (bits == 1) {
		const vec places = KEPT8(0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1);
		const vec bit = KEPT8(-128, 64, 32, 16, 8, 4, 2, 1, -128, 64, 32, 16, 8, 4, 2, 1), set = wasm_i8x16_splat(scale);
		for (int i = 0; i < count; i += 16)
		LOOP(writes(i, whole(out)) keeps(i >= 0 && i < count + 16) lessens(count + 16 - i))
		{
			const vec v = wasm_i8x16_swizzle(wasm_v128_load16_splat(in + i / 8), places);
			wasm_v128_store(out + i, wasm_v128_and(wasm_i8x16_eq(wasm_v128_and(v, bit), bit), set));
		}
		return;
	}
	for (int i = 0; i < count; i += 16)
	LOOP(writes(i, whole(out)) keeps(i >= 0 && i < count + 16) lessens(count + 16 - i))
	{
		vec v = wasm_v128_load64_zero(in + i * bits / 8);
		/* Two samples per byte, or first four of them */
		if (bits == 2)
			v = zip_low8(wasm_u16x8_shr(v, 4), v);
		v = zip_low8(wasm_u16x8_shr(v, bits), v);
		v = wasm_v128_and(v, most);
		wasm_v128_store(out + i, wasm_i16x8_mul(v, scales));
	}
}

/* ---- Horizontal differences ---- */

/* Section 14: differences wrap at the depth of a sample, even if several share
 * a byte. After unpacking, the wrap is scaled just like the samples. */
static void
sum_packed(uint8_t *line, int count, int step, int range)
{
	WIDE_LOOP
	for (int i = step; i < count; i++)
	COUNTS(i, count, whole(line))
	{
		const int v = line[i] + line[i - step];
		line[i] = v >= range ? v - range : v;
	}
}

/* A vector whose bytes are k places later, behind zeros */
#define LATER(v, k) wasm_i8x16_shuffle(wasm_i64x2_const_splat(0), v, 16 - (k), 17 - (k), 18 - (k), 19 - (k), 20 - (k), 21 - (k), \
	22 - (k), 23 - (k), 24 - (k), 25 - (k), 26 - (k), 27 - (k), 28 - (k), 29 - (k), 30 - (k), 31 - (k))

/* The sums within a vector of whole pixels */
INLINE vec
sum_pixels(vec v, const int step)
{
	if (step == 1) {
		v = wasm_i8x16_add(v, LATER(v, 1));
		v = wasm_i8x16_add(v, LATER(v, 2));
	}
	if (step == 3) {
		v = wasm_i8x16_add(v, LATER(v, 3));
		return wasm_i8x16_add(v, LATER(v, 6));
	}
	v = wasm_i8x16_add(v, LATER(v, 4));
	return wasm_i8x16_add(v, LATER(v, 8));
}

#define BYTES_SUMMED(in, out, count, step) PROMISE( \
	needs(count >= 1 && count <= 4 * TIFF_MOST_ROW && step >= 1 && step <= count) \
	needs(object(in, count + 16) && object(out, count + 16)) \
	writes(whole(out)) \
)

/* The vectors can end behind the row. `last` has the places of the last pixel, again and again. Each sum depends on the one before,
 * so four vectors are added up on their own first. Then the CPU only has to wait once for all of them. */
INLINE void
sum_vectors(const uint8_t *in, uint8_t *out, int count, const int step, vec last)
BYTES_SUMMED(in, out, count, step)
{
	const int size = step == 3 ? 12 : 16;
	vec sum = wasm_i64x2_const_splat(0);
	int i = 0;
	for (; i + 4 * size <= count; i += 4 * size)
	LOOP(writes(i, sum, whole(out)) keeps(i >= 0 && i <= count && i % size == 0) lessens(count - i))
	{
		const vec before = pick(sum, last), a = sum_pixels(wasm_v128_load(in + i), step);
		const vec b = wasm_i8x16_add(sum_pixels(wasm_v128_load(in + i + size), step), pick(a, last));
		const vec c = wasm_i8x16_add(sum_pixels(wasm_v128_load(in + i + 2 * size), step), pick(b, last));
		const vec d = wasm_i8x16_add(sum_pixels(wasm_v128_load(in + i + 3 * size), step), pick(c, last));
		/* With 12 bytes, a vector ends where the next one is, so the order matters. */
		wasm_v128_store(out + i, wasm_i8x16_add(a, before));
		wasm_v128_store(out + i + size, wasm_i8x16_add(b, before));
		wasm_v128_store(out + i + 2 * size, wasm_i8x16_add(c, before));
		wasm_v128_store(out + i + 3 * size, sum = wasm_i8x16_add(d, before));
	}
	for (; i < count; i += size)
	LOOP(writes(i, sum, whole(out)) keeps(i >= 0 && i < count + size && i % size == 0) lessens(count + size - i))
		wasm_v128_store(out + i, sum = wasm_i8x16_add(sum_pixels(wasm_v128_load(in + i), step), pick(sum, last)));
}

/* The numbers at the same place of each pixel form a chain. The usual pixels fit into a vector
 * several times. */
static void
sum_bytes(const uint8_t *in, uint8_t *out, int count, int step)
BYTES_SUMMED(in, out, count, step)
{
	if (step == 1)
		sum_vectors(in, out, count, 1, SPLAT8(15));
	else if (step == 3)
		sum_vectors(in, out, count, 3, KEPT8(9, 10, 11, 9, 10, 11, 9, 10, 11, 9, 10, 11, -1, -1, -1, -1));
	else if (step == 4)
		sum_vectors(in, out, count, 4, KEPT8(12, 13, 14, 15, 12, 13, 14, 15, 12, 13, 14, 15, 12, 13, 14, 15));
	else {
		memcpy(out, in, step);
		WIDE_LOOP
		for (int i = step; i < count; i++)
		COUNTS(i, count, whole(out))
			out[i] = in[i] + out[i - step];
	}
}

#define SWAP16 KEPT8(1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14)
#define SAME KEPT8(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15)

/* Also put the bytes of the words in order. */
static void
sum_words(const uint8_t *in, uint16_t *out, int count, int step, int big)
PROMISE(
	needs(count >= 1 && count <= TIFF_MOST_ROW / 2 && step >= 1)
	needs(object(in, 2 * count + 16) && object(out, 2 * count + 16))
	writes(whole(out))
)
{
	const vec order = big ? SWAP16 : SAME;
	vec sum = wasm_i64x2_const_splat(0);
#define WORDS() wasm_i8x16_swizzle(wasm_v128_load(in + 2 * i), order)
	if (step == 1) {
		for (int i = 0; i < count; i += 8)
		LOOP(writes(i, sum, whole(out)) keeps(i >= 0 && i < count + 8) lessens(count + 8 - i))
		{
			vec v = WORDS();
			v = wasm_i16x8_add(v, LATER(v, 2));
			v = wasm_i16x8_add(v, LATER(v, 4));
			v = wasm_i16x8_add(v, LATER(v, 8));
			v = wasm_i16x8_add(v, wasm_i16x8_shuffle(sum, sum, 7, 7, 7, 7, 7, 7, 7, 7));
			wasm_v128_store(out + i, sum = v);
		}
	}
	else if (step == 3) {
		const vec last = KEPT8(6, 7, 8, 9, 10, 11, 6, 7, 8, 9, 10, 11, -1, -1, -1, -1);
		for (int i = 0; i < count; i += 6)
		LOOP(writes(i, sum, whole(out)) keeps(i >= 0 && i < count + 6) lessens(count + 6 - i))
		{
			vec v = WORDS();
			v = wasm_i16x8_add(v, LATER(v, 6));
			v = wasm_i16x8_add(v, wasm_i8x16_swizzle(sum, last));
			wasm_v128_store(out + i, sum = v);
		}
	}
	else if (step == 4) {
		for (int i = 0; i < count; i += 8)
		LOOP(writes(i, sum, whole(out)) keeps(i >= 0 && i < count + 8) lessens(count + 8 - i))
		{
			vec v = WORDS();
			v = wasm_i16x8_add(v, LATER(v, 8));
			v = wasm_i16x8_add(v, wasm_i64x2_shuffle(sum, sum, 1, 1));
			wasm_v128_store(out + i, sum = v);
		}
	}
	else
		for (int i = 0; i < count; i++)
		COUNTS(i, count, whole(out))
			out[i] = (big ? big16(in + 2 * i) : little16(in + 2 * i)) + (i < step ? 0 : out[i - step]);
#undef WORDS
}

static void
sum_longs(uint32_t *line, int count, int step)
{
	WIDE_LOOP
	for (int i = step; i < count; i++)
	COUNTS(i, count, whole(line))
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

/* This reads and writes whole vectors, but never writes in front of what it reads. */
static void
narrow_words(const uint8_t *in, uint8_t *out, int count, int big)
{
	const vec order = big ? SWAP16 : SAME;
	for (int i = 0; i < count; i += 16)
	LOOP(writes(i, whole(out)) keeps(i >= 0 && i < count + 16) lessens(count + 16 - i))
	{
		const vec a = wasm_i8x16_swizzle(wasm_v128_load(in + 2 * i), order), b = wasm_i8x16_swizzle(wasm_v128_load(in + 2 * i + 16), order);
		wasm_v128_store(out + i, wasm_u8x16_narrow_i16x8(narrowed(a), narrowed(b)));
	}
}

static void
order_words(const uint8_t *in, uint16_t *out, int count, int big)
{
	WIDE_LOOP
	for (int i = 0; i < count; i++)
	COUNTS(i, count, whole(out))
		out[i] = big ? big16(in + 2 * i) : little16(in + 2 * i);
}

/* ---- Floating point ---- */

static uint8_t
real_level(float v)
{
	return !(v > 0) ? 0 : v >= 1 ? 255 : (uint8_t) (255 * v + 0.5f);
}

/* From 0 to the last level. Everything below 0 and what isn't a number becomes 0. */
INLINE vec
real_levels(vec v, vec last)
{
	const vec one = SPLATF(1);
	v = wasm_v128_and(v, wasm_f32x4_gt(v, wasm_i64x2_const_splat(0)));
	v = wasm_v128_bitselect(v, one, wasm_f32x4_lt(v, one));
	return wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(wasm_f32x4_mul(v, last), SPLATF(0.5f)));
}

static void
narrow_reals(const uint32_t *in, uint8_t *out, int count)
{
	const vec last = SPLATF(255);
	for (int i = 0; i < count; i += 16)
	LOOP(writes(i, whole(out)) keeps(i >= 0 && i < count + 16) lessens(count + 16 - i))
	{
		const vec a = wasm_i16x8_narrow_i32x4(real_levels(wasm_v128_load(in + i), last), real_levels(wasm_v128_load(in + i + 4), last));
		const vec b = wasm_i16x8_narrow_i32x4(real_levels(wasm_v128_load(in + i + 8), last), real_levels(wasm_v128_load(in + i + 12), last));
		wasm_v128_store(out + i, wasm_u8x16_narrow_i16x8(a, b));
	}
}

/* The same with 16 bits. The words can be where the numbers are. */
static void
shorten_reals(const uint32_t *in, uint16_t *out, int count)
{
	const vec last = SPLATF(65535);
	for (int i = 0; i < count; i += 8)
	LOOP(writes(i, whole(out)) keeps(i >= 0 && i < count + 8) lessens(count + 8 - i))
	{
		const vec a = real_levels(wasm_v128_load(in + i), last), b = real_levels(wasm_v128_load(in + i + 4), last);
		wasm_v128_store(out + i, wasm_u16x8_narrow_i32x4(a, b));
	}
}

/* Technical note 3: the highest bytes of all numbers of a row come first, then the next ones.
 * All of them together are differences of bytes. */
static void
join_reals(const uint8_t *in, uint32_t *out, int count, int step)
PROMISE(
	needs(count >= 1 && count <= TIFF_MOST_ROW / 4 && step >= 1 && step <= count)
	needs(object(in, 4 * count + 16) && object(out, 8 * count + 64))
	writes(whole(out))
)
{
	uint8_t *const line = (uint8_t *) out + 4 * (size_t) count;
	sum_bytes(in, line, 4 * count, step);
	for (int i = 0; i < count; i += 16)
	LOOP(writes(i, whole(out)) keeps(i >= 0 && i < count + 16) lessens(count + 16 - i))
	{
		const vec a = wasm_v128_load(line + i), b = wasm_v128_load(line + count + i);
		const vec c = wasm_v128_load(line + 2 * count + i), d = wasm_v128_load(line + 3 * count + i);
		const vec low = zip_low8(d, c), high = zip_low8(b, a), low2 = zip_high8(d, c), high2 = zip_high8(b, a);
		wasm_v128_store(out + i, zip_low16(low, high));
		wasm_v128_store(out + i + 4, zip_high16(low, high));
		wasm_v128_store(out + i + 8, zip_low16(low2, high2));
		wasm_v128_store(out + i + 12, zip_high16(low2, high2));
	}
}

/* The same for numbers with 16 bits */
STEP void
join_halves(const uint8_t *in, uint8_t *out, int count, int step)
PROMISE(
	needs(count >= 1 && count <= TIFF_MOST_ROW / 2 && step >= 1 && step <= count)
	needs(object(in, 2 * count + 16) && object(out, 4 * count + 16))
	writes(whole(out))
)
{
	uint8_t *const line = out + 2 * (size_t) count;
	sum_bytes(in, line, 2 * count, step);
	WIDE_LOOP
	for (int i = 0; i < count; i++)
	COUNTS(i, count, whole(out))
	{
		const uint16_t v = line[i] << 8 | line[count + i];
		memcpy(out + 2 * i, &v, 2);
	}
}

/* The numbers with 16 bits have a sign, 5 bits for the exponent and 10 for the fraction. They get the usual 32 bits at the
 * same place, from the last one on because they become longer. Negative ones and what isn't a number become 0. */
STEP void
widen_halves(uint8_t *line, int count)
PROMISE(needs(count >= 1 && count <= TIFF_MOST_ROW / 2 && object(line, 4 * count)) writes(whole(line)))
{
	WIDE_LOOP
	for (int i = count - 1; i >= 0; i--)
	LOOP(writes(i, whole(line)) keeps(i >= -1 && i < count) lessens(i + 1))
	{
		uint16_t half;
		memcpy(&half, line + 2 * i, 2);
		const uint32_t bits = half > 0x7c00 ? 0 : (uint32_t) half << 13;
		float v;
		memcpy(&v, &bits, 4);
		/* The exponents of the two kinds begin at different numbers. */
		v *= 0x1p112f;
		memcpy(line + 4 * i, &v, 4);
	}
}

/* ---- All of them ---- */

void
tiff_shared_samples(const Tiff *t, const uint8_t *raw, uint8_t *line, size_t *at)
{
	enum { STEP_BYTES = 3 };
	const size_t bytes = t->row_bytes, length = t->tiled ? 3 * (size_t) t->part_w : bytes / t->down_y;
	const uint8_t *const last = line + bytes - STEP_BYTES;
	for (size_t i = 0; i < bytes; i++, ++*at)
	COUNTS(i, bytes, *at, whole(line))
	{
		if (*at == length)
			*at = 0;
		line[i] = raw[i] + (*at < STEP_BYTES ? 0 : i < STEP_BYTES ? last[i] : line[i - STEP_BYTES]);
	}
}

const uint8_t *
tiff_samples(const Tiff *t, const uint8_t *raw, uint8_t *line)
{
	const int step = tiff_step(t), count = t->line;
	/* There is at least one pixel. */
	(void) product(TIFF_WIDTH(t), step);
	const int predicted = tiff_prediction(t);
	if (t->bits == 8) {
		if (predicted == 1)
			return raw;
		sum_bytes(raw, line, count, step);
		return line;
	}
	if (t->bits < 8) {
		const int levels = 1 << t->bits, scale = t->colors == TIFF_PALETTE ? 1 : 255 / (levels - 1);
		unpack(raw, line, count, t->bits, scale);
		if (predicted == 2)
			sum_packed(line, count, step, levels * scale);
		return line;
	}
	/* Wide samples are at the end of the line first. The narrow ones never get in front of
	 * what is left of them. */
	if (t->bits == 16) {
		const int wide = TIFF_WIDE(t) || t->real;
		if (predicted == 1 && !wide) {
			narrow_words(raw, line, count, t->big);
			return line;
		}
		uint16_t *const words = (uint16_t *) line;
		if (predicted == 1)
			order_words(raw, words, count, t->big);
		else if (predicted == 3)
			join_halves(raw, line, count, step);
		else
			sum_words(raw, words, count, step, t->big);
		if (!wide)
			narrow_words(line, line, count, 0);
		if (!t->real)
			return line;
		widen_halves(line, count);
	}
	uint32_t *const longs = (uint32_t *) line;
	if (t->bits == 32 && predicted == 3)
		join_reals(raw, longs, count, step);
	else if (t->bits == 32)
		for (int i = 0; i < count; i++)
		COUNTS(i, count, whole(line))
			longs[i] = t->big ? big32(raw + 4 * i) : little32(raw + 4 * i);
	if (predicted == 2 && t->bits == 32)
		sum_longs(longs, count, step);
	if (TIFF_WIDE(t))
		shorten_reals(longs, (uint16_t *) line, count);
	else
		narrow_reals(longs, line, count);
	return line;
}

/* ---- PixarLog ---- */

/* The numbers from 0 to 2047 begin with a line up to a factor of e, and go on with powers of about
 * 1.004, whose logarithm is 1 / 250. 1250 is white. Files with 16 bits or floating point have more precise colors, but only
 * those of TIFF_WIDE() need them. */
void
tiff_pixar_table(const Tiff *t, uint16_t table[2048])
{
	enum { LINEAR = 250 };
	const double c = 1.0 / LINEAR, b = exp(-c * 1250), rise = b * c * exp(1), most = t->bits >= 16 ? 65535 : 255;
	const int wide = TIFF_WIDE(t);
	for (int i = 0; i < 2048; i++)
	COUNTS(i, 2048, whole(table))
	{
		const float v = i < LINEAR ? i * rise : b * exp(c * i);
		if (t->real && !wide)
			table[i] = real_level(v);
		else {
			const double level = (double) v * most + 0.5;
			const unsigned nearest = !(level > 0) ? 0 : level > most ? most : (unsigned) level;
			table[i] = t->bits == 16 && !wide ? (nearest + 128) / 257 : nearest;
		}
	}
}

void
tiff_pixar_samples(const Tiff *t, const uint16_t table[2048], const uint8_t *raw, uint8_t *line, size_t *at)
{
	const int step = tiff_step(t), count = t->line;
	(void) product(TIFF_WIDTH(t), step);
	const int wide = TIFF_WIDE(t);
	/* The sums of the differences, behind the samples */
	uint16_t *const samples = (uint16_t *) line, *const words = samples + count;
	const uint16_t *const last = words + count - step;
	/* libtiff counts the pixels of tiles as if they were rows of the picture. But it can't
	 * write tiles that are wider. */
	const size_t length = (size_t) (t->part_w < t->w ? t->w : t->part_w) * step;
	for (int i = 0; i < count; i++, ++*at)
	COUNTS(i, count, *at, whole(line))
	{
		const unsigned v = t->big ? big16(raw + 2 * i) : little16(raw + 2 * i);
		if (*at == length)
			*at = 0;
		words[i] = v + (*at < (size_t) step ? 0 : i < step ? last[i] : words[i - step]);
		if (wide)
			samples[i] = table[words[i] & 2047];
		else
			line[i] = table[words[i] & 2047];
	}
}
