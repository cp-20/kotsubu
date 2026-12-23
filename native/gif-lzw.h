/* GIF LZW, decoded directly to pixels.
 *
 * Each code adds a string to the table: the string of the code before it,
 * and the first pixel of its own. These pixels follow each other in the
 * output. So an entry is the address where it starts there, and it ends
 * with the pixel where the next entry starts. The entries of the single
 * colors point to the palette. */
#pragma once
#include <stddef.h>
#include <string.h>
#include "simd.h"

enum {
	LZW_BITS = 12,
	LZW_BATCH = 8,              /* codes per batch: w bytes for w bits */
	/* Whether a string is long is hard to predict, and a wrong prediction
	 * takes as long as several copies. So the first vectors are copied
	 * for every string. Nine of ten do not need more. */
	LZW_SHORT = 32,
	/* What a batch of short strings can write, and the pixel behind it. */
	LZW_ROOM = LZW_SHORT * LZW_BATCH + 4,
	LZW_FLAT = 4096,
};

static struct {
	uint16_t batch[LZW_BATCH];
	uint8_t pick[2][16];        /* the bytes of each code */
	uint32_t scale[2][4];       /* aligns it */
	/* A color c has the entries 2c and 2c + 1, so that it ends where it
	 * starts. The other codes follow them. */
	uintptr_t string[(1 << LZW_BITS) + (1 << (LZW_BITS - 1)) + 1];
	uintptr_t unused[LZW_BATCH];
	const uint8_t *colors;      /* the entries of the colors are for these */
	unsigned bits;
	uint8_t flat[LZW_FLAT + 255 + 16];
} lzw __attribute__((aligned(16)));

/* Join the sub-blocks after the bytes which are not used yet. */
static __attribute__((noinline)) unsigned
lzw_join(const uint8_t **src, const uint8_t *end, unsigned used, unsigned size)
{
	size -= used;
	memmove(lzw.flat, lzw.flat + used, size);
	const uint8_t *p = *src;
	while (size < LZW_FLAT && p < end && *p) {
		unsigned n = *p++;
		if (end - p >= 256)
			for (unsigned i = 0; i < n; i += 16)
				wasm_v128_store(lzw.flat + size + i, wasm_v128_load(p + i));
		else {
			if (n > (size_t) (end - p))
				n = end - p;
			memcpy(lzw.flat + size, p, n);
		}
		size += n;
		p += n;
	}
	*src = p;
	memset(lzw.flat + size, 0, 16);
	return size;
}

/* Prepare to read eight codes of w bits which start at a bit of a byte. */
static void
lzw_align(unsigned bit, unsigned w)
{
	uint8_t *pick = lzw.pick[0];
	uint32_t *scale = lzw.scale[0];
	for (unsigned k = 0; k < LZW_BATCH; k++, bit += w) {
		for (unsigned i = 0; i < 3; i++)
			pick[4 * k + i] = bit / 8 + i;
		pick[4 * k + 3] = 255;
		scale[k] = 1 << (7 - bit % 8);
	}
}

/* Entries by their index in bytes on wasm32. */
#define LZW_STRING(scaled) (*(const uintptr_t *) ((const char *) lzw.string + (scaled) * (sizeof(uintptr_t) / 4)))
#define LZW_COPY(i) wasm_v128_store(out + (i), wasm_v128_load((const void *) (from_ + (i))))

/* unit is the size of a pixel, 4, or 1 for a slower but smaller decoder. The
 * colors have this size as well, and LZW_SHORT more bytes behind them.
 * Returns the number of pixels, which is less than expected if the data ends
 * before, or -1 if a code is invalid. */
INLINE long
lzw_decode(const uint8_t *src, const uint8_t *src_end, unsigned bits, const uint8_t *colors,
	uint8_t *pixels, size_t count, const unsigned unit)
{
	enum { FULL = 1 << LZW_BITS };
	const unsigned clear = 1u << bits;
	uint8_t *out = pixels, *const end = pixels + count * unit;
	/* The next entry is n. A code can use it already, if it repeats the
	 * string before it. */
	unsigned n = clear + 1, w = bits + 1;
	unsigned bit = 0, size = 0;

	if (lzw.bits != bits || lzw.colors != colors) {
		for (unsigned c = 0; c < clear; c++)
			lzw.string[2 * c] = lzw.string[2 * c + 1] = (uintptr_t) (colors + (c & 255) * unit);
		lzw.bits = bits;
		lzw.colors = colors;
	}

	while (out < end) {
		if (size * 8 < bit + LZW_BATCH * w) {
			size = lzw_join(&src, src_end, bit / 8, size);
			bit %= 8;
		}
		/* The width of the codes stays the same until n = 2^w. */
		const int full = n == FULL;
		unsigned batches = (size * 8 - bit) / (LZW_BATCH * w);
		if (!full && batches > ((1u << w) - n) / LZW_BATCH)
			batches = ((1u << w) - n) / LZW_BATCH;
		if (unit == 4 && batches && end - out >= LZW_ROOM) {
			const uint8_t *const last = end - LZW_ROOM;
			const uint8_t *p = lzw.flat + bit / 8;
			uintptr_t *entry = full ? lzw.unused : lzw.string + clear + n + 1;
			const unsigned step = full ? 0 : LZW_BATCH;
			unsigned done = 0;

			lzw_align(bit % 8, w);
			/* The codes are multiplied by four from here. */
			const vec pick0 = kept(lzw.pick[0]), pick1 = kept(lzw.pick[1]);
			const vec scale0 = kept(lzw.scale[0]), scale1 = kept(lzw.scale[1]);
			const vec mask = wasm_i32x4_splat(((1 << w) - 1) << 2);
			const vec first = wasm_i16x8_splat(clear << 2), four = SPLAT16(4);
			const vec ahead = wasm_i16x8_splat(step << 2);
			vec limit = wasm_i16x8_splat((full ? FULL - 1 : n) << 2);
			if (!full)
				limit = wasm_i16x8_add(limit, KEPT16(0, 4, 8, 12, 16, 20, 24, 28));
			/* The other loop has to look at a clear code, the end and an
			 * invalid code. */
			vec special, index;
#define EXTRACT() do { \
	const vec bytes_ = wasm_v128_load(p); \
	vec a_ = wasm_i32x4_mul(wasm_i8x16_swizzle(bytes_, pick0), scale0); \
	vec b_ = wasm_i32x4_mul(wasm_i8x16_swizzle(bytes_, pick1), scale1); \
	a_ = wasm_v128_and(wasm_u32x4_shr(a_, 5), mask); \
	b_ = wasm_v128_and(wasm_u32x4_shr(b_, 5), mask); \
	const vec code_ = wasm_u16x8_narrow_i32x4(a_, b_); \
	special = wasm_v128_or(wasm_i16x8_gt(code_, limit), \
		wasm_i16x8_eq(wasm_v128_andnot(code_, four), first)); \
	index = wasm_i16x8_add(code_, wasm_u16x8_min(code_, first)); \
	IN_ORDER(special); \
	IN_ORDER(index); \
} while (0)
			EXTRACT();
			do {
				if (wasm_v128_any_true(special) || out > last)
					break;
				wasm_v128_store(lzw.batch, index);
				/* The next codes are ready before they are needed. So the
				 * length of a string is known early, and a wrong
				 * prediction is found early. */
				p += w;
				limit = wasm_i16x8_add(limit, ahead);
				EXTRACT();

				/* The first pixel is also stored behind the string, for a
				 * code which repeats it. */
#define CODE(k) do { \
	entry[k] = (uintptr_t) out; \
	const unsigned c_ = lzw.batch[k]; \
	const uintptr_t from_ = LZW_STRING(c_); \
	unsigned bytes_ = LZW_STRING(c_ + 4) - from_ + unit; \
	IN_ORDER(bytes_); \
	const vec start_ = wasm_v128_load((const void *) from_); \
	wasm_v128_store(out, start_); \
	LZW_COPY(16); \
	if (__builtin_expect(bytes_ > LZW_SHORT, 0)) { \
		if ((ptrdiff_t) bytes_ > last - out) { \
			done += k; \
			goto partial; \
		} \
		LZW_COPY(32); \
		LZW_COPY(48); \
		_Pragma("clang loop unroll(disable)") \
		for (unsigned i_ = 64; __builtin_expect(i_ < bytes_, 0); i_ += 32) { \
			LZW_COPY(i_); \
			LZW_COPY(i_ + 16); \
		} \
	} \
	out += bytes_; \
	wasm_v128_store32_lane(out, start_, 0); \
} while (0)
				CODE(0);
				CODE(1);
				CODE(2);
				CODE(3);
				CODE(4);
				CODE(5);
				CODE(6);
				CODE(7);
#undef CODE
#undef EXTRACT
				done += LZW_BATCH;
				entry += step;
			} while (--batches);
partial:
			bit += done * w;
			if (!full) {
				n += done;
				if (n >> w && w < LZW_BITS)
					w++;
			}
			if (!batches)
				continue;
		}

		/* A few codes with all checks. */
		for (unsigned i = 0; i < LZW_BATCH && bit + w <= size * 8; i++) {
			uint32_t word;
			memcpy(&word, lzw.flat + bit / 8, 4);
			const unsigned code = word >> bit % 8 & ((1u << w) - 1);
			bit += w;
			if (code == clear) {
				n = clear + 1;
				w = bits + 1;
				continue;
			}
			if (code == clear + 1)
				return (out - pixels) / unit;
			if (code > n)
				return -1;
			const unsigned width = w;
			if (n < FULL) {
				lzw.string[clear + ++n] = (uintptr_t) out;
				if (n >> w && w < LZW_BITS)
					w++;
			}
			const uintptr_t *string = lzw.string + code + (code < clear ? code : clear);
			const uint8_t *from = (const uint8_t *) string[0];
			for (size_t more = string[1] - string[0] + unit; more && out < end; more -= unit) {
				memcpy(out, from, unit);
				out += unit;
				from += unit;
			}
			if (out == end)
				break;
			memcpy(out, (const uint8_t *) string[0], unit);
			/* The next batch starts here. */
			if (w != width)
				break;
		}
		if (size * 8 < bit + w && (src >= src_end || !*src))
			break;
	}
	return (out - pixels) / unit;
}
#undef LZW_COPY
#undef LZW_STRING
