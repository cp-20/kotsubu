/* GIF LZW, decoded to color indices.
 *
 * Each code adds a string to the table: the string of the code before it,
 * and the first pixel of its own. These pixels follow each other in the
 * output. So an entry is the address where it starts there, and it ends
 * with the pixel where the next entry starts. The entries of the single
 * colors point to a table of all colors. */
#pragma once
#include <stddef.h>
#include <string.h>
#include "contracts.h"
#include "simd.h"

enum {
	LZW_BITS = 12,
	LZW_BATCH = 8,              /* codes per batch: w bytes for w bits */
	/* Whether a string is long is hard to predict, and a wrong prediction
	 * takes as long as several copies. So the first vectors are copied
	 * for every string. Nine of ten do not need more. */
	LZW_SHORT = 32,
	/* What a batch of short strings can write, and the pixel behind it. The
	 * output needs so many bytes more than pixels. */
	LZW_ROOM = LZW_SHORT * LZW_BATCH + 1,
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
	uint8_t colors[256 + LZW_SHORT];
	unsigned bits;              /* the entries of the colors are for this size */
	uint8_t flat[LZW_FLAT + 255 + 16];
} lzw __attribute__((aligned(16)));

/* Join the sub-blocks from place *at of a file on, behind the bytes which are
 * not used yet. Returns the number of bytes, and 16 zeros follow them. */
static __attribute__((noinline)) unsigned
lzw_join(const uint8_t *data, int file, int *at, unsigned used, unsigned size)
PROMISE(
	needs(file >= 0 && file <= 1 << 30 && object(data, file) && object(at, sizeof(*at)) && *at >= 0 && *at <= file)
	needs(used <= size && size <= LZW_FLAT + 255)
	writes(*at, bytes(lzw.flat, sizeof(lzw.flat)))
	gives(*at >= before(*at) && *at <= file && returned <= LZW_FLAT + 255 && returned >= size - used)
	gives(returned >= LZW_FLAT || *at == file || data[*at] == 0)
)
{
	const unsigned rest = size - used;
	int p = *at;
	size = rest;
	memmove(lzw.flat, lzw.flat + used, rest);
	while (size < LZW_FLAT && p < file && data[p])
	LOOP(
		writes(p, size, bytes(lzw.flat, sizeof(lzw.flat)))
		keeps(p >= *at && p <= file && size >= rest && size <= LZW_FLAT + 255)
		lessens(file - p)
	)
	{
		unsigned n = data[p++];
		if (file - p >= 256)
			for (unsigned i = 0; i < n; i += 16)
			LOOP(writes(i, bytes(lzw.flat, sizeof(lzw.flat))) keeps(i % 16 == 0 && i <= n + 15) lessens(n + 15 - i))
				wasm_v128_store(lzw.flat + size + i, wasm_v128_load(data + p + i));
		else {
			if (n > (unsigned) (file - p))
				n = file - p;
			memcpy(lzw.flat + size, data + p, n);
		}
		size += n;
		p += n;
	}
	*at = p;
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

/* The strings of the single colors */
static void
lzw_begin(unsigned bits)
{
	if (lzw.bits == bits)
		return;
	lzw.bits = bits;
	for (unsigned c = 0; c < 256; c++)
		lzw.colors[c] = c;
	for (unsigned c = 0; c < 1u << bits; c++)
		lzw.string[2 * c] = lzw.string[2 * c + 1] = (uintptr_t) (lzw.colors + (c & 255));
}

/* Entries by their index in bytes on wasm32. */
#define LZW_STRING(scaled) (*(const uintptr_t *) ((const char *) lzw.string + (scaled) * (sizeof(uintptr_t) / 4)))
#define LZW_COPY(i) wasm_v128_store(out + (i), wasm_v128_load((const void *) (from_ + (i))))

/* Decode the sub-blocks from this place of a file on. pixels has LZW_ROOM more
 * bytes. Returns the number of pixels, which is less than expected if the data
 * ends before, or -1 if a code is invalid. */
STEP int
lzw_decode(const uint8_t *data, int at, int file, unsigned bits, uint8_t *pixels, int count)
PROMISE(
	needs(file >= 0 && file <= 1 << 30 && object(data, file) && at >= 0 && at <= file && bits >= 1 && bits < LZW_BITS)
	needs(count >= 1 && count <= 1 << 26 && object(pixels, count + LZW_ROOM))
	writes(whole(pixels), whole(&lzw))
	gives(returned >= -1 && returned <= count)
)
{
	enum { FULL = 1 << LZW_BITS };
	const unsigned clear = 1u << bits;
	uint8_t *out = pixels, *const end = pixels + count;
	/* The next entry is n. A code can use it already, if it repeats the
	 * string before it. */
	unsigned n = clear + 1, w = bits + 1;
	unsigned bit = 0, size = 0;

	lzw_begin(bits);
	while (out < end) {
		if (size * 8 < bit + LZW_BATCH * w) {
			size = lzw_join(data, file, &at, bit / 8, size);
			bit %= 8;
		}
		/* The width of the codes stays the same until n = 2^w. */
		const int full = n == FULL;
		unsigned batches = (size * 8 - bit) / (LZW_BATCH * w);
		if (!full && batches > ((1u << w) - n) / LZW_BATCH)
			batches = ((1u << w) - n) / LZW_BATCH;
		if (batches) {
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
				if (wasm_v128_any_true(special) || out >= end)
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
	const uintptr_t to_ = LZW_STRING(c_ + 4), from_ = LZW_STRING(c_); \
	unsigned bytes_ = to_ - from_ + 1; \
	IN_ORDER(bytes_); \
	vec second_ = wasm_v128_load((const void *) (from_ + 16)); \
	IN_ORDER(second_); \
	const vec start_ = wasm_v128_load((const void *) from_); \
	wasm_v128_store(out + 16, second_); \
	wasm_v128_store(out, start_); \
	if (__builtin_expect(bytes_ > LZW_SHORT, 0)) { \
		if ((ptrdiff_t) bytes_ > end - out) { \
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
	wasm_v128_store8_lane(out, start_, 0); \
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
		for (unsigned i = 0; i < LZW_BATCH && bit + w <= size * 8 && out < end; i++) {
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
				return out - pixels;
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
			for (size_t more = string[1] - string[0] + 1; more && out < end; more--)
				*out++ = *from++;
			*out = *(const uint8_t *) string[0];
			/* The next batch starts here. */
			if (w != width)
				break;
		}
		if (size * 8 < bit + w && (at >= file || !data[at]))
			break;
	}
	return out < end ? out - pixels : count;
}
#undef LZW_COPY
#undef LZW_STRING
