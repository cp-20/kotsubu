#include "tiff-lzw.h"
#include <stdlib.h>
#include <string.h>
#include "simd.h"

enum {
	CLEAR = 256, END,
	FIRST = 258,                   /* the first code that a string gets */
	BATCH = 8,                     /* codes per batch: w bytes for w bits */
	/* Whether a string is long is hard to predict, and a wrong prediction
	 * takes as long as several copies. So the first vectors are copied
	 * for every string. */
	COPIED = 32,
	/* The output is moved to the start of its buffer after so many bytes. So
	 * most of it stays in the cache. */
	REACH = 1 << 18,
	LONGEST = LZW_CODES,
};

/* What a code writes at most in a batch, unless its string is long */
enum { ROOM = BATCH * COPIED };
_Static_assert(ROOM + 64 <= LZW_SLACK, "The copies of a string end inside of the buffer.");

TiffLzw *
tiff_lzw_new(size_t total, size_t most)
{
	const size_t enough = LZW_KEPT + 2 * most + REACH + 2 * LONGEST;
	TiffLzw *const z = malloc(sizeof(TiffLzw));
	if (!z)
		return NULL;
	z->room = total < enough ? total : enough;
	z->out = malloc(z->room + LZW_SLACK);
	if (!z->out) {
		free(z);
		return NULL;
	}
	for (int c = 0; c < 256; c++) {
		z->bytes[c] = c;
		z->string[2 * c] = z->string[2 * c + 1] = z->bytes + c;
	}
	return z;
}

void
tiff_lzw_free(TiffLzw *z)
{
	if (z)
		free(z->out);
	free(z);
}

static void
clear_table(TiffLzw *z)
{
	z->next = FIRST;
	z->width = 9;
	z->from = z->to = z->done;
}

void
tiff_lzw_start(TiffLzw *z, const uint8_t *in, size_t size)
{
	z->in = in;
	z->size = size;
	z->bit = 0;
	/* The data begins with a clear code. */
	z->old = size >= 2 && in[0] == 0 && in[1] & 1;
	z->done = 0;
	clear_table(z);
}

/* The strings of the table and the output from `start` on move to the front. */
static void
make_room(TiffLzw *z, size_t *start)
{
	/* The strings of a full table can be far behind. */
	const size_t end = z->next > LZW_CODES ? z->to : z->done;
	const int apart = *start >= end;
	const size_t first = apart || z->from < *start ? z->from : *start;
	/* There is also a byte behind the last string. */
	const size_t strings = (apart ? end : z->done + 1) - first, rows = z->done - *start;
	memmove(z->out, z->out + first, strings);
	if (apart)
		memmove(z->out + strings, z->out + *start, rows + 1);
	for (unsigned i = FIRST; i < z->next && i <= LZW_CODES; i++)
		z->string[256 + i] -= first;
	*start = apart ? strings : *start - first;
	z->done = *start + rows;
	z->to -= first;
	z->from -= first;
}

/* Prepare to read eight codes of w bits which start at a bit of a byte. */
static void
align_codes(uint8_t pick[2][16], uint32_t scale[2][4], unsigned bit, unsigned w)
{
	for (unsigned k = 0; k < BATCH; k++, bit += w) {
		uint8_t *const p = pick[k / 4] + k % 4 * 4;
		for (int i = 0; i < 3; i++)
			p[i] = bit / 8 + 2 - i;
		p[3] = 255;
		/* Now the last bit of the code is bit 24 - bit % 8 - w. Move it to bit 15. */
		scale[k / 4][k % 4] = 1u << (bit % 8 + w - 9);
	}
}

/* Entries by four times their index */
#define STRING(scaled) (*(const uintptr_t *) ((const char *) z->string + (scaled) * (sizeof(uintptr_t) / 4)))
#define COPY(i) wasm_v128_store(out + (i), wasm_v128_load((const void *) (from_ + (i))))

/* Decode batches of codes, until there is something else than a code with a
 * string, or a string that is too long for the rest of the buffer. */
STEP void
read_batches(TiffLzw *z, unsigned batches, size_t stop)
{
	const int full = z->next > LZW_CODES;
	const unsigned w = z->width, step = full ? 0 : BATCH;
	const uint8_t *p = z->in + z->bit / 8;
	uint8_t *out = z->out + z->done;
	const uint8_t *const last = z->out + z->room - ROOM, *const enough = z->out + stop;
	const uint8_t **entry = full ? z->unused : z->string + 256 + z->next;
	unsigned done = 0;
	uint8_t picks[2][16];
	uint32_t scales[2][4];
	uint16_t batch[BATCH];
	align_codes(picks, scales, z->bit % 8, w);
	/* The codes are multiplied by four from here. */
	const vec pick0 = wasm_v128_load(picks[0]), pick1 = wasm_v128_load(picks[1]);
	const vec scale0 = wasm_v128_load(scales[0]), scale1 = wasm_v128_load(scales[1]);
	const vec mask = wasm_i32x4_splat(((1 << w) - 1) << 2);
	const vec first = SPLAT16(CLEAR << 2), four = SPLAT16(4), ahead = wasm_i16x8_splat(step << 2);
	vec limit = wasm_i16x8_splat((full ? LZW_CODES - 1 : z->next - 1) << 2);
	if (!full)
		limit = wasm_i16x8_add(limit, KEPT16(0, 4, 8, 12, 16, 20, 24, 28));
	vec special, index;
#define EXTRACT() do { \
	const vec bytes_ = wasm_v128_load(p); \
	vec a_ = wasm_i32x4_mul(wasm_i8x16_swizzle(bytes_, pick0), scale0); \
	vec b_ = wasm_i32x4_mul(wasm_i8x16_swizzle(bytes_, pick1), scale1); \
	a_ = wasm_v128_and(wasm_u32x4_shr(a_, 13), mask); \
	b_ = wasm_v128_and(wasm_u32x4_shr(b_, 13), mask); \
	const vec code_ = wasm_u16x8_narrow_i32x4(a_, b_); \
	special = wasm_v128_or(wasm_i16x8_gt(code_, limit), \
		wasm_i16x8_eq(wasm_v128_andnot(code_, four), first)); \
	index = wasm_i16x8_add(code_, wasm_u16x8_min(code_, first)); \
	IN_ORDER(special); \
	IN_ORDER(index); \
} while (0)
	EXTRACT();
	do {
		if (wasm_v128_any_true(special) || out > last || out >= enough)
			break;
		wasm_v128_store(batch, index);
		/* The next codes are ready before they are needed. So the
		 * length of a string is known early, and a wrong
		 * prediction is found early. */
		p += w;
		limit = wasm_i16x8_add(limit, ahead);
		EXTRACT();

		/* The first byte is also stored behind the string, for a code
		 * which repeats it. */
#define CODE(k) do { \
	entry[k] = out; \
	const unsigned c_ = batch[k]; \
	const uintptr_t from_ = STRING(c_); \
	unsigned size_ = STRING(c_ + 4) - from_ + 1; \
	IN_ORDER(size_); \
	const vec start_ = wasm_v128_load((const void *) from_); \
	wasm_v128_store(out, start_); \
	COPY(16); \
	if (__builtin_expect(size_ > COPIED, 0)) { \
		if ((ptrdiff_t) size_ > last - out) { \
			done += k; \
			goto partial; \
		} \
		COPY(32); \
		COPY(48); \
		_Pragma("clang loop unroll(disable)") \
		for (unsigned i_ = 64; __builtin_expect(i_ < size_, 0); i_ += 32) { \
			COPY(i_); \
			COPY(i_ + 16); \
		} \
	} \
	out += size_; \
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
		done += BATCH;
		entry += step;
	} while (--batches);
partial:
	z->bit += done * w;
	z->done = out - z->out;
	if (!full) {
		z->next += done;
		if (z->next >> w && w < 12)
			z->width++;
	}
}
#undef COPY
#undef STRING

static unsigned
next_code(const TiffLzw *z)
{
	const uint8_t *const p = z->in + z->bit / 8;
	const size_t left = z->size - z->bit / 8;
	const uint32_t a = p[0], b = left > 1 ? p[1] : 0, c = left > 2 ? p[2] : 0;
	if (z->old)
		return (a | b << 8 | c << 16) >> z->bit % 8 & ((1u << z->width) - 1);
	return (a << 16 | b << 8 | c) >> (24 - z->bit % 8 - z->width) & ((1u << z->width) - 1);
}

/* Decode a few codes with all checks. Returns 0 if the data ends or is damaged. */
STEP int
read_codes(TiffLzw *z)
{
	for (int i = 0; i < BATCH; i++) {
		if (z->bit + z->width > 8 * z->size)
			return 0;
		const unsigned code = next_code(z);
		z->bit += z->width;
		if (code == CLEAR) {
			clear_table(z);
			continue;
		}
		if (code == END || code >= z->next)
			return 0;
		uint8_t *const out = z->out + z->done;
		const unsigned width = z->width;
		if (z->next <= LZW_CODES) {
			z->string[256 + z->next++] = out;
			if (z->next > LZW_CODES)
				z->to = z->done + 1;
			if (z->next == (1u << z->width) + z->old && z->width < 12)
				z->width++;
		}
		const uint8_t *const *const string = z->string + code + (code < CLEAR ? code : CLEAR);
		const uint8_t *const from = string[0];
		size_t size = string[1] - from + 1;
		if (size > z->room - z->done)
			size = z->room - z->done;
		for (size_t k = 0; k < size; k++)
			out[k] = from[k];
		out[size] = from[0];
		z->done += size;
		/* The next batch starts here. */
		if (z->done == z->room || z->width != width)
			break;
	}
	return 1;
}

const uint8_t *
tiff_lzw_read(TiffLzw *z, size_t *start, size_t n)
{
	if (z->done > REACH && z->done - *start < n)
		make_room(z, start);
	const size_t stop = *start + n;
	while (z->done < stop) {
		/* The width of the codes stays the same until the table has 2^w. */
		const size_t left = z->size - z->bit / 8;
		size_t batches = left < 32 || z->old ? 0 : (left - 32) / z->width;
		if (z->next <= LZW_CODES && batches > ((1u << z->width) - z->next) / BATCH)
			batches = ((1u << z->width) - z->next) / BATCH;
		if (batches && z->room >= ROOM && z->done < z->room - ROOM)
			read_batches(z, batches, stop);
		/* What comes behind the last row doesn't matter. */
		if (z->done < stop && !read_codes(z) && z->done < stop)
			return NULL;
	}
	return z->out + *start;
}
