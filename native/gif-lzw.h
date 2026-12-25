/* GIF LZW, decoded to color indices.
 *
 * Each code adds a string to the table: the string of the code before it,
 * and the first pixel of its own. These pixels follow each other in the
 * output. So an entry is the place where it starts there, and its size. The
 * strings of the single colors are in front of the pixels. */
#pragma once
#include <stddef.h>
#include <string.h>
#include "contracts.h"
#include "simd.h"

enum {
	LZW_BITS = 12,
	LZW_CODES = 1 << LZW_BITS,
	LZW_BATCH = 8,              /* codes per batch: w bytes for w bits */
	/* Whether a string is long is hard to predict, and a wrong prediction
	 * takes as long as several copies. So the first vectors are copied
	 * for every string. Nine of ten do not need more. */
	LZW_SHORT = 32,
	/* Where the last string can end: a batch starts before the last pixel */
	LZW_REACH = LZW_SHORT * LZW_BATCH - 1,
	/* The output needs so many bytes more than pixels: behind them for the
	 * copies of short strings, and in front of them for the colors. */
	LZW_ROOM = LZW_REACH + LZW_SHORT + 1,
	LZW_FRONT = 256 + LZW_SHORT,
	LZW_FLAT = 4096,
	LZW_FILLED = LZW_FLAT + 255, /* the most bytes of joined sub-blocks */
	LZW_UNUSED = LZW_CODES + 1, /* entries for the codes after a full table */
	LZW_STRINGS = LZW_UNUSED + LZW_BATCH,
	LZW_PIXELS = 1 << 26,
};

/* The low half of an entry is its place, and the high half is the number of pixels. A single
 * load of both takes less time. */
static uint64_t lzw_table[LZW_STRINGS] __attribute__((aligned(16)));
#define LZW_ENTRY(place, size) ((uint64_t) (size) << 32 | (place))
static uint8_t lzw_flat[LZW_FILLED + 16];

typedef struct {
	unsigned clear, first;      /* this code, and the bits of a code after it */
	/* The next entry is n. A code can use it already, if it repeats the
	 * string before it. */
	unsigned n, w;
	unsigned bit, size;         /* the next one in lzw_flat, and its bytes */
	uint32_t to, end;           /* places in the output */
} Lzw;

/* What the proofs have to know */
anything(any_string);
#define LZW_INSIDE(entry, end) ((uint32_t) (entry) <= (end) + LZW_REACH && (entry) >> 32 <= (end) + LZW_REACH + 1 - (uint32_t) (entry))
#define LZW_TABLE(end) whichever(any_string, LZW_STRINGS, LZW_INSIDE(lzw_table[any_string], end))
#define LZW_STATE(z) ((z)->first >= 2 && (z)->first <= LZW_BITS && (z)->clear == 1u << ((z)->first - 1) && \
	(z)->w >= 2 && (z)->w <= LZW_BITS && (z)->n > (z)->clear && (z)->n <= 1u << (z)->w && \
	(z)->size <= LZW_FILLED && (z)->bit <= 8 * (z)->size && \
	(z)->end <= LZW_FRONT + LZW_PIXELS && LZW_TABLE((z)->end))

/* Join the sub-blocks from place *at of a file on, behind the bytes which are
 * not used yet. Returns the number of bytes, and 16 zeros follow them. */
static __attribute__((noinline)) unsigned
lzw_join(const uint8_t *data, int file, int *at, unsigned used, unsigned size)
PROMISE(
	needs(file >= 0 && file <= 1 << 30 && object(data, file) && object(at, sizeof(*at)) && *at >= 0 && *at <= file)
	needs(used <= size && size <= LZW_FILLED)
	writes(*at, whole(lzw_flat))
	gives(*at >= before(*at) && *at <= file && returned <= LZW_FILLED && returned >= size - used)
	gives(returned - (size - used) <= *at - before(*at))
	gives(returned >= LZW_FLAT || *at == file || data[*at] == 0)
)
{
	const unsigned rest = size - used;
	int p = *at;
	size = rest;
	memmove(lzw_flat, lzw_flat + used, rest);
	while (size < LZW_FLAT && p < file && data[p])
	LOOP(
		writes(p, size, whole(lzw_flat))
		keeps(p >= *at && p <= file && size >= rest && size <= LZW_FILLED && size - rest <= p - *at)
		lessens(file - p)
	)
	{
		unsigned n = data[p++];
		if (file - p >= 256)
			for (unsigned i = 0; i < n; i += 16)
			LOOP(writes(i, whole(lzw_flat)) keeps(i % 16 == 0 && i <= n + 15) lessens(n + 15 - i))
				wasm_v128_store(lzw_flat + size + i, wasm_v128_load(data + p + i));
		else {
			if (n > (unsigned) (file - p))
				n = file - p;
			memcpy(lzw_flat + size, data + p, n);
		}
		size += n;
		p += n;
	}
	*at = p;
	memset(lzw_flat + size, 0, 16);
	return size;
}

/* Prepare to read eight codes of w bits which start at a bit of a byte. */
static void
lzw_align(uint8_t pick[32], uint32_t scale[8], unsigned bit, unsigned w)
PROMISE(
	needs(object(pick, 32) && object(scale, 8 * sizeof(uint32_t)) && bit < 8 && w >= 2 && w <= LZW_BITS)
	writes(whole(pick), whole(scale))
)
{
	for (unsigned k = 0; k < LZW_BATCH; k++, bit += w)
	LOOP(
		writes(k, bit, whole(pick), whole(scale))
		keeps(k <= LZW_BATCH && bit < 8 + LZW_BITS * k)
		lessens(LZW_BATCH - k)
	)
	{
		uint8_t *const p = pick + 4 * k;
		p[0] = bit / 8;
		p[1] = bit / 8 + 1;
		p[2] = bit / 8 + 2;
		p[3] = 255;
		scale[k] = 1 << (7 - bit % 8);
	}
}

/* What the file can use, and the strings of the single colors. The other
 * entries are zero. */
static void
lzw_begin(Lzw *z, uint8_t *out, unsigned bits, uint32_t count)
PROMISE(
	needs(object(z, sizeof(Lzw)) && bits >= 1 && bits < LZW_BITS && count >= 1 && count <= LZW_PIXELS)
	needs(object(out, LZW_FRONT + count + LZW_ROOM))
	writes(*z, whole(lzw_table), whole(lzw_flat), whole(out))
	gives(LZW_STATE(z) && z->to == LZW_FRONT && z->end == LZW_FRONT + count && z->bit == 0 && z->size == 0)
)
{
	const unsigned clear = 1u << bits;
	*z = (Lzw) { .clear = clear, .first = bits + 1, .n = clear + 1, .w = bits + 1, .to = LZW_FRONT, .end = LZW_FRONT + count };
	for (int c = 0; c < 256; c++)
	COUNTS(c, 256, whole(out))
		out[c] = c;
	memset(out + 256, 0, LZW_FRONT - 256);
	memset(lzw_table, 0, sizeof(lzw_table));
	for (unsigned c = 0; c < clear; c++)
	LOOP(
		writes(c, whole(lzw_table))
		keeps(c <= clear && whichever(any_string, LZW_STRINGS, (uint32_t) lzw_table[any_string] <= 255 && lzw_table[any_string] >> 32 <= 1))
		lessens(clear - c)
	)
		lzw_table[c] = LZW_ENTRY(c & 255, 1);
}

/* In promises: numbers of codes, times so much */
#define LZW_TIMES(x, n) ((uint16_t) (x) % (n) == 0 && (uint16_t) (x) <= (n) * (LZW_CODES - 1))
#define LZW_ALL(v, n) (LZW_TIMES((v).h[0], n) && LZW_TIMES((v).h[1], n) && LZW_TIMES((v).h[2], n) && LZW_TIMES((v).h[3], n) && \
	LZW_TIMES((v).h[4], n) && LZW_TIMES((v).h[5], n) && LZW_TIMES((v).h[6], n) && LZW_TIMES((v).h[7], n))

/* The next eight codes, times four. Proof: values */
INLINE vec
lzw_codes(const uint8_t *p, vec pick0, vec pick1, vec scale0, vec scale1, unsigned w)
PROMISE(
	needs(object(p, 16) && w >= 2 && w <= LZW_BITS)
	writes()
	gives(LZW_ALL(returned, 4))
)
{
	const vec bytes = wasm_v128_load(p), mask = wasm_i32x4_splat(((1 << w) - 1) << 2);
	const vec a = wasm_i32x4_mul(pick(bytes, pick0), scale0);
	const vec b = wasm_i32x4_mul(pick(bytes, pick1), scale1);
	return wasm_u16x8_narrow_i32x4(wasm_v128_and(wasm_u32x4_shr(a, 5), mask), wasm_v128_and(wasm_u32x4_shr(b, 5), mask));
}

/* Where the entries of these codes are in the table. Proof: values */
INLINE vec
lzw_places(vec codes)
PROMISE(
	needs(LZW_ALL(codes, 4))
	writes()
	gives(LZW_ALL(returned, sizeof(*lzw_table)))
)
{
	return wasm_i16x8_shl(codes, 1);
}

/* The entry at this place of the table. Proof: choose */
INLINE uint64_t
lzw_string(unsigned place, uint32_t end)
PROMISE(
	needs(end <= LZW_FRONT + LZW_PIXELS)
	needs(LZW_TABLE(end))
	needs(place % sizeof(*lzw_table) == 0 && place < sizeof(*lzw_table) * LZW_STRINGS && choose(any_string, place / sizeof(*lzw_table)))
	writes()
	gives(LZW_INSIDE(returned, end))
)
{
	(void) end;
	const uint64_t *const entry = (const uint64_t *) ((const char *) lzw_table + place);
#ifdef CBMC
	/* The solver would compare all of the table to find out that these are the same. */
	__CPROVER_assert(entry == &lzw_table[any_string], "the promise is about this entry");
	return lzw_table[any_string];
#else
	return *entry;
#endif
}

/* Copy the rest of a long string. Its first bytes are there already. Most end within 128 bytes,
 * and the last 64 don't depend on the size of those. */
INLINE void
lzw_copy(uint8_t *out, uint32_t to, uint32_t from, uint32_t size, uint32_t end)
PROMISE(
	needs(end <= LZW_FRONT + LZW_PIXELS && object(out, end + LZW_ROOM) && size > LZW_SHORT)
	needs(to <= end && size <= end - to && from <= end + LZW_REACH && size <= end + LZW_REACH + 1 - from)
	writes(whole(out))
)
{
	(void) end;
#define COPY(i) wasm_v128_store(out + to + (i), wasm_v128_load(out + from + (i)))
#define COPY_64(i) do { \
	COPY(i); \
	COPY((i) + 16); \
	COPY((i) + 32); \
	COPY((i) + 48); \
} while (0)
	COPY(32);
	COPY(48);
	if (size <= 64)
		return;
	uint32_t i = 64;
	_Pragma("clang loop unroll(disable)")
	for (; __builtin_expect(i < size - 64, 0); i += 64)
	LOOP(writes(i, whole(out)) keeps(i >= 64 && i <= size) lessens(size - i))
		COPY_64(i);
	COPY_64(size - 64);
#undef COPY_64
#undef COPY
}

/* Decode batches of codes until there is something else than a code with a
 * string, the last pixel, or a string that is too long for the rest. */
STEP void
lzw_batches(Lzw *z, uint8_t *out, unsigned batches)
PROMISE(
	needs(object(z, sizeof(Lzw)) && LZW_STATE(z) && z->to < z->end && object(out, z->end + LZW_ROOM))
	needs(batches >= 1 && batches <= LZW_FILLED && batches * z->w <= (8 * z->size - z->bit) / 8)
	needs(z->n == LZW_CODES || batches <= ((1u << z->w) - z->n) / LZW_BATCH)
	writes(z->n, z->w, z->bit, z->to, whole(lzw_table), whole(out))
	gives(LZW_STATE(z) && z->bit >= before(z->bit) && z->to >= before(z->to) && z->to <= z->end + LZW_REACH)
)
{
	const uint32_t end = z->end;
	const unsigned full = z->n == LZW_CODES, step = full ? 0 : LZW_BATCH, w = z->w, clear = z->clear, shift = z->bit % 8;
	uint32_t to = z->to;
	unsigned at = z->bit / 8, entry = full ? LZW_UNUSED : z->n + 1, done = 0, unread = 0;
	uint8_t picks[32];
	uint32_t scales[8];
	uint16_t batch[LZW_BATCH];
	lzw_align(picks, scales, shift, w);
	/* The codes are multiplied by four from here. */
	const vec pick0 = wasm_v128_load(picks), pick1 = wasm_v128_load(picks + 16);
	const vec scale0 = wasm_v128_load(scales), scale1 = wasm_v128_load(scales + 4);
	const vec first = wasm_i16x8_splat(clear << 2), four = SPLAT16(4), ahead = wasm_i16x8_splat(step << 2);
	vec limit = wasm_i16x8_splat((full ? LZW_CODES - 1 : z->n) << 2);
	if (!full)
		limit = wasm_i16x8_add(limit, KEPT16(0, 4, 8, 12, 16, 20, 24, 28));
	/* Others have to look at a clear code, the end and an invalid code. */
	vec special, index;
#define EXTRACT() do { \
	const vec code_ = lzw_codes(lzw_flat + at, pick0, pick1, scale0, scale1, w); \
	special = wasm_v128_or(wasm_i16x8_gt(code_, limit), wasm_i16x8_eq(wasm_v128_andnot(code_, four), first)); \
	index = lzw_places(code_); \
	IN_ORDER(special); \
	IN_ORDER(index); \
} while (0)
	EXTRACT();
	do
	LOOP(
		writes(at, to, entry, done, unread, batches, limit, special, index, whole(batch), whole(lzw_table), whole(out))
		keeps(batches >= 1 && batches <= entered(batches) && at >= entered(at) && at <= z->size && batches * w <= z->size - at)
		keeps(at + batches * w == entered(at) + entered(batches) * w)
		keeps(to >= entered(to) && to <= end + LZW_REACH && unread == 0 && LZW_ALL(index, sizeof(*lzw_table)) && LZW_TABLE(end))
		keeps(full ? entry == LZW_UNUSED : entry == z->n + 1 + done && done <= LZW_CODES && z->n + done + LZW_BATCH * batches <= 1u << w)
		lessens(batches)
	)
	{
		if (wasm_v128_any_true(special) || to >= end)
			break;
		wasm_v128_store(batch, index);
		/* The next codes are ready before they are needed. So the
		 * length of a string is known early, and a wrong
		 * prediction is found early. */
		at += w;
		limit = wasm_i16x8_add(limit, ahead);
		EXTRACT();

		/* The first pixel is also stored behind the string, for a
		 * code which repeats it. */
#define CODE(k) do { \
	const uint64_t string_ = lzw_string(batch[k], end); \
	const uint32_t from_ = string_; \
	uint32_t size_ = string_ >> 32; \
	IN_ORDER(size_); \
	vec second_ = wasm_v128_load(out + from_ + 16); \
	IN_ORDER(second_); \
	const vec start_ = wasm_v128_load(out + from_); \
	wasm_v128_store(out + to + 16, second_); \
	wasm_v128_store(out + to, start_); \
	if (__builtin_expect(size_ > LZW_SHORT, 0)) { \
		if (to > end || size_ > end - to) { \
			done += k; \
			unread = LZW_BATCH - k; \
			goto partial; \
		} \
		lzw_copy(out, to, from_, size_, end); \
	} \
	lzw_table[entry + (k)] = LZW_ENTRY(to, size_ + 1); \
	to += size_; \
	wasm_v128_store8_lane(out + to, start_, 0); \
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
	z->bit = 8 * at + shift - unread * w;
	z->to = to;
	if (!full) {
		z->n += done;
		if (z->n >> w && w < LZW_BITS)
			z->w++;
	}
}

/* Decode a few codes with all checks. Returns 1 at the end of the data, and -1
 * if a code is invalid. */
STEP int
lzw_codes_alone(Lzw *z, uint8_t *out)
PROMISE(
	needs(object(z, sizeof(Lzw)) && LZW_STATE(z) && z->to < z->end && object(out, z->end + LZW_ROOM))
	writes(z->n, z->w, z->bit, z->to, whole(lzw_table), whole(out))
	gives(LZW_STATE(z) && z->to >= before(z->to) && z->to <= z->end && (returned || z->bit > before(z->bit) || z->bit + z->w > 8 * z->size))
	gives(returned >= -1 && returned <= 1 && z->bit >= before(z->bit))
)
{
	for (int i = 0; i < LZW_BATCH && z->bit + z->w <= 8 * z->size && z->to < z->end; i++)
	LOOP(
		writes(i, z->n, z->w, z->bit, z->to, whole(lzw_table), whole(out))
		keeps(i >= 0 && i <= LZW_BATCH && LZW_STATE(z) && z->to >= entered(z->to) && z->to <= z->end && z->bit >= entered(z->bit) && (i == 0 || z->bit > entered(z->bit)))
		keeps(i > 0 || (z->bit == entered(z->bit) && z->w == entered(z->w) && z->to == entered(z->to)))
		lessens(LZW_BATCH - i)
	)
	{
		const uint8_t *const p = lzw_flat + z->bit / 8;
		const uint32_t word = p[0] | p[1] << 8 | p[2] << 16;
		const unsigned code = word >> z->bit % 8 & ((1u << z->w) - 1), clear = z->clear, width = z->w;
		z->bit += width;
		if (code == clear) {
			z->n = clear + 1;
			z->w = z->first;
			continue;
		}
		if (code == clear + 1)
			return 1;
		if (code > z->n)
			return -1;
		unsigned entry = LZW_UNUSED;
		if (z->n < LZW_CODES) {
			entry = ++z->n;
			if (z->n >> width && width < LZW_BITS)
				z->w++;
		}
		const uint64_t string = lzw_string(sizeof(*lzw_table) * code, z->end);
		const uint32_t from = string, all = string >> 32, left = z->end - z->to;
		/* A string always starts in front of the next pixel. This is what
		 * makes sure of it. */
		if (from > z->to)
			return -1;
		const uint32_t size = all < left ? all : left;
		uint8_t *const next = out + z->to;
		for (uint32_t k = 0; k < size; k++)
		COUNTS(k, size, whole(out))
			next[k] = out[from + k];
		next[size] = out[from];
		lzw_table[entry] = LZW_ENTRY(z->to, size + 1);
		z->to += size;
		/* The next batch starts here. */
		if (z->w != width)
			break;
	}
	return 0;
}

/* Decode the sub-blocks from this place of a file on to the bytes from
 * out + LZW_FRONT on. Returns the number of pixels, which is less than
 * expected if the data ends before, or -1 if a code is invalid. */
static int
lzw_decode(const uint8_t *data, int at, int file, unsigned bits, uint8_t *out, int count)
PROMISE(
	needs(file >= 0 && file <= 1 << 30 && object(data, file) && at >= 0 && at <= file && bits >= 1 && bits < LZW_BITS)
	needs(count >= 1 && count <= LZW_PIXELS && object(out, LZW_FRONT + count + LZW_ROOM))
	writes(whole(out), whole(lzw_table), whole(lzw_flat))
	gives(returned >= -1 && returned <= count)
)
{
	Lzw z;
	lzw_begin(&z, out, bits, count);
	while (z.to < z.end)
	LOOP(
		writes(at, z.n, z.w, z.bit, z.size, z.to, whole(lzw_table), whole(lzw_flat), whole(out))
		keeps(LZW_STATE(&z) && at >= 0 && at <= file && z.to >= LZW_FRONT)
		lessens(8ll * (file - at) + 8ll * z.size - z.bit)
	)
	{
		if (z.size * 8 < z.bit + LZW_BATCH * z.w) {
			z.size = lzw_join(data, file, &at, z.bit / 8, z.size);
			z.bit %= 8;
		}
		/* The width of the codes stays the same until n = 2^w. */
		unsigned batches = (z.size * 8 - z.bit) / (LZW_BATCH * z.w);
		if (z.n != LZW_CODES && batches > ((1u << z.w) - z.n) / LZW_BATCH)
			batches = ((1u << z.w) - z.n) / LZW_BATCH;
		if (batches)
			lzw_batches(&z, out, batches);
		if (z.to >= z.end)
			break;
		const int status = lzw_codes_alone(&z, out);
		if (status < 0)
			return -1;
		if (status || (z.size * 8 < z.bit + z.w && (at >= file || !data[at])))
			break;
	}
	return (z.to < z.end ? z.to : z.end) - LZW_FRONT;
}
