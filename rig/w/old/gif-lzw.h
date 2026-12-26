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
	LZW_INDEX = 8, /* the most bits of a color index */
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
#if defined(CBMC) || defined(LZW_SAYS)
#include "proofs/memory/lzw.h"

/* lzw_says() for a code without a string. This promise makes other proofs smaller. */
static void
lzw_says_other(int clear)
PROMISE(
	needs(LZW_NUMBERS && said.status == LZW_RUNNING && LZW_CAN_READ && !LZW_VALID(LZW_NEXT) && clear == (LZW_NEXT == said.clear))
	writes(said.status, said.bit, said.n, said.w)
	gives(clear ? said.status == LZW_RUNNING && said.bit == before(said.bit) + before(said.w) && said.n == said.clear + 1 && said.w == said.first :
		said.status > LZW_COMPLETE && said.status <= LZW_WRONG && said.bit == before(said.bit) && said.n == before(said.n) && said.w == before(said.w))
)
{
	(void) clear;
	lzw_says();
}
#else
#define lzw_says() ((void) 0)
#define lzw_says_other(clear) ((void) 0)
#define lzw_says_begin(bits, count, data, file, at) ((void) 0)
#define lzw_says_color(c) ((void) 0)
#define lzw_says_block(data) ((void) 0)
#define lzw_says_gone(n) ((void) 0)
#define lzw_says_end(data) ((void) 0)
#endif
/* What the functions here change, with the variables of the proofs */
#define LZW_VARIABLES whole(lzw_table), whole(lzw_flat), whole(&said), whole(said_start), whole(said_length)
#define LZW_INSIDE(entry, end) ((uint32_t) (entry) <= (end) + LZW_REACH && (entry) >> 32 <= (end) + LZW_REACH + 1 - (uint32_t) (entry))
#define LZW_TABLE(end) whichever(any_string, LZW_STRINGS, LZW_INSIDE(lzw_table[any_string], end))
#define LZW_STATE(z) ((z)->first >= 2 && (z)->first <= LZW_BITS && (z)->clear == 1u << ((z)->first - 1) && \
	(z)->w >= 2 && (z)->w <= LZW_BITS && (z)->n > (z)->clear && (z)->n <= 1u << (z)->w && \
	(z)->size <= LZW_FILLED && (z)->bit <= 8 * (z)->size && \
	(z)->end <= LZW_FRONT + LZW_PIXELS && LZW_TABLE((z)->end))

/* In promises: byte i of lzw_flat, for the place where any_byte is, if there are `gone` bytes in front of all */
#define LZW_PLACE(gone) ((uint32_t) any_byte - (gone))

/* Move the bytes which are not used yet to the front. Proof: bytewise */
static inline void
lzw_keep(unsigned used, unsigned rest)
PROMISE(
	needs(used <= LZW_FILLED && rest <= LZW_FILLED - used)
	writes(whole(lzw_flat))
	gives(any_byte < 0 || LZW_PLACE(said.gone + used) >= rest || lzw_flat[LZW_PLACE(said.gone + used)] == before(lzw_flat[LZW_PLACE(said.gone)]))
)
{
	for (unsigned i = 0; i < rest; i += 16)
	LOOP(
		writes(i, whole(lzw_flat))
		keeps(i % 16 == 0 && i <= rest + 15)
		keeps(any_byte < 0 || LZW_PLACE(said.gone + used) >= rest || lzw_flat[LZW_PLACE(said.gone + used) + (LZW_PLACE(said.gone + used) < i ? 0 : used)] ==
			entered(lzw_flat[LZW_PLACE(said.gone)]))
		lessens(rest + 15 - i)
	)
		wasm_v128_store(lzw_flat + i, wasm_v128_load(lzw_flat + used + i));
}

/* Put the bytes at this place of a file behind others. Proof: bytewise */
static inline void
lzw_add(const uint8_t *data, int file, int p, unsigned size, unsigned n)
PROMISE(
	needs(file >= 0 && file <= 1 << 30 && object(data, file) && p >= 0 && p <= file && size < LZW_FLAT && n <= 255 && n <= (unsigned) (file - p))
	writes(whole(lzw_flat))
	gives(any_byte < 0 || LZW_PLACE(said.gone) >= size + n || lzw_flat[LZW_PLACE(said.gone)] ==
		(LZW_PLACE(said.gone) < size ? before(lzw_flat[LZW_PLACE(said.gone)]) : data[p + (LZW_PLACE(said.gone) - size)]))
)
{
	if (file - p >= 256)
		for (unsigned i = 0; i < n; i += 16)
		LOOP(
			writes(i, whole(lzw_flat))
			keeps(i % 16 == 0 && i <= n + 15)
			keeps(any_byte < 0 || LZW_PLACE(said.gone) >= size || lzw_flat[LZW_PLACE(said.gone)] == entered(lzw_flat[LZW_PLACE(said.gone)]))
			keeps(any_byte < 0 || LZW_PLACE(said.gone) < size || LZW_PLACE(said.gone) - size >= n || LZW_PLACE(said.gone) - size >= i ||
				lzw_flat[LZW_PLACE(said.gone)] == data[p + (LZW_PLACE(said.gone) - size)])
			lessens(n + 15 - i)
		)
			wasm_v128_store(lzw_flat + size + i, wasm_v128_load(data + p + i));
	else
		memcpy(lzw_flat + size, data + p, n);
}

/* Join the sub-blocks from place *at of a file on, behind the bytes which are
 * not used yet. Returns the number of bytes, and 16 zeros follow them. */
static __attribute__((noinline)) unsigned
lzw_join(const uint8_t *data, int file, int *at, unsigned used, unsigned size)
PROMISE(
	needs(file >= 0 && file <= 1 << 30 && object(data, file) && object(at, sizeof(*at)) && *at >= 0 && *at <= file)
	needs(used <= size && size <= LZW_FILLED)
	needs(LZW_BYTES && said.gone <= said.size && said.size - said.gone == size && LZW_JOINED(data, file, *at))
	writes(*at, whole(lzw_flat), LZW_SAID_BYTES)
	gives(*at >= before(*at) && *at <= file && returned <= LZW_FILLED && returned >= size - used)
	gives(returned - (size - used) <= *at - before(*at))
	gives(returned >= LZW_FLAT || *at == file || data[*at] == 0)
	gives(LZW_BYTES && said.gone == before(said.gone) + used && said.size - said.gone == returned && LZW_JOINED(data, file, *at))
	gives(any_byte < 0 || (uint32_t) any_byte >= before(said.size) || said.byte == before(said.byte))
	gives(said.size - before(said.size) == returned - (size - used) && said.ended == (*at >= file || data[*at] == 0))
)
{
	const unsigned rest = size - used;
	int p = *at;
	size = rest;
	lzw_keep(used, rest);
	lzw_says_gone(used);
	while (size < LZW_FLAT && p < file && data[p])
	LOOP(
		writes(p, size, whole(lzw_flat), said.size, said.at, said.place, said.byte, said.ended)
		keeps(p >= *at && p <= file && size >= rest && size <= LZW_FILLED && size - rest <= p - *at)
		keeps(LZW_BYTES && said.gone <= said.size && said.size - said.gone == size && said.size - entered(said.size) == size - rest && LZW_JOINED(data, file, p))
		keeps(any_byte < 0 || (uint32_t) any_byte >= entered(said.size) || said.byte == entered(said.byte))
		lessens(file - p)
	)
	{
		unsigned n = data[p++];
		if (n > (unsigned) (file - p))
			n = file - p;
		lzw_add(data, file, p, size, n);
		lzw_says_block(data);
		size += n;
		p += n;
	}
	*at = p;
	lzw_says_end(data);
	memset(lzw_flat + size, 0, 16);
	return size;
}

/* In promises: how lane k gets the code number k from there on */
#define LZW_PICKED(k, picks, scales, bit, w) ((picks)[4 * (k)] == ((bit) + (k) * (w)) / 8 && (picks)[4 * (k) + 1] == ((bit) + (k) * (w)) / 8 + 1 && \
	(picks)[4 * (k) + 2] == ((bit) + (k) * (w)) / 8 + 2 && (picks)[4 * (k) + 3] == 255 && (scales)[k] == 1u << (7 - ((bit) + (k) * (w)) % 8))
/* Prepare to read eight codes of w bits which start at a bit of a byte. */
static void
lzw_align(uint8_t pick[32], uint32_t scale[8], unsigned bit, unsigned w)
PROMISE(
	needs(object(pick, 32) && object(scale, 8 * sizeof(uint32_t)) && bit < 8 && w >= 2 && w <= LZW_BITS)
	writes(whole(pick), whole(scale))
	gives(EIGHT_LANES(LZW_PICKED, pick, scale, bit, w))
)
{
	for (unsigned k = 0; k < LZW_BATCH; k++, bit += w) {
		uint8_t *const p = pick + 4 * k;
		p[0] = bit / 8;
		p[1] = bit / 8 + 1;
		p[2] = bit / 8 + 2;
		p[3] = 255;
		scale[k] = 1 << (7 - bit % 8);
	}
}

/* What lzw_begin() promises */
#define LZW_BEGINS PROMISE( \
	needs(object(z, sizeof(Lzw)) && bits >= 1 && bits <= LZW_INDEX && count >= 1 && count <= LZW_PIXELS) \
	needs(object(out, LZW_FRONT + count + LZW_ROOM)) \
	needs(LZW_BEGAN(bits, count) && LZW_AT_START) \
	writes(*z, whole(lzw_table), whole(lzw_flat), whole(out), whole(said_start), whole(said_length)) \
	gives(LZW_STATE(z) && z->to == LZW_FRONT && z->end == LZW_FRONT + count && z->bit == 0 && z->size == 0) \
	gives(whichever(any_string, (int) said.clear, lzw_table[any_string] == LZW_ENTRY(any_string, 1)) && LZW_COLORS) \
	gives(LZW_SAME(z) && LZW_KNOWS_ALL && LZW_AHEAD(out) && LZW_OUTPUT(out)) \
)

/* What the file can use, and the strings of the single colors. The other
 * entries are zero. */
static void
lzw_begin(Lzw *z, uint8_t *out, unsigned bits, uint32_t count)
LZW_BEGINS
{
	const unsigned clear = 1u << bits;
	*z = (Lzw) { .clear = clear, .first = bits + 1, .n = clear + 1, .w = bits + 1, .to = LZW_FRONT, .end = LZW_FRONT + count };
	for (int c = 0; c < 256; c++)
	LOOP(writes(c, whole(out)) keeps(c >= 0 && c <= 256 && (any_source < 0 || any_source >= c || out[any_source] == any_source)) lessens(256 - c))
		out[c] = c;
	memset(out + 256, 0, LZW_FRONT - 256);
	memset(lzw_table, 0, sizeof(lzw_table));
	for (unsigned c = 0; c < clear; c++)
	LOOP(
		writes(c, whole(lzw_table), whole(said_start), whole(said_length))
		keeps(c <= clear && whichever(any_string, LZW_STRINGS, (uint32_t) lzw_table[any_string] <= 255 && lzw_table[any_string] >> 32 <= 1))
		keeps(whichever(any_string, (int) c, lzw_table[any_string] == LZW_ENTRY(any_string, 1) && said_start[any_string] == (uint32_t) any_string && said_length[any_string] == 1))
		lessens(clear - c)
	)
	{
		lzw_table[c] = LZW_ENTRY(c, 1);
		lzw_says_color(c);
	}
}

/* In promises: the same for the first or the last four lanes, and what is in lane k then */
#define LZW_PICKS(k, bit, w) ((k) < 4 ? LZW_PICKED((k) % 4, pick0.b, scale0.w, bit, w) : LZW_PICKED((k) % 4, pick1.b, scale1.w, (bit) + 4 * (w), w))
#define LZW_LANE_CODE(k, v, bit, w, times) (LZW_LANE(v, k) == (times) * LZW_CODE_AT(lzw_flat, (bit) + (k) * (w), w))
/* With h[k] instead, CBMC can lose the values if k isn't a constant. */
#define LZW_LANE(v, k) ((uint16_t) ((k) == 0 ? (v).h[0] : (k) == 1 ? (v).h[1] : (k) == 2 ? (v).h[2] : (k) == 3 ? (v).h[3] : \
	(k) == 4 ? (v).h[4] : (k) == 5 ? (v).h[5] : (k) == 6 ? (v).h[6] : (v).h[7]))
/* The proofs only look at one lane, which can be any. */
#define LZW_ANY_LANE(F, ...) whichever(any_lane, LZW_BATCH, F(any_lane, __VA_ARGS__))

/* The next eight codes from this bit of a byte on, times four. Proof: values */
INLINE vec
lzw_codes(unsigned at, vec pick0, vec pick1, vec scale0, vec scale1, unsigned bit, unsigned w)
PROMISE(
	needs(at <= LZW_FILLED && w >= 2 && w <= LZW_BITS && bit < 8 && EIGHT_LANES(LZW_PICKS, bit, w))
	writes()
	gives(LZW_ANY_LANE(LZW_LANE_CODE, returned, 8 * at + bit, w, 4))
)
{
	(void) bit;
	const vec bytes = wasm_v128_load(lzw_flat + at), mask = wasm_i32x4_splat(((1 << w) - 1) << 2);
	const vec a = wasm_i32x4_mul(pick(bytes, pick0), scale0);
	const vec b = wasm_i32x4_mul(pick(bytes, pick1), scale1);
	return wasm_u16x8_narrow_i32x4(wasm_v128_and(wasm_u32x4_shr(a, 5), mask), wasm_v128_and(wasm_u32x4_shr(b, 5), mask));
}

/* Where the entries of these codes are in the table. Proof: values */
INLINE vec
lzw_places(vec codes)
PROMISE(
	writes()
	gives(whichever(any_lane, LZW_BATCH, LZW_LANE(returned, any_lane) == (uint16_t) (2 * LZW_LANE(codes, any_lane))))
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
	needs(LZW_KNOWS_ALL)
	needs(place % sizeof(*lzw_table) == 0 && place < sizeof(*lzw_table) * LZW_STRINGS && choose(any_string, place / sizeof(*lzw_table)))
	writes()
	gives(LZW_INSIDE(returned, end) && LZW_KNOWS(place / sizeof(*lzw_table), returned))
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

/* In promises: this pixel is the same as before, or as the one that it is a copy of. */
#define LZW_STAYS(out, i) (out)[i] == before((out)[i])
#define LZW_WITNESSES_STAY(out, to, from, start) (LZW_STAYS(out, to) && LZW_STAYS(out, from) && \
	(any_pixel < 0 || (uint32_t) any_pixel >= (to) + (start) || LZW_STAYS(out, any_pixel)) && \
	(any_source < 0 || (uint32_t) any_source >= (to) + (start) || LZW_STAYS(out, any_source)))
#define LZW_COPIED_FROM(out, to, from, start, end) (any_pixel < 0 || (uint32_t) any_pixel < (to) + (start) || (uint32_t) any_pixel >= (to) + (end) || any_source < 0 || \
	(uint32_t) any_source > (to) || (uint32_t) any_source != (from) + ((uint32_t) any_pixel - (to)) || (out)[any_pixel] == before((out)[any_source]))

/* 16 pixels. Proof: bytewise */
INLINE vec
lzw_load(const uint8_t *out, uint32_t at, uint32_t end)
PROMISE(
	needs(end <= LZW_FRONT + LZW_PIXELS && object(out, end + LZW_ROOM) && at <= end + LZW_ROOM - 16)
	writes()
	gives(returned.b[0] == out[at] && (any_source < 0 || (uint32_t) any_source < at || (uint32_t) any_source - at >= 16 || returned.b[any_source - at] == out[any_source]))
)
{
	(void) end;
	return wasm_v128_load(out + at);
}

/* The proofs also know that nothing changes at the places a and b, if they are in front of these pixels.
 * Proof: bytewise */
INLINE void
lzw_store(uint8_t *out, uint32_t at, vec v, uint32_t a, uint32_t b, uint32_t end)
PROMISE(
	needs(end <= LZW_FRONT + LZW_PIXELS && object(out, end + LZW_ROOM) && at <= end + LZW_ROOM - 16)
	writes(whole(out))
	gives(out[at] == v.b[0] && (a >= at || LZW_STAYS(out, a)) && (b >= at || LZW_STAYS(out, b)))
	gives(any_source < 0 || (uint32_t) any_source >= at || LZW_STAYS(out, any_source))
	gives(any_pixel < 0 || ((uint32_t) any_pixel >= at && (uint32_t) any_pixel - at < 16 ? out[any_pixel] == v.b[any_pixel - at] :
		(uint32_t) any_pixel >= end + LZW_ROOM || LZW_STAYS(out, any_pixel)))
)
{
	(void) a;
	(void) b;
	(void) end;
	wasm_v128_store(out + at, v);
}

/* Copy the first pixels of a string. Returns a vector that starts with the first one. */
INLINE vec
lzw_copy_first(uint8_t *out, uint32_t to, uint32_t from, uint32_t end)
PROMISE(
	needs(end <= LZW_FRONT + LZW_PIXELS && object(out, end + LZW_ROOM) && to <= end + LZW_REACH - LZW_SHORT && from <= end + LZW_REACH)
	writes(whole(out))
	gives(returned.b[0] == before(out[from]) && out[to] == before(out[from]))
	gives(LZW_COPIED_FROM(out, to, from, 0, LZW_SHORT))
	gives(any_pixel < 0 || (uint32_t) any_pixel >= to || LZW_STAYS(out, any_pixel))
	gives(any_source < 0 || (uint32_t) any_source >= to || LZW_STAYS(out, any_source))
	gives(from >= to || LZW_STAYS(out, from))
)
{
	vec second = lzw_load(out, from + 16, end);
	IN_ORDER(second);
	const vec start = lzw_load(out, from, end);
	lzw_store(out, to + 16, second, to, from, end);
	lzw_store(out, to, start, to, from, end);
	return start;
}

/* Copy 16 pixels from number i on. */
INLINE void
lzw_copy_16(uint8_t *out, uint32_t to, uint32_t from, uint32_t i, uint32_t end)
PROMISE(
	needs(end <= LZW_FRONT + LZW_PIXELS && object(out, end + LZW_ROOM) && to <= end && from < to && i >= 1 && i <= end - to + 48)
	writes(whole(out))
	gives(LZW_WITNESSES_STAY(out, to, from, i) && LZW_COPIED_FROM(out, to, from, i, i + 16))
)
{
	lzw_store(out, to + i, lzw_load(out, from + i, end), to, from, end);
}

/* Copy 64 pixels from number i on. */
INLINE void
lzw_copy_64(uint8_t *out, uint32_t to, uint32_t from, uint32_t i, uint32_t end)
PROMISE(
	needs(end <= LZW_FRONT + LZW_PIXELS && object(out, end + LZW_ROOM) && to <= end && from < to && i >= 1 && i <= end - to)
	writes(whole(out))
	gives(LZW_WITNESSES_STAY(out, to, from, i) && LZW_COPIED_FROM(out, to, from, i, i + 64))
)
{
	lzw_copy_16(out, to, from, i, end);
	lzw_copy_16(out, to, from, i + 16, end);
	lzw_copy_16(out, to, from, i + 32, end);
	lzw_copy_16(out, to, from, i + 48, end);
}

/* Copy the rest of a long string. Its first pixels are there already. Most end within 128 pixels,
 * and the last 64 don't depend on the size of those. */
INLINE void
lzw_copy(uint8_t *out, uint32_t to, uint32_t from, uint32_t size, uint32_t end)
PROMISE(
	needs(end <= LZW_FRONT + LZW_PIXELS && object(out, end + LZW_ROOM) && size > LZW_SHORT)
	needs(to <= end && size <= end - to && from < to && size <= to + 1 - from)
	needs(LZW_COPIED(out, to, from, LZW_SHORT))
	writes(whole(out))
	gives(LZW_STAYS(out, to) && LZW_STAYS(out, from) && LZW_COPIED(out, to, from, size))
	gives(any_pixel < 0 || (uint32_t) any_pixel >= to || LZW_STAYS(out, any_pixel))
	gives(any_source < 0 || (uint32_t) any_source > to || LZW_STAYS(out, any_source))
)
{
	lzw_copy_16(out, to, from, LZW_SHORT, end);
	lzw_copy_16(out, to, from, LZW_SHORT + 16, end);
	if (size <= LZW_SHORT + 32)
		return;
	uint32_t i = LZW_SHORT + 32;
	_Pragma("clang loop unroll(disable)")
	for (; __builtin_expect(i < size - 64, 0); i += 64)
	LOOP(
		writes(i, whole(out))
		keeps(i >= 64 && i <= size && out[to] == entered(out[to]) && out[from] == entered(out[from]) && LZW_COPIED(out, to, from, i))
		keeps(any_pixel < 0 || (uint32_t) any_pixel >= to || out[any_pixel] == entered(out[any_pixel]))
		keeps(any_source < 0 || (uint32_t) any_source > to || out[any_source] == entered(out[any_source]))
		lessens(size - i)
	)
		lzw_copy_64(out, to, from, i, end);
	lzw_copy_64(out, to, from, size - 64, end);
}

typedef struct {
	uint32_t to;                /* behind the string */
	int late;                   /* It is too long for the rest. */
} LzwPlace;

/* Copy a string, and enter the next one. The first pixel is also stored behind the string,
 * for a code which repeats it. */
INLINE LzwPlace
lzw_one(uint8_t *out, uint32_t to, uint32_t end, unsigned place, unsigned entry)
PROMISE(
	needs(end <= LZW_FRONT + LZW_PIXELS && object(out, end + LZW_ROOM) && to <= end + LZW_REACH - LZW_SHORT && LZW_TABLE(end))
	needs(place % sizeof(*lzw_table) == 0 && place < sizeof(*lzw_table) * LZW_CODES && entry < LZW_STRINGS)
	needs(LZW_NUMBERS && said.end == end && LZW_KNOWS_ALL)
	needs(LZW_AHEAD(out) && LZW_OUTPUT(out))
	needs(said.status == LZW_RUNNING ? said.to == to && to < end && LZW_CAN_READ && place == sizeof(*lzw_table) * LZW_NEXT && LZW_VALID(LZW_NEXT) &&
		(said.n < LZW_CODES ? entry == said.n + 1 : entry >= LZW_UNUSED) : said.status == LZW_COMPLETE && to >= end && said.to >= end)
	writes(whole(lzw_table), whole(out), LZW_SAID)
	gives(LZW_NUMBERS && LZW_TABLE(end) && LZW_KNOWS_ALL && LZW_OUTPUT(out))
	gives(returned.late || (returned.to >= to && (returned.to <= to + LZW_SHORT || returned.to <= end) && LZW_AHEAD(out)))
	gives(!returned.late || (returned.to == to && said.status == before(said.status) && said.to == before(said.to) && said.n == before(said.n) &&
		said.w == before(said.w) && said.bit == before(said.bit)))
	gives(returned.late || before(said.status) != LZW_RUNNING || (said.status == (returned.to >= end ? LZW_COMPLETE : LZW_RUNNING) && said.to == returned.to &&
		said.n == before(said.n) + (before(said.n) < LZW_CODES) && said.bit == before(said.bit) + before(said.w) &&
		said.w == before(said.w) + (before(said.w) < LZW_BITS && said.n >> before(said.w))))
	gives(before(said.status) == LZW_RUNNING || (said.status == before(said.status) && said.to == before(said.to)))
)
{
	const uint64_t string = lzw_string(place, end);
	const uint32_t from = string;
	uint32_t size = string >> 32;
	IN_ORDER(size);
	const vec start = lzw_copy_first(out, to, from, end);
	if (__builtin_expect(size > LZW_SHORT, 0)) {
		if (to > end || size > end - to)
			return (LzwPlace) { to, 1 };
		lzw_copy(out, to, from, size, end);
	}
	lzw_table[entry] = LZW_ENTRY(to, size + 1);
	wasm_v128_store8_lane(out + to + size, start, 0);
	lzw_says();
	return (LzwPlace) { to + size, 0 };
}

typedef struct {
	uint32_t to;                /* behind the strings */
	unsigned used;              /* so many codes, less than eight if the next string is too long for the rest */
} LzwPlaces;

/* In promises: code number k from here on has this place in the table, and a string */
#define LZW_BATCH_CODE(k, batch, code) ((batch)[k] == sizeof(*lzw_table) * (code) && (code) != said.clear && (code) != said.clear + 1 && \
	(code) <= (said.n < LZW_CODES ? said.n + (k) : LZW_CODES - 1))
#define LZW_IS_NEXT(k, batch) LZW_BATCH_CODE(k, batch, LZW_CODE_AT(lzw_flat, LZW_BIT + (k) * said.w, said.w))
#define LZW_SAID_MORE(codes) (said.bit == before(said.bit) + (codes) * before(said.w) && said.n == (before(said.n) < LZW_CODES ? before(said.n) + (codes) : LZW_CODES) && \
	said.w == before(said.w) + (before(said.w) < LZW_BITS && said.n >> before(said.w)))

/* In promises: the reader can copy the strings of the next codes, whose lanes are in `batch`, unless all pixels are there. */
#define LZW_READY(out, to, end, entry, codes, lanes) (said.status == LZW_RUNNING ? said.to == (to) && (to) < (end) && said.bit + (codes) * said.w <= 8ull * said.size && \
	(said.n < LZW_CODES ? (entry) == said.n + 1 && said.n + (codes) <= 1u << said.w : (entry) >= LZW_UNUSED && (entry) + (codes) <= LZW_STRINGS) && (lanes) : \
	said.status == LZW_COMPLETE && (to) >= (end) && said.to >= (end))
#define LZW_GOES_ON(place, end, codes) (LZW_NUMBERS && LZW_TABLE(end) && LZW_KNOWS_ALL && (place).used <= (codes) && \
	(said.status == LZW_RUNNING ? (place).to == said.to && (place).to < (end) && LZW_SAID_MORE((place).used) : said.status == LZW_COMPLETE && (place).to >= (end) && said.to >= (end)))

#ifdef CBMC
/* What is true for any lane is true for lane k. Proof: choose */
static void
lzw_says_lane(const uint16_t batch[LZW_BATCH], int k)
PROMISE(
	needs(k >= 0 && k < LZW_BATCH && object(batch, LZW_BATCH * sizeof(*batch)) && LZW_NUMBERS && LZW_ANY_LANE(LZW_IS_NEXT, batch) && choose(any_lane, k))
	writes()
	gives(LZW_IS_NEXT(k, batch))
)
{
	(void) batch;
	(void) k;
}
#else
#define lzw_says_lane(batch, k) ((void) 0)
#endif

/* Copy the strings of four codes, which are at these places of the table. */
INLINE LzwPlaces
lzw_four(uint8_t *out, uint32_t to, uint32_t end, const uint16_t batch[4], unsigned entry)
PROMISE(
	needs(end <= LZW_FRONT + LZW_PIXELS && object(out, end + LZW_ROOM) && to <= end + LZW_REACH - 4 * LZW_SHORT && LZW_TABLE(end) && object(batch, 4 * sizeof(*batch)))
	needs(LZW_NUMBERS && said.end == end && LZW_KNOWS_ALL && LZW_AHEAD(out) && LZW_OUTPUT(out))
	needs(batch[0] < sizeof(*lzw_table) * LZW_CODES && batch[1] < sizeof(*lzw_table) * LZW_CODES && batch[2] < sizeof(*lzw_table) * LZW_CODES && batch[3] < sizeof(*lzw_table) * LZW_CODES)
	needs(batch[0] % sizeof(*lzw_table) == 0 && batch[1] % sizeof(*lzw_table) == 0 && batch[2] % sizeof(*lzw_table) == 0 && batch[3] % sizeof(*lzw_table) == 0)
	needs(entry <= LZW_STRINGS - 4 && LZW_READY(out, to, end, entry, 4, FOUR_LANES(LZW_IS_NEXT, batch)))
	writes(whole(lzw_table), whole(out), LZW_SAID)
	gives(LZW_GOES_ON(returned, end, 4) && LZW_OUTPUT(out) && (returned.used < 4 || LZW_AHEAD(out)))
	gives(returned.to >= to && (returned.to <= to + 4 * LZW_SHORT || returned.to <= end + 3 * LZW_SHORT) && (before(said.status) == LZW_RUNNING || said.status == LZW_COMPLETE))
)
{
#define CODE(k) do { \
	const LzwPlace next_ = lzw_one(out, to, end, batch[k], entry + (k)); \
	if (next_.late) \
		return (LzwPlaces) { to, k }; \
	to = next_.to; \
} while (0)
	CODE(0);
	CODE(1);
	CODE(2);
	CODE(3);
#undef CODE
	return (LzwPlaces) { to, 4 };
}

/* And of eight codes. The place is in front of the last pixel. */
INLINE LzwPlaces
lzw_eight(uint8_t *out, uint32_t to, uint32_t end, const uint16_t batch[LZW_BATCH], unsigned entry)
PROMISE(
	needs(end <= LZW_FRONT + LZW_PIXELS && object(out, end + LZW_ROOM) && to < end && LZW_TABLE(end) && object(batch, LZW_BATCH * sizeof(*batch)))
	needs(LZW_NUMBERS && said.end == end && LZW_KNOWS_ALL && LZW_AHEAD(out) && LZW_OUTPUT(out) && said.status == LZW_RUNNING)
	needs(entry <= LZW_STRINGS - LZW_BATCH && LZW_READY(out, to, end, entry, LZW_BATCH, LZW_ANY_LANE(LZW_IS_NEXT, batch)))
	writes(whole(lzw_table), whole(out), LZW_SAID)
	gives(LZW_GOES_ON(returned, end, LZW_BATCH) && LZW_OUTPUT(out) && (returned.used < LZW_BATCH || LZW_AHEAD(out)))
	gives(returned.to >= to && returned.to <= end + LZW_REACH)
)
{
	lzw_says_lane(batch, 0);
	lzw_says_lane(batch, 1);
	lzw_says_lane(batch, 2);
	lzw_says_lane(batch, 3);
	lzw_says_lane(batch, 4);
	lzw_says_lane(batch, 5);
	lzw_says_lane(batch, 6);
	lzw_says_lane(batch, 7);
	const LzwPlaces half = lzw_four(out, to, end, batch, entry);
	if (half.used < 4)
		return half;
	const LzwPlaces all = lzw_four(out, half.to, end, batch + 4, entry + 4);
	return (LzwPlaces) { all.to, 4 + all.used };
}

/* In promises: with `most` as the largest code of lane 0, this lane is four times the largest one that it can have, */
#define LZW_LANE_LIMIT(k, limit, most, full) (LZW_LANE(limit, k) == 4 * ((full) ? LZW_CODES - 1 : (most) + (k)))
/* and it has a usual code, or `special` says that it hasn't. */
#define LZW_LANE_USUAL(k, special, codes, times, most, full) (LZW_LANE(special, k) != 0 || (LZW_LANE(codes, k) <= (times) * ((full) ? LZW_CODES - 1 : (most) + (k)) && \
	LZW_LANE(codes, k) != (times) * said.clear && LZW_LANE(codes, k) != (times) * (said.clear + 1)))
#define LZW_LANE_IS(k, v, x) (LZW_LANE(v, k) == (x))

/* The lanes which aren't zero have a code that needs another look: a clear code, the end or one that isn't in
 * the table. `first` is four times the clear code. Proof: values */
INLINE vec
lzw_special(vec codes, vec limit, vec first, vec four, unsigned most, int full)
PROMISE(
	needs((full || most <= LZW_CODES) && LZW_ANY_LANE(LZW_LANE_LIMIT, limit, most, full) && LZW_NUMBERS)
	needs(whichever(any_lane, LZW_BATCH, LZW_LANE(codes, any_lane) <= 4 * (LZW_CODES - 1) && LZW_LANE(codes, any_lane) % 4 == 0))
	needs(LZW_ANY_LANE(LZW_LANE_IS, first, 4 * said.clear) && LZW_ANY_LANE(LZW_LANE_IS, four, 4))
	writes()
	gives(LZW_ANY_LANE(LZW_LANE_USUAL, returned, codes, 4, most, full))
)
{
	(void) most;
	(void) full;
	return wasm_v128_or(wasm_i16x8_gt(codes, limit), wasm_i16x8_eq(wasm_v128_andnot(codes, four), first));
}

typedef struct {
	uint32_t to;                /* behind the last string */
	unsigned at;                /* the first byte behind the last batch */
	unsigned done, unread;      /* codes that were used, and those of the last batch which weren't */
} LzwBatches;

/* Decode batches of codes which start at a bit of this byte, until there is something else than a code
 * with a string, the last pixel, or a string that is too long for the rest. n is the largest code that
 * can be next. Proof: values */
INLINE LzwBatches
lzw_repeat(uint8_t *out, uint32_t to, uint32_t end, unsigned at, unsigned shift, unsigned w, unsigned n, unsigned clear, unsigned batches)
PROMISE(
	needs(end <= LZW_FRONT + LZW_PIXELS && object(out, end + LZW_ROOM) && LZW_TABLE(end) && shift < 8 && at <= LZW_FILLED)
	needs(batches >= 1 && batches <= LZW_CODES / LZW_BATCH && w >= 2 && w <= LZW_BITS && 8 * (at + batches * w) + shift <= 8 * (said.size - said.gone))
	needs(LZW_NUMBERS && said.end == end && said.clear == clear && LZW_KNOWS_ALL && LZW_AHEAD(out) && LZW_OUTPUT(out))
	needs(said.status == LZW_RUNNING && said.to == to && to < end && said.n == n && said.w == w && LZW_BIT == 8 * at + shift)
	needs(n == LZW_CODES || n + LZW_BATCH * batches <= 1u << w)
	writes(whole(lzw_table), whole(out), LZW_SAID)
	gives(LZW_NUMBERS && LZW_TABLE(end) && LZW_KNOWS_ALL && LZW_OUTPUT(out) && (LZW_AHEAD(out) || LZW_CAN_READ))
	gives(returned.to >= to && returned.to <= end + LZW_REACH && returned.done <= LZW_CODES && (n == LZW_CODES || n + returned.done <= 1u << w))
	gives(8 * returned.at + shift <= 8 * (said.size - said.gone) && returned.unread <= LZW_BATCH && 8 * returned.at >= 8 * at + returned.unread * w)
	gives(said.status == LZW_RUNNING ? said.to == returned.to && returned.to < end && said.n == (n == LZW_CODES ? n : n + returned.done) &&
		said.w == w + (w < LZW_BITS && said.n >> w) && LZW_BIT == 8 * returned.at + shift - returned.unread * w :
		said.status == LZW_COMPLETE && returned.to >= end && said.to >= end)
)
{
	const unsigned full = n == LZW_CODES, step = full ? 0 : LZW_BATCH;
	unsigned entry = full ? LZW_UNUSED : n + 1, done = 0, unread = 0;
	uint8_t picks[32];
	uint32_t scales[8];
	uint16_t batch[LZW_BATCH];
	lzw_align(picks, scales, shift, w);
	/* The codes are multiplied by four from here. */
	const vec pick0 = wasm_v128_load(picks), pick1 = wasm_v128_load(picks + 16);
	const vec scale0 = wasm_v128_load(scales), scale1 = wasm_v128_load(scales + 4);
	const vec first = wasm_i16x8_splat(clear << 2), four = SPLAT16(4), ahead = wasm_i16x8_splat(step << 2);
	vec limit = wasm_i16x8_splat((full ? LZW_CODES - 1 : n) << 2);
	if (!full)
		limit = wasm_i16x8_add(limit, KEPT16(0, 4, 8, 12, 16, 20, 24, 28));
	vec codes = lzw_codes(at, pick0, pick1, scale0, scale1, shift, w);
	vec special = lzw_special(codes, limit, first, four, n, full), index = lzw_places(codes);
	IN_ORDER(special);
	IN_ORDER(index);
	do
	LOOP(
		writes(at, to, entry, done, unread, batches, limit, codes, special, index, whole(batch), whole(lzw_table), whole(out), LZW_SAID)
		keeps(batches >= 1 && batches <= entered(batches) && at >= entered(at) && at <= LZW_FILLED && 8 * (at + batches * w) + shift <= 8 * (said.size - said.gone))
		keeps(to >= entered(to) && to <= end + LZW_REACH && unread == 0 && LZW_TABLE(end))
		keeps(full ? entry == LZW_UNUSED : entry == n + 1 + done && done <= LZW_CODES && n + done + LZW_BATCH * batches <= 1u << w)
		keeps(done <= LZW_CODES - LZW_BATCH * batches)
		keeps(LZW_NUMBERS && LZW_KNOWS_ALL && LZW_AHEAD(out) && LZW_OUTPUT(out))
		keeps(said.status == LZW_RUNNING ? said.to == to && to < end && said.n == (full ? LZW_CODES : n + done) && said.w == w && LZW_BIT == 8 * at + shift :
			said.status == LZW_COMPLETE && to >= end && said.to >= end)
		keeps(LZW_ANY_LANE(LZW_LANE_LIMIT, limit, n + done, full) && LZW_ANY_LANE(LZW_LANE_USUAL, special, index, sizeof(*lzw_table), n + done, full))
		keeps(LZW_ANY_LANE(LZW_LANE_CODE, index, 8 * at + shift, w, sizeof(*lzw_table)))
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
		codes = lzw_codes(at, pick0, pick1, scale0, scale1, shift, w);
		special = lzw_special(codes, limit, first, four, n + done + LZW_BATCH, full);
		index = lzw_places(codes);
		IN_ORDER(special);
		IN_ORDER(index);

		const LzwPlaces place = lzw_eight(out, to, end, batch, entry);
		to = place.to;
		if (place.used < LZW_BATCH) {
			done += place.used;
			unread = LZW_BATCH - place.used;
			break;
		}
		done += LZW_BATCH;
		entry += step;
	} while (--batches);
	return (LzwBatches) { to, at, done, unread };
}

/* Decode so many batches, if nothing stops lzw_repeat(). */
STEP void
lzw_batches(Lzw *z, uint8_t *out, unsigned batches)
PROMISE(
	needs(object(z, sizeof(Lzw)) && LZW_STATE(z) && z->to < z->end && object(out, z->end + LZW_ROOM))
	needs(batches >= 1 && batches <= LZW_CODES / LZW_BATCH && batches * z->w <= (8 * z->size - z->bit) / 8)
	needs(z->n == LZW_CODES || batches <= ((1u << z->w) - z->n) / LZW_BATCH)
	needs(LZW_SAME(z) && LZW_KNOWS_ALL && LZW_AHEAD(out) && LZW_OUTPUT(out))
	writes(z->n, z->w, z->bit, z->to, whole(lzw_table), whole(out), LZW_SAID)
	gives(LZW_STATE(z) && z->bit >= before(z->bit) && z->to >= before(z->to) && z->to <= z->end + LZW_REACH)
	gives(LZW_SAME(z) && LZW_KNOWS_ALL && LZW_OUTPUT(out) && (LZW_AHEAD(out) || LZW_CAN_READ))
)
{
	const unsigned w = z->w, shift = z->bit % 8;
	const LzwBatches b = lzw_repeat(out, z->to, z->end, z->bit / 8, shift, w, z->n, z->clear, batches);
	z->bit = 8 * b.at + shift - b.unread * w;
	z->to = b.to;
	if (z->n < LZW_CODES) {
		z->n += b.done;
		if (z->n >> w && w < LZW_BITS)
			z->w++;
	}
}

/* Copy a string pixel by pixel, and the first one also behind it. */
static inline void
lzw_copy_alone(uint8_t *out, uint32_t to, uint32_t from, uint32_t size, uint32_t end)
PROMISE(
	needs(end <= LZW_FRONT + LZW_PIXELS && object(out, end + LZW_ROOM) && to < end && size >= 1 && size <= end - to && from < to)
	writes(whole(out))
	gives(out[to] == before(out[from]) && out[to + size] == out[to] && LZW_STAYS(out, from) && LZW_COPIED(out, to, from, size))
	gives(any_pixel < 0 || (uint32_t) any_pixel >= to || LZW_STAYS(out, any_pixel))
	gives(any_source < 0 || (uint32_t) any_source >= to || LZW_STAYS(out, any_source))
)
{
	(void) end;
	for (uint32_t k = 0; k < size; k++)
	LOOP(
		writes(k, whole(out))
		keeps(k <= size && out[from] == entered(out[from]) && (k == 0 || out[to] == out[from]) && LZW_COPIED(out, to, from, k))
		keeps(any_pixel < 0 || (uint32_t) any_pixel >= to || out[any_pixel] == entered(out[any_pixel]))
		keeps(any_source < 0 || (uint32_t) any_source >= to || out[any_source] == entered(out[any_source]))
		lessens(size - k)
	)
		out[to + k] = out[from + k];
	out[to + size] = out[from];
}

/* Use the string of this code, up to the last pixel. */
static inline void
lzw_one_alone(Lzw *z, uint8_t *out, unsigned code)
PROMISE(
	needs(object(z, sizeof(Lzw)) && LZW_STATE(z) && z->to >= LZW_FRONT && z->to < z->end && object(out, z->end + LZW_ROOM))
	needs(LZW_NUMBERS && LZW_KNOWS_ALL && LZW_OUTPUT(out))
	needs(said.status == LZW_RUNNING && said.end == z->end && said.to == z->to && said.n == z->n && said.w == z->w)
	needs(LZW_CAN_READ && code == LZW_NEXT && LZW_VALID(code))
	writes(z->n, z->w, z->to, whole(lzw_table), whole(out), LZW_SAID)
	gives(LZW_STATE(z) && z->to > before(z->to) && z->to <= z->end)
	gives(LZW_NUMBERS && LZW_KNOWS_ALL && LZW_AHEAD(out) && LZW_OUTPUT(out) && said.bit == before(said.bit) + before(said.w))
	gives(z->to < z->end ? said.status == LZW_RUNNING && said.to == z->to && said.n == z->n && said.w == z->w : said.status == LZW_COMPLETE && said.to >= said.end)
)
{
	unsigned entry = LZW_UNUSED;
	if (z->n < LZW_CODES) {
		entry = ++z->n;
		if (z->n >> z->w && z->w < LZW_BITS)
			z->w++;
	}
	const uint64_t string = lzw_string(sizeof(*lzw_table) * code, z->end);
	const uint32_t all = string >> 32, left = z->end - z->to, size = all < left ? all : left;
	lzw_copy_alone(out, z->to, string, size, z->end);
	lzw_table[entry] = LZW_ENTRY(z->to, size + 1);
	lzw_says();
	z->to += size;
}

/* Decode a few codes with all checks. Returns 1 at the end of the data. That can also be a code
 * which isn't in the table. Proof: separate */
STEP int
lzw_codes_alone(Lzw *z, uint8_t *out)
PROMISE(
	needs(object(z, sizeof(Lzw)) && LZW_STATE(z) && z->to >= LZW_FRONT && z->to < z->end && object(out, z->end + LZW_ROOM))
	needs(LZW_SAME(z) && LZW_KNOWS_ALL && LZW_OUTPUT(out) && (LZW_AHEAD(out) || LZW_CAN_READ))
	writes(z->n, z->w, z->bit, z->to, whole(lzw_table), whole(out), LZW_SAID)
	gives(LZW_OUTPUT(out) && LZW_NUMBERS && (returned == 0 ? LZW_SAME(z) && LZW_KNOWS_ALL && LZW_AHEAD(out) :
		said.status > LZW_COMPLETE && z->to < z->end && z->to == said.to))
	gives(LZW_STATE(z) && z->to >= before(z->to) && z->to <= z->end && (returned || z->bit > before(z->bit) || z->bit + z->w > 8 * z->size))
	gives(z->bit >= before(z->bit))
)
{
	for (int i = 0; i < LZW_BATCH && z->bit + z->w <= 8 * z->size && z->to < z->end; i++)
	LOOP(
		writes(i, z->n, z->w, z->bit, z->to, whole(lzw_table), whole(out), LZW_SAID)
		keeps(LZW_SAME(z) && LZW_KNOWS_ALL && LZW_OUTPUT(out) && (LZW_AHEAD(out) || (i == 0 && LZW_CAN_READ)))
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
			lzw_says_other(1);
			continue;
		}
		if (code == clear + 1 || code > z->n) {
			lzw_says_other(0);
			return 1;
		}
		lzw_one_alone(z, out, code);
		/* The next batch starts here. */
		if (z->w != width)
			break;
	}
	return 0;
}

/* Join more sub-blocks if necessary, and decode as much as possible of them. Returns whether that was
 * all: the pixels are complete, or the data has ended. */
static inline int
lzw_go_on(Lzw *z, const uint8_t *data, int file, int *at, uint8_t *out)
PROMISE(
	needs(file >= 0 && file <= 1 << 30 && object(data, file) && object(at, sizeof(*at)) && *at >= 0 && *at <= file)
	needs(object(z, sizeof(Lzw)) && LZW_STATE(z) && object(out, z->end + LZW_ROOM) && LZW_SAME(z) && said.status == LZW_RUNNING)
	needs(LZW_KNOWS_ALL && LZW_AHEAD(out) && LZW_OUTPUT(out) && LZW_BYTES && LZW_JOINED(data, file, *at))
	needs(z->size == 0 || said.ended == (*at >= file || data[*at] == 0))
	writes(*at, z->n, z->w, z->bit, z->size, z->to, whole(lzw_table), whole(lzw_flat), whole(out), LZW_SAID, LZW_SAID_BYTES)
	gives(*at >= before(*at) && *at <= file && LZW_COLORS && LZW_OUTPUT(out) && LZW_BYTES && LZW_FOUND(data, file))
	gives(any_byte < 0 || (uint32_t) any_byte >= before(said.size) || said.byte == before(said.byte))
	gives(returned || (LZW_STATE(z) && LZW_SAME(z) && said.status == LZW_RUNNING && LZW_KNOWS_ALL && LZW_AHEAD(out) && LZW_JOINED(data, file, *at) && said.ended == (*at >= file || data[*at] == 0)))
	gives(returned || 8ll * *at - 8ll * z->size + z->bit > 8ll * before(*at) - 8ll * before(z->size) + before(z->bit))
	gives(!returned || (said.status == LZW_COMPLETE ? z->to >= z->end && said.to >= said.end : said.status > LZW_COMPLETE && z->to < z->end && z->to == said.to && z->to >= LZW_FRONT))
)
{
	if (z->size * 8 < z->bit + LZW_BATCH * z->w) {
		z->size = lzw_join(data, file, at, z->bit / 8, z->size);
		z->bit %= 8;
	}
	/* The width of the codes stays the same until n = 2^w. */
	unsigned batches = (z->size * 8 - z->bit) / (LZW_BATCH * z->w);
	if (z->n != LZW_CODES && batches > ((1u << z->w) - z->n) / LZW_BATCH)
		batches = ((1u << z->w) - z->n) / LZW_BATCH;
	if (batches)
		lzw_batches(z, out, batches);
	if (z->to >= z->end)
		return 1;
	if (lzw_codes_alone(z, out) || z->to >= z->end)
		return 1;
	const int ended = z->size * 8 < z->bit + z->w && (*at >= file || !data[*at]);
	if (ended)
		lzw_says();
	return ended;
}

/* What lzw_decode() promises, about lzw_says() for its arguments (proofs/memory/lzw.h):
 * the codes begin with bits + 1 bits, and they are in the bytes of the sub-blocks of
 * this file from `at` on. A code in front of the clear code is the color with its
 * number. Each pixel in front of said.to is a copy of its source. Those are all pixels,
 * or the data is damaged and has no more. */
#define LZW_DECODES PROMISE( \
	needs(file >= 0 && file <= 1 << 30 && object(data, file) && at >= 0 && at <= file && bits >= 1 && bits <= LZW_INDEX) \
	needs(count >= 1 && count <= LZW_PIXELS && object(out, LZW_FRONT + count + LZW_ROOM)) \
	writes(whole(out), LZW_VARIABLES) \
	gives(LZW_BEGAN(bits, count) && LZW_FILE(data, file) && said.from == (uint32_t) at && LZW_COLORS && LZW_FOUND(data, file) && LZW_OUTPUT(out)) \
	gives(said.status == LZW_COMPLETE ? returned == (uint32_t) count && said.to >= said.end : \
		said.status > LZW_COMPLETE && returned < (uint32_t) count && returned == said.to - LZW_FRONT) \
)

/* Decode the sub-blocks from this place of a file on to the bytes from
 * out + LZW_FRONT on. Returns the number of pixels, which is less than
 * expected if the data ends before. */
static uint32_t
lzw_decode(const uint8_t *data, int at, int file, unsigned bits, uint8_t *out, int count)
LZW_DECODES
{
	Lzw z;
	lzw_says_begin(bits, count, data, file, at);
	lzw_begin(&z, out, bits, count);
	for (;;)
	LOOP(
		writes(at, z.n, z.w, z.bit, z.size, z.to, whole(lzw_table), whole(lzw_flat), whole(out), LZW_SAID, LZW_SAID_BYTES)
		keeps(LZW_STATE(&z) && at >= 0 && at <= file && LZW_BEGAN(bits, count) && said.from == (uint32_t) entered(at))
		keeps(LZW_SAME(&z) && said.status == LZW_RUNNING && LZW_KNOWS_ALL && LZW_AHEAD(out) && LZW_OUTPUT(out) && LZW_BYTES && LZW_JOINED(data, file, at))
		keeps(z.size == 0 || said.ended == (at >= file || data[at] == 0))
		lessens(8ll * (file - at) + 8ll * z.size - z.bit)
	)
		if (lzw_go_on(&z, data, file, &at, out))
			break;
	return (z.to < z.end ? z.to : z.end) - LZW_FRONT;
}
