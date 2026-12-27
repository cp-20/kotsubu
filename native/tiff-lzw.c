#define KNOWS_LZW
#include "tiff-lzw.h"
#include <stdlib.h>
#include <string.h>
#include "simd.h"

enum {
	CLEAR = 256, END,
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

/* The bytes, and entries for the codes which are only bytes */
static void
put_single_bytes(uint8_t *out, uint32_t *string)
PROMISE(
	needs(object(out, LZW_FRONT) && object(string, sizeof(uint32_t) * LZW_STRINGS))
	writes(whole(out), whole(string))
	gives(whichever(any_string, LZW_STRINGS, string[any_string] <= 255))
)
{
	memset(string, 0, sizeof(uint32_t) * LZW_STRINGS);
	for (int c = 0; c < 256; c++)
	LOOP(
		writes(c, whole(out), whole(string))
		keeps(c >= 0 && c <= 256 && whichever(any_string, LZW_STRINGS, string[any_string] <= 255))
		lessens(256 - c)
	)
	{
		out[c] = c;
		string[2 * c] = string[2 * c + 1] = c;
	}
	memset(out + 256, 0, LZW_FRONT - 256);
}

static void
clear_table(TiffLzw *z)
{
	z->next = LZW_FIRST;
	z->width = 9;
	z->from = z->to = z->done;
}

TiffLzw *
tiff_lzw_new(size_t total, size_t most)
{
	const size_t enough = LZW_KEPT + 2 * most + REACH + 2 * LONGEST;
	TiffLzw *const z = malloc(planned_constant(sizeof(TiffLzw), PLAN_LZW));
	const size_t room = LZW_FRONT + (total < enough ? total : enough);
	uint8_t *const out = malloc(planned(room + LZW_SLACK, PLAN_LZW_OUTPUT(total, most)));
	uint32_t *const string = malloc(planned_constant(sizeof(uint32_t) * LZW_STRINGS, PLAN_LZW_STRINGS));
	if (!z || !out || !string) {
		free(z);
		free(out);
		free(string);
		return NULL;
	}
	put_single_bytes(out, string);
	*z = (TiffLzw) { .out = out, .room = room, .string = string, .done = LZW_FRONT };
	clear_table(z);
	return z;
}

void
tiff_lzw_free(TiffLzw *z)
{
	if (z) {
		free(z->out);
		free(z->string);
	}
	free(z);
}

void
tiff_lzw_start(TiffLzw *z, const uint8_t *in, size_t size)
{
	z->bit = 0;
	/* The data begins with a clear code. */
	z->old = size >= 2 && in[0] == 0 && in[1] & 1;
	z->done = LZW_FRONT;
	clear_table(z);
}

/* The strings of the table and the output from `start` on move to the front. */
static void
move_strings(TiffLzw *z, size_t *start)
PROMISE(
	needs(TIFF_LZW(z) && object(start, sizeof(*start)) && *start >= LZW_FRONT && *start <= z->done)
	writes(*start, z->done, z->from, z->to, whole(z->string), whole(z->out))
	gives(LZW_STATE(z) && *start >= LZW_FRONT && *start <= z->done)
)
{
	/* The strings of a full table can be far behind. */
	const size_t end = z->next > LZW_CODES ? z->to : z->done;
	const int apart = *start >= end;
	const size_t first = apart || z->from < *start ? z->from : *start, shift = first - LZW_FRONT;
	/* There is also a byte behind the last string. */
	const size_t strings = (apart ? end : z->done + 1) - first, rows = z->done - *start;
	memmove(z->out + LZW_FRONT, z->out + first, strings);
	if (apart)
		memmove(z->out + LZW_FRONT + strings, z->out + *start, rows + 1);
	uint32_t *const string = z->string;
	for (unsigned i = 256 + LZW_FIRST; i < 256 + z->next; i++)
	LOOP(
		writes(i, whole(string))
		keeps(i >= 256 + LZW_FIRST && i <= 256 + LZW_CODES + 1 && LZW_TABLE(z))
		lessens(256 + LZW_CODES + 1 - i)
	)
		string[i] = string[i] > shift ? string[i] - shift : 0;
	*start = apart ? LZW_FRONT + strings : *start - shift;
	z->done = *start + rows;
	z->to -= shift;
	z->from -= shift;
}

/* Prepare to read eight codes of w bits which start at a bit of a byte. */
static void
align_codes(uint8_t pick[32], uint32_t scale[8], unsigned bit, unsigned w)
PROMISE(
	needs(object(pick, 32) && object(scale, 8 * sizeof(uint32_t)) && bit < 8 && w >= 9 && w <= 12)
	writes(whole(pick), whole(scale))
)
{
	for (unsigned k = 0; k < BATCH; k++, bit += w)
	LOOP(
		writes(k, bit, whole(pick), whole(scale))
		keeps(k <= BATCH && bit < 8 + 12 * k + 1)
		lessens(BATCH - k)
	)
	{
		uint8_t *const p = pick + 4 * k;
		p[0] = bit / 8 + 2;
		p[1] = bit / 8 + 1;
		p[2] = bit / 8;
		p[3] = 255;
		/* Now the last bit of the code is bit 24 - bit % 8 - w. Move it to bit 15. */
		scale[k] = 1u << (bit % 8 + w - 9);
	}
}

/* In promises: codes times four, and the places of their entries in the table, which has four
 * bytes for each */
#define FOURFOLD(x, most) ((uint16_t) (x) % 4 == 0 && (uint16_t) (x) <= 4 * (most))
#define ALL_FOURFOLD(v, most) (FOURFOLD((v).h[0], most) && FOURFOLD((v).h[1], most) && FOURFOLD((v).h[2], most) && FOURFOLD((v).h[3], most) && \
	FOURFOLD((v).h[4], most) && FOURFOLD((v).h[5], most) && FOURFOLD((v).h[6], most) && FOURFOLD((v).h[7], most))

/* The next eight codes, times four. Proof: values */
INLINE vec
next_codes(const uint8_t *p, vec pick0, vec pick1, vec scale0, vec scale1, unsigned w)
PROMISE(
	needs(object(p, 16) && w >= 9 && w <= 12)
	writes()
	gives(ALL_FOURFOLD(returned, LZW_CODES - 1))
)
{
	const vec bytes = wasm_v128_load(p), mask = wasm_i32x4_splat(((1 << w) - 1) << 2);
	const vec a = wasm_i32x4_mul(wasm_i8x16_swizzle(bytes, pick0), scale0);
	const vec b = wasm_i32x4_mul(wasm_i8x16_swizzle(bytes, pick1), scale1);
	return wasm_u16x8_narrow_i32x4(wasm_v128_and(wasm_u32x4_shr(a, 13), mask), wasm_v128_and(wasm_u32x4_shr(b, 13), mask));
}

/* The places of their entries. Proof: values */
INLINE vec
entries_of(vec codes)
PROMISE(
	needs(ALL_FOURFOLD(codes, LZW_CODES - 1))
	writes()
	gives(ALL_FOURFOLD(returned, LZW_CODES + CLEAR - 1))
)
{
	return wasm_i16x8_add(codes, wasm_u16x8_min(codes, SPLAT16(CLEAR << 2)));
}

/* An entry of the table. Proof: choose */
INLINE uint32_t
string_at(const uint32_t *string, unsigned place, size_t room)
PROMISE(
	needs(object(string, sizeof(uint32_t) * LZW_STRINGS) && whichever(any_string, LZW_STRINGS, string[any_string] <= room))
	needs(place % 4 == 0 && place < 4 * LZW_STRINGS && choose(any_string, place / 4))
	writes()
	gives(returned <= room)
)
{
	(void) room;
	/* The compiler doesn't have to divide then. */
	if (place % 4)
		__builtin_unreachable();
	return string[place / 4];
}

/* Copy the rest of a long string. Its first 32 bytes are there already. */
INLINE void
copy_rest(uint8_t *out, size_t to, size_t from, size_t size, size_t all)
PROMISE(
	needs(all <= 2 * LZW_MOST && object(out, all) && from <= to && to <= all && size > 32 && size <= all - to && all - to - size >= 64)
	writes(whole(out))
)
{
	(void) all;
#define COPY(i) wasm_v128_store(out + to + (i), wasm_v128_load(out + from + (i)))
	COPY(32);
	COPY(48);
	_Pragma("clang loop unroll(disable)")
	for (size_t i = 64; __builtin_expect(i < size, 0); i += 32)
	LOOP(writes(i, whole(out)) keeps(i >= 64 && i <= size + 64) lessens(size + 64 - i))
	{
		COPY(i);
		COPY(i + 16);
	}
#undef COPY
}

#define BATCH_PLACES(b) (ANY_PLACE(b[0]) && ANY_PLACE(b[1]) && ANY_PLACE(b[2]) && ANY_PLACE(b[3]) && ANY_PLACE(b[4]) && ANY_PLACE(b[5]) && \
	ANY_PLACE(b[6]) && ANY_PLACE(b[7]))
#define ANY_PLACE(place) FOURFOLD(place, LZW_CODES + CLEAR - 1)

/* Append the string whose entry is at this place, and write its own entry. Returns the end of the
 * output, or 0 if the string is too long for the rest of the buffer. */
INLINE size_t
put_string(uint8_t *out, uint32_t *string, unsigned place, unsigned entry, size_t to, size_t room)
PROMISE(
	needs(room >= ROOM && room <= LZW_MOST + LZW_FRONT && object(out, room + LZW_SLACK) && to <= room - COPIED)
	needs(object(string, sizeof(uint32_t) * LZW_STRINGS) && whichever(any_string, LZW_STRINGS, string[any_string] <= room))
	needs(FOURFOLD(place, LZW_CODES + CLEAR - 1) && place <= 65535 && entry < LZW_STRINGS)
	writes(whole(out), whole(string))
	gives(whichever(any_string, LZW_STRINGS, string[any_string] <= room))
	gives(returned == 0 || (returned >= to && (returned - to <= COPIED || returned <= room - ROOM)))
)
{
	string[entry] = to;
	const size_t from = string_at(string, place, room);
	size_t size = string_at(string, place + 4, room) - from + 1;
	IN_ORDER(size);
	const vec start = wasm_v128_load(out + from);
	wasm_v128_store(out + to, start);
	wasm_v128_store(out + to + 16, wasm_v128_load(out + from + 16));
	if (__builtin_expect(size > COPIED, 0)) {
		if (from > to || size > room || to + size > room - ROOM)
			return 0;
		copy_rest(out, to, from, size, room + LZW_SLACK);
	}
	/* The first byte is also stored behind the string, for a code which repeats it. */
	wasm_v128_store8_lane(out + to + size, start, 0);
	return to + size;
}

/* The same for a batch, up to a string that is too long. Returns how many there are. */
INLINE unsigned
put_strings(uint8_t *out, uint32_t *string, const uint16_t batch[BATCH], unsigned entry, size_t *end, size_t room)
PROMISE(
	needs(room >= ROOM && room <= LZW_MOST + LZW_FRONT && object(out, room + LZW_SLACK) && object(end, sizeof(*end)) && *end <= room - ROOM)
	needs(object(string, sizeof(uint32_t) * LZW_STRINGS) && whichever(any_string, LZW_STRINGS, string[any_string] <= room))
	needs(object(batch, sizeof(uint16_t) * BATCH) && BATCH_PLACES(batch) && entry <= LZW_UNUSED)
	writes(*end, whole(out), whole(string))
	gives(whichever(any_string, LZW_STRINGS, string[any_string] <= room))
	gives(returned <= BATCH && *end >= before(*end) && *end <= room)
)
{
	size_t to = *end;
#define CODE(k) do { \
	const size_t end_ = put_string(out, string, batch[k], entry + (k), to, room); \
	if (__builtin_expect(!end_, 0)) { \
		*end = to; \
		return k; \
	} \
	to = end_; \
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
	*end = to;
	return BATCH;
}

/* Decode batches of codes, until there is something else than a code with a
 * string, or a string that is too long for the rest of the buffer. */
STEP void
read_batches(TiffLzw *z, const uint8_t *in, size_t size, unsigned batches, size_t stop)
PROMISE(
	needs(TIFF_LZW(z) && size >= 32 && size <= 1 << 28 && object(in, size) && z->room >= ROOM && z->done < z->room - ROOM)
	needs(z->bit / 8 <= size - 32 && batches >= 1 && batches <= 1 << 28 && batches * z->width <= size - 32 - z->bit / 8)
	needs(z->old == 0 && (z->next > LZW_CODES || batches <= ((1u << z->width) - z->next) / BATCH))
	writes(z->bit, z->next, z->width, z->done, whole(z->string), whole(z->out))
	gives(LZW_STATE(z) && z->bit >= before(z->bit) && z->bit <= 8 * size && z->done >= before(z->done))
)
{
	(void) size;
	uint8_t *const out = z->out;
	uint32_t *const string = z->string;
	const int full = z->next > LZW_CODES;
	const unsigned w = z->width, step = full ? 0 : BATCH;
	const size_t room = z->room, last = room - ROOM;
	const unsigned shift = z->bit % 8;
	size_t at = z->bit / 8, to = z->done;
	unsigned entry = full ? LZW_UNUSED : 256 + z->next, done = 0, unread = 0;
	uint8_t picks[32];
	uint32_t scales[8];
	uint16_t batch[BATCH];
	align_codes(picks, scales, shift, w);
	/* The codes are multiplied by four from here. */
	const vec pick0 = wasm_v128_load(picks), pick1 = wasm_v128_load(picks + 16);
	const vec scale0 = wasm_v128_load(scales), scale1 = wasm_v128_load(scales + 4);
	const vec first = SPLAT16(CLEAR << 2), four = SPLAT16(4), ahead = wasm_i16x8_splat(step << 2);
	vec limit = wasm_i16x8_splat((full ? LZW_CODES - 1 : z->next - 1) << 2);
	if (!full)
		limit = wasm_i16x8_add(limit, KEPT16(0, 4, 8, 12, 16, 20, 24, 28));
	vec special, index;
#define EXTRACT() do { \
	const vec code_ = next_codes(in + at, pick0, pick1, scale0, scale1, w); \
	special = wasm_v128_or(wasm_i16x8_gt(code_, limit), wasm_i16x8_eq(wasm_v128_andnot(code_, four), first)); \
	index = entries_of(code_); \
	IN_ORDER(special); \
	IN_ORDER(index); \
} while (0)
	EXTRACT();
	do
	LOOP(
		writes(at, to, entry, done, unread, batches, limit, special, index, whole(batch), whole(string), whole(out))
		keeps(batches >= 1 && batches <= entered(batches) && at >= entered(at) && at <= size - 32 && batches * w <= size - 32 - at)
		keeps(to >= entered(to) && to <= room && unread == 0 && ALL_FOURFOLD(index, LZW_CODES + CLEAR - 1))
		keeps(full ? entry == LZW_UNUSED && step == 0 : entry == 256 + z->next + done && step == BATCH &&
			done <= LZW_CODES && z->next + done + BATCH * batches <= 1u << w)
		keeps(whichever(any_string, LZW_STRINGS, string[any_string] <= room))
		lessens(batches)
	)
	{
		if (wasm_v128_any_true(special) || to > last || to >= stop)
			break;
		wasm_v128_store(batch, index);
		/* The next codes are ready before they are needed. So the
		 * length of a string is known early, and a wrong
		 * prediction is found early. */
		at += w;
		limit = wasm_i16x8_add(limit, ahead);
		EXTRACT();

#undef EXTRACT
		const unsigned some = put_strings(out, string, batch, entry, &to, room);
		done += some;
		if (__builtin_expect(some < BATCH, 0)) {
			unread = BATCH - some;
			break;
		}
		entry += step;
	} while (--batches);
	z->bit = 8 * at + shift - unread * w;
	z->done = to;
	if (!full) {
		z->next += done;
		if (z->next >> w && w < 12)
			z->width++;
	}
}

static unsigned
next_code(const TiffLzw *z, const uint8_t *in, size_t size)
{
	const uint8_t *const p = in + z->bit / 8;
	const size_t left = size - z->bit / 8;
	const uint32_t a = p[0], b = left > 1 ? p[1] : 0, c = left > 2 ? p[2] : 0;
	if (z->old)
		return (a | b << 8 | c << 16) >> z->bit % 8 & ((1u << z->width) - 1);
	return (a << 16 | b << 8 | c) >> (24 - z->bit % 8 - z->width) & ((1u << z->width) - 1);
}

/* Decode a few codes with all checks. Returns 0 if the data ends or is damaged. */
STEP int
read_single_codes(TiffLzw *z, const uint8_t *in, size_t size)
PROMISE(
	needs(TIFF_LZW(z) && size <= 1 << 28 && object(in, size) && z->done < z->room && z->bit <= 8 * size)
	writes(z->bit, z->next, z->width, z->done, z->from, z->to, whole(z->string), whole(z->out))
	gives(LZW_STATE(z) && z->bit <= 8 * size && z->done >= before(z->done) && (!returned || z->bit > before(z->bit)))
)
{
	for (int i = 0; i < BATCH; i++)
	LOOP(
		writes(i, z->bit, z->next, z->width, z->done, z->from, z->to, whole(z->string), whole(z->out))
		keeps(i >= 0 && i <= BATCH && LZW_STATE(z) && z->done < z->room && z->done >= entered(z->done))
		keeps(z->bit <= 8 * size && z->bit >= entered(z->bit) && (i == 0 || z->bit > entered(z->bit)))
		lessens(BATCH - i)
	)
	{
		if (z->bit + z->width > 8 * size)
			return 0;
		const unsigned code = next_code(z, in, size);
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
			z->string[256 + z->next++] = z->done;
			if (z->next > LZW_CODES)
				z->to = z->done + 1;
			if (z->next == (1u << z->width) + z->old && z->width < 12)
				z->width++;
		}
		const unsigned entry = 4 * (code + (code < CLEAR ? code : CLEAR));
		const size_t from = string_at(z->string, entry, z->room);
		if (from > z->done)
			return 0;
		size_t count = string_at(z->string, entry + 4, z->room) - from + 1;
		if (count > z->room - z->done)
			count = z->room - z->done;
		for (size_t k = 0; k < count; k++)
		COUNTS(k, count, whole(out))
			out[k] = z->out[from + k];
		out[count] = z->out[from];
		z->done += count;
		/* The next batch starts here. */
		if (z->done == z->room || z->width != width)
			break;
	}
	return 1;
}

int
tiff_lzw_read(TiffLzw *z, const uint8_t *in, size_t size, size_t *start, size_t n)
{
	if (z->done > REACH && z->done - *start < n)
		move_strings(z, start);
	if (n > z->room - *start || z->bit > 8 * size)
		return 0;
	const size_t stop = *start + n;
	while (z->done < stop)
	LOOP(
		writes(z->bit, z->next, z->width, z->done, z->from, z->to, whole(z->string), whole(z->out))
		keeps(LZW_STATE(z) && z->bit <= 8 * size && z->done >= entered(z->done))
		lessens(8 * size - z->bit)
	)
	{
		/* The width of the codes stays the same until the table has 2^w. */
		const size_t left = size - z->bit / 8;
		size_t batches = left < 32 || z->old ? 0 : (left - 32) / z->width;
		if (z->next <= LZW_CODES && batches > ((1u << z->width) - z->next) / BATCH)
			batches = ((1u << z->width) - z->next) / BATCH;
		if (batches && z->room >= ROOM && z->done < z->room - ROOM)
			read_batches(z, in, size, batches, stop);
		if (z->done >= stop)
			break;
		/* What comes behind the last row doesn't matter. */
		if (!read_single_codes(z, in, size))
			return z->done >= stop;
	}
	return 1;
}
