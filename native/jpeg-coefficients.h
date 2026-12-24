/* Take the coefficients out of the blocks that the lanes have found, see
 * jpeg-lanes.h. Rows and columns are exchanged, see jpeg-pixels.h. The first
 * coefficients are written later. */
#pragma once
#include "jpeg-lanes.h"

/* ---- For 2 x 2 samples ----
 *
 * These need only coefficients 1, 2 and 4, so it's enough to look at the start
 * of each block. All entries for it are added up: they have the bits to drop,
 * how much the index of the next coefficient grows, and in the upper quarters
 * coefficients 2, 1 and 4. */
enum {
	FEW_BITS = 12, FEW_DC_BITS = 10,
	AT_NEXT = 12,                  /* the index of the next coefficient, less one */
	FEW_DONE = 63,                 /* instead of the bits to drop: nothing else matters */
	NO_LENGTH = 255,
	FEW_BLOCKS = 64,               /* at a time */
};
/* A word is for a first coefficient and three lookups, or for a code of any
 * length in the table and two of them. */
FITS(FEW_DC_BITS + MOST_DC + 3 * FEW_BITS, AHEAD + 1);
FITS(FEW_BITS + MOST_AC + 2 * FEW_BITS, AHEAD + 1);
typedef struct {
	/* By the index of the next coefficient, less one */
	uint64_t next[4][1 << FEW_BITS];
	/* The next code of another coefficient: its length from bit 8 and its symbol,
	 * or zero if it's longer */
	uint16_t code[1 << FEW_BITS];
	/* How many bits belong to a first coefficient */
	uint8_t dc[1 << FEW_DC_BITS];
} Few;
/* Where the coefficients are in a sum, by their index. The third one isn't
 * needed. */
static const uint8_t few_at[5] = { 0, 32, 16, 0, 48 };

INLINE void
fill_few(uint64_t *out, int n, uint64_t e)
{
	const vec v = wasm_i64x2_splat(e);
	if (n == 1)
		*out = e;
	else
		for (uint64_t *const end = out + n; out < end; out += 2)
			wasm_v128_store(out, v);
}

/* What to do for the lowest `left` bits of a window. tails has the same for less
 * bits, from entry 1 << bits on. An entry is zero if its code isn't complete. */
INLINE void
few_codes(uint64_t *out, uint64_t (*tails)[1 << FEW_BITS], const Codes *c, int state, int left)
{
	uint64_t *end = out + (1 << left);
	/* With the bits in front of these, that is FEW_DONE. */
	const uint64_t done = FEW_DONE - FEW_BITS + left;
	for (int n = 1, k = 0; n <= left; n++)
		for (int i = 0; i < c->counts[n]; i++, k++) {
			const int run = c->symbols[k] >> 4, size = c->symbols[k] & 15, rest = left - n, at = state + 1 + run;
			end -= 1 << rest;
			if (!size || at > 4 || size > rest) {
				fill_few(end, 1 << rest, size && at <= 4 ? 0 : done);
				continue;
			}
			const int tail = rest - size;
			for (int j = 0; j < 1 << size; j++) {
				const uint64_t value = at == 3 ? 0 : (uint64_t) (uint16_t) extend(~j & ((1 << size) - 1), size) << few_at[at];
				uint64_t *const to = end + (j << tail), *const from = tails[at & 3] + (1 << tail);
				if (at == 4 || !tail) {
					fill_few(to, 1 << tail, value + (at == 4 ? done : ((uint64_t) (at - state) << AT_NEXT) + n + size));
					continue;
				}
				const vec add = wasm_i64x2_splat(value + ((uint64_t) (at - state) << AT_NEXT) + n + size);
				for (int m = 0; m < 1 << tail; m += 2)
					wasm_v128_store(to + m, wasm_i64x2_add(wasm_v128_load(from + m), add));
			}
		}
	while (end > out)
		*--end = 0;
}

STEP void
few_table(Few *t, const Codes *dc, const Codes *ac)
{
	/* The lists have enough room, and aren't in use yet. */
	uint64_t (*const tails)[1 << FEW_BITS] = (void *) *lane_lists;
	for (int state = 3; state >= 0; state--) {
		for (int left = 1; left < FEW_BITS; left++)
			few_codes(tails[state] + (1 << left), tails, ac, state, left);
		few_codes(t->next[state], tails, ac, state, FEW_BITS);
	}
	uint16_t *code = t->code + (1 << FEW_BITS);
	for (int n = 1, k = 0; n <= FEW_BITS; n++)
		for (int i = 0; i < ac->counts[n]; i++, k++)
			for (int j = 0; j < 1 << (FEW_BITS - n); j++)
				*--code = n << 8 | ac->symbols[k];
	while (code > t->code)
		*--code = 0;
	uint8_t *last = t->dc + (1 << FEW_DC_BITS);
	for (int n = 1, k = 0; n <= FEW_DC_BITS; n++)
		for (int i = 0; i < dc->counts[n]; i++, k++) {
			last -= 1 << (FEW_DC_BITS - n);
			memset(last, dc->symbols[k] < 12 ? n + dc->symbols[k] : NO_LENGTH, 1 << (FEW_DC_BITS - n));
		}
	memset(t->dc, NO_LENGTH, last - t->dc);
}

/* Take the bits of an entry from the word, and add it to the sum. The tests with
 * sanitizers see what the C code does instead of the assembly. */
#if __has_feature(address_sanitizer)
#define FEW_DROP(word, bits) ((word) <<= (bits) & 63)
#define FEW_LOOK(word, all, table, state) do { \
	const uint64_t e_ = (table)->next[state(all)][(word) >> (AHEAD + 1 - FEW_BITS) & ((1 << FEW_BITS) - 1)]; \
	(all) += e_; \
	FEW_DROP(word, e_); \
} while (0)
#define FEW_FIRST(sum) 0
#define FEW_NEXT(sum) ((sum) >> AT_NEXT & 3)
#else
#define FEW_DROP(word, bits) __asm__(GET "%[w]\n" GET "%[e]\ni64.shl\n" SET "%[w]\n" : [w] "+r"(word) : [e] "r"((uint64_t) (bits)))
#define FEW_ENTRY(state) GET "%[w]\ni64.const %[down]\ni64.shr_u\ni64.const %[window]\ni64.and\ni32.wrap_i64\n" GET "%[t]\ni32.add\n" state \
	"i64.load 0\n" SET "%[e]\n" GET "%[sum]\n" GET "%[e]\ni64.add\n" SET "%[sum]\n" GET "%[w]\n" GET "%[e]\ni64.shl\n" SET "%[w]\n"
#define FEW_LOOK(word, all, table, state) ({ uint64_t e_; __asm__(FEW_ENTRY(state) : [w] "+r"(word), [sum] "+r"(all), [e] "=&r"(e_) : [t] "r"((table)->next), \
	[down] "i"(AHEAD + 1 - FEW_BITS - 3), [window] "i"(((1 << FEW_BITS) - 1) << 3), [states] "i"(3 << AT_NEXT), [up] "i"(FEW_BITS + 3 - AT_NEXT)); })
#define FEW_FIRST ""
#define FEW_NEXT GET "%[sum]\ni32.wrap_i64\ni32.const %[states]\ni32.and\ni32.const %[up]\ni32.shl\ni32.add\n"
#endif

/* Whether the coefficients of a block aren't complete, as one bit */
INLINE uint32_t
few_open(uint64_t sum)
{
	return ((uint32_t) sum - FEW_DONE) >> 7 & 1;
}

/* Go on with single codes of any length. place: where the last word was */
static uint64_t
few_slowly(uint64_t sum, uint32_t place, const Codes *dc, const Codes *ac)
{
	int at = (sum >> AT_NEXT & 3) + 1;
	if ((sum & 255) == NO_LENGTH) {
		place -= long_dc(dc, ~(lane_word(place) << (63 - AHEAD))) & 63;
		at = 1;
		sum = 0;
	}
	else
		place -= sum & 255;
	sum &= ~(uint64_t) 0xffff;
	while (at <= 4) {
		const uint32_t e = slow_code(ac, ~(lane_word(place) << (63 - AHEAD)), 0);
		if (!e || STEP_OF(e) == STEP_END)
			break;
		place -= e & 63;
		at += STEP_OF(e);
		if (at <= 5 && at != 4)
			sum += (uint64_t) (uint16_t) VALUE_OF(e) << few_at[at - 1];
	}
	return sum;
}

/* Finish n blocks. For each, `rest` has where its coefficients are, and above
 * that the place where its last word was. */
STEP void
few_more(uint64_t *rest, int n, const Few *t, const Codes *dc, const Codes *ac)
{
	while (n) {
		int more = 0;
		for (int i = 0; i < n; i++) {
			uint64_t *const out = (uint64_t *) (uintptr_t) (uint32_t) rest[i];
			uint64_t sum = *out;
			const uint32_t before = rest[i] >> 32, place = before - (sum & 255);
			uint64_t w = lane_word(place);
			const uint32_t c = t->code[w >> (AHEAD + 1 - FEW_BITS) & ((1 << FEW_BITS) - 1)];
			if (__builtin_expect(!c | ((sum & 255) == NO_LENGTH), 0)) {
				*out = few_slowly(sum, before, dc, ac);
				continue;
			}
			/* One code of any size, then as many as fit in */
			const int size = c & 15, at = (sum >> AT_NEXT & 3) + 1 + (c >> 4 & 15);
			const uint64_t u = w << (63 - AHEAD) << (c >> 8);
			const int value = (~(int) ((int64_t) u >> 63) & ((1 << size) - 1)) - (int) (u >> 1 >> (63 - size));
			static const uint8_t lane[32] = { 0, 32, 16, 0, 48 };
			const uint64_t bits = (!size | (at > 3)) ? FEW_DONE : (c >> 8) + size;
			sum = (((sum & ~(uint64_t) 0xffff) + ((uint64_t) (uint16_t) value << lane[at])) & ~(uint64_t) 0xffff) | (at & 3) << AT_NEXT | bits;
			FEW_DROP(w, bits);
			FEW_LOOK(w, sum, t, FEW_NEXT);
			FEW_LOOK(w, sum, t, FEW_NEXT);
			*out = sum;
			rest[more] = (uint64_t) place << 32 | (uint32_t) (uintptr_t) out;
			more += few_open(sum);
		}
		n = more;
	}
}

/* The coefficients of up to FEW_BLOCKS blocks, which are `parts` apart in the
 * list and `step` in the row. */
STEP void
read_few(const uint64_t *list, int parts, int n, const Few *t, const Codes *dc, const Codes *ac, uint64_t *out, int step)
{
	uint64_t rest[FEW_BLOCKS];
	int more = 0;
	for (; n; n--, list += parts, out += step) {
		const uint32_t place = *list >> AT_PLACE;
		uint64_t w = lane_word(place), sum = t->dc[w >> (AHEAD + 1 - FEW_DC_BITS) & ((1 << FEW_DC_BITS) - 1)];
		FEW_DROP(w, sum);
		FEW_LOOK(w, sum, t, FEW_FIRST);
		FEW_LOOK(w, sum, t, FEW_NEXT);
		FEW_LOOK(w, sum, t, FEW_NEXT);
		*out = sum;
		rest[more] = (uint64_t) place << 32 | (uint32_t) (uintptr_t) out;
		more += few_open(sum);
	}
	few_more(rest, more, t, dc, ac);
}

/* ---- From the slots ---- */

/* Add the coefficients that have more bits than their place in the slot. to:
 * the places in the block, see jpeg-reader.c */
static void
large_values(const uint8_t *slot, uint64_t item, int part, int16_t *block, const uint8_t *to)
{
	if (*slot <= MOST_LARGE) {
		for (int i = 1; i <= *slot; i++)
			*(int16_t *) ((uint8_t *) block + to[slot[i] + 1]) = slot[MOST_LARGE + i] << 8 | slot[SLOT - 1 - slot[i]];
		return;
	}
	/* These are too many, so read the block again. */
	uint32_t bit = bit_of(item), e;
	bit += long_dc(lanes.dc[part], lane_bits(bit)) & 63;
	for (int k = 1; k <= lanes.last && (e = slow_code(lanes.ac[part], lane_bits(bit), 0)); bit += e & 63) {
		k += STEP_OF(e);
		if (k < STEP_END)
			*(int16_t *) ((uint8_t *) block + to[k]) = VALUE_OF(e);
	}
}

/* Bytes of a slot in the order of the block. The index of a coefficient is 127
 * less its place in the slot. */
#define SLOT_BYTE(from, k) ((k) >= 16 * (from) && (k) < 16 * (from) + 16 ? 15 - ((k) & 15) : -1)
#define SLOT_ORDER(from, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p) \
	KEPT8(SLOT_BYTE(from, a), SLOT_BYTE(from, b), SLOT_BYTE(from, c), SLOT_BYTE(from, d), SLOT_BYTE(from, e), SLOT_BYTE(from, f), \
	SLOT_BYTE(from, g), SLOT_BYTE(from, h), SLOT_BYTE(from, i), SLOT_BYTE(from, j), SLOT_BYTE(from, k), SLOT_BYTE(from, l), \
	SLOT_BYTE(from, m), SLOT_BYTE(from, n), SLOT_BYTE(from, o), SLOT_BYTE(from, p))
/* 16 coefficients, of which those from 16 * i on are in v[i] */
#define SLOT_PART(i, ...) wasm_i8x16_swizzle(v[i], SLOT_ORDER(i, __VA_ARGS__))
#define SLOT_STORE(out, bytes) ({ const vec b_ = bytes; wasm_v128_store(out, wasm_i16x8_extend_low_i8x16(b_)); \
	wasm_v128_store((out) + 8, wasm_i16x8_extend_high_i8x16(b_)); })

INLINE void
read_slots(const uint64_t *list, const uint8_t *slot, int part, int n, int scale, const uint8_t *to, int16_t *out, int step)
{
	const int parts = lanes.parts;
	for (; n; n--, list += parts, slot += parts * SLOT, out += step << (2 * scale)) {
		vec v[4];
		for (int i = 0; i < 1 << scale >> 1; i++)
			v[i] = wasm_v128_load(slot + SLOT - 16 - 16 * i);
		if (scale == 1)
			wasm_v128_store64_lane(out, wasm_i16x8_extend_low_i8x16(wasm_i8x16_swizzle(v[0], KEPT8(15, 13, 14, 11, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1))), 0);
		else if (scale == 2) {
#define ALL(f, i) f(i, 0, 2, 3, 9, 1, 4, 8, 11, 5, 7, 12, 18, 6, 13, 17, 24)
			SLOT_STORE(out, wasm_v128_or(ALL(SLOT_PART, 0), ALL(SLOT_PART, 1)));
#undef ALL
		}
		else {
#define ALL(f, i) f(i, 0, 2, 3, 9, 10, 20, 21, 35, 1, 4, 8, 11, 19, 22, 34, 36)
			SLOT_STORE(out, wasm_v128_or(wasm_v128_or(ALL(SLOT_PART, 0), ALL(SLOT_PART, 1)), ALL(SLOT_PART, 2)));
#undef ALL
#define ALL(f, i) f(i, 5, 7, 12, 18, 23, 33, 37, 48, 6, 13, 17, 24, 32, 38, 47, 49)
			SLOT_STORE(out + 16, wasm_v128_or(wasm_v128_or(ALL(SLOT_PART, 0), ALL(SLOT_PART, 1)), wasm_v128_or(ALL(SLOT_PART, 2), ALL(SLOT_PART, 3))));
#undef ALL
#define ALL(f, i) f(i, 14, 16, 25, 31, 39, 46, 50, 57, 15, 26, 30, 40, 45, 51, 56, 58)
			SLOT_STORE(out + 32, wasm_v128_or(wasm_v128_or(ALL(SLOT_PART, 0), ALL(SLOT_PART, 1)), wasm_v128_or(ALL(SLOT_PART, 2), ALL(SLOT_PART, 3))));
#undef ALL
#define ALL(f, i) f(i, 27, 29, 41, 44, 52, 55, 59, 62, 28, 42, 43, 53, 54, 60, 61, 63)
			SLOT_STORE(out + 48, wasm_v128_or(wasm_v128_or(ALL(SLOT_PART, 1), ALL(SLOT_PART, 2)), ALL(SLOT_PART, 3)));
#undef ALL
		}
		if (__builtin_expect(!(*list & PLAIN), 0))
			large_values(slot, *list, part, out, to);
	}
}

/* The coefficients of the next n blocks of a part that matter at a scale. They
 * are `step` blocks apart in the row. */
STEP void
slots_to_row(const Span *span, int part, int n, int scale, const uint8_t *to, int16_t *out, int step)
{
	const uint64_t *const list = span->list + part;
	const uint8_t *const slot = span->slots + part * SLOT;
	if (scale == 1)
		read_slots(list, slot, part, n, 1, to, out, step);
	else if (scale == 2)
		read_slots(list, slot, part, n, 2, to, out, step);
	else
		read_slots(list, slot, part, n, 3, to, out, step);
}
