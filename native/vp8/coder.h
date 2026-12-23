/* Boolean entropy coder, RFC 6386 section 7. A partition is a chain of
 * dependent multiplications, so one alone cannot be coded quickly.
 * Independent partitions, also of different pictures, advance together in
 * the lanes of a vector.
 *
 * Each step splits the range r + 1 in proportion to a probability:
 *   zero = 1 + (r * p >> 8), one = r + 1 - zero
 * A one adds the size of the lower part to the code value. Then the part
 * which was taken is scaled to at least 128.
 *
 * The first pass over a block computes the ranges of all lanes without any
 * branch, and what 8 steps do to the code value. The second one writes the
 * bytes of one lane after the other. */
#pragma once
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include "symbols.h"

/* A run of symbols, stored right behind it. */
typedef struct Span {
	struct Span *next;
	uint32_t *end;
	uint32_t symbol[] __attribute__((aligned(16)));
} Span;

/* The code value has `pending` bits, at least 16, which are not written
 * yet. The bit above them is a carry into the last byte. */
typedef struct {
	uint64_t low;
	uint8_t *out;
	unsigned pending;
	unsigned range;              /* minus one */
	unsigned scale;              /* of the last step, not applied to low yet */
} Coder;

enum { UNIT = 16 };              /* steps between two writes */

typedef struct Partition {
	const Span *span;
	const uint32_t *symbol;
	const uint8_t (*vectors)[16];
	uint8_t *start, *limit;
	uint8_t *block;              /* a larger buffer replaced the first */
	struct Partition *next;      /* follows in the same lane */
	Coder coder;
	int open;                    /* more symbols will follow */
	int held;                    /* entries of an incomplete unit */
	uint16_t hold[UNIT];
} Partition;

enum {
	LANES = 16,
	UNITS = 16,
	STEPS = UNIT * UNITS,
	OVERRUN = 64,                /* the last symbols pass the end of a lane */
	OVERRUN_UNITS = OVERRUN / UNIT,
	/* The room for the output of a block, a whole vector and the end. */
	LANE_BYTES = STEPS * 7 / 8 + 32,
	/* A zero with the highest probability hardly changes the range. It
	 * may follow the end of a partition. */
	FILLER = 0x00ff,
};

/* What eight steps do to the code values: low = low * factor + sum. */
typedef struct {
	uint64_t sum[LANES], factor[LANES];
} Half;

/* Two steps, in 16-bit lanes. */
typedef struct {
	vec sum, factor;
} Pair;

static struct {
	vec range[2], scale[2];      /* 16 bits per lane */
	/* The first pass works on one half while it prepares the next one and
	 * completes the last one. */
	vec entries[2][2][8], rest[2][4];
	Pair pairs[2][2][4];
	Half halves[1 + 2 * UNITS];  /* the first one is not used */
	uint16_t entry[LANES][STEPS + OVERRUN];

	Partition *ahead[LANES];     /* the first pass codes this one */
	Partition *part[LANES];      /* the second pass writes this one */
	Partition *tail[LANES];      /* being expanded */
	int extra[LANES];            /* entries which passed the last block */
	uint32_t ends[LANES];        /* units before which the lane switches */
	uint16_t switches[UNITS + OVERRUN_UNITS]; /* the same by unit */
} lanes __attribute__((aligned(16)));

/* The value starts with a byte which is never used: it receives no carry. */
static Coder
coder_start(uint8_t *start)
{
	return (Coder) { .out = start - 1, .range = 254, .scale = 1, .pending = 16 };
}

static __attribute__((noinline)) void
propagate_carry(uint8_t *p)
{
	while (++*--p == 0)
		;
}

/* Write all bytes except for the last 16 to 23 bits. They make a later
 * carry into the written bytes rare. */
#define SPILL(out, low, pending, reverse) do { \
	const uint64_t top_ = low << (63 - pending); \
	if (__builtin_expect((int64_t) top_ < 0, 0)) \
		propagate_carry(out); \
	wasm_v128_store64_lane(out, wasm_i8x16_swizzle(wasm_i64x2_splat(top_ << 1), reverse), 0); \
	out += (pending >> 3) - 2; \
	pending = 16 | (pending & 7); \
	low &= ((uint64_t) 1 << pending) - 1; \
} while (0)

#define REVERSE64 KEPT8(7, 6, 5, 4, 3, 2, 1, 0, 7, 6, 5, 4, 3, 2, 1, 0)

/* Code a single partition. */
static __attribute__((noinline)) void
code_single(Coder *c, const uint16_t *entry, int n)
{
	const vec reverse = REVERSE64;
	unsigned range = c->range, scale = c->scale, pending = c->pending;
	uint64_t low = c->low;
	uint8_t *out = c->out;
	for (int i = 0; i < n; i++) {
		const unsigned e = entry[i], one = e >> 8;
		const unsigned part = ((range * e & 0xffff) >> 8) ^ one;
		low = low * scale + ((range - part) & one);
		pending += __builtin_ctz(scale);
		if (pending > 55)
			SPILL(out, low, pending, reverse);
		scale = 1u << (__builtin_clz(part + 1) - 24);
		range = (part + 1) * scale - 1;
	}
	SPILL(out, low, pending, reverse);
	*c = (Coder) { low, out, pending, range, scale };
}

/* Any value between low and low plus the range ends the partition. */
static void
coder_finish(Coder *c)
{
	const uint32_t low = (uint32_t) c->low << (24 - c->pending);
	c->out[0] = low >> 16;
	c->out[1] = low >> 8;
	c->out[2] = low;
	c->out += c->pending > 16 ? 3 : 2;
}

/* ---- First pass ---- */

/* Transpose 8 entries of 8 lanes in two parts. */
INLINE void
prepare_entries(const uint16_t *in, int part, vec rest[4], vec out[8])
{
	enum { ROW = STEPS + OVERRUN };
	vec b0, b1, b2, b3;
	if (part == 0) {
		const vec a0 = wasm_v128_load(in), a1 = wasm_v128_load(in + ROW);
		const vec a2 = wasm_v128_load(in + 2 * ROW), a3 = wasm_v128_load(in + 3 * ROW);
		const vec a4 = wasm_v128_load(in + 4 * ROW), a5 = wasm_v128_load(in + 5 * ROW);
		const vec a6 = wasm_v128_load(in + 6 * ROW), a7 = wasm_v128_load(in + 7 * ROW);
		b0 = zip_low16(a0, a1);
		b1 = zip_low16(a2, a3);
		b2 = zip_low16(a4, a5);
		b3 = zip_low16(a6, a7);
		rest[0] = zip_high16(a0, a1);
		rest[1] = zip_high16(a2, a3);
		rest[2] = zip_high16(a4, a5);
		rest[3] = zip_high16(a6, a7);
	}
	else {
		b0 = rest[0];
		b1 = rest[1];
		b2 = rest[2];
		b3 = rest[3];
		out += 4;
	}
	const vec c0 = zip_low32(b0, b1), c1 = zip_low32(b2, b3), c2 = zip_high32(b0, b1), c3 = zip_high32(b2, b3);
	out[0] = low_halves(c0, c1);
	out[1] = high_halves(c0, c1);
	out[2] = low_halves(c2, c3);
	out[3] = high_halves(c2, c3);
}

/* Powers of two which scale 1..15 and 16..255 to at least 128. The other
 * table and the upper halves of the lanes select zero. */
typedef struct {
	vec small, large, one;
} Tables;

/* One step of eight lanes. An entry for a one is p - 256 modulo 2^16. Its
 * product with the range is negative and holds the upper part. */
INLINE vec
code_step(const Tables *t, vec e, vec *range, vec *scale)
{
	const vec one = wasm_u16x8_shr(e, 8);
	const vec part = wasm_v128_xor(wasm_u16x8_shr(wasm_i16x8_mul(*range, e), 8), one);
	vec add = wasm_v128_and(wasm_i16x8_sub(*range, part), one);
	IN_ORDER(add);
	const vec size = wasm_i16x8_add(part, t->one);
	*scale = wasm_v128_or(wasm_i8x16_swizzle(t->small, size), wasm_i8x16_swizzle(t->large, wasm_u16x8_shr(size, 4)));
	*range = wasm_i16x8_sub(wasm_i16x8_mul(size, *scale), t->one);
	IN_ORDER(*range);
	return add;
}

/* Combine the four pairs of four lanes. */
INLINE void
merge_pairs(const Pair p[4], int high, vec one, Half *out, int lane)
{
	const vec zero = wasm_i32x4_splat(0);
#define ZIP(a, b) (high ? zip_high16(a, b) : zip_low16(a, b))
	const vec f1 = ZIP(p[1].factor, one), f3 = ZIP(p[3].factor, one);
	const vec a = wasm_i32x4_dot_i16x8(ZIP(p[0].sum, p[1].sum), f1);
	const vec b = wasm_i32x4_dot_i16x8(ZIP(p[2].sum, p[3].sum), f3);
	const vec fa = wasm_i32x4_dot_i16x8(ZIP(p[0].factor, zero), f1);
	const vec fb = wasm_i32x4_dot_i16x8(ZIP(p[2].factor, zero), f3);
#undef ZIP
	wasm_v128_store(out->factor + lane, wasm_u64x2_extmul_low_u32x4(fa, fb));
	wasm_v128_store(out->factor + lane + 2, wasm_u64x2_extmul_high_u32x4(fa, fb));
	wasm_v128_store(out->sum + lane, wasm_i64x2_add(wasm_u64x2_extmul_low_u32x4(a, fb), zip_low32(b, zero)));
	wasm_v128_store(out->sum + lane + 2, wasm_i64x2_add(wasm_u64x2_extmul_high_u32x4(a, fb), zip_high32(b, zero)));
}

/* The first pass continues with another partition in a lane. */
static void
set_lane(int k, Partition *p)
{
	lanes.ahead[k] = p;
	((uint16_t *) lanes.range)[k] = p ? p->coder.range : 254;
	((uint16_t *) lanes.scale)[k] = p ? p->coder.scale : 1;
}

static __attribute__((noinline)) void
switch_lanes(unsigned set)
{
	for (; set; set &= set - 1) {
		const int k = __builtin_ctz(set);
		Partition *p = lanes.ahead[k];
		p->coder.range = ((uint16_t *) lanes.range)[k];
		p->coder.scale = ((uint16_t *) lanes.scale)[k];
		set_lane(k, p->next);
	}
}

INLINE void
code_ranges(int units, int wide)
{
	const Tables t = {
		KEPT8(0, -128, 64, 64, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16),
		KEPT8(0, 8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1),
		SPLAT16(1),
	};
	_Pragma("GCC unroll 4")
	for (int i = 0; i < 2 * wide; i++)
		prepare_entries(lanes.entry[8 * (i >> 1)], i & 1, lanes.rest[i >> 1], lanes.entries[0][i >> 1]);
	for (int u = 0; u < units; u++) {
		if (lanes.switches[u])
			switch_lanes(lanes.switches[u]);
		vec range[2], scale[2];
		for (int v = 0; v < wide; v++) {
			range[v] = lanes.range[v];
			scale[v] = lanes.scale[v];
		}
		_Pragma("GCC unroll 2")
		for (int half = 0; half < 2; half++) {
			Pair (*now)[4] = lanes.pairs[half], (*last)[4] = lanes.pairs[!half];
			const uint16_t *next = lanes.entry[0] + UNIT * u + 8 * half + 8;
			/* A step waits for the one before. The other work fits in
			 * between, and both vectors advance side by side. */
			_Pragma("GCC unroll 4")
			for (int i = 0; i < 4; i++) {
				_Pragma("GCC unroll 2")
				for (int v = 0; v < wide; v++) {
					vec s;
					const vec add = code_step(&t, lanes.entries[half][v][2 * i], &range[v], &s);
					now[v][i].factor = wasm_i16x8_mul(scale[v], s);
					scale[v] = wasm_i16x8_mul(add, s);
					IN_ORDER(scale[v]);
				}
				if (i < 2 * wide)
					merge_pairs(last[i >> 1], i & 1, t.one, &lanes.halves[2 * u + half], 8 * (i >> 1) + 4 * (i & 1));
				_Pragma("GCC unroll 2")
				for (int v = 0; v < wide; v++) {
					const vec sum = scale[v];
					now[v][i].sum = wasm_i16x8_add(sum, code_step(&t, lanes.entries[half][v][2 * i + 1], &range[v], &scale[v]));
				}
				if (i < 2 * wide)
					prepare_entries(next + 8 * (i >> 1) * (STEPS + OVERRUN), i & 1, lanes.rest[i >> 1], lanes.entries[!half][i >> 1]);
			}
		}
		for (int v = 0; v < wide; v++) {
			lanes.range[v] = range[v];
			lanes.scale[v] = scale[v];
		}
	}
	_Pragma("GCC unroll 4")
	for (int i = 0; i < 2 * wide; i++)
		merge_pairs(lanes.pairs[1][i >> 1], i & 1, t.one, &lanes.halves[2 * units], 8 * (i >> 1) + 4 * (i & 1));
}

STEP void
code_ranges_8(int units)
{
	code_ranges(units, 1);
}

STEP void
code_ranges_16(int units)
{
	code_ranges(units, 2);
}

/* ---- Second pass ---- */

/* Apply half a unit which grows the output by any number of bits. */
static __attribute__((noinline)) void
advance_slowly(Coder *c, unsigned grown, uint64_t sum)
{
	const vec reverse = REVERSE64;
	do {
		const unsigned now = grown < 63 - c->pending ? grown : 63 - c->pending;
		grown -= now;
		c->low = (c->low << now) + (sum >> grown);
		sum &= ((uint64_t) 1 << grown) - 1;
		c->pending += now;
		SPILL(c->out, c->low, c->pending, reverse);
	} while (grown);
}

STEP void
write_units(Coder *c, int k, int from, int to)
{
	const vec reverse = REVERSE64;
	uint64_t low = c->low;
	unsigned pending = c->pending;
	uint8_t *out = c->out;
	const uint64_t *p = &lanes.halves[1 + 2 * from].sum[k];
	enum { HALF = sizeof(Half) / 8 };
	for (int n = to - from; n > 0; n--, p += 2 * HALF) {
		const uint64_t f0 = p[LANES], f1 = p[HALF + LANES];
		const unsigned g0 = __builtin_ctzll(f0), g1 = __builtin_ctzll(f1);
		if (__builtin_expect(pending + g0 + g1 > 63, 0)) {
			c->low = low;
			c->out = out;
			c->pending = pending;
			advance_slowly(c, g0, p[0]);
			advance_slowly(c, g1, p[HALF]);
			low = c->low;
			pending = c->pending;
			out = c->out;
			continue;
		}
		low = (low * f0 + p[0]) * f1 + p[HALF];
		pending += g0 + g1;
		SPILL(out, low, pending, reverse);
	}
	c->low = low;
	c->out = out;
	c->pending = pending;
}

static void
write_lane(int k)
{
	int from = 0;
	Partition *p = lanes.part[k];
	for (uint32_t ends = lanes.ends[k]; ends; ends &= ends - 1) {
		const int to = __builtin_ctz(ends);
		if (to >= UNITS)
			break;
		write_units(&p->coder, k, from, to);
		if (!p->open)
			coder_finish(&p->coder);
		p = p->next;
		from = to;
	}
	if (p)
		write_units(&p->coder, k, from, UNITS);
	lanes.part[k] = p;
}

/* ---- Symbols ---- */

INLINE uint16_t
entry_of(int probability, int bit)
{
	return probability | (bit ? 0xff00 : 0);
}

/* Append coded bits until the lane is full. Returns NULL as the span when
 * the partition ends. */
STEP uint16_t *
expand(Partition *p, uint16_t *out, const uint16_t *limit)
{
	const uint8_t *const vectors = (const uint8_t *) p->vectors;
	const uint32_t *symbol = p->symbol;
	for (;;) {
		const uint32_t *end = p->span->end;
		/* Two symbols. */
#define EXPAND(two, at) do { \
		const vec from = wasm_v128_load(vectors + ((two) >> (at + 20) & 0xff0)); \
		wasm_v128_store(out, wasm_i8x16_swizzle(from, wasm_v128_load((const uint8_t *) rows + ((two) >> (at + 4) & 0xff0)))); \
		out += (two) >> at & 15; \
	} while (0)
		for (; end - symbol >= 4 && out < limit; symbol += 4) {
			uint64_t a, b;
			memcpy(&a, symbol, 8);
			memcpy(&b, symbol + 2, 8);
			EXPAND(a, 0);
			EXPAND(a, 32);
			EXPAND(b, 0);
			EXPAND(b, 32);
		}
		if (out >= limit)
			break;
		while (symbol < end) {
			const uint64_t s = *symbol++;
			EXPAND(s, 0);
		}
#undef EXPAND
		p->span = p->span->next;
		if (!p->span)
			break;
		symbol = p->span->symbol;
	}
	p->symbol = symbol;
	return out;
}

/* ---- Scheduling ---- */

/* Fill one lane for the next block, with several partitions if they are
 * short. */
static Partition *
fill_lane(int k, Partition *next, const Partition *end)
{
	uint16_t *const base = lanes.entry[k], *const limit = base + STEPS;
	if (lanes.extra[k])
		memcpy(base, limit, 2 * OVERRUN);
	uint16_t *out = base + lanes.extra[k];
	Partition *p = lanes.tail[k];
	while (p && out < limit) {
		if (p->held) {
			memcpy(out, p->hold, sizeof(p->hold));
			out += p->held;
			p->held = 0;
		}
		if (p->span)
			out = expand(p, out, limit);
		if (p->span)
			break;
		if (p->open) {
			/* Such a partition is alone in its lane. */
			p->held = (out - base) % UNIT;
			out -= p->held;
			memcpy(p->hold, out, sizeof(p->hold));
		}
		else
			/* At least one entry: a lane switches once before a unit. */
			do
				*out++ = FILLER;
			while ((out - base) % UNIT);
		const int unit = (int) (out - base) / UNIT;
		lanes.ends[k] |= 1u << unit;
		lanes.switches[unit] |= 1 << k;
		p = p->next = next < end ? next++ : NULL;
	}
	lanes.tail[k] = p;
	lanes.extra[k] = out > limit ? (int) (out - limit) : 0;
	for (; out < limit; out += 8)
		wasm_v128_store(out, wasm_i16x8_splat(FILLER));
	return next;
}

/* Provide room for the output of a block. A bit rarely costs more than
 * one bit of output, but can cost seven. */
static int
partition_room(Partition *p)
{
	uint8_t *out = p->coder.out;
	if (p->limit - out >= LANE_BYTES)
		return 1;
	/* A large block grows by less, because memory is limited. */
	const size_t used = out - p->start, old = p->limit - p->start;
	const size_t size = old + (old < 1 << 17 ? old : old / 4) + LANE_BYTES;
	uint8_t *more = realloc(p->block, size);
	if (!more)
		return 0;
	if (!p->block)
		memcpy(more, p->start, used);
	p->block = p->start = more;
	p->limit = more + size;
	p->coder.out = more + used;
	return 1;
}

/* Code all symbols of any number of partitions. Those with the most
 * symbols should come first. At most LANES of them can be open. */
static int
code_partitions(Partition *list, int count)
{
	Partition *next = list, *const end = list + count;
	memset(lanes.ends, 0, sizeof(lanes.ends));
	memset(lanes.switches, 0, sizeof(lanes.switches));
	for (int k = 0; k < LANES; k++) {
		Partition *p = next < end ? next++ : NULL;
		lanes.part[k] = lanes.tail[k] = p;
		lanes.extra[k] = 0;
		set_lane(k, p);
	}
	for (;;) {
		int units = 0, used = 0;
		for (int k = 0; k < LANES; k++) {
			next = fill_lane(k, next, end);
			if (!lanes.part[k])
				continue;
			if (!partition_room(lanes.part[k]))
				return 0;
			used = k + 1;
			const int last = lanes.tail[k] ? UNITS : 31 - __builtin_clz(lanes.ends[k]);
			if (last > units)
				units = last;
		}
		if (!used)
			return 1;
		if (units > UNITS)
			units = UNITS;
		if (used > 8)
			code_ranges_16(units);
		else
			code_ranges_8(units);
		/* The longest lanes end here. After a full block the next one
		 * begins with this. */
		if (units < UNITS)
			switch_lanes(lanes.switches[units]);
		for (int k = 0; k < used; k++)
			if (lanes.part[k])
				write_lane(k);
		for (int k = 0; k < LANES; k++)
			lanes.ends[k] >>= UNITS;
		memcpy(lanes.switches, lanes.switches + UNITS, OVERRUN_UNITS * sizeof(lanes.switches[0]));
		memset(lanes.switches + OVERRUN_UNITS, 0, sizeof(lanes.switches) - OVERRUN_UNITS * sizeof(lanes.switches[0]));
	}
}
