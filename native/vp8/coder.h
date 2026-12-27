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
#include <stdlib.h>
#include <string.h>
#include "../output.h"
#include "symbols.h"

/* Symbols which follow each other in the pieces of an output */
typedef struct {
	Place start;
	uint32_t symbols;
} Run;

/* The code value has `pending` bits, at least 16, which are not written
 * yet. The bit above them is a carry into the last byte. */
typedef struct {
	uint64_t low;
	unsigned pending;
	unsigned range;              /* minus one */
	unsigned scale;              /* of the last step, not applied to low yet */
} Coder;

enum { UNIT = 16 };              /* steps between two writes */
enum { TABLES = 16 };            /* the most tables of probabilities for coefficients. A power of two */

/* Runs of symbols, and the bytes which they become */
typedef struct {
	Run now;                     /* the rest of a run */
	Place runs;                  /* an array with the following ones: */
	uint32_t at, distance, left; /* the next one, how far it is to the one after it, and how many are left */
	int modes;                   /* are these symbols modes, and not coefficients? */
	int table;                   /* of the probabilities for coefficients */
	/* The first byte is never used: it receives no carry. */
	Piece *bytes;
	Coder coder;
	int next;                    /* follows in the same lane, -1 for none */
	int open;                    /* more symbols will follow */
	int held;                    /* entries of an incomplete unit */
	uint16_t hold[UNIT];
} Partition;

enum {
	PARTITIONS = 32 * 9,         /* of 32 pictures, with 8 of coefficients and one of modes */
	LANES = 16,
	UNITS = 16,
	STEPS = UNIT * UNITS,
	OVERRUN = 64,                /* the last symbols pass the end of a lane */
	ROW = STEPS + OVERRUN,
	OVERRUN_UNITS = OVERRUN / UNIT,
	/* The room for the output of a block: up to 16 bytes for each unit, which
	 * are stored in groups of 8. */
	LANE_BYTES = 16 * UNITS + 8,
	/* A zero with the highest probability hardly changes the range. It
	 * may follow the end of a partition. */
	FILLER = 0x00ff,
};

/* What a proof has to know about all partitions, and about probabilities */
#define LIST(list) object(list, sizeof(Partition) * PARTITIONS)
#define VECTORS(v) object(v, sizeof(Vectors))
#define TABLES_OF(v) object(v, sizeof(Vectors) * TABLES)
/* p is at most n bytes behind start. */
#define UP_TO(p, start, n) (together(p, start) && moved(p, start) <= (n))

/* What eight steps do to the code values: low = low * factor + sum. */
typedef struct {
	uint64_t sum[LANES], factor[LANES];
} Half;

/* Two steps, in 16-bit lanes. */
typedef struct {
	vec sum, factor;
} Pair;

static struct {
	vec size[2], scale[2];       /* 16 bits per lane, their product is the range */
	/* The first pass works on one half while it prepares the next one and
	 * completes the last one. */
	vec entries[2][2][8], rest[2][4];
	Pair pairs[2][2][4];
	Half halves[1 + 2 * UNITS];  /* the first one is not used */
	uint16_t entry[LANES][ROW];

	/* Numbers of partitions, -1 for none */
	int ahead[LANES];            /* the first pass codes this one */
	int part[LANES];             /* the second pass writes this one */
	int tail[LANES];             /* being expanded */
	int extra[LANES];            /* entries which passed the last block */
	uint32_t ends[LANES];        /* units before which the lane switches */
	uint16_t switches[UNITS + OVERRUN_UNITS]; /* the same by unit */
	int16_t order[PARTITIONS];   /* the longest partitions begin first */
} lanes __attribute__((aligned(16)));

INLINE Partition *
partition_at(Partition *list, int i)
{
	return i >= 0 && i < PARTITIONS ? &list[i] : NULL;
}

static Coder
coder_start(void)
{
	return (Coder) { .range = 254, .scale = 1, .pending = 16 };
}

/* Add one to a number with n bytes. */
static __attribute__((noinline)) void
propagate_carry(uint8_t *data, size_t n)
PROMISE(needs(object(data, n)) writes(bytes(data, n)))
{
	while (n && ++data[--n] == 0)
	LOOP(writes(n, bytes(data, n)) keeps(n <= entered(n)) lessens(n))
		;
}

/* Write all bytes except for the last 16 to 23 bits. They make a later
 * carry into the written bytes rare. out is the end of data. */
#define SPILL(data, out, low, pending, reverse) do { \
	const uint64_t top_ = low << (63 - pending); \
	if (__builtin_expect((int64_t) top_ < 0, 0)) \
		propagate_carry(data, out - data); \
	remember(out, data); \
	wasm_v128_store64_lane(out, pick(wasm_i64x2_splat(top_ << 1), reverse), 0); \
	out += (pending >> 3) - 2; \
	pending = 16 | (pending & 7); \
	low &= ((uint64_t) 1 << pending) - 1; \
} while (0)

#define REVERSE64 KEPT8(7, 6, 5, 4, 3, 2, 1, 0, 7, 6, 5, 4, 3, 2, 1, 0)

/* What code_single() needs for n entries, with a whole vector at the end */
#define SINGLE_BYTES(n) ((size_t) 7 * (n) / 8 + 8)
/* The most of them: the header of a picture has at most nine for each of its probabilities, and some more. */
enum { MOST_ENTRIES = 9 * (4 * 8 * 3 * 11) + 128 };

/* Code a single partition from its start. Returns how many bytes it has so
 * far. Each entry costs at most seven bits, and the last ones stay in c. */
static __attribute__((noinline)) size_t
code_single(Coder *c, const uint16_t *entry, int n, uint8_t *data)
PROMISE(
	needs(n >= 0 && n <= MOST_ENTRIES && object(c, sizeof(Coder)) && object(entry, sizeof(uint16_t) * n) && object(data, SINGLE_BYTES(MOST_ENTRIES)))
	writes(*c, bytes(data, SINGLE_BYTES(MOST_ENTRIES)))
	gives(returned <= SINGLE_BYTES(n) - 8)
)
{
	const vec reverse = REVERSE64;
	unsigned range = 254, scale = 1, pending = 16;
	uint64_t low = 0;
	uint8_t *out = data;
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, range, scale, pending, low, out, bytes(data, SINGLE_BYTES(MOST_ENTRIES)))
		keeps(i >= 0 && i <= n && scale >= 1 && scale <= 128 && pending >= 16 && pending <= 55 && UP_TO(out, data, SINGLE_BYTES(n)) &&
			8 * moved(out, data) + pending <= 16 + 7 * i)
		lessens(n - i)
	)
	{
		const unsigned e = entry[i], one = e >> 8;
		const unsigned part = ((range * e & 0xffff) >> 8) ^ one;
		low = low * scale + ((range - part) & one);
		pending += __builtin_ctz(scale);
		if (pending > 55)
			SPILL(data, out, low, pending, reverse);
		scale = 1u << ((__builtin_clz(part + 1) - 24) & 7);
		range = (part + 1) * scale - 1;
	}
	SPILL(data, out, low, pending, reverse);
	*c = (Coder) { low, pending, range, scale };
	return out - data;
}

/* Any value between low and low plus the range ends the partition. Returns
 * how many bytes follow. */
static int
coder_finish(const Coder *c, uint8_t out[3])
{
	const unsigned pending = 16 | (c->pending & 7);
	const uint32_t low = (uint32_t) c->low << (24 - pending);
	out[0] = low >> 16;
	out[1] = low >> 8;
	out[2] = low;
	return pending > 16 ? 3 : 2;
}

/* ---- First pass ---- */

/* Transpose 8 entries of 8 lanes in two parts. */
INLINE void
prepare_entries(const uint16_t *in, int part, vec rest[4], vec out[8])
PROMISE(
	needs(object(in, sizeof(uint16_t) * (7 * ROW + 8)) && object(rest, 4 * sizeof(vec)) && object(out, 8 * sizeof(vec)))
	writes(whole(rest), whole(out))
)
{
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

/* Powers of two which scale a size to at least 128. The first table is for 16 minus the
 * sizes below that, the second one for the upper half of the others. Each of them has
 * zero for what the other one knows, and for the upper halves of the lanes. */
typedef struct {
	vec small, large;
	vec one, sixteen, most;      /* 1, 16 and 256 in each lane */
} Tables;

/* One step of eight lanes, whose ranges are size * scale: at least 128, and below
 * 256. Of a range, a bit gets (range * chance + rest) >> 8, where chance is 256 minus
 * the entry's for a one, and rest is 256 - chance, or one less for a one. Returns
 * what a one adds to the code value.
 *
 * The next step waits only for the size and the scale. It multiplies the size with
 * its chance while the scale is looked up. */
INLINE vec
code_step(const Tables *t, vec e, vec *size, vec *scale)
{
	const vec one = wasm_i16x8_shr(e, 15), chance = wasm_i16x8_abs(e);
	const vec rest = wasm_i16x8_sub(wasm_i16x8_add(t->most, one), chance);
	const vec range = wasm_i16x8_mul(*size, *scale);
	vec product = wasm_i16x8_mul(*size, chance);
	IN_ORDER(product);
	const vec sum = wasm_i16x8_add(wasm_i16x8_mul(product, *scale), rest);
	*size = wasm_u16x8_shr(sum, 8);
	*scale = wasm_v128_or(pick(t->small, wasm_u8x16_sub_sat(t->sixteen, *size)), pick(t->large, wasm_u16x8_shr(sum, 12)));
	vec add = wasm_v128_and(wasm_i16x8_sub(range, *size), one);
	IN_ORDER(add);
	return add;
}

/* Combine the four pairs of four lanes. */
INLINE void
merge_pairs(const Pair p[4], int high, vec one, Half *out, int lane)
PROMISE(
	needs(object(p, 4 * sizeof(Pair)) && object(out, sizeof(Half)) && lane >= 0 && lane <= LANES - 4)
	writes(whole(out))
)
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
set_lane(Partition *list, int k, int i)
{
	const Partition *const p = partition_at(list, i);
	lanes.ahead[k] = i;
	const unsigned scale = p ? p->coder.scale : 1, range = p ? p->coder.range + 1 : 255;
	((uint16_t *) lanes.size)[k] = range >> __builtin_ctz(scale | 128);
	((uint16_t *) lanes.scale)[k] = scale;
}

static __attribute__((noinline)) void
switch_lanes(Partition *list, unsigned set)
PROMISE(
	needs(LIST(list) && set <= 0xffff)
	writes(whole(list), whole(&lanes))
)
{
	for (; set; set &= set - 1)
	LOOP(writes(set, whole(list), whole(&lanes)) keeps(set <= 0xffff) lessens(set))
	{
		const int k = __builtin_ctz(set);
		Partition *const p = partition_at(list, lanes.ahead[k]);
		if (p) {
			const unsigned scale = ((uint16_t *) lanes.scale)[k];
			p->coder.range = ((uint16_t *) lanes.size)[k] * scale - 1;
			p->coder.scale = scale;
			set_lane(list, k, p->next);
		}
	}
}

/* The first pass over a unit
 * Proof: unwind code_unit.0:3 code_unit.1:3 code_unit.2:3 code_unit.3:5 code_unit.4:3 code_unit.5:3 */
INLINE void
code_unit(const Tables *t, int unit, int wide)
PROMISE(
	needs(object(t, sizeof(Tables)) && wide >= 1 && wide <= 2)
	writes(whole(&lanes))
)
{
	/* Only if the compiler knows these limits, it puts the constant parts of
	 * addresses into the instructions. */
	const int u = unit & (UNITS - 1);
	vec size[2], scale[2], before[2];
	for (int v = 0; v < wide; v++) {
		size[v] = lanes.size[v];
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
				const vec last_scale = scale[v];
				const vec add = code_step(t, lanes.entries[half][v][2 * i], &size[v], &scale[v]);
				now[v][i].factor = wasm_i16x8_mul(last_scale, scale[v]);
				before[v] = wasm_i16x8_mul(add, scale[v]);
				IN_ORDER(before[v]);
			}
			if (i < 2 * wide)
				merge_pairs(last[i >> 1], i & 1, t->one, &lanes.halves[2 * u + half], 8 * (i >> 1) + 4 * (i & 1));
			_Pragma("GCC unroll 2")
			for (int v = 0; v < wide; v++)
				now[v][i].sum = wasm_i16x8_add(before[v], code_step(t, lanes.entries[half][v][2 * i + 1], &size[v], &scale[v]));
			if (i < 2 * wide)
				prepare_entries(next + 8 * (i >> 1) * ROW, i & 1, lanes.rest[i >> 1], lanes.entries[!half][i >> 1]);
		}
	}
	for (int v = 0; v < wide; v++) {
		lanes.size[v] = size[v];
		lanes.scale[v] = scale[v];
	}
}

INLINE void
code_ranges(Partition *list, int units, int wide)
{
	const Tables t = {
		KEPT8(0, 16, 16, 16, 16, 16, 16, 16, 16, 32, 32, 32, 32, 64, 64, -128),
		KEPT8(0, 8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1),
		SPLAT16(1), SPLAT16(16), SPLAT16(256),
	};
	_Pragma("GCC unroll 4")
	for (int i = 0; i < 2 * wide; i++)
		prepare_entries(lanes.entry[8 * (i >> 1)], i & 1, lanes.rest[i >> 1], lanes.entries[0][i >> 1]);
	for (int u = 0; u < units; u++)
	COUNTS(u, units, whole(list), whole(&lanes))
	{
		if (lanes.switches[u])
			switch_lanes(list, lanes.switches[u]);
		code_unit(&t, u, wide);
	}
	_Pragma("GCC unroll 4")
	for (int i = 0; i < 2 * wide; i++)
		merge_pairs(lanes.pairs[1][i >> 1], i & 1, t.one, &lanes.halves[2 * units], 8 * (i >> 1) + 4 * (i & 1));
}

/* Proof: unwind code_ranges.0:3 code_ranges.2:3 */
STEP void
code_ranges_8(Partition *list, int units)
PROMISE(
	needs(LIST(list) && units >= 0 && units <= UNITS)
	writes(whole(list), whole(&lanes))
)
{
	code_ranges(list, units, 1);
}

/* Proof: unwind code_ranges.0:5 code_ranges.2:5 */
STEP void
code_ranges_16(Partition *list, int units)
PROMISE(
	needs(LIST(list) && units >= 0 && units <= UNITS)
	writes(whole(list), whole(&lanes))
)
{
	code_ranges(list, units, 2);
}

/* ---- Second pass ---- */

/* Apply half a unit which grows the output by any number of bits. Returns the
 * new size of the output. */
static __attribute__((noinline)) size_t
advance_slowly(Coder *c, uint8_t *data, size_t size, unsigned grown, uint64_t sum)
PROMISE(
	needs(object(c, sizeof(Coder)) && c->pending >= 16 && c->pending <= 23 && grown <= 64)
	needs(size <= UINT32_MAX - 16 && object(data, size + 16))
	writes(*c, whole(data))
	gives(c->pending >= 16 && c->pending <= 23 && returned >= size && returned <= size + 8)
)
{
	const vec reverse = REVERSE64;
	uint8_t *out = data + size;
	for (;;)
	LOOP(
		writes(out, grown, sum, *c, whole(data))
		keeps(c->pending >= 16 && c->pending <= 23 && grown <= 64 && together(out, data) && moved(out, data) >= size)
		keeps(8 * (moved(out, data) - size) + c->pending + grown <= 23 + 64)
		lessens(grown)
	)
	{
		const unsigned now = grown < 63 - c->pending ? grown : 63 - c->pending;
		grown -= now;
		c->low = (c->low << now) + (sum >> grown);
		sum &= ((uint64_t) 1 << grown) - 1;
		c->pending += now;
		SPILL(data, out, c->low, c->pending, reverse);
		if (!grown)
			break;
	}
	return out - data;
}

/* The bits which a factor adds. In a proof it can be zero. */
INLINE unsigned
growth(uint64_t factor)
{
	return factor ? __builtin_ctzll(factor) : 64;
}

/* A proof takes any number for it, instead of a search through all lanes. */
INLINE uint64_t
number_at(const uint64_t *p)
PROMISE(needs(object(p, sizeof(*p))) writes())
{
	return *p;
}

/* Append the output of some units of a lane to data, which has LANE_BYTES more
 * than its size. Returns the new size. This works for any units. */
static __attribute__((noinline)) size_t
write_slowly(Coder *c, uint8_t *data, size_t size, int k, int from, int to)
PROMISE(
	needs(object(c, sizeof(Coder)) && k >= 0 && k < LANES && from >= 0 && from <= to && to <= UNITS)
	needs(size <= UINT32_MAX - LANE_BYTES && object(data, size + LANE_BYTES))
	writes(*c, whole(data))
	gives(returned >= size && returned <= size + 16 * (to - from))
)
{
	c->pending = 16 | (c->pending & 7);
	for (int i = 1 + 2 * from; i < 1 + 2 * to; i++)
	LOOP(
		writes(i, size, *c, whole(data))
		keeps(i >= 1 + 2 * from && i <= 1 + 2 * to && c->pending >= 16 && c->pending <= 23)
		keeps(size >= entered(size) && size <= entered(size) + 8 * (i - 1 - 2 * from))
		lessens(1 + 2 * to - i)
	)
	{
		const Half *const h = &lanes.halves[i];
		size = advance_slowly(c, data, size, growth(h->factor[k]), h->sum[k]);
	}
	return size;
}

/* The same. A unit nearly always fits into the code value, and carries rarely reach the
 * written bytes. So all units go without branches first, and at the end `never` is negative if
 * one of them needed more. */
STEP size_t
write_units(Coder *c, uint8_t *data, size_t size, int k, int from, int to)
PROMISE(
	needs(object(c, sizeof(Coder)) && k >= 0 && k < LANES && from >= 0 && from <= to && to <= UNITS)
	needs(size <= UINT32_MAX - LANE_BYTES && object(data, size + LANE_BYTES))
	writes(*c, whole(data))
	gives(returned >= size && returned <= size + 16 * (to - from))
)
{
	enum { HALF = sizeof(Half) / sizeof(uint64_t) };
	const vec reverse = REVERSE64;
	uint64_t low = c->low, never = 0;
	unsigned pending = 16 | (c->pending & 7);
	uint8_t *out = data + size;
	/* The sums of this lane, with its factors LANES further on */
	const uint64_t *const sums = lanes.halves[0].sum + k, *p = sums + (1 + 2 * from) * HALF;
	for (int n = to - from; n > 0; n--, p += 2 * HALF)
	LOOP(
		writes(n, p, low, pending, out, never, whole(data))
		keeps(n >= 0 && n <= to - from && pending >= 16 && pending <= 23 && p == sums + (1 + 2 * (to - n)) * HALF &&
			moved(out, data) >= size && UP_TO(out, data, size + 16 * (to - from - n)))
		lessens(n)
	)
	{
		remember(p, sums);
		remember(out, data);
		/* Both halves together: the next unit waits only for a product and a sum. */
		const uint64_t f0 = number_at(p + LANES), f1 = number_at(p + HALF + LANES), factor = f0 * f1;
		low = low * factor + (number_at(p) * f1 + number_at(p + HALF));
		pending += growth(factor);
		const uint64_t top = low << ((63 - pending) & 63);
		never |= top | ((uint64_t) 63 - pending);
		wasm_v128_store64_lane(out, pick(wasm_i64x2_splat(top << 1), reverse), 0);
		out += (pending >> 3) - 2;
		pending = 16 | (pending & 7);
		low &= ((uint64_t) 1 << pending) - 1;
	}
	if (__builtin_expect((int64_t) never < 0, 0))
		return write_slowly(c, data, size, k, from, to);
	c->low = low;
	c->pending = pending;
	return out - data;
}

/* The bytes of a partition, with room for the output of a block. A bit rarely
 * costs more than one bit of output, but can cost seven. */
static Piece *
bytes_of(Partition *p)
PROMISE(
	needs(object(p, sizeof(Partition)))
	writes(pointer(p->bytes), heap)
	gives(returned == NULL || (PIECE(returned) && returned->room - returned->size >= LANE_BYTES))
)
{
	Piece *const old = piece_at(p->bytes);
	if (!old || old->room - old->size >= LANE_BYTES)
		return old;
	/* A large one grows by less, because memory is limited. */
	const size_t room = old->room + (old->room < 1 << 17 ? old->room : old->room / 4) + LANE_BYTES;
	Piece *const more = room > old->room ? new_piece(room) : NULL;
	if (!more || room - old->size < LANE_BYTES)
		return NULL;
	copy_bytes(more->data, old->data, old->size only_proof(, 0));
	more->size = old->size;
	check_piece(more);
	free(old);
	p->bytes = more;
	return more;
}

/* Write some units of a partition, maybe its last ones. Returns 0 if memory
 * runs out. */
static int
write_partition(Partition *p, int k, int from, int to, int last)
PROMISE(
	needs(object(p, sizeof(Partition)) && k >= 0 && k < LANES && from >= 0 && from <= to && to <= UNITS)
	writes(pointer(p->bytes), p->coder, heap)
)
{
	Piece *const b = bytes_of(p);
	if (!b)
		return 0;
	b->size = write_units(&p->coder, b->data, b->size, k, from, to);
	if (last && !p->open)
		b->size += coder_finish(&p->coder, b->data + b->size);
	check_piece(b);
	return 1;
}

/* Write all units of a lane, which can belong to several partitions. */
static int
write_lane(Partition *list, int k)
PROMISE(
	needs(LIST(list) && k >= 0 && k < LANES)
	writes(whole(list), lanes.part[k], heap)
)
{
	int from = 0, i = lanes.part[k];
	for (uint32_t ends = lanes.ends[k] & ((1u << UNITS) - 1); ends; ends &= ends - 1)
	LOOP(
		writes(ends, from, i, whole(list), heap)
		keeps(ends < 1u << UNITS && from >= 0 && from < UNITS && (ends >> from << from) == ends)
		lessens(ends)
	)
	{
		const int to = __builtin_ctz(ends);
		Partition *const p = partition_at(list, i);
		if (!p || !write_partition(p, k, from, to, 1))
			return 0;
		i = p->next;
		from = to;
	}
	lanes.part[k] = i;
	Partition *const p = partition_at(list, i);
	return !p || write_partition(p, k, from, UNITS, 0);
}

/* ---- Symbols ---- */

INLINE uint16_t
entry_of(int probability, int bit)
{
	return probability | (bit ? 0xff00 : 0);
}

/* Append the bits of symbols to a lane until it is full. Returns how many
 * symbols this takes. */
STEP uint32_t
expand(const uint32_t *first, uint32_t n, const Vectors vectors, uint16_t *entry, int *end)
PROMISE(
	needs(n > 0 && n <= UINT32_MAX / sizeof(uint32_t) && object(first, sizeof(uint32_t) * n) && VECTORS(vectors))
	needs(object(entry, sizeof(uint16_t) * ROW) && object(end, sizeof(*end)) && *end >= 0 && *end < STEPS)
	writes(whole(entry), *end)
	gives(returned > 0 && returned <= n && *end >= 0 && *end < STEPS + 4 * 15 && (returned == n || *end >= STEPS))
)
{
	const uint32_t *symbol = first, *const last = first + n;
	uint16_t *out = entry + *end;
	/* This hides where the limit comes from. Otherwise the compiler would count
	 * with an index instead of a pointer, which takes more instructions. */
	const uint16_t *limit = entry + STEPS;
	IN_ORDER(limit);
	/* Two symbols. */
#define EXPAND(two, at) do { \
		const vec from = wasm_v128_load((const uint8_t *) vectors + ((two) >> (at + 20) & 0xff0)); \
		wasm_v128_store(out, pick(from, wasm_v128_load((const uint8_t *) rows + ((two) >> (at + 4) & 0xff0)))); \
		out += (two) >> at & 15; \
	} while (0)
	for (; last - symbol >= 4 && out < limit; symbol += 4)
	LOOP(
		writes(symbol, out, whole(entry))
		keeps(UP_TO(symbol, first, sizeof(uint32_t) * n) && moved(symbol, first) % sizeof(uint32_t) == 0)
		keeps(UP_TO(out, entry, sizeof(uint16_t) * (STEPS + 4 * 15 - 1)) && moved(out, entry) % sizeof(uint16_t) == 0)
		keeps(moved(symbol, first) > 0 || moved(out, entry) < sizeof(uint16_t) * STEPS)
		lessens(last - symbol)
	)
	{
		remember(symbol, first);
		remember(out, entry);
		uint64_t a, b;
		memcpy(&a, symbol, 8);
		memcpy(&b, symbol + 2, 8);
		EXPAND(a, 0);
		EXPAND(a, 32);
		EXPAND(b, 0);
		EXPAND(b, 32);
	}
	if (out < limit)
		while (symbol < last)
		LOOP(
			writes(symbol, out, whole(entry))
			keeps(UP_TO(symbol, first, sizeof(uint32_t) * n) && moved(symbol, first) % sizeof(uint32_t) == 0)
			keeps(together(out, entry) && moved(out, entry) % sizeof(uint16_t) == 0 &&
				moved(out, entry) / sizeof(uint16_t) + 15 * (n - moved(symbol, first) / sizeof(uint32_t)) <= STEPS - 1 + 3 * 15)
			lessens(last - symbol)
		)
		{
			remember(symbol, first);
			remember(out, entry);
			const uint64_t s = *symbol++;
			EXPAND(s, 0);
		}
#undef EXPAND
	*end = out - entry;
	return symbol - first;
}

/* ---- Runs ---- */

/* The run with this number in an array, or an empty one */
static Run
run_at(Place runs, uint32_t number)
PROMISE(needs(1) writes())
{
	const Piece *const p = piece_at(runs.piece);
	const size_t at = runs.at + number * sizeof(Run);
	Run r = { 0 };
	if (p && at <= p->size && p->size - at >= sizeof(r))
		memcpy(&r, p->data + at, sizeof(r));
	return r;
}

/* The next symbols of a run which are next to each other. Returns NULL if
 * there are none. */
static const uint32_t *
next_symbols(Run *r, uint32_t *n)
PROMISE(
	needs(object(r, sizeof(Run)) && object(n, sizeof(*n)))
	writes(*n, r->start)
	gives(returned == NULL || (*n > 0 && *n <= r->symbols && *n <= UINT32_MAX / sizeof(uint32_t) && object(returned, sizeof(uint32_t) * *n)))
)
{
	const Piece *p = piece_at(r->start.piece);
	if (p && r->start.at >= p->size) {
		r->start = (Place) { p->next, 0 };
		p = piece_at(p->next);
	}
	if (!p || r->start.at > p->size)
		return NULL;
	const uint32_t here = (p->size - r->start.at) / sizeof(uint32_t);
	*n = here < r->symbols ? here : r->symbols;
	return *n ? (const uint32_t *) (p->data + r->start.at) : NULL;
}

static void
skip_symbols(Run *r, uint32_t n)
{
	r->start.at += n * sizeof(uint32_t);
	r->symbols -= n;
}

/* ---- Scheduling ---- */

/* Append the bits of a partition to a lane until it is full, or until the
 * partition has no more symbols. Returns the new end of the lane. */
static int
take_symbols(Partition *p, const Vectors *tables, uint16_t *entry, int at)
PROMISE(
	needs(object(p, sizeof(Partition)) && TABLES_OF(tables) && object(entry, sizeof(uint16_t) * ROW) && at >= 0 && at < STEPS)
	writes(p->now, p->at, p->left, p->held, whole(entry))
	gives(returned >= 0 && returned < STEPS + OVERRUN)
)
{
	if (p->held) {
		memcpy(entry + at, p->hold, sizeof(p->hold));
		at += p->held & (UNIT - 1);
		p->held = 0;
	}
	while (at < STEPS && (p->now.symbols || p->left))
	LOOP(
		writes(at, p->now, p->at, p->left, whole(entry))
		keeps(at >= 0 && at < STEPS + 4 * 15)
		lessens(p->left, p->now.symbols)
	)
	{
		if (!p->now.symbols) {
			p->now = run_at(p->runs, p->at);
			p->at += p->distance;
			p->left--;
			continue;
		}
		uint32_t n;
		const uint32_t *const symbol = next_symbols(&p->now, &n);
		if (symbol)
			skip_symbols(&p->now, expand(symbol, n, p->modes ? mode_vecs : tables[p->table & (TABLES - 1)], entry, &at));
		else
			p->now.symbols = 0;
	}
	return at;
}

/* Begin the next block of a lane with the entries which passed the last one.
 * Returns how many these are. */
static int
begin_lane(int k)
PROMISE(
	needs(k >= 0 && k < LANES)
	writes(whole(&lanes))
	gives(returned >= 0 && returned < OVERRUN)
)
{
	const int extra = lanes.extra[k] & (OVERRUN - 1);
	if (extra)
		for (int i = 0; i < OVERRUN; i += 8) {
			vec v = wasm_v128_load(lanes.entry[k] + STEPS + i);
			/* Without this, the compiler makes a memory.copy of the
			 * loop, which is slow for so few bytes. */
			IN_ORDER(v);
			wasm_v128_store(lanes.entry[k] + i, v);
		}
	return extra;
}

/* Complete a lane for this block. */
static void
end_lane(int k, int at)
PROMISE(
	needs(k >= 0 && k < LANES && at >= 0 && at < ROW)
	writes(whole(&lanes))
)
{
	const vec filler = wasm_i16x8_splat(FILLER);
	lanes.extra[k] = at > STEPS ? at - STEPS : 0;
	for (; at < STEPS; at += 8)
	COUNTS(at, STEPS + 7, whole(&lanes))
		wasm_v128_store(lanes.entry[k] + at, filler);
}

/* Complete the last unit of a partition without more symbols. Returns the end
 * of the unit. */
static int
end_partition(Partition *p, uint16_t *entry, int at)
PROMISE(
	needs(object(p, sizeof(Partition)) && object(entry, sizeof(uint16_t) * ROW) && at >= 0 && at < STEPS)
	writes(p->held, p->hold, whole(entry))
	gives(returned >= 0 && returned <= STEPS)
)
{
	if (p->open) {
		/* Such a partition is alone in its lane. */
		p->held = at % UNIT;
		at -= p->held;
		memcpy(p->hold, entry + at, sizeof(p->hold));
		return at;
	}
	/* At least one entry: a lane switches once before a unit. */
	const vec filler = wasm_i16x8_splat(FILLER);
	wasm_v128_store(entry + at, filler);
	wasm_v128_store(entry + at + 8, filler);
	return at + UNIT - at % UNIT;
}

/* A lane switches to its next partition before this unit. */
static void
switch_before(int k, int unit)
PROMISE(
	needs(k >= 0 && k < LANES && unit >= 0 && unit <= UNITS)
	writes(whole(&lanes))
)
{
	lanes.ends[k] |= 1u << unit;
	lanes.switches[unit] |= 1 << k;
}

/* The partition that begins after i others */
INLINE int
in_turn(int i)
{
	return i >= 0 && i < PARTITIONS ? lanes.order[i] : -1;
}

/* Fill one lane for the next block, with several partitions if they are
 * short. Returns the first partition for the other lanes. */
static int
fill_lane(Partition *list, int count, const Vectors *tables, int k, int next)
PROMISE(
	needs(LIST(list) && TABLES_OF(tables) && count >= 0 && count <= PARTITIONS && k >= 0 && k < LANES && next >= 0 && next <= count)
	writes(whole(list), whole(&lanes))
	gives(returned >= next && returned <= count)
)
{
	int at = begin_lane(k), i = lanes.tail[k];
	while (at < STEPS && i >= 0 && i < PARTITIONS)
	LOOP(
		writes(at, i, next, whole(list), whole(&lanes))
		keeps(at >= 0 && at < ROW && next >= entered(next) && next <= count)
		lessens(count - next, i >= 0)
	)
	{
		Partition *const p = &list[i];
		at = take_symbols(p, tables, lanes.entry[k], at);
		if (at >= STEPS)
			break;
		at = end_partition(p, lanes.entry[k], at);
		switch_before(k, at / UNIT);
		i = p->next = next < count ? in_turn(next++) : -1;
	}
	lanes.tail[k] = i;
	end_lane(k, at);
	return next;
}

/* Fill all lanes. Returns how many are in use, and the length of the longest. */
static int
fill_lanes(Partition *list, int count, const Vectors *tables, int *next, int *units)
PROMISE(
	needs(LIST(list) && TABLES_OF(tables) && count >= 0 && count <= PARTITIONS)
	needs(object(next, sizeof(*next)) && *next >= 0 && *next <= count && object(units, sizeof(*units)))
	writes(whole(list), whole(&lanes), *next, *units)
	gives(returned >= 0 && returned <= LANES && *next >= 0 && *next <= count && *units >= 0 && *units <= UNITS)
)
{
	int used = 0;
	*units = 0;
	for (int k = 0; k < LANES; k++)
	LOOP(
		writes(k, used, *next, *units, whole(list), whole(&lanes))
		keeps(k >= 0 && k <= LANES && used >= 0 && used <= k && *next >= 0 && *next <= count && *units >= 0 && *units <= UNITS)
		lessens(LANES - k)
	)
	{
		/* The last partition of this lane is complete. */
		if (lanes.part[k] < 0)
			continue;
		*next = fill_lane(list, count, tables, k, *next);
		used = k + 1;
		const int last = lanes.tail[k] >= 0 ? UNITS : 31 - __builtin_clz(lanes.ends[k] | 1);
		if (last > *units)
			*units = last < UNITS ? last : UNITS;
	}
	return used;
}

/* Code the entries of the lanes, and write the result. */
static int
code_lanes(Partition *list, int used, int units)
PROMISE(
	needs(LIST(list) && used >= 0 && used <= LANES && units >= 0 && units <= UNITS)
	writes(whole(list), whole(&lanes), heap)
)
{
	if (used > 8)
		code_ranges_16(list, units);
	else
		code_ranges_8(list, units);
	/* The longest lanes end here. After a full block the next one
	 * begins with this. */
	if (units < UNITS)
		switch_lanes(list, lanes.switches[units]);
	for (int k = 0; k < used; k++)
	COUNTS(k, used, whole(list), whole(&lanes), heap)
		if (!write_lane(list, k))
			return 0;
	for (int k = 0; k < LANES; k++)
	COUNTS(k, LANES, whole(&lanes))
		lanes.ends[k] >>= UNITS;
	memcpy(lanes.switches, lanes.switches + UNITS, OVERRUN_UNITS * sizeof(lanes.switches[0]));
	memset(lanes.switches + OVERRUN_UNITS, 0, sizeof(lanes.switches) - OVERRUN_UNITS * sizeof(lanes.switches[0]));
	return 1;
}

static void
start_lanes(Partition *list, int count)
PROMISE(
	needs(LIST(list) && count >= 0 && count <= PARTITIONS)
	writes(whole(&lanes))
)
{
	memset(lanes.ends, 0, sizeof(lanes.ends));
	memset(lanes.switches, 0, sizeof(lanes.switches));
	for (int k = 0; k < LANES; k++)
	COUNTS(k, LANES, whole(&lanes))
	{
		const int i = k < count ? in_turn(k) : -1;
		lanes.part[k] = lanes.tail[k] = i;
		lanes.extra[k] = 0;
		set_lane(list, k, i);
	}
}

/* The room for the bytes of a partition depends on its symbols. */
static size_t
length_of(const Partition *p)
{
	const Piece *const bytes = p ? piece_at(p->bytes) : NULL;
	return bytes ? bytes->room : 0;
}

/* Put the longest partitions first. The lanes then end at about the same time. Returns how
 * many lanes are the fastest: half of them if these wait for the longest partition anyway. */
static int
sort_partitions(Partition *list, int count)
PROMISE(
	needs(LIST(list) && count >= 0 && count <= PARTITIONS)
	writes(whole(&lanes))
	gives(returned >= 0 && returned <= LANES && returned <= count)
)
{
	size_t all = 0, longest = 0;
	for (int i = 0; i < count; i++)
	COUNTS(i, count, all, longest, whole(&lanes))
	{
		const size_t length = length_of(&list[i]);
		int at = i;
		for (; at > 0 && length_of(partition_at(list, lanes.order[at - 1])) < length; at--)
		LOOP(writes(at, whole(&lanes)) keeps(at >= 0 && at <= i) lessens(at))
			lanes.order[at] = lanes.order[at - 1];
		lanes.order[at] = i;
		all += length;
		longest = length > longest ? length : longest;
	}
	const int most = longest * (LANES / 2 + 1) >= all ? LANES / 2 : LANES;
	return count < most ? count : most;
}

/* Code all symbols of any number of partitions. Only the first LANES / 2 of them can be
 * open, without others. Returns 0 if memory runs out. */
static int
code_partitions(Partition *list, int count, size_t symbols, const Vectors *tables)
PROMISE(
	needs(LIST(list) && TABLES_OF(tables) && count >= 0 && count <= PARTITIONS)
	writes(whole(list), whole(&lanes), heap)
)
{
	int next = sort_partitions(list, count);
	start_lanes(list, next);
	/* Each block takes a symbol or ends a partition, so there cannot be more. */
	for (uint64_t most = (uint64_t) symbols + count + 1; most; most--)
	LOOP(
		writes(most, next, whole(list), whole(&lanes), heap)
		keeps(next >= 0 && next <= count)
		lessens(most)
	)
	{
		int units;
		const int used = fill_lanes(list, count, tables, &next, &units);
		if (!used)
			return 1;
		if (!code_lanes(list, used, units))
			return 0;
	}
	return 0;
}
