/* The steps of the package that are in assembly, and others which the tests with
 * sanitizers and the proofs about memory don't see, for twins.mjs. Compile each
 * subject twice: as it is, and with -DONLY_C. That gets the C code which they have
 * instead. It needs -O0, too: otherwise the compiler removes loads that the C code
 * has. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wasm_simd128.h>
#ifdef ONLY_C
#undef __has_feature
#define __has_feature(x) 1
#endif
#define PROVE __attribute__((used, visibility("default")))
/* Both versions need the same static variables at the same places. So these can't
 * be removed or taken apart: somebody else could use their addresses. */
#define KEEP(x) __asm__ volatile("" : : "r"(x))
/* The linker lists their places only if one of them isn't zero. */
PROVE int not_zero = 1;

#if defined(IN_ZLIB)
#include "../zlib-reader.c"

PROVE void
variables(void)
{
	KEEP(tokens);
	KEEP(distance_table);
	KEEP(litlen_more);
	KEEP(distance_more);
	KEEP(size_table);
}

/* One more bit for a table */
PROVE void
twice(int table, int bits)
{
	switch (table) {
	case 0: tokens_twice(bits); break;
	case 1: distance_twice(bits); break;
	default: size_twice(bits);
	}
}

/* As in read_with() */
#define DROP(n) (STAY_RIGHT(n), SKIP(n))
#define SKIP(n) (bits >>= (n) & 63, have -= (n))
#define STAY_RIGHT(n) ((void) 0)       /* for the proofs about memory */

typedef struct { uint64_t bits, have, entry; const uint8_t *in; uint8_t *out; uint32_t at; } State;

/* One token, with new bits for the next one or without */
PROVE void
token_step(State *s, int more)
{
	uint64_t bits = s->bits, have = s->have, entry;
	const uint8_t *const input = 0;
	size_t in = START(input) + (size_t) s->in;
	uint8_t *out = s->out;
	uint32_t at;
#ifdef ONLY_C
	/* As in one_token() */
	at = (uint32_t) bits & ((1 << TOKEN_BITS) - 1) << TOKEN_SCALE;
	entry = token_at(at);
	if (more)
		FILL();
	const unsigned back = entry & WORDS ? 0 : (unsigned) (entry >> 48) + EXTRA_OF(entry);
	put_token(out - back, back, at);
	out += entry >> 8 & 31;
	DROP(entry);
#else
	LOOK_AT_TOKEN();
	if (more)
		FILL();
	PUT_TOKEN();
#endif
	s->bits = bits;
	s->have = have;
	s->entry = entry;
	s->in = (const uint8_t *) (in - START(input));
	s->out = out;
	s->at = at;
}

/* The loop around them, until there are `more` bytes of output. The input begins where it
 * starts. */
PROVE int
token_loop(State *s, size_t limit, size_t done, int last, int first, int more, int is_kept)
{
	ZlibReader z;
	z.place = is_kept ? ZLIB_ALL_KEPT : ZLIB_IN_PART;
	z.kept = (uint8_t *) s->in;
	z.at = 0;
	z.used = s->at;
	z.state = CODES;
	z.last = last;
	uint8_t *const buffer = s->out - done;
	const int ok = first ? read_first_tokens(&z, s->in, limit, buffer, &done, done + more) : read_tokens(&z, s->in, limit, buffer, &done, done + more);
	s->in += z.at;
	s->at = z.used;
	s->entry = z.state;
	s->have = done;
	return ok;
}

#elif defined(IN_LANES)
#include <stddef.h>
#include "../jpeg-lanes.h"

/* Where twins.mjs finds the tables of the parts */
PROVE const uint32_t part_tables = offsetof(__typeof__(lanes), tables);

PROVE void
variables(void)
{
	KEEP(&lanes);
	KEEP(lane_bytes);
	KEEP(lane_part);
	KEEP(lane_x);
	KEEP(lane_before);
	KEEP(lane_log);
	KEEP(lane_to);
	KEEP(&lane_lists);
	KEEP(&lane_slots);
	KEEP(&lane_steps);
	KEEP(lane_tables);
	KEEP(lane_masks);
}

PROVE int
turn(int round, int wide)
{
	lanes.values = wide;
#ifdef ONLY_C
	/* wide_rounds() and narrow_rounds() are this with a constant. With one of
	 * these, half of the ways would lead nowhere. */
	return lanes_rounds(round, wide);
#else
	return wide ? wide_turn(round) : narrow_turn(round);
#endif
}

PROVE void
word(uint32_t place, uint64_t *out)
{
	*out = lane_word(place);
}

#elif defined(IN_COEFFICIENTS)
#include "../jpeg-coefficients.h"

PROVE void
few_drop(uint64_t *state)
{
	uint64_t w = state[0];
	FEW_DROP(w, state[1]);
	state[0] = w;
}

PROVE void
few_look(uint64_t *state, const Few *t, int first)
{
	uint64_t w = state[0], sum = state[1];
	if (first)
		FEW_LOOK(w, sum, t, FEW_FIRST);
	else
		FEW_LOOK(w, sum, t, FEW_NEXT);
	state[0] = w;
	state[1] = sum;
}

#elif defined(IN_SYMBOLS)
#include "../vp8l-symbols.c"

PROVE uint32_t
second_entry(const uint8_t *tables, const uint8_t *place, uint32_t entries)
{
	return value_for(tables, place, entries);
}

PROVE uint32_t
pixel_start(uint8_t *p, uint8_t *pixels)
{
	return (uintptr_t) start_of(p, pixels);
}

#elif defined(MISTAKES)
/* With ONLY_C, this ignores the fault. Otherwise it's a mistake that is easy to
 * make in assembly. twins.mjs has to notice each of them. */
#ifdef ONLY_C
#define FAULT(i) 0
#else
#define FAULT(i) (fault == (i))
#endif

static uint32_t calls;

PROVE void
variables(void)
{
	KEEP(&calls);
}

PROVE int
mistake(uint64_t *state, uint8_t *out, const uint32_t *table, int fault)
{
	const uint64_t x = *state;
	const uint32_t at = x >> 3 & (FAULT(1) ? 511 : 255), e = FAULT(2) ? *(const volatile uint64_t *) (table + at) : table[at];
	const uint64_t y = x ^ e;
	if (FAULT(13) || FAULT(14))
		(void) *(const volatile uint32_t *) (table + at + (FAULT(13) ? 1 : 2));
	if (FAULT(3))
		wasm_v128_store(out + (e & 15), wasm_u64x2_make(y, 0));
	else if (FAULT(4)) {
		/* The two can overlap. */
		*(volatile uint32_t *) (out + (e >> 4 & 15)) = e;
		memcpy(out + (e & 15), &y, 8);
	}
	else if (FAULT(11) || FAULT(12)) {
		/* The upper quarter follows. */
		*(volatile uint64_t *) (out + (e & 15)) = x;
		*(volatile uint64_t *) (out + (e & 15)) = y << 16 >> 16;
		*(volatile uint16_t *) (out + (e & 15) + (FAULT(11) ? 6 : 5)) = y >> 48;
	}
	else
		memcpy(out + (e & 15), &y, 8);
	if (!FAULT(4) && !FAULT(5))
		*(volatile uint32_t *) (out + (e >> 4 & 15) + FAULT(6)) = e;
	*state = x >> (e >> 8 & (FAULT(7) ? 31 : 63));
	if (FAULT(8))
		calls++;
	if (FAULT(9) && x == 123456789)
		return 1;
	return x & 64 ? (e >> 14 & 31) + FAULT(10) : e >> 14 & 31;
}

#elif defined(MOVED)
/* The assembly sets the wrong variable. But the two are the other way round there,
 * so the number is at the right address. twins.mjs has to notice that. */
static uint32_t first, second;
#ifdef ONLY_C
#define RIGHT first
#define OTHER second
#else
#define RIGHT second
#define OTHER first
#endif

PROVE void
variables(void)
{
	/* The compiler puts them in the order in which it sees them. */
	KEEP(&RIGHT);
	KEEP(&OTHER);
}

PROVE void
set(uint32_t x)
{
	RIGHT = x;
}
#endif
