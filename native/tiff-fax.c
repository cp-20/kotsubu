#define KNOWS_FAX
#include "tiff-fax.h"
#include <stdlib.h>
#include <string.h>
#include "simd.h"

/* The codes for runs of 0 to 63 pixels and then for 64, 128 and so on up to 1728, in white
 * and in black. A bit is in front of the first one of each code. */
static const uint16_t codes[2][64 + 27] = { {
	309, 71, 23, 24, 27, 28, 30, 31, 51, 52, 39, 40, 72, 67, 116, 117, 106, 107, 167, 140, 136,
	151, 131, 132, 168, 171, 147, 164, 152, 258, 259, 282, 283, 274, 275, 276, 277, 278, 279, 296,
	297, 298, 299, 300, 301, 260, 261, 266, 267, 338, 339, 340, 341, 292, 293, 344, 345, 346, 347,
	330, 331, 306, 307, 308, 59, 50, 87, 183, 310, 311, 356, 357, 360, 359, 716, 717, 722, 723,
	724, 725, 726, 727, 728, 729, 730, 731, 664, 665, 666, 88, 667,
}, {
	1079, 10, 7, 6, 11, 19, 18, 35, 69, 68, 132, 133, 135, 260, 263, 536, 1047, 1048, 1032, 2151,
	2152, 2156, 2103, 2088, 2071, 2072, 4298, 4299, 4300, 4301, 4200, 4201, 4202, 4203, 4306,
	4307, 4308, 4309, 4310, 4311, 4204, 4205, 4314, 4315, 4180, 4181, 4182, 4183, 4196, 4197,
	4178, 4179, 4132, 4151, 4152, 4135, 4136, 4184, 4185, 4139, 4140, 4186, 4198, 4199, 1039,
	4296, 4297, 4187, 4147, 4148, 4149, 8300, 8301, 8266, 8267, 8268, 8269, 8306, 8307, 8308,
	8309, 8310, 8311, 8274, 8275, 8276, 8277, 8282, 8283, 8292, 8293,
} };
static const uint16_t long_codes[13] = {
	2056, 2060, 2061, 4114, 4115, 4116, 4117, 4118, 4119, 4124, 4125, 4126, 4127,
};

#ifdef CBMC
#include "proofs/memory/fax-words.h"
#endif

/* The steps in two dimensions. Those up to 6 change the color near the place where it changes above, from 3 pixels to the left
 * to 3 to the right. */
enum { RUNS = 7, PASS };
enum { RAW_CODE = 15, RAW_RUN = 12, RAW_STEP = 10 };  /* table 4 of T.4 */

static unsigned
two_dimensional(unsigned bits)
PROMISE(needs(bits < 1 << FAX_STEP_BITS) writes() gives(returned == FAX_ACTION(bits)))
{
	static const uint8_t steps[][3] = {
		/* The code with a bit in front of it, its bits, and the step */
		{ 3, 1, 3 }, { 11, 3, 4 }, { 10, 3, 2 }, { 9, 3, RUNS }, { 17, 4, PASS },
		{ 67, 6, 5 }, { 66, 6, 1 }, { 131, 7, 6 }, { 130, 7, 0 },
	};
	for (unsigned i = 0; i < sizeof(steps) / 3; i++)
		if ((bits | 1 << FAX_STEP_BITS) >> (FAX_STEP_BITS - steps[i][1]) == steps[i][0])
			return steps[i][2] << 4 | steps[i][1];
	return 0;
}

/* All numbers that begin with this code. Proof: z3; separate */
static void
put_code(uint16_t *runs, unsigned code, int run)
PROMISE(
	needs(object(runs, sizeof(uint16_t) << FAX_BITS) && code >= 1 && code < 2 << FAX_BITS && run >= 0 && run < 4096)
	writes(bytes(runs + FAX_SLOT(code), sizeof(*runs) << FAX_PAD(code)))
	gives(runs[FAX_KEY] == (FAX_BEGINS(code) ? FAX_ENTRY(run, FAX_LENGTH(code)) : before(runs[FAX_KEY])))
)
{
	int bits = 0;
	while (code >> bits > 1)
	LOOP(writes(bits) keeps(bits >= 0 && bits <= FAX_BITS && code >> bits >= 1) lessens(FAX_BITS - bits))
		bits++;
	only_proof(__CPROVER_assert((unsigned) bits == FAX_LENGTH(code), "the one in front is not part of the word");)
	const int more = FAX_BITS - bits;
	const unsigned first = (code - (1u << bits)) << more;
	for (int i = 0; i < 1 << more; i++)
	LOOP(
		writes(i, bytes(runs + first, sizeof(*runs) << more))
		keeps(i >= 0 && i <= 1 << more)
		keeps(runs[FAX_KEY] == (FAX_KEY >= first && FAX_KEY - first < (unsigned) i ?
			FAX_ENTRY(run, bits) : entered(runs[FAX_KEY])))
		lessens((1 << more) - i)
	)
		runs[first + i] = run << 4 | bits;
}

#ifdef CBMC
/* Two different run lengths of one color cannot both begin at the
 * front of the same 13 bits. Proof: no-tables */
static void
fax_apart(unsigned i)
PROMISE(
	needs(i < 104)
	writes()
	gives(i == FAX_WATCH || !FAX_MATCH(i) || !FAX_MATCH(FAX_WATCH))
	gives(!FAX_MATCH(i) || FAX_KEY / 2 != RAW_CODE)
)
{
	(void) i;
}
#endif

/* The tables for runs and steps. Proof: separate; no-tables; cases FAX_LOOK; parts 3; batch 36 */
static void
put_codes(FaxCodes *c)
PROMISE(
	FAX_PICK
	needs(object(c, sizeof(FaxCodes)) && FAX_OBSERVE(c) == 0)
	writes(*c)
	gives(FAX_STEPS(c))
	gives(!FAX_MATCH(FAX_WATCH) || FAX_OBSERVE(c) == FAX_WROTE(FAX_WATCH))
	gives(FAX_KEY / 2 != RAW_CODE || !FAX_OBSERVE(c))
)
{
	for (unsigned i = 0; i < 1 << FAX_STEP_BITS; i++)
	LOOP(
		writes(i, whole(c))
		keeps(i <= 1 << FAX_STEP_BITS && (FAX_STEP_KEY >= i || FAX_STEPS(c)))
		keeps(FAX_OBSERVE(c) == 0)
		lessens((1 << FAX_STEP_BITS) - i)
	)
		c->steps[i] = two_dimensional(i);
	for (int color = 0; color < 2; color++)
	LOOP(
		writes(color, whole(c))
		keeps(color >= 0 && color <= 2 && FAX_OWNS(c, FAX_LIMIT(color, 0)))
		lessens(2 - color)
	)
	{
		for (int i = 0; i < 64 + 27; i++)
		LOOP(
			writes(i, whole(c))
			keeps(i >= 0 && i <= 91 && FAX_OWNS(c, FAX_LIMIT(color, i)))
			lessens(91 - i)
		)
		{
			only_proof(fax_apart(i);)
			put_code(c->runs[color], codes[color][i], i < 64 ? i : 64 * (i - 63));
		}
		for (int i = 0; i < 13; i++)
		LOOP(
			writes(i, whole(c))
			keeps(i >= 0 && i <= 13 && FAX_OWNS(c, FAX_LIMIT(color, 91 + i)))
			lessens(13 - i)
		)
		{
			only_proof(fax_apart(91 + i);)
			put_code(c->runs[color], long_codes[i], 1792 + 64 * i);
		}
		/* Both possible next bits after a one-dimensional escape. */
		c->runs[color][RAW_CODE << 1] = c->runs[color][RAW_CODE << 1 | 1] = 0;
	}
}

/* Proof: separate; z3 */
TiffFax *
tiff_fax_new(enum FaxKind kind, int w)
{
	TiffFax *const z = calloc(1, planned_constant(sizeof(TiffFax), PLAN_TIFF_FAX));
	if (!z)
		return NULL;
	z->kind = kind;
	z->w = w;
	/* One more place than pixels, and the width behind them */
	z->places = calloc(planned_each(FAX_PLACES(w), sizeof(int), PLAN_FAX_PLACES(w)));
	/* put_codes() leaves the zeros where there is no code. */
	z->codes = calloc(1, planned_constant(sizeof(FaxCodes), PLAN_FAX_CODES));
	if (!z->places || !z->codes) {
		free(z->places);
		free(z->codes);
		free(z);
		return NULL;
	}
	only_proof(__CPROVER_assert(whichever(any_place, 1 << FAX_BITS,
		!z->codes->runs[0][any_place] && !z->codes->runs[1][any_place]), "both tables start with no code");)
	put_codes(z->codes);
	only_proof(
		__CPROVER_assert(!FAX_MATCH(FAX_WATCH) || FAX_OBSERVE(z->codes) == FAX_WROTE(FAX_WATCH), "the fax table returns the length and the bits of each run");
		__CPROVER_assert(FAX_STEPS(z->codes), "the seven bits choose the right fax step");
	)
	return z;
}

void
tiff_fax_free(TiffFax *z)
{
	if (z) {
		free(z->places);
		free(z->codes);
	}
	free(z);
}

/* What can be read: this and the state */
#define FAX(z, in, size) (TIFF_FAX(z) && (size) <= 1 << 28 && object(in, size))
/* How many bits are left, for loops that read at least one each time */
#define LEFT_FROM(bit, size) ((bit) < 8 * (size) ? 8 * (size) - (bit) : 0)
#define LEFT(z, size) LEFT_FROM((z)->bit, size)

/* The next n bits, up to 17. There are zeros behind the end. */
static unsigned
peek(const TiffFax *z, const uint8_t *in, size_t size, int n)
PROMISE(
	needs(object(z, sizeof(TiffFax)) && size <= 1 << 28 && object(in, size) && n >= 1 && n <= 17)
	writes()
	gives(returned < 1u << n)
	gives(whichever(any_place, n, ((returned >> (n - 1 - any_place)) & 1) ==
		(z->bit + (uint64_t) any_place < 8 * (uint64_t) size ?
		(in[(z->bit + any_place) / 8] >> (7 - (z->bit + any_place) % 8) & 1) : 0)))
)
{
	const size_t at = z->bit / 8;
	uint32_t v;
	if (size >= 3 && at <= size - 3)
		v = in[at] << 16 | in[at + 1] << 8 | in[at + 2];
	else
		v = (at < size ? in[at] << 16 : 0) | (at + 1 < size ? in[at + 1] << 8 : 0);
	return v >> (24 - z->bit % 8 - n) & ((1u << n) - 1);
}

/* Go behind the next separator: at least eleven zeros and a one. */
static int
skip_separator(TiffFax *z, const uint8_t *in, size_t size)
PROMISE(
	needs(object(z, sizeof(TiffFax)) && size <= 1 << 28 && object(in, size))
	writes(z->bit)
)
{
	for (int zeros = 0; z->bit < 8 * size; z->bit++)
	LOOP(
		writes(zeros, z->bit)
		keeps(zeros >= 0 && zeros <= 11)
		lessens(LEFT(z, size))
	)
	{
		if (in[z->bit / 8] << z->bit % 8 & 128) {
			if (zeros >= 11) {
				z->bit++;
				return 1;
			}
			zeros = 0;
		}
		else if (zeros < 11)
			zeros++;
	}
	return 0;
}

void
tiff_fax_start(TiffFax *z, const uint8_t *in, size_t size)
{
	z->bit = 0;
	z->started = z->ended = z->here = 0;
	for (int i = 0; i < 4; i++)
		z->places[z->w + 5 + i] = z->w;
	/* Some files leave out the separators. */
	z->separated = (z->kind == FAX_GROUP3 || z->kind == FAX_GROUP3_2D) && skip_separator(z, in, size);
	z->bit = 0;
}

/* The color changes here. If it already did, there was nothing in between. */
static void
add_change(TiffFax *z, int at)
PROMISE(
	needs(TIFF_FAX(z) && at >= 0 && z->changes >= 0 && z->changes <= z->w + 1)
	writes(z->changes, whole(z->places))
	gives(FAX_STATE(z) && z->changes >= 0 && z->changes <= z->w + 1)
)
{
	int *const here = z->places + z->here * (z->w + 5);
	at = at < z->w ? at : z->w;
	if (z->changes && here[z->changes - 1] == at)
		z->changes--;
	/* There can't be more, since each one is behind the one before. */
	else if (z->changes <= z->w)
		here[z->changes++] = at;
}

/* Change i in the row above. The width follows the last one. Proof: choose */
INLINE int
change_above(const TiffFax *z, int i)
PROMISE(
	needs(TIFF_FAX(z) && i >= 0 && choose(any_place, (z->here ? 0 : z->w + 5) + (i < z->w + 5 ? i : 0)))
	writes()
	gives(returned >= 0 && returned <= z->w && (i < z->w + 5 || returned == z->w))
)
{
	return i < z->w + 5 ? z->places[(z->here ? 0 : z->w + 5) + i] : z->w;
}

/* The length of the next run, or -1 if there is something else */
static int
read_run(TiffFax *z, const uint8_t *in, size_t size, int color)
PROMISE(
	needs(object(z, sizeof(TiffFax)) && FAX_WIDTH(z) && object(z->codes, sizeof(FaxCodes)) && size <= 1 << 28 && object(in, size) && (color == 0 || color == 1))
	writes(z->bit)
	gives(returned >= -1 && returned <= z->w)
	gives(LEFT(z, size) <= LEFT_FROM(before(z->bit), size))
	gives(returned < 0 || LEFT(z, size) < LEFT_FROM(before(z->bit), size))
)
{
	for (int run = 0;;)
	LOOP(
		writes(run, z->bit)
		keeps(run >= 0 && run <= z->w && LEFT(z, size) <= LEFT_FROM(entered(z->bit), size))
		lessens(LEFT(z, size))
	)
	{
		const unsigned entry = z->codes->runs[color][peek(z, in, size, FAX_BITS)], length = entry >> 4;
		if (!(entry & 15) || !LEFT(z, size))
			return -1;
		z->bit += entry & 15;
		run += length;
		if (run > z->w)
			run = z->w;
		if (length < 64)
			return run;
	}
}

/* Optional uncompressed mode (TIFF 6.0 section 11). A one after five zeros is
 * padding. Six zeros and a one end the sequence, followed by the next run's color.
 * Proof: separate */
static int
uncompressed(TiffFax *z, const uint8_t *in, size_t size, int at, int bits)
PROMISE(
	needs(FAX(z, in, size) && at >= 0 && at < z->w && z->changes >= 0 && z->changes <= z->w + 1)
	needs(bits == RAW_RUN || bits == RAW_STEP)
	writes(z->bit, z->changes, whole(z->places))
	gives(FAX_STATE(z) && z->changes >= 0 && z->changes <= z->w + 1 && returned >= -1 && returned <= z->w)
	gives(returned < 0 || LEFT(z, size) < LEFT_FROM(before(z->bit), size))
)
{
	if (LEFT(z, size) < (unsigned) bits || peek(z, in, size, bits) != RAW_CODE)
		return -1;
	z->bit += bits;
	for (;;)
	LOOP(
		writes(at, z->bit, z->changes, whole(z->places))
		keeps(at >= 0 && at <= z->w && LEFT(z, size) <= LEFT_FROM(entered(z->bit), size))
		keeps(FAX_STATE(z) && z->changes >= 0 && z->changes <= z->w + 1)
		lessens(LEFT(z, size))
	)
	{
		/* At most four white pixels before the eight-bit exit. */
		const unsigned word = peek(z, in, size, 12);
		const int zeros = __builtin_clz(word << (32 - 12) | 1), end = zeros >= 6;
		const int white = end ? zeros - 6 : zeros, used = zeros + 1 + end;
		if (used > 12 || LEFT(z, size) < (unsigned) used || white > z->w - at)
			return -1;
		z->bit += used;
		if (white && (z->changes & 1))
			add_change(z, at);
		at += white;
		if (end) {
			if (at < z->w && ((word >> (12 - used) ^ z->changes) & 1))
				add_change(z, at);
			return at;
		}
		if (zeros < 5) {
			if (at == z->w)
				return -1;
			if (!(z->changes & 1))
				add_change(z, at);
			at++;
		}
	}
}

/* Each row returns how far it got, or -1 - that if there was something else than a code. */

static int
row_of_runs(TiffFax *z, const uint8_t *in, size_t size)
PROMISE(
	needs(FAX(z, in, size) && z->changes == 0)
	writes(z->bit, z->changes, whole(z->places))
	gives(FAX_STATE(z) && z->changes >= 0 && z->changes <= z->w + 1 && returned >= -1 - z->w)
)
{
	int at = 0;
	while (at < z->w)
	LOOP(
		writes(at, z->bit, z->changes, whole(z->places))
		keeps(at >= 0 && at <= 2 * z->w && FAX_STATE(z) && z->changes >= 0 && z->changes <= z->w + 1)
		lessens(LEFT(z, size))
	)
	{
		const int run = read_run(z, in, size, z->changes & 1);
		if (run >= 0)
			add_change(z, at += run);
		else {
			const int end = uncompressed(z, in, size, at, RAW_RUN);
			if (end < 0)
				return -1 - at;
			at = end;
		}
	}
	return at;
}

/* A run of this color and one of the other color. Returns their end, or -1. */
static int
two_runs(TiffFax *z, const uint8_t *in, size_t size, int from)
PROMISE(
	needs(FAX(z, in, size) && from >= 0 && from <= z->w && z->changes >= 0 && z->changes <= z->w + 1)
	writes(z->bit, z->changes, whole(z->places))
	gives(FAX_STATE(z) && z->changes >= 0 && z->changes <= z->w + 1 && returned >= -1 && returned <= 3 * z->w)
	gives(LEFT(z, size) <= LEFT_FROM(before(z->bit), size))
)
{
	const int color = z->changes & 1;
	const int first = read_run(z, in, size, color), second = first < 0 ? -1 : read_run(z, in, size, !color);
	if (second < 0)
		return -1;
	add_change(z, from + first);
	add_change(z, from + first + second);
	return from + first + second;
}

/* From change i above to the next one behind this pixel, if there is one */
static int
change_behind(const TiffFax *z, int i, int at)
PROMISE(
	needs(TIFF_FAX(z) && i >= 0 && i <= z->w + 7 && (at >= z->w || i <= z->w + 6))
	writes()
	gives(returned >= 0 && returned <= z->w + 7 && (at >= z->w || returned <= z->w + 6))
)
{
	const int w = z->w;
	for (int place; (place = change_above(z, i)) <= at && place < w;)
	LOOP(writes(i, place) keeps(i >= 0 && i <= w + 7 && (at >= w || i <= w + 6)) lessens(w + 8 - i))
		i += 2;
	return i;
}

/* Take a step from the last pixel that is known. next: the next change above with the other
 * color. Returns how far the step goes, or -1. */
static int
take_step(TiffFax *z, const uint8_t *in, size_t size, int from, int *next)
PROMISE(
	needs(FAX(z, in, size) && from >= 0 && from < z->w && z->changes >= 0 && z->changes <= z->w + 1)
	needs(object(next, sizeof(*next)) && *next >= 0 && *next <= z->w + 6)
	writes(*next, z->bit, z->changes, whole(z->places))
	gives(FAX_STATE(z) && z->changes >= 0 && z->changes <= z->w + 1)
	gives(returned >= -1 && *next >= 0 && (returned < 0 || returned >= z->w || *next <= z->w + 6))
	gives(returned < 0 || LEFT(z, size) < LEFT_FROM(before(z->bit), size))
)
{
	const unsigned entry = z->codes->steps[peek(z, in, size, FAX_STEP_BITS)], step = entry >> 4;
	if (!LEFT(z, size))
		return -1;
	if (!(entry & 15)) {
		const int at = uncompressed(z, in, size, from, RAW_STEP);
		if (at < 0)
			return -1;
		/* Find the next change to the opposite color in the reference row. */
		if ((*next ^ z->changes) & 1)
			*next += *next ? -1 : 1;
		*next = change_behind(z, *next, at);
		return at;
	}
	z->bit += entry & 15;
	if (step == PASS) {
		*next += 2;
		return change_above(z, *next - 1);
	}
	int at;
	if (step == RUNS) {
		if ((at = two_runs(z, in, size, from)) < 0)
			return -1;
	}
	else {
		at = change_above(z, *next) + (int) step - 3;
		if (at < from)
			return -1;
		add_change(z, at);
		*next += step < 3 && *next ? -1 : 1;
	}
	*next = change_behind(z, *next, at);
	return at;
}

static int
row_of_steps(TiffFax *z, const uint8_t *in, size_t size)
PROMISE(
	needs(FAX(z, in, size) && z->changes == 0)
	writes(z->bit, z->changes, whole(z->places))
	gives(FAX_STATE(z) && z->changes >= 0 && z->changes <= z->w + 1 && returned >= -1 - z->w)
)
{
	int from = 0, next = 0;
	while (from < z->w)
	LOOP(
		writes(from, next, z->bit, z->changes, whole(z->places))
		keeps(from >= 0 && next >= 0 && (from >= z->w || next <= z->w + 6))
		keeps(FAX_STATE(z) && z->changes >= 0 && z->changes <= z->w + 1)
		lessens(LEFT(z, size))
	)
	{
		const int at = take_step(z, in, size, from, &next);
		if (at < 0)
			return -1 - from;
		from = at;
	}
	return from;
}

static void
paint_black(uint8_t *out, int from, int to)
{
	const int first = from >> 3, last = to >> 3;
	const int start = 255 >> (from & 7), end = 0xff00 >> (to & 7) & 255;
	if (first == last) {
		out[first] |= start & end;
		return;
	}
	out[first] |= start;
	memset(out + first + 1, 255, last - first - 1);
	if (end)
		out[last] |= end;
}

/* Paint run i of the next row. Proof: choose */
static void
paint_run(const TiffFax *z, int i, uint8_t *out)
PROMISE(
	needs(TIFF_FAX(z) && i >= 0 && i <= z->w + 1 && choose(any_place, z->here * (z->w + 5) + i + 1) && object(out, (z->w + 7) / 8))
	writes(whole(out))
)
{
	const int *const here = z->places + z->here * (z->w + 5);
	const int from = here[i], to = here[i + 1];
	if (from >= 0 && from < to)
		paint_black(out, from, to);
}

int
tiff_fax_row(TiffFax *z, const uint8_t *in, size_t size, uint8_t *out)
{
	const int w = z->w;
	memset(out, 0, (w + 7) / 8);
	if (z->ended)
		return 1;
	if (z->separated ? !skip_separator(z, in, size) : z->bit >= 8 * size && z->kind != FAX_GROUP4)
		return 0;
	/* A bit says whether the row has only one dimension. */
	int steps = z->kind == FAX_GROUP4;
	if (z->kind == FAX_GROUP3_2D) {
		steps = !peek(z, in, size, 1);
		z->bit++;
	}
	z->changes = 0;
	const int reached = steps ? row_of_steps(z, in, size) : row_of_runs(z, in, size);
	if (reached < 0) {
		/* Data of group 4 ends with two separators. Other programs accept if they are
		 * missing, or if rows are missing. In group 3, the next separator helps. */
		if (z->kind == FAX_GROUP4 && z->started && !peek(z, in, size, 11))
			z->ended = 1;
		else if (!z->separated)
			return 0;
		/* The rest is white. */
		if (z->changes & 1)
			add_change(z, -1 - reached);
	}
	if (z->kind == FAX_BYTES)
		z->bit = (z->bit + 7) & ~(size_t) 7;
	else if (z->kind == FAX_WORDS)
		z->bit = (z->bit + 15) & ~(size_t) 15;
	int *const here = z->places + z->here * (w + 5);
	for (int i = 0; i < 4; i++)
	LOOP(writes(i, whole(here)) keeps(i >= 0 && i <= 4 && FAX_STATE(z)) lessens(4 - i))
		here[z->changes + i] = w;
	for (int i = 0; i < z->changes; i += 2)
	LOOP(writes(i, whole(out)) keeps(i >= 0 && i <= z->changes + 1) lessens(z->changes + 1 - i))
		paint_run(z, i, out);
	z->here ^= 1;
	z->started = 1;
	return 1;
}
