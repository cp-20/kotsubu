#include "tiff-fax.h"
#include <stdlib.h>
#include <string.h>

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

/* The steps in two dimensions. Those up to 6 change the color near the place where it changes above, from 3 pixels to the left
 * to 3 to the right. */
enum { RUNS = 7, PASS };

static unsigned
two_dimensional(unsigned bits)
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

/* All numbers that begin with this code */
static void
add_code(uint16_t *runs, unsigned code, int run)
{
	int bits = 0;
	while (code >> bits > 1)
		bits++;
	const int more = FAX_BITS - bits;
	const unsigned first = (code - (1u << bits)) << more;
	for (int i = 0; i < 1 << more; i++)
		runs[first + i] = run << 4 | bits;
}

TiffFax *
tiff_fax_new(enum FaxKind kind, int w)
{
	TiffFax *const z = calloc(1, sizeof(TiffFax));
	if (!z)
		return NULL;
	z->kind = kind;
	z->w = w;
	/* One more place than pixels, and the width behind them */
	z->above = malloc((w + 5) * sizeof(int));
	z->here = malloc((w + 5) * sizeof(int));
	if (!z->above || !z->here) {
		tiff_fax_free(z);
		return NULL;
	}
	for (unsigned i = 0; i < 1 << FAX_STEP_BITS; i++)
		z->steps[i] = two_dimensional(i);
	for (int color = 0; color < 2; color++) {
		for (int i = 0; i < 64 + 27; i++)
			add_code(z->runs[color], codes[color][i], i < 64 ? i : 64 * (i - 63));
		for (int i = 0; i < 13; i++)
			add_code(z->runs[color], long_codes[i], 1792 + 64 * i);
	}
	return z;
}

void
tiff_fax_free(TiffFax *z)
{
	if (z) {
		free(z->above);
		free(z->here);
	}
	free(z);
}

/* The next n bits, up to 17. There are zeros behind the end. */
static unsigned
peek(const TiffFax *z, int n)
{
	const size_t at = z->bit / 8;
	uint32_t v;
	if (at + 3 <= z->size)
		v = z->in[at] << 16 | z->in[at + 1] << 8 | z->in[at + 2];
	else
		v = (at < z->size ? z->in[at] << 16 : 0) | (at + 1 < z->size ? z->in[at + 1] << 8 : 0);
	return v >> (24 - z->bit % 8 - n) & ((1u << n) - 1);
}

/* Go behind the next separator: at least eleven zeros and a one. */
static int
skip_separator(TiffFax *z)
{
	for (int zeros = 0; z->bit < 8 * z->size; z->bit++) {
		if (z->in[z->bit / 8] << z->bit % 8 & 128) {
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
	z->in = in;
	z->size = size;
	z->bit = 0;
	z->row = z->ended = 0;
	for (int i = 0; i < 4; i++)
		z->above[i] = z->w;
	/* Some files leave out the separators. */
	z->separated = (z->kind == FAX_GROUP3 || z->kind == FAX_GROUP3_2D) && skip_separator(z);
	z->bit = 0;
}

/* The color changes here. If it already did, there was nothing in between. */
static void
add_change(TiffFax *z, int at)
{
	at = at < z->w ? at : z->w;
	if (z->changes && z->here[z->changes - 1] == at)
		z->changes--;
	else
		z->here[z->changes++] = at;
}

/* The length of the next run, or -1 if there is something else */
static int
read_run(TiffFax *z, int color)
{
	for (int run = 0;;) {
		const unsigned entry = z->runs[color][peek(z, FAX_BITS)], length = entry >> 4;
		if (!entry)
			return -1;
		z->bit += entry & 15;
		run += length;
		if (length < 64)
			return run < z->w ? run : z->w;
		if (run > z->w)
			run = z->w;
	}
}

/* Each row returns how far it got, or -1 - that if there was something else than a code. */

static int
read_runs(TiffFax *z)
{
	int at = 0;
	for (int color = 0; at < z->w; color ^= 1) {
		const int run = read_run(z, color);
		if (run < 0)
			return -1 - at;
		add_change(z, at += run);
	}
	return at;
}

static int
read_steps(TiffFax *z)
{
	const int w = z->w;
	const int *const above = z->above;
	/* The last pixel that is known, and the next change above with the other color */
	int at = -1, next = 0;
	while (at < w) {
		const int from = at < 0 ? 0 : at, color = z->changes & 1;
		const unsigned entry = z->steps[peek(z, FAX_STEP_BITS)], step = entry >> 4;
		if (!entry)
			return -1 - from;
		z->bit += entry & 15;
		if (step == PASS) {
			at = above[next + 1];
			next += 2;
			continue;
		}
		if (step == RUNS) {
			const int first = read_run(z, color);
			const int second = first < 0 ? -1 : read_run(z, !color);
			if (second < 0)
				return -1 - from;
			add_change(z, from + first);
			at = from + first + second;
			add_change(z, at);
		}
		else {
			at = above[next] + (int) step - 3;
			if (at < from)
				return -1 - from;
			add_change(z, at);
			next += step < 3 && next ? -1 : 1;
		}
		while (above[next] <= at && above[next] < w)
			next += 2;
	}
	return at;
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

int
tiff_fax_row(TiffFax *z, uint8_t *out)
{
	const int w = z->w;
	memset(out, 0, (w + 7) / 8);
	if (z->ended)
		return 1;
	if (z->separated ? !skip_separator(z) : z->bit >= 8 * z->size && z->kind != FAX_GROUP4)
		return 0;
	/* A bit says whether the row has only one dimension. */
	int steps = z->kind == FAX_GROUP4;
	if (z->kind == FAX_GROUP3_2D) {
		steps = !peek(z, 1);
		z->bit++;
	}
	z->changes = 0;
	const int reached = steps ? read_steps(z) : read_runs(z);
	if (reached < 0) {
		/* Data of group 4 ends with two separators. Other programs accept if they are
		 * missing, or if rows are missing. In group 3, the next separator helps. */
		if (z->kind == FAX_GROUP4 && z->row && !peek(z, 11))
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
	for (int i = 0; i < 4; i++)
		z->here[z->changes + i] = w;
	for (int i = 0; i < z->changes; i += 2)
		if (z->here[i] < z->here[i + 1])
			paint_black(out, z->here[i], z->here[i + 1]);
	int *const swap = z->above;
	z->above = z->here;
	z->here = swap;
	z->row++;
	return 1;
}
