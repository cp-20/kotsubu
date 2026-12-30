/* Which color profiles say the same as sRGB */
#ifdef CBMC
/* Only this file can see the table that profile_is_srgb fills. */
static double srgb[256];
#define SRGB_TABLE srgb
#endif
#include "profile.h"
#include "bytes.h"
#include <math.h>

#define TAG(a, b, c, d) ((uint32_t) (a) << 24 | (b) << 16 | (c) << 8 | (d))

/* The parts of a profile that make its colors, in the order of `tags` */
enum { RED, GREEN, BLUE, RED_CURVE, GREEN_CURVE, BLUE_CURVE, PARTS };

/* All other tags that a profile of sRGB may have. None of them changes colors: they are texts, or facts about the device and its white.
 * Another tag can have tables of colors or something new, so then the profile stays. */
static const uint32_t tags[] = {
	TAG('r', 'X', 'Y', 'Z'), TAG('g', 'X', 'Y', 'Z'), TAG('b', 'X', 'Y', 'Z'), TAG('r', 'T', 'R', 'C'), TAG('g', 'T', 'R', 'C'), TAG('b', 'T', 'R', 'C'),
	TAG('d', 'e', 's', 'c'), TAG('c', 'p', 'r', 't'), TAG('w', 't', 'p', 't'), TAG('b', 'k', 'p', 't'), TAG('c', 'h', 'a', 'd'), TAG('c', 'h', 'r', 'm'),
	TAG('d', 'm', 'n', 'd'), TAG('d', 'm', 'd', 'd'), TAG('v', 'u', 'e', 'd'), TAG('v', 'i', 'e', 'w'), TAG('l', 'u', 'm', 'i'), TAG('m', 'e', 'a', 's'),
	TAG('t', 'e', 'c', 'h'), TAG('d', 's', 'c', 'm'), TAG('m', 'e', 't', 'a'),
};
enum { TAGS = sizeof(tags) / sizeof(*tags) };

/* Red, green and blue of sRGB as X, Y and Z for the white D50, in 65536ths, as in the profile of IEC 61966-2.1 */
static const int primaries[3][3] = { { 28578, 14581, 912 }, { 25241, 46981, 6362 }, { 9376, 3972, 46799 } };
#ifdef CBMC
#include "proofs/memory/profile-tags.h"
#endif

/* The amounts of red, green and blue in X, Y and Z */
static const double amounts[3][3] = {
	{ 3.13411215332385, -1.61739245955187, -0.49063340456472 },
	{ -0.978787296139183, 1.91627958642662, 0.033454714231382 },
	{ 0.0719830443856949, -0.228985850247545, 1.4053851315845 },
};

/* The light of all samples in sRGB. The first profile fills it, because that takes longer than all the rest. */
static double srgb[256];

/* A curve of the profile: n numbers with 16 bits, or a formula with seven parameters */
typedef struct {
	const uint8_t *table;
	uint32_t n;
	double p[7];
} Curve;

/* Is it a curve that can be the one of sRGB? A power without a straight part near black isn't. */
static int
read_curve(Curve *c, const uint8_t *p, uint32_t size)
PROMISE(
	needs(object(c, sizeof(Curve)) && size <= MOST_PROFILE && object(p, size))
	writes(whole(c))
	gives(!returned || (size >= 12 && (PROFILE_NUMBER(p, 0) == 0x63757276 ?
		points(c->table, p + 12) && c->n == PROFILE_NUMBER(p, 8) && c->n >= 2 && c->n <= (size - 12) / 2 :
		missing(c->table) && PROFILE_NUMBER(p, 0) == 0x70617261 && size >= 32)))
)
{
	if (size < 12)
		return 0;
	const uint32_t type = big32(p);
	*c = (Curve) { 0 };
	if (type == TAG('c', 'u', 'r', 'v')) {
		c->table = p + 12;
		c->n = big32(p + 8);
		return c->n > 1 && c->n <= (size - 12) / 2;
	}
	const unsigned form = big16(p + 8), count = form == 3 ? 5 : 7;
	if (type != TAG('p', 'a', 'r', 'a') || (form != 3 && form != 4) || size < 12 + 4 * count)
		return 0;
	for (unsigned i = 0; i < count; i++)
	COUNTS(i, count, bytes(c->p, sizeof(c->p)))
		c->p[i] = (int32_t) big32(p + 12 + 4 * i) / 65536.0;
	return 1;
}

/* The light of a sample, from 0 to 1 */
static double
light(const Curve *c, unsigned v)
PROMISE(
	needs(object(c, sizeof(Curve)) && v <= 255)
	needs(c->table ? (c->n >= 2 && c->n <= (MOST_PROFILE - 12) / 2 && object(c->table, 2 * c->n)) : missing(c->table))
	writes()
)
{
	if (c->table) {
		const uint32_t place = v * (c->n - 1), i = place / 255, part = place % 255;
		only_proof(__CPROVER_assert(i < c->n && (!part || i + 1 < c->n), "both ends of the interval are in the curve table");)
		const unsigned a = big16(c->table + 2 * i), b = part ? big16(c->table + 2 * i + 2) : a;
		return (a * (255 - part) + b * part) / (255 * 65535.0);
	}
	const double x = v / 255.0, *const p = c->p;
	const double y = x >= p[4] ? pow(p[1] * x + p[2], p[0]) + p[5] : p[3] * x + p[6];
	return y < 0 ? 0 : y > 1 ? 1 : y;
}

/* The entries of the directory can be in any order. Each part that has been seen is still inside the profile. */
#define PART_IN_PROFILE(k) (!(seen >> (k) & 1) || (sizes[k] <= n && together(parts[k], p) && moved(parts[k], p) >= 0 && moved(parts[k], p) <= n - sizes[k]))

/* This is about all colors, but doesn't look at them one by one: what the other two channels add to a channel is between `least` and `most`.
 * The comparison at the end is false for something that isn't a number, so then the profile stays.
 * Take the three channels separately, each with the local curve whose address goes to read_curve.
 * Proof: unwind profile_is_srgb.9:4 */
int
profile_is_srgb(const uint8_t *p, size_t n)
{
	/* Version 2 or 4, colors as X, Y and Z, and the kind of a screen, a camera or a color space */
	const uint32_t kind = big32(p + 12), count = big32(p + 128);
	if ((p[8] != 2 && p[8] != 4) || big32(p + 20) != TAG('X', 'Y', 'Z', ' ') ||
		(kind != TAG('m', 'n', 't', 'r') && kind != TAG('s', 'c', 'n', 'r') && kind != TAG('s', 'p', 'a', 'c')))
		return 0;
	const uint8_t *parts[PARTS];
	uint32_t sizes[PARTS], seen = 0;
	for (uint32_t i = 0; i < count; i++)
	LOOP(
		writes(i, seen, parts, sizes)
		keeps(i <= count && i == __builtin_popcount(seen) && seen < (1u << TAGS))
		keeps(PART_IN_PROFILE(RED) && PART_IN_PROFILE(GREEN) && PART_IN_PROFILE(BLUE))
		keeps(PART_IN_PROFILE(RED_CURVE) && PART_IN_PROFILE(GREEN_CURVE) && PART_IN_PROFILE(BLUE_CURVE))
		lessens(count - i)
	)
	{
		const uint8_t *const tag = p + 132 + 12 * i;
		const uint32_t name = big32(tag), at = big32(tag + 4), size = big32(tag + 8);
		unsigned k = 0;
		while (k < TAGS && tags[k] != name)
		COUNTS(k, TAGS)
			k++;
		if (k == TAGS || seen >> k & 1 || at > n || size > n - at)
			return 0;
		seen |= 1u << k;
		if (k < PARTS) {
			parts[k] = p + at;
			sizes[k] = size;
		}
	}
	if (~seen & ((1u << PARTS) - 1))
		return 0;
	/* The loop has found all six parts inside the same profile. */
	only_proof(
		remember(parts[RED], p); remember(parts[GREEN], p); remember(parts[BLUE], p);
		remember(parts[RED_CURVE], p); remember(parts[GREEN_CURVE], p); remember(parts[BLUE_CURVE], p);
	)

	/* How much light of each channel each of them has more than with sRGB */
	double more[3][3] = { { 0 } };
	for (int from = RED; from <= BLUE; from++)
	COUNTS(from, 3, more)
	{
		if (sizes[from] < 20 || big32(parts[from]) != TAG('X', 'Y', 'Z', ' '))
			return 0;
		for (int i = 0; i < 3; i++)
		COUNTS(i, 3, more)
		{
			const double change = ((int32_t) big32(parts[from] + 8 + 4 * i) - (double) primaries[from][i]) / 65536;
			for (int to = 0; to < 3; to++)
			COUNTS(to, 3, more)
				more[to][from] += amounts[to][i] * change;
		}
	}
	/* For colors without light, the first step decides. So most profiles are done here. */
	double least[3], most[3], had[256];
	for (int to = 0; to < 3; to++)
	COUNTS(to, 3, least, most)
	{
		const double a = more[to][(to + 1) % 3], b = more[to][(to + 2) % 3];
		least[to] = fmin(a, 0) + fmin(b, 0);
		most[to] = fmax(a, 0) + fmax(b, 0);
		if (!(most[to] <= 1 / (255 * 12.92)))
			return 0;
	}
	if (!srgb[255])
		for (int v = 1; v < 256; v++)
		COUNTS(v, 256, srgb)
			srgb[v] = v <= 10 ? v / (255 * 12.92) : pow((v / 255.0 + 0.055) / 1.055, 2.4);
	for (int to = 0; to < 3; to++)
	{
		const int part = RED_CURVE + to;
		if (!to || parts[part] != parts[part - 1] || sizes[part] != sizes[part - 1]) {
			Curve curve;
			if (!read_curve(&curve, parts[part], sizes[part]))
				return 0;
			for (int v = 0; v < 256; v++)
			COUNTS(v, 256, had)
				had[v] = light(&curve, v);
		}
		for (int v = 0; v < 256; v++)
		COUNTS(v, 256)
		{
			const double y = had[v] * (1 + more[to][to]);
			/* One step of 255 to both sides, and there is nothing below black and above white. */
			if (!((!v || y + least[to] >= srgb[v - 1]) && (v == 255 || y + most[to] <= srgb[v + 1])))
				return 0;
		}
	}
	return 1;
}
