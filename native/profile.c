/* Which color profiles say the same as sRGB */
#ifdef CBMC
/* Only this file can see the table that profile_is_srgb fills. */
static double srgb[256];
#define SRGB_TABLE srgb
#endif
#include "profile.h"
#include "bytes.h"
#include <math.h>
#include <string.h>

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
	/* A note of 308 bytes in sRGB v1.31 (Canon). Nothing says what it means, but most of it is empty, and it's too short for a table of colors. */
	TAG('u', 'c', 'm', 'I'),
	/* macOS writes these about a screen. They are for its hardware, such as the table of the graphics card, and not for pictures. */
	TAG('v', 'c', 'g', 't'), TAG('v', 'c', 'g', 'p'), TAG('n', 'd', 'i', 'n'), TAG('m', 'm', 'o', 'd'),
	TAG('a', 'a', 'r', 'g'), TAG('a', 'a', 'g', 'g'), TAG('a', 'a', 'b', 'g'), TAG('f', 'l', 'u', 'x'),
};
/* Those of sRGB, and with those of a screen */
enum { TAGS = 22, ALL_TAGS = sizeof(tags) / sizeof(*tags) };

typedef struct {
	const char *name;
	/* Red, green and blue as X, Y and Z for the white D50, in 65536ths */
	int primaries[3][3];
	/* Their amounts in X, Y and Z */
	double amounts[3][3];
} Space;

static const Space
/* As in the profile of IEC 61966-2.1 */
space_srgb = { "sRGB", { { 28578, 14581, 912 }, { 25241, 46981, 6362 }, { 9376, 3972, 46799 } }, {
	{ 3.13411215332385, -1.61739245955187, -0.49063340456472 },
	{ -0.978787296139183, 1.91627958642662, 0.033454714231382 },
	{ 0.0719830443856949, -0.228985850247545, 1.4053851315845 },
} },
/* As Apple writes them, which is what the chromaticities in H.273 give with the method of Bradford for the white */
space_p3 = { "P3", { { 33759, 15807, -69 }, { 19135, 45367, 2745 }, { 10296, 4363, 51385 } }, {
	{ 2.403984004890146, -0.9899068991718847, -0.39764150605308934 },
	{ -0.8422229263070576, 1.7988437375484263, 0.016035407924400634 },
	{ 0.04820585191968941, -0.09740675376971808, 1.2740049355664365 },
} },
space_2020 = { "BT.2020", { { 44137, 18287, -127 }, { 10858, 44260, 1965 }, { 8195, 2989, 52223 } }, {
	{ 1.6472324325718932, -0.39361248790599634, -0.2359668124376563 },
	{ -0.6826173272536488, 1.6476123701576053, 0.012810348866968356 },
	{ 0.029681482923754315, -0.06294925974708934, 1.2538857727142747 },
} };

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

/* The parts that make its colors, if nothing else in the profile does. `known` says how many of the tags it may have. */
static __attribute__((noinline)) int
find_parts(const uint8_t *p, size_t n, unsigned known, const uint8_t *parts[PARTS], uint32_t sizes[PARTS])
{
	/* Version 2 or 4, colors as X, Y and Z, and the kind of a screen, a camera or a color space */
	const uint32_t kind = big32(p + 12), count = big32(p + 128);
	if ((p[8] != 2 && p[8] != 4) || big32(p + 20) != TAG('X', 'Y', 'Z', ' ') ||
		(kind != TAG('m', 'n', 't', 'r') && kind != TAG('s', 'c', 'n', 'r') && kind != TAG('s', 'p', 'a', 'c')))
		return 0;
	uint32_t seen = 0;
	for (uint32_t i = 0; i < count; i++)
	LOOP(
		writes(i, seen, bytes(parts, PARTS * sizeof(*parts)), bytes(sizes, PARTS * sizeof(*sizes)))
		keeps(i <= count && i == __builtin_popcount(seen) && seen < (1u << known))
		keeps(PART_IN_PROFILE(RED) && PART_IN_PROFILE(GREEN) && PART_IN_PROFILE(BLUE))
		keeps(PART_IN_PROFILE(RED_CURVE) && PART_IN_PROFILE(GREEN_CURVE) && PART_IN_PROFILE(BLUE_CURVE))
		lessens(count - i)
	)
	{
		const uint8_t *const tag = p + 132 + 12 * i;
		const uint32_t name = big32(tag), at = big32(tag + 4), size = big32(tag + 8);
		unsigned k = 0;
		while (k < known && tags[k] != name)
		COUNTS(k, known)
			k++;
		if (k == known || seen >> k & 1 || at > n || size > n - at)
			return 0;
		seen |= 1u << k;
		if (k < PARTS) {
			parts[k] = p + at;
			sizes[k] = size;
		}
	}
	if (~seen & ((1u << PARTS) - 1))
		return 0;
	for (int i = RED; i <= BLUE; i++)
	COUNTS(i, 3)
		if (sizes[i] < 20 || big32(parts[i]) != TAG('X', 'Y', 'Z', ' '))
			return 0;
	return 1;
}

/* The light of all samples with a curve of the profile, unless it's the same curve as the last one */
static __attribute__((noinline)) int
read_lights(double had[256], const uint8_t *const parts[PARTS], const uint32_t sizes[PARTS], int channel)
{
	const int part = RED_CURVE + channel;
	if (channel && parts[part] == parts[part - 1] && sizes[part] == sizes[part - 1])
		return 1;
	Curve curve;
	if (!read_curve(&curve, parts[part], sizes[part]))
		return 0;
	for (int v = 0; v < 256; v++)
	COUNTS(v, 256, whole(had))
		had[v] = light(&curve, v);
	return 1;
}

static __attribute__((noinline)) void
fill_srgb(void)
{
	if (!srgb[255])
		for (int v = 1; v < 256; v++)
		COUNTS(v, 256, srgb)
			srgb[v] = v <= 10 ? v / (255 * 12.92) : pow((v / 255.0 + 0.055) / 1.055, 2.4);
}

/* Does the profile say the same as this space, with the curve of sRGB? This is about all colors, but doesn't look at them one by one: what the other
 * two channels add to a channel is between `least` and `most`. The comparison at the end is false for something that isn't a number, so then the
 * profile stays. Take the three channels separately, each with the local curve whose address goes to read_curve.
 * Proof: unwind has_colors_of.9:4 */
static __attribute__((noinline)) int
has_colors_of(const Space *space, const uint8_t *p, size_t n, unsigned known)
{
	const uint8_t *parts[PARTS];
	uint32_t sizes[PARTS];
	if (!find_parts(p, n, known, parts, sizes))
		return 0;
	/* The loop has found all six parts inside the same profile. */
	only_proof(
		remember(parts[RED], p); remember(parts[GREEN], p); remember(parts[BLUE], p);
		remember(parts[RED_CURVE], p); remember(parts[GREEN_CURVE], p); remember(parts[BLUE_CURVE], p);
	)

	/* How much light of each channel each of them has more than in the space */
	double more[3][3] = { { 0 } };
	for (int from = RED; from <= BLUE; from++)
	COUNTS(from, 3, more)
	{
		for (int i = 0; i < 3; i++)
		COUNTS(i, 3, more)
		{
			const double change = ((int32_t) big32(parts[from] + 8 + 4 * i) - (double) space->primaries[from][i]) / 65536;
			for (int to = 0; to < 3; to++)
			COUNTS(to, 3, more)
				more[to][from] += space->amounts[to][i] * change;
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
	fill_srgb();
	for (int to = 0; to < 3; to++)
	{
		if (!read_lights(had, parts, sizes, to))
			return 0;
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

int
profile_is_srgb(const uint8_t *p, size_t n)
{
	return has_colors_of(&space_srgb, p, n, TAGS);
}

int
profile_primaries(const uint8_t *p, size_t n)
{
	return has_colors_of(&space_p3, p, n, ALL_TAGS) ? DISPLAY_P3 : has_colors_of(&space_2020, p, n, ALL_TAGS) ? BT2020 : 0;
}

static __attribute__((noinline)) uint8_t *
put_words(uint8_t *to, const uint32_t *words, int count)
{
	for (int i = 0; i < count; i++, to += 4)
		put_big32(to, words[i]);
	return to;
}

/* What write_short() needs: at most 32 bytes for the curve of all channels, or none for the one of sRGB */
enum { MOST_CURVE = 32 };

/* Version 4 (ICC.1:2010): a header, the tags that every profile of a screen has to have, and what they say. The name is also the text about
 * the rights, which has to be there. */
static size_t
write_short(uint8_t *to, const char *name, const int primaries[3][3], const uint8_t *own_curve, uint32_t own_size)
{
	enum { FIRST = 132 + 9 * 12, POINT = 20, CURVE = FIRST + 4 * POINT };
	const uint32_t curve_size = own_curve ? own_size : MOST_CURVE, name_at = CURVE + ((curve_size + 3) & ~3u);
	const uint32_t letters = strlen(name), name_size = 28 + 2 * letters, size = (name_at + name_size + 3) & ~3u;
	/* The white D50 */
	static const uint32_t white[] = { TAG('X', 'Y', 'Z', ' '), 0, 0xf6d6, 0x10000, 0xd32d };
	/* The one of sRGB: ((x + 0.055) / 1.055) ^ 2.4, and x / 12.92 up to 0.04045 */
	static const uint32_t curve[] = { TAG('p', 'a', 'r', 'a'), 0, 3 << 16, 0x26666, 0xf2a7, 0xd59, 0x13d0, 0xa5b };
	const uint32_t head[] = {
		size, 0, 0x04200000, TAG('m', 'n', 't', 'r'), TAG('R', 'G', 'B', ' '), TAG('X', 'Y', 'Z', ' '),
		/* The first day of 2026 */
		2026 << 16 | 1, 1 << 16, 0, TAG('a', 'c', 's', 'p'),
	};
	const uint32_t list[] = {
		9,
		tags[RED], FIRST, POINT, tags[GREEN], FIRST + POINT, POINT, tags[BLUE], FIRST + 2 * POINT, POINT,
		TAG('w', 't', 'p', 't'), FIRST + 3 * POINT, POINT,
		tags[RED_CURVE], CURVE, curve_size, tags[GREEN_CURVE], CURVE, curve_size, tags[BLUE_CURVE], CURVE, curve_size,
		TAG('d', 'e', 's', 'c'), name_at, name_size, TAG('c', 'p', 'r', 't'), name_at, name_size,
	};
	const uint32_t text[] = { TAG('m', 'l', 'u', 'c'), 0, 1, 12, TAG('e', 'n', 'U', 'S'), 2 * letters, 28 };
	memset(to, 0, size);
	put_words(to, head, sizeof(head) / 4);
	put_words(to + 68, white + 2, 3);
	uint8_t *at = put_words(to + 128, list, sizeof(list) / 4);
	for (int i = 0; i < 3; i++) {
		at = put_words(at, white, 2);
		at = put_words(at, (const uint32_t *) primaries[i], 3);
	}
	at = put_words(at, white, 5);
	if (own_curve)
		memcpy(at, own_curve, own_size);
	else
		put_words(at, curve, 8);
	at = put_words(to + name_at, text, 7);
	for (uint32_t i = 0; i < letters; i++)
		at[2 * i + 1] = name[i];
	return size;
}

size_t
short_profile(uint8_t *to, int number)
{
	const Space *const space = number == DISPLAY_P3 ? &space_p3 : number == BT2020 ? &space_2020 : NULL;
	return space ? write_short(to, space->name, space->primaries, NULL, 0) : 0;
}

/* Does the curve end inside its part? */
static int
is_complete(const uint8_t *p, uint32_t size)
{
	static const uint8_t numbers[] = { 1, 3, 4, 5, 7 };
	if (size < 12)
		return 0;
	if (big32(p) == TAG('c', 'u', 'r', 'v'))
		return big32(p + 8) <= (size - 12) / 2;
	const unsigned form = big16(p + 8);
	return big32(p) == TAG('p', 'a', 'r', 'a') && form < sizeof(numbers) && size >= 12u + 4 * numbers[form];
}

/* Is each curve the one of sRGB, up to a quarter of a step? */
static int
has_srgb_curves(const uint8_t *const parts[PARTS], const uint32_t sizes[PARTS])
{
	double had[256];
	fill_srgb();
	for (int channel = 0; channel < 3; channel++) {
		if (!read_lights(had, parts, sizes, channel))
			return 0;
		for (int v = 0; v < 256; v++) {
			const double lower = v ? srgb[v] - srgb[v - 1] : 0, higher = v < 255 ? srgb[v + 1] - srgb[v] : 0, change = had[v] - srgb[v];
			if (!(change >= -lower / 4 && change <= higher / 4))
				return 0;
		}
	}
	return 1;
}

size_t
shorten_profile(uint8_t *to, const uint8_t *p, size_t n)
{
	const uint8_t *parts[PARTS];
	uint32_t sizes[PARTS];
	if (!find_parts(p, n, ALL_TAGS, parts, sizes))
		return 0;
	const uint8_t *const curve = parts[RED_CURVE];
	const uint32_t size = sizes[RED_CURVE];
	/* A power, or another formula: all channels have to have the same one. */
	const int same = size <= MOST_CURVE && is_complete(curve, size) && size == sizes[GREEN_CURVE] && size == sizes[BLUE_CURVE] &&
		!memcmp(curve, parts[GREEN_CURVE], size) && !memcmp(curve, parts[BLUE_CURVE], size);
	const int usual = has_srgb_curves(parts, sizes);
	if (!usual && !same)
		return 0;
	int primaries[3][3];
	for (int from = RED; from <= BLUE; from++)
		for (int i = 0; i < 3; i++)
			primaries[from][i] = big32(parts[from] + 8 + 4 * i);
	return write_short(to, "RGB", primaries, usual ? NULL : curve, size);
}
