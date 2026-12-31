/* Which color profiles count as sRGB. Most of the profiles here are close to it, on both sides of the limit. What a profile does to all
 * colors is computed again in another way, from its bytes, and compared with the answer. */
#include "../profile.h"
#include "check.h"

static uint8_t data[1 << 16];
static size_t length;

static void
put(size_t at, uint32_t v)
{
	for (int i = 0; i < 4; i++)
		data[at + i] = v >> (24 - 8 * i);
}

static uint32_t
get(size_t at)
{
	return (uint32_t) data[at] << 24 | data[at + 1] << 16 | data[at + 2] << 8 | data[at + 3];
}

static uint32_t
word(const char *s)
{
	return (uint32_t) s[0] << 24 | s[1] << 16 | s[2] << 8 | s[3];
}

static double
real(double from, double to)
{
	return from + (to - from) * some(1 << 30) / (1 << 30);
}

static double
srgb_light(double x)
{
	return x <= 0.04045 ? x / 12.92 : pow((x + 0.055) / 1.055, 2.4);
}

/* The sample for so much light, from 0 to 255 */
static double
srgb_sample(double y)
{
	return y <= 0 ? 0 : y >= 1 ? 255 : 255 * (y <= 0.0031308 ? 12.92 * y : 1.055 * pow(y, 1 / 2.4) - 0.055);
}

/* ---- What a profile does ---- */

/* The place of the first tag with this name, or 0 */
static size_t
find(const char *name)
{
	for (uint32_t i = 0; i < get(128); i++)
		if (get(132 + 12 * i) == word(name))
			return get(136 + 12 * i);
	return 0;
}

static double
curve_at(size_t at, int v)
{
	const double x = v / 255.0;
	double y;
	if (get(at) == word("curv")) {
		const uint32_t n = get(at + 8);
		if (n < 2)
			return n ? pow(x, (data[at + 12] << 8 | data[at + 13]) / 256.0) : x;
		const double place = x * (n - 1);
		const uint32_t i = smaller((int) place, n - 2);
		const double a = data[at + 12 + 2 * i] << 8 | data[at + 13 + 2 * i], b = data[at + 14 + 2 * i] << 8 | data[at + 15 + 2 * i];
		y = (a + (b - a) * (place - i)) / 65535;
	}
	else {
		double p[7] = { 0 };
		const int form = data[at + 8] << 8 | data[at + 9];
		static const int counts[5] = { 1, 3, 4, 5, 7 };
		for (int i = 0; i < counts[form]; i++)
			p[i] = (int32_t) get(at + 12 + 4 * i) / 65536.0;
		if (form < 3)
			return pow(x, p[0]);
		y = x < p[4] ? p[3] * x + p[6] : pow(p[1] * x + p[2], p[0]) + p[5];
		/* A root of a negative number. fmin() and fmax() would make a number of it. */
		if (isnan(y))
			return -1000;
	}
	return fmin(fmax(y, 0), 1);
}

/* Red, green and blue of a space in X, Y and Z for the white D50 */
static const double srgb_colors[3][3] = { { 0.436065674, 0.385147095, 0.143066406 }, { 0.222488403, 0.716873169, 0.060607910 },
	{ 0.013916016, 0.097076416, 0.714096069 } };
/* As in the profiles that Apple writes, and the matrix of BT.2020 for D65 after the method of Bradford */
static const double p3_colors[3][3] = { { 0.515121, 0.291977, 0.157104 }, { 0.241196, 0.692245, 0.066574 }, { -0.001053, 0.041885, 0.784073 } };
static const double wide_colors[3][3] = { { 0.673482, 0.165665, 0.125047 }, { 0.279038, 0.675338, 0.045609 }, { -0.001931, 0.029981, 0.796856 } };

/* The largest difference between a sample in a space with the curve of sRGB, and what it is with the profile. A channel of the result changes in one direction
 * with each other channel, so all three get their least and their most light. */
static double
difference(const double wanted[3][3])
{
	static const char *const primaries[3] = { "rXYZ", "gXYZ", "bXYZ" }, *const curves[3] = { "rTRC", "gTRC", "bTRC" };
	double lights[3][256], least[3] = { 1, 1, 1 }, most[3] = { 0 }, worst = 0;
	for (int c = 0; c < 3; c++) {
		const size_t at = find(curves[c]);
		for (int v = 0; v < 256; v++) {
			lights[c][v] = curve_at(at, v);
			least[c] = fmin(least[c], lights[c][v]);
			most[c] = fmax(most[c], lights[c][v]);
		}
	}
	/* Solve three equations for each primary color with Cramer's rule. */
	double amounts[3][3];
	for (int from = 0; from < 3; from++) {
		double color[3], whole = 0;
		for (int i = 0; i < 3; i++)
			color[i] = (int32_t) get(find(primaries[from]) + 8 + 4 * i) / 65536.0;
		for (int to = -1; to < 3; to++) {
			double m[3][3];
			memcpy(m, wanted[0], sizeof(m));
			for (int i = 0; i < 3 && to >= 0; i++)
				m[i][to] = color[i];
			const double d = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) +
				m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
			if (to < 0)
				whole = d;
			else
				amounts[to][from] = d / whole;
		}
	}
	for (int to = 0; to < 3; to++)
		for (int v = 0; v < 256; v++)
			for (int side = 0; side < 2; side++) {
				double y = 0;
				for (int from = 0; from < 3; from++) {
					const double a = amounts[to][from];
					y += a * (from == to ? lights[from][v] : (a > 0) == side ? most[from] : least[from]);
				}
				worst = fmax(worst, fabs(srgb_sample(y) - v));
			}
	return worst;
}

/* ---- Random profiles ---- */

/* Is everything in it as in profiles that programs write? */
static int usual;

static size_t
add_curve(int kind, double far, int entries)
{
	const size_t at = length;
	put(at, word(kind < 2 ? "curv" : "para"));
	put(at + 4, 0);
	if (kind < 2) {
		const double power = some(2) ? 2.2 : 1.8;
		put(at + 8, entries);
		for (int i = 0; i < entries; i++) {
			const double x = i / (entries - 1.0), y = entries < 2 ? 2.2 * 256 / 65535 : kind ? pow(x, power) : srgb_light(x) + real(-far, far) * x;
			const int n = lround(65535 * fmin(fmax(y, 0), 1));
			data[at + 12 + 2 * i] = n >> 8;
			data[at + 13 + 2 * i] = n;
		}
		length = at + 12 + 2 * entries;
	}
	else {
		static const int counts[5] = { 1, 3, 4, 5, 7 };
		static const double wanted[7] = { 2.4, 1 / 1.055, 0.055 / 1.055, 1 / 12.92, 0.04045, 0, 0 };
		const int form = kind - 2;
		put(at + 8, form << 16);
		for (int i = 0; i < counts[form]; i++)
			put(at + 12 + 4 * i, (int32_t) lround(65536 * ((form < 3 && !i ? 2.2 : wanted[i]) + (some(200) ? real(-far, far) : real(-4, 4)))));
		length = at + 12 + 4 * counts[form];
	}
	while (length % 4)
		data[length++] = 0;
	return at;
}

static const char *const names[] = { "rXYZ", "gXYZ", "bXYZ", "rTRC", "gTRC", "bTRC", "desc", "cprt", "wtpt", "chad", "dmnd", "meas", "tech", "vued", "ucmI",
	/* These are only for screens. */
	"vcgt", "mmod", "aagg",
	/* These can change colors, or nobody knows them. */
	"A2B0", "B2A0", "A2B1", "cicp", "gamt", "MS00", "zzzz" };
enum { NAMES = sizeof(names) / sizeof(*names), FOR_SCREENS = 15, FIRST_ODD = 18 };

/* Is there one of the tags from `first` on, or are there two with the same name? */
static int
has_odd_tag(int first)
{
	int seen[NAMES] = { 0 }, odd = 0;
	for (uint32_t i = 0; i < get(128); i++) {
		int k = 0;
		while (k < NAMES && get(132 + 12 * i) != word(names[k]))
			k++;
		odd |= k >= first || seen[k]++;
	}
	return odd;
}

static void
make_profile(void)
{
	static const int spaces[6][9] = {
		{ 28578, 14581, 912, 25241, 46981, 6362, 9376, 3972, 46799 }, /* sRGB, as the profile of HP and Microsoft has it */
		{ 28576, 14575, 913, 25237, 46985, 6363, 9373, 3976, 46799 }, /* and with other rounding */
		{ 33757, 15806, -69, 19135, 45367, 2745, 10299, 4363, 51403 }, /* Display P3 with other rounding than the one of Apple */
		{ 39956, 20389, 1277, 13453, 41000, 3991, 9779, 4147, 48820 }, /* Adobe RGB (1998) */
		{ 52269, 18877, 0, 8860, 46653, 0, 2054, 6, 54073 }, /* ProPhoto RGB */
		{ 44137, 18287, -127, 10857, 44259, 1965, 8195, 2989, 52222 }, /* BT.2020 */
	};
	usual = 1;
	memset(data, 0, sizeof(data));
	const int which = some(4) ? some(2) : some(6), *const space = spaces[which];
	/* How far everything is from the numbers above: half of the profiles have the same, and few are far away. */
	const double move = some(2) ? 0 : pow(10, real(-5, -1.5)), bend = some(2) ? 0 : pow(10, real(-5, -1.5));
	int order[NAMES + 1], count = 0;
	for (int k = 0; k < NAMES; k++)
		if (k < 6 ? some(100) : k < FOR_SCREENS ? some(2) : !some(60)) {
			order[count++] = k;
			usual &= k < FOR_SCREENS;
		}
		else if (k < 6)
			usual = 0;
	if (!some(40)) {
		order[count++] = some(FIRST_ODD);
		usual = 0;
	}
	for (int i = count - 1; i > 0; i--) {
		const int k = some(i + 1), one = order[i];
		order[i] = order[k];
		order[k] = one;
	}
	length = 132 + 12 * count;
	put(128, count);
	data[8] = some(20) ? some(2) ? 2 : 4 : some(6);
	usual &= data[8] == 2 || data[8] == 4;
	put(12, word(some(20) ? "mntr" : some(3) ? "scnr" : some(2) ? "spac" : "prtr"));
	put(16, word("RGB "));
	put(20, word(some(50) ? "XYZ " : "Lab "));
	usual &= get(12) != word("prtr") && get(20) == word("XYZ ");
	put(36, word("acsp"));
	static const int lengths[] = { 0, 1, 2, 3, 17, 26, 255, 256, 257, 1024, 4096 };
	const int kind = some(4) ? some(2) ? 0 : 5 + some(2) : some(7), entries = lengths[some(2) ? 9 : some(11)], shared = some(3);
	const size_t curve = add_curve(kind, bend, entries);
	for (int i = 0; i < count; i++) {
		const int k = order[i];
		size_t at = length, size;
		if (k < 3) {
			put(at, word("XYZ "));
			for (int c = 0; c < 3; c++)
				put(at + 8 + 4 * c, (int32_t) (space[3 * k + c] + lround(65536 * real(-move, move))));
			length += size = 20;
		}
		else if (k < 6) {
			at = shared ? curve : add_curve(kind, bend, entries);
			size = get(at) == word("para") ? 12 + 4 * (int[]) { 1, 3, 4, 5, 7 }[data[at + 9]] : 12 + 2 * entries;
		}
		else {
			size = 8 + some(60);
			for (size_t n = 0; n < size; n++)
				data[at + n] = some(256);
			length += (size + 3) & ~3u;
		}
		if (!some(300)) {
			usual = 0;
			if (some(2))
				at = some(3) ? length - some(40) : some(1u << 31) * 2 + some(2);
			else
				size = some(3) ? some(24) : some(1u << 31) * 2 + some(2);
		}
		put(132 + 12 * i, word(names[k]));
		put(136 + 12 * i, at);
		put(140 + 12 * i, size);
	}
	/* The file ends early, and most of the tags know it. */
	if (!some(20)) {
		usual = 0;
		length -= some(3) ? some(smaller(length - 131 - 12 * count, 60)) : some(length - 131 - 12 * count);
		for (int i = 0; i < count; i++)
			if (some(20) && get(136 + 12 * i) <= length && get(140 + 12 * i) > length - get(136 + 12 * i))
				put(140 + 12 * i, length - get(136 + 12 * i));
	}
	put(0, length);
	for (int n = some(8) ? 0 : 1 + some(4); n--; usual = 0) {
		const unsigned place = some(2) ? some(length) : some(132 + 12 * count);
		if (place < 16 || place >= 40)
			if (place >= 4 && (place < 128 || place >= 132))
				data[place] = some(3) ? data[place] ^ 1 << some(8) : some(256);
	}
}

/* A short profile has to say the same as this one, which is in `data`. Returns whether there is one. */
static int
check_shorter(const uint8_t *copy, int number)
{
	static const char *const curves[3] = { "rTRC", "gTRC", "bTRC" }, *const primaries[3] = { "rXYZ", "gXYZ", "bXYZ" };
	static uint8_t before[sizeof(data)];
	uint8_t shorter[SHORT_PROFILE + 1];
	shorter[SHORT_PROFILE] = 77;
	const size_t all = length, size = shorten_profile(shorter, copy, all);
	if (!size)
		return 0;
	if (has_odd_tag(FIRST_ODD))
		fail("profile %d got shorter in spite of its tags", number);
	double lights[3][256];
	uint32_t points[3][3];
	for (int c = 0; c < 3; c++) {
		for (int v = 0; v < 256; v++)
			lights[c][v] = curve_at(find(curves[c]), v);
		for (int i = 0; i < 3; i++)
			points[c][i] = get(find(primaries[c]) + 8 + 4 * i);
	}
	memcpy(before, data, sizeof(data));
	memset(data, 0, sizeof(data));
	memcpy(data, shorter, size);
	if (size > SHORT_PROFILE || shorter[SHORT_PROFILE] != 77 || size % 4 || get(0) != size)
		fail("the shorter profile of %d has %zu bytes", number, size);
	for (int c = 0; c < 3; c++) {
		for (int v = 0; v < 256; v++) {
			const double far = fabs(srgb_sample(curve_at(find(curves[c]), v)) - srgb_sample(lights[c][v]));
			if (!(far < 0.26))
				fail("the shorter profile of %d changes sample %d by %.3f steps", number, v, far);
		}
		for (int i = 0; i < 3; i++)
			if (get(find(primaries[c]) + 8 + 4 * i) != points[c][i])
				fail("the shorter profile of %d has another primary color", number);
	}
	memcpy(data, before, sizeof(data));
	length = all;
	return 1;
}

/* Our own profiles are nearly exact. */
static void
check_short(int number, const double colors[3][3])
{
	memset(data, 255, sizeof(data));
	length = short_profile(data, number);
	if (length < 132 || length > SHORT_PROFILE || get(0) != length || length % 4 || data[length] != 255)
		fail("the profile of %d has %zu bytes", number, length);
	const double far = difference(colors);
	if (!(far < 0.1))
		fail("the profile of %d is off by %.4f steps", number, far);
	if (profile_primaries(data, length) != number || profile_is_srgb(data, length))
		fail("the profile of %d is for other colors", number);
}

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 30000);
	int same = 0, close = 0, near = 0, others = 0, wide = 0, shorter = 0, exact = 0;
	for (int i = 0; i < 256; i++) {
		if (i != DISPLAY_P3 && i != BT2020 && short_profile(data, i))
			fail("there is a profile for %d", i);
	}
	check_short(DISPLAY_P3, p3_colors);
	check_short(BT2020, wide_colors);
	for (int i = 0; i < count; i++) {
		make_profile();
		/* Without anything behind it, so that the sanitizer sees every read behind the end */
		uint8_t *const copy = memcpy(malloc(length), data, length);
		const int says = profile_is_srgb(copy, length), number = profile_primaries(copy, length);
		const int short_too = check_shorter(copy, i);
		shorter += short_too;
		/* Whatever says the same as sRGB with its exact curve also has a short profile. */
		if (says && !short_too && difference(srgb_colors) < 0.05)
			fail("there is no short profile for %d", i);
		exact += says && short_too;
		free(copy);
		const double far = says || usual ? difference(srgb_colors) : 0;
		if (number) {
			wide++;
			const double off = difference(number == DISPLAY_P3 ? p3_colors : wide_colors);
			/* The numbers in profile.c are rounded, which can be a tenth of a step for dark colors. */
			if (!(off <= 1.1) || has_odd_tag(FIRST_ODD) || says)
				fail("profile %d counts as %d, but colors differ by %.4f steps", i, number, off);
		}
		else if (usual && get(find("rTRC") + 8) != 1 && (difference(p3_colors) < 0.9 || difference(wide_colors) < 0.9))
			fail("profile %d says the same as one with a number", i);
		if (says && !(far <= 1 + 1e-6))
			fail("profile %d is left out, but colors differ by %.4f steps", i, far);
		if (says && has_odd_tag(FOR_SCREENS))
			fail("profile %d is left out in spite of its tags", i);
		if (!says && usual && far < 0.99 && get(find("rTRC") + 8) != 1)
			fail("profile %d stays, but colors only differ by %.4f steps", i, far);
		same += says;
		close += says && far > 0.8;
		near += !says && usual && far > 1 && far < 1.25;
		others += !says && usual && far >= 1.25;
	}
	if (count >= 10000 && (same < count / 10 || close < 20 || near < 20 || others < count / 10 || wide < count / 100 || shorter < count / 5 || exact < count / 40))
		fail("not enough profiles of each kind");
	printf("%d profiles: %d are the same as sRGB, %d of them close to the limit; %d are just over it, and %d far away. %d are P3 or BT.2020, and %d can be shorter\n", count, same, close, near, others, wide, shorter);
	return finish();
}
