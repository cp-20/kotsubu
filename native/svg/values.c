#include "values.h"
#include <float.h>
#include <math.h>
#include <string.h>

int
read_number(Text *t, double *value)
{
	static const double powers[] = {
		1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11,
		1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
	};
	skip_spaces(t);
	const int negative = next_of(t) == '-';
	if (negative || next_of(t) == '+')
		t->at++;
	/* The value is digits * 10^power. A double can't tell more than 18 digits. */
	int64_t digits = 0;
	int power = 0, any = 0, fraction = 0;
	for (;; t->at++)
	LOOP(
		writes(t->at, digits, power, any, fraction)
		keeps(READING(t) && digits >= 0 && digits < 1000000000000000000 && power >= -(int) t->at && power <= (int) t->at &&
			(fraction == 0 || fraction == 1) && (!any || t->at > entered(t->at)))
		lessens(REST(t))
	)
	{
		const int c = next_of(t);
		if (c == '.' && !fraction) {
			fraction = 1;
		} else if (!is_digit(c)) {
			break;
		} else {
			any = 1;
			if (digits < 100000000000000000) {
				digits = digits * 10 + c - '0';
				power -= fraction;
			} else {
				power += !fraction;
			}
		}
	}
	if (!any)
		return 0;
	/* An e can also be the start of a unit. */
	if ((next_of(t) | 32) == 'e' && (t->at + 1 == t->length || (t->data[t->at + 1] != 'm' && t->data[t->at + 1] != 'x'))) {
		t->at++;
		const int smaller = next_of(t) == '-';
		if (smaller || next_of(t) == '+')
			t->at++;
		if (!is_digit(next_of(t)))
			return 0;
		int exponent = 0;
		for (; is_digit(next_of(t)); t->at++)
		LOOP(
			writes(t->at, exponent)
			keeps(READING(t) && exponent >= 0 && exponent < 1000000)
			lessens(REST(t))
		)
			if (exponent < 100000)
				exponent = exponent * 10 + next_of(t) - '0';
		power += smaller ? -exponent : exponent;
	}
	/* Nearly always, there is just one step, which rounds correctly since both
	 * operands are exact. */
	double v = digits;
	power = power < -400 ? -400 : power > 400 ? 400 : power;
	for (; power > 22; power -= 22)
	LOOP(
		writes(power, v)
		keeps(power >= -400 && power <= 400)
		lessens(power)
	)
		v *= 1e22;
	for (; power < -22; power += 22)
	LOOP(
		writes(power, v)
		keeps(power >= -400 && power <= 22)
		lessens(-power)
	)
		v /= 1e22;
	v = power < 0 ? v / powers[-power] : v * powers[power];
	*value = negative ? -v : v;
	return v <= DBL_MAX;
}

int
read_item(Text *t, double *value)
{
	if (!read_number(t, value))
		return 0;
	skip_spaces(t);
	skip(t, ',');
	return 1;
}

int
read_flag(Text *t, int *value)
{
	skip_spaces(t);
	*value = next_of(t) - '0';
	if (*value != 0 && *value != 1)
		return 0;
	t->at++;
	skip_spaces(t);
	skip(t, ',');
	return 1;
}

int
at_end(Text *t)
{
	skip_spaces(t);
	return t->at == t->length;
}

int
skip_word(Text *t, const char *word, size_t n)
{
	if (t->length - t->at < n)
		return 0;
	for (size_t i = 0; i < n; i++)
	COUNTS(i, n)
		if (t->data[t->at + i] != word[i])
			return 0;
	t->at += n;
	return 1;
}

/* The names of CSS colors in alphabetical order */
enum { COLORS = 148 };
static const struct {
	char name[21];
	uint8_t red, green, blue;
} colors[COLORS] = {
	{ "aliceblue", 240, 248, 255 }, { "antiquewhite", 250, 235, 215 }, { "aqua", 0, 255, 255 },
	{ "aquamarine", 127, 255, 212 }, { "azure", 240, 255, 255 }, { "beige", 245, 245, 220 },
	{ "bisque", 255, 228, 196 }, { "black", 0, 0, 0 }, { "blanchedalmond", 255, 235, 205 },
	{ "blue", 0, 0, 255 }, { "blueviolet", 138, 43, 226 }, { "brown", 165, 42, 42 },
	{ "burlywood", 222, 184, 135 }, { "cadetblue", 95, 158, 160 }, { "chartreuse", 127, 255, 0 },
	{ "chocolate", 210, 105, 30 }, { "coral", 255, 127, 80 }, { "cornflowerblue", 100, 149, 237 },
	{ "cornsilk", 255, 248, 220 }, { "crimson", 220, 20, 60 }, { "cyan", 0, 255, 255 },
	{ "darkblue", 0, 0, 139 }, { "darkcyan", 0, 139, 139 }, { "darkgoldenrod", 184, 134, 11 },
	{ "darkgray", 169, 169, 169 }, { "darkgreen", 0, 100, 0 }, { "darkgrey", 169, 169, 169 },
	{ "darkkhaki", 189, 183, 107 }, { "darkmagenta", 139, 0, 139 },
	{ "darkolivegreen", 85, 107, 47 }, { "darkorange", 255, 140, 0 },
	{ "darkorchid", 153, 50, 204 }, { "darkred", 139, 0, 0 }, { "darksalmon", 233, 150, 122 },
	{ "darkseagreen", 143, 188, 143 }, { "darkslateblue", 72, 61, 139 },
	{ "darkslategray", 47, 79, 79 }, { "darkslategrey", 47, 79, 79 },
	{ "darkturquoise", 0, 206, 209 }, { "darkviolet", 148, 0, 211 }, { "deeppink", 255, 20, 147 },
	{ "deepskyblue", 0, 191, 255 }, { "dimgray", 105, 105, 105 }, { "dimgrey", 105, 105, 105 },
	{ "dodgerblue", 30, 144, 255 }, { "firebrick", 178, 34, 34 }, { "floralwhite", 255, 250, 240 },
	{ "forestgreen", 34, 139, 34 }, { "fuchsia", 255, 0, 255 }, { "gainsboro", 220, 220, 220 },
	{ "ghostwhite", 248, 248, 255 }, { "gold", 255, 215, 0 }, { "goldenrod", 218, 165, 32 },
	{ "gray", 128, 128, 128 }, { "green", 0, 128, 0 }, { "greenyellow", 173, 255, 47 },
	{ "grey", 128, 128, 128 }, { "honeydew", 240, 255, 240 }, { "hotpink", 255, 105, 180 },
	{ "indianred", 205, 92, 92 }, { "indigo", 75, 0, 130 }, { "ivory", 255, 255, 240 },
	{ "khaki", 240, 230, 140 }, { "lavender", 230, 230, 250 }, { "lavenderblush", 255, 240, 245 },
	{ "lawngreen", 124, 252, 0 }, { "lemonchiffon", 255, 250, 205 }, { "lightblue", 173, 216, 230 },
	{ "lightcoral", 240, 128, 128 }, { "lightcyan", 224, 255, 255 },
	{ "lightgoldenrodyellow", 250, 250, 210 }, { "lightgray", 211, 211, 211 },
	{ "lightgreen", 144, 238, 144 }, { "lightgrey", 211, 211, 211 }, { "lightpink", 255, 182, 193 },
	{ "lightsalmon", 255, 160, 122 }, { "lightseagreen", 32, 178, 170 },
	{ "lightskyblue", 135, 206, 250 }, { "lightslategray", 119, 136, 153 },
	{ "lightslategrey", 119, 136, 153 }, { "lightsteelblue", 176, 196, 222 },
	{ "lightyellow", 255, 255, 224 }, { "lime", 0, 255, 0 }, { "limegreen", 50, 205, 50 },
	{ "linen", 250, 240, 230 }, { "magenta", 255, 0, 255 }, { "maroon", 128, 0, 0 },
	{ "mediumaquamarine", 102, 205, 170 }, { "mediumblue", 0, 0, 205 },
	{ "mediumorchid", 186, 85, 211 }, { "mediumpurple", 147, 112, 219 },
	{ "mediumseagreen", 60, 179, 113 }, { "mediumslateblue", 123, 104, 238 },
	{ "mediumspringgreen", 0, 250, 154 }, { "mediumturquoise", 72, 209, 204 },
	{ "mediumvioletred", 199, 21, 133 }, { "midnightblue", 25, 25, 112 },
	{ "mintcream", 245, 255, 250 }, { "mistyrose", 255, 228, 225 }, { "moccasin", 255, 228, 181 },
	{ "navajowhite", 255, 222, 173 }, { "navy", 0, 0, 128 }, { "oldlace", 253, 245, 230 },
	{ "olive", 128, 128, 0 }, { "olivedrab", 107, 142, 35 }, { "orange", 255, 165, 0 },
	{ "orangered", 255, 69, 0 }, { "orchid", 218, 112, 214 }, { "palegoldenrod", 238, 232, 170 },
	{ "palegreen", 152, 251, 152 }, { "paleturquoise", 175, 238, 238 },
	{ "palevioletred", 219, 112, 147 }, { "papayawhip", 255, 239, 213 },
	{ "peachpuff", 255, 218, 185 }, { "peru", 205, 133, 63 }, { "pink", 255, 192, 203 },
	{ "plum", 221, 160, 221 }, { "powderblue", 176, 224, 230 }, { "purple", 128, 0, 128 },
	{ "rebeccapurple", 102, 51, 153 }, { "red", 255, 0, 0 }, { "rosybrown", 188, 143, 143 },
	{ "royalblue", 65, 105, 225 }, { "saddlebrown", 139, 69, 19 }, { "salmon", 250, 128, 114 },
	{ "sandybrown", 244, 164, 96 }, { "seagreen", 46, 139, 87 }, { "seashell", 255, 245, 238 },
	{ "sienna", 160, 82, 45 }, { "silver", 192, 192, 192 }, { "skyblue", 135, 206, 235 },
	{ "slateblue", 106, 90, 205 }, { "slategray", 112, 128, 144 }, { "slategrey", 112, 128, 144 },
	{ "snow", 255, 250, 250 }, { "springgreen", 0, 255, 127 }, { "steelblue", 70, 130, 180 },
	{ "tan", 210, 180, 140 }, { "teal", 0, 128, 128 }, { "thistle", 216, 191, 216 },
	{ "tomato", 255, 99, 71 }, { "turquoise", 64, 224, 208 }, { "violet", 238, 130, 238 },
	{ "wheat", 245, 222, 179 }, { "white", 255, 255, 255 }, { "whitesmoke", 245, 245, 245 },
	{ "yellow", 255, 255, 0 }, { "yellowgreen", 154, 205, 50 },
};

/* Where the parts of a color are, which begins with red in the text */
static const uint8_t places[4] = { 2, 1, 0, 3 };

static int
hex_color(Text *t, uint8_t bgra[4])
PROMISE(
	needs(TEXT(t) && object(bgra, 4))
	writes(t->at, whole(bgra))
	gives(MOVES_ON(t))
)
{
	uint32_t digits = 0;
	int count = 0;
	for (; count < 9 && hex_digit(next_of(t)) >= 0; t->at++, count++)
	LOOP(
		writes(t->at, digits, count)
		keeps(READING(t) && count >= 0 && count <= 9)
		lessens(REST(t))
	)
		digits = digits << 4 | (uint32_t) hex_digit(next_of(t));
	const int shorter = count == 3 || count == 4;
	if (!shorter && count != 6 && count != 8)
		return 0;
	if (count == 3)
		digits = digits << 4 | 15;
	if (count == 6)
		digits = digits << 8 | 255;
	for (int i = 0; i < 4; i++)
	COUNTS(i, 4, whole(bgra))
		bgra[places[i]] = shorter ? (digits >> (12 - 4 * i) & 15) * 17 : digits >> (24 - 8 * i);
	return 1;
}

static int
name_color(const char name[21], uint8_t bgra[4])
PROMISE(
	needs(object(name, 21) && object(bgra, 4))
	writes(whole(bgra))
)
{
	int from = 0, to = COLORS;
	while (from < to)
	LOOP(
		writes(from, to, whole(bgra))
		keeps(from >= 0 && from <= to && to <= COLORS)
		lessens(to - from)
	)
	{
		const int i = (from + to) / 2, order = memcmp(name, colors[i].name, 21);
		if (!order) {
			bgra[0] = colors[i].blue;
			bgra[1] = colors[i].green;
			bgra[2] = colors[i].red;
			bgra[3] = 255;
			return 1;
		}
		if (order < 0)
			to = i;
		else
			from = i + 1;
	}
	return 0;
}

static double
part_of_one(double x)
{
	return x > 0 ? x < 1 ? x : 1 : 0;
}

/* The closest one of 256 levels for a part of 1 */
static uint8_t
level(double part)
{
	return (uint8_t) limited(part * 255 + 0.5, 255);
}

int
read_color(Text *t, uint8_t bgra[4])
{
	skip_spaces(t);
	if (skip(t, '#'))
		return hex_color(t, bgra);
	char name[21] = { 0 };
	for (int i = 0; is_letter(next_of(t)); i++, t->at++)
	LOOP(
		writes(t->at, i, whole(name))
		keeps(READING(t) && i >= 0 && i < 21)
		lessens(REST(t))
	)
	{
		if (i == sizeof(name) - 1)
			return 0;
		name[i] = next_of(t) | 32;
	}
	const int hsl = !memcmp(name, "hsl", 3) && (!name[3] || (name[3] == 'a' && !name[4]));
	if (!hsl && (memcmp(name, "rgb", 3) || (name[3] && (name[3] != 'a' || name[4])))) {
		memset(bgra, 0, 4);
		return name_color(name, bgra) || !memcmp(name, "transparent", 12);
	}
	if (!skip(t, '('))
		return 0;
	/* Percentages, or numbers with these limits */
	const double most[4] = { hsl ? 360 : 255, hsl ? 100 : 255, hsl ? 100 : 255, 1 };
	double v[4] = { 0, 0, 0, 1 };
	int parts = 0, commas = 0;
	for (int i = 0; i < 4 && !(i == 3 && (skip_spaces(t), next_of(t) == ')')); i++)
	LOOP(
		writes(t->at, i, parts, commas, whole(v))
		keeps(READING(t) && i >= 0 && i <= 4 && parts >= 0 && parts <= i && commas >= 0 && commas <= i)
		lessens(4 - i)
	)
	{
		if (!read_number(t, &v[i]))
			return 0;
		const int part = skip(t, '%');
		v[i] /= part ? 100 : most[i];
		parts += part && i < 3;
		if (hsl && !i)
			SKIP_WORD(t, "deg");
		skip_spaces(t);
		const int comma = skip(t, ',');
		if (!comma && i == 2)
			skip(t, '/');
		commas += comma;
	}
	skip_spaces(t);
	/* The old syntax with commas has either numbers or percentages. */
	if (!skip(t, ')') || (!hsl && commas && parts % 3))
		return 0;
	if (hsl) {
		/* As in the CSS specification. The hue is a part of a full turn. */
		const double turns = v[0] - floor(v[0]);
		const double s = part_of_one(v[1]), l = part_of_one(v[2]);
		for (int i = 0; i < 3; i++)
		COUNTS(i, 3, whole(v))
		{
			const double k = fmod((12 - 4 * i) % 12 + turns * 12, 12);
			const double near = fmin(fmin(k - 3, 9 - k), 1);
			v[i] = l - s * fmin(l, 1 - l) * (near > -1 ? near : -1);
		}
	}
	for (int i = 0; i < 4; i++)
	COUNTS(i, 4, whole(bgra))
		bgra[places[i]] = level(v[i]);
	return 1;
}

Transform
combine(const Transform *outer, const Transform *inner)
{
	const Transform *m = outer, *n = inner;
	return (Transform) {
		m->a * n->a + m->c * n->b, m->b * n->a + m->d * n->b,
		m->a * n->c + m->c * n->d, m->b * n->c + m->d * n->d,
		m->a * n->e + m->c * n->f + m->e, m->b * n->e + m->d * n->f + m->f,
	};
}

void
turn(double degrees, double *sine, double *cosine)
{
	degrees -= 360 * floor(degrees / 360);
	const double quarters = degrees / 90;
	if (quarters == floor(quarters)) {
		*sine = quarters == 1 ? 1 : quarters == 3 ? -1 : 0;
		*cosine = quarters == 0 || quarters == 4 ? 1 : quarters == 2 ? -1 : 0;
	} else {
		*sine = sin(degrees * (M_PI / 180));
		*cosine = cos(degrees * (M_PI / 180));
	}
}

static const Word kinds[6] = { WORD("matrix"), WORD("translate"), WORD("scale"), WORD("rotate"), WORD("skewX"), WORD("skewY") };

int
read_transform(Text *t, Transform *m)
{
	*m = unchanged;
	while (!at_end(t))
	LOOP(writes(t->at, *m) keeps(READING(t)) lessens(REST(t)))
	{
		int kind = 0;
		while (kind < 6 && !skip_word(t, kinds[kind].text, kinds[kind].length))
		LOOP(writes(t->at, kind) keeps(READING(t) && kind >= 0 && kind <= 6) lessens(6 - kind))
			kind++;
		skip_spaces(t);
		if (kind == 6 || !skip(t, '('))
			return 0;
		double v[6] = { 0 };
		int count = 0;
		while (skip_spaces(t), !skip(t, ')'))
		LOOP(writes(t->at, count, whole(v)) keeps(READING(t) && count >= 0 && count <= 6) lessens(6 - count))
		{
			if (count == 6 || !read_item(t, &v[count]))
				return 0;
			count++;
		}
		skip_spaces(t);
		skip(t, ',');
		Transform next = unchanged;
		if (kind == 0 && count == 6) {
			next = (Transform) { v[0], v[1], v[2], v[3], v[4], v[5] };
		} else if (kind == 1 && (count == 1 || count == 2)) {
			next.e = v[0];
			next.f = v[1];
		} else if (kind == 2 && (count == 1 || count == 2)) {
			next.a = v[0];
			next.d = count == 1 ? v[0] : v[1];
		} else if (kind == 3 && (count == 1 || count == 3)) {
			/* Around the point (v[1], v[2]) */
			double s, c;
			turn(v[0], &s, &c);
			next = (Transform) { c, s, -s, c, v[1] - c * v[1] + s * v[2], v[2] - s * v[1] - c * v[2] };
		} else if (kind >= 4 && count == 1) {
			double s, c;
			turn(v[0], &s, &c);
			if (kind == 4)
				next.c = s / c;
			else
				next.b = s / c;
		} else {
			return 0;
		}
		*m = combine(m, &next);
	}
	return 1;
}
