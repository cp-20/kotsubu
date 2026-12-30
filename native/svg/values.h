/* Read the values of attributes in SVG files. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "../contracts.h"

/* How long a file can be, and the text of a document that is made from it */
enum { MOST_SVG = 1 << 20, MOST_TEXT = 5 << 20 };

/* Part of a file, and how much of it has been read */
typedef struct {
	const char *data;
	size_t at, length;
} Text;

/* What a proof has to know about a text */
#define TEXT(t) (object(t, sizeof(Text)) && (t)->length <= MOST_TEXT && (t)->at <= (t)->length && object((t)->data, (t)->length))
#define MOVES_ON(t) ((t)->at >= before((t)->at) && (t)->at <= (t)->length)
/* It also takes at least one character if it returns 1. */
#define FINDS(t) (MOVES_ON(t) && (!returned || (t)->at > before((t)->at)))
/* The same in a loop, and how much is left to read */
#define READING(t) ((t)->at >= entered((t)->at) && (t)->at <= (t)->length)
#define REST(t) ((t)->length - (t)->at)

typedef struct {
	double x, y;
} Point;

typedef struct {
	double value;               /* in the units of the element, or a part of 1 */
	int relative;               /* to the size of the closest svg or symbol */
} Length;

/* A place (x, y) becomes (a x + c y + e, b x + d y + f). */
typedef struct {
	double a, b, c, d, e, f;
} Transform;

static const Transform unchanged = { 1, 0, 0, 1, 0, 0 };

/* Keep the contributions of the viewport width and height separate
 * until their values are known when drawing the element. */
typedef struct {
	Transform matrix;
	Point by_width, by_height; /* how much each dimension adds to the translation */
	int relative;
} TransformList;

/* All of these return whether there was such a value. They skip spaces in
 * front of it. */
int read_number(Text *t, double *value)
PROMISE(
	needs(TEXT(t) && object(value, sizeof(double)))
	writes(t->at, *value)
	gives(FINDS(t))
);
/* A number with what separates it from the next one */
int read_item(Text *t, double *value)
PROMISE(
	needs(TEXT(t) && object(value, sizeof(double)))
	writes(t->at, *value)
	gives(FINDS(t))
);
/* Two of them */
int read_items(Text *t, double pair[2])
PROMISE(
	needs(TEXT(t) && object(pair, 2 * sizeof(double)))
	writes(t->at, whole(pair))
	gives(FINDS(t))
);
/* 0 or 1, also without a separator */
int read_flag(Text *t, int *value)
PROMISE(
	needs(TEXT(t) && object(value, sizeof(int)))
	writes(t->at, *value)
	gives(FINDS(t))
);
/* A number with a unit. `size` is the one of the font. */
int read_length(Text *t, double size, Length *l)
PROMISE(
	needs(TEXT(t) && object(l, sizeof(Length)))
	writes(t->at, *l)
	gives(FINDS(t))
);
/* An angle in degrees. Zero can always stand without a unit. */
int read_angle(Text *t, double *degrees, int unitless)
PROMISE(
	needs(TEXT(t) && object(degrees, sizeof(double)))
	writes(t->at, *degrees)
	gives(FINDS(t))
);
/* The bytes of a pixel. All pixels here are BGRA, as encoders and decoders have
 * them. */
int read_color(Text *t, uint8_t bgra[4])
PROMISE(
	needs(TEXT(t) && object(bgra, 4))
	writes(t->at, whole(bgra))
	gives(MOVES_ON(t))
);
/* A list of transforms, up to the end of the text */
int read_transform(Text *t, double size, TransformList *list)
PROMISE(
	needs(TEXT(t) && object(list, sizeof(TransformList)))
	writes(t->at, *list)
	gives(MOVES_ON(t))
);

static inline Transform
transform_in(const TransformList *list, double width, double height)
{
	Transform m = list->matrix;
	if (list->relative) {
		m.e += list->by_width.x * width + list->by_height.x * height;
		m.f += list->by_width.y * width + list->by_height.y * height;
	}
	return m;
}

/* Apply `inner` before `outer`. */
Transform combine(const Transform *outer, const Transform *inner)
PROMISE(
	needs(object(outer, sizeof(Transform)) && object(inner, sizeof(Transform)))
	writes()
);
static inline Point
apply(const Transform *m, Point p)
{
	return (Point) { m->a * p.x + m->c * p.y + m->e, m->b * p.x + m->d * p.y + m->f };
}

/* Exact for multiples of 90 degrees */
void turn(double degrees, double *sine, double *cosine)
PROMISE(
	needs(object(sine, sizeof(double)) && object(cosine, sizeof(double)))
	writes(*sine, *cosine)
);

/* An integer from 0 to high, also from numbers which are not finite. In C, the
 * conversion of a number that doesn't fit is undefined. So all of them happen
 * in functions which have "conversions" among the options of their proofs.
 * Proof: conversions */
static inline int
limited(double v, int high)
PROMISE(needs(high >= 0) writes() gives(returned >= 0 && returned <= high))
{
	return v > 0 ? v < high ? (int) v : high : 0;
}

/* The same from low to high
 * Proof: conversions */
static inline int
limited_between(int low, double v, int high)
PROMISE(needs(low <= high) writes() gives(returned >= low && returned <= high))
{
	return v > low ? v < high ? (int) v : high : low;
}

static inline int
is_space(int c)
{
	return c == ' ' || (c >= '\t' && c <= '\r' && c != '\v' && c != '\f');
}

static inline int
is_digit(int c)
{
	return c >= '0' && c <= '9';
}

static inline int
is_letter(int c)
{
	return (c | 32) >= 'a' && (c | 32) <= 'z';
}

/* The value of a hexadecimal digit, or -1 */
static inline int
hex_digit(int c)
{
	return is_digit(c) ? c - '0' : is_letter(c) && (c | 32) <= 'f' ? (c | 32) - 'a' + 10 : -1;
}

/* The next character, or -1 at the end */
static inline int
next_of(const Text *t)
{
	return t->at < t->length ? (uint8_t) t->data[t->at] : -1;
}

static inline void
skip_spaces(Text *t)
PROMISE(needs(TEXT(t)) writes(t->at) gives(MOVES_ON(t)))
{
	while (is_space(next_of(t)))
	LOOP(writes(t->at) keeps(READING(t)) lessens(REST(t)))
		t->at++;
}

/* Skip this character if it is the next one. */
static inline int
skip(Text *t, int c)
{
	const int found = next_of(t) == c;
	t->at += found;
	return found;
}

/* Whether there are only spaces left. Skips them. */
int at_end(Text *t)
PROMISE(needs(TEXT(t)) writes(t->at) gives(MOVES_ON(t)));

/* Skip these characters if the text goes on with them. */
int skip_word(Text *t, const char *word, size_t n)
PROMISE(
	needs(TEXT(t) && n <= 64 && object(word, n))
	writes(t->at)
	gives(t->at == before(t->at) + (returned ? n : 0) && t->at <= t->length)
);
#define SKIP_WORD(t, word) skip_word(t, word, sizeof(word) - 1)

#ifdef CBMC
#include "../proofs/memory/svg-search.h"
#endif

/* Ignore the case of ASCII letters in CSS keywords and language tags. Proof: values; no-tables; separate */
int same_letters(const char *a, const char *b, size_t n)
PROMISE(
	needs(n <= 512 && object(a, n) && object(b, n))
	writes()
	SVG_COMPARED(a, b, n)
);
static inline int
skip_letters(Text *t, const char *word, size_t n)
PROMISE(
	needs(TEXT(t) && n <= 64 && object(word, n))
	writes(t->at)
	gives(t->at == before(t->at) + (returned ? n : 0) && t->at <= t->length)
)
{
	if (REST(t) < n || !same_letters(t->data + t->at, word, n))
		return 0;
	t->at += n;
	return 1;
}
#define SKIP_LETTERS(t, word) skip_letters(t, word, sizeof(word) - 1)

/* For tables of names */
typedef struct {
	char text[15];
	uint8_t length : 4;
} Word;
#define WORD(s) { s, sizeof(s) - 1 }
