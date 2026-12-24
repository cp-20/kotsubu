#include "picture.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include "../exif.h"
#include "../png-chunks.h"
#include "scene.h"

/* ---- URLs ---- */

/* The next byte of a URL, where "%20" stands for a space. -1 at the end */
static inline int
next_byte(Text *t)
{
	int c = next_of(t);
	if (c < 0 || c == '#')
		return -1;
	t->at++;
	if (c != '%' || t->length - t->at < 2)
		return c;
	const int high = hex_digit(t->data[t->at]), low = hex_digit(t->data[t->at + 1]);
	if (high < 0 || low < 0)
		return c;
	t->at += 2;
	return high << 4 | low;
}

/* What a character of base64 stands for, or -1 */
static inline int
six_bits(int c)
{
	if (is_letter(c))
		return c >= 'a' ? c - 'a' + 26 : c - 'A';
	return is_digit(c) ? c - '0' + 52 : c == '+' ? 62 : c == '/' ? 63 : -1;
}

/* Returns whether everything was valid. */
static int
read_base64(Text *t, uint8_t *to, size_t *length)
{
	uint32_t bits = 0;
	int count = 0, c;
	size_t at = 0;
	while ((c = next_byte(t)) >= 0 && c != '=') {
		if (is_space(c) || c == '\f')
			continue;
		const int more = six_bits(c);
		if (more < 0)
			return 0;
		bits = bits << 6 | (uint32_t) more;
		count += 6;
		if (count >= 8) {
			count -= 8;
			to[at++] = (uint8_t) (bits >> count);
		}
	}
	*length = at;
	for (; c >= 0; c = next_byte(t))
		if (c != '=' && !is_space(c))
			return 0;
	/* A single character isn't enough for a byte. */
	return count != 6;
}

/* The data of the URL. No kind of it is longer than its text. */
static int
read_data(Picture *p, Text t)
{
	skip_spaces(&t);
	size_t comma = t.at;
	while (comma < t.length && t.data[comma] != ',')
		comma++;
	if (comma == t.length)
		return 0;
	size_t end = comma;
	while (end > t.at && is_space((uint8_t) t.data[end - 1]))
		end--;
	static const char name[] = "base64";
	const size_t n = sizeof(name) - 1;
	int coded = end - t.at > n;
	for (size_t i = 0; coded && i < n; i++)
		coded = (t.data[end - n + i] | 32) == (name[i] | 32);
	if (coded) {
		end -= n;
		while (end > t.at && is_space((uint8_t) t.data[end - 1]))
			end--;
		coded = end > t.at && t.data[end - 1] == ';';
	}
	t.at = comma + 1;
	p->file = malloc(t.length - t.at + 1);
	if (!p->file)
		return 0;
	if (coded)
		return read_base64(&t, p->file, &p->length);
	for (int c; (c = next_byte(&t)) >= 0;)
		p->file[p->length++] = (uint8_t) c;
	return 1;
}

/* ---- Sizes ---- */

/* These only read the size. Whether the rest of the file is valid turns out
 * later. */

static int
jpeg_size(const uint8_t *p, size_t n, int *w, int *h)
{
	int orientation = 0;
	for (size_t at = 2; n - at >= 4;) {
		if (p[at] != 0xff)
			return 0;
		const int marker = p[at + 1];
		if (marker == 0xff) {
			at++;
			continue;
		}
		/* These have no length. */
		if (marker == 1 || (marker >= 0xd0 && marker <= 0xd8)) {
			at += 2;
			continue;
		}
		const size_t length = big16(p + at + 2);
		if (length < 2 || length > n - at - 2)
			return 0;
		const uint8_t *segment = p + at + 4;
		/* The start of a frame, but not a table that has a number among them */
		if (marker >= 0xc0 && marker <= 0xcf && marker != 0xc4 && marker != 0xc8 && marker != 0xcc) {
			if (length < 7)
				return 0;
			*h = (int) big16(segment + 1);
			*w = (int) big16(segment + 3);
			return orientation ? orientation : 1;
		}
		if (marker == 0xda)
			return 0;
		if (marker == 0xe1 && !orientation && length >= 8 && !memcmp(segment, "Exif\0\0", 6))
			orientation = exif_orientation(segment, length - 2);
		at += length + 2;
	}
	return 0;
}

static int
webp_size(const uint8_t *p, size_t n, int *w, int *h)
{
	const uint8_t *chunk = p + 12;
	int orientation = 1;
	if (n < 30)
		return 0;
	if (!memcmp(chunk, "VP8 ", 4)) {
		*w = little16(p + 26) & 0x3fff;
		*h = little16(p + 28) & 0x3fff;
	} else if (!memcmp(chunk, "VP8L", 4)) {
		const uint32_t bits = little32(p + 21);
		*w = (int) (bits & 0x3fff) + 1;
		*h = (int) (bits >> 14 & 0x3fff) + 1;
	} else if (!memcmp(chunk, "VP8X", 4)) {
		*w = (int) (little32(p + 24) & 0xffffff) + 1;
		*h = (int) (little32(p + 26) >> 8) + 1;
		for (size_t at = 12; n - at >= 8;) {
			const size_t length = little32(p + at + 4);
			if (length > n - at - 8)
				break;
			if (!memcmp(p + at, "EXIF", 4))
				orientation = exif_orientation(p + at + 8, length);
			at += 8 + length;
			at += at & 1 && at < n;
		}
	} else {
		return 0;
	}
	return orientation;
}

/* Returns whether this is a picture. */
static int
find_size(Picture *p)
{
	const uint8_t *const f = p->file;
	const size_t n = p->length;
	int w = 0, h = 0, orientation = 0;
	if (n >= 26 && !memcmp(f, "\x89PNG\r\n\x1a\n", 8)) {
		const uint32_t wide = big32(f + 16), high = big32(f + 20);
		w = wide < 1 << 28 ? (int) wide : 0;
		h = high < 1 << 28 ? (int) high : 0;
		orientation = png_orientation(f, n);
		orientation += !orientation;
	} else if (n >= 13 && (!memcmp(f, "GIF87a", 6) || !memcmp(f, "GIF89a", 6))) {
		w = (int) little16(f + 6);
		h = (int) little16(f + 8);
		orientation = 1;
	} else if (n >= 4 && !memcmp(f, "\xff\xd8\xff", 3)) {
		orientation = jpeg_size(f, n, &w, &h);
	} else if (n >= 12 && !memcmp(f, "RIFF", 4) && !memcmp(f + 8, "WEBP", 4)) {
		orientation = webp_size(f, n, &w, &h);
	}
	p->width = orientation < 5 ? w : h;
	p->height = orientation < 5 ? h : w;
	return orientation && w > 0 && h > 0;
}

/* ---- Pictures ---- */

int
open_picture(Picture *p, Text url)
{
	*p = (Picture) { 0 };
	skip_spaces(&url);
	return next_of(&url) != '#' && read_data(p, url) && find_size(p);
}

int
load_picture(Picture *p, int across, int down)
{
	uint8_t *file = p->file;
	p->file = NULL;
	if (!file)
		return 500;
	p->asked_across = across;
	p->asked_down = down;
	const int status = decode_picture(file, p->length, across, down, p);
	if (!status)
		make_multiplied(p->pixels, (size_t) p->across * (size_t) p->down);
	return status;
}

void
close_picture(Picture *p)
{
	free(p->file);
	free(p->pixels);
	*p = (Picture) { 0 };
}

/* The picture that an element links to, or NULL. The scene keeps the last one,
 * because most elements are measured before they are drawn. */
static Picture *
picture_for(Scene *s, uint32_t number)
{
	if (s->shown == number)
		return s->picture.width ? &s->picture : NULL;
	const Attribute *a = find_attribute(s->document, node_at(s->document, number), A_HREF);
	close_picture(&s->picture);
	s->shown = number;
	if (!a || !charge(s, (uint64_t) a->value.length * PRICE_CHARACTER) || !open_picture(&s->picture, text_of(s->document, a->value)))
		close_picture(&s->picture);
	return s->picture.width ? &s->picture : NULL;
}

/* How many pixels are useful for a picture that is drawn with this size */
static void
useful_size(const Picture *p, double wide, double high, int *across, int *down)
{
	enum { MOST_PARTS = 1 << 21 };
	const double w = p->width, h = p->height;
	double scale = fmin(1, fmax(wide / w, high / h));
	scale = fmin(scale, sqrt(MOST_PARTS / (w * h)));
	/* Allow for rounding errors in the transform. */
	*across = 1 + limited(ceil(w * scale - 1 / 256.) - 1, p->width - 1);
	*down = 1 + limited(ceil(h * scale - 1 / 256.) - 1, p->height - 1);
}

APART void
draw_picture(Scene *s, Target *t, uint32_t number, const Place *here, const Box *view)
{
	const Node *n = node_at(s->document, number);
	Picture *p = picture_for(s, number);
	const double width = view->right - view->left, height = view->bottom - view->top;
	if (!p || !(width > 0 && height > 0 && width < 1e30 && height < 1e30))
		return;
	/* The box is only filled as far as the picture gets, and never overfilled. */
	const Box all = { 0, 0, p->width, p->height };
	Transform fit = fit_view_box(s, n, &all, width, height);
	fit.e += view->left;
	fit.f += view->top;
	Box shown = move_box(&fit, &all);
	shown.left = fmax(shown.left, view->left);
	shown.top = fmax(shown.top, view->top);
	shown.right = fmin(shown.right, view->right);
	shown.bottom = fmin(shown.bottom, view->bottom);
	if (!t->canvas) {
		const Box moved = move_box(&here->matrix, &shown);
		add_box(&t->object, &moved);
		add_box(&t->drawn, &moved);
		return;
	}
	Transform place = combine(&here->matrix, &fit);
	const Box moved = move_box(&here->matrix, &shown);
	if (!here->style->all.visible || no_area(common_area(area_of(&moved), t->canvas->open)))
		return;
	const int sharp = here->style->all.sharp;
	int across = p->width, down = p->height;
	useful_size(p, sharp ? across : across * scale_across(&place), sharp ? down : down * scale_down(&place), &across, &down);
	/* It may have been loaded for another copy with a different size. */
	if (!p->pixels || across > p->asked_across || down > p->asked_down || 2 * across < p->asked_across || 2 * down < p->asked_down) {
		if (!p->file) {
			s->shown = 0;
			p = picture_for(s, number);
		}
		const int status = p ? charge(s, (uint64_t) p->width * (uint64_t) p->height * PRICE_LOADED) ? load_picture(p, across, down) : 413 : 422;
		if (status == 413)
			fail(s, 413);
		if (status) {
			/* Others can be shown without a picture that is damaged. */
			close_picture(&s->picture);
			return;
		}
	}
	const Transform scale = { (double) p->width / p->across, 0, 0, (double) p->height / p->down, 0, 0 };
	place = combine(&place, &scale);
	Ink ink = {
		.kind = INK_PICTURE, .opacity = here->opacity, .smooth = sharp ? SMOOTH_NOT : SMOOTH_CUBIC,
		.pixels = p->pixels, .width = p->across, .height = p->down, .area = p->across * p->down,
	};
	Outline edge = { 0 };
	outline_box(&edge, shown.left, shown.top, shown.right - shown.left, shown.bottom - shown.top, 0, 0);
	if (edge.failed)
		fail(s, 413);
	else if (invert(&place, &ink.place))
		paint_shape(s, t->canvas, &(Shape) { .outline = &edge, .place = here->matrix }, &ink);
	close_outline(&edge);
}

void
draw_image(Scene *s, Target *t, uint32_t number, const Place *here)
{
	const Node *n = node_at(s->document, number);
	const Picture *p = picture_for(s, number);
	if (!p)
		return;
	double x = 0, y = 0, w = p->width, h = p->height;
	find_length(s, here, n, A_X, ACROSS, &x);
	find_length(s, here, n, A_Y, DOWN, &y);
	const int wide = find_length(s, here, n, A_WIDTH, ACROSS, &w), high = find_length(s, here, n, A_HEIGHT, DOWN, &h);
	/* The other side follows from the proportions. */
	if (wide && !high)
		h = w * p->height / p->width;
	if (high && !wide)
		w = h * p->width / p->height;
	draw_picture(s, t, number, here, &(Box) { x, y, x + w, y + h });
}
