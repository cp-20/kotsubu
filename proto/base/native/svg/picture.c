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
PROMISE(
	needs(TEXT(t))
	writes(t->at)
	gives(MOVES_ON(t) && returned >= -1 && returned <= UINT8_MAX && (returned < 0 || t->at > before(t->at)))
)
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
PROMISE(
	needs(TEXT(t) && object(to, t->length - t->at) && object(length, sizeof(size_t)))
	writes(t->at, *length, whole(to))
	gives(!returned || *length <= t->length - before(t->at))
)
{
	uint32_t bits = 0;
	int count = 0, c;
	size_t at = 0;
	while ((c = next_byte(t)) >= 0 && c != '=')
	LOOP(
		writes(c, bits, count, at, t->at, whole(to))
		keeps(READING(t) && count >= 0 && count < 8 && at <= t->at - entered(t->at))
		lessens(REST(t))
	)
	{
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
	LOOP(writes(c, t->at) keeps(READING(t) && c >= -1) lessens(REST(t) + (c >= 0)))
		if (c != '=' && !is_space(c))
			return 0;
	/* A single character isn't enough for a byte. */
	return count != 6;
}

/* The data of a URL. There is place for as many bytes as it has characters. */
static int
read_data(Text t, uint8_t *to, size_t *length)
PROMISE(
	needs(t.at <= t.length && t.length <= MOST_TEXT && object(t.data, t.length))
	needs(object(to, t.length - t.at) && object(length, sizeof(size_t)))
	writes(*length, whole(to))
	gives(!returned || *length <= t.length - t.at)
)
{
	skip_spaces(&t);
	size_t comma = t.at;
	while (comma < t.length && t.data[comma] != ',')
	COUNTS(comma, t.length)
		comma++;
	if (comma == t.length || t.data[t.at] == '#')
		return 0;
	size_t end = comma;
	while (end > t.at && is_space((uint8_t) t.data[end - 1]))
	LOOP(writes(end) keeps(end >= t.at && end <= comma) lessens(end))
		end--;
	static const char name[] = "base64";
	const size_t n = sizeof(name) - 1;
	int coded = end - t.at > n;
	for (size_t i = 0; coded && i < n; i++)
	COUNTS(i, n, coded)
		coded = (t.data[end - n + i] | 32) == (name[i] | 32);
	if (coded) {
		end -= n;
		while (end > t.at && is_space((uint8_t) t.data[end - 1]))
		LOOP(writes(end) keeps(end >= t.at && end <= comma) lessens(end))
			end--;
		coded = end > t.at && t.data[end - 1] == ';';
	}
	t.at = comma + 1;
	if (coded)
		return read_base64(&t, to, length);
	size_t at = 0;
	for (int c; (c = next_byte(&t)) >= 0;)
	LOOP(writes(c, at, t.at, whole(to)) keeps(READING(&t) && at <= t.at - entered(t.at)) lessens(REST(&t)))
		to[at++] = (uint8_t) c;
	*length = at;
	return 1;
}

/* ---- Sizes ---- */

/* These only read the size. Whether the rest of the file is valid turns out
 * later. */

static int
jpeg_size(const uint8_t *p, size_t n, int *w, int *h)
PROMISE(needs(n >= 4 && n <= MOST_TEXT && object(p, n) && object(w, sizeof(int)) && object(h, sizeof(int))) writes(*w, *h))
{
	int orientation = 0;
	for (size_t at = 2; n - at >= 4;)
	LOOP(writes(at, orientation, *w, *h) keeps(at >= 2 && at <= n) lessens(n - at))
	{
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
PROMISE(needs(n >= 12 && n <= MOST_TEXT && object(p, n) && object(w, sizeof(int)) && object(h, sizeof(int))) writes(*w, *h))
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
		for (size_t at = 12; n - at >= 8;)
		LOOP(writes(at, orientation) keeps(at >= 12 && at <= n) lessens(n - at))
		{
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
find_size(const uint8_t *f, size_t n, int *width, int *height)
PROMISE(
	needs(n <= MOST_TEXT && object(f, n) && object(width, sizeof(int)) && object(height, sizeof(int)))
	writes(*width, *height)
	gives(!returned || (*width > 0 && *height > 0))
)
{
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
	*width = orientation < 5 ? w : h;
	*height = orientation < 5 ? h : w;
	return orientation && w > 0 && h > 0;
}

/* How many scans a JPEG file has. Metadata can have a few more places that look like one. */
static uint32_t
count_scans(const uint8_t *f, size_t n)
PROMISE(needs(n <= MOST_TEXT && object(f, n)) writes())
{
	uint32_t scans = 0;
	if (n < 3 || memcmp(f, "\xff\xd8\xff", 3))
		return 0;
	for (size_t i = 1; i < n; i++)
	LOOP(writes(i, scans) keeps(i >= 1 && i <= n && scans < i) lessens(n - i))
		scans += f[i - 1] == 0xff && f[i] == 0xda;
	return scans;
}

/* What it takes to read the pixels of a picture */
static uint64_t
loading_price(const Embedded *e)
PROMISE(
	needs(object(e, sizeof(Embedded)) && e->length <= MOST_TEXT && e->width >= 0 && e->width <= 1 << 28 && e->height >= 0 && e->height <= 1 << 28)
	writes()
)
{
	/* No reader takes this many pixels. */
	const uint64_t pixels = (uint64_t) e->width * (uint64_t) e->height, most = (uint64_t) 1 << 32;
	return PRICE_PICTURE + (uint64_t) e->length * PRICE_BYTE + ((uint64_t) e->width + (uint64_t) e->height) * PRICE_LINE +
		(pixels < most ? pixels : most) * (uint64_t) (PRICE_LOADED + e->scans / SCANS_LOADED);
}

/* ---- Pictures ---- */

/* The URL of a picture in this node. It is empty if there is none. */
static Range
url_of(const Document *d, uint32_t node)
PROMISE(needs(TREE(d)) writes())
{
	const Node *n = node_at(d, node);
	const Attribute *a = n->kind == E_IMAGE || n->kind == E_FE_IMAGE ? find_attribute(d, n, A_HREF) : NULL;
	return a ? a->value : (Range) { 0, 0 };
}

/* Whether elements of this kind draw other ones, maybe several times */
static int
is_repeated(int kind)
{
	return kind == E_USE || kind == E_PATTERN || kind == E_MARKER || kind == E_MASK || kind == E_FE_IMAGE;
}

/* How many elements have a URL for a picture, how long all of them are, and
 * whether something in the document can be drawn several times */
static uint32_t
count_pictures(const Document *d, uint32_t *length, int *copies)
PROMISE(
	needs(TREE(d) && object(length, sizeof(uint32_t)) && object(copies, sizeof(int)))
	writes(*length, *copies)
	gives(returned <= d->count && *length <= d->length && (returned == 0 || *length >= 1))
)
{
	uint32_t count = 0;
	*length = 0;
	*copies = 0;
	for (uint32_t i = 0; i < d->count; i++)
	LOOP(
		writes(i, count, *length, *copies)
		keeps(count <= i && i <= d->count && *length <= d->length && (count == 0 || *length >= 1))
		lessens(d->count - i)
	)
	{
		const Text url = text_of(d, url_of(d, i));
		*copies |= is_repeated(node_at(d, i)->kind);
		/* An attribute belongs to one element, so there is never more than the
		 * text of the document. */
		if (url.at == url.length || url.length - url.at > d->length - *length)
			continue;
		*length += (uint32_t) (url.length - url.at);
		count++;
	}
	return count;
}

int
open_pictures(Pictures *p, const Document *d, Work *left)
{
	uint32_t length, used = 0;
	int copies;
	const uint32_t most = count_pictures(d, &length, &copies);
	*p = (Pictures) { .all = malloc(sizeof(Embedded) * (size_t) (most ? most : 1)), .files = malloc(length ? length : 1) };
	if (!p->all || !p->files || !spend(left, (uint64_t) length * PRICE_CHARACTER))
		return 0;
	p->length = length;
	for (uint32_t i = 0; i < d->count && p->count < most; i++)
	LOOP(
		writes(i, used, p->count, p->room, whole(p->all), whole(p->files))
		keeps(i <= d->count && used <= length && p->count <= most && p->room >= 0 && p->room <= MOST_USEFUL)
		lessens(d->count - i)
	)
	{
		const Text url = text_of(d, url_of(d, i));
		Embedded e = { .node = i, .at = used };
		size_t size;
		if (url.length - url.at > length - used || !read_data(url, p->files + used, &size) || !find_size(p->files + used, size, &e.width, &e.height))
			continue;
		e.length = (uint32_t) size;
		e.scans = count_scans(p->files + used, size);
		used += e.length;
		p->all[p->count++] = e;
		const int pixels = limited((double) e.width * e.height, MOST_USEFUL);
		p->room = copies && pixels > p->room ? pixels : p->room;
	}
	p->last = malloc(sizeof(uint32_t) * (size_t) (p->room ? p->room : 1));
	return p->last != NULL;
}

void
close_pictures(Pictures *p)
{
	free(p->all);
	free(p->files);
	free(p->last);
	*p = (Pictures) { 0 };
}

Embedded
find_picture(const Pictures *p, uint32_t node)
{
	uint32_t low = 0, high = p->count;
	while (low < high)
	LOOP(writes(low, high) keeps(low <= high && high <= p->count) lessens(high - low))
	{
		const uint32_t middle = low + (high - low) / 2;
		if (p->all[middle].node < node)
			low = middle + 1;
		else
			high = middle;
	}
	const Embedded none = { 0 };
	if (low >= p->count)
		return none;
	const Embedded e = p->all[low];
	return e.node == node && e.width > 0 && e.width <= 1 << 28 && e.height > 0 && e.height <= 1 << 28 ? e : none;
}

/* Read the pixels of a picture. Returns whether there are some. */
static int
load_picture(Scene *s, Embedded e, int across, int down, Picture *p)
PROMISE(
	needs(object(s, sizeof(Scene)) && PICTURES(&s->pictures) && object(p, sizeof(Picture)) && across >= 1 && down >= 1)
	needs(e.width >= 1 && e.width <= 1 << 28 && e.height >= 1 && e.height <= 1 << 28)
	writes(*p, s->work, s->status, heap)
	gives(returned ? DECODED(p) : p->pixels == NULL)
)
{
	const Pictures *all = &s->pictures;
	*p = (Picture) { .width = e.width, .height = e.height };
	if (e.at > all->length || e.length > all->length - e.at || !charge(s, loading_price(&e)))
		return 0;
	uint8_t *file = malloc(e.length ? e.length : 1);
	if (!file) {
		fail(s, 413);
		return 0;
	}
	memcpy(file, all->files + e.at, e.length);
	const int status = decode_picture(file, e.length, across, down, p);
	/* Only the reader knows this. */
	charge(s, (uint64_t) p->again * PRICE_CODES);
	/* Others can be shown without a picture that is damaged. */
	if (status == 413)
		fail(s, 413);
	if (status)
		return 0;
	make_multiplied(p->pixels, (size_t) (p->across * p->down));
	return 1;
}

/* Whether the pixels of a picture for a drawing with this size are left from
 * the last time */
static int
is_kept(const Scene *s, uint32_t node, int across, int down)
PROMISE(
	needs(object(s, sizeof(Scene)) && across >= 1 && across <= 1 << 28 && down >= 1 && down <= 1 << 28)
	writes()
	gives(!returned || (s->kept.across >= 1 && s->kept.down >= 1 && s->kept.across <= s->kept.area && s->kept.area <= s->pictures.room))
)
{
	const Kept *k = &s->kept;
	return k->node == node && across <= k->asked_across && down <= k->asked_down && 2 * across >= k->asked_across && 2 * down >= k->asked_down &&
		k->across >= 1 && k->down >= 1 && k->across <= k->area && k->area <= s->pictures.room;
}

/* Keep the pixels of a picture for the next time, if there is room for them.
 * There is none in documents that draw each picture once. */
static void
keep_picture(Scene *s, uint32_t node, int across, int down, const Picture *p)
PROMISE(
	needs(object(s, sizeof(Scene)) && object(p, sizeof(Picture)) && DECODED(p))
	needs(s->pictures.room >= 0 && s->pictures.room <= MOST_USEFUL && object(s->pictures.last, sizeof(uint32_t) * s->pictures.room))
	writes(s->kept, whole(s->pictures.last))
)
{
	const int area = p->across * p->down;
	if (area > s->pictures.room)
		return;
	memcpy(s->pictures.last, p->pixels, sizeof(uint32_t) * (size_t) area);
	s->kept = (Kept) { node, p->across, p->down, area, across, down };
}

/* How many pixels are useful for a picture that is drawn with this size */
static void
useful_size(const Embedded *p, double wide, double high, int *across, int *down)
PROMISE(
	needs(object(p, sizeof(Embedded)) && p->width >= 1 && p->height >= 1 && object(across, sizeof(int)) && object(down, sizeof(int)))
	writes(*across, *down)
	gives(*across >= 1 && *across <= p->width && *down >= 1 && *down <= p->height)
)
{
	const double w = p->width, h = p->height;
	double scale = fmin(1, fmax(wide / w, high / h));
	scale = fmin(scale, sqrt(MOST_USEFUL / (w * h)));
	/* Allow for rounding errors in the transform. */
	*across = 1 + limited(ceil(w * scale - 1 / 256.) - 1, p->width - 1);
	*down = 1 + limited(ceil(h * scale - 1 / 256.) - 1, p->height - 1);
}

/* Fit a picture into a box: `fit` leads from its places to those of the box,
 * and it covers the area `shown`. */
static void
fit_picture(const Scene *s, const Node *n, const Embedded *p, const Box *view, Transform *fit, Box *shown)
PROMISE(
	needs(GIVEN(s, n) && object(p, sizeof(Embedded)) && object(view, sizeof(Box)) && object(fit, sizeof(Transform)) && object(shown, sizeof(Box)))
	writes(*fit, *shown)
)
{
	const Box all = { 0, 0, p->width, p->height };
	*fit = fit_view_box(s, n, &all, view->right - view->left, view->bottom - view->top);
	fit->e += view->left;
	fit->f += view->top;
	/* The box is only filled as far as the picture gets, and never overfilled. */
	const Box moved = move_box(fit, &all);
	shown->left = fmax(moved.left, view->left);
	shown->top = fmax(moved.top, view->top);
	shown->right = fmin(moved.right, view->right);
	shown->bottom = fmin(moved.bottom, view->bottom);
}

/* Paint an ink into a box. */
static void
paint_box(Scene *s, Canvas *c, const Transform *m, const Box *shown, const Ink *ink)
PROMISE(
	needs(object(s, sizeof(Scene)) && object(m, sizeof(Transform)) && object(shown, sizeof(Box)) && INK(ink))
	needs_canvas(s, c)
	writes(s->work, s->status, heap, whole(s->brush.cells), whole(s->brush.row); CANVAS_STATE(c))
)
{
	Outline edge = { 0 };
	outline_box(&edge, shown->left, shown->top, shown->right - shown->left, shown->bottom - shown->top, 0, 0);
	if (edge.failed)
		fail(s, 413);
	else
		paint_shape(s, c, &(Shape) { .outline = &edge, .place = *m }, ink);
	close_outline(&edge);
}

static APART void
paint_picture(Scene *s, Canvas *c, Embedded p, const Place *here, const Transform *fit, const Box *shown)
PROMISE(
	needs(object(s, sizeof(Scene)) && PICTURES(&s->pictures) && object(here, sizeof(Place)) && object(here->style, sizeof(Style)))
	needs(object(fit, sizeof(Transform)) && object(shown, sizeof(Box)) && p.width >= 1 && p.width <= 1 << 28 && p.height >= 1 && p.height <= 1 << 28)
	needs_canvas(s, c)
	writes(CHANGES(s), heap, whole(s->brush.cells), whole(s->brush.row), whole(s->pictures.last); CANVAS_STATE(c))
	gives(s->depth == before(s->depth))
)
{
	const Transform to_picture = combine(&here->matrix, fit);
	const int sharp = here->style->all.sharp;
	int across, down;
	useful_size(&p, sharp ? p.width : p.width * scale_across(&to_picture), sharp ? p.height : p.height * scale_down(&to_picture), &across, &down);
	Picture own = { 0 };
	const Kept *k = &s->kept;
	const int kept = is_kept(s, p.node, across, down);
	if (!kept) {
		if (!load_picture(s, p, across, down, &own))
			return;
		keep_picture(s, p.node, across, down, &own);
	}
	Ink ink = {
		.kind = INK_PICTURE, .opacity = here->opacity, .smooth = sharp ? SMOOTH_NOT : SMOOTH_CUBIC,
		.pixels = kept ? s->pictures.last : own.pixels, .width = kept ? k->across : own.across, .height = kept ? k->down : own.down,
		.area = kept ? k->area : own.across * own.down,
	};
	const Transform scale = { (double) p.width / ink.width, 0, 0, (double) p.height / ink.height, 0, 0 };
	const Transform place = combine(&to_picture, &scale);
	if (invert(&place, &ink.place))
		paint_box(s, c, &here->matrix, shown, &ink);
	free(own.pixels);
}

void
draw_picture(Scene *s, Target *t, uint32_t number, const Place *here, const Box *view)
{
	const Embedded p = find_picture(&s->pictures, number);
	const double width = view->right - view->left, height = view->bottom - view->top;
	if (!p.width || !(width > 0 && height > 0 && width < 1e30 && height < 1e30))
		return;
	Transform fit;
	Box shown;
	fit_picture(s, node_at(s->document, number), &p, view, &fit, &shown);
	const Box moved = move_box(&here->matrix, &shown);
	if (!t->canvas) {
		add_box(&t->object, &moved);
		add_box(&t->drawn, &moved);
	} else if (here->style->all.visible && !no_area(common_area(area_of(&moved), t->canvas->open))) {
		paint_picture(s, t->canvas, p, here, &fit, &shown);
	}
}

void
draw_image(Scene *s, Target *t, uint32_t number, const Place *here)
{
	const Node *n = node_at(s->document, number);
	const Embedded p = find_picture(&s->pictures, number);
	if (!p.width)
		return;
	double x = 0, y = 0, w = p.width, h = p.height;
	find_length(s, here, n, A_X, ACROSS, &x);
	find_length(s, here, n, A_Y, DOWN, &y);
	const int wide = find_length(s, here, n, A_WIDTH, ACROSS, &w), high = find_length(s, here, n, A_HEIGHT, DOWN, &h);
	/* The other side follows from the proportions. */
	if (wide && !high)
		h = w * p.height / p.width;
	if (high && !wide)
		w = h * p.width / p.height;
	draw_picture(s, t, number, here, &(Box) { x, y, x + w, y + h });
}
