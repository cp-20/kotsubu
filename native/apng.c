/* Animated PNG files. Each frame has a rectangle with the same kind of pixels
 * as a still picture, so it becomes a PNG file of its own for the usual
 * readers. See https://www.w3.org/TR/png-3/#apng-frame-based-animation */
#include "animation.h"
#include <stdlib.h>
#include <string.h>
#include "checksums.h"
#include "codec.h"
#include "over.h"
#include "png-chunks.h"

/* Chunks which every frame needs, unless there is a profile for all of them. That one
 * replaces the gamma value, too. */
static const uint32_t kinds[KEPT] = { ICCP, GAMA, SRGB, PLTE, TRNS };
/* The signature and the first chunk, and a file without any data */
enum { HEADER = 8 + EMPTY_CHUNK + 13, EMPTY_FILE = HEADER + EMPTY_CHUNK + EMPTY_CHUNK };
/* What happens to a frame at its end */
enum { KEEP, BACKGROUND, PREVIOUS };
/* A millisecond has this many ticks. Even if each time is rounded to a tick, a
 * million of them add up to an error of no more than 1/32 ms. */
enum { TICKS = 1 << 24 };

/* What a proof has to know about the file, and about the canvas with the
 * rectangle of the last frame */
#define SOURCE(a) (object(a, sizeof(Animation)) && (a)->size >= 8 && (a)->size <= MOST_FILE && object((a)->data, (a)->size) && \
	(a)->png.at <= (a)->size && (a)->png.front <= (a)->size)
#define FITS(a, r) ((r).x >= 0 && (r).y >= 0 && (r).w >= 0 && (r).h >= 0 && (r).x <= (a)->w - (r).w && (r).y <= (a)->h - (r).h)
#define CANVAS(a) ((a)->w >= 1 && (a)->w <= 8192 && (a)->h >= 1 && (a)->h <= 8192 && (a)->w * (a)->h <= MOST_RARE_PIXELS && \
	object((a)->canvas, sizeof(uint32_t) * ((a)->w * (a)->h)) && FITS(a, (a)->last))
#define BELOW(a) ((a)->png.before ? object((a)->png.before, sizeof(uint32_t) * ((a)->w * (a)->h)) : (a)->gone != PREVIOUS)
#define ON_TIME(a) ((a)->png.late >= -TICKS / 2 && (a)->png.late < TICKS / 2)

/* ---- Chunks ---- */

typedef struct {
	uint32_t type, n;
	size_t at;                   /* of its data */
} Chunk;

/* Read the next chunk. Returns whether there is a valid one. */
static int
next_chunk(Animation *a, Chunk *c)
PROMISE(
	needs(SOURCE(a) && object(c, sizeof(Chunk)))
	writes(a->png.at, *c)
	gives(a->png.at >= before(a->png.at) && a->png.at <= a->size)
	gives(!returned || (c->at == before(a->png.at) + 8 && c->at <= a->size && c->n <= a->size - c->at && a->png.at == c->at + c->n + 4))
)
{
	const size_t at = a->png.at, size = chunk_size(a->data, a->size, at);
	if (!size || !chunk_matches(a->data + at, size))
		return 0;
	*c = (Chunk) { chunk_type(a->data + at), size - EMPTY_CHUNK, at + 8 };
	a->png.at += size;
	return 1;
}

static int
read_control(Animation *a, const Chunk *c)
PROMISE(
	needs(SOURCE(a) && object(c, sizeof(Chunk)) && c->at <= a->size && c->n <= a->size - c->at)
	writes(a->frames, a->plays)
)
{
	const uint32_t frames = c->n == 8 ? big32(a->data + c->at) : 0;
	if (!frames || a->frames)
		return 0;
	/* No limit is as high as this. */
	a->frames = frames < 1 << 30 ? frames : 1 << 30;
	a->plays = big32(a->data + c->at + 4);
	return 1;
}

/* Read everything in front of the first image data. All frames need it, also what
 * stands behind the first frame control. */
static int
read_start(Animation *a, uint32_t *w, uint32_t *h)
PROMISE(
	needs(SOURCE(a) && object(w, sizeof(*w)) && object(h, sizeof(*h)))
	writes(a->png.at, a->png.front, bytes(a->png.kept, sizeof(a->png.kept)), a->frames, a->plays, *w, *h)
	gives(!returned || (a->size >= HEADER && a->png.at <= a->size && a->png.front <= a->size))
)
{
	Chunk c;
	size_t control = 0;
	a->png.at = 8;
	a->png.front = 0;
	a->frames = 0;
	if (!next_chunk(a, &c) || c.type != IHDR || c.n != 13)
		return 0;
	*w = big32(a->data + c.at);
	*h = big32(a->data + c.at + 4);
	for (;;)
	LOOP(
		writes(c, control, a->png.at, a->png.front, bytes(a->png.kept, sizeof(a->png.kept)), a->frames, a->plays)
		keeps(a->png.at >= HEADER && a->png.at <= a->size && control <= a->size && a->png.front <= a->png.at)
		lessens(a->size - a->png.at)
	)
	{
		const size_t at = a->png.at;
		if (!next_chunk(a, &c))
			return 0;
		if (c.type == ACTL && !read_control(a, &c))
			return 0;
		int i = 0;
		while (i < KEPT && kinds[i] != c.type)
		COUNTS(i, KEPT)
			i++;
		if (i < KEPT) {
			if (a->png.kept[i])
				return 0;
			a->png.kept[i] = at;
			a->png.front += a->png.at - at;
		}
		if (c.type == FCTL && !control)
			control = at;
		/* If there is no control, this is a still picture and not a frame. */
		if (c.type == IDAT) {
			a->png.at = control ? control : at;
			return a->frames > 0;
		}
	}
}

/* ---- Files for the reader of still pictures ---- */

/* The size of all data of a frame, or 0 if it is damaged. This goes on to the
 * chunk behind it. */
static size_t
data_size(Animation *a, int still)
PROMISE(
	needs(SOURCE(a))
	writes(a->png.at, a->png.number)
	gives(a->png.at >= before(a->png.at) && a->png.at <= a->size && returned <= a->size)
)
{
	size_t size = 0;
	for (;;)
	LOOP(
		writes(size, a->png.at, a->png.number)
		keeps(a->png.at >= entered(a->png.at) && a->png.at <= a->size && size <= a->png.at)
		lessens(a->size - a->png.at)
	)
	{
		const size_t at = a->png.at;
		Chunk c;
		if (!next_chunk(a, &c))
			return 0;
		if (c.type == FCTL || c.type == IEND) {
			a->png.at = at;
			return size;
		}
		if (c.type == FDAT) {
			if (still || c.n < 4 || big32(a->data + c.at) != a->png.number++)
				return 0;
			size += c.n - 4;
		} else if (c.type == IDAT) {
			/* Only the first frame can have the data of the still picture. */
			if (!still)
				return 0;
			size += c.n;
		}
	}
}

typedef struct {
	uint8_t *data;
	size_t length, room;
} File;

#define FILE_OF(f) (object(f, sizeof(File)) && (f)->room <= 1 << 26 && (f)->length <= (f)->room && object((f)->data, (f)->room))

/* Add bytes, if there is room for them. */
static void
put(File *f, const uint8_t *from, size_t n)
PROMISE(
	needs(FILE_OF(f) && n <= 1 << 26 && object(from, n))
	writes(f->length, whole(f->data))
	gives(f->length >= before(f->length) && f->length <= f->room)
)
{
	if (n > f->room - f->length)
		return;
	memcpy(f->data + f->length, from, n);
	f->length += n;
}

/* Begin a chunk, and end it with its checksum once its data is there. */
static size_t
begin_chunk(File *f, uint32_t type, uint32_t n)
{
	uint8_t head[8];
	const size_t start = f->length;
	put_big32(head, n);
	put_big32(head + 4, type);
	put(f, head, 8);
	return start;
}

static void
end_chunk(File *f, size_t start)
PROMISE(
	needs(FILE_OF(f))
	writes(f->length, whole(f->data))
	gives(f->length >= before(f->length) && f->length <= f->room)
)
{
	uint8_t sum[4];
	if (f->length < 4 || start > f->length - 4)
		return;
	put_big32(sum, crc_of(0, f->data + start + 4, f->length - start - 4));
	put(f, sum, 4);
}

/* Add the signature, and a header which ends with the given depth, type and three
 * other bytes. */
static void
put_header(File *f, int w, int h, const uint8_t kind[5])
PROMISE(
	needs(FILE_OF(f) && object(kind, 5))
	writes(f->length, whole(f->data))
	gives(f->length >= before(f->length) && f->length <= f->room)
)
{
	static const uint8_t signature[8] = { 0x89, 'P', 'N', 'G', '\r', '\n', 0x1a, '\n' };
	uint8_t sides[8];
	put(f, signature, 8);
	const size_t start = begin_chunk(f, IHDR, 13);
	put_big32(sides, w);
	put_big32(sides + 4, h);
	put(f, sides, 8);
	put(f, kind, 5);
	end_chunk(f, start);
}

/* Add the data of all chunks from one place to another. */
static void
put_data(const Animation *a, File *f, size_t at, size_t end)
PROMISE(
	needs(SOURCE(a) && FILE_OF(f) && end <= a->size)
	writes(f->length, whole(f->data))
	gives(f->length >= before(f->length) && f->length <= f->room)
)
{
	while (at < end)
	LOOP(
		writes(at, f->length, whole(f->data))
		keeps(at <= a->size && f->length >= entered(f->length) && f->length <= f->room)
		lessens(a->size - at)
	)
	{
		const size_t size = chunk_size(a->data, a->size, at);
		if (!size)
			return;
		const uint32_t type = chunk_type(a->data + at);
		const size_t number = type == FDAT ? 4 : 0;
		if ((type == FDAT || type == IDAT) && size >= EMPTY_CHUNK + number)
			put(f, a->data + at + 8 + number, size - EMPTY_CHUNK - number);
		at += size;
	}
}

/* The size of a chunk that the file of a frame gets, or 0 */
static size_t
kept_size(const Animation *a, int i)
{
	return a->png.kept[i] ? chunk_size(a->data, a->size, a->png.kept[i]) : 0;
}

/* The files of the frames don't need this chunk any more. It is a part of `front`, which
 * the prover doesn't know. */
static void
leave_out(Animation *a, int i)
PROMISE(
	needs(SOURCE(a) && i >= 0 && i < KEPT)
	writes(a->png.front, bytes(a->png.kept, sizeof(a->png.kept)))
	gives(a->png.front <= before(a->png.front))
)
{
	const size_t size = kept_size(a, i);
	if (size <= a->png.front) {
		a->png.front -= size;
		a->png.kept[i] = 0;
	}
}

/* Make the file of a frame, with the data in the chunks from `at` to the next one. It has
 * parts of the whole file, so it isn't much larger. */
static uint8_t *
still_file(const Animation *a, size_t at, Rect r, size_t size, size_t *length)
PROMISE(
	needs(SOURCE(a) && a->size >= HEADER && size <= a->size - a->png.front && object(length, sizeof(*length)))
	needs(heap_now <= heap_most && heap_most < 1ull << 48)
	writes(*length, heap)
	gives(returned == NULL || (object(returned, *length) && *length <= a->size + EMPTY_FILE))
	gives(heap_now <= before(heap_now) + a->size + EMPTY_FILE && heap_most <= before(heap_most) + a->size + EMPTY_FILE)
)
{
	File f = { .room = EMPTY_FILE + a->png.front + size };
	if (!(f.data = malloc(f.room)))
		return NULL;
	put_header(&f, r.w, r.h, a->data + 24);
	for (int i = 0; i < KEPT; i++)
	LOOP(
		writes(i, f.length, whole(f.data))
		keeps(i >= 0 && i <= KEPT && f.length <= f.room)
		lessens(KEPT - i)
	)
	{
		const size_t n = kept_size(a, i);
		if (n)
			put(&f, a->data + a->png.kept[i], n);
	}
	const size_t start = begin_chunk(&f, IDAT, size);
	put_data(a, &f, at, a->png.at);
	end_chunk(&f, start);
	end_chunk(&f, begin_chunk(&f, IEND, 0));
	*length = f.length;
	return f.data;
}

/* Find the color profile, by reading a file which has it and a transparent pixel. This
 * comes first because the profile stays, but everything for a frame is free again. */
static int
read_profile(Animation *a)
PROMISE(
	needs(SOURCE(a) && a->size >= HEADER && a->profile.bytes == NULL && a->profile.size == 0)
	writes(a->profile, a->png.front, bytes(a->png.kept, sizeof(a->png.kept)), heap)
	gives(PROFILE(a->profile) && a->png.front <= before(a->png.front))
)
{
	static const uint8_t kind[5] = { 8, 6 }, pixel[] = { 0x78, 1, 1, 5, 0, 0xfa, 0xff, 0, 0, 0, 0, 0, 0, 5, 0, 1 };
	const size_t size = kept_size(a, 0);
	/* Without the second bit, the type is gray. Its profiles don't fit to the output. */
	if (!size || !(a->data[25] & 2))
		return 0;
	File f = { .room = HEADER + size + EMPTY_CHUNK + sizeof(pixel) + EMPTY_CHUNK };
	if (!(f.data = malloc(f.room)))
		return 413;
	put_header(&f, 1, 1, kind);
	put(&f, a->data + a->png.kept[0], size);
	const size_t start = begin_chunk(&f, IDAT, sizeof(pixel));
	put(&f, pixel, sizeof(pixel));
	end_chunk(&f, start);
	end_chunk(&f, begin_chunk(&f, IEND, 0));
	Image still = { .src = f.data, .len = f.length, .frames = 1 };
	const int status = read_png(&still);
	free_source(&still);
	free_frame(&still);
	a->profile = still.profile;
	if (a->profile.size) {
		leave_out(a, 0);
		leave_out(a, 1);
	}
	return status;
}

int
apng_open(Animation *a, const uint8_t *data, size_t size, int rgba)
PROMISE(
	needs(object(a, sizeof(Animation)) && size <= 1 << 28 && object(data, size))
	writes(*a, heap)
	gives(a->size == size && a->png.before == NULL && ON_TIME(a) && PROFILE(a->profile) && a->index == 0 && a->gone == KEEP)
	gives(returned || (size >= HEADER && a->size <= MOST_FILE && a->png.at <= size && a->png.front <= size && CANVAS(a)))
)
{
	*a = (Animation) { .data = data, .size = size, .rgba = rgba };
	uint32_t w, h;
	if (size < 8 || size > MOST_FILE || !read_start(a, &w, &h))
		return 422;
	if (w > 8192 || h > 8192 || !acceptable(w, h, MOST_RARE_PIXELS))
		return 413;
	a->w = w;
	a->h = h;
	const int orientation = png_orientation(data, size), status = read_profile(a);
	a->orientation = orientation ? orientation : 1;
	if (status)
		return status;
	a->canvas = calloc((size_t) w * h, 4);
	return a->canvas ? 0 : 413;
}

void
apng_close(Animation *a)
PROMISE(
	needs(object(a, sizeof(Animation)) && (a->canvas ? CANVAS(a) && BELOW(a) : a->png.before == NULL) && PROFILE(a->profile))
	writes(*a, heap)
	frees(a->canvas, a->png.before, a->profile.bytes)
)
{
	profile_free(&a->profile);
	free(a->png.before);
	free(a->canvas);
	*a = (Animation) { 0 };
}

/* ---- The canvas ---- */

/* The rows of a rectangle in the canvas. `at` is the first pixel of each one. */
#define ROWS(a, r, at) (int at = (r).y * (a)->w + (r).x, rows = (r).h, last = (a)->w * (a)->h - (r).w; rows > 0 && at <= last; \
	rows--, at += (a)->w)

static void
draw_frame(const Animation *a, const uint32_t *in, Rect r, int blend)
PROMISE(
	needs(object(a, sizeof(Animation)) && CANVAS(a) && FITS(a, r) && PRODUCT(r.h, r.w) <= 1 << 26 && object(in, 4 * PRODUCT(r.h, r.w)))
	writes(whole(a->canvas))
)
{
	int from = 0;
	const int count = product(r.h, r.w);
	for ROWS(a, r, at)
	LOOP(
		writes(rows, at, from, whole(a->canvas))
		keeps(rows <= r.h && at >= 0 && at <= last + a->w && from >= 0 && from <= count)
		lessens(rows)
	)
	{
		if (from > count - r.w)
			break;
		for (int x = 0; x < r.w; x++)
		COUNTS(x, r.w, whole(a->canvas))
		{
			uint32_t p = in[from + x], *const out = a->canvas + at + x;
			if (a->rgba)
				p = (p & 0xff00ff00) | (p >> 16 & 255) | (p & 255) << 16;
			*out = blend && p >> 24 != 255 ? over(p, *out) : p;
		}
		from += r.w;
	}
}

/* Take the last frame away, if it doesn't stay. */
static void
remove_last(Animation *a)
PROMISE(
	needs(object(a, sizeof(Animation)) && CANVAS(a) && BELOW(a))
	writes(whole(a->canvas), a->gone)
	gives(a->gone == KEEP)
)
{
	const Rect r = a->last;
	const int room = a->w * a->h, clear = a->gone == BACKGROUND;
	int from = 0;
	if (clear || a->gone == PREVIOUS)
		for ROWS(a, r, at)
		LOOP(
			writes(rows, at, from, whole(a->canvas))
			keeps(rows <= r.h && at >= 0 && at <= last + a->w && from >= 0 && from <= room)
			lessens(rows)
		)
		{
			if (clear)
				memset(a->canvas + at, 0, sizeof(uint32_t) * r.w);
			else if (from <= room - r.w) {
				memcpy(a->canvas + at, a->png.before + from, sizeof(uint32_t) * r.w);
				from += r.w;
			}
		}
	a->gone = KEEP;
}

/* Keep what will be below the next frame. */
static void
save(const Animation *a, Rect r)
PROMISE(
	needs(object(a, sizeof(Animation)) && CANVAS(a) && a->png.before && BELOW(a) && FITS(a, r) && r.w >= 1)
	writes(whole(a->png.before))
)
{
	const int room = a->w * a->h;
	int to = 0;
	for ROWS(a, r, at)
	LOOP(
		writes(rows, at, to, whole(a->png.before))
		keeps(rows <= r.h && at >= 0 && at <= last + a->w && to >= 0 && to <= room)
		lessens(rows)
	)
	{
		if (to > room - r.w)
			break;
		memcpy(a->png.before + to, a->canvas + at, sizeof(uint32_t) * r.w);
		to += r.w;
	}
}

/* ---- Frames ---- */

typedef struct {
	Rect rect;
	int still, gone, blend;
	int64_t ticks;               /* the time */
} Frame;

/* Find the control chunk of the next frame. */
static int
read_frame(Animation *a, Frame *f)
PROMISE(
	needs(SOURCE(a) && object(f, sizeof(Frame)) && a->w >= 1 && a->h >= 1)
	writes(a->png.at, a->png.number, *f)
	gives(a->png.at >= before(a->png.at) && a->png.at <= a->size)
	gives(!returned || (FITS(a, f->rect) && f->rect.w >= 1 && f->rect.h >= 1 && f->ticks >= 0 && f->ticks < 1ll << 51))
)
{
	/* The still picture isn't a frame if its data is in front of this. */
	Chunk c = { 0 };
	f->still = !a->index;
	while (c.type != FCTL)
	LOOP(
		writes(c, a->png.at, f->still)
		keeps(a->png.at >= entered(a->png.at) && a->png.at <= a->size)
		keeps(c.type != FCTL || (c.at <= a->size && c.n <= a->size - c.at))
		lessens(a->size - a->png.at)
	)
	{
		if (!next_chunk(a, &c) || c.type == IEND)
			return 0;
		f->still &= c.type != IDAT;
	}
	if (c.n != 26)
		return 0;
	const uint8_t *const p = a->data + c.at;
	const uint32_t w = big32(p + 4), h = big32(p + 8), x = big32(p + 12), y = big32(p + 16), across = a->w, down = a->h;
	const unsigned time = big16(p + 20), unit = big16(p + 22);
	if (big32(p) != a->png.number++ || !w || w > across || x > across - w || !h || h > down || y > down - h ||
		p[24] > PREVIOUS || p[25] > 1 || (f->still && (w != across || h != down)))
		return 0;
	f->rect = (Rect) { x, y, w, h };
	f->gone = p[24];
	f->blend = p[25];
	/* The unit is a part of a second. */
	const int parts = unit ? unit : 100;
	f->ticks = (2000LL * TICKS * time + parts) / (2 * parts);
	return 1;
}

static int
read_end(Animation *a)
PROMISE(needs(SOURCE(a)) writes(a->png.at) gives(a->png.at <= a->size))
{
	Chunk c = { 0 };
	while (c.type != IEND)
	LOOP(writes(c, a->png.at) keeps(a->png.at <= a->size) lessens(a->size - a->png.at))
		if (!next_chunk(a, &c))
			return 0;
	return 1;
}

int
apng_next(Animation *a, int *duration)
PROMISE(
	needs(SOURCE(a) && a->size >= HEADER && ON_TIME(a) && CANVAS(a) && BELOW(a) && object(duration, sizeof(*duration)) && heap_known)
	writes(a->png.at, a->png.number, pointer(a->png.before), a->png.late, a->index, a->gone, a->last, *duration)
	writes(whole(a->canvas), heap)
	writes(a->png.before != NULL: whole(a->png.before))
	gives(a->png.at <= a->size && ON_TIME(a) && FITS(a, a->last))
	gives(points(a->png.before, before(a->png.before)) || object(a->png.before, sizeof(uint32_t) * (a->w * a->h)))
	gives(returned || a->png.before || a->gone != PREVIOUS)
)
{
	Frame f;
	if (a->index >= a->frames || !read_frame(a, &f))
		return 422;
	/* This gets its memory before the blocks of a single frame, which are all free again
	 * at its end. So they always find the same place. */
	if (f.gone == PREVIOUS && !a->png.before && !(a->png.before = malloc(sizeof(uint32_t) * a->w * a->h)))
		return 413;
	const size_t at = a->png.at, size = data_size(a, f.still);
	/* The data and the chunks for all frames are different parts of the file. */
	if (!size || size > a->size - a->png.front)
		return 422;
	Image still = { .frames = 1 };
	still.src = still_file(a, at, f.rect, size, &still.len);
	int status = still.src ? read_png(&still) : 413;
	free_source(&still);
	profile_free(&still.profile);
	if (!status && (still.width != f.rect.w || still.height != f.rect.h))
		status = 422;
	remove_last(a);
	(void) picture_size(f.rect.w, f.rect.h);
	exchanged(f.rect.w, f.rect.h);
	if (!status && f.gone == PREVIOUS)
		save(a, f.rect);
	if (!status)
		draw_frame(a, (const uint32_t *) still.frame, f.rect, f.blend);
	free_frame(&still);
	a->last = f.rect;
	a->gone = status ? KEEP : f.gone;
	a->index++;
	/* Don't add up what is lost by rounding. */
	a->png.late += f.ticks;
	const int64_t ms = (a->png.late + TICKS / 2) >> 24;
	*duration = ms < 0xffffff ? ms : 0xffffff;
	a->png.late -= ms * TICKS;
	return status ? status : a->index < a->frames || read_end(a) ? 0 : 422;
}
