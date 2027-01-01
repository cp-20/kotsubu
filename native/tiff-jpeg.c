#include <stdlib.h>
#include <string.h>
#include "bytes.h"
/* It looks into the reader for rows of samples. */
#define KNOWS_JPEG_READER
#include "jpeg-reader.h"

/* The reader for the rows of a strip or tile. The promises in tiff-jpeg.h need to know it here. */
struct TiffJpeg {
	JpegReader *reader;            /* of the current one, or NULL */
	const uint8_t *data;           /* it with its size */
	size_t size;
	uint8_t *owned;                /* an old tile as a JPEG file, or NULL */
	int next, rows;                /* those of the data, which can have fewer than the part */
	size_t bytes;                  /* of each */
};
/* In promises: the reader is behind its start, or there is none, and then all rows are empty. */
#define TIFF_JPEG(j) (object(j, sizeof(TiffJpeg)) && TIFF_JPEG_STAYS(j))
#define TIFF_JPEG_STAYS(j) (OWNED((j)->owned) && TIFF_JPEG_READY(j))
#define TIFF_JPEG_READY(j) ((j)->reader == NULL ? (j)->next >= 0 && (j)->rows == 0 : (j)->next >= 0 && (j)->rows <= MOST_SOURCE && \
	object((j)->reader, sizeof(JpegReader)) && READER_INPUT((j)->reader) && SAMPLES_READY((j)->reader) && (j)->bytes == SAMPLES_BYTES((j)->reader))
/* For the next row. This doesn't mention the block of an old tile, because the data is in there, and object() means different ones. */
#define TIFF_JPEG_ROWS(j) (object(j, sizeof(TiffJpeg)) && TIFF_JPEG_READY(j))
#define TIFF_JPEG_DATA(j) ((j)->reader == NULL || object((j)->data, (j)->size))
/* What changes with a row, and what goes away */
#define TIFF_JPEG_CHANGES(j) whole(j); (j)->reader != NULL: FIELDS((j)->reader, base, filled), whole((j)->reader->coefficients), whole((j)->reader->samples); \
	(j)->reader != NULL && (j)->reader->kept != NULL: whole((j)->reader->kept), whole((j)->reader->kept_input); \
	(j)->reader != NULL && (j)->reader->wide != NULL: whole((j)->reader->wide), whole((j)->reader->sums), whole((j)->reader->pixels)
#define TIFF_JPEG_FREES(j) (j)->owned; TIFF_JPEG_READER(j)
#define TIFF_JPEG_READER(j) (j)->reader != NULL: (j)->reader, (j)->reader->scan, (j)->reader->codes, (j)->reader->input, \
	(j)->reader->coefficients, (j)->reader->samples, (j)->reader->kept, (j)->reader->kept_codes, (j)->reader->kept_input, \
	(j)->reader->wide, (j)->reader->sums, (j)->reader->pixels
#define TIFF_JPEG_MEMORY(j) j != NULL: j, j->owned; j != NULL && TIFF_JPEG_READER(j)
#include "tiff-jpeg.h"
#include "tiff-rows.h"

enum { SOF0 = 0xc0, SOF1, SOF3 = 0xc3, DHT = 0xc4, RST0 = 0xd0, SOI = 0xd8, EOI, SOS, DQT, DRI = 0xdd, APP0 = 0xe0, APP1, APP14 = 0xee, COM = 0xfe };
enum { NO_TRANSFORM, FROM_YCC };
enum { MOST_PART_PIXELS = 1 << 18 };

/* ---- A file from its parts ---- */

/* The memory has room for all of it. If that was wrong, `full` would tell. */
typedef struct {
	uint8_t *out;
	size_t at, room;
	int full;
} Writer;

/* In promises: one with a buffer, and what changes */
#define WRITER(w) (object(w, sizeof(Writer)) && (w)->room <= 1 << 30 && (w)->at <= (w)->room && object((w)->out, (w)->room))
#define WRITES(w) (w)->at, (w)->full, whole((w)->out)

static void
write_bytes(Writer *w, const uint8_t *data, size_t n)
PROMISE(
	needs(WRITER(w) && n <= 1 << 28 && object(data, n))
	writes(WRITES(w))
	gives(w->at <= w->room && w->at >= before(w->at))
)
{
	if (n > w->room - w->at) {
		w->full = 1;
		return;
	}
	memcpy(w->out + w->at, data, n);
	w->at += n;
}

static void
put16(Writer *w, unsigned v)
{
	write_bytes(w, (const uint8_t[2]) { v >> 8, v }, 2);
}

static void
put_marker(Writer *w, int marker)
{
	put16(w, 0xff00 | marker);
}

/* What the reader can only know from the TIFF file: how to turn the picture, and what
 * three components mean */
static void
put_jpeg_start(Writer *w, const Tiff *t, int orientation, int transform)
PROMISE(
	needs(WRITER(w) && object(t, sizeof(Tiff)))
	writes(WRITES(w))
	gives(w->at <= w->room)
)
{
	static const uint8_t exif[24] = "Exif\0\0II*\0\x08\0\0\0\x01\0\x12\x01\x03\0\x01\0\0\0";
	put_marker(w, SOI);
	put_marker(w, APP1);
	put16(w, 2 + sizeof(exif) + 8);
	write_bytes(w, exif, sizeof(exif));
	write_bytes(w, (const uint8_t[8]) { orientation }, 8);
	if (tiff_step(t) != 3)
		return;
	put_marker(w, APP14);
	put16(w, 14);
	write_bytes(w, (const uint8_t[12]) { 'A', 'd', 'o', 'b', 'e', 0, 100, 0, 0, 0, 0, transform }, 12);
}
enum { START_ROOM = 128 };       /* also for a restart interval, and for the end */

static void
put_restart_interval(Writer *w, unsigned interval)
PROMISE(needs(WRITER(w)) writes(WRITES(w)) gives(w->at <= w->room))
{
	put_marker(w, DRI);
	put16(w, 4);
	put16(w, interval);
}

/* Copy a header, but with the size of the picture. */
static void
put_jpeg_frame(Writer *w, const uint8_t *frame, size_t size, int width, int height)
PROMISE(
	needs(WRITER(w) && size >= 9 && size <= 1 << 16 && object(frame, size))
	writes(WRITES(w))
	gives(w->at <= w->room)
)
{
	write_bytes(w, frame, 5);
	put16(w, height);
	put16(w, width);
	write_bytes(w, frame + 9, size - 9);
}

/* The next segment of a file */
typedef struct {
	size_t at, size;               /* with the marker */
	int marker;
} Segment;
#define SEGMENT(s) ((s)->at <= 1 << 28 && (s)->size >= 2 && (s)->size <= 65537)

static int
next_segment(const uint8_t *in, size_t size, size_t *at, Segment *s)
PROMISE(
	needs(size <= 1 << 28 && object(in, size) && object(at, sizeof(*at)) && *at <= size && object(s, sizeof(Segment)))
	writes(*at, *s)
	gives(*at <= size && *at >= before(*at) && (!returned || (*at > before(*at) && SEGMENT(s) && s->at + s->size == *at)))
)
{
	size_t i = *at;
	if (i >= size || in[i] != 0xff)
		return 0;
	while (i < size && in[i] == 0xff)
	LOOP(writes(i) keeps(i >= *at && i <= size) lessens(size - i))
		i++;
	if (i >= size)
		return 0;
	s->marker = in[i];
	s->at = i - 1;
	s->size = 2;
	if (s->marker != SOI && s->marker != EOI) {
		if (size - i < 3)
			return 0;
		s->size = 2 + big16(in + i + 1);
		if (s->size < 4 || s->size > size - s->at)
			return 0;
	}
	*at = s->at + s->size;
	return 1;
}

/* Copy the tables which all strips or tiles share. */
static void
put_shared_tables(Writer *w, const Tiff *t)
PROMISE(
	needs(WRITER(w) && TIFF_FILE(t) && TIFF_VALUES(t, t->tables))
	writes(WRITES(w))
	gives(w->at <= w->room)
)
{
	if (!t->tables.count)
		return;
	const uint8_t *const in = t->file + t->tables.at;
	size_t at = 0;
	Segment s;
	while (next_segment(in, t->tables.count, &at, &s) && s.marker != EOI)
	LOOP(writes(at, s, WRITES(w)) keeps(at <= t->tables.count && w->at <= w->room) lessens(t->tables.count - at))
		if (s.marker == DQT || s.marker == DHT)
			write_bytes(w, in + s.at, s.size);
}

/* What the segments in front of a scan say */
typedef struct {
	Segment frame, scan;
	size_t end;                    /* of the scan's segment */
	int interval;
	int w, h;
	int unit_w, unit_h;            /* the pixels of an MCU */
} Header;
#define FRAME_SIZE(components) (10 + 3 * (size_t) (components))
#define SCAN_SIZE(components) (8 + 2 * (size_t) (components))
enum { MOST_COMPONENTS = 4 };

/* In promises: all of these segments are there. */
#define HEADER(head, most, components) (HAS_FRAME(head, most, components) && (head)->scan.at <= (most) && \
	(head)->scan.size == SCAN_SIZE(components) && (head)->scan.size <= (most) - (head)->scan.at && (head)->end <= (most) && \
	(head)->interval >= 0 && (head)->interval <= 65535 && (head)->unit_w >= 1 && (head)->unit_h >= 1)
#define HAS_FRAME(head, most, components) ((head)->frame.at <= (most) && (head)->frame.size == FRAME_SIZE(components) && \
	(head)->frame.size <= (most) - (head)->frame.at && SMALL_UNITS(head) && (head)->w >= 0 && (head)->w <= 65535 && (head)->h >= 0 && (head)->h <= 65535)
#define SMALL_UNITS(head) ((head)->unit_w >= 0 && (head)->unit_w <= 120 && (head)->unit_h >= 0 && (head)->unit_h <= 120)
#define COMPONENTS_FIT(n) ((n) >= 1 && (n) <= MOST_COMPONENTS)

/* Read them, and copy the tables. Returns 415 for anything that is rare. */
static int
read_jpeg_header(Header *h, const uint8_t *in, size_t size, int components, Writer *tables)
PROMISE(
	needs(object(h, sizeof(Header)) && size <= 1 << 28 && object(in, size) && COMPONENTS_FIT(components))
	needs(WRITER(tables))
	writes(*h, WRITES(tables))
	gives(returned || HEADER(h, size, components))
	gives(tables->at <= tables->room && tables->at >= before(tables->at))
)
{
	*h = (Header) { 0 };
	size_t at = 0;
	Segment s;
	while (next_segment(in, size, &at, &s))
	LOOP(
		writes(at, s, *h, WRITES(tables))
		keeps(at <= size && h->interval >= 0 && h->interval <= 65535 && (h->frame.size == 0 || HAS_FRAME(h, size, components)))
		keeps(tables->at <= tables->room && tables->at >= entered(tables->at))
		lessens(size - at)
	)
	{
		const uint8_t *const data = in + s.at;
		switch (s.marker) {
		case SOI:
		case COM:
			break;
		case DQT:
		case DHT:
			write_bytes(tables, data, s.size);
			break;
		case DRI:
			if (s.size != 6)
				return 415;
			h->interval = big16(data + 4);
			break;
		case SOF0:
		case SOF1:
		case SOF3: {
			if (h->frame.size || s.size != FRAME_SIZE(components) || data[4] != 8 || data[9] != components)
				return 415;
			h->frame = s;
			h->h = big16(data + 5);
			h->w = big16(data + 7);
			h->unit_w = h->unit_h = 0;
			for (int i = 0; i < components; i++)
			LOOP(
				writes(i, h->unit_w, h->unit_h)
				keeps(i >= 0 && i <= components && h->unit_w >= 0 && h->unit_w <= 15 && h->unit_h >= 0 && h->unit_h <= 15)
				lessens(components - i)
			)
			{
				const int across = data[11 + 3 * i] >> 4, down = data[11 + 3 * i] & 15;
				h->unit_w = across > h->unit_w ? across : h->unit_w;
				h->unit_h = down > h->unit_h ? down : h->unit_h;
			}
			/* With one component, each block (each sample for lossless) is a unit. */
			const int block = s.marker == SOF3 ? 1 : 8;
			h->unit_w = components == 1 ? block : block * h->unit_w;
			h->unit_h = components == 1 ? block : block * h->unit_h;
			break;
		}
		case SOS:
			if (s.size != SCAN_SIZE(components) || data[4] != components || !h->frame.size || !h->unit_w || !h->unit_h)
				return 415;
			h->scan = s;
			h->end = at;
			return 0;
		default:
			if (s.marker < APP0 || s.marker >= APP0 + 16)
				return 415;
		}
	}
	return 415;
}

/* The end of a scan is in front of the last marker for the end of a file. */
static size_t
scan_end(const uint8_t *in, size_t size)
PROMISE(needs(size <= 1 << 28 && object(in, size)) writes() gives(returned <= size))
{
	size_t end = size;
	while (end >= 2 && !(in[end - 2] == 0xff && in[end - 1] == EOI))
	LOOP(writes(end) keeps(end <= size) lessens(end))
		end--;
	return end >= 2 ? end - 2 : 0;
}

/* Do these strips have the same frame and scan? Only their heights can differ. */
static int
same_header(const uint8_t *a, const Header *ha, const uint8_t *b, const Header *hb, int components)
{
	const uint8_t *const fa = a + ha->frame.at, *const fb = b + hb->frame.at;
	return !memcmp(fa, fb, 5) && !memcmp(fa + 7, fb + 7, FRAME_SIZE(components) - 7) &&
		!memcmp(a + ha->scan.at, b + hb->scan.at, SCAN_SIZE(components));
}

/* How much memory a file with all strips needs, or 0 if this doesn't work */
static size_t
strips_room(const Tiff *t)
PROMISE(needs(TIFF_FILE(t) && TIFF(t)) writes() gives(returned <= t->size + START_ROOM + 2 * MOST_SOURCE))
{
	size_t used = t->tables.count;
	for (int i = 0; i < t->rows; i++)
	LOOP(writes(i, used) keeps(i >= 0 && i <= t->rows && used <= t->size) lessens(t->rows - i))
	{
		size_t at, size;
		/* The sizes can be missing. */
		if (tiff_part(t, i, &at, &size) || size > t->size - used)
			return 0;
		used += size;
	}
	return START_ROOM + used + 2 * (size_t) t->rows;
}

/* Join all strips. This works if they consist of complete rows of MCUs, and share their tables. */
static int
join_strips(const Tiff *t, Writer *w)
PROMISE(
	needs(WRITER(w) && TIFF_FILE(t) && TIFF(t) && t->samples == t->channels)
	writes(WRITES(w))
	gives(w->at <= w->room)
)
{
	const int components = t->samples;
	put_jpeg_start(w, t, t->orientation, t->jpeg_ycc ? FROM_YCC : NO_TRANSFORM);
	put_shared_tables(w, t);
	Header first = { 0 };
	size_t first_at = 0;
	for (int i = 0, y = 0; y < t->h; i++, y += t->part_h)
	LOOP(
		writes(i, y, first, first_at, WRITES(w))
		keeps(i >= 0 && i <= y && y <= 1 << 21 && w->at <= w->room)
		keeps(i == 0 || (first_at <= t->size && HEADER(&first, t->size - first_at, components)))
		lessens(t->h + t->part_h - y)
	)
	{
		size_t at, size;
		if (tiff_part(t, i, &at, &size))
			return 415;
		const uint8_t *const in = t->file + at;
		const size_t tables = w->at, end = scan_end(in, size);
		Header h;
		if (read_jpeg_header(&h, in, end, components, w) || h.w != t->w || h.h < tiff_part_rows(t, y))
			return 415;
		if (!i) {
			first = h;
			first_at = at;
			if (t->rows > 1) {
				const uint64_t units = (t->w + h.unit_w - 1) / h.unit_w * (uint64_t) (t->part_h / h.unit_h);
				if (t->part_h % h.unit_h || units > 65535 || h.interval)
					return 415;
				put_restart_interval(w, units);
			}
			else if (h.interval)
				put_restart_interval(w, h.interval);
			put_jpeg_frame(w, in + h.frame.at, h.frame.size, t->w, t->h);
			write_bytes(w, in + h.scan.at, h.scan.size);
		}
		else {
			/* Tables for this strip only would change those of the others. */
			if (w->at != tables || h.interval || !same_header(t->file + first_at, &first, in, &h, components))
				return 415;
			put_marker(w, RST0 + (i - 1) % 8);
		}
		write_bytes(w, in + h.end, end - h.end);
	}
	put_marker(w, EOI);
	return w->full ? 415 : 0;
}

#ifdef CBMC
/* Any byte of a picture. Those that say where its file is stay. */
extern int any_picture_byte;
#define IS_OF_FILE(at) (((at) >= offsetof(Image, src) && (at) < offsetof(Image, src) + sizeof(const uint8_t *)) || \
	((at) >= offsetof(Image, len) && (at) < offsetof(Image, len) + sizeof(size_t)))
#endif

/* Everything that read_jpeg() can change, according to its promise. The proof doesn't let this forget anything. */
static void
take_picture(Image *img, const Image *from)
{
	img->source_w = from->source_w;
	img->source_h = from->source_h;
	img->transpose = from->transpose;
	img->orientation = from->orientation;
	img->part = from->part;
	img->cut = from->cut;
	img->general = from->general;
	img->again = from->again;
	img->resized = from->resized;
	img->mixed = from->mixed;
	img->whole_colors = from->whole_colors;
	img->shares = from->shares;
	img->width = from->width;
	img->height = from->height;
	img->pad_x = from->pad_x;
	img->pad_y = from->pad_y;
	img->kernel = from->kernel;
	img->frame = from->frame;
	img->planes = from->planes;
	img->scratch = from->scratch;
	img->filter = from->filter;
	img->profile = from->profile;
	only_proof(__CPROVER_assert(any_picture_byte < 0 || any_picture_byte >= sizeof(Image) || IS_OF_FILE(any_picture_byte) ||
		((const uint8_t *) img)[any_picture_byte] == ((const uint8_t *) from)[any_picture_byte], "it has all that the reader has changed");)
}

/* Let the reader for JPEG files read this one instead of the TIFF file. */
static int
read_as_file(Image *img, uint8_t *file, size_t size)
PROMISE(
	needs(object(img, sizeof(Image)) && RESULT_NONE(img) && size <= 1 << 30 && object(file, size))
	needs(PROFILE(img->profile))
	writes(STILL_CHANGES(img), img->mixed, img->whole_colors, img->shares, heap)
	gives(returned != 415 || RESULT_NOT_READ(img))
	STILL_READ(img)
	gives(missing(img->scratch))
)
{
	Image one = *img;
	one.src = file;
	one.len = size;
	const int status = read_jpeg(&one);
	if (status != 415) {
		take_picture(img, &one);
		return status;
	}
	resize_free(one.filter);
	free_frame(&one);
	if (!img->profile.size)
		profile_free(&one.profile);
	return 415;
}

/* Would a JPEG file with these samples have the same colors? */
static int
is_usual(const Tiff *t)
{
	return !t->planar && !t->alpha && !t->inverted && !TIFF_RANGED(t) && t->samples == t->channels &&
		(t->colors == TIFF_GRAY || t->colors == TIFF_RGB || t->colors == TIFF_CMYK);
}

int
tiff_jpeg_picture(Image *img, const Tiff *t)
{
	if (t->joined && (is_usual(t) || (t->colors == TIFF_YCC && tiff_usual_ycc(t))))
		return read_as_file(img, t->joined, t->joined_size);
	if (t->joined || !is_usual(t))
		return 415;
	const size_t room = t->columns > 1 || t->part_w != t->w ? 0 : strips_room(t);
	if (!room)
		return 415;
	Writer w = { .out = malloc(planned(room, PLAN_TIFF_FILE(t->size))), .room = room };
	if (!w.out)
		return 413;
	int status = join_strips(t, &w);
	if (!status)
		status = read_as_file(img, w.out, w.at);
	free(w.out);
	return status;
}

/* Write the part as a JPEG file. */
static int
put_part(const Tiff *t, size_t start, size_t size, int rows, Writer *w)
PROMISE(
	needs(WRITER(w) && TIFF_FILE(t) && TIFF(t) && t->samples == t->channels && start <= t->size && size <= t->size - start)
	writes(WRITES(w))
	gives(w->at <= w->room && (returned || rows <= t->part_h))
)
{
	const uint8_t *const in = t->file + start;
	put_jpeg_start(w, t, 1, t->jpeg_ycc ? FROM_YCC : NO_TRANSFORM);
	put_shared_tables(w, t);
	/* The part can have application data, which would change its colors. */
	Header h;
	uint8_t none[1];
	Writer ignored = { .out = none };
	if (read_jpeg_header(&h, in, size, t->samples, &ignored) || h.w != t->part_w || h.h < rows || h.h > t->part_h)
		return 415;
	size_t at = 0;
	Segment s;
	while (next_segment(in, h.end, &at, &s))
	LOOP(writes(at, s, WRITES(w)) keeps(at <= h.end && w->at <= w->room) lessens(h.end - at))
		if (s.marker < APP0 && s.marker != SOI)
			write_bytes(w, in + s.at, s.size);
	write_bytes(w, in + h.end, size - h.end);
	return w->full ? 415 : 0;
}

int
tiff_jpeg_part(const Image *img, const Tiff *t, uint32_t part, int rows, uint8_t **pixels)
{
	size_t at, size;
	*pixels = NULL;
	if (t->joined || !is_usual(t) || t->part_w * (size_t) t->part_h > MOST_PART_PIXELS || tiff_part(t, part, &at, &size) ||
		size > t->size - t->tables.count)
		return 415;
	const size_t room = START_ROOM + t->tables.count + size;
	Writer w = { .out = malloc(planned(room, PLAN_TIFF_FILE(t->size))), .room = room };
	if (!w.out)
		return 413;
	int status = put_part(t, at, size, rows, &w);
	if (!status) {
		/* The resizer needs pixels here, also for lossy formats. For those, the result would be planes. */
		Image one = { .src = w.out, .len = w.at, .type = 0xff, .careful = img->careful, .target = PNG_OUT };
		status = read_jpeg(&one);
		if (!status && (!one.frame || one.width != t->part_w || one.height < rows))
			status = 422;
		if (status)
			free_frame(&one);
		else {
			(void) lines_start(0, rows, one.height, one.width);
			exchanged(one.width, one.height);
			*pixels = one.frame;
		}
	}
	free(w.out);
	return status;
}

/* ---- Old JPEG data ---- */

/* Everything in the order in which it is read: what the tag for a whole file points to,
 * and then all strips */
typedef struct {
	size_t size;
	size_t front, at;              /* of the first part, and where it is in the TIFF file */
} Pieces;

/* In promises */
#define PIECES(p, t) ((p)->at <= (t)->size && (p)->front <= (t)->size - (p)->at && (p)->size <= MOST_FILE && (p)->front <= (p)->size)

/* Find out how large they are together, which is at least one byte. The first part ends where a strip begins. */
static int
measure_pieces(const Tiff *t, Pieces *p)
PROMISE(
	needs(TIFF_FILE(t) && TIFF(t) && object(p, sizeof(Pieces)))
	writes(*p)
	gives(returned || (PIECES(p, t) && p->size >= 1))
)
{
	*p = (Pieces) { 0 };
	const uint32_t at = t->stream.count ? tiff_integer(t, t->stream, 0) : 0;
	const uint32_t length = t->stream_size.count ? tiff_integer(t, t->stream_size, 0) : 0;
	if (at && at < t->size) {
		p->at = at;
		p->front = length && length < t->size - at ? length : t->size - at;
	}
	size_t strips = 0;
	for (uint32_t i = 0; i < t->places.count; i++)
	LOOP(
		writes(i, strips, p->front)
		keeps(i <= t->places.count && strips <= MOST_FILE && p->front <= t->size - p->at)
		lessens(t->places.count - i)
	)
	{
		size_t start, size;
		if (tiff_part(t, i, &start, &size))
			continue;
		if (start >= at && start - at < p->front)
			p->front = start - at;
		strips += size;
		if (strips > MOST_FILE)
			return 413;
	}
	p->size = p->front + strips;
	return p->size > MOST_FILE ? 413 : p->size ? 0 : 422;
}

static void
join_pieces(const Tiff *t, const Pieces *p, uint8_t *out)
PROMISE(
	needs(TIFF_FILE(t) && TIFF(t) && object(p, sizeof(Pieces)) && PIECES(p, t) && object(out, p->size))
	writes(whole(out))
)
{
	memcpy(out, t->file + p->at, p->front);
	size_t done = p->front;
	for (uint32_t i = 0; i < t->places.count; i++)
	LOOP(writes(i, done, whole(out)) keeps(i <= t->places.count && done <= p->size) lessens(t->places.count - i))
	{
		size_t at, size;
		if (tiff_part(t, i, &at, &size))
			continue;
		if (size > p->size - done)
			return;
		memcpy(out + done, t->file + at, size);
		done += size;
	}
}

/* The tables for each component are at places in the file: 64 bytes for the quantization, and
 * 16 with the number of codes of each length, followed by the values. Those of a later component
 * can be the same as before. */
static int
put_old_table(Writer *w, const Tiff *t, int kind, int number, uint32_t at)
PROMISE(
	needs(WRITER(w) && TIFF_FILE(t))
	writes(WRITES(w))
	gives(w->at <= w->room)
)
{
	size_t size = kind ? 16 : 64;
	if (!at || at >= t->size || t->size - at < size)
		return 422;
	if (kind)
		for (int k = 0; k < 16; k++)
		LOOP(writes(k, size) keeps(k >= 0 && k <= 16 && size >= 16 && size <= (unsigned) (16 + 255 * k)) lessens(16 - k))
			size += t->file[at + k];
	if (size > 16 + 256 || t->size - at < size)
		return 422;
	put_marker(w, kind ? DHT : DQT);
	put16(w, 3 + size);
	write_bytes(w, (const uint8_t[1]) { kind == 2 ? 0x10 | number : number }, 1);
	write_bytes(w, t->file + at, size);
	return 0;
}

/* Those of one kind. numbers: which table each component has */
static int
put_old_tables(Writer *w, const Tiff *t, int kind, uint8_t numbers[3])
PROMISE(
	needs(WRITER(w) && TIFF_FILE(t) && TIFF(t) && t->samples <= 3 && kind >= 0 && kind < 3 && object(numbers, 3))
	writes(WRITES(w), whole(numbers))
	gives(w->at <= w->room)
)
{
	const TiffValues v = kind == 0 ? t->old_tables[0] : kind == 1 ? t->old_tables[1] : t->old_tables[2];
	uint32_t last = 0;
	for (unsigned i = 0; i < (unsigned) t->samples; i++)
	LOOP(writes(i, last, WRITES(w), whole(numbers)) keeps(i <= (unsigned) t->samples && w->at <= w->room) lessens(t->samples - i))
	{
		const uint32_t at = i < v.count ? tiff_integer(t, v, i) : 0;
		if (i && (!at || at == last)) {
			numbers[i] = numbers[i - 1];
			continue;
		}
		last = at;
		numbers[i] = i;
		const int status = put_old_table(w, t, kind, i, at);
		if (status)
			return status;
	}
	return 0;
}
enum { TABLES_ROOM = 9 * (5 + 16 + 256) };

/* The strips have only the scan. Its header is `scan`. */
static int
put_old_header(Writer *w, const Tiff *t, uint8_t scan[SCAN_SIZE(MOST_COMPONENTS)])
PROMISE(
	needs(WRITER(w) && TIFF_FILE(t) && TIFF(t) && t->compression == TIFF_OLD_JPEG && object(scan, SCAN_SIZE(MOST_COMPONENTS)))
	writes(WRITES(w), whole(scan))
	gives(w->at <= w->room)
)
{
	const int n = t->samples, predictor = t->old_predictor;
	/* JPEGProc 14 has only Huffman tables for the prediction differences. */
	uint8_t quant[3] = { 0 }, dc[3], ac[3] = { 0 };
	int status = predictor ? 0 : put_old_tables(w, t, 0, quant);
	if (!status)
		status = put_old_tables(w, t, 1, dc);
	if (!status && !predictor)
		status = put_old_tables(w, t, 2, ac);
	if (status)
		return status;
	put_marker(w, predictor ? SOF3 : SOF0);
	put16(w, 8 + 3 * n);
	write_bytes(w, (const uint8_t[6]) { 8, t->h >> 8, t->h, t->w >> 8, t->w, n }, 6);
	Writer s = { .out = scan, .room = SCAN_SIZE(MOST_COMPONENTS) };
	put_marker(&s, SOS);
	put16(&s, 6 + 2 * n);
	write_bytes(&s, (const uint8_t[1]) { n }, 1);
	for (int i = 0; i < n; i++)
	LOOP(writes(i, WRITES(w), s.at, s.full, whole(scan)) keeps(i >= 0 && i <= n && w->at <= w->room && s.at <= s.room) lessens(n - i))
	{
		write_bytes(w, (const uint8_t[3]) { i, i || n == 1 ? 0x11 : t->old_across << 4 | t->old_down, quant[i] }, 3);
		write_bytes(&s, (const uint8_t[2]) { i, dc[i] << 4 | ac[i] }, 2);
	}
	write_bytes(&s, (const uint8_t[3]) { predictor, predictor ? 0 : 63, t->old_shift }, 3);
	return 0;
}

/* In promises: the pieces after joining them, or NULL if the first one has everything */
#define JOINED_PIECES(p, data) growing(data, data != NULL, (p)->size)
#define SINGLE_PIECE(p, data) (data != NULL || (p)->size == (p)->front)

static const uint8_t *
pieces_start(const Tiff *t, const Pieces *p, const uint8_t *data)
{
	return data ? data : t->file + p->at;
}

/* The scan can start in any piece. There are markers between the strips. */
static void
put_old_scan(Writer *w, const Tiff *t, const Pieces *p, const uint8_t *joined, size_t start)
PROMISE(
	needs(WRITER(w) && TIFF_FILE(t) && TIFF(t) && object(p, sizeof(Pieces)) && PIECES(p, t) && start <= p->size)
	needs(JOINED_PIECES(p, joined))
	needs(SINGLE_PIECE(p, joined))
	writes(WRITES(w))
	gives(w->at <= w->room)
)
{
	const uint8_t *const data = pieces_start(t, p, joined);
	if (p->front > start)
		write_bytes(w, data + start, p->front - start);
	size_t from = p->front, to;
	unsigned restarts = 0;
	for (uint32_t i = 0; i < t->places.count; i++, from = to)
	LOOP(
		writes(i, from, to, restarts, WRITES(w))
		keeps(i <= t->places.count && from <= p->size && w->at <= w->room)
		lessens(t->places.count - i)
	)
	{
		size_t at, size;
		to = from;
		if (tiff_part(t, i, &at, &size))
			continue;
		if (size > p->size - from)
			return;
		to += size;
		if (to <= start)
			continue;
		if (i > 0 && from > start)
			put_marker(w, RST0 + restarts++ % 8);
		const size_t first = from > start ? from : start;
		write_bytes(w, data + first, to - first);
	}
}

/* Write the file from the pieces. */
static int
put_old_file(Writer *w, const Tiff *t, const Pieces *p, const uint8_t *joined)
PROMISE(
	needs(WRITER(w) && TIFF_FILE(t) && TIFF(t) && t->compression == TIFF_OLD_JPEG)
	needs(object(p, sizeof(Pieces)) && PIECES(p, t))
	needs(JOINED_PIECES(p, joined))
	needs(SINGLE_PIECE(p, joined))
	writes(WRITES(w))
	gives(w->at <= w->room && (returned || w->at >= 1))
)
{
	const uint8_t *const data = pieces_start(t, p, joined);
	put_jpeg_start(w, t, t->orientation, t->colors == TIFF_YCC && tiff_usual_ycc(t) ? FROM_YCC : NO_TRANSFORM);
	uint8_t scan[SCAN_SIZE(MOST_COMPONENTS)];
	Header h = { 0 };
	if (p->size >= 2 && data[0] == 0xff && data[1] != 0) {
		if (read_jpeg_header(&h, data, p->size, t->samples, w))
			return 422;
		/* Some have the size of the first strip. */
		if ((h.w + h.unit_w - 1) / h.unit_w != (t->w + h.unit_w - 1) / h.unit_w)
			return 422;
		put_jpeg_frame(w, data + h.frame.at, h.frame.size, t->w, t->h);
		memcpy(scan, data + h.scan.at, h.scan.size);
	}
	else {
		/* A single frame can't leave out what is outside of the picture. */
		if (t->part_w != t->w)
			return 415;
		const int status = put_old_header(w, t, scan);
		if (status)
			return status;
		const int block = t->old_predictor ? 1 : 8;
		h.unit_w = t->samples == 1 ? block : block * t->old_across;
		h.unit_h = t->samples == 1 ? block : block * t->old_down;
	}
	int interval = h.interval;
	if (!interval && t->restart.count)
		interval = tiff_integer(t, t->restart, 0) & 65535;
	if (t->part_h < t->h) {
		/* If all strips are shorter than the interval, there are only the
		 * markers between them. */
		const int units = (t->w + h.unit_w - 1) / h.unit_w * (t->part_h / h.unit_h);
		only_proof(const int stated = interval;)
		if (!interval || (units > 0 && interval > units))
			interval = units;
		only_proof(__CPROVER_assert(interval == (stated && (!units || stated <= units) ? stated : units), "the restart interval fits the strip");)
	}
	if (interval)
		put_restart_interval(w, interval);
	write_bytes(w, scan, SCAN_SIZE(t->samples));
	put_old_scan(w, t, p, joined, h.end);
	put_marker(w, EOI);
	return w->full || !w->at ? 422 : 0;
}

int
tiff_join_old_jpeg(Tiff *t, uint8_t **file, size_t *size)
{
	/* Each strip has at least one of up to 16384 rows, and all samples are together here. So a list with more than
	 * 65536 entries, see docs/api.md, isn't one of a picture. */
	if (t->planar || t->columns > 1 || t->places.count > 65536)
		return 415;
	Pieces p;
	int status = measure_pieces(t, &p);
	if (status)
		return status;
	const size_t room = START_ROOM + TABLES_ROOM + 64 + p.size + 2 * (size_t) t->places.count;
	Writer w = { .out = malloc(planned(room, PLAN_TIFF_FILE(MOST_FILE))), .room = room };
	uint8_t *const data = malloc(planned(p.size, PLAN_TIFF_PIECES));
	if (w.out && data) {
		join_pieces(t, &p, data);
		status = put_old_file(&w, t, &p, data);
	}
	else
		status = 413;
	free(data);
	t->part_w = t->w;
	t->part_h = t->h;
	t->rows = 1;
	if (!status)
		status = tiff_measure(t);
	if (status) {
		free(w.out);
		return status;
	}
	*file = w.out;
	*size = w.at;
	return 0;
}

int
tiff_old_tiles(const Tiff *t)
{
	return t->compression == TIFF_OLD_JPEG && !t->planar && t->part_w != t->w && !(t->stream.count && tiff_integer(t, t->stream, 0));
}

/* Make a JPEG file from a tile, whose data is a scan. It has all of the tile's pixels, also those outside of the picture. */
static int
join_old_tile(const Tiff *t, size_t at, size_t size, uint8_t **file, size_t *length)
PROMISE(
	needs(TIFF_FILE(t) && TIFF(t) && t->compression == TIFF_OLD_JPEG && at <= t->size && size <= t->size - at)
	needs(object(file, sizeof(*file)) && object(length, sizeof(*length)))
	writes(pointer(*file), *length, heap)
	gives(returned || (*length >= 1 && *length <= 1 << 30))
	gives(growing(*file, !returned, *length))
)
{
	*file = NULL;
	if (t->part_w > MOST_SAMPLES || t->part_h > MOST_SAMPLES || size > MOST_FILE)
		return 413;
	Tiff tile = *t;
	tile.w = t->part_w;
	tile.h = t->part_h;
	tile.columns = tile.rows = tile.orientation = 1;
	tile.places.count = 0;
	(void) product(tile.h, tile.w);
	few_samples(tile.w, tiff_step(t));
	const Pieces p = { .size = size, .front = size, .at = at };
	Writer w = { .room = START_ROOM + TABLES_ROOM + 64 + size };
	if (!(w.out = malloc(planned(w.room, PLAN_TIFF_FILE(t->size)))))
		return 413;
	const int status = put_old_file(&w, &tile, &p, NULL);
	if (status) {
		free(w.out);
		return status;
	}
	*file = w.out;
	*length = w.at;
	return 0;
}

/* ---- Rows of samples ---- */

TiffJpeg *
tiff_jpeg_new(void)
{
	return calloc(1, planned_constant(sizeof(TiffJpeg), PLAN_TIFF_JPEG));
}

void
tiff_jpeg_free(TiffJpeg *j)
{
	if (j) {
		jpeg_reader_free(j->reader);
		free(j->owned);
	}
	free(j);
}

int
tiff_jpeg_start(TiffJpeg *j, const Tiff *t, size_t at, size_t size, int rows)
{
	jpeg_reader_free(j->reader);
	free(j->owned);
	*j = (TiffJpeg) { 0 };
	const uint8_t *data = t->joined ? t->joined : t->file + at;
	size_t all = t->joined ? t->joined_size : size;
	if (t->compression == TIFF_OLD_JPEG && !t->joined) {
		const int status = join_old_tile(t, at, size, &j->owned, &all);
		if (status)
			return status;
		data = j->owned;
	}
	JpegReader *const r = jpeg_reader_new();
	if (!r)
		return 413;
	int status = t->tables.count && t->compression == TIFF_JPEG ? jpeg_samples_tables(r, t->file + t->tables.at, t->tables.count) : 0;
	if (!status)
		status = jpeg_samples_start(r, data, all, t->jpeg_ycc);
	/* A strip can say that it is as high as the others although the picture ends before. */
	if (!status && (r->components != tiff_step(t) || r->depth != 8 || r->w > t->part_w || (r->h > rows && r->h > t->part_h)))
		status = 422;
	if (status)
		jpeg_reader_free(r);
	else
		*j = (TiffJpeg) { .reader = r, .data = data, .size = all, .owned = j->owned, .rows = r->h, .bytes = SAMPLES_BYTES(r) };
	return status;
}

int
tiff_jpeg_row(TiffJpeg *j, const Tiff *t, uint8_t *out)
{
	/* Pictures can be smaller than their strip. */
	const size_t bytes = j->next < j->rows ? j->bytes : 0;
	if (bytes > t->row_bytes)
		return 0;
	memset(out + bytes, 0, t->row_bytes - bytes);
	if (!bytes)
		return 1;
	j->next++;
	return !jpeg_samples_row(j->reader, j->data, j->size, out);
}
