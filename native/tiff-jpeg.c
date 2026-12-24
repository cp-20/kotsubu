#include "tiff-jpeg.h"
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <jpeglib.h>
#include <jerror.h>
#include "bytes.h"
#include "jpeg-reader.h"
#include "tiff-rows.h"

enum { SOF0 = 0xc0, SOF1, SOF3 = 0xc3, DHT = 0xc4, RST0 = 0xd0, SOI = 0xd8, EOI, SOS, DQT, DRI = 0xdd, APP0 = 0xe0, APP1, APP14 = 0xee, COM = 0xfe };
enum { NO_TRANSFORM, FROM_YCC };
enum { MOST_PART_PIXELS = 1 << 18 };

/* ---- A file from its parts ---- */

typedef struct {
	uint8_t *out;
	size_t at, room;
} Writer;

static void
put(Writer *w, const void *data, size_t n)
{
	memcpy(w->out + w->at, data, n);
	w->at += n;
}

static void
put_marker(Writer *w, int marker)
{
	w->out[w->at++] = 0xff;
	w->out[w->at++] = marker;
}

static void
put16(Writer *w, unsigned v)
{
	w->out[w->at++] = v >> 8;
	w->out[w->at++] = v;
}

/* What the reader can only know from the TIFF file: how to turn the picture, and what
 * three components mean */
static void
put_start(Writer *w, const Tiff *t, int orientation, int transform)
{
	static const uint8_t exif[] = "Exif\0\0II*\0\x08\0\0\0\x01\0\x12\x01\x03\0\x01\0\0\0";
	put_marker(w, SOI);
	put_marker(w, APP1);
	put16(w, 2 + sizeof(exif) - 1 + 8);
	put(w, exif, sizeof(exif) - 1);
	put(w, (const uint8_t[8]) { orientation }, 8);
	if (tiff_step(t) != 3)
		return;
	put_marker(w, APP14);
	put16(w, 14);
	put(w, "Adobe\0\x64\0\0\0\0", 11);
	w->out[w->at++] = transform;
}
enum { START_ROOM = 128 };       /* also for a restart interval, and for the end */

static void
put_restart_interval(Writer *w, unsigned interval)
{
	put_marker(w, DRI);
	put16(w, 4);
	put16(w, interval);
}

/* The next segment of a file. `data` starts at its marker. */
typedef struct {
	const uint8_t *data;
	size_t size;                   /* with the marker */
	int marker;
} Segment;

static int
next_segment(const uint8_t *in, size_t size, size_t *at, Segment *s)
{
	size_t i = *at;
	if (i >= size || in[i] != 0xff)
		return 0;
	while (i < size && in[i] == 0xff)
		i++;
	if (i >= size)
		return 0;
	s->marker = in[i];
	s->data = in + i - 1;
	s->size = 2;
	if (s->marker != SOI && s->marker != EOI) {
		if (size - i < 3)
			return 0;
		s->size = 2 + big16(in + i + 1);
		if (s->size < 4 || s->size > size - (i - 1))
			return 0;
	}
	*at = i - 1 + s->size;
	return 1;
}

/* What the segments in front of a scan say */
typedef struct {
	Segment frame, scan;
	size_t end;                    /* of the scan's segment */
	int interval;
	int unit_w, unit_h;            /* the pixels of an MCU */
} Header;

/* Read them, and copy the tables. Returns 415 for anything that is rare. */
static int
read_header(Header *h, const uint8_t *in, size_t size, int components, Writer *tables)
{
	*h = (Header) { 0 };
	size_t at = 0;
	Segment s;
	while (next_segment(in, size, &at, &s)) {
		switch (s.marker) {
		case SOI:
		case COM:
			break;
		case DQT:
		case DHT:
			if (tables)
				put(tables, s.data, s.size);
			break;
		case DRI:
			if (s.size != 6)
				return 415;
			h->interval = big16(s.data + 4);
			break;
		case SOF0:
		case SOF1:
			if (h->frame.data || s.size != 10 + 3 * (size_t) components || s.data[4] != 8 || s.data[9] != components)
				return 415;
			h->frame = s;
			for (int i = 0; i < components; i++) {
				const int across = s.data[11 + 3 * i] >> 4, down = s.data[11 + 3 * i] & 15;
				h->unit_w = across > h->unit_w ? across : h->unit_w;
				h->unit_h = down > h->unit_h ? down : h->unit_h;
			}
			/* Without other components, its blocks are the units. */
			h->unit_w = components == 1 ? 8 : 8 * h->unit_w;
			h->unit_h = components == 1 ? 8 : 8 * h->unit_h;
			break;
		case SOS:
			h->scan = s;
			h->end = at;
			return h->frame.data && h->unit_w && h->unit_h && s.data[4] == components ? 0 : 415;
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
{
	while (size >= 2 && !(in[size - 2] == 0xff && in[size - 1] == EOI))
		size--;
	return size >= 2 ? size - 2 : 0;
}

/* Two frames can differ in their height. */
static int
same_header(const Header *a, const Header *b)
{
	return a->frame.size == b->frame.size && a->scan.size == b->scan.size && !memcmp(a->frame.data, b->frame.data, 5) &&
		!memcmp(a->frame.data + 7, b->frame.data + 7, a->frame.size - 7) && !memcmp(a->scan.data, b->scan.data, a->scan.size);
}

/* Join all strips. This works if they consist of complete rows of MCUs, and share their tables. */
static int
join_strips(const Tiff *t, uint8_t **file, size_t *file_size)
{
	const int components = t->samples;
	if (t->columns > 1 || t->part_w != t->w || (uint32_t) t->rows > t->places.count)
		return 415;
	size_t used = t->tables.count;
	for (int i = 0; i < t->rows; i++) {
		const uint8_t *in;
		size_t size;
		if (tiff_part(t, i, &in, &size))
			return 422;
		used += size;
		/* The sizes can be missing. */
		if (used > t->size)
			return 415;
	}
	Writer w = { malloc(START_ROOM + used + 2 * (size_t) t->rows), 0, 0 };
	if (!w.out)
		return 413;
	*file = w.out;
	put_start(&w, t, t->orientation, t->jpeg_ycc ? FROM_YCC : NO_TRANSFORM);
	size_t at = 0;
	Segment s;
	while (next_segment(t->file + t->tables.at, t->tables.count, &at, &s) && s.marker != EOI)
		if (s.marker == DQT || s.marker == DHT)
			put(&w, s.data, s.size);
	Header first;
	for (int i = 0; i < t->rows; i++) {
		const uint8_t *in;
		size_t size;
		Header h;
		tiff_part(t, i, &in, &size);
		const size_t tables = w.at, end = scan_end(in, size);
		if (read_header(&h, in, end, components, &w) || big16(h.frame.data + 7) != (unsigned) t->w ||
			big16(h.frame.data + 5) < (unsigned) tiff_part_rows(t, i * t->part_h))
			return 415;
		if (!i) {
			first = h;
			if (t->rows > 1) {
				const unsigned units = (t->w + h.unit_w - 1) / h.unit_w * (t->part_h / h.unit_h);
				if (t->part_h % h.unit_h || units > 65535 || h.interval)
					return 415;
				put_restart_interval(&w, units);
			}
			else if (h.interval)
				put_restart_interval(&w, h.interval);
			uint8_t *const frame = w.out + w.at;
			put(&w, h.frame.data, h.frame.size);
			frame[5] = t->h >> 8;
			frame[6] = t->h;
			put(&w, h.scan.data, h.scan.size);
		}
		else {
			/* Tables for this strip only would change those of the others. */
			if (w.at != tables || h.interval || !same_header(&first, &h))
				return 415;
			put_marker(&w, RST0 + (i - 1) % 8);
		}
		put(&w, in + h.end, end - h.end);
	}
	put_marker(&w, EOI);
	*file_size = w.at;
	return 0;
}

/* Let the reader for JPEG files read this one instead of the TIFF file. */
static int
read_as_file(Image *img, uint8_t *file, size_t size)
{
	const Image before = *img;
	img->src = file;
	img->len = size;
	JpegReader *const reader = jpeg_reader_new();
	const int status = reader ? jpeg_reader_push(reader, img, 1) : 413;
	jpeg_reader_free(reader);
	if (status == 415) {
		resize_free(img->filter);
		free_frame(img);
		free(img->planes);
		*img = before;
	}
	img->src = before.src;
	img->len = before.len;
	return status;
}

/* Would a JPEG file with these samples have the same colors? */
static int
is_usual(const Tiff *t)
{
	return !t->planar && !t->alpha && !t->inverted && t->samples == t->channels &&
		(t->colors == TIFF_GRAY || t->colors == TIFF_RGB || t->colors == TIFF_CMYK);
}

int
tiff_jpeg_picture(Image *img, const Tiff *t)
{
	if (t->joined && (is_usual(t) || (t->colors == TIFF_YCC && tiff_usual_ycc(t))))
		return read_as_file(img, t->joined, t->joined_size);
	if (t->joined || !is_usual(t))
		return 415;
	uint8_t *file = NULL;
	size_t size;
	int status = join_strips(t, &file, &size);
	if (!status)
		status = read_as_file(img, file, size);
	free(file);
	return status;
}

int
tiff_jpeg_part(const Image *img, const Tiff *t, uint32_t part, int rows, uint8_t **pixels)
{
	const uint8_t *in;
	size_t size, at = 0;
	*pixels = NULL;
	if (t->joined || !is_usual(t) || t->part_w * (size_t) t->part_h > MOST_PART_PIXELS || tiff_part(t, part, &in, &size) ||
		size + t->tables.count > t->size)
		return 415;
	Writer w = { malloc(START_ROOM + t->tables.count + size), 0, 0 };
	if (!w.out)
		return 413;
	Segment s;
	put_start(&w, t, 1, t->jpeg_ycc ? FROM_YCC : NO_TRANSFORM);
	while (next_segment(t->file + t->tables.at, t->tables.count, &at, &s) && s.marker != EOI)
		if (s.marker == DQT || s.marker == DHT)
			put(&w, s.data, s.size);
	/* The part can have application data, which would change its colors. */
	Header h;
	int status = read_header(&h, in, size, t->samples, NULL);
	if (!status && (big16(h.frame.data + 7) != (unsigned) t->part_w || big16(h.frame.data + 5) < (unsigned) rows || big16(h.frame.data + 5) > (unsigned) t->part_h))
		status = 415;
	at = 0;
	while (!status && next_segment(in, h.end, &at, &s))
		if (s.marker < APP0 && s.marker != SOI)
			put(&w, s.data, s.size);
	if (!status) {
		put(&w, in + h.end, size - h.end);
		/* Lossy WebP files would only need the planes, but the resizer needs pixels here. */
		Image one = { .src = w.out, .len = w.at, .type = 0xff, .lossless = img->lossless, .careful = img->careful,
			.budget = img->budget, .target = img->target == WEBP_OUT && !img->lossless ? JPEG_OUT : img->target };
		JpegReader *const reader = jpeg_reader_new();
		status = reader ? jpeg_reader_push(reader, &one, 1) : 413;
		jpeg_reader_free(reader);
		if (status)
			free_frame(&one);
		*pixels = one.frame;
	}
	free(w.out);
	return status;
}

/* ---- Old JPEG data ---- */

/* Everything in the order in which it is read: what the tag for a whole file points to,
 * and then all strips */
typedef struct {
	uint8_t *data;
	size_t size;
	size_t front;                  /* of the first part */
} Joined;

/* Find out how large they are together. The first part ends where a strip begins. */
static int
measure_pieces(const Tiff *t, Joined *j)
{
	const uint32_t at = t->stream.count ? tiff_integer(t, &t->stream, 0) : 0;
	const uint32_t length = t->stream_size.count ? tiff_integer(t, &t->stream_size, 0) : 0;
	if (at && at < t->size)
		j->front = length && length < t->size - at ? length : t->size - at;
	size_t strips = 0;
	for (uint32_t i = 0; i < t->places.count; i++) {
		const uint8_t *in;
		size_t size;
		if (tiff_part(t, i, &in, &size))
			continue;
		const size_t start = in - t->file;
		if (start >= at && start - at < j->front)
			j->front = start - at;
		strips += size;
		if (strips > MOST_FILE)
			return 413;
	}
	j->size = j->front + strips;
	return j->size > MOST_FILE ? 413 : 0;
}

static int
join_pieces(const Tiff *t, Joined *j)
{
	if (!(j->data = malloc(j->size + 1)))
		return 413;
	if (j->front)
		memcpy(j->data, t->file + tiff_integer(t, &t->stream, 0), j->front);
	size_t done = j->front;
	for (uint32_t i = 0; i < t->places.count; i++) {
		const uint8_t *in;
		size_t size;
		if (tiff_part(t, i, &in, &size))
			continue;
		memcpy(j->data + done, in, size);
		done += size;
	}
	return 0;
}

/* The tables for each component are at places in the file: 64 bytes for the quantization, and
 * 16 with the number of codes of each length, followed by the values. Those of a later component
 * can be the same as before. */
static int
put_old_tables(Writer *w, const Tiff *t, uint8_t numbers[3][3])
{
	for (int kind = 0; kind < 3; kind++) {
		const TiffValues *const v = &t->old_tables[kind];
		uint32_t before = 0;
		for (int i = 0; i < t->samples; i++) {
			const uint32_t at = i < (int) v->count ? tiff_integer(t, v, i) : 0;
			if (i && (!at || at == before)) {
				numbers[kind][i] = numbers[kind][i - 1];
				continue;
			}
			before = at;
			numbers[kind][i] = i;
			size_t size = kind ? 16 : 64;
			if (!at || at >= t->size || t->size - at < size)
				return 422;
			if (kind)
				for (int k = 0; k < 16; k++)
					size += t->file[at + k];
			if (size > 16 + 256 || t->size - at < size)
				return 422;
			put_marker(w, kind ? DHT : DQT);
			put16(w, 3 + size);
			w->out[w->at++] = kind == 2 ? 0x10 | i : i;
			put(w, t->file + at, size);
		}
	}
	return 0;
}
enum { TABLES_ROOM = 9 * (5 + 16 + 256) };

/* The strips have only the scan. */
static int
put_old_header(Writer *w, const Tiff *t)
{
	uint8_t numbers[3][3];
	const int status = put_old_tables(w, t, numbers), n = t->samples;
	if (status)
		return status;
	put_marker(w, SOF0);
	put16(w, 8 + 3 * n);
	w->out[w->at++] = 8;
	put16(w, t->h);
	put16(w, t->w);
	w->out[w->at++] = n;
	for (int i = 0; i < n; i++)
		put(w, (const uint8_t[3]) { i, i || n == 1 ? 0x11 : t->old_across << 4 | t->old_down, numbers[0][i] }, 3);
	put_marker(w, SOS);
	put16(w, 6 + 2 * n);
	w->out[w->at++] = n;
	for (int i = 0; i < n; i++)
		put(w, (const uint8_t[2]) { i, numbers[1][i] << 4 | numbers[2][i] }, 2);
	put(w, (const uint8_t[3]) { 0, 63, 0 }, 3);
	return 0;
}

/* Write the file from the pieces. */
static int
put_old_file(Writer *w, const Tiff *t, const Joined *j)
{
	put_start(w, t, t->orientation, tiff_usual_ycc(t) ? FROM_YCC : NO_TRANSFORM);
	size_t start = 0;
	Header h = { 0 };
	const uint8_t *header = w->out + w->at;
	size_t header_size;
	if (j->size && j->data[0] == 0xff) {
		if (read_header(&h, j->data, j->size, t->samples, w))
			return 422;
		start = h.end;
		uint8_t *const frame = w->out + w->at;
		put(w, h.frame.data, h.frame.size);
		/* Some have the size of the first strip. */
		frame[5] = t->h >> 8;
		frame[6] = t->h;
		if (((int) big16(frame + 7) + h.unit_w - 1) / h.unit_w != (t->w + h.unit_w - 1) / h.unit_w)
			return 422;
		frame[7] = t->w >> 8;
		frame[8] = t->w;
		header = h.scan.data;
		header_size = h.scan.size;
	}
	else {
		const int status = put_old_header(w, t);
		if (status)
			return status;
		h.unit_w = t->samples == 1 ? 8 : 8 * t->old_across;
		h.unit_h = t->samples == 1 ? 8 : 8 * t->old_down;
		/* The interval has to be in front of the scan. */
		header_size = 8 + 2 * t->samples;
		w->at -= header_size;
		header = memcpy(w->out + w->room - header_size, w->out + w->at, header_size);
	}
	int interval = h.interval;
	if (!interval && t->part_h < t->h)
		interval = (t->w + h.unit_w - 1) / h.unit_w * (t->part_h / h.unit_h);
	if (!interval && t->restart.count)
		interval = tiff_integer(t, &t->restart, 0) & 65535;
	if (interval)
		put_restart_interval(w, interval);
	put(w, header, header_size);

	/* The scan can start in any piece. There are markers between the strips. */
	size_t from = 0, to = j->front;
	int restarts = 0;
	for (int i = -1; i < (int) t->places.count; i++, from = to) {
		if (i >= 0) {
			const uint8_t *in;
			size_t size;
			if (tiff_part(t, i, &in, &size))
				continue;
			to = from + size;
		}
		if (to <= start)
			continue;
		if (i > 0 && from > start && !(i == 0 && j->front > start))
			put_marker(w, RST0 + restarts++ % 8);
		const size_t first = from > start ? from : start;
		put(w, j->data + first, to - first);
	}
	put_marker(w, EOI);
	return 0;
}

int
tiff_join_old_jpeg(Tiff *t, uint8_t **file, size_t *size)
{
	if (t->planar || t->columns > 1)
		return 415;
	Joined j = { 0 };
	int status = measure_pieces(t, &j);
	if (status)
		return status;
	Writer w = { 0 };
	w.room = START_ROOM + TABLES_ROOM + 64 + j.size + 2 * (size_t) t->places.count;
	w.out = malloc(w.room);
	status = w.out ? join_pieces(t, &j) : 413;
	if (!status)
		status = put_old_file(&w, t, &j);
	free(j.data);
	if (status) {
		free(w.out);
		return status;
	}
	*file = w.out;
	*size = w.at;
	t->part_w = t->w;
	t->part_h = t->h;
	t->rows = 1;
	return 0;
}

/* ---- libjpeg ---- */

struct TiffJpeg {
	struct jpeg_decompress_struct info;
	struct jpeg_error_mgr errors;
	jmp_buf unwind;
	const Tiff *t;
};

static void
fail(j_common_ptr c)
{
	longjmp(((TiffJpeg *) c)->unwind, 1);
}

/* Like libtiff, accept data that is damaged or too short. */
static void
no_message(j_common_ptr c, int level)
{
	(void) c;
	(void) level;
}

TiffJpeg *
tiff_jpeg_new(const Tiff *t)
{
	TiffJpeg *const j = calloc(1, sizeof(TiffJpeg));
	if (!j)
		return NULL;
	j->t = t;
	j->info.err = jpeg_std_error(&j->errors);
	j->errors.error_exit = fail;
	j->errors.emit_message = no_message;
	if (setjmp(j->unwind)) {
		tiff_jpeg_free(j);
		return NULL;
	}
	jpeg_create_decompress(&j->info);
	return j;
}

void
tiff_jpeg_free(TiffJpeg *j)
{
	if (j)
		jpeg_destroy_decompress(&j->info);
	free(j);
}

int
tiff_jpeg_start(TiffJpeg *j, const uint8_t *in, size_t size, int rows)
{
	struct jpeg_decompress_struct *const c = &j->info;
	const Tiff *const t = j->t;
	if (setjmp(j->unwind))
		return j->errors.msg_code == JERR_OUT_OF_MEMORY ? 413 : 422;
	jpeg_abort_decompress(c);
	if (t->tables.count && t->compression == TIFF_JPEG) {
		jpeg_mem_src(c, t->file + t->tables.at, t->tables.count);
		if (jpeg_read_header(c, FALSE) != JPEG_HEADER_TABLES_ONLY)
			return 422;
	}
	jpeg_mem_src(c, in, size);
	if (jpeg_read_header(c, TRUE) != JPEG_HEADER_OK || c->num_components != tiff_step(t) || c->data_precision != 8)
		return 422;
	/* A strip can say that it is as high as the others although the picture ends before. */
	if (c->image_width > (unsigned) t->part_w || (c->image_height > (unsigned) rows && c->image_height > (unsigned) t->part_h))
		return 422;
	if (t->jpeg_ycc) {
		c->jpeg_color_space = JCS_YCbCr;
		c->out_color_space = JCS_RGB;
	}
	else
		c->jpeg_color_space = c->out_color_space = JCS_UNKNOWN;
	c->do_block_smoothing = FALSE;
	return jpeg_start_decompress(c) ? 0 : 422;
}

int
tiff_jpeg_row(TiffJpeg *j, uint8_t *out)
{
	struct jpeg_decompress_struct *const c = &j->info;
	if (setjmp(j->unwind))
		return 0;
	const size_t row = tiff_row_bytes(j->t);
	/* Pictures can be smaller than their strip. */
	if (c->output_scanline >= c->output_height) {
		memset(out, 0, row);
		return 1;
	}
	const size_t bytes = (size_t) c->output_width * c->output_components;
	memset(out + bytes, 0, row - bytes);
	return jpeg_read_scanlines(c, &out, 1) == 1;
}
