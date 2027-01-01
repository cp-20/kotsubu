/* tiff-reader.c against libtiff: random files of every kind which that writes, some of them
 * damaged. The library reads them in the way that was used before. */
#include <tiffio.h>
#include <webp/decode.h>
#include "../codec.h"
#include "../jpeg-reader.h"
#include "../webp-reader.h"
#include "check.h"
#include "keep.h"
#include "tiff-writers.h"

/* ---- What the reader needs from other files ---- */

static int target;                     /* Does the resizer get the rows? */

int
read_jpeg(Image *img)
{
	JpegReader *const reader = jpeg_reader_new();
	const int status = reader ? jpeg_reader_read(reader, img) : 413;
	jpeg_reader_free(reader);
	return status;
}

int
exif_orientation(const uint8_t *p, size_t n)
{
	return n > 24 && p[24] >= 1 && p[24] <= 8 ? p[24] : 1;
}

void
resize_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	for (int i = 0; i < count; i++)
		memcpy(out + (size_t) 4 * f->w * f->fed++, rows + i * stride, 4 * f->w);
}

void
resize_free(Filter *f)
{
	free(f);
}

void
free_frame(Image *img)
{
	free(img->frame);
	free(img->planes);
	img->frame = img->planes = NULL;
}

int
save_profile(Image *img, const uint8_t *profile, size_t size)
{
	uint8_t *const copy = malloc(size);
	memcpy(copy, profile, size);
	free(img->profile.bytes);
	img->profile = (Profile) { copy, size };
	return 0;
}

int
dimensions_limit(Image *img, int w, int h, int pixels)
{
	if (w > 16384 || h > 16384 || w * h > pixels)
		return 413;
	img->width = w;
	img->height = h;
	/* A part of a JPEG picture has no limits for its size. */
	img->resized = target && img->bound_w;
	img->part = (Rect) { 0, 0, w, h };
	return 0;
}

int
prepare(Image *img, int w, int h, int orientation, int alpha)
{
	(void) alpha;
	img->frame = malloc((size_t) w * h * 4);
	if (img->resized || orientation != 1) {
		img->filter = malloc(sizeof(Filter));
		*img->filter = (Filter) { .w = w, .h = h };
	}
	return 0;
}

int
prepare_planes(Image *img, int orientation)
{
	if (orientation >= 5) {
		const int swap = img->width;
		img->width = img->height;
		img->height = swap;
	}
	img->planes = malloc(planes_bytes(img));
	return 0;
}

int
from_pixels(Image *img, int w, int h, int orientation, int alpha)
{
	(void) w;
	(void) h;
	(void) orientation;
	(void) alpha;
	img->frame = img->scratch;
	img->scratch = NULL;
	return 0;
}

int
webp_file(WebpFile *f, const uint8_t *data, size_t size)
{
	WebPBitstreamFeatures found;
	if (WebPGetFeatures(data, size, &found) != VP8_STATUS_OK)
		return 422;
	*f = (WebpFile) { .w = found.width, .h = found.height, .end = size };
	f->still.w = f->w;
	f->still.h = f->h;
	f->still.data.size = size;
	return 0;
}

int
webp_start(WebpReader *r, const uint8_t *file, size_t size, const WebpPicture *p, uint32_t *again)
{
	(void) again;
	*r = (WebpReader) { .file = file, .size = size, .stride = 4 * p->w, .step = 4 * p->w, .room = WEBP_MOST_ROWS };
	r->rows = WebPDecodeBGRA(file, p->data.size, &r->w, &r->h);
	r->open = r->rows != NULL;
	return r->open ? 0 : 422;
}

const uint8_t *
webp_rows(WebpReader *r, int *count)
{
	const uint8_t *const rows = r->rows + (size_t) r->stride * r->y;
	*count = smaller(1 + some(9), r->h - r->y);
	r->y += *count;
	return rows;
}

void
webp_finish(WebpReader *r)
{
	WebPFree(r->rows);
}

/* ---- Files in memory ---- */

static tmsize_t
read_bytes(thandle_t f, void *data, tmsize_t n)
{
	File *const file = f;
	if ((size_t) n > file->size - file->at)
		n = file->size - file->at;
	memcpy(data, file->data + file->at, n);
	file->at += n;
	return n;
}

static tmsize_t
write_bytes(thandle_t f, void *data, tmsize_t n)
{
	File *const file = f;
	if (file->at + n > file->room) {
		file->room = 2 * (file->at + n);
		file->data = realloc(file->data, file->room);
	}
	if (file->at > file->size)
		memset(file->data + file->size, 0, file->at - file->size);
	memcpy(file->data + file->at, data, n);
	file->at += n;
	if (file->at > file->size)
		file->size = file->at;
	return n;
}

static toff_t
seek_bytes(thandle_t f, toff_t to, int origin)
{
	File *const file = f;
	return file->at = to + (origin == SEEK_CUR ? file->at : origin == SEEK_END ? file->size : 0);
}

static int
close_file(thandle_t f)
{
	(void) f;
	return 0;
}

static toff_t
size_of_file(thandle_t f)
{
	return ((File *) f)->size;
}

static int
map_file(thandle_t f, void **data, toff_t *size)
{
	*data = ((File *) f)->data;
	*size = ((File *) f)->size;
	return 1;
}

static void
unmap_file(thandle_t f, void *data, toff_t size)
{
	(void) f;
	(void) data;
	(void) size;
}

static TIFF *
open_file(File *f, const char *mode)
{
	return TIFFClientOpen("test", mode, f, read_bytes, write_bytes, seek_bytes, close_file, size_of_file, map_file, unmap_file);
}

/* ---- How files were read with libtiff ---- */

static uint8_t
straight(unsigned x, unsigned a)
{
	if (a == 255 || !a)
		return x;
	return x >= a ? 255 : (x * 255 + a / 2) / a;
}

static uint16_t
word(const uint8_t *p)
{
	uint16_t v;
	memcpy(&v, p, 2);
	return v;
}

static uint8_t
sample(const uint8_t *p, int bytes)
{
	if (bytes == 1)
		return *p;
	if (bytes == 2)
		return (word(p) + 128u) / 257;
	float v;
	memcpy(&v, p, 4);
	return !(v > 0) ? 0 : v >= 1 ? 255 : (uint8_t) (255 * v + 0.5f);
}

/* The same with all bits, from 0 to 65535 */
static double
part(const uint8_t *p, int bytes)
{
	if (bytes == 2)
		return word(p);
	float v;
	memcpy(&v, p, 4);
	return !(v > 0) ? 0 : v < 1 ? 65535. * v : 65535;
}

typedef struct {
	int status, w, h;
	int exact;                     /* The library didn't multiply the colors by alpha. */
	uint8_t *pixels;
} Picture;

static int
scanlines(Picture *p, TIFF *t, int gray, int invert, int samples, int bytes, int alpha, int associated)
{
	const size_t line = TIFFScanlineSize(t);
	if (line != (size_t) p->w * samples * bytes)
		return 422;
	uint8_t *const row = malloc(line);
	int good = 1;
	for (int y = 0; y < p->h && good; y++) {
		good = TIFFReadScanline(t, row, y, 0) >= 0;
		const uint8_t *in = row;
		uint8_t *out = p->pixels + (size_t) 4 * p->w * y;
		for (int x = 0; x < p->w && good; x++, in += samples * bytes, out += 4) {
			const uint8_t *const last = in + (samples - 1) * bytes;
			const unsigned a = alpha ? sample(last, bytes) : 255;
			for (int k = 0; k < 3; k++) {
				const uint8_t *const c = in + (gray ? 0 : 2 - k) * bytes;
				const unsigned v = sample(c, bytes) ^ (invert ? 255 : 0);
				/* All bits count until the opacity is gone. */
				if (associated && bytes > 1) {
					const double whole = part(last, bytes), light = invert ? 65535 - part(c, bytes) : part(c, bytes);
					out[k] = light < whole ? 255 * light / whole + 0.5 : 255;
				}
				else
					out[k] = associated ? straight(v, a) : v;
			}
			out[3] = a;
		}
	}
	free(row);
	return good ? 0 : 422;
}

static int
read_reference(Picture *p, TIFF *t)
{
	uint32_t w, h;
	uint16_t type, bits, samples, format, planar, count, *extras;
	if (!TIFFGetField(t, TIFFTAG_IMAGEWIDTH, &w) || !TIFFGetField(t, TIFFTAG_IMAGELENGTH, &h))
		return 422;
	if (w > 2048 || h > 2048)
		return 413;
	TIFFGetFieldDefaulted(t, TIFFTAG_BITSPERSAMPLE, &bits);
	TIFFGetFieldDefaulted(t, TIFFTAG_SAMPLESPERPIXEL, &samples);
	TIFFGetFieldDefaulted(t, TIFFTAG_SAMPLEFORMAT, &format);
	TIFFGetFieldDefaulted(t, TIFFTAG_PLANARCONFIG, &planar);
	if (!TIFFGetField(t, TIFFTAG_PHOTOMETRIC, &type))
		type = samples == 1 ? PHOTOMETRIC_MINISBLACK : PHOTOMETRIC_RGB;
	if (format == SAMPLEFORMAT_INT || format > SAMPLEFORMAT_VOID)
		return 415;
	const int extra = TIFFGetField(t, TIFFTAG_EXTRASAMPLES, &count, &extras) && count ? extras[0] : EXTRASAMPLE_UNASSALPHA;
	const int associated = extra == EXTRASAMPLE_ASSOCALPHA, unknown = extra == EXTRASAMPLE_UNSPECIFIED;
	p->w = w;
	p->h = h;
	p->pixels = malloc((size_t) 4 * w * h);
	const int gray = type == PHOTOMETRIC_MINISWHITE || type == PHOTOMETRIC_MINISBLACK;
	if (!TIFFIsTiled(t) && planar == PLANARCONFIG_CONTIG &&
		((gray && (samples == 1 || samples == 2)) || (type == PHOTOMETRIC_RGB && (samples == 3 || samples == 4))) &&
		((format == SAMPLEFORMAT_UINT && (bits == 8 || bits == 16)) || (format == SAMPLEFORMAT_IEEEFP && bits == 32))) {
		p->exact = 1;
		return scanlines(p, t, gray, type == PHOTOMETRIC_MINISWHITE, samples, bits / 8, samples == (gray ? 2 : 4) && !unknown, associated);
	}
	TIFFRGBAImage image;
	char message[1024];
	TIFFSetField(t, TIFFTAG_ORIENTATION, ORIENTATION_TOPLEFT);
	if (!TIFFRGBAImageOK(t, message) || !TIFFRGBAImageBegin(&image, t, 1, message))
		return 415;
	image.req_orientation = ORIENTATION_TOPLEFT;
	const int good = TIFFRGBAImageGet(&image, (uint32_t *) p->pixels, w, h);
	TIFFRGBAImageEnd(&image);
	if (!good)
		return 422;
	for (uint32_t i = 0; i < w * h; i++) {
		uint8_t *const c = p->pixels + 4 * i;
		if (unknown)
			c[3] = 255;
		const unsigned r = c[0];
		c[0] = straight(c[2], c[3]);
		c[1] = straight(c[1], c[3]);
		c[2] = straight(r, c[3]);
	}
	return 0;
}

static Picture
reference(const File *f)
{
	Picture p = { .status = 422 };
	File copy = { f->data, f->size, f->size, 0 };
	TIFF *const t = open_file(&copy, "rM");
	if (t) {
		p.status = read_reference(&p, t);
		TIFFClose(t);
	}
	return p;
}

/* An image can also have planes for lossy formats. So this gives only the pixels for others. */
static Picture
ours_for(const File *f, enum Target format)
{
	/* Without any byte behind the file, the sanitizer sees all wrong accesses. */
	uint8_t *const data = malloc(f->size);
	memcpy(data, f->data, f->size);
	keep_file(data, f->size);
	Image img = { .src = data, .len = f->size, .bound_w = 8192, .bound_h = 8192, .target = format };
	target = some(2);
	Picture p = { .status = decode_tiff(&img) };
	p.w = img.width;
	p.h = img.height;
	p.pixels = img.frame;
	if (p.status) {
		free(img.frame);
		p.pixels = NULL;
	}
	free(img.planes);
	free(img.filter);
	free(img.scratch);
	free((void *) img.profile.bytes);
	free(data);
	return p;
}

static Picture
ours(const File *f)
{
	return ours_for(f, PNG_OUT);
}

/* What can be read for one format can be read for all of them. */
static void
check_formats(const File *f, int status)
{
	static const enum Target formats[] = { WEBP_OUT, JPEG_OUT, BASELINE_OUT };
	const Picture p = ours_for(f, formats[some(3)]);
	if (p.status != status)
		fail("a file is only read for some formats");
	free(p.pixels);
}

/* ---- Random files ---- */

typedef struct {
	int w, h, colors, compression, bits, format, samples, extra, planar;
	int tile_w, tile_h, strip_h;
	int predictor, turned, orientation, across, down;
	int option;                    /* of the compression */
	int old;                       /* the first kind of LZW data */
	int wide;                      /* PixarLog tiles which are wider than the picture */
	const char *mode;
} Kind;

static char text[400];

static const char *
describe(const Kind *k)
{
	snprintf(text, sizeof(text), "%s %dx%d colors %d compression %d bits %d format %d samples %d extra %d planar %d tile %dx%d strip %d "
		"predictor %d turned %d orientation %d shared %dx%d", k->mode, k->w, k->h, k->colors, k->old ? -k->compression : k->compression, k->bits, k->format, k->samples, k->extra,
		k->planar, k->tile_w, k->tile_h, k->strip_h, k->predictor, k->turned, k->orientation, k->across, k->down);
	return text;
}

/* Noise, areas with the same color or slow changes */
static void
fill(uint8_t *p, size_t size, const Kind *k)
{
	const int way = some(4), step = k->samples;
	if (k->bits == 32 && k->format == SAMPLEFORMAT_IEEEFP) {
		const float slope = some(100) / 1e4f;
		for (size_t i = 0; i < size / 4; i++) {
			const float v = way ? fmodf(i / step * slope + i % step * 0.2f, 1.1f) : some(1300) / 1000.f - 0.1f;
			memcpy(p + 4 * i, &v, 4);
		}
		return;
	}
	const int slope = some(7);
	uint8_t last[16] = { 0 };
	for (size_t i = 0; i < size; i++) {
		uint8_t *const v = &last[i % (step * k->bits / 8 ? smaller(step * k->bits / 8, 16) : 1)];
		if (way == 0)
			*v = some(256);
		else if (way == 1)
			*v += slope;
		else if (!some(way == 2 ? 40 : 6))
			*v = some(256);
		p[i] = *v;
	}
}

/* Doesn't the library write this data? */
static int
is_raw(const Kind *k)
{
	return k->old || k->wide || k->compression == COMPRESSION_THUNDERSCAN || k->compression == COMPRESSION_NEXT;
}

static int
choose(const int *from, int n)
{
	return from[some(n)];
}
#define ONE_OF(...) choose((const int[]) { __VA_ARGS__ }, sizeof((int[]) { __VA_ARGS__ }) / sizeof(int))

static Kind
random_kind(void)
{
	static const char *const modes[] = { "wl", "wb", "wl8", "wb8" };
	Kind k = { .mode = modes[some(4)], .w = 1 + some(some(4) ? 90 : 700), .h = 1 + some(some(4) ? 90 : 700), .samples = 1, .bits = 8,
		.format = SAMPLEFORMAT_UINT, .predictor = 1, .across = 1, .down = 1, .extra = -1 };
	k.compression = ONE_OF(COMPRESSION_NONE, COMPRESSION_LZW, COMPRESSION_LZW, COMPRESSION_ADOBE_DEFLATE, COMPRESSION_DEFLATE, COMPRESSION_PACKBITS,
		COMPRESSION_CCITTRLE, COMPRESSION_CCITTRLEW, COMPRESSION_CCITTFAX3, COMPRESSION_CCITTFAX4, COMPRESSION_JPEG, COMPRESSION_WEBP,
		COMPRESSION_PIXARLOG, COMPRESSION_SGILOG, COMPRESSION_SGILOG24, COMPRESSION_THUNDERSCAN, COMPRESSION_NEXT);
	k.colors = ONE_OF(PHOTOMETRIC_MINISWHITE, PHOTOMETRIC_MINISBLACK, PHOTOMETRIC_RGB, PHOTOMETRIC_RGB, PHOTOMETRIC_PALETTE, PHOTOMETRIC_SEPARATED,
		PHOTOMETRIC_YCBCR, PHOTOMETRIC_CIELAB);
	k.turned = !some(8);
	k.option = some(8);
	k.orientation = some(3) ? 1 : 1 + some(8);
	k.planar = !some(5);
	k.old = k.compression == COMPRESSION_LZW && !some(4);
	switch (k.compression) {
	case COMPRESSION_THUNDERSCAN:
	case COMPRESSION_NEXT:
		k.colors = ONE_OF(PHOTOMETRIC_MINISWHITE, PHOTOMETRIC_MINISBLACK, PHOTOMETRIC_PALETTE);
		k.bits = k.compression == COMPRESSION_NEXT ? 2 : 4;
		break;
	case COMPRESSION_CCITTRLE: case COMPRESSION_CCITTRLEW: case COMPRESSION_CCITTFAX3: case COMPRESSION_CCITTFAX4:
		k.colors = some(2);
		k.bits = 1;
		/* If the data is larger than its buffer, the library aligns the words wrong. */
		if (k.compression == COMPRESSION_CCITTRLEW) {
			k.w = 1 + k.w % 100;
			k.h = 1 + k.h % 100;
		}
		break;
	case COMPRESSION_JPEG:
		if (k.colors == PHOTOMETRIC_PALETTE || k.colors == PHOTOMETRIC_CIELAB)
			k.colors = PHOTOMETRIC_YCBCR;
		break;
	case COMPRESSION_WEBP:
		k.colors = PHOTOMETRIC_RGB;
		k.planar = 0;
		break;
	case COMPRESSION_SGILOG:
	case COMPRESSION_SGILOG24:
		k.colors = k.compression == COMPRESSION_SGILOG && some(2) ? PHOTOMETRIC_LOGL : PHOTOMETRIC_LOGLUV;
		k.planar = 0;
	}
	switch (k.colors) {
	case PHOTOMETRIC_MINISWHITE:
	case PHOTOMETRIC_MINISBLACK:
	case PHOTOMETRIC_PALETTE:
		if (k.compression != COMPRESSION_JPEG && k.compression != COMPRESSION_PIXARLOG && k.bits == 8)
			k.bits = ONE_OF(1, 2, 4, 8, 8, 16);
		if (k.colors == PHOTOMETRIC_PALETTE && k.bits == 16)
			k.bits = 8;
		if (k.bits >= 8 && k.colors != PHOTOMETRIC_PALETTE && !some(3))
			k.samples = 2;
		break;
	case PHOTOMETRIC_SEPARATED:
		k.samples = 4;
		break;
	default:
		k.samples = 3 + (k.colors == PHOTOMETRIC_RGB && some(2));
		if (k.colors == PHOTOMETRIC_CIELAB) {
			k.bits = ONE_OF(8, 16);
			k.planar = 0;
		}
		else if (k.colors == PHOTOMETRIC_LOGL)
			k.samples = 1;
		else if (k.colors == PHOTOMETRIC_RGB && k.compression != COMPRESSION_JPEG && k.compression != COMPRESSION_WEBP && k.compression != COMPRESSION_PIXARLOG && some(2))
			k.bits = 16;
	}
	if (k.colors <= PHOTOMETRIC_RGB && k.compression != COMPRESSION_JPEG && k.compression != COMPRESSION_WEBP && k.bits >= 8 && !k.planar && !some(6)) {
		k.bits = 32;
		k.format = SAMPLEFORMAT_IEEEFP;
	}
	if (k.colors == PHOTOMETRIC_LOGL || k.colors == PHOTOMETRIC_LOGLUV) {
		k.bits = 32;
		k.format = SAMPLEFORMAT_IEEEFP;
	}
	/* The library itself doesn't support other samples without this tag. */
	const int colors = k.colors <= PHOTOMETRIC_MINISBLACK ? 1 : 3;
	if (k.colors <= PHOTOMETRIC_RGB && k.samples > colors)
		k.extra = some(3) ? some(3) : -1;
	if (k.samples == 1)
		k.planar = 0;
	if (k.compression == COMPRESSION_LZW || k.compression == COMPRESSION_ADOBE_DEFLATE || k.compression == COMPRESSION_DEFLATE)
		k.predictor = k.bits < 8 || k.old || !some(3) ? 1 : k.format == SAMPLEFORMAT_IEEEFP ? 2 + some(2) : 2;
	if (k.colors == PHOTOMETRIC_YCBCR && !k.planar && k.w >= 8 && k.h >= 8) {
		k.across = ONE_OF(1, 2, 4);
		k.down = k.across == 4 ? ONE_OF(1, 2, 4) : 1 + some(2);
		if (k.compression == COMPRESSION_PIXARLOG)
			k.across = k.down = 1;
		/* An MCU of a JPEG file has at most ten blocks. */
		if (k.compression == COMPRESSION_JPEG)
			k.down = smaller(k.down, 2);
	}
	const int unit = k.compression == COMPRESSION_JPEG ? 8 * k.down : k.down;
	k.strip_h = some(3) ? unit * (1 + some(1 + smaller(k.h, 64) / unit)) : (k.h + unit - 1) / unit * unit;
	if (!some(3) && k.format != SAMPLEFORMAT_IEEEFP && !is_raw(&k)) {
		k.tile_w = 16 * (1 + some(8));
		k.tile_h = 16 * (1 + some(8));
		/* What the library can write */
		if (k.compression == COMPRESSION_JPEG)
			k.tile_w *= 2;
		if (k.compression == COMPRESSION_PIXARLOG) {
			k.across = k.down = 1;
			k.wide = !some(3) && k.mode[1] == 'l';
			k.w = (k.w + k.tile_w - 1) / k.tile_w * k.tile_w;
			k.h = (k.h + k.tile_h - 1) / k.tile_h * k.tile_h;
			if (k.wide)
				k.w = 1 + some(k.tile_w - 1);
		}
	}
	/* The library can only predict complete rows of three samples. */
	const int units = (k.w + k.across - 1) / k.across * (k.across * k.down + 2);
	if (k.across * k.down > 1 && (k.tile_w ? k.tile_w / k.across * (k.across * k.down + 2) * (k.tile_h / k.down) % (3 * k.tile_w) : units % (3 * k.down)))
		k.predictor = 1;
	return k;
}

/* The samples of a picture: rows with all samples of each pixel, and for shared colors rows
 * of units */
typedef struct {
	uint8_t *data;
	size_t row;
	int rows;
} Source;

/* The bytes for n pixels, or for as many units as they need */
static size_t
row_bytes(const Kind *k, int n)
{
	if (k->across * k->down > 1 && k->compression != COMPRESSION_JPEG)
		return (size_t) (n + k->across - 1) / k->across * (k->across * k->down + 2);
	return ((size_t) n * k->samples * k->bits + 7) / 8;
}

static Source
make_source(const Kind *k)
{
	const int down = k->compression == COMPRESSION_JPEG ? 1 : k->down;
	Source s = { .row = row_bytes(k, k->w), .rows = (k->h + down - 1) / down };
	s.data = malloc(s.row * s.rows);
	/* Some rows are like the one above. */
	for (int y = 0; y < s.rows;) {
		const int n = smaller(1 + some(some(2) ? 9 : 200), s.rows - y);
		fill(s.data + s.row * y, s.row * n, k);
		y += n;
	}
	return s;
}

/* Copy what belongs to a strip or tile with w x h pixels at x and y, and repeat the last
 * pixels behind the picture. */
static void
take_part(const Source *s, const Kind *k, uint8_t *part, int plane, int x, int y, int w, int h)
{
	const int bits = k->samples * k->bits, down = k->compression == COMPRESSION_JPEG ? 1 : k->down;
	const int units = down * k->across > 1 && k->compression != COMPRESSION_JPEG;
	const int across = units ? k->across : bits < 8 ? 8 / bits : 1, step = units ? k->across * down + 2 : bits < 8 ? 1 : bits / 8;
	const int size = k->planar ? k->bits / 8 : step, last = (k->w - 1) / across;
	for (int j = 0; j < h / down + (h % down > 0); j++) {
		const uint8_t *const row = s->data + s->row * smaller(y / down + j, s->rows - 1);
		for (int i = 0; i < (w + across - 1) / across; i++, part += size)
			memcpy(part, row + (size_t) step * smaller(x / across + i, last) + plane * size, size);
	}
}

/* The colors of some kinds depend on more tags. */
static void
write_color_tags(TIFF *t, const Kind *k)
{
	if (k->colors == PHOTOMETRIC_PALETTE) {
		uint16_t map[3][256];
		/* libtiff interprets a palette of only low values as eight bits. samples.c
		 * and the reader tests compare those directly with their 16-bit intensities. */
		const int exact = !some(4);
		for (int i = 0; i < 3 * 256; i++)
			map[i / 256][i % 256] = exact ? some(256) * 257 : some(65536);
		TIFFSetField(t, TIFFTAG_COLORMAP, map[0], map[1], map[2]);
	}
	if (k->colors == PHOTOMETRIC_YCBCR) {
		TIFFSetField(t, TIFFTAG_YCBCRSUBSAMPLING, k->across, k->down);
		if (!some(3) && k->compression != COMPRESSION_JPEG) {
			TIFFSetField(t, TIFFTAG_YCBCRCOEFFICIENTS, (float[3]) { 0.2125f, 0.7154f, 0.0721f });
			TIFFSetField(t, TIFFTAG_REFERENCEBLACKWHITE, (float[6]) { 15, 235, 128, 240, 128, 240 });
		}
	}
	if (k->colors == PHOTOMETRIC_CIELAB && some(2))
		TIFFSetField(t, TIFFTAG_WHITEPOINT, (float[2]) { 0.3127f, 0.3290f });
	if (k->colors == PHOTOMETRIC_LOGL || k->colors == PHOTOMETRIC_LOGLUV)
		TIFFSetField(t, TIFFTAG_SGILOGDATAFMT, SGILOGDATAFMT_FLOAT);
}

static void
write_tags(TIFF *t, const Kind *k)
{
	TIFFSetField(t, TIFFTAG_IMAGEWIDTH, k->w);
	TIFFSetField(t, TIFFTAG_IMAGELENGTH, k->h);
	TIFFSetField(t, TIFFTAG_BITSPERSAMPLE, k->bits);
	TIFFSetField(t, TIFFTAG_SAMPLESPERPIXEL, k->samples);
	TIFFSetField(t, TIFFTAG_SAMPLEFORMAT, k->format);
	TIFFSetField(t, TIFFTAG_COMPRESSION, k->compression);
	TIFFSetField(t, TIFFTAG_PHOTOMETRIC, k->colors);
	TIFFSetField(t, TIFFTAG_PLANARCONFIG, k->planar ? PLANARCONFIG_SEPARATE : PLANARCONFIG_CONTIG);
	TIFFSetField(t, TIFFTAG_ORIENTATION, k->orientation);
	if (k->turned)
		TIFFSetField(t, TIFFTAG_FILLORDER, FILLORDER_LSB2MSB);
	if (k->extra >= 0)
		TIFFSetField(t, TIFFTAG_EXTRASAMPLES, 1, (uint16_t[1]) { k->extra });
	if (k->predictor > 1)
		TIFFSetField(t, TIFFTAG_PREDICTOR, k->predictor);
	if (k->compression == COMPRESSION_CCITTFAX3)
		TIFFSetField(t, TIFFTAG_GROUP3OPTIONS, k->option & ~GROUP3OPT_UNCOMPRESSED);
	if (k->compression == COMPRESSION_WEBP)
		TIFFSetField(t, TIFFTAG_WEBP_LOSSLESS, k->option & 1);
	write_color_tags(t, k);
	if (k->compression == COMPRESSION_JPEG) {
		TIFFSetField(t, TIFFTAG_JPEGQUALITY, 1 + some(100));
		TIFFSetField(t, TIFFTAG_JPEGTABLESMODE, k->option & 3);
		if (k->colors == PHOTOMETRIC_YCBCR && !k->planar)
			TIFFSetField(t, TIFFTAG_JPEGCOLORMODE, JPEGCOLORMODE_RGB);
	}
	if (k->tile_w) {
		TIFFSetField(t, TIFFTAG_TILEWIDTH, k->tile_w);
		TIFFSetField(t, TIFFTAG_TILELENGTH, k->tile_h);
	}
	/* The library needs this for tiles with PixarLog data, too. */
	if (!k->tile_w || k->compression == COMPRESSION_PIXARLOG)
		TIFFSetField(t, TIFFTAG_ROWSPERSTRIP, k->tile_w ? k->tile_h : k->strip_h);
}

/* The library can write a tile as a picture. */
static void
write_wide_tile(File *data, const Kind *k, const uint8_t *part, size_t size)
{
	Kind one = *k;
	one.w = k->tile_w;
	one.h = one.strip_h = k->tile_h;
	one.tile_w = one.wide = one.turned = 0;
	File f = { 0 };
	TIFF *t = open_file(&f, k->mode);
	write_tags(t, &one);
	uint8_t *const copy = malloc(size);
	memcpy(copy, part, size);
	TIFFWriteEncodedStrip(t, 0, copy, size);
	TIFFClose(t);
	f.at = 0;
	t = open_file(&f, "rM");
	const tmsize_t n = TIFFRawStripSize(t, 0);
	uint8_t *const raw = malloc(n);
	TIFFReadRawStrip(t, 0, raw, n);
	append(data, raw, n);
	TIFFClose(t);
	free(raw);
	free(copy);
	free(f.data);
}

static void
write_raw(TIFF *t, const Kind *k, int i, uint8_t *part, size_t size, int rows)
{
	File data = { 0 };
	if (k->mode[1] == 'b' && k->bits == 16)
		TIFFSwabArrayOfShort((uint16_t *) part, size / 2);
	if (k->mode[1] == 'b' && k->bits == 32)
		TIFFSwabArrayOfLong((uint32_t *) part, size / 4);
	if (k->wide)
		write_wide_tile(&data, k, part, size);
	else if (k->old)
		write_old_lzw(&data, part, size);
	else if (k->compression == COMPRESSION_THUNDERSCAN)
		write_thunder(&data, part, k->w, rows);
	else
		write_next(&data, part, k->w, rows);
	if (k->turned)
		TIFFReverseBits(data.data, data.size);
	if ((k->tile_w ? TIFFWriteRawTile(t, i, data.data, data.size) : TIFFWriteRawStrip(t, i, data.data, data.size)) < 0)
		fail("can't write %s", describe(k));
	free(data.data);
}

static void
write_parts(TIFF *t, const Kind *k, const Source *s)
{
	const int tiled = k->tile_w > 0, w = tiled ? k->tile_w : k->w, h = tiled ? k->tile_h : k->strip_h;
	const size_t most = tiled ? TIFFTileSize(t) : TIFFStripSize(t);
	/* The library can change what it writes. */
	uint8_t *const part = malloc(most);
	int i = 0;
	for (int plane = 0; plane < (k->planar ? k->samples : 1); plane++)
		for (int y = 0; y < k->h; y += h)
			for (int x = 0; x < k->w; x += w, i++) {
				const int rows = tiled ? h : smaller(h, k->h - y);
				take_part(s, k, part, plane, x, y, w, rows);
				if (is_raw(k))
					write_raw(t, k, i, part, tiled ? most : (size_t) TIFFVStripSize(t, rows), rows);
				else if ((tiled ? TIFFWriteEncodedTile(t, i, part, most) : TIFFWriteEncodedStrip(t, i, part, TIFFVStripSize(t, rows))) < 0)
					fail("can't write %s", describe(k));
			}
	free(part);
}

/* A number in the file, which can be changed */
static uint64_t
number(File *f, size_t at, int size, int change, uint64_t to)
{
	uint64_t v = 0;
	for (int i = 0; i < size; i++) {
		uint8_t *const p = f->data + at + (f->data[0] == 'M' ? size - 1 - i : i);
		if (change)
			*p = to >> 8 * i;
		v |= (uint64_t) *p << 8 * i;
	}
	return v;
}

/* Change all values of a tag, which are 16-bit numbers. */
static void
change_tag(File *f, unsigned tag, unsigned to)
{
	const int large = number(f, 2, 2, 0, 0) == 43, word = large ? 8 : 4;
	size_t at = number(f, large ? 8 : 4, word, 0, 0);
	const int count = number(f, at, large ? 8 : 2, 0, 0);
	at += large ? 8 : 2;
	for (int i = 0; i < count; i++, at += 4 + 2 * word) {
		if (number(f, at, 2, 0, 0) != tag)
			continue;
		const int values = number(f, at + 4, word, 0, 0);
		const size_t from = 2 * values <= word ? at + 4 + word : number(f, at + 4 + word, word, 0, 0);
		for (int k = 0; k < values; k++)
			number(f, from + 2 * k, 2, 1, to);
	}
}

static File
write_file(const Kind *k)
{
	File f = { 0 };
	TIFF *const t = open_file(&f, k->mode);
	write_tags(t, k);
	const Source source = make_source(k);
	write_parts(t, k, &source);
	free(source.data);
	TIFFClose(t);
	/* The library only reads this data if it is for eight bits. */
	if ((k->colors == PHOTOMETRIC_LOGL || k->colors == PHOTOMETRIC_LOGLUV) && k->option % 4) {
		change_tag(&f, TIFFTAG_BITSPERSAMPLE, 8);
		change_tag(&f, TIFFTAG_SAMPLEFORMAT, SAMPLEFORMAT_UINT);
	}
	return f;
}

/* ---- The comparison ---- */

/* How far a level can be from that of the library */
static int
tolerance(const Kind *k, const Picture *there, int alpha, int more)
{
	/* Nobody sees these colors, and dividing them by such a small opacity says nothing. */
	const int associated = k->bits >= 16 && k->extra == EXTRASAMPLE_ASSOCALPHA;
	if (!alpha && associated)
		return 255;
	/* The reader for JPEG files interpolates the colors, also between two strips. */
	int most = more + (k->compression == COMPRESSION_JPEG ? k->across * k->down > 1 ? 255 : 3 : 0);
	/* Floating point becomes 16 bits here, and the opacity divides what that changes. */
	if (associated && k->bits == 32)
		most += 1 + 2 / alpha;
	/* The library drops the fractions of brightness and colors before it multiplies these. */
	if (k->colors == PHOTOMETRIC_YCBCR && k->compression != COMPRESSION_JPEG)
		most += 3;
	/* Alpha, which divides the colors, is as far away as they are. Both results are rounded. */
	if (there->exact)
		return !more ? most : alpha ? most + 2 * more * 255 / alpha : 255;
	/* The library drops the fractions of products, and the lower bytes of samples. */
	if (k->colors == PHOTOMETRIC_SEPARATED || k->colors == PHOTOMETRIC_PALETTE || k->bits == 16)
		most++;
	/* It multiplied the colors by alpha, and this was undone. */
	return alpha == 255 ? most : alpha ? most + 1 + (most + 1) * 255 / alpha : 255;
}

static long compared, grown, damaged, old_files;
static int listed;                     /* Name the files which only this reader can read. */

static void
compare(const Kind *k, const Picture *here, const Picture *there, int more)
{
	if (here->status) {
		if (!there->status)
			fail("%d for %s", here->status, describe(k));
		return;
	}
	if (there->status) {
		grown++;
		if (listed)
			printf("new: %s\n", describe(k));
		return;
	}
	compared++;
	/* The library rounds in the middle of the transform for JPEG data, too. */
	if (k->compression == COMPRESSION_JPEG && !more)
		more = 1;
	if (here->w != there->w || here->h != there->h) {
		fail("%dx%d instead of %dx%d: %s", here->w, here->h, there->w, there->h, describe(k));
		return;
	}
	for (int i = 0; i < 4 * here->w * here->h; i++) {
		const int a = here->pixels[i], b = there->pixels[i], alpha = there->pixels[i | 3];
		if (abs(a - b) > (i % 4 == 3 ? (k->bits == 16 && !there->exact) + more : tolerance(k, there, alpha, more))) {
			fail("%d instead of %d at %d, %d (channel %d, alpha %d): %s", a, b, i / 4 % here->w, i / 4 / here->w, i % 4, alpha, describe(k));
			return;
		}
	}
}

/* Does the library read its own files wrong? */
static int
is_misread(const Kind *k)
{
	/* It can lose the last bits of a strip, or can't find the next word if a row ends in the
	 * wrong half of its accumulator. */
	if (k->compression == COMPRESSION_CCITTRLE || k->compression == COMPRESSION_CCITTRLEW)
		return 1;
	/* It believes that the bytes of these units are a multiple of 4, and leaves out the last ones. */
	if (k->down == 4 && !k->tile_w && (k->w + 3) / 4 % 2)
		return 1;
	/* It leaves out the end of these tiles, or can't read them. */
	if (k->compression == COMPRESSION_PIXARLOG && k->tile_w && k->tile_w * k->tile_h % k->w)
		return 1;
	/* It forgets that 0 is white if each sample has its own parts. Otherwise it ignores
	 * transparency, and doesn't find the next row of a tile that ends behind the picture. */
	return k->colors <= PHOTOMETRIC_MINISBLACK && k->samples == 2 && (k->planar || k->tile_w);
}

/* Is this the same picture as without compression? */
static void
compare_plain(const Kind *k, const Picture *here, uint64_t start)
{
	const long before = failures;
	Kind plain = *k;
	plain.compression = COMPRESSION_NONE;
	plain.old = plain.wide = 0;
	plain.predictor = 1;
	/* The library has other rules for parts of these files without the tag. */
	if (k->extra < 0 && k->colors <= PHOTOMETRIC_RGB && !(k->samples % 2))
		plain.extra = !k->planar && !k->tile_w ? EXTRASAMPLE_UNASSALPHA : k->samples == 4 ? EXTRASAMPLE_ASSOCALPHA : EXTRASAMPLE_UNSPECIFIED;
	plain.planar = plain.tile_w = 0;
	plain.strip_h = k->h;
	const uint64_t later = seed;
	seed = start;
	File f = write_file(&plain);
	seed = later;
	Picture there = is_misread(&plain) ? ours(&f) : reference(&f);
	compare(&plain, here, &there, k->compression == COMPRESSION_PIXARLOG ? 2 : 0);
	if (failures > before)
		printf("from %s\n", describe(k));
	free(there.pixels);
	free(f.data);
}

static int
is_lossless(const Kind *k)
{
	return k->compression == COMPRESSION_LZW || k->compression == COMPRESSION_ADOBE_DEFLATE || k->compression == COMPRESSION_DEFLATE ||
		k->compression == COMPRESSION_PACKBITS || is_raw(k) || (k->compression >= COMPRESSION_CCITTRLE && k->compression <= COMPRESSION_CCITTFAX4) ||
		k->compression == COMPRESSION_CCITTRLEW;
}

static void
damage(File *f)
{
	if (!some(4))
		f->size = 1 + some(f->size);
	for (int i = some(12); i >= 0; i--)
		f->data[some(2) ? some(f->size) : some(smaller(f->size, 500))] = some(256);
}

/* Read a JPEG file into the picture, whose sides it can exceed. */
static void
read_old_part(const File *f, Picture *p, int left, int top)
{
	struct jpeg_decompress_struct c;
	struct jpeg_error_mgr errors;
	c.err = jpeg_std_error(&errors);
	jpeg_create_decompress(&c);
	jpeg_mem_src(&c, f->data, f->size);
	jpeg_read_header(&c, TRUE);
	c.out_color_space = JCS_EXT_BGRA;
	jpeg_start_decompress(&c);
	uint8_t *const row = malloc(4 * c.output_width);
	for (int y = top; c.output_scanline < c.output_height; y++) {
		jpeg_read_scanlines(&c, (JSAMPROW[1]) { row }, 1);
		if (y < p->h)
			memcpy(p->pixels + 4 * (y * p->w + left), row, 4 * smaller(c.output_width, p->w - left));
	}
	free(row);
	jpeg_finish_decompress(&c);
	jpeg_destroy_decompress(&c);
}

/* libtiff does not read these gray pictures. Compare them and tiles with the JPEG samples after
 * quantization, including the last partial block. Each strip starts on a block row. */
static Picture
old_reference(const OldJpeg *o, const uint8_t *pixels)
{
	Picture p = { .w = o->w, .h = o->h, .pixels = malloc(4 * o->w * o->h) };
	const int count = o->tile_w ? old_columns(o) * ((o->h + o->tile_h - 1) / o->tile_h) : 1;
	for (int i = 0; i < count; i++) {
		File f = o->tile_w ? old_jpeg_tile(o, pixels, i) : old_jpeg_rows(o, pixels, o->h, 0);
		read_old_part(&f, &p, i % old_columns(o) * o->tile_w, i / old_columns(o) * o->tile_h);
		free(f.data);
	}
	return p;
}

/* Old JPEG files with a smooth picture, whose colors the library doesn't interpolate */
static void
check_old_jpeg(void)
{
	OldJpeg o = { .w = 1 + some(200), .h = 1 + some(200), .samples = some(5) ? 3 : 1, .across = 1, .down = 1, .quality = 30 + some(70),
		.way = some(4), .coefficients = !some(3), .listed = some(2) };
	if (o.samples == 3 && o.w >= 8 && o.h >= 8) {
		o.across = 1 + some(2);
		o.down = o.across == 2 ? 1 + some(2) : 1;
	}
	if (!some(3)) {
		o.way = OLD_TABLES;
		o.coefficients = 0;
		o.tile_w = 16 * (1 + some(some(2) ? 3 : 14));
		o.tile_h = 16 * (1 + some(4));
		o.restart = some(2) ? 0 : 1 + some(20);
		if (!some(3))
			o.w = o.tile_w;
		/* Tiles that are as wide as the picture become one scan. The markers inside of a tile
		 * and those between them have to be in the same distance then. */
		const int blocks = o.tile_w / (8 * o.across) * (o.tile_h / (8 * o.down));
		while (o.w == o.tile_w && o.h > o.tile_h && o.restart && o.restart < blocks && blocks % o.restart)
			o.restart--;
	}
	else if (o.way != OLD_STRIP && some(3))
		o.strip_h = 8 * o.down * (1 + some(6));
	uint8_t *const pixels = malloc((size_t) o.w * o.h * o.samples);
	const float slope[3] = { some(100) / 200.f, some(100) / 400.f, some(100) / 400.f };
	for (int i = 0; i < o.w * o.h * o.samples; i++) {
		const int k = i % o.samples, x = i / o.samples % o.w, y = i / o.samples / o.w;
		pixels[i] = 128 + 60 * sinf((k ? x + y : x - y) * slope[k] / 8);
	}
	File f = write_old_jpeg(&o, pixels);
	Picture here = ours(&f), there = o.samples == 1 || o.tile_w ? old_reference(&o, pixels) : reference(&f);
	char name[240];
	snprintf(name, sizeof(name), "old JPEG file %dx%d samples %d shared %dx%d quality %d strip %d tiles %dx%d restart %d way %d coefficients %d", o.w, o.h, o.samples,
		o.across, o.down, o.quality, o.strip_h, o.tile_w, o.tile_h, o.restart, o.way, o.coefficients);
	if (there.status)
		fail("%d of the library, and %d here for this %s", there.status, here.status, name);
	else if (here.status)
		fail("%d for this %s", here.status, name);
	else {
		double sum = 0;
		int most = 0;
		/* If a tile ends below the picture, the last row has some color of what is there. */
		const int rows = o.tile_w && o.h % o.tile_h && o.h > 1 ? o.h - 1 : o.h;
		for (int i = 0; i < 4 * o.w * rows; i++) {
			const int d = abs(here.pixels[i] - there.pixels[i]);
			sum += d;
			most = d > most ? d : most;
		}
		sum /= 4. * o.w * rows;
		old_files++;
		if (sum > 1.5 || most > (o.samples == 1 ? 1 : 40))
			fail("%.2f, up to %d away for this %s", sum, most, name);
	}
	free(here.pixels);
	free(there.pixels);
	damage(&f);
	here = ours(&f);
	free(here.pixels);
	free(f.data);
	free(pixels);
}

/* A strip with JPEG data at the end of the file, which ends inside of the header of a scan */
static void
check_short_scan(void)
{
	static const uint8_t strip[] = { 0xff, 0xd8, 0xff, 0xc0, 0, 11, 8, 0, 8, 0, 8, 1, 1, 0x11, 0, 0xff, 0xda, 0, 2 };
	const uint16_t side = 8, compression = COMPRESSION_JPEG;
	const uint32_t size = sizeof(strip);
	uint32_t at = 0;
	const Tag tags[] = {
		{ TIFFTAG_IMAGEWIDTH, TIFF_SHORT, 1, &side }, { TIFFTAG_IMAGELENGTH, TIFF_SHORT, 1, &side },
		{ TIFFTAG_BITSPERSAMPLE, TIFF_SHORT, 1, &side }, { TIFFTAG_COMPRESSION, TIFF_SHORT, 1, &compression },
		{ TIFFTAG_PHOTOMETRIC, TIFF_SHORT, 1, (const uint16_t[1]) { PHOTOMETRIC_MINISBLACK } },
		{ TIFFTAG_STRIPOFFSETS, TIFF_LONG, 1, &at }, { TIFFTAG_STRIPBYTECOUNTS, TIFF_LONG, 1, &size },
	};
	for (int i = 0; i < 2; i++) {
		File f = { 0 };
		append(&f, (const uint8_t[8]) { 0 }, 8);
		write_directory(&f, tags, sizeof(tags) / sizeof(*tags));
		at = f.size;
		append(&f, strip, sizeof(strip));
		Picture p = ours(&f);
		if (i && !p.status)
			fail("a file whose scan ends too early is read");
		free(p.pixels);
		free(f.data);
	}
}

/* Old JPEG data in several strips, for colors which nothing says how to share */
static void
check_old_lab(void)
{
	enum { ONES = 8 };
	const uint16_t side = 16, rows = 8, bits = 8, samples = 3, compression = COMPRESSION_OJPEG, colors = PHOTOMETRIC_CIELAB;
	const uint32_t tables[3] = { ONES, ONES, ONES }, places[2] = { ONES, ONES + 40 }, sizes[2] = { 40, 40 };
	const Tag tags[] = {
		{ TIFFTAG_IMAGEWIDTH, TIFF_SHORT, 1, &side }, { TIFFTAG_IMAGELENGTH, TIFF_SHORT, 1, &side },
		{ TIFFTAG_BITSPERSAMPLE, TIFF_SHORT, 1, &bits }, { TIFFTAG_COMPRESSION, TIFF_SHORT, 1, &compression },
		{ TIFFTAG_PHOTOMETRIC, TIFF_SHORT, 1, &colors }, { TIFFTAG_STRIPOFFSETS, TIFF_LONG, 2, places },
		{ TIFFTAG_SAMPLESPERPIXEL, TIFF_SHORT, 1, &samples }, { TIFFTAG_ROWSPERSTRIP, TIFF_SHORT, 1, &rows },
		{ TIFFTAG_STRIPBYTECOUNTS, TIFF_LONG, 2, sizes }, { TIFFTAG_JPEGQTABLES, TIFF_LONG, 3, tables },
		{ TIFFTAG_JPEGDCTABLES, TIFF_LONG, 3, tables }, { TIFFTAG_JPEGACTABLES, TIFF_LONG, 3, tables },
	};
	File f = { 0 };
	append(&f, (const uint8_t[8]) { 0 }, 8);
	for (int i = 0; i < 80; i++)
		append_byte(&f, 1);
	write_directory(&f, tags, sizeof(tags) / sizeof(*tags));
	/* Only its end matters. */
	free(ours(&f).pixels);
	free(f.data);
}

/* A strip for each row of a file with a single column. All of them have the same data, which begins with
 * codes that give no pixels. */
static File
shared_strips(int compression, uint32_t size)
{
	enum { STRIPS = 1000 };
	static uint32_t places[STRIPS], sizes[STRIPS];
	const uint16_t one = 1, high = STRIPS, bits = 8, kind = compression, colors = PHOTOMETRIC_MINISBLACK;
	const Tag tags[] = {
		{ TIFFTAG_IMAGEWIDTH, TIFF_SHORT, 1, &one }, { TIFFTAG_IMAGELENGTH, TIFF_SHORT, 1, &high },
		{ TIFFTAG_BITSPERSAMPLE, TIFF_SHORT, 1, &bits }, { TIFFTAG_COMPRESSION, TIFF_SHORT, 1, &kind },
		{ TIFFTAG_PHOTOMETRIC, TIFF_SHORT, 1, &colors }, { TIFFTAG_STRIPOFFSETS, TIFF_LONG, STRIPS, places },
		{ TIFFTAG_ROWSPERSTRIP, TIFF_SHORT, 1, &one }, { TIFFTAG_STRIPBYTECOUNTS, TIFF_LONG, STRIPS, sizes },
	};
	for (int i = 0; i < STRIPS; i++) {
		places[i] = 8;
		sizes[i] = size;
	}
	File f = { 0 };
	append(&f, (const uint8_t[8]) { 0 }, 8);
	if (compression == COMPRESSION_PACKBITS) {
		for (uint32_t i = 2; i < size; i++)
			append_byte(&f, 0x80);
		append(&f, (const uint8_t[2]) { 0, 77 }, 2);
	}
	else {
		/* Codes of 9 bits: 256 starts again, then a pixel, and 257 is the end. */
		uint32_t next = 0;
		int count = 0;
		for (uint32_t i = 0, codes = size * 8 / 9; f.size < 8 + size; i++) {
			next = next << 9 | (i + 2 < codes ? 256 : i + 2 == codes ? 77 : 257);
			for (count += 9; count >= 8 && f.size < 8 + size; count -= 8)
				append_byte(&f, next >> (count - 8) & 255);
		}
	}
	write_directory(&f, tags, sizeof(tags) / sizeof(*tags));
	return f;
}

/* Such files are read until the sizes of all strips add up to more than four times the size of the
 * file, and 1 MiB. */
static void
check_shared_strips(void)
{
	for (int i = 0; i < 2; i++) {
		const int compression = i ? COMPRESSION_PACKBITS : COMPRESSION_LZW;
		File f = shared_strips(compression, 1000);
		const uint32_t most = (4 * (f.size - 1000) + (1 << 20)) / 996 & ~1;
		free(f.data);
		for (int more = 0; more <= 2; more += 2) {
			f = shared_strips(compression, most + more);
			Picture p = ours(&f);
			if (p.status != (more ? 413 : 0))
				fail("%d for a file whose strips share %u bytes with compression %d", p.status, most + more, compression);
			free(p.pixels);
			free(f.data);
		}
	}
}

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 3000);
	listed = argc > 3;
	TIFFSetErrorHandler(NULL);
	TIFFSetWarningHandler(NULL);
	check_short_scan();
	check_old_lab();
	check_shared_strips();
	for (int i = 0; i < count; i++) {
		const Kind k = random_kind();
		const uint64_t start = seed;
		File f = write_file(&k);
		const int broken = !some(3);
		if (broken)
			damage(&f);
		Picture here = ours(&f);
		if (broken)
			damaged += here.status != 0;
		else {
			/* The library writes PixarLog data only right if it has the order of its own bytes. */
			if ((is_lossless(&k) && (k.compression != COMPRESSION_PIXARLOG || k.colors <= PHOTOMETRIC_RGB)) || (k.compression == COMPRESSION_PIXARLOG && k.colors <= PHOTOMETRIC_RGB && k.mode[1] == 'l'))
				compare_plain(&k, &here, start);
			if (k.compression == COMPRESSION_JPEG)
				check_formats(&f, here.status);
			if (!is_misread(&k)) {
				Picture there = reference(&f);
				compare(&k, &here, &there, 0);
				free(there.pixels);
			}
		}
		free(here.pixels);
		free(f.data);
		if (i % 8 == 0)
			check_old_jpeg();
	}
	printf("tiff: %ld and %ld old JPEG pictures are the same, %ld are only read here, %ld are damaged\n", compared, old_files, grown, damaged);
	return finish();
}
