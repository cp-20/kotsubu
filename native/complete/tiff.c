/* Read the first IFD, including its orientation.
 * A read-only TIFFClientOpen is used instead of a virtual filesystem. */
#include "../codec.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <tiffio.h>
#include <webp/encode.h>
#include "tiff-tags.h"

/* libtiff calls these functions of libwebp for writing files, which nothing
 * here does. The linker replaces them, or all of the encoder would be linked. */
int
__wrap_WebPEncode(const WebPConfig *config, WebPPicture *picture)
{
	return 0;
}

int
__wrap_WebPPictureImportRGB(WebPPicture *picture, const uint8_t *rgb, int stride)
{
	return 0;
}

int
__wrap_WebPPictureImportRGBA(WebPPicture *picture, const uint8_t *rgba, int stride)
{
	return 0;
}

typedef struct {
	uint8_t *data;
	size_t len, pos;
} Input;

static tmsize_t
read_bytes(thandle_t f, void *data, tmsize_t n)
{
	Input *in = f;
	if (n < 0)
		return -1;
	if ((size_t) n > in->len - in->pos)
		n = in->len - in->pos;
	memcpy(data, in->data + in->pos, n);
	in->pos += n;
	return n;
}

static toff_t
seek_bytes(thandle_t f, toff_t off, int origin)
{
	Input *in = f;
	if (origin == SEEK_CUR)
		off += in->pos;
	else if (origin == SEEK_END)
		off += in->len;
	else if (origin != SEEK_SET)
		return (toff_t) -1;
	if (off > in->len)
		return (toff_t) -1;
	return in->pos = (size_t) off;
}

static int
map_bytes(thandle_t f, void **data, toff_t *size)
{
	Input *in = f;
	*data = in->data;
	*size = in->len;
	return 1;
}

static tmsize_t no_write(thandle_t f, void *p, tmsize_t n) { return -1; }
static int no_close(thandle_t f) { return 0; }
static toff_t size_bytes(thandle_t f) { return ((Input *) f)->len; }
static void no_unmap(thandle_t f, void *p, toff_t n) {}
static int quiet(TIFF *t, void *data, const char *m, const char *fmt, va_list args) { return 1; }

static uint8_t
straight(unsigned x, unsigned a)
{
	if (a == 255 || !a)
		return x;
	return x >= a ? 255 : (x * 255 + a / 2) / a;
}

static uint8_t
sample(const uint8_t *p, int bytes)
{
	if (bytes == 1)
		return *p;
	if (bytes == 2) {
		uint16_t v;
		memcpy(&v, p, 2);
		return (v + 128u) / 257;
	}
	float v;
	memcpy(&v, p, 4);
	return !(v > 0) ? 0 : v >= 1 ? 255 : (uint8_t) (255 * v + 0.5f);
}

/* TIFFReadRGBAImage associates the color with alpha, irreversibly
 * changing transparent and nearly transparent samples. Read ordinary
 * strips directly and never materialize a second full canvas. */
static int
scanlines(Image *img, TIFF *t, unsigned w, unsigned h, int orientation,
	int gray, int invert, int samples, int bytes, int alpha, int associated)
{
	tmsize_t line = TIFFScanlineSize(t);
	if (line <= 0 || (size_t) line != w * samples * bytes)
		return 422;
	int status = prepare(img, w, h, orientation, alpha);
	if (status)
		return status;
	img->scratch = malloc(line + 4 * w);
	if (!img->scratch)
		return 413;
	for (unsigned y = 0; y < h; y++) {
		if (TIFFReadScanline(t, img->scratch, y, 0) < 0)
			return 422;
		const uint8_t *p = img->scratch;
		uint8_t *row = img->filter ? img->scratch + line : img->frame + 4 * w * y;
		for (unsigned x = 0; x < w; ++x, p += samples * bytes) {
			unsigned a = alpha ? sample(p + (samples - 1) * bytes, bytes) : 255;
			unsigned r = sample(p, bytes);
			if (invert)
				r = 255 - r;
			unsigned g = gray ? r : sample(p + bytes, bytes);
			unsigned b = gray ? r : sample(p + 2 * bytes, bytes);
			row[x * 4] = associated ? straight(b, a) : b;
			row[x * 4 + 1] = associated ? straight(g, a) : g;
			row[x * 4 + 2] = associated ? straight(r, a) : r;
			row[x * 4 + 3] = a;
		}
		if (img->filter)
			resize_rows(img->filter, row, 0, 1, img->frame);
	}
	return 0;
}

static int
first_page(Image *img, TIFF *t)
{
	uint32_t w, h, len;
	void *bytes;
	uint16_t orientation, type, bits, samples, format, planar, count, *extras, compression;
	if (!TIFFGetField(t, TIFFTAG_IMAGEWIDTH, &w) || !TIFFGetField(t, TIFFTAG_IMAGELENGTH, &h))
		return 422;
	if (w > 8192 || h > 8192)
		return 413;
	TIFFGetFieldDefaulted(t, TIFFTAG_COMPRESSION, &compression);
	if (!TIFFIsCODECConfigured(compression))
		return 415;
	TIFFGetFieldDefaulted(t, TIFFTAG_ORIENTATION, &orientation);
	TIFFGetFieldDefaulted(t, TIFFTAG_BITSPERSAMPLE, &bits);
	TIFFGetFieldDefaulted(t, TIFFTAG_SAMPLESPERPIXEL, &samples);
	TIFFGetFieldDefaulted(t, TIFFTAG_SAMPLEFORMAT, &format);
	TIFFGetFieldDefaulted(t, TIFFTAG_PLANARCONFIG, &planar);
	if (!TIFFGetField(t, TIFFTAG_PHOTOMETRIC, &type))
		type = samples == 1 ? PHOTOMETRIC_MINISBLACK : PHOTOMETRIC_RGB;
	/* Signed numbers would need a range, and complex ones have no color. */
	if (format == SAMPLEFORMAT_INT || format > SAMPLEFORMAT_VOID)
		return 415;
	/* More samples than colors are transparency, unless the file denies it. */
	const int extra = TIFFGetField(t, TIFFTAG_EXTRASAMPLES, &count, &extras) && count ? extras[0] : EXTRASAMPLE_UNASSALPHA;
	const int associated = extra == EXTRASAMPLE_ASSOCALPHA, unknown = extra == EXTRASAMPLE_UNSPECIFIED;
	img->general = 1;
	img->transpose = orientation >= 5;
	int status = dimensions_limit(img, w, h, MOST_TIFF_PIXELS);
	if (status)
		return status;
	if (TIFFGetField(t, TIFFTAG_ICCPROFILE, &len, &bytes) &&
		(status = save_profile(img, bytes, len)))
		return status;
	const int gray = type == PHOTOMETRIC_MINISWHITE || type == PHOTOMETRIC_MINISBLACK;
	if (!TIFFIsTiled(t) && planar == PLANARCONFIG_CONTIG &&
		((gray && (samples == 1 || samples == 2)) ||
			(type == PHOTOMETRIC_RGB && (samples == 3 || samples == 4))) &&
		((format == SAMPLEFORMAT_UINT && (bits == 8 || bits == 16)) ||
			(format == SAMPLEFORMAT_IEEEFP && bits == 32)))
		return scanlines(img, t, w, h, orientation, gray, type == PHOTOMETRIC_MINISWHITE,
			samples, bits / 8, samples == (gray ? 2 : 4) && !unknown, associated);

	/* Let libtiff interpret packed, tiled, planar and indexed data.
	 * Apply EXIF ourselves once, including the four axis-swapping cases. */
	TIFFRGBAImage image;
	char message[1024];
	if (!TIFFSetField(t, TIFFTAG_ORIENTATION, ORIENTATION_TOPLEFT))
		return 422;
	if (!TIFFRGBAImageOK(t, message) || !TIFFRGBAImageBegin(&image, t, 1, message))
		return 415;
	image.req_orientation = ORIENTATION_TOPLEFT;
	img->scratch = malloc(4 * w * h);
	const int good = img->scratch && TIFFRGBAImageGet(&image, (uint32_t *) img->scratch, w, h);
	TIFFRGBAImageEnd(&image);
	if (!good)
		return img->scratch ? 422 : 413;
	for (uint32_t i = 0; i < w * h; i++) {
		uint8_t *p = img->scratch + 4 * i;
		if (unknown)
			p[3] = 255;
		unsigned r = p[0];
		p[0] = straight(p[2], p[3]);
		p[1] = straight(p[1], p[3]);
		p[2] = straight(r, p[3]);
	}
	return from_pixels(img, w, h, orientation, 1);
}

int
decode_tiff(Image *img)
{
	if (!tiff_tags(img->src, img->len))
		return 413;
	Input in = { img->src, img->len, 0 };
	TIFFOpenOptions *opts = TIFFOpenOptionsAlloc();
	if (!opts)
		return 413;
	TIFFOpenOptionsSetErrorHandlerExtR(opts, quiet, NULL);
	TIFFOpenOptionsSetWarningHandlerExtR(opts, quiet, NULL);
	/* With M, libtiff takes the data from map_bytes() without a copy. */
	TIFF *t = TIFFClientOpenExt("image", "rM", &in, read_bytes, no_write,
		seek_bytes, no_close, size_bytes, map_bytes, no_unmap, opts);
	TIFFOpenOptionsFree(opts);
	if (!t)
		return 422;
	int status = first_page(img, t);
	TIFFClose(t);
	return status;
}
