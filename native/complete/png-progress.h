/* Included by proxy-png.c. The filters, color expansion, ICC handling
 * and kernels must stay identical to the contiguous-input path. */
#include "flow.h"

enum { PNG_BLOCK_ROWS = 16 };
typedef struct {
	Header header;
	size_t pos, fed;
	int channels, stride, step, large, ended, notes;
	uint8_t *raw;
	z_stream z;
} PngProgress;

void
drop_png(void *decoder)
{
	PngProgress *d = decoder;
	if (d->z.state)
		inflateEnd(&d->z);
	free(d->raw);
	free(d);
}

static int
png_begin(Image *img, PngProgress *d)
{
	Header *s = &d->header;
	int status = header(img, s, &d->pos);
	if (status)
		return status;
	status = dimensions_limit(img, s->w, s->h, s->depth == 16 ? 8 << 20 : 16 << 20);
	if (status)
		return status;
	d->large = s->w > 512 || s->h > 512;
	d->channels = s->type == 2 ? 3 : s->type == 6 ? 4 : s->type == 4 ? 2 : 1;
	d->step = s->depth == 16 ? d->channels * 2 : d->channels;
	d->stride = 1 + (s->w * d->channels * s->depth + 7) / 8;
	if (d->large) {
		if (!img->resized)
			return 415;
		img->kernel = KERNEL_AREA;
		if ((status = prepare(img, s->w, s->h, 1, s->alpha)))
			return status;
		if (!img->filter)
			return 415;
	}
	img->scratch = malloc(4 * s->w * (d->large ? 1 : s->h));
	d->raw = malloc((PNG_BLOCK_ROWS + 1) * d->stride + 16);
	if (!d->raw || !img->scratch || inflateInit(&d->z) != Z_OK)
		return 413;
	memset(d->raw, 0, d->stride);
	return 0;
}

static int
png_inflate(Flow *f, PngProgress *d, const uint8_t *data, size_t bytes)
{
	Header *s = &d->header;
	Image *img = &f->image;
	z_stream *z = &d->z;
	if (d->ended)
		return 422;
	z->next_in = (Bytef *) data;
	z->avail_in = bytes;
	while (z->avail_in) {
		int count = s->h - f->rows;
		if (count > PNG_BLOCK_ROWS)
			count = PNG_BLOCK_ROWS;
		const int last = f->rows + count == s->h;
		if (!z->avail_out) {
			z->next_out = d->raw + d->stride;
			/* One spare byte detects an overlong final row. */
			z->avail_out = count * d->stride + last;
		}
		int result = inflate(z, Z_NO_FLUSH);
		if (result == Z_STREAM_END) {
			if (!last || z->avail_out != 1 || z->avail_in)
				return 422;
			d->ended = 1;
		}
		else if (result != Z_OK || (last && !z->avail_out))
			return 422;
		else if (z->avail_out)
			break;
		for (int j = 0; j < count; ++j) {
			uint8_t *row = d->raw + (j + 1) * d->stride + 1;
			uint8_t *dst = img->scratch + (d->large ? 0 : 4 * s->w * f->rows);
			if (unpack_row(s, row, d->stride, d->step, d->channels, j + 1 < count, dst) ||
				(d->large && !resize_row(img->filter, dst, img->frame)))
				return 422;
			++f->rows;
		}
		if (!last)
			memcpy(d->raw, d->raw + count * d->stride, d->stride);
	}
	z->next_in = NULL;
	return z->avail_in ? 422 : 0;
}

int
push_png(Flow *f)
{
	Image *img = &f->image;
	PngProgress *d = f->decoder;
	if (!d) {
		d = f->decoder = calloc(1, sizeof(*d));
		if (!d)
			return 413;
		d->pos = 33;
	}
	while (d->pos + 12 <= img->len) {
		const uint8_t *p = img->src + d->pos;
		size_t n = read_be32(p);
		if (n > (8u << 20) - d->pos - 12)
			return 422;
		const int complete = d->pos + n + 12 <= img->len;
		if (!memcmp(p + 4, "IDAT", 4)) {
			if (d->notes)
				return 422;
			if (!d->raw) {
				int status = png_begin(img, d);
				if (status)
					return status;
			}
			size_t have = img->len - d->pos - 8;
			if (have > n)
				have = n;
			if (have > d->fed && png_inflate(f, d, p + 8 + d->fed, have - d->fed))
				return 422;
			d->fed = have;
		}
		else if (d->raw) {
			if (!memcmp(p + 4, "IEND", 4)) {
				if (!d->ended || n || d->pos + 12 != img->len || read_be32(p + 8) != 0xae426082u)
					return 422;
				if (!d->large) {
					Header *s = &d->header;
					int status = from_pixels(img, s->w, s->h, 1, s->alpha);
					if (status)
						return status;
				}
				f->ready = 1;
				return 0;
			}
			/* In particular, late eXIf requires decoding again in the
			 * right orientation. Do not publish the speculative pixels. */
			if (!png_note(p + 4, n))
				return 415;
			d->notes = 1;
		}
		if (!complete)
			break;
		/* header() checks the prefix once, when the first IDAT starts. */
		if (d->raw && chunk_crc(p + 4, 4 + n) != read_be32(p + 8 + n))
			return 422;
		d->pos += n + 12;
		d->fed = 0;
	}
	return 0;
}
