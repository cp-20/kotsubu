/* Single-threaded codec adapters for the compact Worker. Keep setjmp
 * inside the decoder's C frame.
 */
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define JPEG_INTERNALS
#include <jpeglib.h>
#include <jerror.h>
#if LIBJPEG_TURBO_VERSION_NUMBER != 3001003
#error "Review the libjpeg-turbo lossless mode interface"
#endif
#include "complete/jpeg.h"
#include <png.h>
#include <zlib.h>
#include <webp/decode.h>
#include <webp/encode.h>

#include "bmp.h"
#include "codec.h"
#include "jpeg-data.h"
#include "jpeg-reader.h"
#include "png-chunks.h"
#include "png-reader.h"
#include "vp8/encoder.h"
#include "webp-reader.h"

/* Look for runs of the same color. Sample across the whole canvas, so
 * a transparent border alone doesn't classify a photograph as line art.
 */
int
has_runs(const uint8_t *pixels, size_t count, unsigned percent)
{
	if (count < 2)
		return 0;
	unsigned matches = 0;
	/* A fixed stride samples just the row boundaries on 256x256 icons.
	 * Jitter within each of 256 strata using a permutation of [0, 255].
	 */
	const size_t span = (count - 1) >> 8, rest = (count - 1) & 255;
	for (unsigned i = 0; i < 256; i++)
	COUNTS(i, 256, matches)
	{
		/* (count - 1) * i >> 8, but these products fit for all pictures. */
		size_t bin = span * i + (rest * i >> 8);
		size_t within = span * ((i * 159 + 73) & 255) >> 8;
		const uint8_t *at = pixels + 4 * (bin + within);
		matches += !memcmp(at, at + 4, 4);
	}
	return matches * 100 >= percent * 256;
}

/* Count up to limit + 1 (at most 256) colors. Most photos exit within
 * one scanline. Exact VP8L preserves hidden RGB, so count it too there.
 * Keep zero as the empty slot and count it separately.
 *
 * A color is in the first of 512 places which its bits choose, or behind other
 * colors that follow each other from there on. So with n colors, everything is
 * empty from place 512 + n on. There are less than 256, so each search ends. */
#define PLACES_TAKEN(colors, n) (n <= 255 && every(i, 512 + 256, colors[i] == 0 || (unsigned) i < 512 + n))
unsigned
palette_count(const uint8_t *bgra, int w, int h, int stride, unsigned limit, int exact)
{
	uint32_t colors[512 + 256] = { 0 };
	uint32_t last = 0;
	unsigned count = 0;
	int zero = 0;
	for (int y = 0; y < h; y++)
	LOOP(
		writes(y, last, count, zero, whole(colors))
		keeps(y >= 0 && y <= h && PLACES_TAKEN(colors, count))
		lessens(h - y)
	)
	{
		const uint8_t *p = bgra + y * stride;
		WALKS(p);
		for (int x = 0; x < w; x++, p += 4)
		LOOP(
			writes(x, p, last, count, zero, whole(colors))
			keeps(x >= 0 && x <= w && WALKED(p, 4 * x) && PLACES_TAKEN(colors, count))
			lessens(w - x)
		)
		{
			uint32_t pixel;
			AGAIN(p);
			memcpy(&pixel, p, 4);
			if (pixel == 0) {
				zero = exact;
				continue;
			}
			if (pixel == last || (!exact && !p[3]))
				continue;
			last = pixel;
			unsigned pos = (pixel * 2654435761u) >> 23;
			while (colors[pos] && colors[pos] != pixel)
			LOOP(writes(pos) keeps(pos <= 512 + count) lessens(512 + count - pos))
				pos++;
			if (!colors[pos]) {
				if (++count > limit || count == 256)
					return count;
				colors[pos] = pixel;
			}
		}
	}
	return count + zero;
}

int
palette_art(const uint8_t *bgra, size_t pixels)
{
	return palette_count(bgra, (int) pixels, 1, 0, 32, 0) <= 32;
}

int
dimensions_limit(Image *img, int w, int h, int pixels)
{
	if (w < 1 || h < 1)
		return 422;
	if (!acceptable(w, h, pixels))
		return 413;
	/* Fit in display coordinates first. The resizer applies EXIF after
	 * filtering, so the two bounds must be exchanged before filtering. */
	const int x = bounded(w, img->transpose ? img->bound_h : img->bound_w);
	const int y = bounded(h, img->transpose ? img->bound_w : img->bound_h);
	img->source_w = img->transpose ? h : w;
	img->source_h = img->transpose ? w : h;
	img->width = fit_width(w, h, x, y);
	img->height = fit_height(w, h, x, y);
	img->resized = w != img->width || h != img->height;
	return acceptable(img->width, img->height, img->lossless ? MOST_LOSSLESS : MOST_RESULT) ? 0 : 413;
}

int
dimensions(Image *img, int w, int h)
{
	return dimensions_limit(img, w, h, MOST_PIXELS);
}

static void
exchange_sides(Image *img)
{
	const int swap = img->width;
	img->width = img->height;
	img->height = swap;
	exchanged(img->width, img->height);
}

int
new_frame(Image *img)
{
	const size_t size = picture_size(img->width, img->height);
	img->frame = img->animated ? calloc(1, size) : malloc(size);
	return img->frame ? 0 : 413;
}

void
free_frame(Image *img)
{
	free(img->frame);
	img->frame = NULL;
}

void
free_source(Image *img)
{
	resize_free(img->filter);
	free(img->scratch);
	free(img->src);
	img->filter = NULL;
	img->scratch = img->src = NULL;
}

int
prepare(Image *img, int w, int h, int orientation, int alpha)
{
	if (w != img->width || h != img->height || orientation != 1 ||
		img->pad_x || img->pad_y) {
		img->filter = resize_new(w, h, img->width, img->height,
			orientation, alpha, img->pad_x, img->pad_y, img->kernel);
		if (!img->filter)
			return 413;
		if (orientation >= 5)
			exchange_sides(img);
	}
	return new_frame(img);
}

int
prepare_planes(Image *img, int orientation)
{
	if (orientation >= 5)
		exchange_sides(img);
	img->planes = malloc(planes_bytes(img));
	return img->planes ? 0 : 413;
}

typedef struct {
	struct jpeg_error_mgr errors;
	jmp_buf unwind;
	struct jpeg_decompress_struct info;
	const uint8_t *file;
	JpegData data;
	int adobe;                   /* Is there a segment of Adobe's programs? */
} Jpeg;

static void
jpeg_fail(j_common_ptr cinfo)
{
	Jpeg *jpeg = (Jpeg *) cinfo->err;

	longjmp(jpeg->unwind, 1);
}

static void
jpeg_message(j_common_ptr cinfo, int level)
{
	if (level >= 0)
		return;
	switch (cinfo->err->msg_code) {
	case JWRN_BOGUS_ICC:         /* Without its profile, the picture is still good. */
	/* These don't change what the picture is. Old files have strange versions, or
	 * don't say that they have all levels. Some cameras write a few bytes too many. */
	case JWRN_JFIF_MAJOR:
	case JWRN_ADOBE_XFORM:
	case JWRN_NOT_SEQUENTIAL:
	case JWRN_EXTRANEOUS_DATA:
		return;
	}
	jpeg_fail(cinfo);
}

static int
jpeg_status(const Jpeg *jpeg)
{
	switch (jpeg->errors.msg_code) {
	case JERR_OUT_OF_MEMORY:
		return 413;
	case JERR_COMPONENT_COUNT:
	case JERR_CONVERSION_NOTIMPL:
	case JERR_EMPTY_IMAGE:       /* its height follows after the first scan */
	case JERR_FRACT_SAMPLE_NOTIMPL:
	case JERR_SOF_UNSUPPORTED:
		return 415;
	default:
		return 422;
	}
}

/* Look at a segment without a copy. libjpeg would keep one of each, and a file
 * can have more than a million. */
static boolean
jpeg_segment(j_decompress_ptr c)
{
	Jpeg *const jpeg = (Jpeg *) c->err;
	struct jpeg_source_mgr *const src = c->src;
	const uint8_t *const p = src->next_input_byte;
	const size_t left = src->bytes_in_buffer, n = left < 2 ? 0 : p[0] << 8 | p[1];
	if (n < 2 || n > left)
		jpeg_fail((j_common_ptr) c);
	take_jpeg_data(&jpeg->data, c->unread_marker, jpeg->file, p + 2 - jpeg->file, n - 2);
	src->next_input_byte += n;
	src->bytes_in_buffer -= n;
	return TRUE;
}

static void
jpeg_begin(Image *img, Jpeg *jpeg)
{
	struct jpeg_decompress_struct *c = &jpeg->info;
	c->err = jpeg_std_error(&jpeg->errors);
	c->err->error_exit = jpeg_fail;
	c->err->emit_message = jpeg_message;
	jpeg_create_decompress(c);
	jpeg_mem_src(c, img->src, img->len);
	jpeg->file = img->src;
	jpeg_set_marker_processor(c, JPEG_APP0 + 1, jpeg_segment);
	jpeg_set_marker_processor(c, JPEG_APP0 + 2, jpeg_segment);
}

static int
jpeg_options(Image *img, Jpeg *jpeg)
{
	struct jpeg_decompress_struct *c = &jpeg->info;
	/* Decode scaled scanlines directly into the resize ring. Files with several
	 * scans need memory for all coefficients. There is always enough of it up
	 * to MOST_RARE_PIXELS, and often for more. */
	if (c->data_precision < 2 || c->data_precision > 16)
		return 415;
	int status = keep_jpeg_profile(&jpeg->data, img);
	if (status)
		return status;
	if (!jpeg->data.orientation)
		jpeg->data.orientation = 1;
	img->transpose = jpeg->data.orientation >= 5;
	/* One behind the first scan is too late. */
	jpeg->adobe = c->saw_Adobe_marker;
	status = dimensions_limit(img, c->image_width, c->image_height, MOST_JPEG_PIXELS);
	if (status)
		return status;
	c->scale_num = jpeg_scale(c->image_width, c->image_height, img->width, img->height);
	c->scale_denom = 8;
	c->out_color_space = c->num_components == 4 ? JCS_CMYK : JCS_EXT_BGRA;
	if (c->master->lossless) {
		/* Lossless JPEG uses no DCT and cannot scale its scanlines. */
		c->scale_num = 8;
		c->out_color_space = c->jpeg_color_space;
	}
	/* Show what the file says, even if it only has the averages of its blocks. */
	c->do_block_smoothing = FALSE;
	return 0;
}

static int
jpeg_allocate(Image *img, Jpeg *jpeg)
{
	struct jpeg_decompress_struct *c = &jpeg->info;
	/* libjpeg-turbo resets the scale to 1/1 in predictive mode. */
	img->pad_x = c->scale_denom * c->output_width - c->scale_num * c->image_width;
	img->pad_y = c->scale_denom * c->output_height - c->scale_num * c->image_height;
	int status = prepare(img, c->output_width, c->output_height, jpeg->data.orientation, 0);
	if (status)
		return status;
	if (c->data_precision != 8 || c->master->lossless) {
		if (!(img->scratch = malloc(12 * c->output_width)))
			return 413;
	}
	else
	if (img->filter && !(img->scratch = malloc(4 * c->output_width)))
		return 413;
	return 0;
}

static int
jpeg_rows(Image *img, Jpeg *jpeg)
{
	struct jpeg_decompress_struct *const c = &jpeg->info;
	const int cmyk = c->num_components == 4;
	const int extended = c->data_precision != 8 || c->master->lossless;
	while (c->output_scanline < c->output_height) {
		JSAMPROW row = img->filter ? img->scratch
								   : img->frame + c->output_scanline * c->output_width * 4;
		if (extended) {
			if (!jpeg_extended_row(c, img->scratch + 4 * c->output_width, row))
				return 422;
		}
		else
		if (jpeg_read_scanlines(c, &row, 1) != 1)
			return 422;
		if (cmyk) {
			unsigned inv = jpeg->adobe ? 0 : 255;
			for (unsigned i = 0; i < c->output_width; ++i) {
				uint8_t *p = row + i * 4;
				unsigned k = p[3] ^ inv, cyan = p[0] ^ inv;
				p[0] = ((p[2] ^ inv) * k + 127) / 255;
				p[1] = ((p[1] ^ inv) * k + 127) / 255;
				p[2] = (cyan * k + 127) / 255;
				p[3] = 255;
			}
		}
		if (img->filter)
			resize_rows(img->filter, row, 0, 1, img->frame);
	}
	return jpeg_finish_decompress(c) ? 0 : 422;
}

static int
read_jpeg(Image *img, Jpeg *jpeg)
{
	struct jpeg_decompress_struct *c = &jpeg->info;
	if (setjmp(jpeg->unwind))
		return jpeg_status(jpeg);
	jpeg_begin(img, jpeg);
	if (jpeg_read_header(c, TRUE) != JPEG_HEADER_OK)
		return 422;
	int status = jpeg_options(img, jpeg);
	if (status)
		return status;
	if (!jpeg_start_decompress(c))
		return 422;
	if ((status = jpeg_allocate(img, jpeg)))
		return status;
	return jpeg_rows(img, jpeg);
}

static void
png_read_memory(png_structp png, png_bytep output, png_size_t n)
{
	Image *img = png_get_io_ptr(png);
	if (n > img->len)
		png_error(png, "Truncated PNG");
	memcpy(output, img->src, n);
	img->src += n;
	img->len -= n;
}

static void
png_fail(png_structp png, png_const_charp message)
{
	png_longjmp(png, 1);
}

/* The rows of an interlaced picture that are decoded at a time, out of all,
 * and whether the header is complete */
typedef struct {
	int first, rows, all, strict;
} Band;

/* Take the whole picture, or half of its rows, or a quarter, as long as there is
 * more memory than this for the next call of read_png(). A careful attempt takes
 * no more than the proofs have room for. */
static int
reserve_band(Image *img, Band *band, int w)
{
	enum { REST = 1 << 20 };
	const int row = 4 * w, least = BAND_BYTES / row;
	int rows = band->all;
	for (; !img->careful && rows > least; rows /= 2) {
		uint8_t *const found = malloc(rows * row + REST);
		if (found) {
			img->scratch = realloc(found, rows * row);
			break;
		}
	}
	if (!img->scratch) {
		if (rows > least)
			rows = least;
		img->scratch = malloc(rows * row);
	}
	band->rows = rows;
	return img->scratch ? 0 : 413;
}

/* libpng only warns about damage after the last row. Like other programs,
 * ignore more data than necessary. */
static void
png_warn(png_structp png, png_const_charp message)
{
	const Band *const band = png_get_error_ptr(png);
	if (band->strict && !strstr(message, "Extra compressed data") && !strstr(message, "Too many IDATs found"))
		png_fail(png, message);
}

int
from_pixels(Image *img, int w, int h, int orientation, int alpha)
{
	if (w == img->width && h == img->height && orientation == 1) {
		img->frame = img->scratch;
		img->scratch = NULL;
		return 0;
	}
	const size_t pixels = product(w, h);
	if (!img->kernel && (has_runs(img->scratch, pixels, 75) || palette_art(img->scratch, pixels)))
		img->kernel = KERNEL_AREA;
	int status = prepare(img, w, h, orientation, alpha);
	if (!status)
		resize_frame(img->filter, img->scratch, img->frame);
	return status;
}

/* libpng ignores what makes a file an animation, and would only read the first
 * picture. That is right if it's the only frame. */
static int
check_start(const Image *img)
{
	int elsewhere = 0;           /* Is there only one frame, but not this picture? */
	for (size_t at = 8, n; (n = chunk_size(img->src, img->len, at)); at += n) {
		const uint32_t type = chunk_type(img->src + at);
		if (type == ACTL) {
			if (n != 12 + 8 || png_get_uint_32(img->src + at + 8) != 1)
				return 416;
			elsewhere = 1;
		}
		else if (type == FCTL)
			elsewhere = 0;
		else if (type == IDAT)
			return elsewhere ? 416 : 0;
	}
	return 422;
}

/* What png-reader.c leaves to libpng: interlaced files and those which need
 * gamma correction. If there isn't enough memory for all pixels of an
 * interlaced one, call this again until no rows are left. */
static int
read_png(Image *img, png_structp png, png_infop info, Band *band)
{
	const int found = png_orientation(img->src, img->len), orientation = found ? found : 1;
	int status = check_start(img);
	if (status)
		return status;
	band->strict = 0;
	if (setjmp(png_jmpbuf(png)))
		return 422;
	png_set_read_fn(png, img, png_read_memory);
	/* Skip everything else that is not necessary, like texts. */
	png_set_keep_unknown_chunks(png, PNG_HANDLE_CHUNK_NEVER, NULL, -1);
	png_set_keep_unknown_chunks(png, PNG_HANDLE_CHUNK_AS_DEFAULT, (png_const_bytep) "gAMA\0iCCP\0sRGB", 3);
	png_set_chunk_malloc_max(png, 1024 * 1024);
	png_read_info(png, info);
	int w = png_get_image_width(png, info);
	int h = png_get_image_height(png, info);
	if (!band->rows) {
		img->transpose = orientation >= 5;
		if ((status = dimensions(img, w, h)))
			return status;
	}
	png_charp name;
	png_bytep profile;
	png_uint_32 bytes;
	int method;
	if (png_get_iCCP(png, info, &name, &method, &profile, &bytes)) {
		if (!band->rows && (status = save_profile(img, profile, bytes)))
			return status;
	}
	else {
		double gamma;
		if (png_get_gAMA(png, info, &gamma) && gamma > 0.0)
			png_set_gamma(png, 2.2, gamma);
	}
	int type = png_get_color_type(png, info);
	int alpha = (type & PNG_COLOR_MASK_ALPHA) || png_get_valid(png, info, PNG_INFO_tRNS);
	/* Before, it warned about optional metadata. */
	band->strict = 1;
	/* An index behind the palette is black. */
	png_set_check_for_invalid_index(png, 0);
	/* libpng checks IEND with the ancillary CRC policy. */
	png_set_crc_action(png, PNG_CRC_ERROR_QUIT, PNG_CRC_ERROR_QUIT);
	png_set_expand(png);
	if (png_get_bit_depth(png, info) == 16)
		png_set_strip_16(png);
	if (!(type & PNG_COLOR_MASK_COLOR))
		png_set_gray_to_rgb(png);
	if (!alpha)
		png_set_add_alpha(png, 255, PNG_FILLER_AFTER);
	png_set_bgr(png);
	int passes = png_set_interlace_handling(png);
	png_read_update_info(png, info);
	if (png_get_rowbytes(png, info) != (size_t) w * 4)
		return 422;
	/* Inspect small avatars before choosing a kernel. Staging costs at
	 * most 256 KiB. Large non-interlaced images still stream by row.
	 */
	if (w <= 256 && h <= 256 && (w > img->width || h > img->height)) {
		if (!(img->scratch = calloc(h, w * 4)))
			return 413;
		for (int pass = 0; pass < passes; pass++)
			for (int y = 0; y < h; y++)
				png_read_row(png, img->scratch + y * w * 4, NULL);
		png_read_end(png, NULL);
		return from_pixels(img, w, h, orientation, alpha);
	}
	if (!band->rows) {
		if ((status = prepare(img, w, h, orientation, alpha)))
			return status;
		band->all = h;
		band->rows = 1;
		/* Each pass adds to the rows of an interlaced picture, so they have to
		 * wait. */
		if (img->filter && passes > 1)
			status = reserve_band(img, band, w);
		else if (img->filter && !(img->scratch = malloc(4 * w)))
			status = 413;
		if (status)
			return status;
	}
	if (!img->filter || passes == 1) {
		for (int pass = 0; pass < passes; pass++)
			for (int y = 0; y < h; y++) {
				uint8_t *const row = img->filter ? img->scratch : img->frame + y * w * 4;
				png_read_row(png, row, NULL);
				if (img->filter)
					resize_rows(img->filter, row, 0, 1, img->frame);
			}
		band->first = h;
	}
	else {
		const int first = band->first, rows = h - first < band->rows ? h - first : band->rows;
		for (int pass = 0; pass < passes; pass++)
			for (int y = 0; y < (pass < passes - 1 ? h : first + rows); y++)
				png_read_row(png, y < first || y >= first + rows ? NULL : img->scratch + (y - first) * w * 4, NULL);
		resize_rows(img->filter, img->scratch, w * 4, rows, img->frame);
		band->first = first + rows;
	}
	if (band->first == h)
		png_read_end(png, NULL);
	return 0;
}

typedef struct {
	const Image *img;
	uint32_t *next;              /* row of the frame */
	uint32_t opaque;             /* bits to set */
	uint32_t *all;               /* the bits which all pixels have, or NULL */
	Rect part;                   /* where the picture is on the canvas */
	uint32_t *row;               /* of the canvas, if that is larger */
} WebpRows;

static void
take_webp(void *to, const uint8_t *rows, int stride, int count)
{
	WebpRows *const t = to;
	const Image *const img = t->img;
	for (int y = 0; t->all && y < count; y++) {
		const uint32_t *const row = (const uint32_t *) (rows + y * stride);
		uint32_t all = *t->all;
		for (int x = 0; x < t->part.w; x++)
			all &= row[x];
		*t->all = all;
	}
	if (img->filter) {
		resize_rows(img->filter, rows, stride, count, img->frame);
		return;
	}
	for (; count--; rows += stride, t->next += img->width) {
		const uint32_t *const row = (const uint32_t *) rows;
		for (int x = 0; x < img->width; x++)
			t->next[x] = row[x] | t->opaque;
	}
}

/* The rest of the canvas is transparent. */
static void
take_part(void *to, const uint8_t *rows, int stride, int count)
{
	const WebpRows *const t = to;
	for (; count--; rows += stride) {
		memcpy(t->row + t->part.x, rows, 4 * t->part.w);
		take_webp(to, (const uint8_t *) t->row, 0, 1);
	}
}

static int
read_part(WebpRows *t, const WebpPicture *p, int w, int h)
{
	t->row = calloc(w, 4);
	if (!t->row)
		return 413;
	for (int y = 0; y < t->part.y; y++)
		take_webp(t, (const uint8_t *) t->row, 0, 1);
	const int status = webp_read(t->img->src, p, take_part, t);
	memset(t->row, 0, 4 * w);
	for (int y = t->part.y + t->part.h; !status && y < h; y++)
		take_webp(t, (const uint8_t *) t->row, 0, 1);
	free(t->row);
	return status;
}

static int
read_webp(Image *img)
{
	WebpFile f;
	int status = webp_file(&f, img->src, img->len);
	if (status)
		return status;
	if (f.frames > 1)
		return 416;
	/* An animation with a single frame is a still picture. */
	WebpFrame only = { .place = { 0, 0, f.w, f.h }, .picture = f.still };
	if (f.frames && (status = webp_frame(&f, img->src, &only)))
		return status;
	const int whole = only.place.w == f.w && only.place.h == f.h;
	const int orientation = f.exif.at ? exif_orientation(img->src + f.exif.at, f.exif.size) : 1;
	if (f.profile.at && (status = save_profile(img, img->src + f.profile.at, f.profile.size)))
		return status;
	img->transpose = orientation >= 5;
	if ((status = dimensions(img, f.w, f.h)))
		return status;
	const Image before = *img;
	for (int alpha = only.picture.translucent || !whole;; alpha = 1) {
		if ((status = prepare(img, f.w, f.h, orientation, alpha)))
			return status;
		uint32_t all = 0xff000000;
		WebpRows to = { .img = img, .next = (uint32_t *) img->frame, .opaque = alpha ? 0 : 0xff000000,
			.all = only.picture.lossless && !alpha ? &all : NULL, .part = only.place };
		status = whole ? webp_read(img->src, &only.picture, take_webp, &to) : read_part(&to, &only.picture, f.w, f.h);
		/* A lossless picture says whether it has alpha, but that is only a hint. */
		if (status || all >> 24 == 255)
			return status;
		resize_free(img->filter);
		free_frame(img);
		*img = before;
	}
}

static int
read_bmp(Image *img)
{
	Bitmap b;
	int status = read_bitmap(&b, img->src, img->len);
	if (!status)
		status = dimensions(img, b.w, b.h);
	if (status)
		return status;
	img->general = 1;
	if (!(img->scratch = malloc((size_t) 4 * b.w * b.h)))
		return 413;
	status = read_bitmap_pixels(&b, img->src, img->len, (uint32_t *) img->scratch);
	return status ? status : from_pixels(img, b.w, b.h, 1, b.fields[3].most > 0);
}

int
decode_still(Image *img)
{
	if (img->len >= 3 && !memcmp(img->src, "\377\330\377", 3)) {
		const Image before = *img;
		JpegReader *reader = jpeg_reader_new();
		const int status = reader ? jpeg_reader_push(reader, img, 1) : 413;
		jpeg_reader_free(reader);
		if (status != 415)
			return status;
		resize_free(img->filter);
		free_frame(img);
		free(img->planes);
		WebPDataClear(&img->profile);
		*img = before;
		img->general = 1;
		Jpeg jpeg = { 0 };
		int result = read_jpeg(img, &jpeg);
		jpeg_destroy_decompress(&jpeg.info);
		return result;
	}
	if (img->len >= 8 && !png_sig_cmp(img->src, 0, 8)) {
		PngReader *reader = png_reader_new();
		const int status = reader ? png_reader_push(reader, img, 1) : 413;
		png_reader_free(reader);
		if (status != 415)
			return status;
		img->general = 1;
		int result;
		Band band = { 0 };
		do {
			png_structp png = png_create_read_struct(PNG_LIBPNG_VER_STRING, &band,
				png_fail, png_warn);
			if (!png)
				return 413;
			png_infop info = png_create_info_struct(png);
			/* The PNG read callback advances src/len. Encoding decisions
			 * after a successful decode still inspect the file signature. */
			uint8_t *src = img->src;
			size_t len = img->len;
			result = info ? read_png(img, png, info, &band) : 413;
			img->src = src;
			img->len = len;
			png_destroy_read_struct(&png, &info, NULL);
		} while (!result && band.first < band.all);
		return result;
	}
	if (img->len >= 12 && !memcmp(img->src, "RIFF", 4) &&
		!memcmp(img->src + 8, "WEBP", 4))
		return read_webp(img);
	if (img->len >= 2 && !memcmp(img->src, "BM", 2))
		return read_bmp(img);

	return 415;
}

void
prepare_encoding(const Image *img, WebPConfig *config)
{
	/* Small palettes usually beat high-quality VP8 in both size and CPU.
	 * Decide once per animation so colors cannot flicker between codecs.
	 * A blank intro tells us too little about the following frames. */
	if (config->lossless || config->quality < 90 || img->type == 0xff)
		return;
	const unsigned limit = img->type == '<' ? 255 : 64;
	const unsigned n = palette_count(img->frame, img->width, img->height, img->width * 4, limit, 1);
	if (n <= limit && (!img->animated || n > 1)) {
		config->lossless = config->exact = 1;
		config->method = 1;
		config->quality = 20;
	}
}
