/* Single-threaded codec adapters for the compact Worker. Keep setjmp
 * inside the decoder's C frame. No longjmp may cross a Rust callback.
 */
#ifdef __EMSCRIPTEN__
#include <emscripten/emscripten.h>
#else
#define EMSCRIPTEN_KEEPALIVE
#endif
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define JPEG_INTERNALS
#include <jpeglib.h>
#if LIBJPEG_TURBO_VERSION_NUMBER != 3001003
#error "Review the libjpeg-turbo lossless mode interface"
#endif
#include "complete/jpeg.h"
#include <png.h>
#include <zlib.h>
#include <webp/decode.h>
#include <webp/encode.h>

#include "codec.h"
#ifdef PROXY_ICC_LIMIT
#include <webp/mux.h>
#endif
#ifdef RESIZE_SIMD
#include <wasm_simd128.h>
#endif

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
	 * count is capped at 12 MP. Even on wasm32 the products fit.
	 */
	size_t span = (count - 1) >> 8;
	for (unsigned i = 0; i < 256; i++) {
		size_t bin = (count - 1) * i >> 8;
		size_t within = span * ((i * 159 + 73) & 255) >> 8;
		const uint8_t *at = pixels + 4 * (bin + within);
		matches += !memcmp(at, at + 4, 4);
	}
	return matches * 100 >= percent * 256;
}

/* Count up to limit + 1 (at most 256) colors. Most photos exit within
 * one scanline. Exact VP8L preserves hidden RGB, so count it too there.
 * Keep zero as the empty slot and count it separately. */
unsigned
palette_count(const uint8_t *bgra, int w, int h, int stride, unsigned limit, int exact)
{
	uint32_t colors[512] = { 0 };
	uint32_t last = 0;
	unsigned count = 0;
	int zero = 0;
	for (int y = 0; y < h; y++) {
		const uint8_t *p = bgra + y * stride;
		for (int x = 0; x < w; x++, p += 4) {
			uint32_t pixel;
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
				pos = (pos + 1) & 511;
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

#ifdef PROXY_ICC_LIMIT
static uint32_t
icc_u32(const uint8_t *p)
{
	return (uint32_t) p[0] << 24 | (uint32_t) p[1] << 16 |
		(uint32_t) p[2] << 8 | p[3];
}

/* Keep the original colour space through resizing. A full-size decode in
 * the other engine is particularly costly for multi-megapixel images.
 * Limit this to a single small RGB display profile with a bounded tag
 * directory. The profile itself remains opaque to the resampler. */
int
keep_rgb_profile(Image *img, const uint8_t *p, size_t n)
{
	if (img->profile.size || n < 132 || n > PROXY_ICC_LIMIT || (n & 3) ||
		icc_u32(p) != n || (p[8] != 2 && p[8] != 4) ||
		memcmp(p + 12, "mntrRGB XYZ ", 12) || memcmp(p + 36, "acsp", 4))
		return 415;

	uint32_t count = icc_u32(p + 128);
	if (!count || count > (n - 132) / 12)
		return 415;
	for (uint32_t i = 0; i < count; i++) {
		uint32_t pos = icc_u32(p + 136 + i * 12);
		uint32_t len = icc_u32(p + 140 + i * 12);
		if ((pos & 3) || pos < 132 + count * 12 || pos > n ||
			len < 8 || len > n - pos)
			return 415;
	}
	WebPData profile = { p, n };
	return WebPDataCopy(&profile, &img->profile) ? 0 : 413;
}

int
add_rgb_profile(const WebPData *profile, WebPData *encoded)
{
	WebPMux *mux = WebPMuxCreate(encoded, 0);
	if (!mux)
		return 413;
	WebPData output = { 0 };
	WebPMuxError result = WebPMuxSetChunk(mux, "ICCP", profile, 0);
	if (result == WEBP_MUX_OK)
		result = WebPMuxAssemble(mux, &output);
	WebPMuxDelete(mux);
	if (result != WEBP_MUX_OK) {
		WebPDataClear(&output);
		return result == WEBP_MUX_MEMORY_ERROR ? 413 : 422;
	}
	WebPDataClear(encoded);
	*encoded = output;
	return 0;
}
#endif

int
dimensions_limit(Image *img, int w, int h, int pixels)
{
	if (w < 1 || h < 1 || w > 8192 || h > 8192 || w * h > pixels)
		return 413;
	/* Fit in display coordinates first. The resizer applies EXIF after
	 * filtering, so the two bounds must be exchanged before filtering. */
	int x = img->transpose ? img->bound_h : img->bound_w;
	int y = img->transpose ? img->bound_w : img->bound_h;
	if (x == 0 || x > w)
		x = w;
	if (y == 0 || y > h)
		y = h;
	img->source_w = img->transpose ? h : w;
	img->source_h = img->transpose ? w : h;
	img->width = x * h <= y * w ? x : w * y / h;
	img->height = x * h <= y * w ? h * x / w : y;
	if (!img->width)
		img->width = 1;
	if (!img->height)
		img->height = 1;
	img->resized = w != img->width || h != img->height;
	/* The encoder's scratch buffers share one bounded Wasm memory. */
	if (img->width * img->height > (img->lossless ? 2400000 : 6000000))
		return 413;
	return 0;
}

int
dimensions(Image *img, int w, int h)
{
	return dimensions_limit(img, w, h, 12000000);
}

int
prepare(Image *img, int w, int h, int orientation, int alpha)
{
	img->frame = calloc((size_t) img->width * img->height, 4);
	if (!img->frame)
		return 413;
	if (w != img->width || h != img->height || orientation != 1 ||
		img->pad_x || img->pad_y) {
		img->filter = resize_new(w, h, img->width, img->height,
			orientation, alpha, img->pad_x, img->pad_y, img->kernel);
		if (!img->filter)
			return 413;
		if (orientation >= 5) {
			int swap = img->width;
			img->width = img->height;
			img->height = swap;
		}
	}
	return 0;
}

typedef struct {
	struct jpeg_error_mgr errors;
	jmp_buf unwind;
	struct jpeg_decompress_struct info;
	int orientation;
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
	if (level < 0)
		jpeg_fail(cinfo);
}

#ifdef JPEG_SIMD
void use_jpeg_simd(j_decompress_ptr c);
#endif

static void
jpeg_begin(Image *img, Jpeg *jpeg)
{
	struct jpeg_decompress_struct *c = &jpeg->info;
	c->err = jpeg_std_error(&jpeg->errors);
	c->err->error_exit = jpeg_fail;
	c->err->emit_message = jpeg_message;
	jpeg_create_decompress(c);
	jpeg_mem_src(c, img->src, img->len);
	jpeg_save_markers(c, JPEG_APP0 + 1, 65535);
	jpeg_save_markers(c, JPEG_APP0 + 2, 65535);
}

static int
jpeg_options(Image *img, Jpeg *jpeg)
{
	struct jpeg_decompress_struct *c = &jpeg->info;
	/* Sequential JPEGs include common 4032x3024 camera images. Decode
	 * scaled scanlines directly into the resize ring. Multi-scan files
	 * can retain a whole image of coefficients before scaling. */
	int pixels = 12 * 1024 * 1024;
	if (jpeg_has_multiple_scans(c) && c->image_width * c->image_height > (2u << 20))
		img->general = 1;
	int status;
	if (c->data_precision < 2 || c->data_precision > 16)
		return 415;
	const int predictive = c->master->lossless;
	const int extended = c->data_precision != 8 || predictive;
	int cmyk = c->num_components == 4;
	if (cmyk || extended)
		img->general = 1;
	JOCTET *icc = NULL;
	unsigned len = 0;
	if (jpeg_read_icc_profile(c, &icc, &len)) {
		img->general = 1;
		status = save_profile(img, icc, len);
		free(icc);
		if (status)
			return status;
	}
	int orientation = 1;
	int exif_seen = 0;
	for (jpeg_saved_marker_ptr m = c->marker_list; m; m = m->next) {
		if (!exif_seen && m->marker == JPEG_APP0 + 1 && m->data_length >= 6 &&
			!memcmp(m->data, "Exif\0\0", 6)) {
			orientation = exif_orientation(m->data, m->data_length);
			exif_seen = 1;
		}
	}

	img->transpose = orientation >= 5;
	status = dimensions_limit(img, c->image_width, c->image_height, pixels);
	if (status)
		return status;
	/* Pick the smallest supported scaled IDCT which covers both axes.
	 * This also handles odd dimensions and thumbnails just above 1/8.
	 */
	int sx = 8 * (img->width - 1) / c->image_width + 1;
	int sy = 8 * (img->height - 1) / c->image_height + 1;
	c->scale_num = sx > sy ? sx : sy;
	/* A half-scale IDCT on small, odd 4:2:0 images can misregister the
	 * chroma at high-contrast edges. Keep full sampling in that case.
	 */
	if (c->scale_num >= 4 && c->image_width * c->image_height <= 512 * 512 &&
		((c->image_width | c->image_height) & 1))
		c->scale_num = 8;
	c->scale_denom = 8;
	c->out_color_space = JCS_EXT_BGRA;
	if (cmyk)
		c->out_color_space = JCS_CMYK;
	if (predictive) {
		/* Lossless JPEG uses no DCT and cannot scale its scanlines. */
		c->scale_denom = c->scale_num = 8;
		c->out_color_space = c->jpeg_color_space;
	}
	jpeg->orientation = orientation;
	return 0;
}

static int
jpeg_allocate(Image *img, Jpeg *jpeg)
{
	struct jpeg_decompress_struct *c = &jpeg->info;
#ifdef JPEG_SIMD
	use_jpeg_simd(c);
#endif
	/* libjpeg-turbo resets the scale to 1/1 in predictive mode. */
	img->pad_x = c->scale_denom * c->output_width - c->scale_num * c->image_width;
	img->pad_y = c->scale_denom * c->output_height - c->scale_num * c->image_height;
	int status = prepare(img, c->output_width, c->output_height, jpeg->orientation, 0);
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

/* 100 indicates a suspended decoder. Only the growing-input reader
 * can resume it. The contiguous source rejects a premature EOF. */
static int
jpeg_rows(Image *img, struct jpeg_decompress_struct *c)
{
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
			return 100;
		if (cmyk) {
			unsigned inv = c->saw_Adobe_marker ? 0 : 255;
			for (unsigned i = 0; i < c->output_width; ++i) {
				uint8_t *p = row + i * 4;
				unsigned k = p[3] ^ inv, cyan = p[0] ^ inv;
				p[0] = ((p[2] ^ inv) * k + 127) / 255;
				p[1] = ((p[1] ^ inv) * k + 127) / 255;
				p[2] = (cyan * k + 127) / 255;
				p[3] = 255;
			}
		}
		if (img->filter && !resize_row(img->filter, row, img->frame))
			return 422;
	}
	return jpeg_finish_decompress(c) ? 0 : 100;
}

static int
read_jpeg(Image *img, Jpeg *jpeg)
{
	struct jpeg_decompress_struct *c = &jpeg->info;
	if (setjmp(jpeg->unwind))
		return 422;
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
	status = jpeg_rows(img, c);
	return status == 100 ? 422 : status;
}

#include "complete/jpeg-progress.h"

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

static void
png_warning_ignore(png_structp png, png_const_charp message)
{
}


#ifdef RESIZE_SIMD
/* Four adjacent BGRA pixels become two sums. Keep both axes wide
 * until the final rounding, matching the Q14 area filter exactly.
 */
static inline v128_t
sum_pairs(const uint8_t *p)
{
	v128_t a = wasm_v128_load(p);
	return wasm_u16x8_extadd_pairwise_u8x16(wasm_i8x16_shuffle(a, a,
		0, 4, 1, 5, 2, 6, 3, 7, 8, 12, 9, 13, 10, 14, 11, 15));
}

static inline v128_t
box_pair(const uint8_t *a, const uint8_t *b)
{
	v128_t sum = wasm_i16x8_add(sum_pairs(a), sum_pairs(b));
	return wasm_u16x8_shr(wasm_i16x8_add(sum, wasm_i16x8_splat(2)), 2);
}

/* The write cursor never overtakes a source row, including the first
 * two rows. Opaque inputs need no alpha normalization. */
static void
opaque_half(uint8_t *pixels, int width, int height)
{
	uint8_t *dst = pixels;
	for (int y = 0; y < height; y++) {
		const uint8_t *a = pixels + 16 * y * width;
		const uint8_t *b = a + 8 * width;
		int x = 0;
		for (; x + 4 <= width; x += 4, a += 32, b += 32, dst += 16) {
			v128_t l = box_pair(a, b);
			v128_t r = box_pair(a + 16, b + 16);
			wasm_v128_store(dst, wasm_u8x16_narrow_i16x8(l, r));
		}
		for (; x < width; x++, a += 8, b += 8, dst += 4)
			for (int c = 0; c < 4; c++)
				dst[c] = (a[c] + a[c + 4] + b[c] + b[c + 4] + 2) >> 2;
	}
}
#endif

int
from_pixels(Image *img, int w, int h, int orientation, int alpha)
{
	if (w == img->width && h == img->height && orientation == 1) {
		img->frame = img->scratch;
		img->scratch = NULL;
		return 0;
	}
	if (!img->kernel && (has_runs(img->scratch, w * h, 75) || palette_art(img->scratch, w * h)))
		img->kernel = KERNEL_AREA;
#ifdef RESIZE_SIMD
	if (img->kernel == KERNEL_AREA && !alpha && orientation == 1 &&
		w == 2 * img->width && h == 2 * img->height) {
		opaque_half(img->scratch, img->width, img->height);
		img->frame = img->scratch;
		img->scratch = NULL;
		return 0;
	}
#endif
	int status = prepare(img, w, h, orientation, alpha);
	if (status)
		return status;
	if (orientation == 1)
		return resize_frame(img->filter, img->scratch, img->frame, 0, h) ? 0 : 422;
	for (int y = 0; y < h; y++)
		if (!resize_row(img->filter, img->scratch + y * w * 4, img->frame))
			return 422;
	return 0;
}

/* eXIf may follow IDAT. Check chunk bounds and the eXIf CRC before
 * decoding the first scanline, including for an APNG with a poster. */
static int
png_orientation(const Image *img)
{
	for (size_t off = 8; off + 12 <= img->len;) {
		const uint8_t *p = img->src + off;
		uint32_t n = png_get_uint_32(p);
		if (n > img->len - off - 12 || !memcmp(p + 4, "IEND", 4))
			break;
		if (!memcmp(p + 4, "eXIf", 4) && crc32(0, p + 4, n + 4) == png_get_uint_32(p + n + 8))
			return exif_orientation(p + 8, n);
		off += n + 12;
	}
	return 1;
}

static int
read_png(Image *img, png_structp png, png_infop info)
{
	img->orientation = png_orientation(img);
	/* Standard libpng can silently ignore the APNG animation control
	 * chunk. Delegate these files rather than returning the first frame.
	 */
	size_t pos = 8;
	for (; pos + 12 <= img->len;) {
		const uint8_t *p = img->src + pos;
		uint32_t len = png_get_uint_32(p);
		if (len > img->len - pos - 12)
			return 422;
		if (!memcmp(p + 4, "acTL", 4))
			return 416;
		if (!memcmp(p + 4, "IDAT", 4))
			break;
		pos += len + 12;
	}
	if (pos + 12 > img->len)
		return 422;
	if (setjmp(png_jmpbuf(png)))
		return 422;
	png_set_read_fn(png, img, png_read_memory);
	png_set_chunk_malloc_max(png, 1024 * 1024);
	png_set_chunk_cache_max(png, 32);
	png_read_info(png, info);
	int w = png_get_image_width(png, info);
	int h = png_get_image_height(png, info);
	int orientation = 1;
	orientation = img->orientation;
	img->transpose = orientation >= 5;
	int status = dimensions_limit(img, w, h, 16 << 20);
	if (status)
		return status;
	png_charp name;
	png_bytep profile;
	png_uint_32 bytes;
	int method;
	if (png_get_iCCP(png, info, &name, &method, &profile, &bytes)) {
		if ((status = save_profile(img, profile, bytes)))
			return status;
	}
	else {
		double gamma;
		if (png_get_gAMA(png, info, &gamma) && gamma > 0.0)
			png_set_gamma(png, 2.2, gamma);
	}
	int type = png_get_color_type(png, info);
	int alpha = (type & PNG_COLOR_MASK_ALPHA) || png_get_valid(png, info, PNG_INFO_tRNS);
	/* libpng can finish producing pixels before it checks the zlib
	 * trailer. Treat failures in that final read as decoder errors too.
	 * Keep its normal handling of optional metadata in png_read_info.
	 */
	png_set_benign_errors(png, 0);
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
	status = prepare(img, w, h, orientation, alpha);
	if (status)
		return status;
	/* Adam7 revisits rows. Preserve only those inputs that require it.
	 */
	if (img->filter && !(img->scratch = calloc(passes > 1 ? h : 1, w * 4)))
		return 413;
	for (int pass = 0; pass < passes; pass++)
		for (int y = 0; y < h; y++) {
			uint8_t *row = img->filter
				? img->scratch + (passes > 1 ? y * w * 4 : 0)
				: img->frame + y * w * 4;
			png_read_row(png, row, NULL);
			if (pass == passes - 1 && img->filter &&
				!resize_row(img->filter, row, img->frame))
				return 422;
		}
	png_read_end(png, NULL);
	return 0;
}

static int
read_webp(Image *img)
{
	WebPBitstreamFeatures f;
	if (WebPGetFeatures(img->src, img->len, &f) != VP8_STATUS_OK)
		return 422;
	if (f.has_animation)
		return 415;
	int orientation = 1;
	for (size_t pos = 12; pos + 8 <= img->len;) {
		uint32_t length;
		const uint8_t *chunk = img->src + pos;
		/* RIFF lengths and wasm32 words are little-endian. */
		memcpy(&length, chunk + 4, 4);
		if (length > img->len - pos - 8)
			return 422;
		if (!memcmp(chunk, "EXIF", 4)) {
			orientation = exif_orientation(chunk + 8, length);
		}
		if (!memcmp(chunk, "ICCP", 4)) {
			int status = save_profile(img, chunk + 8, length);
			if (status)
				return status;
		}
		pos += 8 + length + (length & 1);
	}
	img->transpose = orientation >= 5;
	int status = dimensions(img, f.width, f.height);
	if (status)
		return status;
	status = prepare(img, f.width, f.height, orientation, f.has_alpha);
	if (status)
		return status;
	int stride = f.width * 4;
	size_t bytes = (size_t) stride * f.height;
	if (img->filter && !(img->scratch = malloc(bytes)))
		return 413;
	uint8_t *pixels = img->filter ? img->scratch : img->frame;
	if (!WebPDecodeBGRAInto(img->src, img->len, pixels, bytes, stride))
		return 422;
	if (img->filter)
		for (int y = 0; y < f.height; y++)
			if (!resize_row(img->filter, pixels + y * stride, img->frame))
				return 422;
	return 0;
}

int
decode_still(Image *img)
{
	if (img->len >= 5 && !memcmp(img->src, "<svg ", 5)) {
		extern int stamp_svg(const uint8_t *, size_t, uint8_t *, unsigned);
		if (img->size < 1 || img->size > 128 || img->len > 32768)
			return 415;
		img->width = img->height = img->size;
		img->source_w = img->source_h = 36;
		img->frame = malloc(4 * img->size * img->size);
		if (!img->frame)
			return 413;
		int ok = stamp_svg(img->src, img->len, img->frame, img->size);
		return ok ? 0 : 415;
	}
	if (img->len >= 3 && !memcmp(img->src, "\377\330\377", 3)) {
		Jpeg jpeg = { 0 };
		int result = read_jpeg(img, &jpeg);
		jpeg_destroy_decompress(&jpeg.info);
		return result;
	}
	if (img->len >= 8 && !png_sig_cmp(img->src, 0, 8)) {
		/* The compact decoder rejects unsupported features before it
		 * coalesces IDAT in place. Retry only unmodified inputs. */
		if (img->len >= 33 && png_get_uint_32(img->src + 16) <= 4096 &&
			png_get_uint_32(img->src + 20) <= 4096) {
			int status = proxy_png(img);
			if (status != 415)
				return status;
			WebPDataClear(&img->profile);
		}
		img->general = 1;
		png_structp png = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL,
			png_fail, png_warning_ignore);
		if (!png)
			return 413;
		png_infop info = png_create_info_struct(png);
		/* The PNG read callback advances src/len. Encoding decisions
		 * after a successful decode still inspect the file signature. */
		uint8_t *src = img->src;
		size_t len = img->len;
		int result = info ? read_png(img, png, info) : 413;
		img->src = src;
		img->len = len;
		png_destroy_read_struct(&png, &info, NULL);
		return result;
	}
	if (img->len >= 12 && !memcmp(img->src, "RIFF", 4) &&
		!memcmp(img->src + 8, "WEBP", 4))
		return read_webp(img);

	return 415;
}

/* Decode directly to BGRA. On wasm32 this is libwebp's native ARGB word
 * layout. An exact VP8L encode can borrow the original canvas or a strided
 * subrectangle. For VP8, release a still frame after the YUV conversion.
 */
int
encode_rect(const WebPConfig *config, const uint8_t *bgra, int stride,
	int w, int h, uint8_t **release, WebPData *out)
{
	WebPPicture pic;
	WebPMemoryWriter writer;

	if (!WebPPictureInit(&pic))
		return 500;
	pic.width = w;
	pic.height = h;
	pic.use_argb = config->lossless;
	WebPMemoryWriterInit(&writer);
	pic.writer = WebPMemoryWrite;
	pic.custom_ptr = &writer;

	int imported = 1;
	int encoded;
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
	if (config->lossless && config->exact) {
		pic.argb = (uint32_t *) bgra;
		pic.argb_stride = stride / 4;
	}
	else
#endif
	{
		imported = WebPPictureImportBGRA(&pic, bgra, stride);
		if (release) {
			free(*release);
			*release = NULL;
		}
	}
	encoded = imported && WebPEncode(config, &pic);
	if (!encoded) {
		int result = !imported || pic.error_code == VP8_ENC_ERROR_OUT_OF_MEMORY ||
				pic.error_code == VP8_ENC_ERROR_BITSTREAM_OUT_OF_MEMORY
			? 413 : 422;
		WebPPictureFree(&pic);
		WebPMemoryWriterClear(&writer);
		return result;
	}
	WebPPictureFree(&pic);
	out->bytes = writer.mem;
	out->size = writer.size;
	return 0;
}


void
prepare_encoding(Image *img, WebPConfig *config, unsigned index)
{
	/* Small palettes usually beat high-quality VP8 in both size and CPU.
	 * Decide once per animation so colors cannot flicker between codecs.
	 * A blank intro tells us too little about the following frames. */
	if (!index && !config->lossless && config->quality >= 90 && img->src[0] != 0xff) {
		unsigned limit = img->src[0] == '<' ? 255 : 64;
		unsigned n = palette_count(img->frame, img->width, img->height,
			img->width * 4, limit, 1);
		if (n <= limit && (!img->animated || n > 1)) {
			config->lossless = config->exact = 1;
			config->method = 1;
			config->quality = 20;
		}
	}
}

EMSCRIPTEN_KEEPALIVE
void
free_output(void *data)
{
	WebPFree(data);
}
