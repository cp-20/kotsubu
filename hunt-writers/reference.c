/* Read the package's output with the host libraries. Represent pixels as RGBA.
 * Each request has six little-endian words, then either a file or all pixels. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <jpeglib.h>
#include <png.h>
#include <webp/decode.h>
#include <webp/demux.h>
#include <webp/encode.h>
#include <webp/mux.h>

typedef unsigned char Byte;
typedef struct { uint32_t op, size, w, h, frames, q; } Job;
static int number;
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "Request %d line %d failed %s\n", number, __LINE__, #x); exit(2); } } while (0)
static void send(const void *p, size_t n) { CHECK(n == 0 || fwrite(p, 1, n, stdout) == n); }
static void result(unsigned w, unsigned h, unsigned frames, unsigned size, unsigned flags, unsigned profile)
{
	const uint32_t head[] = {w,h,frames,size,flags,profile};
	send(head, sizeof(head));
}

static void read_webp(Job j, const Byte *p)
{
	WebPData data = {p, j.size}, icc = {0}, file = {0};
	WebPBitstreamFeatures features;
	CHECK(WebPGetFeatures(p, j.size, &features) == VP8_STATUS_OK);
	CHECK(features.width == (int) j.w && features.height == (int) j.h);
	CHECK(features.has_animation == (j.frames > 1));
	WebPMux *mux = WebPMuxCreate(&data, 0);
	CHECK(mux);
	uint32_t flags;
	CHECK(WebPMuxGetFeatures(mux, &flags) == WEBP_MUX_OK);
	CHECK(!!(flags & ANIMATION_FLAG) == (j.frames > 1));
	if (flags & ICCP_FLAG)
		CHECK(WebPMuxGetChunk(mux, "ICCP", &icc) == WEBP_MUX_OK);
	WebPDemuxer *demux = WebPDemux(&data);
	CHECK(demux && WebPDemuxGetI(demux, WEBP_FF_FRAME_COUNT) == j.frames);
	CHECK(WebPDemuxGetI(demux, WEBP_FF_CANVAS_WIDTH) == j.w && WebPDemuxGetI(demux, WEBP_FF_CANVAS_HEIGHT) == j.h);
	WebPAnimDecoder *d = WebPAnimDecoderNew(&data, NULL);
	WebPAnimInfo info;
	CHECK(d && WebPAnimDecoderGetInfo(d, &info));
	CHECK(info.canvas_width == j.w && info.canvas_height == j.h && info.frame_count == j.frames);
	result(j.w,j.h,j.frames,4 * j.w * j.h * j.frames,flags,icc.size);
	send(icc.bytes, icc.size);
	WebPIterator it;
	CHECK(WebPDemuxGetFrame(demux, 1, &it));
	unsigned end = 0;
	do {
		WebPMuxFrameInfo f;
		CHECK(WebPMuxGetFrame(mux, it.frame_num, &f) == WEBP_MUX_OK);
		CHECK(f.x_offset == it.x_offset && f.y_offset == it.y_offset);
		if (j.frames > 1) CHECK(f.duration == it.duration);
		int w, h, ms;
		Byte *frame = WebPDecodeRGBA(f.bitstream.bytes, f.bitstream.size, &w, &h);
		CHECK(frame && w == it.width && h == it.height);
		WebPFree(frame);
		WebPDataClear(&f.bitstream);
		CHECK(WebPAnimDecoderHasMoreFrames(d));
		CHECK(WebPAnimDecoderGetNext(d, &frame, &ms));
		end += it.duration;
		CHECK((unsigned) ms == end);
		send(frame, j.w * j.h * 4);
	} while (WebPDemuxNextFrame(&it));
	CHECK(!WebPAnimDecoderHasMoreFrames(d));
	WebPDemuxReleaseIterator(&it);
	WebPDemuxDelete(demux);
	WebPAnimDecoderDelete(d);
	CHECK(WebPMuxAssemble(mux, &file) == WEBP_MUX_OK);
	WebPDataClear(&file);
	WebPMuxDelete(mux);
}

static void hear(j_common_ptr c, int level)
{
	if (level < 0) {
		c->err->output_message(c);
		CHECK(0);
	}
}

static void read_jpeg(Job j, const Byte *p)
{
	struct jpeg_decompress_struct c;
	struct jpeg_error_mgr err;
	c.err = jpeg_std_error(&err);
	c.err->emit_message = hear;
	jpeg_create_decompress(&c);
	jpeg_save_markers(&c, JPEG_APP0 + 2, 0xffff);
	jpeg_mem_src(&c, p, j.size);
	CHECK(jpeg_read_header(&c, TRUE) == JPEG_HEADER_OK);
	CHECK(c.image_width == j.w && c.image_height == j.h && c.saw_JFIF_marker);
	CHECK(c.num_components == 3 && c.jpeg_color_space == JCS_YCbCr);
	CHECK(c.comp_info->h_samp_factor == (j.q < 90 ? 2 : 1) && c.comp_info->v_samp_factor == c.comp_info->h_samp_factor);
	c.out_color_space = JCS_EXT_RGBA;
	Byte *profile = NULL;
	unsigned size = 0;
	jpeg_read_icc_profile(&c, &profile, &size);
	result(j.w,j.h,1,4 * j.w * j.h,c.progressive_mode,size);
	send(profile,size);
	free(profile);
	CHECK(jpeg_start_decompress(&c));
	Byte *line = malloc(j.w * 4);
	while (c.output_scanline < c.output_height) {
		CHECK(jpeg_read_scanlines(&c, &line, 1) == 1);
		send(line, j.w * 4);
	}
	CHECK(jpeg_finish_decompress(&c));
	free(line);
	jpeg_destroy_decompress(&c);
}

typedef struct { const Byte *p; size_t n; } Reader;
static void take(png_structp p, Byte *out, size_t n)
{
	Reader *r = png_get_io_ptr(p);
	CHECK(r->n >= n);
	memcpy(out,r->p,n);
	r->p += n;
	r->n -= n;
}
static void bad(png_structp p, const char *why)
{
	(void)p;
	fprintf(stderr, "libpng %s\n", why);
	CHECK(0);
}
static void read_png(Job j, const Byte *p)
{
	Reader r = {p, j.size};
	png_structp s = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, bad, bad);
	png_infop info = png_create_info_struct(s);
	png_set_read_fn(s,&r,take);
	png_set_crc_action(s,PNG_CRC_ERROR_QUIT,PNG_CRC_ERROR_QUIT);
	png_set_benign_errors(s,0);
	png_read_info(s,info);
	CHECK(j.w == png_get_image_width(s,info) && j.h == png_get_image_height(s,info));
	Byte *profile = NULL;
	unsigned length = 0;
	int kind = png_get_color_type(s,info), compression = 0;
	char *name;
	png_get_iCCP(s,info,&name,&compression,&profile,&length);
	if (kind == PNG_COLOR_TYPE_PALETTE) png_set_palette_to_rgb(s);
	if (!(kind & PNG_COLOR_MASK_COLOR)) png_set_gray_to_rgb(s);
	if (png_get_valid(s,info,PNG_INFO_tRNS)) png_set_tRNS_to_alpha(s);
	else if (!(kind & PNG_COLOR_MASK_ALPHA)) png_set_add_alpha(s, 255, PNG_FILLER_AFTER);
	png_read_update_info(s,info);
	CHECK(png_get_rowbytes(s,info) == j.w * 4);
	result(j.w,j.h,1,j.w*j.h*4,kind,length);
	send(profile,length);
	Byte *line = malloc(j.w*4);
	for (unsigned row = 0; row < j.h; ++row) {
		png_read_row(s,line,NULL);
		send(line,j.w*4);
	}
	free(line);
	png_read_end(s,NULL);
	CHECK(r.n == 0);
	png_destroy_read_struct(&s, &info, NULL);
}

static void make_jpeg(Job j, Byte *p)
{
	struct jpeg_compress_struct c;
	struct jpeg_error_mgr err;
	c.err = jpeg_std_error(&err);
	c.err->emit_message = hear;
	jpeg_create_compress(&c);
	Byte *file = NULL;
	unsigned long n = 0;
	jpeg_mem_dest(&c,&file,&n);
	c.image_width = j.w;
	c.image_height = j.h;
	c.input_components = 4;
	c.in_color_space = JCS_EXT_RGBA;
	jpeg_set_defaults(&c);
	jpeg_set_quality(&c, j.q, TRUE);
	c.comp_info->h_samp_factor = c.comp_info->v_samp_factor = j.q < 90 ? 2 : 1;
	c.optimize_coding = TRUE;
	if (j.op == 4) jpeg_simple_progression(&c);
	jpeg_start_compress(&c, TRUE);
	while (c.next_scanline < j.h) {
		Byte *line = p + c.next_scanline * j.w * 4;
		for (unsigned x = 0; x < j.w; x++)
			for (int k = 0; k < 3; ++k) {
				Byte *v = line + 4*x;
				v[k] = 255 - ((255 - v[k]) * v[3] + 127) / 255;
			}
		CHECK(jpeg_write_scanlines(&c, &line, 1) == 1);
	}
	jpeg_finish_compress(&c);
	result(j.w,j.h,1,n,0,0);
	send(file, n);
	free(file);
	jpeg_destroy_compress(&c);
}

static void make_png(Job j, Byte *p)
{
	png_image image = {0};
	image.version = PNG_IMAGE_VERSION;
	image.width = j.w;
	image.height = j.h;
	int alpha = 0;
	for (unsigned i = 0; i < j.w*j.h; i++) alpha |= p[4*i+3] != 255;
	image.format = alpha ? PNG_FORMAT_RGBA : PNG_FORMAT_RGB;
	if (!alpha) for (unsigned i = 0; i < j.w*j.h; i++) memmove(p + 3*i, p + 4*i, 3);
	size_t n = PNG_IMAGE_PNG_SIZE_MAX(image);
	Byte *file = malloc(n);
	CHECK(png_image_write_to_memory(&image,file,&n,0,p,0,NULL));
	result(j.w,j.h,1,n,0,0);
	send(file,n);
	free(file);
}

static void make_webp(Job j, Byte *p)
{
	WebPPicture picture;
	WebPConfig cfg;
	WebPMemoryWriter writer;
	CHECK(WebPPictureInit(&picture) && WebPConfigInit(&cfg));
	cfg.lossless = 1;
	cfg.quality = j.q;
	cfg.exact = j.op == 6;
	picture.use_argb = 1;
	picture.width = j.w;
	picture.height = j.h;
	WebPMemoryWriterInit(&writer);
	picture.custom_ptr = &writer;
	picture.writer = WebPMemoryWrite;
	CHECK(WebPPictureImportRGBA(&picture,p,j.w*4));
	CHECK(WebPEncode(&cfg,&picture));
	result(j.w,j.h,1,writer.size,0,0);
	send(writer.mem,writer.size);
	WebPMemoryWriterClear(&writer);
	WebPPictureFree(&picture);
}

static void make_movie(Job j, Byte *p)
{
	WebPAnimEncoderOptions options;
	WebPConfig cfg;
	CHECK(WebPAnimEncoderOptionsInit(&options) && WebPConfigInit(&cfg));
	cfg.quality = j.q;
	cfg.lossless = j.q == 100;
	WebPAnimEncoder *enc = WebPAnimEncoderNew(j.w, j.h, &options);
	CHECK(enc);
	for (unsigned i = 0; i < j.frames; ++i) {
		WebPPicture pic;
		CHECK(WebPPictureInit(&pic));
		pic.width = j.w; pic.height = j.h; pic.use_argb = 1;
		CHECK(WebPPictureImportRGBA(&pic, p + 4*i*j.w*j.h, 4*j.w));
		CHECK(WebPAnimEncoderAdd(enc, &pic, 100*i, &cfg));
		WebPPictureFree(&pic);
	}
	CHECK(WebPAnimEncoderAdd(enc, NULL, 100*j.frames, NULL));
	WebPData file = {0};
	CHECK(WebPAnimEncoderAssemble(enc, &file));
	result(j.w,j.h,j.frames,file.size,0,0);
	send(file.bytes,file.size);
	WebPDataClear(&file);
	WebPAnimEncoderDelete(enc);
}

int main(void)
{
	Job j;
	while (fread(&j,sizeof(j),1,stdin) == 1) {
		number++;
		Byte *input = malloc(j.size);
		CHECK(fread(input,1,j.size,stdin) == j.size);
		if (j.op == 1) {
			if (*input == 0xff) read_jpeg(j,input);
			else if (*input == 0x89) read_png(j,input);
			else read_webp(j,input);
		}
		else if (j.op == 2) {
			Byte *file = NULL;
			size_t n = j.q == 100 ? WebPEncodeLosslessRGBA(input,j.w,j.h,j.w*4,&file) :
				WebPEncodeRGBA(input, j.w,j.h,j.w*4,(float)j.q,&file);
			CHECK(n);
			result(j.w,j.h,1,n,0,0);
			send(file,n);
			WebPFree(file);
		}
		else if (j.op == 3 || j.op == 4) make_jpeg(j,input);
		else if (j.op == 5) make_png(j,input);
		else if (j.op == 6 || j.op == 7) make_webp(j,input);
		else if (j.op == 8) make_movie(j,input);
		else CHECK(0);
		free(input);
	}
	return 0;
}
