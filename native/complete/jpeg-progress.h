/* libjpeg-turbo's suspending source manager. No setjmp target or
 * borrowed pointer into the growable input is reused after a push. */
#include "flow.h"

typedef struct {
	Jpeg jpeg;
	size_t offset, skip;
	enum { JPEG_PREFIX, JPEG_COEFFICIENTS, JPEG_ROWS } stage;
} JpegProgress;

static boolean
jpeg_suspend(j_decompress_ptr c)
{
	(void) c;
	return FALSE;
}

/* skip_input_data cannot signal suspension to the marker reader. Carry
 * any pending skip over to the next prefix before resuming the decoder. */
static void
jpeg_skip(j_decompress_ptr c, long count)
{
	if (count <= 0)
		return;
	struct jpeg_source_mgr *src = c->src;
	JpegProgress *d = c->client_data;
	size_t n = count;
	if (n > src->bytes_in_buffer) {
		d->skip = n - src->bytes_in_buffer;
		n = src->bytes_in_buffer;
	}
	src->next_input_byte += n;
	src->bytes_in_buffer -= n;
}

void
drop_jpeg(void *decoder)
{
	JpegProgress *d = decoder;
	jpeg_destroy_decompress(&d->jpeg.info);
	free(d);
}

static int
jpeg_resume(Image *img, JpegProgress *d)
{
	struct jpeg_decompress_struct *c = &d->jpeg.info;
	int status;
	if (d->stage == JPEG_PREFIX) {
		if (jpeg_read_header(c, TRUE) != JPEG_HEADER_OK)
			return 100;
		/* Keep extended samples and high-memory progressive decodes
		 * on the contiguous path. Bound resident state between reads. */
		if (c->data_precision != 8 || c->master->lossless ||
			(jpeg_has_multiple_scans(c) && c->image_width * c->image_height > (2u << 20)))
			return 415;
		if ((status = jpeg_options(img, &d->jpeg)))
			return status;
		d->stage = JPEG_COEFFICIENTS;
	}
	if (d->stage == JPEG_COEFFICIENTS) {
		if (!jpeg_start_decompress(c))
			return 100;
		if ((status = jpeg_allocate(img, &d->jpeg)))
			return status;
		d->stage = JPEG_ROWS;
	}
	return jpeg_rows(img, c);
}

int
push_jpeg(Flow *f)
{
	Image *img = &f->image;
	JpegProgress *d = f->decoder;
	if (!d) {
		d = f->decoder = calloc(1, sizeof(*d));
		if (!d)
			return 413;
	}
	if (setjmp(d->jpeg.unwind))
		return 422;
	struct jpeg_decompress_struct *c = &d->jpeg.info;
	if (!c->src) {
		jpeg_begin(img, &d->jpeg);
		c->client_data = d;
		c->src->fill_input_buffer = jpeg_suspend;
		c->src->skip_input_data = jpeg_skip;
	}
	if (d->skip > img->len - d->offset)
		return 0;
	d->offset += d->skip;
	d->skip = 0;
	c->src->next_input_byte = img->src + d->offset;
	c->src->bytes_in_buffer = img->len - d->offset;
	int status = jpeg_resume(img, d);
	/* The restart point may be inside an older chunk, for example
	 * halfway through a Huffman-coded MCU or marker segment. */
	d->offset = img->len - c->src->bytes_in_buffer;
	f->rows = c->output_scanline;
	f->ready = !status;
	return status == 100 ? 0 : status;
}
