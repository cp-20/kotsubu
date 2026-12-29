/* For the memory proofs of complete/avif.c. The contents and allocations
 * internal to libavif are outside these proofs. Its public structures have
 * their real types. The answers and image sizes can change on each call. */
#pragma once

int nondet_int(void);
size_t nondet_size(void);
uint64_t nondet_time(void);

avifDecoder *
avifDecoderCreate(void)
{
	avifDecoder *d = malloc(sizeof(*d));
	if (d)
		d->image = NULL;
	return d;
}

void
avifDecoderDestroy(avifDecoder *d)
{
	free(d->image);
	free(d);
}

avifResult
avifDecoderSetIOMemory(avifDecoder *d, const uint8_t *data, size_t size)
{
	__CPROVER_assert(__CPROVER_r_ok(d, sizeof(*d)), "there is a decoder for the file");
	__CPROVER_assert(__CPROVER_r_ok(data, size), "the file is in memory");
	return (avifResult) nondet_int();
}

avifResult
avifDecoderParse(avifDecoder *d)
{
	/* Any metadata, also no image at all. */
	d->image = malloc(sizeof(*d->image));
	d->imageCount = nondet_int();
	d->repetitionCount = nondet_int();
	return (avifResult) nondet_int();
}

avifBool
avifCropRectFromCleanApertureBox(avifCropRect *crop, const avifCleanApertureBox *clap, uint32_t w, uint32_t h, avifDiagnostics *diag)
{
	/* On success the box describes a nonempty rectangle of this image. */
	__CPROVER_assert(__CPROVER_r_ok(clap, sizeof(*clap)) && __CPROVER_r_ok(diag, sizeof(*diag)), "the box and diagnostics are in memory");
	*crop = (avifCropRect) { nondet_size(), nondet_size(), nondet_size(), nondet_size() };
	return nondet_int() && crop->width && crop->height &&
		(uint64_t) crop->x + crop->width <= w && (uint64_t) crop->y + crop->height <= h;
}

avifResult
avifDecoderNextImage(avifDecoder *d)
{
	/* The decoder owns the image. It can give it new contents or even
	 * replace it. Only success promises an image to the reader. */
	if (nondet_int()) {
		free(d->image);
		d->image = malloc(sizeof(*d->image));
		if (!d->image)
			return AVIF_RESULT_OUT_OF_MEMORY;
	}
	d->image->width = nondet_size();
	d->image->height = nondet_size();
	d->image->depth = nondet_size();
	d->imageTiming.ptsInTimescales = nondet_time();
	d->imageTiming.durationInTimescales = nondet_time();
	d->imageTiming.timescale = nondet_time();
	return (avifResult) nondet_int();
}

void
avifRGBImageSetDefaults(avifRGBImage *rgb, const avifImage *image)
{
	rgb->width = image->width;
	rgb->height = image->height;
	rgb->depth = image->depth;
	rgb->format = AVIF_RGB_FORMAT_RGBA;
	rgb->pixels = NULL;
	rgb->rowBytes = 0;
}

/* Both conversions get tightly packed rows of four bytes per pixel.
 * Check the size in 64 bits before asking about the buffer. */
static size_t
rgba_size(const avifImage *image, const avifRGBImage *rgb)
{
	__CPROVER_assert(image->width == rgb->width && image->height == rgb->height && rgb->depth == 8 &&
		rgb->format == AVIF_RGB_FORMAT_RGBA && (uint64_t) rgb->width * 4 == rgb->rowBytes, "the RGBA rows have the requested size");
	__CPROVER_assert((uint64_t) rgb->height * rgb->rowBytes <= UINT32_MAX, "the byte count fits in WebAssembly");
	const size_t bytes = 4u * rgb->width * rgb->height;
	__CPROVER_assert(__CPROVER_r_ok(rgb->pixels, bytes), "all RGBA rows fit in the buffer");
	return bytes;
}

avifResult
avifImageYUVToRGB(const avifImage *image, avifRGBImage *rgb)
{
	const size_t n = rgba_size(image, rgb), i = nondet_size();
	if (i < n)
		rgb->pixels[i] = nondet_int();
	return (avifResult) nondet_int();
}

avifResult
avifImageRGBToYUV(avifImage *image, const avifRGBImage *rgb)
{
	(void) rgba_size(image, rgb);
	return (avifResult) nondet_int();
}

avifImage *
avifImageCreate(uint32_t width, uint32_t height, uint32_t depth, avifPixelFormat format)
{
	avifImage *image = malloc(sizeof(*image));
	if (image) {
		image->width = width;
		image->height = height;
		image->depth = depth;
		image->yuvFormat = format;
	}
	return image;
}

void
avifImageDestroy(avifImage *image)
{
	free(image);
}

avifEncoder *
avifEncoderCreate(void)
{
	return malloc(sizeof(avifEncoder));
}

void
avifEncoderDestroy(avifEncoder *encoder)
{
	free(encoder);
}

avifResult
avifEncoderAddImage(avifEncoder *encoder, const avifImage *image, uint64_t duration, avifAddImageFlags flags)
{
	(void) duration;
	(void) flags;
	__CPROVER_assert(__CPROVER_r_ok(encoder, sizeof(*encoder)) && __CPROVER_r_ok(image, sizeof(*image)), "there is an encoder and an image");
	return (avifResult) nondet_int();
}

void
avifRWDataFree(avifRWData *out)
{
	free(out->data);
	*out = (avifRWData) { 0 };
}

avifResult
avifEncoderFinish(avifEncoder *encoder, avifRWData *out)
{
	__CPROVER_assert(__CPROVER_r_ok(encoder, sizeof(*encoder)), "there is an encoder to finish");
	/* The file may have a new block, even if the call fails. */
	if (nondet_int()) {
		avifRWDataFree(out);
		const size_t size = nondet_size();
		out->data = size ? malloc(size) : NULL;
		out->size = out->data ? size : 0;
	}
	return (avifResult) nondet_int();
}
