/* Decodes pictures of HEIC files: intra pictures of ITU-T H.265 (HEVC). They become ready row by
 * row, so only a few rows have to be in memory. */
#pragma once
#include <stddef.h>
#include <stdint.h>

/* A picture in a file: the content of its hvcC box, and its data with 4 bytes for
 * the size of each unit */
typedef struct {
	const uint8_t *sets, *data;
	uint32_t sets_size, size;
} HevcSource;

typedef struct {
	/* In pixels, and how many of them are not visible: left, right, top, bottom */
	int w, h, hidden[4];
	/* 0: only brightness, 1: 4:2:0, 2: 4:2:2, 3: 4:4:4 */
	int chroma;
	/* Bits of each sample of the first plane and of the others */
	int bits[2];
	/* As in ITU-T H.273: primaries, transfer and matrix */
	int full_range, colors[3];
	/* The side of the largest blocks, and how many columns of tiles there are */
	int side, columns;
} HevcInfo;

typedef struct HevcDecoder HevcDecoder;

/* Opens a picture. A rough one is without the filters that smooth it. Other blocks don't need these, so all errors stay small.
 * `like` can be the decoder of another picture with the same place for its sets, or NULL. Returns 0, 413, 415 for features that
 * no HEIC reader has, or 422 for a damaged picture. The data has to stay there until hevc_free(). */
int hevc_open(HevcDecoder **decoder, HevcInfo *info, const HevcSource *source, int rough, const HevcDecoder *like);
void hevc_free(HevcDecoder *d);

/* Decodes the next row of the largest blocks. `planes` are where it starts, and their strides are in
 * samples. The last HEVC_LATE rows above it have to be there still, because filters change them. Up to 15 bytes behind each row are
 * read. All rows are final except for the last HEVC_LATE ones, until the picture ends. */
enum { HEVC_LATE = 4 };
void hevc_rows(HevcDecoder *d, void *const planes[3], const int stride[3]);
