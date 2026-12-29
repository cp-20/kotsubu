/* What a comparison with libwebp's decoder for lossy pictures has to know */
#pragma once
#include <stdint.h>
#include <string.h>
#include "src/dec/vp8i_dec.h"

static int
nearest(int v, int low, int high)
{
	return v < low ? low : v > high ? high : v;
}

/* A pass of the inverse transform (RFC 6386, 14.4) */
static void
exact_pass(const int in[4], int out[4])
{
	const int a = in[0] + in[2], b = in[0] - in[2];
	const int c = (in[1] * 35468 >> 16) - in[3] - (in[3] * 20091 >> 16);
	const int d = in[1] + (in[1] * 20091 >> 16) + (in[3] * 35468 >> 16);
	const int sums[4] = { a + d, b + c, b - c, a - d };
	memcpy(out, sums, sizeof(sums));
}

static long large_sums;

/* The library gets this for the comparison. Its own one has 16 bits for the last
 * sums, but in valid frames only the numbers before them always fit there. */
static void
exact_transform(const int16_t *in, uint8_t *to, int two)
{
	for (int k = 0; k <= two; k++, in += 16, to += 4) {
		int t[4][4], row[4];
		for (int x = 0; x < 4; x++)
			exact_pass((const int[]) { in[x], in[4 + x], in[8 + x], in[12 + x] }, t[x]);
		for (int y = 0; y < 4; y++) {
			for (int x = 0; x < 4; x++)
				row[x] = nearest(t[x][y], -32768, 32767);
			row[0] += 4;
			exact_pass(row, row);
			for (int x = 0; x < 4; x++) {
				large_sums += row[x] != nearest(row[x], -32768, 32767);
				to[BPS * y + x] = nearest(to[BPS * y + x] + (row[x] >> 3), 0, 255);
			}
		}
	}
}

static void
exact_transform_of_three(const int16_t *in, uint8_t *to)
{
	exact_transform(in, to, 0);
}

static void
use_exact_transforms(void)
{
	VP8DspInit();
	VP8Transform = exact_transform;
	VP8TransformAC3 = exact_transform_of_three;
}

/* Does the library know what these data of a VP8 chunk mean?
 *
 * It is wrong about segments without numbers, where it sets the numbers of the
 * frame to zero, and about filters beyond 63. No encoder writes a partition whose
 * first byte is 255. The library reads such ones in different ways: that depends on
 * when it loads the next bytes. */
static int
is_clear(const uint8_t *data, size_t size)
{
	int clear = size <= 10 || data[10] != 255;
	VP8Decoder *const d = VP8New();
	VP8Io io;
	if (!d || !VP8InitIo(&io))
		abort();
	io.data = data;
	io.data_size = size;
	if (VP8GetHeaders(d, &io)) {
		const VP8SegmentHeader *const s = &d->segment_hdr;
		int numbers = 0;
		for (int i = 0; s->use_segment && i < 4; i++) {
			const int level = s->filter_strength[i] + (s->absolute_delta ? 0 : d->filter_hdr.level);
			clear &= level == nearest(level, 0, 63);
			numbers |= s->quantizer[i] | s->filter_strength[i];
		}
		clear &= !s->use_segment || !s->absolute_delta || numbers;
		const uint8_t *const sizes = data + 10 + d->frm_hdr.partition_length, *part = sizes + 3 * d->num_parts_minus_one;
		for (uint32_t i = 0; i <= d->num_parts_minus_one && part < data + size; i++) {
			clear &= *part != 255;
			/* The last part has no size. It goes on up to the end. */
			if (i == d->num_parts_minus_one)
				break;
			part += sizes[3 * i] | sizes[3 * i + 1] << 8 | sizes[3 * i + 2] << 16;
		}
	}
	VP8Delete(d);
	return clear;
}
