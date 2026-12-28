/* Original arguments, return codes, counters and complete output pieces
 * for the small calls in WriterCalls.lean. Each appends behind two bytes. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../../alpha-mask.h"
#include "../../deflate.h"
#include "../../jpeg-writer.h"

enum { ROOM = 1 << 20 };
static const uint8_t start[] = { 99, 18 };

static void
begin(Output *out)
{
	size_t room;
	if (!output_room(out, ROOM, ROOM, &room) || room < ROOM || !output_write(out, start, sizeof(start)))
		abort();
}

static void
pieces(const char *name, int status, Output *out)
{
	printf("%s %d %u %zu", name, status, ROOM, out->size);
	for (Piece *p = out->first; p; p = p->next)
		for (size_t i = 0; i < p->size; i++)
			printf(" %u", p->data[i]);
	puts("");
	output_clear(out);
}

static void
buffer(const char *name, int status, Buffer *b)
{
	printf("%s %d %u %zu", name, status, ROOM, b->size);
	for (size_t i = 0; i < b->size; i++)
		printf(" %u", b->data[i]);
	puts("");
	b->size = sizeof(start);
}

int
main(void)
{
	Output out = { 0 };
	begin(&out);
	Deflater *d = deflate_new();
	if (!d)
		abort();
	deflate_start(d, 2, 1, 0, &out);
	*deflate_room(d, 1) = 65;
	const int compressed = deflate_push(d, 1, PLAIN) && deflate_end(d);
	pieces("deflate", compressed, &out);
	deflate_free(d);

	Buffer b = { 0 };
	if (!buffer_reserve(&b, ROOM))
		abort();
	memcpy(b.data, start, sizeof(start));
	b.size = sizeof(start);
	Unseen hidden[33];
	for (size_t i = 0; i < 33; i++)
		hidden[i] = 10;
	buffer("mask_write", mask_write(hidden, 516, 1, &b), &b);
	Vp8l *v = vp8l_new(0, EFFORT_BALANCED);
	if (!v)
		abort();
	uint8_t alpha[] = { 73 };
	buffer("vp8l_alpha", vp8l_alpha(v, alpha, 1, 1, 0, &b), &b);
	uint8_t flat[64], slope[64], steep[64];
	for (int i = 0; i < 64; i++) {
		flat[i] = 1;
		slope[i] = 1 + i % 8 + i / 8;
		steep[i] = 37 * (i + 1);
	}
	buffer("vp8l_alpha_flat", vp8l_alpha(v, flat, 8, 8, 0, &b), &b);
	buffer("vp8l_alpha_slope", vp8l_alpha(v, slope, 8, 8, 1, &b), &b);
	buffer("vp8l_alpha_steep", vp8l_alpha(v, steep, 64, 1, 1, &b), &b);
	const uint32_t pixel[] = { 0 };
	buffer("vp8l_colors", vp8l_colors(v, pixel, 1, 1, 1, 0, &b), &b);
	const uint32_t two[] = { 0, 0xffffffff };
	buffer("vp8l_colors_search", vp8l_colors(v, two, 2, 2, 1, 1, &b), &b);
	buffer("vp8l_any", vp8l_any(v, pixel, 1, 1, 1, 0, &b), &b);
	vp8l_free(v);
	free(b.data);

	Plain p;
	vp8l_plan_plain(&p, pixel, 1, 1, 1);
	begin(&out);
	pieces("vp8l_write_plain", vp8l_write_plain(&p, pixel, 1, 1, 1, &out), &out);

	const JpegSettings settings = { .width = 1, .height = 1, .quality = 100 };
	uint8_t bgra[] = { 128, 128, 128, 255 }, planes[3 * 16 * 16];
	memset(planes, 128, sizeof(planes));
	begin(&out);
	pieces("jpeg_write", jpeg_write(&settings, bgra, &out), &out);
	begin(&out);
	pieces("jpeg_write_planes", jpeg_write_planes(&settings, planes, &out), &out);
	/* With a profile, a gray picture has colors, too. */
	static const uint8_t profile[] = { 7 };
	JpegSettings coarse = { .width = 1, .height = 1, .quality = 80, .halved = 1, .progressive = 1, .profile = profile, .profile_size = 1 };
	begin(&out);
	pieces("jpeg_write_coarse", jpeg_write(&coarse, bgra, &out), &out);
	JpegSettings wide = { .width = 2501, .height = 8, .quality = 80, .halved = 1, .progressive = 1, .profile = profile, .profile_size = 1 };
	static uint8_t gray[2501 * 8 * 4];
	for (size_t i = 0; i < sizeof(gray); i++)
		gray[i] = i % 4 == 3 ? 255 : 128;
	begin(&out);
	pieces("jpeg_write_wide", jpeg_write(&wide, gray, &out), &out);
	coarse.profile_size = wide.profile_size = 0;
	begin(&out);
	pieces("jpeg_write_gray", jpeg_write(&coarse, bgra, &out), &out);
	begin(&out);
	pieces("jpeg_write_gray_wide", jpeg_write(&wide, gray, &out), &out);
	return 0;
}
