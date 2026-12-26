/* vp8/decoder.c against libwebp's decoder: frames with random headers and random
 * bytes for everything else, which use all modes and all tokens, files of the
 * library's encoder, and damaged ones. */
#include <webp/encode.h>
#include "check.h"
#include "src/dec/vp8i_dec.h"
#include "src/enc/vp8i_enc.h"
#include "vp8.h"

/* Both ways to read levels have to work for all files, large and small ones. */
static size_t few_bytes;
#define FEW_BYTES few_bytes
#include "../vp8/decoder.c"

/* ---- Frames ---- */

/* The data of a VP8 chunk */
typedef struct {
	uint8_t *data;
	size_t size;
} File;

static long bare_segments, large_levels, simple_filters, sharp_filters, many_parts;

/* Random predictions (RFC 6386, 11). The library numbers those of small squares in
 * another order than the RFC. */
static void
put_modes(VP8BitWriter *b, uint8_t above[4], uint8_t left[4])
{
	/* The next place for each bit, or minus a mode */
	static const int8_t tree[18] = { 0, 2, -1, 4, -2, 6, 8, 12, -3, 10, -4, -5, -6, 14, -7, 16, -8, -9 };
	if (VP8PutBit(b, some(2), 145)) {
		const int first = VP8PutBit(b, some(2), 156), second = VP8PutBit(b, some(2), first ? 128 : 163);
		memset(above, first ? second ? 1 : 3 : 2 * second, 4);
		memset(left, above[0], 4);
	}
	else
		for (int i = 0; i < 16; i++) {
			const uint8_t *const chances = vp8_mode_probs[above[i % 4]][left[i / 4]];
			int at = 0;
			do
				at = tree[at + VP8PutBit(b, some(3) > 0, chances[at / 2])];
			while (at > 0);
			above[i % 4] = left[i / 4] = -at;
		}
	if (VP8PutBit(b, some(4) > 0, 142) && VP8PutBit(b, some(3) > 0, 114))
		VP8PutBit(b, some(2), 183);
}

/* A frame with random numbers in its header, random predictions, and random bytes
 * for the levels. The library is wrong about segments without numbers, and about
 * filters beyond 63. If the numbers are spelled out, the frame has the same meaning
 * without these. */
static File
strange(int w, int h, int spelled)
{
	const int across = (w + 15) / 16, blocks = across * ((h + 15) / 16), filter = some(4) ? some(64) : 0;
	const int segments = some(4) > 0, map = segments && some(4), numbers = some(2), absolute = numbers && some(2);
	const int adjusted = some(2), skips = some(2), parts = some(4), simple = some(4) == 0, sharp = some(8);
	int chances[3];
	VP8BitWriter b;
	if (!VP8BitWriterInit(&b, 1000))
		abort();
	VP8PutBits(&b, some(4), 2);
	VP8PutBits(&b, segments, 1);
	if (segments) {
		VP8PutBits(&b, map << 1 | numbers | spelled, 2);
		if (numbers || spelled)
			VP8PutBits(&b, absolute, 1);
		for (int i = 0; i < 8; i++) {
			const int bits = i < 4 ? 7 : 6, base = i < 4 || absolute ? 0 : filter;
			int change = numbers && some(4) ? (int) some(2 << bits) - (1 << bits) : 0;
			change += change == -(1 << bits);
			if (i >= 4 && spelled)
				change = nearest(base + change, 0, 63) - base;
			large_levels += i >= 4 && base + change > 63;
			if (numbers || spelled)
				VP8PutSignedBits(&b, change, bits);
		}
		for (int i = 0; i < 3 * map; i++) {
			chances[i] = some(4) ? 1 + some(255) : 255;
			VP8PutBits(&b, chances[i] < 255 ? 256 | chances[i] : 0, chances[i] < 255 ? 9 : 1);
		}
		bare_segments += !numbers && !spelled;
	}
	VP8PutBits(&b, simple, 1);
	VP8PutBits(&b, filter, 6);
	VP8PutBits(&b, sharp, 3);
	simple_filters += simple && filter;
	sharp_filters += sharp && filter;
	VP8PutBits(&b, adjusted, 1);
	if (adjusted) {
		const int changed = some(4) > 0;
		VP8PutBits(&b, changed, 1);
		for (int i = 0; i < 8 * changed; i++)
			VP8PutSignedBits(&b, some(2) ? (int) some(127) - 63 : 0, 6);
	}
	VP8PutBits(&b, parts, 2);
	many_parts += parts > 0 && h > 16;
	/* Small steps leave more of the predictions. */
	VP8PutBits(&b, some(some(2) ? 128 : 20), 7);
	for (int i = 0; i < 5; i++)
		VP8PutSignedBits(&b, some(3) ? 0 : (int) some(31) - 15, 4);
	VP8PutBits(&b, some(2), 1);
	const uint8_t *const updates = VP8CoeffsUpdateProba[0][0][0];
	const int changes = some(3), least = 1 + some(255);
	for (int i = 0; i < 4 * 8 * 3 * 11; i++)
		if (VP8PutBit(&b, changes == 2 ? some(2) : changes == 1 && !some(50), updates[i]))
			VP8PutBits(&b, least + some(256 - least), 8);
	const int skip = 1 + some(255);
	VP8PutBits(&b, skips * (256 | skip), 1 + 8 * skips);
	uint8_t *const above = calloc(across, 4), left[4];
	for (int i = 0; i < blocks; i++) {
		if (i % across == 0)
			memset(left, 0, 4);
		if (map) {
			const int k = VP8PutBit(&b, some(2), chances[0]);
			VP8PutBit(&b, some(2), chances[1 + k]);
		}
		if (skips)
			VP8PutBit(&b, some(4) == 0, skip);
		put_modes(&b, above + 4 * (i % across), left);
	}
	free(above);
	const uint8_t *const first = VP8BitWriterFinish(&b);
	const int size = VP8BitWriterSize(&b), sizes = 3 * ((1 << parts) - 1), part = 100 + some(1000) * blocks;
	uint8_t *const data = malloc(10 + size + sizes + ((size_t) part << parts)), *to = data;
	const uint32_t tag = size << 5 | 1 << 4 | some(4) << 1;
	const uint8_t head[10] = { tag, tag >> 8, tag >> 16, 0x9d, 1, 0x2a, w, w >> 8 | some(4) << 6, h, h >> 8 | some(4) << 6 };
	memcpy(to, head, 10);
	memcpy(to + 10, first, size);
	to += 10 + size;
	VP8BitWriterWipeOut(&b);
	for (int i = 1; i < 1 << parts; i++, to += 3)
		memcpy(to, &(uint32_t) { part }, 3);
	for (int i = 0; i < part << parts; i++)
		*to++ = some(i % part ? 256 : 255);
	return (File) { data, to - data };
}

/* A file of the library's encoder */
static File
usual(int w, int h)
{
	uint8_t *const pixels = malloc((size_t) 3 * w * h);
	const int noise = 1 + some(some(2) ? 256 : 20), slope = some(6), edge = 1 + some(40), light = some(200);
	for (int i = 0; i < w * h; i++)
		for (int k = 0; k < 3; k++)
			pixels[3 * i + k] = i % w * slope + (i % w / edge + i / w / edge) % 2 * light + some(noise);
	WebPConfig config;
	WebPPicture picture;
	WebPMemoryWriter writer;
	WebPMemoryWriterInit(&writer);
	if (!WebPConfigInit(&config) || !WebPPictureInit(&picture))
		abort();
	config.method = some(5);
	config.quality = some(101);
	config.segments = 1 + some(4);
	config.sns_strength = some(101);
	config.filter_type = some(2);
	config.filter_strength = some(3) ? some(101) : 0;
	config.filter_sharpness = some(8);
	config.partitions = some(4);
	picture.width = w;
	picture.height = h;
	picture.writer = WebPMemoryWrite;
	picture.custom_ptr = &writer;
	if (!WebPPictureImportRGB(&picture, pixels, 3 * w) || !WebPEncode(&config, &picture))
		abort();
	WebPPictureFree(&picture);
	free(pixels);
	/* The chunk begins behind 20 bytes, and can have one byte more than its data. */
	const size_t size = writer.mem[16] | writer.mem[17] << 8 | writer.mem[18] << 16;
	File f = { malloc(size), size };
	memcpy(f.data, writer.mem + 20, size);
	WebPMemoryWriterClear(&writer);
	return f;
}

/* ---- The comparison ---- */

typedef struct {
	uint8_t *y, *u, *v;
	int w, h, end;               /* The rows before `end` are there. */
	int kept;
} Planes;

static Planes
new_planes(int w, int h)
{
	const size_t half = (size_t) ((w + 1) / 2) * ((h + 1) / 2);
	uint8_t *const p = malloc((size_t) w * h + 2 * half);
	return (Planes) { p, p + (size_t) w * h, p + (size_t) w * h + half, w, h, 0, 0 };
}

static int
put_expected(const VP8Io *io)
{
	Planes *const p = io->opaque;
	const int half = (p->w + 1) / 2;
	for (int i = 0; i < io->mb_h; i++) {
		const int y = io->mb_y + i;
		memcpy(p->y + (size_t) y * p->w, io->y + i * io->y_stride, p->w);
		if (y % 2 == 0) {
			memcpy(p->u + (size_t) (y / 2) * half, io->u + i / 2 * io->uv_stride, half);
			memcpy(p->v + (size_t) (y / 2) * half, io->v + i / 2 * io->uv_stride, half);
		}
	}
	return 1;
}

/* The result is negative if nothing can be said about it. */
static int
library(File f, Planes *p, const char **message)
{
	VP8Decoder *const d = VP8New();
	VP8Io io;
	if (!d || !VP8InitIo(&io))
		abort();
	io.data = f.data;
	io.data_size = f.size;
	int good = VP8GetHeaders(d, &io) && io.width == p->w && io.height == p->h;
	io.put = put_expected;
	io.opaque = p;
	good = good && VP8Decode(d, &io);
	*message = VP8StatusMessage(d);
	VP8Delete(d);
	return is_clear(f.data, f.size) ? good : -1;
}

/* Rows that a reader may still see have to stay as they are. */
static int
take(Planes *p, const Vp8Rows *rows)
{
	const int half = (p->w + 1) / 2, last = rows->end == p->h, start = nearest(p->end - p->kept, 0, p->h);
	if (rows->first & 1 || rows->first > start || rows->end <= p->end || rows->end > p->h || (!last && rows->end & 1)) {
		fail("rows %d to %d after %d of %d, with %d kept", rows->first, rows->end, p->end, p->h, p->kept);
		return 0;
	}
	for (int y = start; y < rows->end; y++) {
		const uint8_t *const from = rows->y + (size_t) (y - rows->first) * rows->stride;
		if (y >= p->end)
			memcpy(p->y + (size_t) y * p->w, from, p->w);
		else if (memcmp(p->y + (size_t) y * p->w, from, p->w))
			fail("row %d changed", y);
	}
	for (int y = start / 2; y < (rows->end + 1) / 2; y++)
		for (int k = 0; k < 2; k++) {
			const uint8_t *const from = rows->y + (k ? rows->v : rows->u) + (size_t) (y - rows->first / 2) * rows->color_stride;
			uint8_t *const kept = (k ? p->v : p->u) + (size_t) y * half;
			if (y >= p->end / 2)
				memcpy(kept, from, half);
			else if (memcmp(kept, from, half))
				fail("row %d of a color changed", y);
		}
	p->end = rows->end;
	return 1;
}

static long accepted, refused, unclear;

/* Read a frame. The library gets one with the same meaning. */
static void
compare(File f, File same, const char *name, int whole)
{
	if (f.size < 10)
		return;
	const int w = (f.data[6] | f.data[7] << 8) & 0x3fff, h = (f.data[8] | f.data[9] << 8) & 0x3fff;
	if (!w || !h || w > 1024 || h > 1024)
		return;
	Planes expected = new_planes(w, h), found = new_planes(w, h);
	const size_t size = expected.v - expected.y + (size_t) ((w + 1) / 2) * ((h + 1) / 2);
	found.kept = some(3) ? some(40) : some(300);
	/* The exact size, so that the sanitizer sees each byte that is read behind it */
	uint8_t *const data = malloc(f.size);
	memcpy(data, f.data, f.size);
	const char *message;
	const int good = library(same, &expected, &message);
	for (int quick = 0; quick < 2; quick++) {
		few_bytes = quick ? 0 : SIZE_MAX;
		found.end = 0;
		Vp8Reader d;
		int status = vp8_open(&d, data, f.size, w, h, found.kept);
		if (!status) {
			while (!status && found.end < h)
				status = vp8_more(&d) && take(&found, &d.rows) ? 0 : 422;
			vp8_close(&d);
		}
		if (good < 0)
			continue;
		if (status != (good ? 0 : 422))
			fail("%s, %d x %d, %s: status %d, but libwebp says: %s", name, w, h, quick ? "with tables" : "without tables", status, message);
		else if (good && (found.end != h || memcmp(expected.y, found.y, size))) {
			size_t at = 0;
			while (at < size && expected.y[at] == found.y[at])
				at++;
			const size_t light = (size_t) w * h, half = (w + 1) / 2, color = at < light ? 0 : (at - light) % (half * ((h + 1) / 2));
			const int x = at < light ? at % w : color % half, y = at < light ? at / w : color / half;
			fail("%s, %d x %d, %s: other %s from %d, %d on", name, w, h, quick ? "with tables" : "without tables",
				at < light ? "brightness" : "colors", x, y);
		}
	}
	free(data);
	if (whole && !good)
		fail("%s, %d x %d: refused", name, w, h);
	unclear += good < 0;
	accepted += good > 0;
	refused += !good;
	free(expected.y);
	free(found.y);
}

static void
damage(File f, const char *name)
{
	for (int k = 0; k < 3; k++) {
		for (int n = 1 + some(3); n--;)
			f.data[some(some(2) ? f.size : smaller(f.size, 100))] ^= 1 << some(8);
		if (k == 2)
			f.size = some(f.size + 1);
		compare(f, f, name, 0);
	}
}

static long both_ways;

/* Changes from 4095 on make a pixel 255, however large they are. */
static int
same_changes(const Changes *a, const Changes *b)
{
	const int16_t *const p = (const int16_t *) a, *const q = (const int16_t *) b;
	for (size_t i = 0; i < sizeof(Changes) / sizeof(*p); i++)
		if (smaller(p[i], 4095) != smaller(q[i], 4095))
			return 0;
	return 1;
}

/* Any bytes are valid levels, if the first one isn't 255. The tables have to find the same ones in them as the
 * slow way, also for chances and bytes that make a single level very long. */
static void
check_tables(void)
{
	static Tables tables[KINDS] __attribute__((aligned(16)));
	Chances chances[KINDS][8];
	const int strange = some(2);
	for (size_t i = 0; i < sizeof(chances); i++)
		((uint8_t *) chances)[i] = !strange ? 1 + some(255) : some(2) ? some(4) : 252 + some(4);
	for (int i = 0; i < KINDS; i++)
		level_tables(&tables[i], chances[i], i == WITHOUT_FIRST);
	uint8_t data[4000];
	for (size_t i = 0; i < sizeof(data);)
		for (int kind = some(4), n = 1 + some(12); n && i < sizeof(data); n--)
			data[i++] = kind == 0 ? 0 : kind == 1 ? 255 : some(256);
	data[0] = some(255);
	Steps steps[KINDS];
	for (int i = 0; i < KINDS; i++)
		for (int k = 0; k < 2; k++)
			steps[i][k] = 4 + some(150);
	Changes quick __attribute__((aligned(32))), slow __attribute__((aligned(32)));
	Bools a = start_bools(data, 0, sizeof(data)), b = a;
	uint64_t above = 0, left = 0;
	for (;; both_ways++) {
		const int large = some(2);
		Found found = 0;
		int parts = 0;
		memset(&quick, 0, sizeof(quick));
		memset(&slow, 0, sizeof(slow));
		if (!read_quickly(tables, &a, steps, large, above + left, quick.second, &found, &parts))
			break;
		const Found same = read_slowly(chances, &b, large, above + left, slow.second);
		if (transform(&slow, steps, large, same) != parts || same != found || !same_changes(&quick, &slow)) {
			fail("macroblock %ld: the tables give other levels", both_ways);
			return;
		}
		keep_full(&above, &left, found, large);
	}
}

/* Try every range and leading byte of each set of update flags, also
 * where more bits would take the reader past the end of the partition. */
static void
check_updates(void)
{
	uint8_t data[4] = { 0, 0x76, 0xff, 0xa1 };
	for (int i = 0; i < KINDS * 8 * 3; i++) {
		const int kind = i / 24, band = i / 3 % 8, context = i % 3;
		const uint8_t *const changes = vp8_update_probs[kind][band][context], *const usual = vp8_token_probs[kind][band][context];
		for (unsigned range = 128; range <= 255; range++)
			for (unsigned byte = 0; byte < range; byte++) {
				data[0] = byte;
				Bools a = start_bools(data, 0, 1 + range % 4);
				a.range = range;
				Bools b = a;
				uint8_t found[16], want[11];
				read_changes(&a, found, changes, usual);
				for (int k = 0; k < 11; k++)
					want[k] = next_bool(&b, changes[k]) ? next_bits(&b, 8) : usual[k];
				if (memcmp(found, want, 11) || a.at != b.at || a.range != b.range || a.value != b.value || a.missing != b.missing)
					fail("different update flags for table %d, range %u, first byte %u", i, range, byte);
			}
	}
}

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 400);
	use_exact_transforms();
	check_updates();
	for (int i = 0; i < count; i++) {
		const int large = some(8) == 0, w = 1 + some(large ? 300 : 70), h = 1 + some(large ? 300 : 70);
		File f = usual(w, h);
		compare(f, f, "usual", 1);
		/* Truncated files are only valid if nothing is missing. */
		const size_t size = f.size;
		f.size -= smaller(some(4), size);
		compare(f, f, "without its end", 0);
		f.size = size;
		damage(f, "damaged");
		free(f.data);
		const uint64_t start = seed;
		f = strange(w, h, 0);
		seed = start;
		File same = strange(w, h, 1);
		/* The random bytes for the levels can be too few. */
		compare(f, same, "strange", 0);
		free(f.data);
		damage(same, "strange and damaged");
		free(same.data);
	}
	for (int i = 0; i < 20 * count; i++)
		check_tables();
	printf("vp8: %ld macroblocks read in both ways\n", both_ways);
	printf("vp8: %ld frames read, %ld refused, %ld that the library doesn't understand, %ld with several partitions\n",
		accepted, refused, unclear, many_parts);
	printf("%ld with segments, but no numbers for them, %ld filters beyond 63, %ld simple ones, %ld sharp ones, %ld sums beyond 16 bits\n",
		bare_segments, large_levels, simple_filters, sharp_filters, large_sums);
	return finish();
}
