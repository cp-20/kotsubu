/* Compares our AV1 decoder with libaom: every plane has to be the same.
 *
 *   av1-decoder [ROUNDS [SEED]]
 *   av1-decoder FILE...          streams that somebody else has made */
#include "av1-random.h"
#include "../av1/coefficients.h"
#include "../av1/kinds.h"
#include "../av1/transforms.h"

/* Are the rows that are ready those of the other picture? */
static int
same_rows(const Decoder *d, const aom_image_t *other, const char *name)
{
	const int wide = d->sequence->bits > 8;
	if (other->d_w != (unsigned) d->frame->w || other->d_h != (unsigned) d->frame->h)
		fail("%s: %d x %d instead of %d x %d", name, d->frame->w, d->frame->h, other->d_w, other->d_h);
	for (int plane = 0; plane < d->sequence->planes; plane++) {
		const int half_w = plane ? d->sequence->half_w : 0, half_h = plane ? d->sequence->half_h : 0;
		const int from = d->shown.first >> half_h, to = (d->shown.end + half_h) >> half_h, w = (d->frame->w + half_w) >> half_w;
		for (int y = from; y < to; y++) {
			const uint8_t *const p = d->shown.rows[plane] + (y - from) * d->shown.stride[plane], *const q = other->planes[plane] + y * other->stride[plane];
			for (int x = 0; x < w; x++)
				if (sample(p, x, wide) != sample(q, x, other->fmt & AOM_IMG_FMT_HIGHBITDEPTH)) {
					if (is_wild(d))
						return 0;
					printf("%s: plane %d at %d, %d: %d instead of %d\n", name, plane, x, y, sample(p, x, wide), sample(q, x, other->fmt & AOM_IMG_FMT_HIGHBITDEPTH));
					return 0;
				}
		}
	}
	return 1;
}

/* For streams without filters: the first square of the current row whose pixels
 * are different */
static void
find_square(const Decoder *d, const aom_image_t *other)
{
	const int wide = d->sequence->bits > 8, wide_other = other->fmt & AOM_IMG_FMT_HIGHBITDEPTH;
	for (int x = 0; x < d->columns[0]; x += d->square)
		for (int plane = 0; plane < d->sequence->planes; plane++) {
			const int half_w = plane ? d->sequence->half_w : 0, half_h = plane ? d->sequence->half_h : 0, side = d->square * 4;
			for (int i = 0; i < side >> half_h && (d->top * 4 >> half_h) + i < (int) other->d_h >> half_h; i++)
				for (int j = 0; j < side >> half_w && (x * 4 >> half_w) + j < (int) other->d_w >> half_w; j++) {
					const int column = (x * 4 >> half_w) + j, row = (d->top * 4 >> half_h) + i;
					const int is = sample(d->pixels[plane] + i * d->stride[plane], column, wide);
					const int should = sample(other->planes[plane] + row * other->stride[plane], column, wide_other);
					if (is != should) {
						printf("plane %d is %d instead of %d at %d, %d\n", plane, is, should, column, row);
						return;
					}
				}
		}
}

/* Without the filters that smooth a frame, only its pixels change. */
static int
rough_status(const uint8_t *data, uint32_t size)
{
	Decoder *d;
	int status = decoder_open(&d, data, size, 1);
	if (status)
		return status;
	while (!status && d->shown.end < d->frame->h)
		status = decoder_next(d);
	decoder_close(d);
	return status;
}

/* Returns our status after the comparison. */
static int
compare(const uint8_t *data, uint32_t size, const char *name)
{
	aom_codec_ctx_t aom;
	const aom_codec_dec_cfg_t config = { 1, 0, 0, 1 };
	if (aom_codec_dec_init(&aom, aom_codec_av1_dx(), &config, 0))
		fail("libaom doesn't start");
	const aom_codec_err_t error = aom_codec_decode(&aom, data, size, 0);
	aom_codec_iter_t iterator = 0;
	const aom_image_t *const other = aom_codec_get_frame(&aom, &iterator);
	Decoder *d;
	int status = decoder_open(&d, data, size, 0);
	const int opened = !status;
	int same = 1;
	/* Levels only tell how fast decoders have to be. We don't look at them. */
	const char *const detail = aom_codec_error_detail(&aom) ? aom_codec_error_detail(&aom) : "";
	const int level = strstr(detail, "seq_level_idx") != 0;
	while (!status && same) {
		status = decoder_next(d);
		if (!status && other)
			same = same_rows(d, other, name);
		if (!status && d->shown.end == d->frame->h)
			break;
	}
	const int other_unit = (error == AOM_CODEC_UNSUP_BITSTREAM || error == AOM_CODEC_CORRUPT_FRAME) && !*detail && has_odd_unit(data, size);
	if (opened && is_wild(d))
		wild++;
	if (!same && is_wild(d))
		wild_differences++;
	else if (!same || (status != 415 && error != AOM_CODEC_MEM_ERROR && !other_unit && !level && !status != (usual_status(error) == 0 && other)))
		fail("%s: %d instead of %d (%s, %s)", name, status, usual_status(error), aom_codec_err_to_string(error), detail);
	if (opened && status == 422 && other && !error)
		find_square(d, other);
	if (same && !some(3) && rough_status(data, size) != status)
		fail("%s: another status than %d without filters", name, status);
	if (opened)
		decoder_close(d);
	aom_codec_destroy(&aom);
	return status;
}

static void
compare_file(const char *name)
{
	FILE *const f = fopen(name, "rb");
	if (!f)
		fail("%s: can't be opened", name);
	fseek(f, 0, SEEK_END);
	const long size = ftell(f);
	uint8_t *const data = malloc(size + 1);
	rewind(f);
	if (!data || fread(data, 1, size, f) != (size_t) size)
		fail("%s: can't be read", name);
	fclose(f);
	const int status = compare(data, size, name);
	printf("%s: %d%s\n", name, status, wild_differences ? ", other pixels because of impossible coefficients" : "");
	free(data);
}

/* Compare random data, and keep it in a file if that is possible and something
 * is wrong. */
static int
compare_random(const uint8_t *data, uint32_t size, const char *name)
{
	const long before = failures;
	const int status = compare(data, size, name);
	FILE *const f = failures > before && failures <= 10 ? fopen(name, "wb") : 0;
	if (f) {
		fwrite(data, 1, size, f);
		fclose(f);
	}
	return !status;
}

/* A key frame, all bits of which are random as far as they can be. Returns the
 * size of the stream, or 0 if the header isn't possible. */
static uint32_t
random_stream(uint8_t *data)
{
	static Stream s;
	static Frame f;
	const uint32_t first = random_sequence(data, 0);
	uint8_t *const unit = data + first, *const header = unit + 5;
	memset(&s, 0, sizeof(s));
	if (read_sequence(&s.sequence, data + 2, first - 2))
		return 0;
	/* Points for grain have to be in order, which they are seldom by chance. */
	random_bits(header, 1000, some(3) ? 8 : some(2) ? 3 : 13);
	if (!s.sequence.short_header)
		header[0] = (some(8) ? 1 : 5) << 4 | (header[0] & 15);
	uint32_t end;
	if (read_frame_header(&f, &s, header, 1000, &end) || f.existing >= 0 || !f.intra || f.w > 256 || f.h > 256)
		return 0;
	if (is_too_large(&s.sequence, &f))
		return 0;
	Writer w = { header, end };
	const uint32_t at = random_tiles(&f, header, &w);
	unit[0] = FRAME << 3 | 2;
	for (int i = 0; i < 4; i++)
		unit[1 + i] = (at >> 7 * i & 127) | (i < 3 ? 128 : 0);
	return first + 5 + at;
}

/* Random data doesn't end where the last symbol does. Change the bits after it
 * until everything fits. */
static void
end_tiles(uint8_t *data, uint32_t size)
{
	for (int changed = 1, i = 0; changed && i < 400; i++) {
		Decoder *d;
		if (decoder_open(&d, data, size, 0))
			return;
		int status = 0;
		while (!status && d->shown.end < d->frame->h)
			status = decoder_next(d);
		changed = status && end_row(d, data);
		decoder_close(d);
	}
}

/* Transforms with coefficients that are as large as fits_lanes() in coefficients.c allows: lanes of 16 bits have to give the
 * same pixels as those of 32 bits. */
static void
largest_transforms(int count)
{
	enum { STRIDE = 128 };
	static uint8_t narrow[STRIDE * 64], wide[sizeof(narrow)];
	static int16_t values[32 * 32], copy[32 * 32];
	static uint32_t items[32 * 32];
	for (int i = 0; i < count; i++) {
		const int tw = some(5), th = limit(tw + some(5) - 2, 0, 4), bits = 8 + 2 * some(3);
		const int w = 4 << smaller_(tw, 3), h = 4 << smaller_(th, 3), most = MOST_SUM << shifts[th][tw];
		for (int j = 0; j < (int) sizeof(narrow); j += 2) {
			const int x = some(1 << bits);
			narrow[j] = x;
			narrow[j + 1] = bits > 8 ? x >> 8 : some(256);
		}
		memcpy(wide, narrow, sizeof(wide));
		Coefficients c = { .small = 1, .end = 2, .kind = tw > 2 || th > 2 ? 0 : some(9) };
		/* All of them have the same sign at one of the pixels, or none has a reason for its sign. */
		const int across = some(w), down = some(h), x = some(4 << tw), y = some(4 << th), aligned = some(3);
		int rows[32] = { 0 }, sum = 0, last_column = 0, last_row = 0;
		for (int tries = some(2) ? 6 : 200; tries > 0; tries--) {
			const int column = some(across + 1), row = some(down + 1), index = column * h + row, left = smaller_(MOST_SUM - rows[row], most - sum);
			if (left < 1 || values[index])
				continue;
			const int size = some(3) ? left : 1 + some(left), turns = ((2 * x + 1) * column / (4 << tw) + 1) / 2 + ((2 * y + 1) * row / (4 << th) + 1) / 2;
			values[index] = (aligned ? turns & 1 : some(2)) ? -size : size;
			items[c.count++] = (uint32_t) index << 20 | (values[index] & 0xfffff);
			rows[row] += size;
			sum += size;
			last_column = larger(last_column, column);
			last_row = larger(last_row, row);
		}
		c.columns = last_column ? 2 << (31 - __builtin_clz(last_column)) : 1;
		c.rows = last_row ? 2 << (31 - __builtin_clz(last_row)) : 1;
		memcpy(copy, values, sizeof(copy));
		add_transform(narrow, STRIDE, values, items, &c, tw, th, bits, 0);
		c.small = 0;
		add_transform(wide, STRIDE, copy, items, &c, tw, th, bits, 0);
		if (memcmp(narrow, wide, sizeof(wide)))
			fail("Transform %d of kind %d with %d x %d pixels and %d bits: other pixels with lanes of 16 bits", i, c.kind, 4 << tw, 4 << th, bits);
	}
}

int
main(int argc, char **argv)
{
	if (argc > 1 && (argv[1][0] < '0' || argv[1][0] > '9')) {
		for (int i = 1; i < argc; i++)
			compare_file(argv[i]);
		return finish();
	}
	const int count = rounds(argc, argv, 600);
	largest_transforms(50 * count);
	uint8_t *const data = malloc(1 << 20);
	int good = 0, damaged = 0;
	for (int i = 0; i < count; i++) {
		char name[40];
		const uint32_t size = random_stream(data);
		if (!size)
			continue;
		end_tiles(data, size);
		snprintf(name, sizeof(name), "round-%d-%s.obu", i, argc > 2 ? argv[2] : "0");
		good += compare_random(data, size, name);
		for (int j = 0; j < 3; j++) {
			damage(data, size);
			snprintf(name, sizeof(name), "round-%d-%s-damage-%d.obu", i, argc > 2 ? argv[2] : "0", j);
			damaged += compare_random(data, some(4) ? size : some(size), name);
		}
	}
	free(data);
	printf("av1-decoder: %d random frames and %d damaged ones are the same, but %ld of %ld with impossible coefficients, seed %lx\n", good, damaged,
		wild_differences, wild, (long) seed);
	if (wild_differences > 4 + wild / 20)
		fail("Too many of these differ.");
	return finish();
}
