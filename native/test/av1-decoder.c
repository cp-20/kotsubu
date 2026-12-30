/* Compares our AV1 decoder with libaom: every plane has to be the same.
 *
 *   av1-decoder [ROUNDS [SEED]]
 *   av1-decoder FILE...          streams that somebody else has made */
#include <aom/aom_decoder.h>
#include <aom/aomdx.h>
#define smaller smaller_
#include "check.h"
#undef smaller
#include "../av1/coefficients.h"
#include "../av1/frame.h"
#include "../av1/kinds.h"
#include "../av1/transforms.h"

/* The status that kotsubu has for damaged data */
static int
usual_status(aom_codec_err_t error)
{
	return error == AOM_CODEC_OK ? 0 : error == AOM_CODEC_UNSUP_BITSTREAM || error == AOM_CODEC_UNSUP_FEATURE ? 415 : 422;
}

static int
sample(const uint8_t *row, int x, int wide)
{
	return wide ? ((const uint16_t *) row)[x] : row[x];
}

/* Random frames can have coefficients that no encoder may write: sums in their transforms need more bits than a decoder has to
 * have. Then decoders can have different results, but they seldom do. */
static long wild, wild_differences;

static int
is_wild(const Decoder *d)
{
	/* This is for columns. Rows can have two more bits in pictures with more than 8. */
	return d->largest_sum >= 1 << (limit(d->sequence->bits + 6, 16, 18) - 1);
}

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

/* libaom wants the size of each unit. The specification needs none for the last one. It also says that units of unknown
 * types have to be ignored, but libaom refuses those that only have zeros. */
static int
has_odd_unit(const uint8_t *data, uint32_t size)
{
	Unit u;
	for (uint32_t at = 0; at < size;) {
		if (!(data[at] & 2))
			return 1;
		at = next_unit(data, size, at, &u);
		if (!at)
			return 0;
		if (!u.type || (u.type > TILE_LIST && u.type < 15))
			return 1;
	}
	return 0;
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

/* Numbers of a few bits each */
typedef struct {
	uint8_t *data;
	uint32_t at;
} Writer;

static void
put(Writer *w, uint32_t value, int bits)
{
	while (bits--) {
		uint8_t *const p = w->data + (w->at >> 3), bit = 128 >> (w->at & 7);
		*p = value >> bits & 1 ? *p | bit : *p & ~bit;
		w->at++;
	}
}

/* A sequence with all kinds of tools. The size of frames is up to 128. */
static uint32_t
random_sequence(uint8_t *out)
{
	Writer bits = { out + 2, 0 }, *const b = &bits;
	const int profile = some(3), short_header = some(2);
	put(b, profile, 3);
	put(b, short_header || some(2), 1);
	put(b, short_header, 1);
	/* One layer of this level, with a size but no times */
	const int level = some(2) ? 31 : 4 * some(4) + some(2);
	put(b, 0, short_header ? 0 : 19);
	put(b, level, 5);
	put(b, 0, !short_header && level > 7);
	const int most = some(4) ? 128 : 16;
	put(b, 7, 4);
	put(b, 7, 4);
	put(b, some(most), 8);
	put(b, some(most), 8);
	put(b, 0, !short_header);
	put(b, some(8), 3);
	if (!short_header) {
		put(b, some(16), 4);
		const int orders = some(2);
		put(b, orders, 1);
		put(b, some(4), orders ? 2 : 0);
		const int choose = some(2), screen = choose ? 2 : some(2);
		put(b, choose, 1);
		put(b, screen, !choose);
		put(b, 1, screen > 0);
		put(b, some(8), orders ? 3 : 0);
	}
	put(b, some(8), 3);
	const int high = some(2), twelve = profile == 2 && high && some(2), gray = profile != 1 && !some(4);
	put(b, high, 1);
	put(b, twelve, profile == 2 && high);
	put(b, gray, profile != 1);
	const int described = some(2);
	put(b, described, 1);
	/* Matrix 0 needs 4:4:4. */
	const int matrix = some(4) ? 1 + some(9) : 0;
	put(b, 1 << 16 | 1 << 8 | matrix, described ? 24 : 0);
	put(b, some(2), 1);
	if (!gray) {
		const int half_w = profile == 0 || (profile == 2 && (!twelve || some(2))), half_h = profile == 0 || (twelve && half_w && some(2));
		put(b, half_w, twelve);
		put(b, half_h, twelve && half_w);
		put(b, some(3), half_w && half_h ? 2 : 0);
		put(b, some(2), 1);
	}
	put(b, some(2), 1);
	/* The end of a unit */
	put(b, 1, 1);
	while (b->at & 7)
		put(b, 0, 1);
	out[0] = SEQUENCE << 3 | 2;
	out[1] = b->at >> 3;
	return 2 + (b->at >> 3);
}

/* Bits that are 1 with a chance of `ones` / 16 */
static void
random_bits(uint8_t *out, int count, int ones)
{
	for (int i = 0; i < count; i++) {
		out[i] = 0;
		for (int j = 0; j < 8; j++)
			out[i] = out[i] << 1 | (some(16) < (unsigned) ones);
	}
}

/* With 12 bits and large steps, calculations of random coefficients need more
 * than 32 bits, and decoders have different results. Encoders make sure that
 * this doesn't happen. */
static int
is_too_large(const Sequence *q, const Frame *f)
{
	int most = f->step;
	for (int i = 0; i < SEGMENTS; i++)
		if (f->carried.features[i] >> SEGMENT_STEP & 1 && f->step + f->carried.values[i][SEGMENT_STEP] > most)
			most = f->step + f->carried.values[i][SEGMENT_STEP];
	return q->bits == 12 && (f->delta_step || most > 100);
}

/* A key frame, all bits of which are random as far as they can be. Returns the
 * size of the stream, or 0 if the header isn't possible. */
static uint32_t
random_stream(uint8_t *data)
{
	static Stream s;
	static Frame f;
	const uint32_t first = random_sequence(data);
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
	const int count = f.tile_columns * f.tile_rows;
	while (w.at & 7)
		put(&w, 0, 1);
	put(&w, 0, count > 1 ? 8 : 0);
	uint32_t at = w.at >> 3;
	for (int i = 0; i < count; i++) {
		const int columns = f.column_starts[i % f.tile_columns + 1] - f.column_starts[i % f.tile_columns];
		const int rows = f.row_starts[i / f.tile_columns + 1] - f.row_starts[i / f.tile_columns];
		uint32_t size = 200 + columns * rows * 48;
		if (f.tile_size_bytes == 1 && size > 256)
			size = 256;
		if (i < count - 1)
			for (int j = 0; j < f.tile_size_bytes; j++)
				header[at++] = (size - 1) >> 8 * j;
		random_bits(header + at, size, 8);
		at += size;
	}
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
		changed = 0;
		if (decoder_open(&d, data, size, 0))
			return;
		int status = 0;
		while (!status && d->shown.end < d->frame->h)
			status = decoder_next(d);
		for (int j = 0; status && !changed && j < d->frame->tile_columns; j++) {
			const Tile *const t = d->tiles + j;
			const Part *const part = d->parts + d->tile_row * d->frame->tile_columns + j;
			const uint32_t used = end_of_symbols(&t->symbols), last = (used - 1) >> 3, bit = 128 >> ((used - 1) & 7);
			uint8_t *const p = data + part->at;
			if (d->top + d->square < t->bottom || last >= part->size)
				continue;
			changed = (p[last] & (2 * bit - 1)) != bit;
			for (uint32_t k = last + 1; k < part->size; k++)
				changed |= p[k];
			p[last] = (p[last] & -(2 * bit)) | bit;
			memset(p + last + 1, 0, part->size - last - 1);
		}
		decoder_close(d);
	}
}

static void
damage(uint8_t *data, uint32_t size)
{
	for (int i = some(3); i >= 0; i--)
		data[some(some(2) ? size : 40)] ^= 1 << some(8);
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
