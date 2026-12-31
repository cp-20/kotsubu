/* Functions of the package for prove.mjs: with fixed sizes, and with all
 * samples in memory. Compile this once for each subject. */
#define PROVE __attribute__((used, visibility("default")))

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* What these functions allocate is here: first the next free place, then
 * memory. formulas.mjs calls it LAST. */
#define HEAP ((uint8_t **) 0x140000)

static inline void *
allotted(size_t n)
{
#if defined(RESIZE)
	/* The second word says which request to fail. Zero lets all requests succeed. */
	uint32_t *const until = (uint32_t *) (HEAP + 1);
	if (!--*until)
		return NULL;
#endif
	uint8_t *const p = *HEAP;
	*HEAP += (n + 15) / 16 * 16;
	return p;
}

static inline void
all_free(void)
{
	*HEAP = (uint8_t *) (HEAP + 4);
}

#if defined(PNG) || defined(RESIZE) || defined(CANVAS)
#define malloc(size) allotted(size)
#if defined(RESIZE)
static inline void *
zeroed(size_t n)
{
	void *const p = allotted(n);
	return p ? memset(p, 0, n) : NULL;
}

#define ALLOTTED_ZEROS(n, size) zeroed((n) * (size))
#else
#define ALLOTTED_ZEROS(n, size) memset(allotted((n) * (size)), 0, (n) * (size))
#endif
/* planned_each() in planned.h gives both arguments. */
#define calloc(...) ALLOTTED_ZEROS(__VA_ARGS__)
#define free(p) ((void) (p))
#endif

#if defined(PNG)
#include "../codec.h"
#include "../png-chunks.h"
#include "../png-reader.h"

/* Instead of the resizer: the rows that it gets, one after the other */
static void
follow(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	const size_t used = 4 * f->w;
	for (; count; count--, rows += stride, f->fed++)
		memcpy(out + f->fed * used, rows, used);
}

#define zlib_new() ((ZlibReader *) allotted(1))
#define png_orientation(data, size) 0
#define dimensions_limit(img, w, h, most) 0
#define prepare(img, w, h, orientation, alpha) 0
#define from_pixels(img, w, h, orientation, alpha) (alpha)
#define resize_rows(filter, rows, stride, count, out) follow(filter, rows, stride, count, out)
/* prove.mjs wants to see each way through this, but not all others around it. */
static __attribute__((noinline)) int complete_rows(PngReader *r);
#include "../png-reader.c"

/* A reader which is ready for the rows of a picture. header, palette and hidden
 * are the data of IHDR, PLTE and tRNS, and may be missing. levels is the table
 * for a gamma, which has floating point numbers otherwise, or NULL. */
static int
reader(PngReader *r, Image *img, const uint8_t *header, const uint8_t *palette, int colors, const uint8_t *hidden, int size,
	uint8_t *levels)
{
	all_free();
	int status = read_image_header(r, header, 13);
	if (!status && colors)
		status = read_palette(r, palette, 3 * colors);
	if (!status && size)
		read_transparency(r, hidden, size);
	r->gamma = levels ? 100000 : 0;
	if (!status)
		status = plan_image(r, img);
	r->gamma = 0;
	if (!status)
		status = start_rows(r);
	r->levels = levels;
	return status;
}

/* The rows from y on, as they come out of zlib. Those of the picture, or the
 * ring, are in pixels. lines has room for the samples of two rows. Those of the
 * row before are there, unless y is zero. begun: how many bytes of one more row are there, too. Returns the
 * number of the next row. */
PROVE int
png_rows(const uint8_t *header, const uint8_t *palette, int colors, const uint8_t *hidden, int size, int y,
	uint8_t *in, int rows, uint8_t *lines, uint8_t *pixels, uint8_t *resized, uint8_t *levels, int begun)
{
	/* All of its data is decompressed. Then the file ends in the middle of a checksum. */
	uint8_t chunk[12] = { 0, 0, 0, 1, 'I', 'D', 'A', 'T' };
	PngReader r = { 0 };
	Image img = { .src = chunk, .len = sizeof(chunk), .resized = !!resized };
	const int status = reader(&r, &img, header, palette, colors, hidden, size, levels);
	if (status)
		return status;
	Filter filter = { .w = r.w };
	img.filter = &filter;
	/* The passes of an interlaced picture are smaller than itself. */
	r.full_w *= 2;
	r.full_h *= 2;
	r.full_stride *= 2;
	r.fed = 1;
	r.y = y;
	if (y) {
		r.newest = r.ring ? (y - 1) % PNG_ROWS : y - 1;
		r.waiting = r.ring ? 0 : y;
	}
	r.window = in;
	r.out = rows * r.stride + begun;
	r.left -= y * r.stride;
	if (r.lines) {
		if (!y)
			memcpy(lines, r.lines, 2 * (r.stride + SLACK));
		r.lines = lines;
	}
	r.pixels = pixels;
	img.frame = resized;
	return read_rows(&r, &img) == 422 ? r.y : -1;
}

/* Whether the canvas has to keep its alpha */
PROVE int
png_alpha(const uint8_t *header, uint8_t *pixels)
{
	PngReader r = { 0 };
	Image img = { 0 };
	const int status = reader(&r, &img, header, NULL, 0, NULL, 0, NULL);
	r.pixels = pixels;
	/* The last pass of an interlaced picture only has every other row. */
	r.h /= 2;
	return status ? -status : finish_canvas(&r, &img) != 0;
}

#elif defined(JPEG)
#include "../jpeg-reader.c"

PROVE void
jpeg_color(uint8_t *out, const uint8_t *y, const uint8_t *u, const uint8_t *v, int n)
{
	color_row(out, y, u, v, n);
}

PROVE void
jpeg_join(uint8_t *out, const uint8_t *r, const uint8_t *g, const uint8_t *b, int n)
{
	interleave_row(out, r, g, b, n);
}

PROVE void
jpeg_ink(uint8_t *out, const uint8_t *black, int n, int colors, int blacks)
{
	ink_row(out, black, n, colors, blacks);
}

PROVE void
jpeg_enlarge(uint8_t *out, const uint8_t *near, const uint8_t *far, int n, int wide, int below, int16_t *sums)
{
	enlarge(out, near, far, n, wide, below, sums);
}

PROVE void
jpeg_block(const int16_t *in, const int16_t *quant, uint8_t *out)
{
	vec most = wasm_i64x2_const_splat(0);
	inverse_8(in, quant, out, 8, &most);
}

/* A row of blocks which become n x n samples each */
PROVE void
jpeg_reduce(const int16_t *in, const int16_t *quant, int blocks, uint8_t *out, int stride, int n)
{
	if (n == 1)
		inverse_1(in, quant, blocks, out);
	else if (n == 2)
		inverse_2(in, quant, blocks, out, stride);
	else if (n == 4)
		inverse_4(in, quant, blocks, out, stride);
	else
		for (int x = 0; x < blocks; x++) {
			vec most = wasm_i64x2_const_splat(0);
			inverse_8(in + 64 * x, quant, out + 8 * x, stride, &most);
		}
}

/* The same for 6 x 6 samples, which also have a part of the last wave */
PROVE void
jpeg_six(const int16_t *in, const int16_t *quant, int blocks, uint8_t *out, int stride, int folds)
{
	inverse_6(in, quant, blocks, out, stride, folds);
}

/* For a row of blocks with 1 << scale samples across and down */
static Component
component_of(const int16_t *quant, int across, int stride, int scale)
{
	Component c = { .across = across, .stride = (across + 7) & ~7, .scale = scale, .sample_stride = stride };
	memcpy(c.quant, quant, sizeof(c.quant));
	return c;
}

/* plain: the same without a look at the strengths */
PROVE void
jpeg_row(const int16_t *in, const int16_t *quant, int across, uint8_t *out, uint8_t *plain, int stride, int scale)
{
	const Component c = component_of(quant, across, stride, scale);
	inverse_row(&c, (const uint8_t *) in, out);
	jpeg_reduce(in, quant, across, plain, stride, 1 << scale);
}

/* The same for six samples */
PROVE void
jpeg_six_row(const int16_t *in, const int16_t *quant, int across, uint8_t *out, uint8_t *plain, int stride, int folds)
{
	Component c = component_of(quant, across, stride, 3);
	c.size = 6;
	c.folds = folds;
	inverse_row(&c, (const uint8_t *) in, out);
	inverse_6(in, quant, across, plain, stride, folds);
}

PROVE void
jpeg_strong(const int16_t *in, const int16_t *quant, int across, uint8_t *out, int stride, int scale)
{
	const Component c = component_of(quant, across, stride, scale);
	strong_row(&c, (const uint8_t *) in, out);
}

PROVE uint32_t
jpeg_strength(const int16_t *levels, const uint16_t *steps, int n)
{
	return strength_of(levels, steps, n);
}

/* The averages of n MCUs of a photo whose colors have half as many columns. The blocks of
 * the rows are at 0, 1024, 2048 and 3072 bytes. */
PROVE int
jpeg_averages(uint8_t *rows, uint32_t *sums, const int16_t *changes, int parts, int x, int n)
{
	Scan s = { .parts = parts, .across = x + n, .coefficients = rows };
	const int lumas = parts - 2;
	for (int k = 0; k < parts; k++) {
		const int color = k < lumas ? 0 : k - lumas + 1;
		s.part[k] = (Part) { .component = color, .step = color ? 1 : 2, .x = color ? 0 : k & 1, .y = color ? 0 : k >> 1,
			.blocks = color ? 1 : lumas - k, .row = color ? 1024 + 1024 * color : 1024 * (k >> 1) };
	}
	return store_fours(&s, sums, changes, x, n);
}

/* From the slots of the lanes. from: the number of the first one */
PROVE void
jpeg_slots(uint8_t *slots, int from, int n, int parts, int scale, int16_t *out, int step)
{
	lane_slots = slots;
	lanes.parts = parts;
	slots_to_row(from, n, scale, out, step);
}

PROVE void
jpeg_few(uint64_t *out, const uint64_t *tails, int symbol, int state, int n, int left)
{
	few_entries(out, tails, symbol, state, n, left);
}

/* The entries for a table of the lanes: n times the same one, or one in front of n others */
PROVE void
jpeg_filled(uint32_t *out, int n, const uint64_t *numbers, int wide)
{
	fill_steps(out, n, numbers[0], numbers[1], wide);
}

PROVE void
jpeg_steps(uint32_t *out, const uint32_t *from, int n, int most, int reach, int passed, const uint64_t *numbers, int wide)
{
	copy_steps(out, from, n, (Most) { most, reach }, passed, numbers[0], numbers[1], wide);
}

/* Bytes of a scan in reverse order */
PROVE int
jpeg_bytes(uint8_t *out, const uint8_t *in)
{
	const vec reverse = KEPT8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0), ones = SPLAT8(-1);
	return copy_group(out, in, reverse, ones);
}

PROVE unsigned
jpeg_odd(const uint64_t *x)
{
	return not_plain(x);
}

/* The value of a coefficient that is in no table. place: of its first bit, `size` bits further */
PROVE void
jpeg_value(uint8_t *slots, uint64_t *numbers, int i, int place, int block, int left, uint32_t least)
{
	lane_slots = slots;
	lane_lists = numbers;
	lanes.values = SLOT;
	lanes.room = 8;
	lane_to[i] = 1;
	odd_value(ODD_SLOT(i), i, at_place(place) | from_low((uint32_t) block << AT_BLOCK | (uint32_t) left << AT_LEFT), least);
}

/* How long the next code is. The limits begin with that of codes with a single bit. */
PROVE int
jpeg_code_length(const uint16_t *limits, uint32_t next)
{
	Codes c;
	memcpy(c.limit + 1, limits, 16 * sizeof(*limits));
	return code_length(&c, next);
}

static Codes both_codes[2];

/* The changes of first coefficients by the sums in n + 16 numbers. All codes are the second ones of a file, but only the last
 * two of three components have codes. */
PROVE void
jpeg_changes(uint64_t *numbers, int n, const uint8_t *counts, const uint8_t *symbols, int16_t *out)
{
	memcpy(both_codes[1].counts + 1, counts, 16);
	memcpy(both_codes[1].symbols, symbols, 16);
	codes_ready(&both_codes[1]);
	for (int i = 0; i < MCU_BLOCKS; i++)
		lane_part[i] = i == 5 ? 2 : i == 1 || i == 2;
	lanes.values = SLOT;
	lanes.dc[0] = 0;
	lanes.dc[1] = lanes.dc[2] = 1;
	lane_codes = both_codes;
	lane_lists = numbers;
	sum_changes(0, n, out);
}

/* Bytes of a scan for the lanes, and how many are in front of the first 0xff */
PROVE int
jpeg_fetched(uint8_t *out, const uint8_t *in)
{
	return fetch_group(out, in);
}

#elif defined(PLANES)
#include "../planes.c"

PROVE void
planes_range(const uint8_t *in, uint8_t *out, int n, int color)
{
	convert_row(in, out, n, color);
}

/* Two new rows, in one half of the vectors */
PROVE void
planes_down(const uint8_t *rows, size_t stride, const Two *weights, int pairs, int16_t *out, int n)
{
	sum_rows(rows, stride, weights, pairs, out, n);
}

/* Four new rows, which become columns if `turn` is 1 */
PROVE void
planes_across(int16_t *sums, Window *windows, Two *weights, int pairs, uint8_t *out, int n, int range, int turn, int stride)
{
	const Plane p = { .sums = sums, .across = { .pairs = pairs, .windows = windows, .weights = weights }, .w = n, .h = 4, .out = out, .range = range, .turn = turn, .stride = stride };
	finish_rows(&p, 0);
}

PROVE void
planes_turn(const uint8_t *lines, uint8_t *out, int stride, int n)
{
	turn_rows(lines, out, stride, n);
}

#elif defined(LOSSLESS)
#include "../vp8l.c"
#include "../vp8l-writer.c"

/* What the simple writer stores for four pixels, two in a row */
PROVE void
lossless_rests(const uint32_t *restrict pixels, uint32_t *restrict rests)
{
	for (int i = 0; i < 4; i++)
		rests[i] = less_near(pixels + i, 2, i % 2, i / 2);
}

/* A bit for each byte or pixel that equals the one d before it */
PROVE void
lossless_mask(const void *p, int n, int d, uint8_t *mask, int bytes)
{
	if (bytes == 1)
		compare_bytes(p, n, d, mask);
	else
		compare_pixels(p, n, d, mask);
}

PROVE unsigned
lossless_length(const uint8_t *plane, int i, int j, unsigned most)
{
	return equal_bytes(plane, i, j, most);
}

/* A row of alpha as differences to the gradient, or to the left */
PROVE void
lossless_filtered(const uint8_t *row, const uint8_t *above, int w, uint8_t *out, int horizontal)
{
	filter_row(row, above, w, out, horizontal);
}

PROVE size_t
lossless_join(const uint8_t *in, int w, int h, int bits, uint8_t *out)
{
	return join_indices(in, w, h, bits, out, w * h);
}

PROVE void
lossless_spread(const uint8_t *in, int n, uint32_t *out)
{
	spread_indices(in, n, out);
}

#elif defined(LOSSLESS_COLORS)
#include "../vp8l-colors.c"

/* Rows of a picture from y on, whose tiles have these pixels */
PROVE void
lossless_crossed(uint8_t *to, int stride, const uint8_t *from, int from_stride, int w, int y, int count, const uint32_t *tiles, int across, int shift, int reorder, int last)
{
	CrossColor colors[16];
	for (int i = 0; i < 16; i++)
		colors[i] = cross_color(tiles[i]);
	const CrossTiles cross = { colors, across, shift };
	take_colors(to, stride, from, from_stride, w, y, count, across ? &cross : NULL, reorder, last);
}

PROVE void
lossless_green_only(uint8_t *to, int stride, const uint8_t *from, int from_stride, int w, int count, uint32_t constant)
{
	take_green(to, stride, from, from_stride, w, count, constant);
}

PROVE void
lossless_subtracted(uint8_t *rows, int stride, int w, int count, int from)
{
	subtract_colors(rows, stride, w, count, from);
}

PROVE void
lossless_green_added(uint8_t *rows, int stride, int w, int count, int inverted)
{
	add_green(rows, stride, w, count, inverted);
}

PROVE void
lossless_palette(uint8_t *to, int stride, const uint8_t *from, int from_stride, int w, int count, const uint32_t *colors, int shift)
{
	look_up_colors(to, stride, from, from_stride, w, count, colors, shift);
}

PROVE void
lossless_levels(uint8_t *to, int stride, const uint8_t *from, int from_stride, int w, int count, const uint32_t *colors, int shift)
{
	look_up_levels(to, stride, from, from_stride, w, count, colors, shift);
}

PROVE void
lossless_kept(uint8_t *row, int w)
{
	keep_green(row, w);
}

#elif defined(LOSSLESS_ROWS)
#include "../vp8l-predict.c"

PROVE void
lossless_predicted(uint8_t *above, int stride, int w, int y, int count, const uint8_t *modes, int across, int shift)
{
	undo_predictions(above, stride, w, y, count, modes, across, shift);
}

#elif defined(ALPHA_PLANES)
#include "../alpha-reader.c"

PROVE void
alpha_filter(int filter, uint8_t *above, int w, int count, int first)
{
	undo_filter(filter, above, w, count, first);
}

#elif defined(LOSSLESS_SYMBOLS)
#include "../vp8l-symbols.c"

/* A copy with a distance of up to 15 bytes, or more */
PROVE void
lossless_repeated(uint8_t *pixels, int out, int count, int distance)
{
	const uint32_t room = out + count + 31;
	if (distance < 16)
		repeat_part(pixels, out, out - distance, count, distance, room);
	else
		copy_part(pixels, out, out - distance, count, room);
}

PROVE uint32_t
lossless_changes(const uint8_t *p, int green)
{
	return green ? changes(p) : color_changes(p);
}

#elif defined(VP8_BYTES)
#include <stddef.h>
/* Successful appends have the size change promised by output_write().
 * This test needs neither the contents of the parts nor their allocations. */
#define free(p) ((void) (p))
#include "../vp8/encoder.c"

int
output_write(Output *out, const void *data, size_t n)
{
	(void) data;
	/* A marked output simulates a short payload in lossy_retry. */
	out->size += n - (out->first && (n == 10 || n == 13));
	return 1;
}

/* For a picture with the indicated mode and coefficient partitions, compare the
 * number before writing with the actual lengths passed to output_write. The
 * carry byte is present even in a partition without a payload. A
 * positive lost names an absent piece, a negative one a piece with no
 * carry byte. Zero means all are present. Use the two bits of part_bits. */
static void
ready_bytes(Vp8 *v, int index, int bits, int first, int modes, const uint32_t *sizes, Piece *bytes, uint8_t *lead, int lost)
{
	_Static_assert(offsetof(Vp8, frames) == 14276 && sizeof(Frame) == 60 && QUEUE == 32, "layout of the frames");
	_Static_assert(offsetof(Vp8, list) == 16208 && sizeof(Partition) == 120 && MAX_PARTS == 8, "layout of the partitions");
	_Static_assert(offsetof(Vp8, parts) == 50768 && sizeof(int) == 4, "layout of the partition count");
	_Static_assert(offsetof(Vp8, parts) + sizeof(int) <= 0x20000, "room for the frames and partitions");
	const int parts = 1 << (bits & 3);
	v->frames[index].width = 1;
	v->frames[index].height = 1;
	v->frames[index].first = first;
	v->frames[index].part_bits = bits;
	v->parts = modes;
	for (int i = 0; i <= parts; i++) {
		bytes[i].size = lost == -1 - i ? 0 : 1 + (sizes[i] & (i ? 0xffffff : 0x7ffff));
		bytes[i].data = lead;
		v->list[i ? first + i - 1 : modes + index].bytes = lost == 1 + i ? NULL : bytes + i;
	}
}

PROVE int
lossy_bytes(Vp8 *v, int index, int bits, int first, int modes, const uint32_t *sizes, uint32_t *result)
{
	Piece bytes[MAX_PARTS + 1];
	uint8_t lead;
	ready_bytes(v, index, bits, first, modes, sizes, bytes, &lead, (int) sizes[MAX_PARTS + 1]);
	Output out = { 0 };
	result[0] = vp8_size(v, index);
	const int done = vp8_write(v, index, &out);
	result[1] = out.size;
	return done;
}

/* These private names also appear in the VP8 translation unit. */
#define Pair WebpPair
#define Settings WebpSettings
#define Shown WebpShown
#define part_size webp_part_size
#define queued webp_queued
#define add_picture webp_add_picture
#include "../webp.c"
#undef add_picture
#undef queued
#undef part_size
#undef Shown
#undef Settings
#undef Pair

/* The comparison at write_lossy, from the same partitions as lossy_bytes.
 * Both ends of the alpha payload may be anywhere. The start of the
 * output includes the ANMF header and all preceding chunks. */
PROVE int
lossy_chunks(Vp8 *v, int index, int bits, int first, int modes, const uint32_t *sizes,
	const uint32_t *bounds, Lossy *l, uint8_t *data, uint32_t *result)
{
	Piece bytes[MAX_PARTS + 1];
	uint8_t lead;
	const int at = index & (QUEUE - 1);
	ready_bytes(v, at, bits, first, modes, sizes, bytes, &lead, (int) sizes[MAX_PARTS + 1]);
	_Static_assert(MOST_BUFFER == (1u << 30), "size of a buffer");
	_Static_assert(offsetof(Lossy, ends) == 36 && sizeof(Lossy) < 512, "layout of queued pictures");
	l->vp8 = v;
	l->alpha.data = data;
	l->alpha.size = bounds[0];
	/* Element 31 is unused when this is the first picture. */
	l->ends[(at + QUEUE - 1) % QUEUE] = bounds[1];
	l->ends[at] = bounds[2];
	Output out = { .size = bounds[3] };
	result[0] = alpha_size(l, index);
	result[1] = lossy_size(l, index);
	const int done = lossy_write(l, index, &out);
	result[2] = out.size;
	return done;
}

/* One output piece. Its end is the position that the frame must save
 * for a later repeat. A request for another attempt cannot change it. */
Place
output_end(const Output *o)
{
	return (Place) { .at = o->size };
}

void
need_care(void)
{
}

/* The exact candidate, if any, starts at the beginning of its buffer.
 * For the number of bytes only its length matters. Test write_lossy
 * itself, including the frame header, the limit and the final check. */
PROVE int
lossy_frame(Vp8 *v, int index, int bits, int first, int modes, const uint32_t *sizes,
	const uint32_t *bounds, uint8_t *area, uint8_t *data, uint32_t *result, int slot)
{
	_Static_assert(offsetof(Movie, lossy) <= 32768 && sizeof(Movie) - offsetof(Movie, lossy) <= 32768, "room for the movie");
	_Static_assert(HEADER == 44 && FRAME_HEAD == 24 && MOST_MOVIE == 12582912 && MOST_FRAMES == 1000, "WebP limits");
	Movie *const m = (Movie *) (area + (32768 - offsetof(Movie, lossy)));
	Piece bytes[MAX_PARTS + 1];
	uint8_t lead, head[HEADER] = { 0 };
	ready_bytes(v, index, bits, first, modes, sizes, bytes, &lead, 0);
	m->width = m->height = 1;
	m->head = head;
	m->most = m->first = m->later = m->spared = 0;
	m->lossy.vp8 = v;
	m->lossy.alpha.data = data;
	m->lossy.alpha.size = bounds[0];
	m->lossy.ends[(index + QUEUE - 1) % QUEUE] = bounds[1];
	m->lossy.ends[index] = bounds[2];
	m->out = (Output) { .size = bounds[3] };
	m->profile = bounds[4];
	m->lossy.exact.data = data;
	m->lossy.exact.size = bounds[5];
	m->payloads[slot] = (Payload) { 0 };
	const Rect r = { .w = 1, .h = 1 };
	const Queued q = { .rect = r, .exact = r, .chunk_size = bounds[5], .sure = bounds[6] & 1, .only = bounds[6] >> 1 };
	const int status = write_lossy(m, q, slot, index);
	result[0] = m->out.size;
	result[1] = m->payloads[slot].size;
	result[2] = m->payloads[slot].start.at;
	return status;
}

/* Also test the guard at the end of write_lossy. Only this kernel
 * can request the faulty append in output_write above. Indices beyond
 * the queue exercise part_end's check before looking up an alpha end. */
PROVE int
lossy_retry(Vp8 *v, uint8_t *area, int i, const uint32_t *sizes, const uint32_t *limits, uint8_t *data, uint32_t *result)
{
	Movie *const m = (Movie *) (area + (32768 - offsetof(Movie, lossy)));
	Piece bytes[MAX_PARTS + 1];
	uint8_t lead, head[HEADER] = { 0 };
	ready_bytes(v, i & (QUEUE - 1), 1, 0, 2, sizes, bytes, &lead, (int) sizes[MAX_PARTS + 1]);
	m->width = limits[0];
	m->height = limits[1];
	m->head = head;
	m->most = m->first = m->later = m->spared = 0;
	m->lossy = (Lossy) { .vp8 = v, .alpha = { .data = data, .size = 8 }, .ends = { 8 },
		.exact = { .data = data, .size = 13 } };
	m->out = (Output) { .first = limits[4] ? bytes : NULL, .size = HEADER };
	m->profile = 0;
	m->payloads[0] = (Payload) { 0 };
	const Rect r = { .w = 1, .h = 1 };
	const Queued q = { .rect = r, .exact = r, .chunk = limits[2], .chunk_size = limits[3], .sure = 1 };
	const int status = write_lossy(m, q, 0, i);
	result[0] = m->out.size;
	result[1] = m->payloads[0].size;
	result[2] = m->payloads[0].start.at;
	result[3] = head[20];
	return status;
}

#elif defined(LOSSY)
#include "../vp8/encoder.c"

/* A block from the 13 pixels around it, in the order of Edge */
PROVE void
lossy_prediction(const uint8_t *edge, uint8_t *out, int mode)
{
	wasm_v128_store(out, predict_small(wasm_v128_load(edge), mode));
}

PROVE void
lossy_block(const int16_t *pairs, const uint8_t *prediction, uint8_t *out)
{
	const vec p = wasm_v128_load(prediction);
	wasm_v128_store(out, reconstruct(wasm_v128_load(pairs), wasm_v128_load(pairs + 8),
		wasm_u16x8_extend_low_u8x16(p), wasm_u16x8_extend_high_u8x16(p)));
}

PROVE void
lossy_second(const int16_t *in, int16_t *out)
{
	second_inverse(in, out);
}

INLINE void
large(const uint8_t *above, const uint8_t *left, int16_t *restrict out, int n, int has_above, int has_left, int mode)
{
	Large p;
	vec v[32];
	large_edges(&p, above, left, n, has_above, has_left);
	large_prediction(&p, (const int[]) { MODE_DC, MODE_TM, MODE_V, MODE_H }[mode], n, v);
	for (int i = 0; i < 2 * n * n; i++)
		wasm_v128_store(out + 8 * i, v[i]);
}

/* A macroblock of brightness, or half as wide for colors, from what is above
 * and, from the bottom to the corner, what is left of it */
PROVE void
lossy_large(const uint8_t *above, const uint8_t *left, int16_t *out, int color, int has_above, int has_left, int mode)
{
	if (color)
		large(above, left, out, 2, has_above, has_left, mode);
	else
		large(above, left, out, 4, has_above, has_left, mode);
}

/* The blocks of a macroblock, from its planes, or from pixels in one of three ways, which `v` says then */
PROVE int
lossy_import(const uint8_t *pixels, int stride, Blocks *out, const uint8_t *u, const uint8_t *v)
{
	if (u)
		import_planes(out, pixels, u, v, stride);
	else if ((uintptr_t) v == ALL_COMPARED)
		import_rows(out, pixels, stride);
	else if ((uintptr_t) v == ONLY_GROUPS)
		import_large(out, pixels, stride);
	else
		import_plain(out, pixels, stride);
	return 0;
}

/* The same if all pixels are like the first one */
PROVE void
lossy_single(const uint8_t *pixel, Blocks *out)
{
	import_single(out, pixel);
}

/* The sums of the squares of blue and red, and of green, for two groups, from four pixels in each of two rows */
PROVE void
lossy_squares(const uint8_t *p, int stride, vec *out)
{
	const vec a = wasm_v128_load(p), b = wasm_v128_load(p + stride), low = SPLAT32(0xff);
	out[0] = sum_squares(wasm_v128_and(a, SPLAT16(0xff)), wasm_v128_and(b, SPLAT16(0xff)));
	out[1] = sum_squares(wasm_v128_and(wasm_u32x4_shr(a, 8), low), wasm_v128_and(wasm_u32x4_shr(b, 8), low));
}

/* Both colors of four groups */
PROVE void
lossy_tints(const vec *four, vec *out)
{
	const Tints t = in_levels(tints_from(four[0], four[1], &SHADES));
	out[0] = t.first;
	out[1] = t.second;
}

/* One of two colors for each of four groups, which are in eighths of a level */
PROVE void
lossy_stronger(const vec *colors, vec *out)
{
	vec tied = wasm_i32x4_splat(0);
	const Tints plain = { colors[0], colors[1] }, light = { colors[2], colors[3] }, t = stronger_of(plain, light, rough_strength(plain, light), &tied);
	out[0] = t.first;
	out[1] = t.second;
	out[2] = tied;
}

/* 16 pixels from ten groups in each of two rows */
PROVE void
lossy_mixed(const int16_t *own, const int16_t *other, vec *out)
{
	const Neighbours a = neighbours_of(own), b = neighbours_of(other);
	mix_tints(out, &a, &b);
}

PROVE void
lossy_other_tint(const uint8_t *pixels, const vec *uv, vec *out)
{
	const vec x = wasm_v128_load(pixels);
	*out = other_tint(wasm_v128_and(x, SPLAT16(0xff)), wasm_u16x8_shr(x, 8), *uv, &SHADES);
}

/* The rest times 32 and m times 256, without what is behind their points */
PROVE void
lossy_rest(const uint8_t *pixels, const vec *uv, vec *out)
{
	const vec x = wasm_v128_load(pixels);
	const Shown shown = shown_with(luminance_of(wasm_v128_and(x, SPLAT16(0xff)), wasm_v128_and(wasm_u32x4_shr(x, 8), SPLAT32(0xff))), *uv, &SHADES);
	out[0] = wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_mul(shown.rest, SPLATF(32.f)));
	out[1] = wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_mul(shown.m, SPLATF(256.f)));
}

/* The brightness for a gray, which comes times 256 and from -16 on */
PROVE void
lossy_brightness(const vec *gray, vec *out)
{
	*out = brightness_of(wasm_f32x4_sub(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(*gray), SPLATF(1.f / 256)), SPLATF(16.f)), &SHADES);
}

PROVE void
lossy_forward(const uint8_t *source, const uint8_t *prediction, vec *out)
{
	const vec s = wasm_v128_load(source), p = wasm_v128_load(prediction);
	residual(wasm_u16x8_extend_low_u8x16(s), wasm_u16x8_extend_high_u8x16(s),
		wasm_u16x8_extend_low_u8x16(p), wasm_u16x8_extend_high_u8x16(p), out);
}

PROVE void
lossy_averages(const int16_t *in, int16_t *out)
{
	second_forward(in, out);
}

/* The numbers for the four kinds of blocks: brightness, the same when the
 * averages are elsewhere, those averages, and colors. Then those for brightness, with and without averages, with EFFORT_SMALL:
 * for a frame of an animation, a large picture and a small one */
PROVE void
lossy_steps(Vp8 *v, int step, int photo, vec (*out)[8])
{
	vp8_tuning(&v->tuning, 0);
	v->tuning.step = step;
	if (photo)
		vp8_tune_photo(&v->tuning);
	set_quantizers(v);
	const Settings *const s = &v->settings;
	/* Only what makes levels. The numbers behind that are for estimates, which choose modes. */
	_Static_assert(offsetof(Matrix, limit) == sizeof(*out), "those for levels come first");
	for (int k = 0; k < 8; k++) {
		out[0][k] = ((const vec *) &s->small)[k];
		out[1][k] = ((const vec *) &s->large)[k];
		out[2][k] = ((const vec *) &s->second)[k];
		out[3][k] = ((const vec *) &s->chroma)[k];
	}
	const Picture pictures[3] = { { .moving = 1, .width = 16, .height = 16 }, { .width = 16 * 89, .height = 16 * 9 }, { .width = 16 * 100, .height = 16 * 8 } };
	_Static_assert(89 * 9 == LARGE_PICTURE + 1 && 100 * 8 == LARGE_PICTURE, "the sizes are next to the limit");
	for (int i = 0; i < 3; i++) {
		need_stronger_waves(v, &pictures[i]);
		for (int k = 0; k < 8; k++) {
			out[4 + 2 * i][k] = ((const vec *) &s->small)[k];
			out[5 + 2 * i][k] = ((const vec *) &s->large)[k];
		}
	}
}

/* The symbols of a block. Returns whether it has any levels, and how many symbols there are. */
PROVE int
lossy_symbols(const vec *levels, uint32_t *symbols, int paired, int type, int context)
{
	uint32_t *end = symbols;
	block_tables();
	const int some = put_block(&end, levels[0], levels[1], paired, type, context);
	return (int) (end - symbols) << 1 | some;
}

/* Complete the symbols for large levels. Returns how many more there are. */
PROVE int
lossy_categories(uint32_t *symbols, const vec *levels, int paired, int first)
{
	const vec bytes = pick(wasm_u8x16_narrow_i16x8(levels[0], levels[1]), paired ? KEPT8(ZIGZAG_PAIRED) : KEPT8(ZIGZAG_ROWS));
	return complete_large(symbols, first, bytes, levels[0], levels[1], paired);
}

/* What remains of the coefficients of a block, of brightness or others. Returns whether it is anything. */
PROVE int
lossy_quantize(vec *c, const Matrix *m, int brightness)
{
	vec levels[2];
	const vec some = brightness ? put_strong_levels(levels, c, m) : put_levels(levels, c, m);
	c[0] = wasm_i16x8_mul(levels[0], m->step[0]);
	c[1] = wasm_i16x8_mul(levels[1], m->step[1]);
	return wasm_v128_any_true(some);
}

/* The predictions of a block in the order of the modes, and the best one */
PROVE unsigned
lossy_submode(const uint8_t *edge, const uint8_t *source, const int32_t *score, vec *predictions)
{
	vec scores[3];
	score_submodes(wasm_v128_load(edge), wasm_v128_load(source), score, predictions, scores);
	return least_score(scores);
}

/* The errors of the modes for whole macroblocks, whose source has 16 bits. The
 * first two of these modes need calculations, whose results are in out. */
PROVE void
lossy_errors(const uint8_t *above, const uint8_t *left, const vec *source, vec *out, vec *errors, int n)
{
	Large p;
	large_edges(&p, above, left, n, 1, 1);
	*out = p.dc;
	if (n == 2)
		large_prediction(&p, MODE_TM, 2, out + 1);
	else
		large_prediction(&p, MODE_TM, 4, out + 1);
	*errors = large_errors(&p, source, n);
}

PROVE int
lossy_choice(const vec *errors, const int32_t *bias, int *score)
{
	return best_of_four(*errors, bias, score);
}

/* The neighbors of all blocks of a macroblock that will look like this. Then what
 * code_split() leaves for the next macroblocks. */
PROVE void
lossy_edges(uint8_t *line, const uint8_t *before, const vec *blocks, int last_column, vec *out, uint8_t *side)
{
	Macroblock *const m = &current;
	m->above_y = line;
	m->last_column = last_column;
	memcpy(m->left.y, before, 17);
	surround(m);
	for (int i = 0; i < 16; i++)
		NEAR(m, i & 3, i >> 2) = blocks[i];
	for (int i = 0; i < 16; i++)
		out[i] = edge_of(&NEAR(m, i & 3, i >> 2));
	put_sides(m, NEAR(m, 3, 0), NEAR(m, 3, 1), NEAR(m, 3, 2), NEAR(m, 3, 3));
	memcpy(side, m->left.y, 16);
	wasm_v128_store(m->above_y, bottom_row(&NEAR(m, 0, 3)));
}

/* What a decoder makes of these levels */
PROVE void
lossy_rebuilt(const vec *levels, const uint8_t *prediction, const Matrix *m, uint8_t *out)
{
	const vec p = wasm_v128_load(prediction), both[2] = { wasm_u16x8_extend_low_u8x16(p), wasm_u16x8_extend_high_u8x16(p) };
	wasm_v128_store(out, pixels_of(levels, m, both));
}

PROVE int
lossy_mean(const uint8_t *above, const uint8_t *left, int n, int has_above, int has_left)
{
	return edge_mean(above, left, n, has_above, has_left);
}

#elif defined(FRAME_COLOR)
/* Keep one call for a pixel and one for the scalar part of a row. */
static __attribute__((noinline)) uint32_t over(uint32_t top, uint32_t below);
static __attribute__((noinline)) int draw_each(uint32_t *out, const uint32_t *in, int from, int end,
	int blend, uint16_t *marks, int column);
#include "../drawn.h"

/* An arbitrary pixel and the one under it. */
PROVE uint32_t
frame_color(uint32_t top, uint32_t below)
{
	return over(top, below);
}

PROVE int
frame_one(uint32_t *out, const uint32_t *in, int from, int blend, uint16_t *marks, int column, int n)
{
	return draw_each(out, in, from, from + n, blend, marks, column);
}

PROVE int
frame_row(uint32_t *out, const uint32_t *in, int w, int blend, uint16_t *marks, int column)
{
	return draw_marked(out, in, w, blend, marks, column);
}

PROVE void
frame_clear(uint32_t *out, int w, uint16_t *marks, int column)
{
	clear_marked(out, w, marks, column);
}

#elif defined(WEBP)
#include "../webp.c"

PROVE int
webp_opaque(const uint8_t *pixels, int stride, int w, int h)
{
	return is_opaque(pixels, stride, w, h);
}

PROVE void
webp_alpha(const uint8_t *pixels, int stride, int w, int h, uint8_t *out)
{
	copy_alpha(pixels, stride, w, h, out);
}

PROVE int
webp_visible(uint8_t *out, const uint32_t *pixels, int hidden)
{
	return visible_alpha(out, pixels, hidden);
}

PROVE int
webp_same(const uint32_t *src, uint32_t *dst, int n)
{
	return keep_same(src, dst, n);
}

PROVE int
webp_changed(const uint32_t *frame, int w, int h, int x, int y, int columns, int rows, int first, const uint16_t *marks, uint32_t *out)
{
	return copy_changed(frame, w, h, (Rect) { x, y, columns, rows }, first, marks, out);
}

PROVE void
webp_painted(uint16_t *words, const uint16_t *marks, int n, int add)
{
	change_words(words, marks, n, add);
}

#elif defined(GIF_ROWS)
#include "../gif-reader.c"

/* The colors of a frame over the canvas without the last one, which can be the
 * canvas itself. marks tells which pixels changed. */
PROVE void
gif_blend(uint32_t *out, const uint32_t *base, const uint32_t *row, uint16_t *marks)
{
	const vec c0 = wasm_v128_load(row), c1 = wasm_v128_load(row + 4), c2 = wasm_v128_load(row + 8), c3 = wasm_v128_load(row + 12);
	const vec b0 = wasm_v128_load(base), b1 = wasm_v128_load(base + 4), b2 = wasm_v128_load(base + 8), b3 = wasm_v128_load(base + 12);
	*marks = put_group(out, blend(c0, b0), blend(c1, b1), blend(c2, b2), blend(c3, b3));
}

PROVE void
gif_restore(uint32_t *out, const uint32_t *base, uint16_t *marks, int groups)
{
	restore_groups(out, base, groups, marks);
}

PROVE void
gif_indices(uint8_t *out, const uint8_t *base, const uint8_t *row, uint16_t *marks, int groups, int transparent)
{
	draw_indices(out, base, row, groups, marks, transparent);
}

PROVE void
gif_index_ends(uint8_t *row, const uint8_t *base, const uint8_t *index, int x, int end, uint16_t *marks, int transparent)
{
	draw_index_ends(row, base, index, x, end, marks, transparent);
}

PROVE void
gif_restore_indices(uint8_t *out, const uint8_t *base, uint16_t *marks, int groups)
{
	restore_indices(out, base, groups, marks);
}

static void
take_palette(const uint32_t *colors)
{
	memcpy(palette, colors, sizeof(palette));
}

/* From a frame with indices to the canvas, for whole groups of 16 pixels */
PROVE void
gif_groups(uint32_t *out, const uint32_t *base, const uint8_t *index, uint16_t *marks, int groups, int transparent, const uint32_t *colors)
{
	take_palette(colors);
	if (out == base)
		draw_groups(out, index, groups, marks, transparent);
	else
		draw_groups_over(out, base, index, groups, marks, transparent);
}

PROVE void
gif_ends(uint32_t *row, const uint32_t *base, const uint8_t *index, int x, int end, uint16_t *marks, const uint32_t *colors)
{
	take_palette(colors);
	draw_ends(row, base, index, x, end, marks);
}

/* Row y of a picture with a single frame, whose rows begin at `top` */
PROVE void
gif_picture(const uint8_t *indices, uint8_t *row, int width, int x, int w, int written, const uint32_t *colors, int y, int top, int h, int interlace)
{
	take_palette(colors);
	Gif g = { .width = width, .indices = (uint8_t *) indices - GIF_FRONT, .written = written };
	g.header.rect = (Rect) { x, top, w, h };
	g.header.interlace = interlace;
	gif_row(&g, y, row);
}

PROVE int
gif_same(const uint32_t *known, int transparent, const uint32_t *colors)
{
	take_palette(colors);
	Gif g;
	memcpy(g.known, known, sizeof(g.known));
	g.header.control.transparent = transparent;
	return same_colors(&g);
}

#elif defined(GIF_PLANES)
#include "../gif-planes.c"

/* The sums of the last of two lines, whose rows of the source have these weights. The canvas has 32 rows. */
PROVE void
planes_rows(const uint8_t *canvas, const RowPair *rows, const Below *below, int16_t *sums, int w, int indexed, int start, int end)
{
	const Planes p = { .w = w, .h = 32, .lines = 2, .row_pairs = below->pairs, .below = (Below *) below, .rows = (RowPair *) rows, .sums = sums };
	const Canvas source = { canvas, indexed };
	sum_columns(&p, 1, take_pairs(&p, 1), &source, (Window) { start, end });
}

static Planes
planes_of(uint8_t *y, uint16_t *marks, int w, int h, int blocks)
{
	const int out_w = PLANES_BLOCK * blocks, lines = (h + 1) / 2, stride = 16 * MARK_WORDS(out_w);
	return (Planes) { .w = w, .h = h, .out_w = out_w, .blocks = blocks, .lines = lines, .stride = stride, .quarter = lines * stride / 2, .y = y, .marks = marks };
}

/* No difference is small enough for this, not even none. */
static const Slack nothing_fits = { .sums = { -1, -1, -1, -1 }, .outside = { [0 ... 15] = 255 }, .each = 255, .color = 255 };

/* The blocks behind `from` in the last of two lines, from these sums. All of them get their new values, or some may stay if these
 * are the same. */
PROVE void
planes_columns(const int16_t *sums, const Term *units, const Below *below, uint8_t *y, uint16_t *marks, int w, int from, int blocks, int terms, int across, int stay, Columns kind)
{
	Planes p = planes_of(y, marks, w, 4, blocks);
	if (stay)
		planes_slack(&p, 0);
	else
		p.slack = nothing_fits;
	p.row_pairs = 1;
	p.across = across;
	p.terms = terms;
	p.units = (Term *) units;
	p.below = (Below *) below;
	p.sums = (int16_t *) sums;
	if (kind == HALVED)
		reduce_halves(&p, 1, from, blocks);
	else if (kind == BY_FOUR)
		reduce_fours(&p, 1, from, blocks);
	else if (terms == 1)
		reduce_near_columns(&p, 1, from, blocks);
	else
		reduce_far_columns(&p, 1, from, blocks);
}

/* Both rows of the brightness of a block, then U and V. The last block has this many colors in a row. Returns
 * their marks, or none if the block may stay as it is for this step. */
PROVE unsigned
planes_put(const uint8_t *values, uint8_t *y, int blocks, int block, int colors, int step)
{
	Planes p = planes_of(y, NULL, 8, 2, blocks);
	p.out_w -= 8 - 2 * colors;
	planes_slack(&p, step);
	return put_values(&p, 0, block, wasm_v128_load(values), wasm_v128_load64_zero(values + 16));
}

/* Spread the marks of the colors of these lines. */
PROVE void
planes_spread(uint16_t *marks, int out_w, int lines, int first, int end)
{
	const Planes p = { .w = 2 * out_w + 5, .h = 4 * lines + 1, .out_w = out_w, .out_h = 2 * lines, .lines = lines, .marks = marks };
	spread_colors(&p, first, end);
}

/* A line of a picture which isn't reduced */
PROVE void
planes_copied(const uint8_t *canvas, uint8_t *y, uint16_t *marks, int w, int h, int line, int indexed, int stay)
{
	const int blocks = (w + PLANES_BLOCK - 1) / PLANES_BLOCK;
	Planes p = planes_of(y, marks, w, h, blocks);
	if (stay)
		planes_slack(&p, 0);
	else
		p.slack = nothing_fits;
	const Canvas source = { canvas, indexed };
	if (indexed)
		copy_indices(&p, &source, line, 0, blocks);
	else
		copy_words(&p, &source, line, 0, blocks);
}

PROVE void
planes_words(const uint8_t *indices, uint32_t *out)
{
	wasm_v128_store(out, load_four(indices, 1));
}

/* A bit for each byte that isn't zero */
PROVE void
planes_marks_of(const uint8_t *bytes, int end, uint64_t *bits)
{
	find_marks(bytes, end, bits);
}

#elif defined(MARKS)
#include "../marks.c"

PROVE void
marks_join(const uint16_t *marks, int stride, int rows, int start, int end, uint16_t *out)
{
	join_marks(marks, stride, rows, (Words) { start, end }, out);
}

#elif defined(VP8_LAYOUT)
#define VP8_LAYOUT_WORDS
#include "../proofs/memory/vp8-placement.h"

PROVE uint32_t
lossy_address(uint32_t pointer, uint32_t place, uint32_t color, uint32_t apart, uint32_t half, uint32_t left, uint32_t above)
{
	return vp8_says_room(pointer, place, color, apart, half, left, above);
}

PROVE uint32_t
lossy_offsets(uint32_t place, uint32_t color, uint32_t apart, uint32_t stride,
	uint32_t row_bytes, uint32_t plane_bytes, uint32_t x, uint32_t step)
{
	return vp8_says_offsets(place, color, apart, stride, row_bytes, plane_bytes, x, step);
}

#elif defined(DECODER)
#include <stddef.h>
#define SMALL_BLOCK STEP
#include "../vp8/draw.h"
#define EDGE STEP
#include "../vp8/smooth.h"
#include "../vp8/tokens.h"
#include "../vp8/pixels.c"

/* A block of the decoder, with a distance of 1 between levels. They are zero again
 * afterwards. */
PROVE void
lossy_decoded(int16_t *levels, const uint8_t *prediction, uint8_t *out, int one)
{
	const vec steps = wasm_i16x8_const_splat(1);
	if (one)
		spread_first(levels, 1);
	else
		transform_block(levels, steps, steps);
	wasm_v128_store(out, change_block(wasm_v128_load(prediction), levels));
}

/* The brightness of a macroblock, or both colors, with a single prediction. changes
 * can be NULL. */
PROVE void
lossy_drawn(const Border *above, const Border *left, const Corner *corner, Blocks *out, Changes *changes, int colors, int mode, int has_above, int has_left)
{
	(colors ? draw_colors : draw_large)(out, changes, !!changes, mode, above, left, corner, has_above, has_left);
}

/* The brightness of a macroblock with a prediction for each block */
PROVE void
lossy_small(const Border *above, const Border *left, const Corner *corner, const uint8_t *right, const uint8_t *modes, Blocks *out, Changes *changes)
{
	draw_small(out, changes, modes, above, right, left, corner);
}

/* One of these blocks, from the 13 samples around it in the order of Edge */
PROVE void
lossy_small_block(const uint8_t *edge, int mode, int16_t *change, uint8_t *out)
{
	wasm_v128_store(out, draw_block(wasm_v128_load(edge), mode, change));
}

/* The first level of each block of brightness from the block of first levels, and which ones aren't zero */
PROVE void
lossy_firsts(int16_t *levels, int16_t (*blocks)[16], int first, int others, uint32_t *used)
{
	*used = (uint32_t) second_transform(levels, (Steps) { first, others }, blocks);
}

/* The levels of these blocks become what is added to them. */
PROVE void
lossy_changes(int16_t (*blocks)[16], int low, int high, int first, int others)
{
	transform_blocks(blocks, (uint64_t) (uint32_t) high << 32 | (uint32_t) low, (Steps) { first, others });
}

/* The place of each sample of a macroblock in Blocks */
PROVE void
lossy_order(uint16_t *out)
{
	for (int plane = 0; plane < 3; plane++)
		for (int row = 0; row < (plane ? 8 : 16); row++)
			for (int column = 0; column < (plane ? 8 : 16); column++)
				*out++ = PLACE_IN_BLOCKS(plane, column, row);
}

PROVE void
lossy_sides(const Blocks *b, Border *above, Border *left, Corner *corner)
{
	keep_sides(b, above, left, corner);
}

PROVE void
lossy_turned(vec *lines, int color)
{
	(color ? turn_colors : turn_brightness)(lines);
}

/* Four columns, from a plane and to another one */
PROVE void
lossy_columns(const uint8_t *from, uint8_t *to, int place, int apart, int stride, vec *columns)
{
	load_columns(columns, from, place, apart, stride);
	store_columns(columns, to, place, apart, stride);
}

PROVE void
lossy_limits(int level, int sharpness, int simple, vec *limits)
{
	const Smoothing s = smoothing_of(level, sharpness, simple);
	memcpy(limits, (const vec[]) { s.outer, s.inner, s.interior, s.rough }, 4 * sizeof(vec));
}

PROVE int
lossy_bool(Bools *b, int chance)
{
	return any_bool(b, chance);
}

PROVE void
lossy_filled(Bools *b)
{
	fill(b);
}

/* What depends on the place of a level */
PROVE void
lossy_places(uint32_t (*to)[4])
{
	for (int place = 0; place < 16; place++) {
		to[place][0] = vp8_bands[place];
		to[place][1] = vp8_scan[place];
		to[place][2] = vp8_next[place];
		to[place][3] = vp8_large[place];
	}
}

PROVE void
lossy_chances(Chances *to, const Chances *chances)
{
	keep_chances(to, chances);
}

/* Four answers for each of eight rows */
PROVE void
lossy_put(char *to, int distance, const vec *least, const vec *low)
{
	put_answers(to, distance, least, low);
}

/* The tables for eight ranges */
PROVE void
lossy_answers(const vec *ranges, const uint8_t *chances, Answer *answers, int context, int can_end)
{
	make_small(answers, 16, *ranges, chances, context, can_end);
}

PROVE void
lossy_answers2(const vec *ranges, const uint8_t *chances, Large *answers)
{
	make_large(answers, *ranges, chances);
}

/* When do four blocks end before their first level? For all ranges, and then for one of them */
PROVE void
lossy_four_ends(Small *first, uint32_t chance)
{
	four_ends(first, chance);
}

PROVE uint32_t
lossy_end_at(const char *tables, uint32_t row)
{
	return end_at(tables, row);
}

/* The next level, with tables that are there already. `state` has the word before and behind it, the next row and the end. */
PROVE int
lossy_token(uint64_t *state, const char *tables, uint32_t from, int place, int16_t *block)
{
	Bools b = { 0 };
	Token t = { .value = state[0], .next = state[1] };
	const int found = read_token(&t, &b, tables, from, place, block);
	state[0] = t.value;
	state[1] = t.next;
	state[2] = t.end;
	return found;
}

/* The pixels of row y in a picture with w × h of them. There is room for 16 rows,
 * which are 128 samples apart, and row `first` is the first one in memory. */
PROVE void
lossy_pixels(const uint8_t *planes, int w, int h, int y, int first, const uint8_t *alpha, uint8_t *out)
{
	const Vp8Rows rows = { .y = planes, .u = 2048, .v = 2560, .stride = 128, .color_stride = 64, .room = 16, .first = first, .end = h };
	vp8_pixels(&rows, w, h, y, 1, alpha, out, 4 * w);
}

/* The edge between four lines and the next four, or the one behind these. Limits: for an edge between macroblocks,
 * for one inside, and the other two. What the code knows about the edge on the way makes the proof simpler. */
PROVE void
lossy_seam(vec *lines, const uint8_t *limits, vec *seen, int outer)
{
	const Smoothing s = { .outer = wasm_v128_load8_splat(limits), .inner = wasm_v128_load8_splat(limits + 1),
		.interior = wasm_v128_load8_splat(limits + 2), .rough = wasm_v128_load8_splat(limits + 3) };
	const Seam e = look_at_seam(lines + (outer ? 0 : 4), &s, outer ? s.outer : s.inner, outer);
	seen[0] = e.used;
	seen[1] = e.rough;
	seen[2] = e.change;
	if (outer)
		smooth_outer(lines, &s);
	else
		smooth_inner(lines + 4, &s);
}

/* at: which edges there are, on the left, above, and inside, and whether colors have them, too */
PROVE void
lossy_placed(const Blocks *blocks, uint8_t *planes, int place, int color, int apart, int stride, const Smoothing *s, int at)
{
	const Seams seams = { at & 1, at >> 1 & 1, at >> 2 & 1, at >> 3 };
	put_smoothed(blocks, planes, place, color, apart, stride, s, seams);
}

#elif defined(RESIZE)
#include "../areas.c"
#include "../lanczos.c"
#include "../strips.c"
#include "../resize.c"

PROVE void
resize_half(const uint8_t *rows, const uint8_t *held, size_t stride, uint8_t *out, int n, int clear)
{
	(clear ? half_clear : half_opaque)(rows, held, stride, out, n);
}

/* Add one masked row, or 1, 2 or 4 plain ones. */
PROVE void
resize_add(const uint8_t *rows, uint32_t stride, const int16_t *weights, int n, int16_t *sums, int w, int start)
{
	const uint32_t at[] = { 0, stride, 2 * stride, 3 * stride };
	(n == MASKED ? add_masked_row : n == 1 ? add_one_row : n == 2 ? add_two_rows : add_four_rows)(rows, at, weights, sums, w, start);
}

PROVE void
resize_add_clear(const uint8_t *rows, uint32_t at, const int16_t *weight, int16_t *sums, int w, int start)
{
	add_clear_row(rows, &at, weight, sums, w, start);
}

PROVE void
resize_add_clear_again(const uint8_t *rows, const int16_t *weight, int16_t *sums, int16_t *once, int w, int start, int again)
{
	const uint32_t at = 0;
	add_clear_row(rows, &at, weight, once, w, 1);
	add_clear_again(rows, &at, weight, sums, w, start, again);
}

/* The same translucent row in n places of a group, or one row taken several times. */
PROVE void
resize_group(const uint8_t *row, const int16_t *weights, int16_t *sums, int16_t *once, int w, int start, int n, int again)
{
	const uint32_t at[4] = { 0 };
	add_clear_row(row, at, weights, once, w, 1);
	add_part(row, at, weights, n, again, sums, w, start);
}

/* Add up to n rows with small weights. Returns whether all pixels are opaque. */
PROVE int
resize_dots(const uint8_t *rows, size_t stride, int count, const int16_t *weights, int n, int16_t *sums, int w, int start)
{
	return (n > 6 ? dot_rows_8 : n > 4 ? dot_rows_6 : n > 2 ? dot_rows_4 : dot_rows_2)(rows, stride, count, weights, sums, w, start);
}

PROVE int
resize_kind(const uint8_t *row, int w)
{
	return row_kind(row, w);
}

PROVE int
resize_chunk(const uint8_t *above, const uint8_t *rows, size_t stride, int n)
{
	return chunk_differs(above, rows, stride, n);
}

PROVE int
resize_same(const uint8_t *last, size_t step, int w, int *where)
{
	return same_behind(last, step, w, where);
}

/* Which of n rows differ from the one above */
PROVE void
resize_differ(const uint8_t *above, const uint8_t *rows, size_t stride, int n, int w, uint64_t *differ)
{
	compare_rows(above, rows, stride, n, w, differ);
}

/* Some pixels of a row. total and sum are those of the weights of rows and columns. */
PROVE void
resize_finish(int16_t *sums, Pair *pairs, int each, int total, int sum, uint8_t *line, int from, int end, int out_w, int clear)
{
	const Areas x = { .src = sum, .dst = 1, .whole = 1, .most = COLUMNS_MOST };
	const Filter f = { .sums = sums, .columns = pairs, .column_pairs = each, .total = total, .line = line, .out_w = out_w, .below = { from, end }, .x = x };
	(clear ? finish_clear : finish_opaque)(&f);
}

PROVE void
resize_widen(const uint8_t *row, int16_t *out, int w, int alpha)
{
	widen(row, out, w, alpha);
}

PROVE void
resize_start(int16_t *sums, int n, int alpha)
{
	(void) alpha;
	start_sums(sums, n);
}

/* Pairs of pixels from four rows. look: also return whether all of them are opaque. */
PROVE int
resize_pack(const uint8_t *rows, const uint32_t *at, int pairs, int w, uint8_t *out, int look)
{
	if (look)
		return pack_if_opaque(rows, at, pairs, w, out);
	pack_opaque(rows, at, pairs, w, out);
	return 1;
}

/* A strip of four packed rows, which begin with this sample */
PROVE void
resize_packed(const uint8_t *packed, uint32_t size, const Pair *table, int first, int each, int n, int16_t *out, int alpha)
{
	(alpha ? packed_clear_strip : packed_strip)(packed, size, table, first, each, n, out);
}

/* A strip of four rows with 16 bits */
PROVE void
resize_wide(const int16_t *wide, const uint32_t *at, uint32_t size, const Pair *table, int first, int each, int n, int16_t *out, int alpha, int one)
{
	if (alpha)
		wide_clear_strip(wide, at, size, table, first, each, n, out, one);
	else
		wide_strip(wide, at, size, table, first, each, n, out);
}

/* A strip of a new row from groups of four lines */
PROVE void
resize_sum(const int16_t *values, const int16_t *lanes, int groups, uint8_t *line, int alpha)
{
	(alpha ? sum_clear : sum_opaque)(values, lanes, groups, line);
}

/* The same strip from one line of a group, and as a sum where that one has these weights */
PROVE void
resize_copy(const int16_t *values, int lane, uint8_t *line, const int16_t *lanes, uint8_t *sum, int alpha)
{
	(alpha ? copy_clear : copy_opaque)(values, lane, line);
	(alpha ? sum_clear : sum_opaque)(values, lanes, 1, sum);
}

/* Pairs of blocks of n pixels in a row, or in two. Nothing has been added to `new` ones yet. */
PROVE void
resize_blocks(const uint8_t *row, size_t step, int16_t *sums, int n, int pairs, int alpha, int bits, int new)
{
	add_pairs_of_blocks(row, step, sums, n, pairs, alpha, bits, new);
}

/* Put the pixels from `start` to `end` of row y of a new picture into their
 * places, and find what that changes, in addition to what has changed before. */
PROVE void
resize_place(const uint8_t *row, uint8_t *out, int w, int h, int y, int orientation, Rect *changed, int start, int end)
{
	Filter f = { .out_w = w, .below = { start, end }, .out_h = h, .orientation = orientation, .done = y, .update = 1, .changed = *changed };
	place_row(&f, row, out);
	*changed = f.changed;
}

/* The averages of areas for one picture. Send it at once or in groups of count rows.
 * With zero stride a group has just one source row. Compare columns only with kept. */
PROVE int
resize_areas(const uint8_t *pixels, uint8_t *out, int w, int h, int out_w, int out_h, int orientation, int alpha, int count, int same, int kept)
{
	all_free();
	Filter *f = resize_new(w, h, out_w, out_h, orientation, alpha, 0, 0, KERNEL_AREA);
	if (!f || (kept && !resize_repeats(f)))
		return 0;
	if (!count)
		resize_frame(f, pixels, out);
	else
		for (int y = 0; y < h; y += count)
			resize_rows(f, pixels + 4 * w * (same ? y / count : y), same ? 0 : 4 * w, count < h - y ? count : h - y, out);
	/* Nothing may change if another row arrives after the last one. */
	resize_rows(f, pixels, 0, 1, out);
	return 1;
}

/* Finish just the rows that no longer need any samples below this group. */
PROVE int
resize_prefix(const uint8_t *pixels, uint8_t *out, int w, int h, int out_w, int out_h, int count, int same)
{
	all_free();
	Filter *f = resize_new(w, h, out_w, out_h, 1, 1, 0, 0, KERNEL_AREA);
	if (!f || !resize_repeats(f))
		return -1;
	resize_rows(f, pixels, same ? 0 : 4 * w, count, out);
	return f->done;
}

/* Change just one rectangle. The caller has the old output and keeps the bounds of its changes. */
PROVE int
resize_patch(const uint8_t *pixels, uint8_t *out, int w, int h, int out_w, int out_h, Rect *part)
{
	all_free();
	Filter *f = resize_new(w, h, out_w, out_h, 1, 1, 0, 0, KERNEL_AREA);
	if (!f)
		return 0;
	*part = resize_update(f, pixels, *part, out);
	return 1;
}

/* The weights of new sample i, if they are those of the one `period` before it. Returns whether they are. */
PROVE int
resize_repeated(Pair *table, int i, int start, int pairs, int period, int shift, int to)
{
	const Lanczos a = { .to = to, .period = period, .shift = shift };
	return repeat_weights(&a, i, start, table, pairs);
}

#elif defined(CANVAS)
#include "../areas.c"
#include "../lanczos.c"
#include "../marks.c"
/* The proofs look at the marks instead of the rectangle around them. */
#define marked_rect(...) ((Rect) { 0 })
#define IS_SEEN PROVE __attribute__((noinline))
#include "../shrink.c"
#undef marked_rect

PROVE void
shrink_copy(const uint8_t *src, uint8_t *canvas, int w, int x, int y, int columns, int rows, Rect *changed)
{
	*changed = copy_update(src, w, (Rect) { x, y, columns, rows }, canvas);
}

PROVE int
shrink_unmarked(const uint16_t *marks, int w, int rows, int word)
{
	return last_unmarked(marks, w, rows, word);
}

/* Does somebody see the change of 8 × 2 pixels? */
PROVE int
shrink_seen(const vec *now, const vec *old, int step)
{
	const Slack slack = slack_of(step, 4);
	const Limits l = limits_of(&slack);
	const vec bits = wasm_v128_or(wasm_v128_or(wasm_v128_xor(now[0], old[0]), wasm_v128_xor(now[1], old[1])), wasm_v128_or(wasm_v128_xor(now[2], old[2]), wasm_v128_xor(now[3], old[3])));
	return is_seen(&l, now, old, bits, means_of(now), means_of(old));
}

PROVE int
shrink_marks(const uint8_t *canvas, const uint16_t *differs, uint8_t *screen, int w, int h, int x, int y, int columns, int rows, int step, uint16_t *marks)
{
	int clear;
	mark_update(canvas, differs, NULL, w, h, (Rect) { x, y, columns, rows }, step, screen, marks, &clear);
	return clear;
}

/* A part of a row, from two rows with w pixels */
PROVE void
shrink_half(const uint32_t *rows, int w, uint32_t *dst, int x, int end, uint16_t *marks)
{
	halve_canvas_row((const uint8_t *) rows, 0, w, dst, x, end, marks);
}

/* Four pixels from the indices of these colors */
PROVE void
shrink_colors(const uint8_t *indices, uint32_t at, const uint32_t *colors, uint32_t *out)
{
	memcpy(shrink_palette, colors, sizeof(shrink_palette));
	wasm_v128_store(out, pixels_at(indices, at, 1));
}

/* The same from indices of these colors */
PROVE void
shrink_half_indices(const uint8_t *rows, const uint32_t *colors, int w, uint32_t *dst, int x, int end, uint16_t *marks)
{
	memcpy(shrink_palette, colors, sizeof(shrink_palette));
	halve_canvas_row(rows, 1, w, dst, x, end, marks);
}

PROVE void
shrink_add(const uint32_t *row, int weight, int16_t *sums, int n, int first)
{
	add_canvas_row(row, weight, sums, n, first);
}

/* across and down are the sums of the weights of columns and rows. */
PROVE void
shrink_finish(int16_t *sums, Pair *pairs, int each, int across, int down, uint32_t *dst, int x, int end, int out_w, uint16_t *marks)
{
	const Shrink s = { .sums = sums, .columns = pairs, .column_pairs = each, .across = across, .out_w = out_w };
	average_canvas_row(&s, down, dst, x, end, marks);
}

/* The averages of areas for the part of an opaque picture that has changed.
 * With a table of row weights, reduce to one row and leave the sums for inspection. */
PROVE int
shrink_areas(const uint8_t *src, uint8_t *canvas, int w, int h, int out_w, int out_h, Rect *r, const uint16_t *marks, uint16_t *changed, Pair *rows, int16_t *sums)
{
	all_free();
	Shrink *s = shrink_new(w, h, out_w, out_h);
	if (!s)
		return 0;
	if (rows) {
		s->row_pairs = h / 2;
		s->rows = rows;
		s->sums = sums;
	}
	shrink_update(s, src, NULL, *r, marks, canvas);
	for (int i = 0; i < out_h * MARK_WORDS(out_w); i++)
		changed[i] = s->marks[i];
	return 1;
}
#elif defined(MAKE_JPEG)
#include "../jpeg-writer.c"

/* Rows of 16 n pixels to samples: a single one, or two whose colors get half the size */
PROVE int
jpeg_samples(const uint8_t *pixels, int n, uint8_t *y, uint8_t *cb, uint8_t *cr)
{
	return whole_row(pixels, n, y, cb, cr);
}

PROVE int
jpeg_halves(const uint8_t *pixels, int stride, int n, uint8_t *y, int y_stride, uint8_t *cb, uint8_t *cr)
{
	return halved_rows(pixels, stride, n, y, y_stride, cb, cr);
}

/* As lossy_tints(), lossy_other_tint(), lossy_rest() and lossy_brightness() */
PROVE void
jpeg_tints(const vec *four, vec *out)
{
	const Tints t = in_levels(tints_from(four[0], four[1], &SHADES));
	out[0] = t.first;
	out[1] = t.second;
}

PROVE void
jpeg_other_tint(const uint8_t *pixels, const vec *uv, vec *out)
{
	const vec x = wasm_v128_load(pixels);
	*out = other_tint(wasm_v128_and(x, SPLAT16(0xff)), wasm_u16x8_shr(x, 8), *uv, &SHADES);
}

PROVE void
jpeg_rest(const uint8_t *pixels, const vec *uv, vec *out)
{
	const vec x = wasm_v128_load(pixels);
	const Shown shown = shown_with(luminance_of(wasm_v128_and(x, SPLAT16(0xff)), wasm_v128_and(wasm_u32x4_shr(x, 8), SPLAT32(0xff))), *uv, &SHADES);
	out[0] = wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_mul(shown.rest, SPLATF(32.f)));
	out[1] = wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_mul(shown.m, SPLATF(256.f)));
}

PROVE void
jpeg_brightness(const vec *gray, vec *out)
{
	*out = brightness_of(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(*gray), SPLATF(1.f / 256)), &SHADES);
}

PROVE void
jpeg_white(uint8_t *pixels, int n)
{
	put_on_white(pixels, n);
}

/* The strengths of a block, before the division by its steps */
PROVE void
jpeg_strengths(const uint8_t *samples, int stride, int16_t *strengths)
{
	vec x[SIDE];
	strengths_of(x, samples, stride);
	for (int j = 0; j < SIDE; j++)
		wasm_v128_store(strengths + SIDE * j, x[j]);
}

/* The same for eight times what is behind white and black */
PROVE void
jpeg_behind(const int16_t *values, int16_t *strengths)
{
	vec x[SIDE];
	for (int j = 0; j < SIDE; j++)
		x[j] = wasm_v128_load(values + SIDE * j);
	strengths_behind(x);
	for (int j = 0; j < SIDE; j++)
		wasm_v128_store(strengths + SIDE * j, x[j]);
}

/* Waves back to values, in one of both directions */
PROVE void
jpeg_values(const int16_t *waves, int16_t *values)
{
	vec x[SIDE];
	for (int j = 0; j < SIDE; j++)
		x[j] = wasm_v128_load(waves + SIDE * j);
	values_of(x);
	for (int j = 0; j < SIDE; j++)
		wasm_v128_store(values + SIDE * j, x[j]);
}

/* Numbers on the way of square_stays(): the waves of the file, the values in one direction, and what is behind white and black */
PROVE void
jpeg_way(const int16_t *levels, const int16_t *kept, const Division *d, int16_t *way)
{
	vec x[SIDE], k[SIDE], y[SIDE];
	for (int j = 0; j < SIDE; j++) {
		x[j] = wasm_v128_load(levels + SIDE * j);
		k[j] = wasm_v128_load(kept + SIDE * j);
	}
	file_waves(y, x, k, d);
	for (int j = 0; j < SIDE; j++)
		wasm_v128_store(way + SIDE * j, y[j]);
	jpeg_values(way, way + SQUARE);
	waves_behind(y);
	for (int j = 0; j < SIDE; j++)
		wasm_v128_store(way + 2 * SQUARE + SIDE * j, y[j]);
}

/* Does a square stay whose samples went behind white and black? Also writes what jpeg_way() does, and the strengths of what is
 * behind white and black. */
PROVE int
jpeg_stays(const int16_t *levels, const int16_t *kept, const int16_t *strengths, const Division *d, int16_t *way)
{
	vec x[SIDE], k[SIDE], s[SIDE];
	for (int j = 0; j < SIDE; j++) {
		x[j] = wasm_v128_load(levels + SIDE * j);
		k[j] = wasm_v128_load(kept + SIDE * j);
		s[j] = wasm_v128_load(strengths + SIDE * j);
	}
	jpeg_way(levels, kept, d, way);
	jpeg_behind(way + 2 * SQUARE, way + 3 * SQUARE);
	return square_stays(x, k, s, d);
}

/* The levels for these strengths, as jpeg_written and jpeg_pushed have them. Returns whether one is large, or something is lost. */
PROVE int
jpeg_divided(const int16_t *strengths, const Division *d, const int16_t *lost, int8_t *levels, uint64_t *masks, int16_t *mean)
{
	vec x[SIDE], kept[SIDE], most = wasm_i64x2_const_splat(0);
	for (int j = 0; j < SIDE; j++) {
		x[j] = divided(wasm_v128_load(strengths + SIDE * j), d, j, kept);
		most = wasm_i16x8_max(most, wasm_i16x8_abs(j ? x[j] : wasm_i16x8_replace_lane(x[j], 0, 0)));
	}
	wasm_v128_store16_lane(mean, x[0], 0);
	store_levels(levels, masks, masks + 1, x, kept);
	return wasm_v128_any_true(wasm_v128_or(wasm_v128_load(lost), wasm_i16x8_gt(most, SAME16(LARGE - 1))));
}

/* The levels of a block with samples behind white and black. In `numbers` are the strengths of the samples, and then those
 * with what is behind. Then follows what jpeg_divided() makes from them and returns, and whether square_stays() says yes. If
 * push_behind() ends before that, there are zeros. This is about pictures without stronger colors than usual. */
PROVE void
jpeg_pushed(const uint8_t *samples, int stride, const Division *d, int8_t *levels, uint64_t *masks, int16_t *mean, int16_t *numbers)
{
	const Blocks b = { .levels = levels, .masks = { masks, masks + 1 }, .means = mean, .count = 1 };
	int16_t *const pushed = numbers + SQUARE, *const last = numbers + 4 * SQUARE, lost[SIDE];
	vec s[SIDE], x[SIDE], kept[SIDE], most = wasm_i64x2_const_splat(0), more = most;
	memset(pushed, 0, 6 * SQUARE + 6);
	strengths_of(s, samples, stride);
	for (int j = 0; j < SIDE; j++)
		wasm_v128_store(numbers + SIDE * j, s[j]);
	if (masks[0] && values_behind(x, s, samples, stride, d)) {
		for (int j = 0; j < SIDE; j++)
			x[j] = wasm_i16x8_shl(x[j], 3);
		strengths_behind(x);
		for (int j = 0; j < SIDE; j++) {
			const vec sum = wasm_i16x8_add_sat(s[j], x[j]);
			more = wasm_v128_or(more, wasm_v128_xor(sum, wasm_i16x8_add(s[j], x[j])));
			wasm_v128_store(pushed + SIDE * j, sum);
			x[j] = divided(sum, d, j, kept);
		}
		wasm_v128_store(lost, more);
		last[1] = (int16_t) jpeg_divided(pushed, d, lost, (int8_t *) (pushed + SQUARE), (uint64_t *) (pushed + 2 * SQUARE), last);
		if (!last[1])
			last[2] = square_stays(x, kept, s, d) != 0;
	}
	push_behind(&b, 0, samples, NULL, stride, d);
}

/* What eight waves lose beyond their halves */
PROVE void
jpeg_losses(const int16_t *off, const int16_t *wave, const Division *d, int16_t *lost)
{
	wasm_v128_store(lost, losses(wasm_v128_load(off), wasm_v128_load(wave), d, 0));
}

/* The levels of n blocks. In `exact` is what their bytes are made from, and behind that the
 * first quotients, which decide what is left out. */
PROVE uint32_t
jpeg_levels(const uint8_t *samples, int stride, int n, const Division *d, int8_t *levels, uint64_t *masks, int16_t *means, int16_t *exact)
{
	const Blocks b = { .levels = levels, .masks = { masks, masks + n }, .means = means, .count = n };
	for (int i = 0; i < n; i++) {
		vec x[SIDE];
		levels_of(x, samples + SIDE * i, stride, d, NULL);
		for (int j = 0; j < SIDE; j++)
			wasm_v128_store(exact + SQUARE * i + SIDE * j, x[j]);
		strengths_of(x, samples + SIDE * i, stride);
		for (int j = 0; j < SIDE; j++)
			wasm_v128_store(exact + SQUARE * (n + i) + SIDE * j, times(x[j], load_now(d->factor + SIDE * j)));
	}
	return find_levels(&b, 0, n, samples, stride, d);
}

/* The levels of a block for any division, with the strengths which they are made from, and what jpeg_divided() makes from these */
PROVE uint32_t
jpeg_written(const uint8_t *samples, int stride, const Division *d, int8_t *levels, uint64_t *masks, int16_t *mean, int16_t *strengths)
{
	const Blocks b = { .levels = levels, .masks = { masks, masks + 1 }, .means = mean, .count = 1 };
	jpeg_strengths(samples, stride, strengths);
	const int16_t none[SIDE] = { 0 };
	jpeg_divided(strengths, d, none, (int8_t *) (strengths + SQUARE), (uint64_t *) (strengths + 2 * SQUARE), strengths + 3 * SQUARE);
	return find_levels(&b, 0, 1, samples, stride, d);
}

/* The exact levels, where these have more than 7 bits */
PROVE void
jpeg_exact(const uint8_t *samples, int stride, const Division *d, int8_t *levels, int16_t *exact, int16_t *strengths)
{
	const Blocks b = { .levels = levels, .large = exact, .count = 1 };
	jpeg_strengths(samples, stride, strengths);
	keep_large(&b, 0, samples, stride, d);
}

PROVE void
jpeg_large(int8_t *levels, const int16_t *exact, int from)
{
	mark_large(levels, exact, from);
}

/* A bit for each level of these blocks which is at least 4. waves: the levels that aren't 0. A block without any has none of the others. */
PROVE void
jpeg_fourth(int8_t *levels, uint64_t *waves, int count, uint64_t *mask)
{
	const Blocks b = { .levels = levels, .masks = { waves, NULL, mask }, .count = count };
	find_fourth(&b);
}

/* One group at any byte of the chunk, or two different groups.
 * Keep the addresses of the two lists for the symbolic store trace. */
PROVE int
jpeg_groups(const int8_t *levels, const uint8_t *bits, int first, int second, uintptr_t *where)
{
	List l;
	uint8_t *const bytes = (uint8_t *) l.mask;
	l.group[0] = (uint8_t) first;
	bytes[first] = bits[0];
	if (second >= 0) {
		l.group[1] = (uint8_t) second;
		bytes[second] = bits[1];
	}
	list_groups(&l, levels, second < 0 ? 1 : 2);
	where[0] = (uintptr_t) l.level;
	where[1] = (uintptr_t) (l.place + FRONT);
	return l.count;
}

/* Up to 32 entries of a list as tokens. `place` begins with the one in front of them. */
PROVE int
jpeg_first(const uint8_t *place, const uint8_t *level, int count, int low, int front, uint16_t *tokens, uint16_t *odd)
{
	List l;
	l.count = count;
	l.place[FRONT - 1] = place[0];
	for (int i = 0; i < count; i += 16) {
		wasm_v128_store(l.place + FRONT + i, wasm_v128_load(place + 1 + i));
		wasm_v128_store(l.level + i, wasm_v128_load(level + i));
	}
	const int found = first_kinds(&l, low, front);
	for (int i = 0; i < count; i += 8)
		wasm_v128_store(tokens + i, wasm_v128_load((uint16_t *) l.tokens + i));
	for (int i = 0; i < count; i += 16)
		odd[i / 16] = l.odd[i / 8] | l.odd[i / 8 + 1] << 8;
	return found;
}

/* Masks and correction bits of AC refinement groups. Include the
 * padding of the final vector, whose entries are not counted. */
PROVE int
jpeg_own(const int8_t *levels, const uint8_t *place, int n, int low, uint16_t *mine, uint16_t *bits)
{
	List l;
	l.count = n;
	for (int i = 0; i < n; i += 16) {
		wasm_v128_store(l.level + i, wasm_v128_load(levels + i));
		wasm_v128_store(l.place + FRONT + i, wasm_v128_load(place + i));
	}
	const int gaps = list_own(&l, low);
	for (int i = 0; i < n; i += 16) {
		mine[i / 16] = l.is_own[i / 16];
		bits[i / 16] = l.string[i / 16];
	}
	return gaps << 16 | l.own_count;
}

/* Locations of the two series of stores. Each vector has eight
 * slots, of which the next store can overwrite the unused ones. */
PROVE int
jpeg_compact(const int8_t *levels, const uint8_t *place, int n, int low, uintptr_t *where)
{
	List l;
	l.count = n;
	for (int i = 0; i < n; i += 16) {
		wasm_v128_store(l.level + i, wasm_v128_load(levels + i));
		wasm_v128_store(l.place + FRONT + i, wasm_v128_load(place + i));
	}
	list_own(&l, low);
	where[0] = (uintptr_t) (l.own + FRONT);
	where[1] = (uintptr_t) l.last_bits;
	return l.own_count;
}

/* The same for new levels and ends in a scan of last bits */
PROVE int
jpeg_last(const uint16_t *own, const uint16_t *last_bits, int count, uint32_t *tokens, uint8_t *odd)
{
	List l;
	l.own_count = count;
	l.own[FRONT - 1] = own[0];
	for (int i = 0; i < count; i += 8) {
		wasm_v128_store(l.own + FRONT + i, wasm_v128_load(own + 1 + i));
		wasm_v128_store(l.last_bits + i, wasm_v128_load(last_bits + i));
	}
	const int found = last_kinds(&l);
	for (int i = 0; i < count; i += 4)
		wasm_v128_store(tokens + i, wasm_v128_load(l.tokens + i));
	for (int i = 0; i < count; i += 8)
		odd[i / 8] = l.odd[i / 8];
	return found;
}

/* A gray scan can continue at a nonzero block of the current row. */
PROVE int
jpeg_gray_means(int16_t *means, int first, int n, uint16_t *tokens, int *last)
{
	const Writer w = { .blocks = { .means = means }, .tokens = tokens };
	Scan s;
	memcpy(s.before, last, sizeof(s.before));
	const int count = gray_means(&w, &s, first, n);
	memcpy(last, s.before, sizeof(s.before));
	return count;
}

/* The means of n MCUs with 3 or 6 blocks, the first ones of this row */
PROVE int
jpeg_means(int16_t *means, int mcus, int n, int per, uint16_t *tokens, int *last)
{
	const Writer w = { .per = per, .mcus = mcus, .blocks = { .means = means }, .tokens = tokens };
	Scan s;
	memcpy(s.before, last, sizeof(s.before));
	const int count = mean_tokens(&w, &s, 0, n);
	memcpy(last, s.before, sizeof(s.before));
	return count;
}

#elif defined(ANY_COLORS)
#include "../vp8l-any.c"

/* What is left of rows of 16 pixels, which are `step` pixels apart. In front of
 * each one, there are four more pixels in the block. */
PROVE int
lossless_tile(int mode, const uint32_t *block, int stride, int step, int rows, uint32_t *to, int room)
{
	return predict_tile(mode, block, stride, step, rows, to, room);
}

PROVE int
lossless_green(const uint32_t *pixels, int reach, int stride, int w, uint32_t *to, int n)
{
	return less_green_all(pixels, reach, stride, w, to, n);
}

PROVE unsigned
lossless_equal(const uint32_t *pixels, int i, int j, unsigned most)
{
	return equal_pixels(pixels, i, j, most);
}

/* The items of a pixel, 16 bits each */
PROVE void
lossless_items(uint32_t value, uint64_t *items)
{
	*items = spread(value);
}

PROVE uint32_t
lossless_rest(uint32_t x, uint32_t prediction)
{
	return rest_of(x, prediction);
}

/* What the choice for a tile tells about its pixels. all: these bits are set in all pixels so far. */
PROVE void
lossless_surveyed(const uint32_t *block, int stride, int rows, int step, Tile *tile, vec *all)
{
	survey_tile(block, stride, rows, step, tile, all);
}

/* Subtract parts of green and red, with factors from -128 to 127. */
PROVE void
lossless_related(uint32_t *to, int rows, int cols, int distance, int green_red, int green_blue, int red_blue)
{
	relate_tile(to, rows, cols, distance, (Tile) { .green_red = green_red, .green_blue = green_blue, .red_blue = red_blue });
}

#elif defined(MAKE_PNG)
#include "../png-writer.c"

/* Row y with a filter, as the file has it */
PROVE void
png_filtered(const uint8_t *pixels, int w, int h, int y, int kind, int filter, uint8_t *to)
{
	Writer writer = { .from = { .pixels = pixels, .w = w, .h = h }, .stride = 4 * w, .kind = kind, .depth = 8 };
	measure_rows(&writer);
	fill_filtered(&writer, y, filter, to);
}

/* Bit 0: they are opaque. Bit 1: they are gray. */
PROVE int
png_plain(const uint8_t *pixels, int n)
{
	return all_opaque(pixels, n) | all_gray(pixels, n) << 1;
}

PROVE void
png_packed(const uint8_t *indices, int width, int depth, uint8_t *out)
{
	pack_indexes(out, indices, width, depth);
}

#elif defined(CHECKSUMS)
#include "../checksums.c"

PROVE void
crc_folded(uint32_t crc, const uint8_t *data, int vectors, uint8_t *rest)
{
	fold(crc, data, vectors, rest);
}

PROVE uint32_t
crc_bytes(uint32_t crc, const uint8_t *data, int n)
{
	return add_bytes(crc, data, n);
}

PROVE uint32_t
adler_bytes(uint32_t adler, const uint8_t *data, int n)
{
	return adler_of(adler, data, n);
}

#elif defined(DEFLATE)
#include "../deflate.c"

PROVE unsigned
deflate_same(const uint8_t *window, int at, int distance, int n, int most)
{
	return extend_match(window, at, distance, n, most);
}

PROVE unsigned
deflate_before(const uint8_t *p, int distance)
{
	return same_before(p, 0, distance);
}

/* The best match so far has these numbers. Returns the next one there. */
PROVE void
deflate_better(int *best, const uint8_t *window, int at, int distance, int most, const uint8_t *gains, const uint8_t *distances)
{
	const Match m = better_match((Match) { best[0], best[1], best[2] }, window, at, wasm_v128_load(window + at), distance, most, gains, distances);
	best[0] = m.length;
	best[1] = m.distance;
	best[2] = m.gain;
}

PROVE void
deflate_literals(uint8_t *to, const uint8_t *from, int n)
{
	copy_literals(to, from, n);
}

#elif defined(SVG_EFFECTS)
#include "../svg/effects.c"

/* The first direction of a blur. A pixel becomes four sums in units of 1/32. */
PROVE void
svg_across(const uint32_t *from, int count, int how, int radius, const int16_t *weights, uint8_t *to)
{
	Blur b = { .radius = radius };
	memcpy(b.weights, weights, sizeof(b.weights));
	sum_across(to, from, count, how, &b);
}

/* The other one, for rows of such sums which begin at these places */
PROVE void
svg_down(const uint8_t *sums, int count, const int *starts, int how, int radius, const int16_t *weights, uint32_t *to)
{
	const Held h = { .sums = (uint8_t *) sums, .count = count };
	Blur b = { .radius = radius };
	memcpy(b.weights, weights, sizeof(b.weights));
	sum_down(to, &h, starts, how, &b);
}

PROVE void
svg_spread(uint32_t *row, int step, int count, int largest)
{
	spread_row(row, step, count, largest);
}

PROVE void
svg_joined(uint32_t *top, const uint32_t *under, int count, int how)
{
	join_row(top, under, count, how);
}

#elif defined(SVG_PAINT)
#include "../svg/paint.c"

/* All nonnegative binary32 numbers below two, in particular every
 * component divided by its alpha. The wrapper copies the bits to keep
 * the same calling convention for the symbolic and native executions. */
PROVE uint32_t
svg_component(int mode, uint32_t base, uint32_t source)
{
	float below, above;
	memcpy(&below, &base, 4);
	memcpy(&above, &source, 4);
	const float mixed = blend_part(mode, below, above);
	uint32_t bits;
	memcpy(&bits, &mixed, 4);
	return bits;
}

PROVE void
svg_row(uint32_t *to, const uint32_t *from, uint32_t color, uint32_t *cells, int count, int even_odd)
{
	paint_row(to, from, color, cells, count, even_odd);
}

PROVE void
svg_over(uint32_t *to, const uint32_t *from, int count, uint32_t alpha)
{
	add_over(to, from, count, alpha);
}

PROVE void
svg_clipped(uint32_t *to, const uint32_t *shape, int count)
{
	clip_run(to, shape, count);
}

PROVE void
svg_multiplied(uint32_t *pixels, int count)
{
	make_multiplied(pixels, (size_t) count);
}

PROVE void
svg_straight(uint32_t *pixels, int count)
{
	make_straight(pixels, (size_t) count);
}

/* The first cell that isn't zero, or the end of the last one */
PROVE int
svg_change(const uint32_t *cells, int from, int to, int last)
{
	return last ? last_change(cells, from, to) : next_change(cells, from, to);
}

#elif defined(SAMPLES_OF_TIFF)
#include "../tiff-samples.c"

PROVE void
tiff_unpacked(const uint8_t *in, uint8_t *out, int count, int bits, int scale)
{
	unpack(in, out, count, bits, scale);
}

PROVE void
tiff_summed(const uint8_t *in, uint8_t *out, int count, int step)
{
	sum_bytes(in, out, count, step);
}

PROVE void
tiff_summed_words(const uint8_t *in, uint16_t *out, int count, int step, int big)
{
	sum_words(in, out, count, step, big);
}

PROVE void
tiff_narrowed(const uint8_t *in, uint8_t *out, int count, int big)
{
	narrow_words(in, out, count, big);
}

PROVE void
tiff_reals(const uint32_t *in, uint8_t *out, int count)
{
	narrow_reals(in, out, count);
}

PROVE void
tiff_joined(const uint8_t *in, uint32_t *out, int count, int step)
{
	join_reals(in, out, count, step);
}

#elif defined(PIXELS_OF_TIFF)
#include "../tiff-pixels.c"

/* A row of samples which are colors, gray levels, numbers of a palette with up to 16 colors, or inks */
PROVE void
tiff_row(const uint8_t *in, uint8_t *out, int count, int colors, int step, int alpha, int inverted, const uint8_t *few)
{
	TiffPixels p;
	p.step = step;
	p.alpha = alpha ? (colors == 0 ? 3 : 1) : 0;
	p.inverted = inverted;
	if (colors == 0)
		rgb_row(&p, in, out, count);
	else if (colors == 1)
		gray_row(&p, in, out, count);
	else if (colors == 2) {
		memcpy(p.few, few, sizeof(p.few));
		few_colors_row(&p, in, out, count);
	} else
		cmyk_row(in, out, count);
}

#elif defined(LZW_OF_TIFF)
#include "../tiff-lzw.c"

/* The next eight codes with w bits, times four, and then the places of their entries */
PROVE void
tiff_codes(const uint8_t *in, unsigned bit, unsigned w, uint16_t *codes, uint16_t *entries)
{
	uint8_t picks[32];
	uint32_t scales[8];
	align_codes(picks, scales, bit, w);
	const vec v = next_codes(in, wasm_v128_load(picks), wasm_v128_load(picks + 16), wasm_v128_load(scales), wasm_v128_load(scales + 4), w);
	wasm_v128_store(codes, v);
	wasm_v128_store(entries, entries_of(v));
}

#elif defined(READER_OF_TIFF)
#include "../tiff-reader.c"

PROVE void
tiff_planes(uint8_t *out, const uint8_t *a, const uint8_t *b, const uint8_t *c, const uint8_t *d, int w)
{
	join_vectors(out, a, b, c, d, w);
}

#elif defined(BMP)
#include "../bmp.c"

PROVE void
bmp_row(const uint8_t *in, uint32_t *out, int w, int depth, const uint32_t *masks, const uint32_t *table)
{
	Bitmap b;
	b.w = w;
	b.depth = depth;
	if (depth <= 8)
		for (int i = 0; i < 1 << depth; i++)
			b.table[i] = table[i];
	else {
		for (int i = 0; i < 4; i++)
			read_field(masks[i], &b.fields[i]);
		b.bytes = find_bytes(b.fields, depth >> 3, b.order);
	}
	read_row(&b, in, out);
}

#endif
