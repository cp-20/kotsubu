/* Read all coefficients of a file, see jpeg-layers.h. jpeg-reader.c includes this, behind jpeg-samples.h.
 *
 * Most files have a single scan. Its levels go to the layers directly, which takes much less time than blocks in the
 * order of the transform. For the others, all scans are read side by side, for some rows of MCUs at a time. */
#include "jpeg-layers.h"

enum { BLOCKS_MEMORY = 1 << 20 };

const uint8_t jpeg_places[SQUARE] = {
	0, 8, 1, 2, 9, 16, 24, 17, 10, 3, 4, 11, 18, 25, 32, 40,
	33, 26, 19, 12, 5, 6, 13, 20, 27, 34, 41, 48, 56, 49, 42, 35,
	28, 21, 14, 7, 15, 22, 29, 36, 43, 50, 57, 58, 51, 44, 37, 30,
	23, 31, 38, 45, 52, 59, 60, 53, 46, 39, 47, 54, 61, 62, 55, 63,
};

/* Get room for so many large levels. */
static int
large_room(Layer *l, size_t n)
{
	if (n <= l->large_room)
		return 1;
	const size_t room = 2 * n + 1024;
	Large *const more = realloc(l->large, room * sizeof(Large));
	if (!more)
		return 0;
	l->large = more;
	l->large_room = room;
	return 1;
}

/* Put a large level into the list. Returns 0 if it is too large for a file, or if there is no memory. */
STEP int
note_large(Layer *l, uint32_t block, int k, int value)
{
	if (!large_room(l, l->larges + 1))
		return 0;
	const int size = abs(value), low = LARGE | (size & (LARGE - 1));
	l->levels[(size_t) SQUARE * block + k] = value < 0 ? -low : low;
	l->large[l->larges++] = (Large) { SQUARE * block + k, value };
	return size <= MOST_LEVEL;
}

/* ---- A single scan ---- */

/* The levels of a block behind the first one. Returns 0 if the data is damaged: then other programs may show something
 * else. */
INLINE int
block_levels(const uint8_t *input, Cursor *in, const uint32_t *table, const Codes *codes, Layer *l, uint32_t block)
{
	int8_t *const levels = l->levels + (size_t) SQUARE * block;
	int left = 63;
	uint32_t e;
	/* Three codes from the table also fit behind a first coefficient. */
#define STORE(value) do { \
		const int value_ = value; \
		if (__builtin_expect((unsigned) (value_ + LARGE - 1) > 2 * LARGE - 2, 0)) { \
			if (!note_large(l, block, 63 - left, value_)) \
				return 0; \
		} else \
			levels[63 - left] = value_; \
	} while (0)
#define TAKE_ONE() \
		e = look32(table, AC_BITS, in); \
		drop(in, e); \
		left += STEP_OF(e); \
		if (left <= 0) \
			goto end; \
		STORE(VALUE_OF(e))
	for (;;) {
		TAKE_ONE();
		TAKE_ONE();
		TAKE_ONE();
		goto more;
	end:
		if (!(e & 63)) {
			/* The code isn't in the table. */
			left -= STEP_OF(e);
			refill_next(input, in);
			if (!(e = slow_code(codes, in->bits, 0)))
				return 0;
			drop(in, e);
			left += STEP_OF(e);
		}
		if (left > 0) {
			STORE(VALUE_OF(e));
			goto more;
		}
		if (!left)
			STORE(VALUE_OF(e));
		return !left || STEP_OF(e) == STEP_END;
	more:
		refill_next(input, in);
	}
#undef TAKE_ONE
#undef STORE
}

/* The same as first_coefficient(), but this one returns 0 if there is no such code. */
INLINE int
block_mean(const uint8_t *input, Cursor *in, const Blocks *b, const Codes *codes, uint32_t *sums)
{
	refill_next(input, in);
	uint32_t e = look16(b->dc, DC_BITS, in);
	int change = 0;
	if (__builtin_expect(!e, 0)) {
		if (!(e = slow_dc(codes, in->bits)))
			return 0;
		change = difference(e, in->bits);
		drop(in, e);
		refill_next(input, in);
		e = 0;
	}
	sums[b->component] += change + difference(e, in->bits);
	drop(in, e);
	return 1;
}

/* Where the blocks of a part of an MCU go */
typedef struct {
	Layer *layer;
	uint32_t block;                /* the one in the first MCU of the row */
	int x, step, across;           /* its column, and that of the next one. Those from `across` on aren't kept. */
} Target;

/* The next MCUs of a row. spare: a layer with one block, for those behind the picture. Returns 0 if the data is damaged. */
STEP int
level_row(Scan *s, int stop, const Target *target, Layer *spare)
{
	const uint8_t *const input = s->bits.bytes, *const floor = input + s->bits.floor;
	const int parts = s->parts;
	uint32_t sums[4];
	memcpy(sums, s->last_dc, sizeof(sums));
	Cursor in = cursor_of(&s->bits);
	int x = s->x, fine = 1;
	Blocks blocks[MOST_PARTS];
	for (int k = 0; k < parts; k++)
		blocks[k] = (Blocks) { .dc = table_of[s->part[k].slot].dc, .ac = table_of[s->part[k].slot].ac, .component = s->part[k].component };
	const vec zero = wasm_i32x4_const_splat(0);
	for (; x < stop && in.at >= floor && fine; x++)
		for (int k = 0; k < parts; k++) {
			const Target *const t = &target[k];
			const int column = t->x + x * t->step, kept = column < t->across;
			Layer *const l = kept ? t->layer : spare;
			const uint32_t block = kept ? t->block + column : 0;
			int8_t *const levels = l->levels + (size_t) SQUARE * block;
			spare->larges = 0;
			for (int i = 0; i < 4; i++)
				wasm_v128_store(levels + 16 * i, zero);
			fine &= block_mean(input, &in, &blocks[k], &s->codes[s->part[k].dc], sums);
			fine &= block_levels(input, &in, blocks[k].ac, &s->codes[s->part[k].ac], l, block);
			const int mean = (int) sums[blocks[k].component];
			fine &= mean >= -MOST_MEAN - 1 && mean <= MOST_MEAN;
			l->means[block] = mean;
			l->found[block] = at_least(levels, 1);
		}
	keep_cursor(&s->bits, &in);
	memcpy(s->last_dc, sums, sizeof(sums));
	s->x = x;
	return fine;
}

/* An MCU can have several rows of blocks. Bring the large levels from `from` on, which belong to n rows, into the order of
 * the rows. In each of them, they are in order already. */
static int
sort_large(Layer *l, size_t from, uint32_t first_row, int n)
{
	const size_t count = l->larges - from;
	if (n < 2 || !count)
		return 1;
	if (!large_room(l, l->larges + count))
		return 0;
	Large *const to = l->large + from, *const copy = l->large + l->larges;
	memcpy(copy, to, count * sizeof(Large));
	size_t done = 0;
	for (int y = 0; y < n; y++) {
		const uint32_t start = (first_row + y) * l->across * SQUARE, size = l->across * SQUARE;
		for (size_t i = 0; i < count; i++)
			if (copy[i].at - start < size)
				to[done++] = copy[i];
	}
	return 1;
}

static int
read_only_scan(JpegReader *r, const Image *img, Layer *layers)
{
	Scan *const s = r->scan;
	Bits *const b = &s->bits;
	int8_t levels[SQUARE + 16];
	int16_t mean;
	uint64_t found;
	Large large[SQUARE];
	Layer spare = { .levels = levels, .means = &mean, .found = &found, .large = large, .large_room = SQUARE };
	Target target[MOST_PARTS];
	s->codes = r->codes;
	b->bytes = r->input;
	build_tables(s, 0);
	for (s->y = 0; s->y < s->down; s->y++) {
		for (int k = 0; k < s->parts; k++) {
			const Part *const p = &s->part[k];
			Layer *const l = &layers[p->component];
			const int y = s->y * r->component[p->component].v + p->y;
			target[k] = (Target) { l, (uint32_t) y * l->across, p->x, p->step, y < l->down ? l->across : 0 };
		}
		size_t large_before[MOST_LAYERS];
		for (int i = 0; i < r->components; i++)
			large_before[i] = layers[i].larges;
		s->x = 0;
		while (s->x < s->across) {
			if (s->interval && !s->left) {
				if (at_marker(s, img) || (img->src[s->pos] & 0xf8) != 0xd0)
					return 422;
				s->pos++;
				bits_start(b);
				s->left = s->interval;
				memset(s->last_dc, 0, sizeof(s->last_dc));
			}
			const int x = s->x, rest = s->across - x, stop = x + (s->interval && s->left < rest ? s->left : rest);
			if (!level_row(s, stop, target, &spare))
				return 422;
			s->left -= s->interval ? s->x - x : 0;
			if (s->x < stop) {
				if (b->over)
					return 422;
				bits_fetch(b, img->src, &s->pos, img->len);
				if (b->at < b->floor)
					return 422;
			}
		}
		for (int i = 0; i < r->components; i++)
			if (!sort_large(&layers[i], large_before[i], (uint32_t) s->y * r->component[i].v, r->component[i].v))
				return 413;
	}
	const int status = scan_ends(s, img);
	if (s->pos > img->len || s->pos < r->pos)
		return 422;
	r->pos = s->pos;
	r->behind_scan = 1;
	return status;
}

/* ---- Several scans ---- */

/* Take levels with exchanged rows and columns into the order of the file. */
INLINE void
in_order(const int16_t *in, int8_t *out)
{
	const vec a = wasm_i8x16_narrow_i16x8(wasm_v128_load(in), wasm_v128_load(in + 8)), b = wasm_i8x16_narrow_i16x8(wasm_v128_load(in + 16), wasm_v128_load(in + 24));
	const vec c = wasm_i8x16_narrow_i16x8(wasm_v128_load(in + 32), wasm_v128_load(in + 40)), d = wasm_i8x16_narrow_i16x8(wasm_v128_load(in + 48), wasm_v128_load(in + 56));
#define TAKE(from, ...) wasm_i8x16_relaxed_swizzle(from, wasm_i8x16_const(__VA_ARGS__))
	const vec one = wasm_v128_or(wasm_v128_or(TAKE(a, 0, 8, 1, 2, 9, -1, -1, -1, 10, 3, 4, 11, -1, -1, -1, -1),
		TAKE(b, -1, -1, -1, -1, -1, 0, 8, 1, -1, -1, -1, -1, 2, 9, -1, -1)), TAKE(c, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 8));
	const vec two = wasm_v128_or(wasm_v128_or(TAKE(a, -1, -1, -1, 12, 5, 6, 13, -1, -1, -1, -1, -1, -1, -1, -1, -1),
		TAKE(b, -1, 10, 3, -1, -1, -1, -1, 4, 11, -1, -1, -1, -1, -1, -1, -1)), wasm_v128_or(TAKE(c, 1, -1, -1, -1, -1, -1, -1, -1, -1, 2, 9, -1, -1, -1, 10, 3),
		TAKE(d, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 8, 1, -1, -1)));
	const vec three = wasm_v128_or(wasm_v128_or(TAKE(a, -1, -1, 14, 7, 15, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1),
		TAKE(b, 12, 5, -1, -1, -1, 6, 13, -1, -1, -1, -1, -1, -1, -1, -1, 14)), wasm_v128_or(TAKE(c, -1, -1, -1, -1, -1, -1, -1, 4, 11, -1, -1, -1, -1, 12, 5, -1),
		TAKE(d, -1, -1, -1, -1, -1, -1, -1, -1, -1, 2, 9, 10, 3, -1, -1, -1)));
	const vec four = wasm_v128_or(wasm_v128_or(TAKE(b, 7, 15, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1),
		TAKE(c, -1, -1, 6, 13, -1, -1, -1, -1, 14, 7, 15, -1, -1, -1, -1, -1)), TAKE(d, -1, -1, -1, -1, 4, 11, 12, 5, -1, -1, -1, 6, 13, 14, 7, 15));
#undef TAKE
	wasm_v128_store(out, one);
	wasm_v128_store(out + 16, two);
	wasm_v128_store(out + 32, three);
	wasm_v128_store(out + 48, four);
}

/* A row of blocks */
STEP int
rows_to_layer(Layer *l, const int16_t *in, uint32_t block, int n)
{
	int fine = 1;
	for (int x = 0; x < n && fine; x++, in += SQUARE) {
		int8_t *const levels = l->levels + (size_t) SQUARE * (block + x);
		in_order(in, levels);
		l->means[block + x] = in[0];
		fine = in[0] >= -MOST_MEAN - 1 && in[0] <= MOST_MEAN;
		/* The first level is the mean. */
		const uint64_t found = l->found[block + x] = at_least(levels, 1) & ~1ull;
		for (uint64_t large = found ? at_least(levels, LARGE) & ~1ull : 0; large; large &= large - 1) {
			const int k = __builtin_ctzll(large);
			fine &= note_large(l, block + x, k, in[jpeg_places[k]]);
		}
	}
	return fine;
}

/* Read rows of MCUs up to this one. Those in front of r->base are gone. */
static int
blocks_until(JpegReader *r, const Image *img, int row)
{
	while (row >= r->filled) {
		r->base = r->filled;
		const int stop = r->band < r->down - r->base ? r->base + r->band : r->down;
		if (stop == r->down)
			clear_last(r);
		const int status = read_band(r, img, stop);
		if (status)
			return status;
		r->filled = stop;
	}
	return 0;
}

static int
blocks_to_layers(JpegReader *r, const Image *img, Layer *layers)
{
	r->base = 0;
	r->filled = reads_bands(r) ? 0 : r->down;
	for (int row = 0; row < r->down; row++) {
		const int status = blocks_until(r, img, row);
		if (status)
			return status;
		for (int i = 0; i < r->components; i++) {
			const Component *const c = &r->component[i];
			for (int y = row * c->v; y < (row + 1) * c->v && y < c->down; y++) {
				const uint8_t *const blocks = r->coefficients + row_at(r->room, c->begin, c->row_bytes, (size_t) y - (size_t) r->base * c->v);
				if (!rows_to_layer(&layers[i], (const int16_t *) blocks, (uint32_t) y * c->across, c->across))
					return 422;
			}
		}
	}
	return 0;
}

/* ---- All together ---- */

static int
allocate_layers(const JpegReader *r, Layer *layers)
{
	size_t all = 0;
	for (int i = 0; i < r->components; i++)
		all += (size_t) r->component[i].across * r->component[i].down;
	if (all > MOST_LAYERS_BYTES / (SQUARE + 10))
		return 413;
	for (int i = 0; i < r->components; i++) {
		Layer *const l = &layers[i];
		l->across = r->component[i].across;
		l->down = r->component[i].down;
		const size_t n = (size_t) l->across * l->down;
		l->means = malloc(2 * n);
		l->found = malloc(8 * n);
		l->levels = aligned_alloc(16, SQUARE * n);
		l->so_far = malloc(4 * ((size_t) l->down + 1));
		if (!l->means || !l->found || !l->levels || !l->so_far)
			return 413;
	}
	return 0;
}

/* Memory for the coefficients of several scans */
static int
allocate_blocks(JpegReader *r, const Image *img)
{
	Planned scan[MOST_SCANS];
	r->most_kept = look_ahead(r, scan, img->src, r->pos, img->len);
	r->buffered = r->exact = 1;
	if (r->memory > BLOCKS_MEMORY)
		r->memory = BLOCKS_MEMORY;
	if (r->most_kept > MOST_SCANS || choose_band(r) || allocate_rows(r) || (reads_bands(r) && start_kept(r)))
		return 413;
	if (!reads_bands(r))
		clear_last(r);
	return 0;
}

/* Everything up to the data of the first scan, which has its header here */
static int
first_blocks(JpegReader *r, const Image *img, Layer *layers)
{
	const int n = segment_size(r, img);
	if (n < 1)
		return 422;
	const uint8_t *const p = img->src + r->pos + 4;
	int status = scan_kind(r, r->scan, p, n);
	if (status)
		return status;
	if (!r->h || r->lossless || r->arithmetic || r->depth != 8)
		return 415;
	if (r->w > MOST_SAMPLES || r->h > MOST_SAMPLES)
		return 413;
	if (!FACTORS(r) || r->components == 2)
		return 415;
	r->out_w = r->w;
	r->out_h = r->h;
	r->across = divide_up(r->w, 8 * r->most_h);
	r->down = divide_up(r->h, 8 * r->most_v);
	r->lines = 8 * r->most_v;
	const Image any = { .width = 1, .height = 1 };
	for (int i = 0; i < r->components; i++) {
		Component *const c = &r->component[i];
		choose_size(r, i, &any, 8, 0);
		/* Nobody needs the samples, so there are no more of them than allocate_rows() has to have. */
		c->scale = 3;
		c->size = c->room = 8;
		c->row_bytes = ROW_BYTES(c->stride, 3) + (r->progressive ? c->stride * sizeof(uint64_t) : 0);
	}
	if ((status = allocate_layers(r, layers)))
		return status;
	const int alone = !r->progressive && p[0] == r->components && !r->deep;
	if (!alone && (status = allocate_blocks(r, img)))
		return status;
	if (!r->progressive)
		add_typical_codes(r->codes);
	if ((status = start_scan(r, p, n)))
		return status;
	pass_header(r, n);
	return 0;
}

STEP void
count_levels(Layer *l)
{
	uint32_t n = 0;
	const uint64_t *found = l->found;
	for (int y = 0; y < l->down; y++) {
		l->so_far[y] = n;
		for (int x = 0; x < l->across; x++)
			n += __builtin_popcountll(*found++);
	}
	l->so_far[l->down] = n;
}

int
jpeg_layers_read(JpegReader *r, const uint8_t *file, size_t size, Layer *layers)
{
	const Image img = { .src = (uint8_t *) file, .len = size };
	int status = 0;
	while (!status)
		status = read_segment(r, &img);
	if (status != SCAN_STARTS)
		return status > 0 ? status : 422;
	if ((status = first_blocks(r, &img, layers)))
		return status;
	/* pass_header() leaves out what a smaller picture doesn't need. This needs all. */
	r->skipping = 0;
	status = r->buffered ? read_one_of_scans(r, &img) : read_only_scan(r, &img, layers);
	while (!status)
		if ((status = read_segment(r, &img)) == SCAN_STARTS && !(status = next_scan(r, &img))) {
			r->skipping = 0;
			status = read_one_of_scans(r, &img);
		}
	if (status != PICTURE_ENDS)
		return status > 0 ? status : 422;
	/* Decoders guess what a file leaves out, so it has to stay as it is. */
	for (int i = 0; i < r->components; i++)
		for (int k = 0; k < 64; k++)
			if (r->component[i].precision[k])
				return 415;
	status = r->buffered ? blocks_to_layers(r, &img, layers) : 0;
	for (int i = 0; i < r->components; i++)
		count_levels(&layers[i]);
	return status;
}

void
jpeg_layers_free(Layer *layers)
{
	for (int i = 0; i < MOST_LAYERS; i++) {
		free(layers[i].means);
		free(layers[i].found);
		free(layers[i].levels);
		free(layers[i].large);
		free(layers[i].so_far);
	}
}
