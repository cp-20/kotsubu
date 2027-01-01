/* Read all coefficients of a file, see jpeg-layers.h. jpeg-reader.c includes this, behind jpeg-samples.h.
 *
 * Most files have a single scan. Its levels go to the layers directly, which takes much less time than blocks in the
 * order of the transform. For the others, all scans are read side by side, for some rows of MCUs at a time. */
#include "jpeg-layers.h"

enum { BLOCKS_MEMORY = 1 << 20, USUAL_CHUNK = 128 << 10 };

/* The other way round */
static const uint8_t numbers_in_file[SQUARE] = {
	0, 2, 3, 9, 10, 20, 21, 35, 1, 4, 8, 11, 19, 22, 34, 36, 5, 7, 12, 18, 23, 33, 37, 48, 6, 13, 17, 24, 32, 38, 47, 49,
	14, 16, 25, 31, 39, 46, 50, 57, 15, 26, 30, 40, 45, 51, 56, 58, 27, 29, 41, 44, 52, 55, 59, 62, 28, 42, 43, 53, 54, 60, 61, 63,
};

/* Get room for the levels of these rows of blocks, whatever they are. */
static int16_t *
rows_begin(Layer *l, int rows)
{
	const size_t most = (size_t) rows * l->across * (SQUARE - 1);
	if (l->room < most) {
		const size_t room = most > USUAL_CHUNK ? most : USUAL_CHUNK;
		Chunk *const chunk = malloc(sizeof(Chunk) + room * sizeof(int16_t));
		if (!chunk)
			return NULL;
		chunk->next = l->chunk;
		l->chunk = chunk;
		l->free = chunk->levels;
		l->room = room;
	}
	return l->free;
}

/* The row y has n levels, which are somewhere behind the last ones. */
static void
row_ends(Layer *l, int y, const int16_t *from, size_t n)
{
	if (from != l->free)
		memmove(l->free, from, n * sizeof(int16_t));
	l->row[y] = l->free;
	l->so_far[y + 1] = l->so_far[y] + n;
	l->free += n;
	l->room -= n;
}

/* A level that isn't 0 */
INLINE void
note_level(Block *b, int k, int level)
{
	const int size = abs(level);
	for (int i = 0; i < MASKS; i++)
		b->at_least[i] |= (uint64_t) (size >> i != 0) << k;
}

/* ---- A single scan ---- */

/* The levels of a block behind the first one, as a list without zeros. Returns its end, or NULL if the data is damaged:
 * then other programs may show something else. */
INLINE int16_t *
block_levels(const uint8_t *input, Cursor *in, const uint32_t *table, const Codes *codes, Block *block, int16_t *to)
{
	Block b = { 0 };
	int left = 63;
	uint32_t e;
	/* 16 zeros at once also have a last level. That isn't in the list, and in no mask. */
#define STORE(level) do { \
		const int level_ = level; \
		*to = level_; \
		to += level_ != 0; \
		note_level(&b, 63 - left, level_); \
	} while (0)
#define TAKE_ONE() \
		e = look32(table, AC_BITS, in); \
		drop(in, e); \
		left += STEP_OF(e); \
		if (left <= 0) \
			goto end; \
		STORE(VALUE_OF(e))
	for (;;) LOOP(lessens(left)) {
		/* Three codes from the table also fit behind a first coefficient. */
		TAKE_ONE();
		TAKE_ONE();
		TAKE_ONE();
		goto more;
	end:
		if (!(e & 63)) {
			/* The code isn't in the table. Only such ones can be for a level that is too large. */
			left -= STEP_OF(e);
			refill_next(input, in);
			e = slow_code(codes, in->bits, 0);
			if (!e || abs(VALUE_OF(e)) > MOST_LEVEL)
				return NULL;
			drop(in, e);
			left += STEP_OF(e);
		}
		if (left >= 0)
			STORE(VALUE_OF(e));
		if (left <= 0) {
			*block = b;
			return !left || STEP_OF(e) == STEP_END ? to : NULL;
		}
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
	uint32_t first;                /* the first block of the row */
	int x, step, across;           /* the column of the first one, and how far the next one is. Those from `across` on aren't kept. */
	int row;                       /* the first part for the same row of blocks. It has their levels, */
	int16_t *levels, *end;         /* which begin and end here */
} Target;

/* The next MCUs of a row. Returns 0 if the data is damaged. */
STEP int
level_row(Scan *s, int stop, Target *target)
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
	int16_t behind[SQUARE];
	Block none;
	for (; x < stop && in.at >= floor && fine; x++) LOOP(lessens(stop - x))
		for (int k = 0; k < parts; k++) {
			const Target *const t = &target[k];
			int16_t **const list = &target[t->row].end;
			const int column = t->x + x * t->step, kept = column < t->across;
			fine &= block_mean(input, &in, &blocks[k], &s->codes[s->part[k].dc], sums);
			int16_t *const end = block_levels(input, &in, blocks[k].ac, &s->codes[s->part[k].ac], kept ? &t->layer->blocks[t->first + column] : &none, kept ? *list : behind);
			if (__builtin_expect(!end, 0))
				return 0;
			if (__builtin_expect(!kept, 0))
				continue;
			*list = end;
			const int mean = (int) sums[blocks[k].component];
			fine &= mean >= -MOST_MEAN - 1 && mean <= MOST_MEAN;
			t->layer->means[t->first + column] = mean;
		}
	keep_cursor(&s->bits, &in);
	memcpy(s->last_dc, sums, sizeof(sums));
	s->x = x;
	return fine;
}

/* A row of MCUs */
static int
read_level_row(Scan *s, const Image *img, Target *target)
{
	Bits *const b = &s->bits;
	while (s->x < s->across) LOOP() {
		if (s->interval && !s->left) {
			if (at_marker(s, img) || (img->src[s->pos] & 0xf8) != 0xd0)
				return 422;
			s->pos++;
			bits_start(b);
			s->left = s->interval;
			memset(s->last_dc, 0, sizeof(s->last_dc));
		}
		const int x = s->x, rest = s->across - x, stop = x + (s->interval && s->left < rest ? s->left : rest);
		if (!level_row(s, stop, target))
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
	return 0;
}

static int
read_only_scan(JpegReader *r, const Image *img, Layer *layers)
{
	Scan *const s = r->scan;
	Target target[MOST_PARTS];
	s->codes = r->codes;
	s->bits.bytes = r->input;
	build_tables(s, 0);
	for (s->y = 0; s->y < s->down; s->y++) LOOP(lessens(s->down - s->y)) {
		int16_t *start = NULL;
		for (int k = 0; k < s->parts; k++) {
			const Part *const p = &s->part[k];
			Layer *const l = &layers[p->component];
			const int v = r->component[p->component].v, y = s->y * v + p->y;
			if (!p->x && !p->y && !(start = rows_begin(l, v)))
				return 413;
			int16_t *const levels = start + (size_t) p->y * l->across * (SQUARE - 1);
			target[k] = (Target) { l, (uint32_t) y * l->across, p->x, p->step, y < l->down ? l->across : 0, k - p->x, levels, levels };
		}
		s->x = 0;
		const int status = read_level_row(s, img, target);
		if (status)
			return status;
		for (int k = 0; k < s->parts; k++)
			if (target[k].row == k && target[k].across)
				row_ends(target[k].layer, target[k].first / target[k].across, target[k].levels, target[k].end - target[k].levels);
	}
	const int status = scan_ends(s, img);
	if (s->pos > img->len || s->pos < r->pos)
		return 422;
	r->pos = s->pos;
	r->behind_scan = 1;
	return status;
}

/* ---- Several scans ---- */

/* A row of blocks */
STEP int
row_to_layer(Layer *l, const int16_t *in, int y)
{
	int16_t *const start = rows_begin(l, 1), *to = start;
	const uint32_t first = (uint32_t) y * l->across;
	int most = 0, fine = 1;
	if (!to)
		return 413;
	for (int x = 0; x < l->across; x++, in += SQUARE) LOOP(lessens(l->across - x)) {
		Block b = { 0 };
		/* Eight at a time, because most of them are 0 */
		uint64_t found = 0;
		for (int i = 0; i < SQUARE; i += 16) {
			const vec pair = wasm_i8x16_narrow_i16x8(wasm_v128_load(in + i), wasm_v128_load(in + i + 8));
			found |= (uint64_t) (uint16_t) ~wasm_i8x16_bitmask(wasm_i8x16_eq(pair, wasm_i8x16_const_splat(0))) << i;
		}
		uint64_t numbers = 0;
		for (found &= ~1ull; found; found &= found - 1) LOOP(lessens(__builtin_popcountll(found)))
			numbers |= 1ull << numbers_in_file[__builtin_ctzll(found)];
		for (; numbers; numbers &= numbers - 1) LOOP(lessens(__builtin_popcountll(numbers))) {
			const int k = __builtin_ctzll(numbers), level = in[jpeg_places[k]];
			most |= abs(level);
			note_level(&b, k, level);
			*to++ = level;
		}
		l->blocks[first + x] = b;
		l->means[first + x] = in[0];
		fine &= in[0] >= -MOST_MEAN - 1 && in[0] <= MOST_MEAN;
	}
	row_ends(l, y, start, to - start);
	return fine && most <= MOST_LEVEL ? 0 : 422;
}

/* Read rows of MCUs up to this one. Those in front of r->base are gone. */
static int
blocks_until(JpegReader *r, const Image *img, int row)
{
	while (row >= r->filled) LOOP(lessens(r->down - r->filled)) {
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
	for (int row = 0; row < r->down; row++) LOOP(lessens(r->down - row)) {
		const int status = blocks_until(r, img, row);
		if (status)
			return status;
		for (int i = 0; i < r->components; i++) {
			const Component *const c = &r->component[i];
			for (int y = row * c->v; y < (row + 1) * c->v && y < c->down; y++) LOOP(lessens(c->down - y)) {
				const uint8_t *const blocks = r->coefficients + row_at(r->room, c->begin, c->row_bytes, (size_t) y - (size_t) r->base * c->v);
				const int wrong = row_to_layer(&layers[i], (const int16_t *) blocks, y);
				if (wrong)
					return wrong;
			}
		}
	}
	return 0;
}

/* ---- All together ---- */

/* Memory for each byte of a file, also for what repacking does with its levels, and all that there is. A file that needs more would
 * only fail after a tenth of a second. */
enum { MEMORY_PER_BYTE = 6, MEMORY = 62000000 };

static int
allocate_layers(const JpegReader *r, size_t size, Layer *layers, uint32_t most)
{
	size_t all = 0;
	for (int i = 0; i < r->components; i++)
		all += (size_t) r->component[i].across * r->component[i].down;
	if (all > most)
		return 409;
	if (all > MOST_LAYERS_BLOCKS || size > MEMORY / MEMORY_PER_BYTE || all * (sizeof(Block) + sizeof(int16_t)) > MEMORY - size * MEMORY_PER_BYTE)
		return 413;
	for (int i = 0; i < r->components; i++) {
		Layer *const l = &layers[i];
		l->across = r->component[i].across;
		l->down = r->component[i].down;
		const size_t n = (size_t) l->across * l->down;
		l->means = malloc(2 * n);
		l->blocks = malloc(n * sizeof(Block));
		l->row = malloc(l->down * sizeof(*l->row));
		l->so_far = calloc((size_t) l->down + 1, sizeof(*l->so_far));
		if (!l->means || !l->blocks || !l->row || !l->so_far)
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
first_blocks(JpegReader *r, const Image *img, Layer *layers, uint32_t most)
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
	r->first_row_of = 0;
	r->rows_of = r->down;
	r->cut_w = r->w;
	r->cut_h = r->h;
	const Image any = { .width = 1, .height = 1 };
	for (int i = 0; i < r->components; i++) {
		Component *const c = &r->component[i];
		choose_size(r, i, &any, 8, 0);
		/* Nobody needs the samples, so there are no more of them than allocate_rows() has to have. */
		c->scale = 3;
		c->size = c->room = 8;
		c->row_bytes = ROW_BYTES(c->stride, 3) + (r->progressive ? c->stride * sizeof(uint64_t) : 0);
	}
	if ((status = allocate_layers(r, img->len, layers, most)))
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

int
jpeg_layers_read(JpegReader *r, const uint8_t *file, size_t size, Layer *layers, uint32_t most)
{
	const Image img = { .src = (uint8_t *) file, .len = size };
	int status = 0;
	while (!status) LOOP()
		status = read_segment(r, &img);
	if (status != SCAN_STARTS)
		return status > 0 ? status : 422;
	if ((status = first_blocks(r, &img, layers, most)))
		return status;
	/* pass_header() leaves out what a smaller picture doesn't need. This needs all. */
	r->skipping = 0;
	status = r->buffered ? read_one_of_scans(r, &img) : read_only_scan(r, &img, layers);
	while (!status) LOOP()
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
	return r->buffered ? blocks_to_layers(r, &img, layers) : 0;
}

void
jpeg_layers_free(Layer *layers)
{
	for (int i = 0; i < MOST_LAYERS; i++) {
		free(layers[i].means);
		free(layers[i].blocks);
		free(layers[i].row);
		free(layers[i].so_far);
		for (Chunk *c = layers[i].chunk, *next; c; c = next) LOOP() {
			next = c->next;
			free(c);
		}
	}
}
