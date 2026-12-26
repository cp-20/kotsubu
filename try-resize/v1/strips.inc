/* ---- Strips ---- */

/* The new columns are made in strips of 16. For each of them, only source rows that differ
 * from the row above count: four of them at a time become a group. The numbers of
 * four rows for the same channel lie next to each other, so that no product is for nothing and
 * the rows need no shuffling. */
enum { STRIP = 16, TOGETHER = 16, CHANNEL = 4096 + 128, SPAN_PAIRS = 256, NEVER = 32767 };

typedef struct {
	int first, pairs;          /* source samples: the first one, and the number of pairs */
	int head, groups;          /* the first group that is still necessary, and the end */
} Strip;

typedef struct Strips {
	int count, channels, room;     /* of strips; 3 without alpha; groups in each strip */
	int size;                  /* 16-bit numbers in a group */
	Strip *strip;
	int16_t *kept;             /* for each strip and group: values of pixel 0, 1, … */
	int16_t *begin;            /* for each strip and group: the four rows from which on these count */
	int16_t (*weights)[2];     /* of the columns */
	uint16_t *place;           /* the first pair of a new column in its strip */
	uint8_t *last;             /* the last source row (or row of blocks) before this batch */
	int16_t *sums;             /* the partial weights of rows */
	uint8_t packed[4 * 2 * CHANNEL] __attribute__((aligned(16)));
} Strips;

static void
strips_free(Strips *s)
{
	if (!s)
		return;
	free(s->strip);
	free(s->kept);
	free(s->begin);
	free(s->weights);
	free(s->place);
	free(s->last);
	free(s->sums);
	free(s);
}

static void
strips_restart(Strips *s)
{
	for (int i = 0; i < s->count; i++)
		s->strip[i].head = s->strip[i].groups = 0;
}

static Strips *
strips_new(const Filter *f)
{
	const int pairs = f->column_pairs, w = f->out_w;
	if (f->block.w > 1)
		return NULL;
	Strips *const s = calloc(1, sizeof(*s));
	s->count = (w + STRIP - 1) / STRIP;
	s->channels = f->alpha ? 4 : 3;
	s->size = STRIP * s->channels * 4;
	/* The groups for a window: each batch can end with an incomplete one. */
	s->room = 4 * (2 * f->row_pairs / 16 + 3) + 4;
	if (s->room > 64) {
		free(s);
		return NULL;
	}
	s->strip = calloc(s->count, sizeof(*s->strip));
	s->kept = malloc(2 * s->size * s->room * s->count);
	s->begin = malloc(2 * 4 * (s->room + 1) * s->count);
	s->weights = malloc(4 * pairs * PADDED(w));
	s->place = malloc(2 * PADDED(w));
	s->last = malloc(BLOCK_ROW(f) + 16);
	s->sums = malloc(2 * (2 * f->row_pairs + 1));
	for (int i = 0; i < s->count; i++) {
		const int a = STRIP * i, b = between(0, a + STRIP, w);
		const Pair *const first = f->columns + a * pairs, *const last = f->columns + (b - 1) * pairs;
		s->strip[i].first = first->offset;
		s->strip[i].pairs = (last->offset - first->offset) / 2 + pairs;
		if (s->strip[i].pairs > SPAN_PAIRS) {
			strips_free(s);
			return NULL;
		}
		for (int x = a; x < b; x++) {
			s->place[x] = (f->columns[x * pairs].offset - first->offset) / 2;
			for (int k = 0; k < pairs; k++)
				memcpy(s->weights[x * pairs + k], f->columns[x * pairs + k].weight, 4);
		}
	}
	for (int x = w; x < PADDED(w); x++) {
		s->place[x] = s->place[w - 1];
		memcpy(s->weights[x * pairs], s->weights[(w - 1) * pairs], 4 * pairs);
	}
	return s;
}

/* Two pairs of pixels from each of four rows, sorted by channels: the eight bytes for each pair are those of
 * four rows. Without alpha they stay bytes. */
INLINE void
pack_four(vec a, vec b, vec c, vec d, uint8_t *out, int alpha, vec order)
{
	if (!alpha) {
		a = pick(a, order), b = pick(b, order), c = pick(c, order), d = pick(d, order);
		const vec low0 = zip_low16(a, b), low1 = zip_low16(c, d), high0 = zip_high16(a, b), high1 = zip_high16(c, d);
		wasm_v128_store(out + 2 * CHANNEL, zip_low32(high0, high1));
		wasm_v128_store(out + CHANNEL, zip_high32(low0, low1));
		wasm_v128_store(out, zip_low32(low0, low1));
	}
	else {
		const vec flip = SPLAT16(-32768), opaque = SPLAT32(0xff000000), alphas = KEPT8(12, -1, 13, -1, 14, -1, 15, -1, 12, -1, 13, -1, 14, -1, 15, -1);
		const vec v[4] = { a, b, c, d };
		vec wide[2][4];
		for (int i = 0; i < 4; i++) {
			const vec all = pick(v[i], order), full = pick(wasm_v128_or(v[i], opaque), order);
			const vec by = pick(all, alphas);
			wide[0][i] = wasm_v128_xor(wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(full), by), flip); /* b0 b1 b2 b3 g0 g1 g2 g3 */
			wide[1][i] = wasm_v128_xor(wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(full), by), flip);
		}
		for (int i = 0; i < 2; i++) {
			const vec low0 = zip_low32(wide[i][0], wide[i][1]), low1 = zip_low32(wide[i][2], wide[i][3]);
			const vec high0 = zip_high32(wide[i][0], wide[i][1]), high1 = zip_high32(wide[i][2], wide[i][3]);
			uint8_t *const to = out + 2 * i * 2 * CHANNEL;
			wasm_v128_store(to, low_halves(low0, low1));
			wasm_v128_store(to + 16, high_halves(low0, low1));
			wasm_v128_store(to + 2 * CHANNEL, low_halves(high0, high1));
			wasm_v128_store(to + 2 * CHANNEL + 16, high_halves(high0, high1));
		}
	}
}

/* w: pixels that are there from the start of these rows on */
INLINE void
pack_any(const uint8_t *const row[4], int pairs, int w, uint8_t *out, int alpha)
{
	const uint8_t *a = row[0], *b = row[1], *c = row[2], *d = row[3];
	const vec order = KEPT8(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
	const int step = alpha ? 32 : 16;
	int n = 2 * pairs;
	for (; n > 0 && w >= 4; n -= 4, w -= 4, a += 16, b += 16, c += 16, d += 16, out += step)
		pack_four(wasm_v128_load(a), wasm_v128_load(b), wasm_v128_load(c), wasm_v128_load(d), out, alpha, order);
	if (n > 0) {
		uint32_t rest[4][4] = { 0 };
		memcpy(rest[0], a, 4 * w), memcpy(rest[1], b, 4 * w), memcpy(rest[2], c, 4 * w), memcpy(rest[3], d, 4 * w);
		pack_four(wasm_v128_load(rest[0]), wasm_v128_load(rest[1]), wasm_v128_load(rest[2]), wasm_v128_load(rest[3]), out, alpha, order);
	}
}

STEP void
pack_opaque(const uint8_t *const row[4], int pairs, int w, uint8_t *out)
{
	pack_any(row, pairs, w, out, 0);
}

STEP void
pack_clear(const uint8_t *const row[4], int pairs, int w, uint8_t *out)
{
	pack_any(row, pairs, w, out, 1);
}

typedef struct { vec c[4]; } Sums4;

INLINE Sums4
sum_group(const uint8_t *p, const int16_t (*w)[2], int pairs, vec start, int alpha)
{
	vec b = start, g = start, r = start, a = start;
	if (!alpha)
		for (int k = 0; k < pairs; k++, p += 8, w++) {
			const vec weight = wasm_v128_load32_splat(w);
			r = wasm_i32x4_add(r, wasm_i32x4_dot_i16x8(wasm_u16x8_load8x8(p + 2 * CHANNEL), weight));
			g = wasm_i32x4_add(g, wasm_i32x4_dot_i16x8(wasm_u16x8_load8x8(p + CHANNEL), weight));
			b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(wasm_u16x8_load8x8(p), weight));
		}
	else
		for (int k = 0; k < pairs; k++, p += 16, w++) {
			const vec weight = wasm_v128_load32_splat(w);
			a = wasm_i32x4_add(a, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 6 * CHANNEL), weight));
			r = wasm_i32x4_add(r, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 4 * CHANNEL), weight));
			g = wasm_i32x4_add(g, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 2 * CHANNEL), weight));
			b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(wasm_v128_load(p), weight));
		}
	const int shift = alpha ? 16 : 8;
	return (Sums4) { { wasm_i32x4_shr(b, shift), wasm_i32x4_shr(g, shift), wasm_i32x4_shr(r, shift), wasm_i32x4_shr(a, shift) } };
}

INLINE void
group_columns(const uint8_t *packed, const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out, int alpha)
{
	const vec start = wasm_i32x4_splat(alpha ? (32768 << 14) + (1 << 15) : 1 << 7);
	const int step = alpha ? 16 : 8;
	for (int x = 0; x < n; x += 2, w += 2 * pairs, place += 2) {
		const Sums4 a = sum_group(packed + step * place[0], w, pairs, start, alpha), b = sum_group(packed + step * place[1], w + pairs, pairs, start, alpha);
		wasm_v128_store(out, wasm_i16x8_narrow_i32x4(a.c[0], a.c[1]));
		if (alpha) {
			wasm_v128_store(out + 8, wasm_i16x8_narrow_i32x4(a.c[2], a.c[3]));
			wasm_v128_store(out + 16, wasm_i16x8_narrow_i32x4(b.c[0], b.c[1]));
			wasm_v128_store(out + 24, wasm_i16x8_narrow_i32x4(b.c[2], b.c[3]));
			out += 32;
		}
		else {
			wasm_v128_store(out + 8, wasm_i16x8_narrow_i32x4(a.c[2], b.c[0]));
			wasm_v128_store(out + 16, wasm_i16x8_narrow_i32x4(b.c[1], b.c[2]));
			out += 24;
		}
	}
}

INLINE void
any_group(const uint8_t *packed, const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out, int alpha)
{
	switch (pairs) {
#define PAIRS(count) case count: group_columns(packed, place, w, count, n, out, alpha); break
	PAIRS(4); PAIRS(5); PAIRS(6); PAIRS(7); PAIRS(8); PAIRS(9); PAIRS(10); PAIRS(11); PAIRS(12); PAIRS(13);
#undef PAIRS
	default: group_columns(packed, place, w, pairs, n, out, alpha);
	}
}
STEP void
group_opaque(const uint8_t *packed, const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out) { any_group(packed, place, w, pairs, n, out, 0); }
STEP void
group_clear(const uint8_t *packed, const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out) { any_group(packed, place, w, pairs, n, out, 1); }

/* A strip of a new row from groups. */
INLINE vec
join_halves(vec a, vec b)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

STEP void
strip_opaque(const int16_t *values, const int16_t *weights, int groups, uint8_t *line)
{
	const vec start = wasm_i32x4_const(1 << 19, 0, 1 << 19, 0), order = KEPT8(0, 1, 2, -1, 3, 4, 5, -1, 6, 7, 8, -1, 9, 10, 11, -1), opaque = SPLAT32(0xff000000);
	for (int x = 0; x < STRIP; x += 4, values += 48, line += 16) {
		vec a = start, b = start, c = start, d = start, e = start, f = start;
		const int16_t *p = values, *w = weights;
		for (int g = groups; g; g--, p += 48 * 4, w += 8) {
			const vec by = wasm_v128_load(w);
			f = wasm_i32x4_add(f, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 40), by));
			e = wasm_i32x4_add(e, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 32), by));
			d = wasm_i32x4_add(d, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 24), by));
			c = wasm_i32x4_add(c, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 16), by));
			b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 8), by));
			a = wasm_i32x4_add(a, wasm_i32x4_dot_i16x8(wasm_v128_load(p), by));
		}
		const vec p0 = wasm_i32x4_shr(join_halves(a, b), 20), p1 = wasm_i32x4_shr(join_halves(c, d), 20), p2 = wasm_i32x4_shr(join_halves(e, f), 20);
		wasm_v128_store(line, wasm_v128_or(pick(narrow_pixels(p0, p1, p2, p2), order), opaque));
	}
}

STEP void
strip_clear(const int16_t *values, const int16_t *weights, int groups, uint8_t *line)
{
	const Finish k = FINISH(1.f / (255 * 4096));
	for (int x = 0; x < STRIP; x += 4, values += 64, line += 16) {
		vec s[4];
		for (int i = 0; i < 4; i += 2) {
			vec a = k.zero, b = a, c = a, d = a;
			const int16_t *p = values + 16 * i, *w = weights;
			for (int g = groups; g; g--, p += 64 * 4, w += 8) {
				const vec by = wasm_v128_load(w);
				d = wasm_i32x4_add(d, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 24), by));
				c = wasm_i32x4_add(c, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 16), by));
				b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(wasm_v128_load(p + 8), by));
				a = wasm_i32x4_add(a, wasm_i32x4_dot_i16x8(wasm_v128_load(p), by));
			}
			s[i] = clear_pixel(join_halves(a, b), &k);
			s[i + 1] = clear_pixel(join_halves(c, d), &k);
		}
		wasm_v128_store(line, clear_hidden(narrow_pixels(s[0], s[1], s[2], s[3])));
	}
}

/* All rows are the same as row `lane` of a group. Its weights add up to the whole. */
STEP void
strip_flat(const int16_t *values, int lane, uint8_t *line)
{
	const vec half = SPLAT32(32), order = KEPT8(0, 1, 2, -1, 3, 4, 5, -1, 6, 7, 8, -1, 9, 10, 11, -1), opaque = SPLAT32(0xff000000);
	/* Shift this row to the highest 16 bits of 64. */
	const int up = 16 * (3 - lane);
	for (int x = 0; x < STRIP; x += 4, values += 48, line += 16) {
#define VALUE(i) wasm_i64x2_shl(wasm_v128_load(values + 8 * (i)), up)
#define FOUR(i) wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_shr(wasm_i32x4_shuffle(VALUE(i), VALUE(i + 1), 1, 3, 5, 7), 16), half), 6)
		const vec a = FOUR(0), b = FOUR(2), c = FOUR(4);
		wasm_v128_store(line, wasm_v128_or(pick(narrow_pixels(a, b, c, c), order), opaque));
#undef FOUR
#undef VALUE
	}
}
