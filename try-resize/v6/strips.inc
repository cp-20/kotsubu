/* ---- Strips ---- */

/* The new columns are made in strips of 16. For each of them, only source rows (or rows of blocks) that differ
 * from the one above count: four of them at a time become a group. The numbers of
 * four rows for the same channel lie next to each other, so that no product is for nothing and
 * the rows need no shuffling. */
enum { STRIP = 16, CHUNK = 16, MOST_LINES = 16, MOST_ROWS = 27, OLD = 2 * MOST_BLOCK - 1, HOLD = 12, NEVER = 32767, MOST_WIDE = 8 };

typedef struct {
	int first, pairs;          /* source samples: the first one, and the number of pairs */
	int from, end;             /* chunks */
	int where;                 /* blocks: where the last line differed from the one above */
	int head, groups;          /* the first group that is still necessary, and the end */
} Strip;

typedef struct Strips {
	int count, channels, room;     /* of strips; 3 without alpha; groups in each strip */
	int size;                  /* 16-bit numbers in a group */
	int patience;
	int wary;                  /* groups until pixels may be opaque again */
	int held;                  /* source rows in hold, behind the last one that is part of a line */
	Strip *strip;
	int16_t *values;           /* for each strip and group: values of pixel 0, 1, … */
	int16_t *begin;            /* for each strip and group: the four rows from which on these count */
	int16_t (*weights)[2];     /* of the columns */
	uint16_t *place;           /* the byte in packed where the pairs of a new column begin, for its strip */
	uint8_t *hold;
	uint64_t *differ;          /* for each chunk: which rows differ from the one above */
	int16_t *sums;             /* the partial weights of rows */
	int16_t *wide;             /* alpha: four rows. blocks: the last line that became part of a group, up to four new ones, and the next one */
	int16_t *slot[6];          /* these lines of blocks */
	int number[5];             /* which lines they are */
	int pending;               /* complete ones that are not part of a group yet */
	int seen;                  /* complete lines, also those that repeat the one above */
	int where;                 /* where the last source row differed */
	int equal;                 /* so many source rows in a row were the same as the one above */
	uint8_t *packed;
} Strips;

static void
strips_free(Strips *s)
{
	if (!s)
		return;
	free(s->strip);
	free(s->values);
	free(s->begin);
	free(s->weights);
	free(s->place);
	free(s->hold);
	free(s->differ);
	free(s->sums);
	free(s->wide);
	free(s->packed);
	free(s);
}

#define CHUNKS(w) (((w) + CHUNK - 1) / CHUNK)

static void
strips_restart(const Filter *f)
{
	Strips *const s = f->strips;
	s->held = s->wary = 0;
	s->patience = 4;
	s->pending = s->seen = s->equal = s->where = 0;
	for (int i = 0; i < s->count; i++)
		s->strip[i].head = s->strip[i].groups = s->strip[i].where = 0;
	memset(s->differ, 0xff, 8 * CHUNKS(f->w));
}

/* The bytes for a pair of samples in packed */
#define PAIR_BYTES(f) 24

static Strips *
strips_new(const Filter *f)
{
	const int pairs = f->column_pairs, w = f->out_w, n = f->block.w, out = block_out(f->w, n, f->blocks);
	Strips *const s = calloc(1, sizeof(*s));
	s->count = (w + STRIP - 1) / STRIP;
	s->channels = f->alpha ? 4 : 3;
	s->size = STRIP * s->channels * 4;
	/* The groups for a window: each batch can end with an incomplete one. */
	s->room = 4 * (2 * f->row_pairs / 16 + 3) + 4 + 8;
	if (s->room > 64) {
		free(s);
		return NULL;
	}
	s->strip = calloc(s->count, sizeof(*s->strip));
	s->values = malloc(2 * s->size * s->room * s->count);
	s->begin = malloc(2 * 4 * (s->room + 1) * s->count);
	s->weights = malloc(4 * pairs * PADDED(w));
	s->place = malloc(2 * PADDED(w));
	s->hold = malloc((1 + HOLD) * 4 * f->w);
	s->differ = malloc(8 * CHUNKS(f->w));
	s->sums = malloc(2 * (2 * f->row_pairs + 1));
	s->wide = n > 1 ? malloc(6 * BLOCK_ROW(f)) : f->alpha ? malloc(4 * 8 * PADDED(f->w)) : NULL;
	for (int i = 0; n > 1 && i < 6; i++)
		s->slot[i] = s->wide + BLOCK_ROW(f) / 2 * i;
	s->packed = malloc((f->blocks / 2 + 4) * PAIR_BYTES(f));
	for (int i = 0; i < s->count; i++) {
		const int a = STRIP * i, b = between(0, a + STRIP, w);
		const Pair *const first = f->columns + a * pairs, *const last = f->columns + (b - 1) * pairs;
		Strip *const t = s->strip + i;
		t->first = first->offset;
		t->pairs = (last->offset - first->offset) / 2 + pairs;
		t->from = between(0, t->first * n - out, f->w - 1) / CHUNK;
		t->end = (between(1, (t->first + 2 * t->pairs) * n - out, f->w) - 1) / CHUNK + 1;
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

/* ---- Differences ---- */

/* Note for each chunk which of n rows differ from the row above, which is `above` for the first one. */
INLINE int
differ16(const uint8_t *p, const uint8_t *q)
{
	return wasm_v128_any_true(wasm_v128_or(wasm_v128_or(wasm_v128_xor(wasm_v128_load(p + 48), wasm_v128_load(q + 48)), wasm_v128_xor(wasm_v128_load(p + 32), wasm_v128_load(q + 32))),
		wasm_v128_or(wasm_v128_xor(wasm_v128_load(p + 16), wasm_v128_load(q + 16)), wasm_v128_xor(wasm_v128_load(p), wasm_v128_load(q)))));
}

STEP void
compare_rows(const uint8_t *above, const uint8_t *rows, size_t stride, int n, int w, uint64_t *differ)
{
	for (; w >= CHUNK; w -= CHUNK, above += 4 * CHUNK, rows += 4 * CHUNK, differ++) {
		/* If all of the last rows were new, these are too, most of the time. Look at the last one only. */
		if (*differ >> 52 == 0xfff && n > 2 && differ16(rows + (n - 2) * stride, rows + (n - 1) * stride)) {
			*differ = *differ >> n | (uint64_t) -1 << (64 - n);
			continue;
		}
		vec a = wasm_v128_load(above + 48), b = wasm_v128_load(above + 32), c = wasm_v128_load(above + 16), d = wasm_v128_load(above);
		const uint8_t *p = rows;
		uint32_t mask = 0;
		for (int i = n; i; i--, p += stride) {
			const vec a1 = wasm_v128_load(p + 48), b1 = wasm_v128_load(p + 32), c1 = wasm_v128_load(p + 16), d1 = wasm_v128_load(p);
			const vec all = wasm_v128_or(wasm_v128_or(wasm_v128_xor(a, a1), wasm_v128_xor(b, b1)), wasm_v128_or(wasm_v128_xor(c, c1), wasm_v128_xor(d, d1)));
			mask = mask >> 1 | (uint32_t) wasm_v128_any_true(all) << 31;
			a = a1, b = b1, c = c1, d = d1;
		}
		*differ = *differ >> n | (uint64_t) mask << 32;
	}
	if (w > 0) {
		uint32_t mask = 0;
		for (int i = 0; i < n; i++)
			mask = mask >> 1 | (uint32_t) !!memcmp(i ? rows + (i - 1) * stride : above, rows + i * stride, 4 * w) << 31;
		*differ = *differ >> n | (uint64_t) mask << 32;
	}
}

/* ---- Columns ---- */

/* Two pairs of pixels from each of four rows, sorted by channels: the eight bytes for each pair are those of
 * four rows. */
INLINE void
pack_four(vec a, vec b, vec c, vec d, uint8_t *out, vec order)
{
	{
		a = pick(a, order), b = pick(b, order), c = pick(c, order), d = pick(d, order);
		const vec low0 = zip_low16(a, b), low1 = zip_low16(c, d), high0 = zip_high16(a, b), high1 = zip_high16(c, d);
		const vec blue = zip_low32(low0, low1), green = zip_high32(low0, low1), red = zip_low32(high0, high1);
		wasm_v128_store(out + 32, high_halves(green, red));
		wasm_v128_store(out + 16, wasm_i64x2_shuffle(red, blue, 0, 3));
		wasm_v128_store(out, low_halves(blue, green));
	}
}

/* w: pixels that are there from the start of these rows on */
INLINE int
pack_any(const uint8_t *const row[4], int pairs, int w, uint8_t *out, int look)
{
	vec all = wasm_i32x4_const_splat(-1);
	const uint8_t *a = row[0], *b = row[1], *c = row[2], *d = row[3];
	const vec order = KEPT8(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
	const int step = 48;
	int n = 2 * pairs;
	for (; n > 0 && w >= 4; n -= 4, w -= 4, a += 16, b += 16, c += 16, d += 16, out += step)
{
		const vec v0 = wasm_v128_load(a), v1 = wasm_v128_load(b), v2 = wasm_v128_load(c), v3 = wasm_v128_load(d);
		if (look)
			all = wasm_v128_and(all, wasm_v128_and(wasm_v128_and(v0, v1), wasm_v128_and(v2, v3)));
		pack_four(v0, v1, v2, v3, out, order);
	}
	if (n > 0) {
		uint32_t rest[4][4] = { 0 };
		for (int i = 0; look && i < 4 * w; i += 4)
			all = wasm_v128_and(all, wasm_v128_and(wasm_v128_and(wasm_v128_load32_splat(a + i), wasm_v128_load32_splat(b + i)), wasm_v128_and(wasm_v128_load32_splat(c + i), wasm_v128_load32_splat(d + i))));
		memcpy(rest[0], a, 4 * w), memcpy(rest[1], b, 4 * w), memcpy(rest[2], c, 4 * w), memcpy(rest[3], d, 4 * w);
		pack_four(wasm_v128_load(rest[0]), wasm_v128_load(rest[1]), wasm_v128_load(rest[2]), wasm_v128_load(rest[3]), out, order);
	}
	return look && wasm_i32x4_all_true(wasm_u32x4_ge(all, SPLAT32(0xff000000)));
}

STEP void
pack_opaque(const uint8_t *const row[4], int pairs, int w, uint8_t *out)
{
	pack_any(row, pairs, w, out, 0);
}

/* The same, and look if all pixels are opaque. */
STEP int
pack_looking(const uint8_t *const row[4], int pairs, int w, uint8_t *out)
{
	return pack_any(row, pairs, w, out, 1);
}

typedef struct { vec c[4]; } Sums4;
enum { BYTES, OPAQUE_BYTES };

INLINE Sums4
sum_group(const uint8_t *p, const int16_t (*w)[2], int pairs, vec start, int kind, int shift)
{
	vec b = start, g = start, r = start, a = start;
	for (int k = 0; k < pairs; k++, p += 24, w++) {
		const vec weight = wasm_v128_load32_splat(w);
		r = wasm_i32x4_add(r, wasm_i32x4_dot_i16x8(wasm_u16x8_load8x8(p + 16), weight));
		g = wasm_i32x4_add(g, wasm_i32x4_dot_i16x8(wasm_u16x8_load8x8(p + 8), weight));
		b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(wasm_u16x8_load8x8(p), weight));
		/* LLVM would load everything first, and there aren't enough registers for that. */
		IN_ORDER(r); IN_ORDER(g); IN_ORDER(b);
	}
	if (kind == OPAQUE_BYTES) { /* 255 times as much, like colors times alpha */
		const vec half = SPLAT32(1 << 15);
		b = wasm_i32x4_add(wasm_i32x4_sub(wasm_i32x4_shl(b, 8), b), half);
		g = wasm_i32x4_add(wasm_i32x4_sub(wasm_i32x4_shl(g, 8), g), half);
		r = wasm_i32x4_add(wasm_i32x4_sub(wasm_i32x4_shl(r, 8), r), half);
	}
	return (Sums4) { { wasm_i32x4_shr(b, shift), wasm_i32x4_shr(g, shift), wasm_i32x4_shr(r, shift), wasm_i32x4_shr(a, shift) } };
}

INLINE void
group_columns(const uint8_t *packed, const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out, int kind, int one, int alpha)
{
	const int each = 24;
	const int shift = kind == BYTES ? 8 : 16;
	const vec start = wasm_i32x4_splat(kind == OPAQUE_BYTES ? 0 : 1 << (shift - 1));
	/* What the products with an alpha that is the same everywhere add up to */
	const vec alphas = wasm_i32x4_splat((32768 * one + (1 << 15) + alpha * one) >> 16);
	for (int x = 0; x < n; x += 2, w += 2 * pairs, place += 2) {
		const Sums4 a = sum_group(packed + each * place[0], w, pairs, start, kind, shift), b = sum_group(packed + each * place[1], w + pairs, pairs, start, kind, shift);
		wasm_v128_store(out, wasm_i16x8_narrow_i32x4(a.c[0], a.c[1]));
		if (kind == OPAQUE_BYTES) {
			wasm_v128_store(out + 8, wasm_i16x8_narrow_i32x4(a.c[2], alphas));
			wasm_v128_store(out + 16, wasm_i16x8_narrow_i32x4(b.c[0], b.c[1]));
			wasm_v128_store(out + 24, wasm_i16x8_narrow_i32x4(b.c[2], alphas));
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
any_group(const uint8_t *packed, const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out, int kind, int one, int alpha)
{
	switch (pairs) {
#define PAIRS(count) case count: group_columns(packed, place, w, count, n, out, kind, one, alpha); break
	PAIRS(4); PAIRS(5); PAIRS(6); PAIRS(7); PAIRS(8); PAIRS(9); PAIRS(10); PAIRS(11); PAIRS(12); PAIRS(13);
#undef PAIRS
	default: group_columns(packed, place, w, pairs, n, out, kind, one, alpha);
	}
}
STEP void
group_opaque(const uint8_t *packed, const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out) { any_group(packed, place, w, pairs, n, out, BYTES, 0, 0); }
STEP void
group_looked(const uint8_t *packed, const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out, int one) { any_group(packed, place, w, pairs, n, out, OPAQUE_BYTES, one, 65025 - 32768); }
/* The same for rows which have 16 bits for each number and all four channels, two pixels next to each other. Here the
 * products belong to one row, and the sums change places: that is less than moving everything before. */
INLINE void
wide_columns(const int16_t *const row[4], const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out, int channels, vec start, int shift)
{
	const char *const p0 = (const char *) row[0], *const p1 = (const char *) row[1], *const p2 = (const char *) row[2], *const p3 = (const char *) row[3];
	vec before = start;
	for (int x = 0; x < (n + 1 & ~1); x++, w += pairs) {
		const uint32_t at = 16 * place[x];
		const char *const q0 = p0 + at, *const q1 = p1 + at, *const q2 = p2 + at, *const q3 = p3 + at;
		vec a = start, b = start, c = start, d = start;
		for (int k = 0; k < pairs; k++) {
			const vec weight = wasm_v128_load32_splat(w + k);
			a = wasm_i32x4_add(a, wasm_i32x4_dot_i16x8(wasm_v128_load(q0 + 16 * k), weight));
			b = wasm_i32x4_add(b, wasm_i32x4_dot_i16x8(wasm_v128_load(q1 + 16 * k), weight));
			c = wasm_i32x4_add(c, wasm_i32x4_dot_i16x8(wasm_v128_load(q2 + 16 * k), weight));
			d = wasm_i32x4_add(d, wasm_i32x4_dot_i16x8(wasm_v128_load(q3 + 16 * k), weight));
			IN_ORDER(a); IN_ORDER(b); IN_ORDER(c); IN_ORDER(d);
		}
		const vec ab = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(a, shift), wasm_i32x4_shr(b, shift)), cd = wasm_i16x8_narrow_i32x4(wasm_i32x4_shr(c, shift), wasm_i32x4_shr(d, shift));
		const vec even = zip_low16(ab, cd), odd = zip_high16(ab, cd), low = zip_low16(even, odd), high = zip_high16(even, odd);
		if (channels == 4) {
			wasm_v128_store(out, low);
			wasm_v128_store(out + 8, high);
			out += 16;
		}
		else if (x & 1) {
			wasm_v128_store(out, low_halves(before, low));
			wasm_v128_store(out + 8, wasm_i64x2_shuffle(low, high, 1, 2));
			out += 16;
		}
		else {
			wasm_v128_store(out, low);
			before = high;
			out += 8;
		}
	}
}
#define WIDE_GROUP(name, channels, start, shift) STEP void \
name(const int16_t *const row[4], const uint16_t *place, const int16_t (*w)[2], int pairs, int n, int16_t *out, int one) \
{ \
	(void) one; \
	const vec first = wasm_i32x4_splat(start); \
	switch (pairs) { \
	case 7: wide_columns(row, place, w, 7, n, out, channels, first, shift); break; \
	case 8: wide_columns(row, place, w, 8, n, out, channels, first, shift); break; \
	case 9: wide_columns(row, place, w, 9, n, out, channels, first, shift); break; \
	case 10: wide_columns(row, place, w, 10, n, out, channels, first, shift); break; \
	case 11: wide_columns(row, place, w, 11, n, out, channels, first, shift); break; \
	default: wide_columns(row, place, w, pairs, n, out, channels, first, shift); \
	} \
}
WIDE_GROUP(group_wide, 3, 1 << 14, 15)
WIDE_GROUP(group_clear, 4, 32768 * one + (1 << 15), 16)

/* ---- Rows ---- *//* ---- Rows ---- */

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
STEP void
strip_flat_clear(const int16_t *values, int lane, uint8_t *line)
{
	const Finish k = FINISH(1.f / (255 * 4096));
	const int up = 16 * (3 - lane);
	for (int x = 0; x < STRIP; x += 4, values += 64, line += 16) {
#define VALUE(i) wasm_i64x2_shl(wasm_v128_load(values + 8 * (i)), up)
#define FOUR(i) clear_pixel(wasm_i32x4_shl(wasm_i32x4_shr(wasm_i32x4_shuffle(VALUE(i), VALUE(i + 1), 1, 3, 5, 7), 16), 14), &k)
		const vec a = FOUR(0), b = FOUR(2), c = FOUR(4), d = FOUR(6);
		wasm_v128_store(line, clear_hidden(narrow_pixels(a, b, c, d)));
#undef FOUR
#undef VALUE
	}
}
