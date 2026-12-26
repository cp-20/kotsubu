/* ---- Symbols in two look-ups ---- */

/* The range before some coded bits has 128 possible values. For each of them, a table has: the range after them (4 times
 * what it is above 128), by how many bits the code value grows, and what is added to it then. The first table of a symbol
 * is for the bits up to the sign, the second one for the sign and whether more follows: many symbols share each. */
enum { TABLES = 2048, MODE_TABLES = 1024, MOST_BITS = 11, FIXED = 256 * 256 };
static uint32_t pool[TABLES][128] __attribute__((aligned(512)));
/* For the coefficients, then for the modes, by row and vector: 1, 512 times the number of the first table, and 2^20 times that
 * of the second one. Zero if they aren't known yet. */
static uint32_t places_of[2][256 * 256];
/* The number of a table by the row and a vector with the same probabilities, and by the kind of the end and the probability */
static uint16_t starts[256][256], ends[8][256];
static uint8_t same_vector[256];
static int filled, filled_modes, last_split;

/* Tables of modes stay: their probabilities are always the same, except for one. */
static void
forget_tables(void)
{
	memset(places_of[0], 0, sizeof(places_of[0]));
	memset(places_of[1] + 256 * VEC_FIXED, 0, 1024);
	memset(starts, 0, sizeof(starts));
	memset(ends, 0, sizeof(ends));
	filled = MODE_TABLES;
	if (!filled_modes) {
		/* The first table changes nothing. */
		for (int i = 0; i < 128; i++)
			pool[0][i] = 4 * i;
		filled_modes = 1;
	}
	/* Positions 7 to 13 have the same probabilities, and so do both others in band 6 next to different ones. */
	for (int i = 0; i < 256; i++) {
		const int n = i / 3 % 16;
		same_vector[i] = i < 192 && n > 7 && n < 14 ? i - 3 * (n - 7) : i;
	}
}

/* Fill the table for some bits of a symbol. Returns 0 if they can cost too many bits. */
static __attribute__((noinline)) int
fill_table(uint32_t *out, unsigned row, const uint8_t *vector, int from, int n)
{
	const vec one = SPLAT16(1), zero = wasm_i32x4_splat(0);
	const vec factor_high = KEPT8(0, 8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1), factor_low = KEPT8(0, -128, 64, 64, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16);
	const vec shift_high = KEPT8(0, 3, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0), shift_low = KEPT8(0, 7, 6, 6, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4);
	vec most = zero;
	for (int g = 0; g < 16; g++) {
		vec r = wasm_i16x8_add(wasm_i16x8_splat(128 + 8 * g), wasm_i16x8_const(0, 1, 2, 3, 4, 5, 6, 7)), s = zero, a = zero, b = zero;
		for (int i = from; i < n; i++) {
			const vec chance = wasm_i16x8_splat(vector[rows[row][2 * i] & 15]);
			const vec part = wasm_i16x8_add(wasm_u16x8_shr(wasm_i16x8_mul(wasm_i16x8_sub(r, one), chance), 8), one);
			vec add = zero;
			if (rows[row][2 * i + 1] == SLOT_ONES) {
				add = part;
				r = wasm_i16x8_sub(r, part);
			}
			else
				r = part;
			const vec high = wasm_u16x8_shr(r, 4), low = wasm_v128_andnot(r, wasm_i16x8_gt(high, zero));
			const vec factor = wasm_v128_or(pick(factor_high, high), wasm_v128_and(pick(factor_low, low), SPLAT16(255)));
			s = wasm_i16x8_add(s, wasm_v128_or(pick(shift_high, high), pick(shift_low, low)));
			r = wasm_i16x8_mul(r, factor);
			a = wasm_i32x4_mul(wasm_i32x4_add(a, wasm_u32x4_extend_low_u16x8(add)), wasm_u32x4_extend_low_u16x8(factor));
			b = wasm_i32x4_mul(wasm_i32x4_add(b, wasm_u32x4_extend_high_u16x8(add)), wasm_u32x4_extend_high_u16x8(factor));
		}
		most = wasm_i16x8_max(most, s);
		const vec state = wasm_v128_or(wasm_i16x8_shl(wasm_i16x8_sub(r, SPLAT16(128)), 2), wasm_i16x8_shl(s, 9));
		wasm_v128_store(out + 8 * g, wasm_v128_or(wasm_u32x4_extend_low_u16x8(state), wasm_i32x4_shl(a, 13)));
		wasm_v128_store(out + 8 * g + 4, wasm_v128_or(wasm_u32x4_extend_high_u16x8(state), wasm_i32x4_shl(b, 13)));
	}
	return !wasm_v128_any_true(wasm_i16x8_gt(most, SPLAT16(MOST_BITS)));
}

/* The state of a partition that is being written */
typedef struct {
	const uint32_t *s, *end;     /* symbols that are next to each other */
	uint8_t *data, *out;
	uint64_t low;
	unsigned pending, r, late;   /* r is 4 times what the range is above 128; the last step's shift is still to come */
	uint32_t *places;
	const uint8_t (*vectors)[16];
	Partition *p;
	unsigned bits;               /* only to compare with the old coder */
} Stream;

/* Find or make the tables of a symbol. */
static __attribute__((noinline)) uint32_t
learn(Stream *t, unsigned place)
{
	const unsigned row = place & 255, vector = place >> 8;
	const uint8_t *const chances = t->vectors[vector];
	const int modes = t->places == places_of[1], n = row_bits[row];
	int split = 0;
	while (split < n && rows[row][2 * split] != SLOT_HALF)
		split++;
	if (modes)
		split = n; /* their other slots have the same number */
	int first = 0, second = 0, *const next = modes ? &filled_modes : &filled;
	if (split) {
		uint16_t *const known = modes ? NULL : &starts[split < n ? (row & 31) & ~1 : row][same_vector[vector]];
		first = known ? *known : 0;
		if (!first) {
			if (*next >= (modes ? MODE_TABLES : TABLES) || !fill_table(pool[*next], row, chances, 0, split))
				return t->places[place] = 2; /* never */
			first = (*next)++;
			if (known)
				*known = first;
		}
	}
	if (split < n) {
		/* The sign, and maybe a last bit */
		const int more = split + 1 < n;
		uint16_t *const known = &ends[2 * (more + (more && rows[row][2 * split + 3] == SLOT_ONES)) + (rows[row][2 * split + 1] == SLOT_ONES)][more ? chances[rows[row][2 * split + 2] & 15] : 0];
		second = *known;
		if (!second) {
			if (filled >= TABLES || !fill_table(pool[filled], row, chances, split, n))
				return t->places[place] = 2;
			second = *known = filled++;
		}
	}
	return t->places[place] = 1 | (uint32_t) first << 9 | (uint32_t) second << 20;
}

/* One symbol, bit by bit */
static __attribute__((noinline)) void
code_slowly(Stream *t, uint32_t symbol)
{
	const unsigned place = symbol >> 8 & 0xffff, row = place & 255;
	const uint8_t *const vector = t->vectors[place >> 8];
	const vec reverse = REVERSE64;
	uint64_t low = t->low;
	unsigned pending = t->pending, r = 128 + t->r / 4, late = t->late;
	uint8_t *out = t->out;
	const int n = symbol & 15;
	for (int i = 0; i < n; i++) {
		low <<= late;
		pending += late;
		if (pending > 55)
			SPILL(t->data, out, low, pending, reverse);
		const unsigned part = 1 + ((r - 1) * vector[rows[row][2 * i] & 15] >> 8);
		if (rows[row][2 * i + 1] == SLOT_ONES) {
			low += part;
			r -= part;
		}
		else
			r = part;
		late = __builtin_clz(r) - 24;
		r <<= late;
	}
	SPILL(t->data, out, low, pending, reverse);
	t->low = low;
	t->pending = pending;
	t->r = 4 * (r - 128);
	t->late = late;
	t->out = out;
}

#define PLACE(s, i) ({ uint16_t place_; memcpy(&place_, (const uint8_t *) ((s) + (i)) + 1, 2); place_; })
/* Some bits of a symbol with a table */
#define LOOK(X, offset) do { \
		uint32_t e_; \
		memcpy(&e_, (const uint8_t *) pool + (offset) + r##X, 4); \
		r##X = e_ & 508; \
		const unsigned more_ = e_ >> 9 & 15; \
		low##X = (low##X << more_) + (e_ >> 13); \
		pending##X += more_; \
	} while (0)
#define SYMBOL(X, v) do { \
		LOOK(X, (v) & 0xffe00); \
		LOOK(X, (v) >> 11 & 0x1ffe00); \
	} while (0)
#define LOAD(X, t) \
	const uint32_t *s##X = (t)->s; \
	uint64_t low##X = (t)->low << (t)->late; \
	unsigned pending##X = (t)->pending + (t)->late, r##X = (t)->r; \
	uint8_t *out##X = (t)->out; \
	const uint32_t *const places##X = (t)->places
#define KEEP(X, t) ((t)->s = s##X, (t)->low = low##X, (t)->pending = pending##X, (t)->r = r##X, (t)->out = out##X, (t)->late = 0)
#define AGAIN(X, t) (low##X = (t)->low << (t)->late, pending##X = (t)->pending + (t)->late, r##X = (t)->r, out##X = (t)->out)
#ifdef WATCH
#define WATCHED(k) stat[k]++
#else
#define WATCHED(k) (void) 0
#endif
#ifdef PADDED
#define COUNT_BITS(t, s, n) for (int c_ = 0; c_ < (n); c_++) (t)->bits += (s)[c_] & 15
#else
#define COUNT_BITS(t, s, n) (void) 0
#endif
/* Four symbols */
#define FOUR(X, t) do { \
		WATCHED(0); \
		uint32_t a_ = places##X[PLACE(s##X, 0)], b_ = places##X[PLACE(s##X, 1)], c_ = places##X[PLACE(s##X, 2)], d_ = places##X[PLACE(s##X, 3)]; \
		if (__builtin_expect(!(a_ & b_ & c_ & d_ & 1), 0)) { \
			a_ = a_ ? a_ : learn(t, PLACE(s##X, 0)), b_ = b_ ? b_ : learn(t, PLACE(s##X, 1)); \
			c_ = c_ ? c_ : learn(t, PLACE(s##X, 2)), d_ = d_ ? d_ : learn(t, PLACE(s##X, 3)); \
		} \
		const uint64_t low0_ = low##X; \
		const unsigned pending0_ = pending##X, r0_ = r##X; \
		SYMBOL(X, a_); \
		SYMBOL(X, b_); \
		SYMBOL(X, c_); \
		SYMBOL(X, d_); \
		if (__builtin_expect(pending##X <= 62 && (a_ & b_ & c_ & d_ & 1), 1)) \
			SPILL((t)->data, out##X, low##X, pending##X, reverse); \
		else { \
			WATCHED(1); \
			low##X = low0_, pending##X = pending0_, r##X = r0_; \
			KEEP(X, t); \
			for (int i_ = 0; i_ < 4; i_++) \
				code_slowly(t, s##X[i_]); \
			AGAIN(X, t); \
		} \
		COUNT_BITS(t, s##X, 4); \
		s##X += 4; \
	} while (0)

STEP void
code_one(Stream *a, unsigned groups)
{
	const vec reverse = REVERSE64;
	LOAD(A, a);
	while (groups--)
		FOUR(A, a);
	KEEP(A, a);
}

STEP void
code_two(Stream *a, Stream *b, unsigned groups)
{
	const vec reverse = REVERSE64;
	LOAD(A, a);
	LOAD(B, b);
	while (groups--) {
		FOUR(A, a);
		FOUR(B, b);
	}
	KEEP(A, a);
	KEEP(B, b);
}

/* How many groups of four symbols are next to each other and have room. The last symbol of a partition isn't one of them.
 * Codes those before the next group one by one. Returns 0 at the end of the partition, and -1 if memory runs out. */
static int
groups_of(Stream *t)
{
	Partition *const p = t->p;
	for (;;) {
		Piece *const old = piece_at(p->bytes);
		old->size = t->out - old->data;
		Piece *const b = bytes_of(p);
		if (!b)
			return -1;
		t->data = b->data;
		t->out = b->data + b->size;
		while (t->s == t->end) {
			if (!p->now.symbols) {
				if (!p->left)
					return 0;
				p->now = run_at(p->runs, p->at);
				p->at += p->distance;
				p->left--;
				continue;
			}
			uint32_t n;
			t->s = next_symbols(&p->now, &n);
			t->end = t->s + n;
			skip_symbols(&p->now, n);
		}
		const size_t groups = (t->end - t->s - 1) / 4, room = (b->room - b->size - 16) / 32;
		if (groups)
			return groups < room ? groups : room;
		for (int i = 0; i < 4 && t->s < t->end; i++) {
			COUNT_BITS(t, t->s, 1);
			code_slowly(t, *t->s++);
		}
	}
}

static Stream
stream_of(Partition *p, const Vectors tokens)
{
	Piece *const b = piece_at(p->bytes);
	return (Stream) { .data = b->data, .out = b->data + b->size, .low = p->coder.low, .pending = p->coder.pending, .r = 4 * (p->coder.range + 1 - 128),
		.late = __builtin_ctz(p->coder.scale), .places = places_of[p->modes], .vectors = p->modes ? mode_vecs : tokens, .p = p, .bits = p->held };
}

static void
end_stream(Stream *t)
{
	Partition *const p = t->p;
	Piece *const b = piece_at(p->bytes);
#ifdef PADDED
	p->held = t->bits & 15;
	for (unsigned n = p->open ? 0 : 16 - p->held; n; n--) { /* zeros with the highest probability, as the old coder writes them: at least one */
		const vec reverse = REVERSE64;
		t->low <<= t->late;
		t->pending += t->late;
		SPILL(t->data, t->out, t->low, t->pending, reverse);
		const unsigned part = 1 + ((127 + t->r / 4) * 255 >> 8);
		t->late = __builtin_clz(part) - 24;
		t->r = 4 * ((part << t->late) - 128);
	}
#endif
	b->size = t->out - b->data;
	p->coder = (Coder) { t->low, t->pending, 127 + t->r / 4, 1u << t->late };
	if (!p->open)
		b->size += coder_finish(&p->coder, b->data + b->size);
}

static int
code_with_tables(Partition *list, int count, const Vectors tokens)
{
	Stream t[2];
	int next = 0, have[2] = { 0, 0 };
	for (;;) {
		int groups[2] = { 0, 0 };
		for (int k = 0; k < 2; k++)
			while (have[k] || next < count) {
				if (!have[k]) {
					t[k] = stream_of(&list[next++], tokens);
					have[k] = 1;
				}
				groups[k] = groups_of(&t[k]);
				if (groups[k] < 0)
					return 0;
				if (groups[k])
					break;
				end_stream(&t[k]);
				have[k] = 0;
			}
		if (groups[0] && groups[1])
			code_two(&t[0], &t[1], groups[0] < groups[1] ? groups[0] : groups[1]);
		else if (groups[0])
			code_one(&t[0], groups[0]);
		else if (groups[1])
			code_one(&t[1], groups[1]);
		else
			return 1;
	}
}
