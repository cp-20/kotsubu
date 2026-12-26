/* Prototype: one pass follows the bits at several places of a block, and another one puts the bytes together.
 * Kinds of tables: tokens, distances after a length, and the rest of long codewords. An entry has the kind of the next one. */
#ifndef LANES
#define LANES 4
#endif
#ifndef SPACE
#define SPACE 768
#endif
#ifndef MARGIN
#define MARGIN 40
#endif
enum { ROWS = 1024, FAR = 1 << (TOKEN_BITS + 3), REST = 2 << (TOKEN_BITS + 3), KIND = FAR | REST, INDEX = ((1 << TOKEN_BITS) - 1) << 3 };
static uint64_t records[ROWS + 8][LANES];
static uint32_t places[ROWS / 2 + 4][LANES];
static struct { int lane; unsigned row, end; } runs[LANES];
static int run_count, run_now, block_ends;
static unsigned held;           /* the length in front of the next distance */
#ifdef COUNT
enum { TURNS, ROWS_DONE, WALKED, MET, MISSED, TABLES, REFUSED, RECORDS, HARD };
static uint32_t counts[16];
__attribute__((used, export_name("counts_of"))) uint32_t *counts_of(void) { return counts; }
#define ADD(what, n) (counts[what] += (n))
double emscripten_get_now(void);
static double times[8], clock_;
__attribute__((used, export_name("times_of"))) double *times_of(void) { return times; }
#define CLOCK() (clock_ = emscripten_get_now())
#define UNTIL(i) do { const double n_ = emscripten_get_now(); times[i] += n_ - clock_; clock_ = n_; } while (0)
#else
#define ADD(what, n) ((void) 0)
#define CLOCK() ((void) 0)
#define UNTIL(i) ((void) 0)
#endif

static unsigned turned(unsigned code, int n) { unsigned v = 0; while (n--) v = v << 1 | (code & 1), code >>= 1; return v; }

/* The other tables. Returns 0 if a code is too unusual. */
STEP int
more_tables(void)
{
	if (distance_end[TOKEN_BITS] != distance_end[MAX_BITS]) return 0;
	uint64_t *const far = tokens + (FAR >> 3), *const rest = tokens + (REST >> 3);
	unsigned code = 0;
	far[0] = FAR | WORDS;
	for (int bits = 1; bits <= TOKEN_BITS; bits++) {
		copy_behind(far, sizeof(*far) << (bits - 1));
		for (int i = distance_end[bits - 1]; i < distance_end[bits]; i++) {
			const uint32_t entry = distances[distance_symbol[i] & (DISTANCES - 1)];
			far[code & ((1 << bits) - 1)] = entry & STOP ? FAR | WORDS : token(0, bits, entry >> 28, entry >> 13 & 0x7fff, 0);
			code = next_code(code, 1u << bits);
		}
	}
	/* Codewords in order, by numbers */
	int most = MAX_BITS;
	while (most > TOKEN_BITS && litlen_end[most - 1] == litlen_end[MAX_BITS]) most--;
	if (most <= TOKEN_BITS) return 1;
	const int drop = most - TOKEN_BITS;
	unsigned number = 0;
	for (int bits = 1; bits <= TOKEN_BITS; bits++) number = (number + litlen_end[bits] - litlen_end[bits - 1]) << 1;
	/* The first longer codeword has to start with that many ones. */
	if (number >> 1 >> (TOKEN_BITS - drop) != (1u << drop) - 1) return 0;
	const uint64_t link = RARE | WORDS | LONG | REST | drop;
	for (unsigned c = number >> 1; c < 1 << TOKEN_BITS; c++) {
		uint64_t *const t = &tokens[turned(c, TOKEN_BITS)];
		*t = (*t & ~(uint64_t) (KIND | 63)) | link;
	}
	for (int bits = TOKEN_BITS + 1; bits <= most; bits++, number <<= 1)
		for (int i = litlen_end[bits - 1]; i < litlen_end[bits]; i++, number++) {
			const unsigned s = litlen_symbol[i], n = bits - drop;
			const uint32_t entry = s < LITERALS ? 0 : lengths[s - LITERALS];
			const uint64_t e = s < LITERALS ? token(WORDS, n, 0, s, 1) : entry & STOP ? REST | WORDS : token(WORDS | FAR, n, entry & 31, entry >> 18, 0);
			for (unsigned at = turned(number, bits) >> drop; at < 1 << TOKEN_BITS; at += 1u << n) rest[at] = e;
		}
	return 1;
}

typedef struct { uint64_t bits, entry; uint32_t p; } Place;
#define COUNT_OF(at) ((uint32_t) *(const uint64_t *) ((const uint8_t *) tokens + (at)) & 63)
#define LOAD_BITS(k, l) (l.bits = load64(input + (l.p >> 3)) << 3 >> (l.p & 7), place[k] = l.p)
#define FOLLOW(k, l, row) do { \
	const uint32_t at_ = ((uint32_t) l.bits & INDEX) | ((uint32_t) l.entry & KIND); \
	l.entry = *(const uint64_t *) ((const uint8_t *) tokens + at_); \
	record[(row) * LANES + k] = at_ | l.bits << 32; \
	l.bits >>= l.entry & 63; \
	l.p += (uint32_t) l.entry & 63; \
} while (0)
#if LANES == 4
#define ALL(F, ...) F(0, a, ##__VA_ARGS__); F(1, b, ##__VA_ARGS__); F(2, c, ##__VA_ARGS__); F(3, d, ##__VA_ARGS__)
#define GOING (GOES(a, 0) || GOES(b, 1) || GOES(c, 2) || GOES(d, 3))
#elif LANES == 3
#define ALL(F, ...) F(0, a, ##__VA_ARGS__); F(1, b, ##__VA_ARGS__); F(2, c, ##__VA_ARGS__)
#define GOING (GOES(a, 0) || GOES(b, 1) || GOES(c, 2))
#elif LANES == 2
#define ALL(F, ...) F(0, a, ##__VA_ARGS__); F(1, b, ##__VA_ARGS__)
#define GOING (GOES(a, 0) || GOES(b, 1))
#else
#define ALL(F, ...) F(0, a, ##__VA_ARGS__)
#define GOING GOES(a, 0)
#endif
#define GOES(l, k) (l.p < 8 * ((k + 1) * SPACE + MARGIN) && l.entry & 63)

/* Returns the number of rows. */
STEP unsigned
follow(const uint8_t *input, unsigned used)
{
	uint64_t *record = records[0];
	uint32_t *place = places[0];
	Place a = { .p = used, .entry = 1 };
#if LANES > 1
	Place b = { .p = 8 * SPACE, .entry = 1 };
#endif
#if LANES > 2
	Place c = { .p = 16 * SPACE, .entry = 1 };
#endif
#if LANES > 3
	Place d = { .p = 24 * SPACE, .entry = 1 };
#endif
	do {
		ALL(LOAD_BITS); place += LANES;
		ALL(FOLLOW, 0); ALL(FOLLOW, 1);
		ALL(LOAD_BITS); place += LANES;
		ALL(FOLLOW, 2); ALL(FOLLOW, 3);
		record += 4 * LANES;
	} while (a.entry & 63 && record < records[ROWS] && GOING);
#define LAST(k, l) (place[k] = l.p, record[k] = l.entry & KIND)
	ALL(LAST);
	return (record - records[0]) / LANES;
}

#define AT(row, k) ((uint32_t) records[row][k])
/* Find where the lanes meet, and what each one gives. Returns the bits up to the end. */
STEP unsigned
join(unsigned rows)
{
	unsigned from = 0;
	run_count = run_now = block_ends = 0;
	for (int k = 0; ; k++) {
		if (k + 1 < LANES) {
			/* The last known place in front of the next lane */
			unsigned i = from / 2, high = rows / 2;
			const unsigned next = 8 * SPACE * (k + 1);
			while (high - i > 1) {
				const unsigned middle = (i + high) / 2;
				if (places[middle][k] <= next) i = middle; else high = middle;
			}
			unsigned p = places[i][k], q = next, j = 0;
			i *= 2;
			if (i < from) i = from, p += COUNT_OF(AT(from - 1, k));
			while (i < rows && j < rows && (p != q || (AT(i, k) | AT(j, k + 1)) & KIND)) {
				ADD(WALKED, 1);
				const unsigned x = p <= q ? COUNT_OF(AT(i, k)) : 0, y = q <= p ? COUNT_OF(AT(j, k + 1)) : 0;
				if (!(x | y)) { i = rows; break; }
				i += p <= q;
				j += q <= p;
				p += x;
				q += y;
			}
			if (i < rows && j < rows) {
				ADD(MET, 1);
				runs[run_count].lane = k;
				runs[run_count].row = from;
				runs[run_count++].end = i;
				from = j;
				continue;
			}
			ADD(MISSED, 1);
		}
		unsigned end = rows;
		while (end > from && AT(end, k) & KIND) end--;
		runs[run_count].lane = k;
		runs[run_count].row = from;
		runs[run_count++].end = end;
		block_ends = !COUNT_OF(AT(rows - 1, k));
		return places[end / 2][k] + (end & 1 ? COUNT_OF(AT(end - 1, k)) : 0);
	}
}

/* Returns the next record. */
STEP const uint64_t *
put(const uint64_t *r, const uint64_t *end, uint8_t **place, const uint8_t *stop)
{
	uint8_t *out = *place;
	uint32_t length = held;
	for (; r < end && out < stop; r += LANES) {
		const uint32_t at = *r, raw = *r >> 32;
		const uint8_t *const t = (const uint8_t *) tokens + at;
		const uint32_t e = *(const uint32_t *) t, value = *(const uint16_t *) (t + 6);
		const uint32_t whole = value + (raw >> (*(const uint32_t *) (t + 4) & 31) & e >> 16);
		const uint8_t *const from = e & WORDS ? t + 6 : out - whole;
		wasm_v128_store(out, wasm_v128_load(from));
		if (__builtin_expect((length > 16) | (length > whole), 0)) {
			ADD(HARD, 1);
			copy(out - whole, whole, length);
		}
		out += (e >> 8 & 31) + length;
		length = whole & (int32_t) (e << (31 - TOKEN_BITS - 3)) >> 31;
	}
	held = length;
	*place = out;
	return r;
}

static int
chase(ZlibReader *z, const uint8_t *part, size_t limit, uint8_t *buffer, size_t *done, size_t stop)
{
	const int mine = chase_for.of == z && chase_for.ready;
	if (!mine || run_now == run_count) {
		if ((mine && (block_ends || !chase_for.works)) || z->place == ZLIB_START_KEPT || limit < z->at + LANES * SPACE + 4096 || *done < reach)
			return -1;
		CLOCK();
		if (!mine) {
			chase_for.of = z;
			chase_for.ready = 1;
			run_now = run_count = block_ends = 0;
			held = 0;
			ADD(TABLES, 1);
			chase_for.works = more_tables();
			if (!chase_for.works) { ADD(REFUSED, 1); return -1; }
			UNTIL(0);
		}
		const unsigned rows = follow(INPUT(z, part) + z->at, z->used);
		UNTIL(1);
		const unsigned bits = join(rows);
		UNTIL(2);
		ADD(TURNS, 1); ADD(ROWS_DONE, rows);
		if (bits == z->used)
			return -1;
		z->at += bits >> 3;
		z->used = bits & 7;
	}
	CLOCK();
	uint8_t *out = buffer + *done;
	while (run_now < run_count && out < buffer + stop) {
		const int k = runs[run_now].lane;
		const uint64_t *const end = &records[runs[run_now].end][k];
		const uint64_t *const r = put(&records[runs[run_now].row][k], end, &out, buffer + stop);
		ADD(RECORDS, (r - &records[runs[run_now].row][k]) / LANES);
		runs[run_now].row = (r - records[0]) / LANES;
		if (r >= end) run_now++;
	}
	*done = out - buffer;
	UNTIL(3);
	return 1;
}
