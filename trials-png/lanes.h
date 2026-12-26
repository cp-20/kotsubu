/* Prototype: read a block at several places at once.
 *
 * An entry is added to the state of a lane: bits 0-5 how many bits to drop, from bit 6 how far the output
 * goes, from bit 22 how far the records go. Above are the next table (36), where the extra bits of a length start
 * (38), a mask for them (43), and up to two literals (48). The state has garbage there. */
#ifndef LANES
#define LANES 4
#endif
#ifndef INDEX
#define INDEX 11
#endif
#ifndef SPACE
#define SPACE 1536         /* bytes between two lanes */
#endif
enum { AT_OUT = 6, AT_RECORD = 22, AT_KIND = 36, AT_EXTRA = 38, AT_MASK = 43, AT_LITERALS = 48, ENTRIES = 1 << INDEX, MARKS = 64 };
enum { LITLEN, DISTANCE, LITLEN_REST, DISTANCE_REST };
#ifdef COUNT
enum { TURNS, FIRST, LOOPS, FOLLOW, MET, STUCK, RECORDS, MISSED, TABLES, PUTS, BITS_TAKEN };
static uint32_t counts[16];
__attribute__((used, export_name("counts_of"))) uint32_t *counts_of(void) { return counts; }
#define ADD(what, n) (counts[what] += (n))
double emscripten_get_now(void);
static double times[8], clock_;
__attribute__((used, export_name("times_of"))) double *times_of(void) { return times; }
#define CLOCK() (clock_ = emscripten_get_now())
#define UNTIL(i) do { const double n_ = emscripten_get_now(); times[i] += n_ - clock_; clock_ = n_; } while (0)
#else
#define CLOCK() ((void) 0)
#define UNTIL(i) ((void) 0)
#define ADD(what, n) ((void) 0)
#endif
#define E64(x) ((uint64_t) (x))
static uint64_t lane_table[4 * ENTRIES];
static uint32_t lane_distance[2 * ENTRIES];         /* for the records: base, mask, shift */
static uint8_t lane_out[LANES][65536 + 64];
static uint8_t lane_records[LANES][16384 + 64];
typedef struct { uint64_t bits, state, entry; const uint8_t *in; } Lane;
/* What the lanes have found: parts of lanes that follow each other */
static struct { int lane; unsigned record, end, out, stop; } lane_parts[LANES];
static int parts, part_now;
static int lanes_end;                                /* the block ends behind them */
static int lane_ones[2];
static unsigned reversed(unsigned code, int n) { unsigned v = 0; while (n--) v = v << 1 | (code & 1), code >>= 1; return v; }

STEP int
fill_table(uint64_t *t, uint64_t *rest, uint32_t *d, const uint8_t *sizes, int n, int distance)
{
	/* Codewords in order. Those with more than INDEX bits all begin with the same ones. */
	unsigned code = 0, count[16] = { 0 }, first[16] = { 0 };
	for (int i = 0; i < n; i++) count[sizes[i]]++;
	count[0] = 0;
	for (int b = 1; b < 16; b++) first[b] = code = (code + count[b - 1]) << 1;
	int ones = 0;
	const unsigned limit = first[INDEX] + count[INDEX];
	while (ones < INDEX && limit >> (INDEX - 1 - ones) == (2u << ones) - 1) ones++;
	if (limit < ENTRIES && ones < 15 - INDEX) return 0;
	/* The end, and what is no codeword: no bits, and the same table again */
	const uint64_t stays = E64(distance ? DISTANCE : LITLEN) << AT_KIND, rest_stays = E64(distance ? DISTANCE_REST : LITLEN_REST) << AT_KIND;
	for (int i = 0; i < ENTRIES; i++) t[i] = stays, rest[i] = rest_stays;
	lane_ones[distance] = ones;
	const uint64_t to_rest = ones | E64(distance ? 6 : 0) << AT_RECORD | E64(distance ? DISTANCE_REST : LITLEN_REST) << AT_KIND;
	for (unsigned c = limit; c < ENTRIES; c++) t[reversed(c, INDEX)] = to_rest;
	if (d) for (unsigned c = limit; c < ENTRIES; c++) d[reversed(c, INDEX)] = 0;
	static const uint16_t bases[29] = { 3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258 };
	for (int i = 0; i < n; i++) {
		int b = sizes[i];
		if (!b) continue;
		unsigned c = first[b]++;
		uint64_t *to = t;
		if (b > INDEX) { b -= ones; c &= (1u << b) - 1; to = rest; }
		uint64_t e;
		uint32_t dist = 0;
		if (distance) {
			if (i >= 30) continue;
			const int extra = i < 4 ? 0 : i / 2 - 1, base = i < 4 ? i + 1 : ((2 | (i & 1)) << extra) + 1;
			e = (b + extra) | E64(to == rest ? 0 : 6) << AT_RECORD | E64(LITLEN) << AT_KIND;
			dist = (uint32_t) base << 16 | extra << 8 | (b + 3 + (to == rest ? ones : 0));
		}
		else if (i < 256)
			e = b | E64(1) << AT_OUT | E64(i) << AT_LITERALS;
		else if (i == 256 || i > 285)
			e = to == rest ? rest_stays : stays;
		else {
			const int k = i - 257, extra = k < 8 || k == 28 ? 0 : k / 4 - 1;
			e = (b + extra) | E64(bases[k]) << AT_OUT | E64(2) << AT_RECORD | E64(DISTANCE) << AT_KIND | E64(b + 3) << AT_EXTRA | E64((1 << extra) - 1) << AT_MASK;
		}
		for (unsigned at = reversed(c, b); at < ENTRIES; at += 1u << b) {
			to[at] = e;
			if (d) d[at + (to == rest ? ENTRIES : 0)] = dist;
		}
	}
	/* Two literals */
	if (!distance)
		for (int at = ENTRIES - 1; at > 0; at--) {
			const uint64_t e = t[at];
			const int b = e & 63;
			if ((e >> AT_OUT & 511) != 1 || (e >> AT_KIND & 3) || !b || b >= INDEX) continue;
			const uint64_t f = t[at >> b];
			if ((at >> b) == at || (f >> AT_OUT & 0xffff) != 1 || (f >> AT_KIND & 3) || (f & 63) + b > INDEX) continue;
			t[at] = (b + (f & 63)) | E64(2) << AT_OUT | (e >> AT_LITERALS | (f >> AT_LITERALS & 255) << 8) << AT_LITERALS;
		}
	return 1;
}

#define LANE_OUT(s) ((s) >> AT_OUT & 0xffff)
#define LANE_RECORD(s) ((s) >> AT_RECORD & 0x3fff)
#define LANE_FILL(l) (l.in += l.state >> 3 & 7, l.state &= ~E64(56), l.bits = load64(l.in) << 3 >> (l.state & 7))
/* The three lowest bits are garbage, as in the other loop. */
#define LANE_STEP(k, l) do { \
	l.entry = *(const uint64_t *) ((const uint8_t *) lane_table + ((l.bits & (ENTRIES - 1) << 3) + (l.entry >> (AT_KIND - INDEX - 3) & 3 << (INDEX + 3)))); \
	const uint32_t out_ = LANE_OUT(l.state), record_ = LANE_RECORD(l.state); \
	const uint32_t extra_ = (uint32_t) l.bits >> (l.entry >> AT_EXTRA & 31) & (l.entry >> AT_MASK & 31); \
	*(uint16_t *) (lane_out[k] + out_) = l.entry >> AT_LITERALS; \
	*(uint16_t *) (lane_records[k] + record_) = out_; \
	*(uint32_t *) (lane_records[k] + record_ + 2) = l.bits; \
	l.state += l.entry + ((uint64_t) extra_ << AT_OUT); \
	l.bits >>= l.entry & 63; \
} while (0)
static const uint64_t full = E64(1) << (AT_RECORD - 1) | E64(1) << (AT_KIND - 1);
#define POSITION(l, input) (8 * (size_t) (l.in - (input)) + (l.state & 63))

STEP void
lanes_together(Lane *lane, const uint8_t *const goal)
{
	Lane a = lane[0], b = lane[1];
#if LANES > 2
	Lane c = lane[2];
#endif
#if LANES > 3
	Lane d = lane[3];
#endif
#if LANES == 4
	while (a.entry & 63 && a.in < goal && b.in < goal + SPACE && c.in < goal + 2 * SPACE && d.in < goal + 3 * SPACE && !((a.state | b.state | c.state | d.state) & full)) {
#elif LANES == 3
	while (a.entry & 63 && a.in < goal && b.in < goal + SPACE && c.in < goal + 2 * SPACE && !((a.state | b.state | c.state) & full)) {
#else
	while (a.entry & 63 && a.in < goal && b.in < goal + SPACE && !((a.state | b.state) & full)) {
#endif
#if LANES == 4
#define ALL(F) F(0, a); F(1, b); F(2, c); F(3, d)
#elif LANES == 3
#define ALL(F) F(0, a); F(1, b); F(2, c)
#else
#define ALL(F) F(0, a); F(1, b)
#endif
#define FILL_(k, l) LANE_FILL(l)
		ADD(LOOPS, 1);
		ALL(FILL_); ALL(LANE_STEP); ALL(LANE_STEP);
		ALL(FILL_); ALL(LANE_STEP); ALL(LANE_STEP);
	}
	lane[0] = a; lane[1] = b;
#if LANES > 2
	lane[2] = c;
#endif
#if LANES > 3
	lane[3] = d;
#endif
}

/* Decode with all lanes, and find where each one meets the next. */
STEP void
lanes_turn(ZlibReader *z, const uint8_t *input)
{
	Lane lane[LANES];
	static struct { size_t at; uint64_t state; } marks[LANES][MARKS];
	const size_t start = 8 * z->at + z->used;
	for (int k = 0; k < LANES; k++) {
		lane[k] = (Lane) { .in = input + z->at + k * SPACE, .state = z->used, .entry = 1 };
		if (!k) continue;
		/* Its first tokens */
		Lane l = lane[k];
		for (int i = 0; i < MARKS;) {
			LANE_FILL(l);
			if (!(l.entry >> AT_KIND & 3)) marks[k][i].at = POSITION(l, input), marks[k][i++].state = l.state;
			LANE_STEP(k, l);
			ADD(FIRST, 1);
			if (!(l.entry & 63)) { for (; i < MARKS; i++) marks[k][i].at = 0; break; }
		}
		lane[k] = l;
	}
	UNTIL(1);
	/* All of them until one has arrived at the next */
	const uint8_t *const goal = input + z->at + SPACE;
	lanes_together(lane, goal);
	UNTIL(2);
	/* Follow each one to the next. */
	unsigned from_record = 0, from_out = 0;
	size_t end = start;
	parts = part_now = lanes_end = 0;
	for (int k = 0; k < LANES; k++) {
		Lane l = lane[k];
		int i = 0, met = 0, stuck = 0;
		for (;;) {
			LANE_FILL(l);
			if (!(l.entry >> AT_KIND & 3)) {
				const size_t at = POSITION(l, input);
				if (k + 1 < LANES) {
					while (i < MARKS && marks[k + 1][i].at && marks[k + 1][i].at < at) i++;
					if (i < MARKS && marks[k + 1][i].at == at) { met = 1; end = at; break; }
				}
				/* The last one stops at its goal, others that miss the next one behind it. */
				end = at;
				if ((k + 1 == LANES && l.in >= goal + k * SPACE) || (k + 1 < LANES && (i == MARKS || !marks[k + 1][i].at)) || l.state & full) break;
			}
			LANE_STEP(k, l);
			ADD(FOLLOW, 1);
			if (!(l.entry & 63)) { stuck = 1; end = POSITION(l, input) - (l.entry >> AT_KIND & 2 ? lane_ones[0] : 0); break; }
		}
		lane_parts[parts].lane = k;
		lane_parts[parts].record = from_record;
		lane_parts[parts].out = from_out;
		lane_parts[parts].end = LANE_RECORD(l.state) & ~7u;
		lane_parts[parts++].stop = LANE_OUT(l.state);
		ADD(STUCK, stuck); ADD(MET, met); ADD(MISSED, !stuck && !met && k + 1 < LANES);
		if (stuck) { lanes_end = 1; break; }
		if (!met) break;
		from_record = LANE_RECORD(marks[k + 1][i].state);
		from_out = LANE_OUT(marks[k + 1][i].state);
	}
	ADD(TURNS, 1); ADD(BITS_TAKEN, end - start);
	z->at = end >> 3;
	z->used = end & 7;
	UNTIL(3);
}

/* Copy the literals and matches of some records to base. Returns the first record that starts at `room` or behind it. */
STEP const uint64_t *
put_records(const uint64_t *r, const uint64_t *end, const uint8_t *own, uint8_t *base, unsigned *place, unsigned room, unsigned before)
{
	unsigned out = *place;
	for (; r < end; r++) {
		const unsigned from = *r & 0xffff, to = *r >> 16 & 0xffff, raw = *r >> 32;
		if (__builtin_expect(from >= room, 0)) break;
		ADD(RECORDS, 1);
		/* The literals in front of it */
		for (unsigned i = out;;) { wasm_v128_store(base + i, wasm_v128_load(own + i)); i += 16; if (__builtin_expect(i >= from, 1)) break; }
		uint32_t d = lane_distance[raw >> 3 & (ENTRIES - 1)];
		if (__builtin_expect(!d, 0)) {
			d = lane_distance[ENTRIES + (raw >> (3 + lane_ones[1]) & (ENTRIES - 1))];
			if (!d) return NULL;
		}
		const unsigned distance = (d >> 16) + (raw >> (d & 31) & ((1u << (d >> 8 & 15)) - 1));
		if (__builtin_expect(distance > before + from, 0)) return NULL;
		copy(base + from - distance, distance, to - from);
		out = to;
	}
	*place = out;
	return r;
}

/* Put the output together. Returns 0 if a match starts too early. */
static int
lanes_put(uint8_t *buffer, size_t *done, size_t stop)
{
	while (part_now < parts && *done < stop) {
		const int k = lane_parts[part_now].lane;
		const uint8_t *const own = lane_out[k];
		unsigned out = lane_parts[part_now].out;
		const unsigned before = *done - out, room = stop - before, last = lane_parts[part_now].stop;
		uint8_t *const base = buffer + before;
		const uint64_t *const end = (const uint64_t *) (lane_records[k] + lane_parts[part_now].end);
		ADD(PUTS, 1);
		const uint64_t *const r = put_records((const uint64_t *) (lane_records[k] + lane_parts[part_now].record), end, own, base, &out, room, before);
		if (!r) return 0;
		const int ended = r == end && last < room;
		const unsigned to = ended ? last : room;
		for (unsigned i = out; i < to; i += 16) wasm_v128_store(base + i, wasm_v128_load(own + i));
		out = out > to ? out : to;
		if (ended)
			part_now++;
		else
			lane_parts[part_now].record = (const uint8_t *) r - lane_records[k], lane_parts[part_now].out = out;
		*done = before + out;
	}
	return 1;
}

static int
lanes_go(ZlibReader *z, const uint8_t *part, size_t limit, uint8_t *buffer, size_t *done, size_t stop)
{
	const int mine = lanes_for.of == z && lanes_for.ready;
	if (!mine || part_now == parts) {
		if ((mine && lanes_end) || z->place == ZLIB_START_KEPT || limit < z->at + (LANES + 1) * SPACE)
			return -1;
		CLOCK();
		if (!mine) {
			lanes_for.of = z;
			lanes_for.ready = 1;
			part_now = parts = lanes_end = 0;
			ADD(TABLES, 1);
			lanes_for.works = fill_table(lane_table, lane_table + 2 * ENTRIES, NULL, z->sizes, z->litlen, 0) &&
				fill_table(lane_table + ENTRIES, lane_table + 3 * ENTRIES, lane_distance, z->sizes + z->litlen, z->distances, 1);
		}
		UNTIL(0);
		if (!lanes_for.works)
			return -1;
		const size_t at = z->at, used = z->used;
		lanes_turn(z, INPUT(z, part));
		if (z->at == at && z->used == used)
			return -1;
	}
	CLOCK();
	if (!lanes_put(buffer, done, stop))
		return 0;
	UNTIL(4);
	/* The other loop finds the end of the block again. */
	return 1;
}
