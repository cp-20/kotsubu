/* A JPEG file has waves of light in blocks of 8 x 8, rounded to steps. They tell each pixel. How they are written doesn't:
 * most files have a single scan with the codes that T.81 gives as examples. This reads the steps, and writes the same
 * ones in several scans, each with its own best codes. No sample is ever calculated, so no pixel changes.
 *
 * First, a part of the rows shows which scans are best. Then each scan is counted, so that its codes and the size of the
 * file are known, and written. */
#include "jpeg-repack.h"
#include "took.h"
#include <stdlib.h>
#include <string.h>
#include "simd.h"
#define KNOWS_JPEG_READER
#include "jpeg-layers.h"
#include "profile.h"

enum {
	SAMPLE = 1024, LARGE_SAMPLE = 2048,  /* blocks of a layer that are enough to choose its scans, also with EFFORT_SMALL */
	MOST_RUN = 0x7fff,             /* blocks that end together */
};

/* ---- Codes ---- */

typedef struct {
	uint32_t symbols[256];         /* how often each one comes */
	uint64_t plain;                /* bits without a code */
} Counts;

typedef struct {
	uint8_t count[17];             /* codes with so many bits */
	uint8_t symbol[256];           /* from the shortest code to the longest */
	int symbols;
	uint64_t bits;                 /* that all of them take */
	uint32_t code[256];            /* and their length from bit 16 on */
} Code;

/* The best code (T.81, K.2). No code may have only ones, so there is one more symbol that never comes. */
static void
make_code(Code *code, const uint32_t *counts)
{
	uint32_t weight[2 * 257];
	uint16_t parent[2 * 257], sorted[257];
	int n = 1;
	memset(code, 0, sizeof(*code));
	sorted[0] = 256;
	weight[0] = 0;
	for (int i = 0; i < 256; i++) {
		if (!counts[i])
			continue;
		int at = n++;
		for (; at > 1 && weight[at - 1] >= counts[i]; at--) LOOP(lessens(at)) {
			weight[at] = weight[at - 1];
			sorted[at] = sorted[at - 1];
		}
		weight[at] = counts[i];
		sorted[at] = i;
	}
	code->symbols = n - 1;
	if (n == 1)
		return;
	/* Join the two lightest ones again and again. Those that were joined get heavier each time, so they stay in order. */
	int leaf = 0, joined = n, end = n;
	while (end < 2 * n - 1) {
		uint32_t sum = 0;
		for (int i = 0; i < 2; i++) {
			const int next = leaf < n && (joined == end || weight[leaf] <= weight[joined]) ? leaf++ : joined++;
			sum += weight[next];
			parent[next] = end;
		}
		weight[end++] = sum;
	}
	uint16_t depth[2 * 257], of_length[257] = { 0 };
	depth[end - 1] = 0;
	for (int i = end - 2; i >= 0; i--)
		depth[i] = depth[parent[i]] + 1;
	for (int i = 0; i < n; i++)
		of_length[depth[i]]++;
	/* Codes have up to 16 bits (figure K.3). */
	for (int i = 256; i > 16; i--)
		while (of_length[i]) LOOP(lessens(of_length[i])) {
			int j = i - 2;
			while (!of_length[j]) LOOP(lessens(j))
				j--;
			of_length[i] -= 2;
			of_length[i - 1]++;
			of_length[j + 1] += 2;
			of_length[j]--;
		}
	int longest = 16;
	while (!of_length[longest])
		longest--;
	of_length[longest]--;
	uint32_t next = 0;
	for (int i = 1, at = n - 1; i <= 16; i++, next <<= 1) {
		code->count[i] = of_length[i];
		for (int k = 0; k < of_length[i]; k++, at--) LOOP(lessens(of_length[i] - k)) {
			const int symbol = sorted[at];
			code->symbol[n - 1 - at] = symbol;
			code->code[symbol] = next++ | (uint32_t) i << 16;
			code->bits += (uint64_t) counts[symbol] * i;
		}
	}
}

/* ---- Tokens ----
 *
 * A scan becomes tokens first, which are counted on the way. When all of them are there, the best code for them is known. */

/* Bits 0 to 8: a symbol, or NO_SYMBOL. From bit 9 on: how many bits follow its code. From bit 14 on: these bits */
enum { NO_SYMBOL = 256, SYMBOLS = 512, MOST_PLAIN = 18 };
#define TOKEN(symbol, n, bits) ((uint32_t) (symbol) | (uint32_t) (n) << 9 | (uint32_t) (bits) << 14)

typedef struct {
	uint8_t layer, first, last;
	uint8_t low;                   /* so many bits are left for later scans */
	uint8_t later;                 /* this one adds a bit to what others have sent */
	uint8_t at_once;               /* everything, without other scans: the file is sequential then */
} Plan;

/* Some of the rows of a layer: each one with a number that `every` divides */
typedef struct {
	int from, to, every;
} Rows;

INLINE int
bit_length(uint32_t n)
{
	return 32 - __builtin_clz(n);
}

/* The levels from a to b */
INLINE uint64_t
band(int a, int b)
{
	return ~0ull >> (63 - b) & ~0ull << a;
}

INLINE uint32_t *
put(uint32_t *to, Counts *c, int symbol, uint32_t bits, int n)
{
	c->symbols[symbol]++;
	*to = TOKEN(symbol, n, bits);
	return to + 1;
}

/* So many blocks end here. */
INLINE uint32_t *
put_ends(uint32_t *to, Counts *c, int ends)
{
	const int n = bit_length(ends) - 1;
	return put(to, c, n << 4, ends - (1 << n), n);
}

/* The place in a block's list of the level which is the lowest one in `some` */
INLINE int
place_of_first(uint64_t all, uint64_t some)
{
	return __builtin_popcountll(all & (some - 1) & ~some);
}

/* The levels of a block in this band (T.81, F.1.2.2 and G.1.2.2). found: which ones are sent. all: which ones are in the
 * list of levels. *before: where the last one is */
INLINE uint32_t *
put_levels(uint32_t *to, Counts *c, const int16_t *levels, uint64_t all, uint64_t found, int *before, int low)
{
	for (; found; found &= found - 1) LOOP(lessens(__builtin_popcountll(found))) {
		const int k = __builtin_ctzll(found), level = levels[place_of_first(all, found)], sign = level >> 31;
		const int size = ((level ^ sign) - sign) >> low, n = bit_length(size);
		int zeros = k - *before - 1;
		for (; zeros > 15; zeros -= 16)
			to = put(to, c, 0xf0, 0, 0);
		to = put(to, c, zeros << 4 | n, (size ^ sign) & ((1 << n) - 1), n);
		*before = k;
	}
	return to;
}

/* The first scan with a band. All of these return the end of the tokens. */
STEP uint32_t *
first_tokens(uint32_t *to, Counts *c, const Layer *l, const Plan *p, Rows rows)
{
	const uint64_t inside = band(p->first, p->last);
	const int low = p->low, last = p->last, first = p->first;
	int ends = 0;
	for (int y = rows.from; y < rows.to; y += rows.every) LOOP(lessens(rows.to + rows.every - y)) {
		const int16_t *levels = l->row[y];
		const Block *const blocks = l->blocks + (size_t) y * l->across;
		for (int x = 0; x < l->across; x++) LOOP(lessens(l->across - x)) {
			const uint64_t all = blocks[x].at_least[0], found = blocks[x].at_least[low] & inside;
			if (found) {
				if (ends)
					to = put_ends(to, c, ends);
				int before = first - 1;
				to = put_levels(to, c, levels, all, found, &before, low);
				ends = before < last;
			} else if (++ends == MOST_RUN) {
				to = put_ends(to, c, ends);
				ends = 0;
			}
			levels += __builtin_popcountll(all);
		}
	}
	return ends ? put_ends(to, c, ends) : to;
}

/* Bits without a code, which wait until a token is full */
typedef struct {
	uint32_t bits;
	int n;
} Plain;

INLINE uint32_t *
put_plain(uint32_t *to, Plain *p)
{
	if (p->n)
		*to++ = TOKEN(NO_SYMBOL, p->n, p->bits);
	*p = (Plain) { 0 };
	return to;
}

/* The bit `low` of the levels which are in `known`, in this order. all: those in the list */
INLINE uint32_t *
put_known(uint32_t *to, Counts *c, Plain *p, const int16_t *levels, uint64_t all, uint64_t known, int low)
{
	c->plain += __builtin_popcountll(known);
	for (; known; known &= known - 1) LOOP(lessens(__builtin_popcountll(known))) {
		p->bits = p->bits << 1 | (abs(levels[place_of_first(all, known)]) >> low & 1);
		if (++p->n == MOST_PLAIN)
			to = put_plain(to, p);
	}
	return to;
}

/* Another bit for all levels in a band (G.1.2.3). Bits for the levels that decoders know already follow the next code.
 * If that is for the end of many blocks, they come behind an empty token, until it is known how many blocks end there. */
STEP uint32_t *
later_tokens(uint32_t *to, Counts *c, const Layer *l, const Plan *p, Rows rows)
{
	const uint64_t inside = band(p->first, p->last);
	const int low = p->low, last = p->last, first = p->first;
	uint32_t *end_token = NULL;
	Plain plain = { 0 };
	int ends = 0;
	for (int y = rows.from; y < rows.to; y += rows.every) LOOP(lessens(rows.to + rows.every - y)) {
		const int16_t *levels = l->row[y];
		const Block *const blocks = l->blocks + (size_t) y * l->across;
		for (int x = 0; x < l->across; x++) LOOP(lessens(l->across - x)) {
			const uint64_t all = blocks[x].at_least[0];
			uint64_t known = blocks[x].at_least[low + 1] & inside, next = blocks[x].at_least[low] & inside & ~known;
			int before = first - 1;
			if (next) {
				if (ends) {
					to = put_plain(to, &plain);
					put_ends(end_token, c, ends);
					ends = 0;
				}
				for (; next; next &= next - 1) LOOP(lessens(__builtin_popcountll(next))) {
					const int k = __builtin_ctzll(next);
					uint64_t between = before + 1 < k ? band(before + 1, k - 1) : 0, zeros = between & ~known;
					int run = __builtin_popcountll(zeros);
					while (run > 15) {
						/* The decoder stops at the sixteenth zero. */
						for (int i = 0; i < 15; i++)
							zeros &= zeros - 1;
						const uint64_t passed = zeros ^ (zeros - 1);
						to = put(to, c, 0xf0, 0, 0);
						to = put_plain(put_known(to, c, &plain, levels, all, between & known & passed, low), &plain);
						between &= ~passed;
						zeros &= zeros - 1;
						run -= 16;
					}
					to = put(to, c, run << 4 | 1, levels[place_of_first(all, next)] > 0, 1);
					if (between & known)
						to = put_plain(put_known(to, c, &plain, levels, all, between & known, low), &plain);
					before = k;
				}
				known &= before == last ? 0 : band(before + 1, last);
			}
			if (before < last && !ends++)
				end_token = to++;
			if (known)
				to = put_known(to, c, &plain, levels, all, known, low);
			if (ends == MOST_RUN) {
				to = put_plain(to, &plain);
				put_ends(end_token, c, ends);
				ends = 0;
			}
			levels += __builtin_popcountll(all);
		}
	}
	if (ends) {
		to = put_plain(to, &plain);
		put_ends(end_token, c, ends);
	}
	return to;
}

/* How much the mean of a block differs from the one before */
INLINE uint32_t *
put_mean(uint32_t *to, uint32_t *counts, int change)
{
	const int sign = change >> 31, size = (change ^ sign) - sign, n = size ? bit_length(size) : 0;
	counts[n]++;
	*to = TOKEN(n, n, (size ^ sign) & ((1 << n) - 1));
	return to + 1;
}

STEP uint32_t *
mean_tokens(uint32_t *to, Counts *c, const Layer *l, Rows rows)
{
	const uint32_t from = (uint32_t) rows.from * l->across, end = (uint32_t) rows.to * l->across;
	int last = from ? l->means[from - 1] : 0;
	for (uint32_t block = from; block < end; last = l->means[block++]) LOOP(lessens(end - block))
		to = put_mean(to, c->symbols, l->means[block] - last);
	return to;
}

/* Means and levels together. The symbols of the means have a code of their own, and MEAN more here. */
enum { MEAN = 257 };
STEP uint32_t *
all_tokens(uint32_t *to, Counts *means, Counts *c, const Layer *l, Rows rows)
{
	uint32_t block = (uint32_t) rows.from * l->across;
	int last = block ? l->means[block - 1] : 0;
	for (int y = rows.from; y < rows.to; y++) LOOP(lessens(rows.to - y)) {
		const int16_t *levels = l->row[y];
		for (int x = 0; x < l->across; last = l->means[block], x++, block++) LOOP(lessens(l->across - x)) {
			const uint64_t all = l->blocks[block].at_least[0];
			put_mean(to, means->symbols, l->means[block] - last);
			*to++ += MEAN;
			int before = 0;
			to = put_levels(to, c, levels, all, all, &before, 0);
			if (before < 63)
				to = put(to, c, 0, 0, 0);
			levels += __builtin_popcountll(all);
		}
	}
	return to;
}

static uint32_t *
make_tokens(uint32_t *to, Counts counts[2], const Layer *l, const Plan *p, Rows rows)
{
	return p->at_once ? all_tokens(to, &counts[0], &counts[1], l, rows) : !p->last ? mean_tokens(to, &counts[0], l, rows) :
		p->later ? later_tokens(to, &counts[1], l, p, rows) : first_tokens(to, &counts[1], l, p, rows);
}

/* The bits behind the codes of these symbols */
static uint64_t
plain_bits(const Counts *c, const Plan *p)
{
	uint64_t bits = c->plain;
	for (int i = 0; i < 256; i++)
		bits += (uint64_t) c->symbols[i] * (p->later && i & 15 ? 1 : i & 15 ? i & 15 : i < 0xf0 && !p->at_once ? i >> 4 : 0);
	return bits;
}

/* More tokens than these rows can have: one for each level and up to 3 runs of 16 zeros in a block, an end, and in later
 * scans, plain bits behind each of them */
static size_t
most_tokens(const Layer *l, const Plan *p, int from, int to)
{
	const size_t blocks = (size_t) (to - from) * l->across, levels = l->so_far[to] - l->so_far[from];
	return !p->last ? blocks : p->later ? 2 * levels + 8 * blocks + 2 : levels + 6 * blocks + 2;
}

/* ---- Bits ---- */

/* They go to the end of a buffer, and then towards its start, as in jpeg-writer.c: this is the order of bytes in a CPU. */
enum { AT_ONCE = 1024, ROOM = 5 * AT_ONCE + 16 };  /* tokens, and bytes for them: up to 34 bits each */
typedef struct {
	Output *out;
	uint64_t bits;                 /* the highest `count` ones aren't written yet, and the others are 0 */
	unsigned count;                /* less than 8 */
	uint8_t buffer[16 + ROOM];
} BitWriter;

/* Move the last bytes of the buffer to the file, in the right order, and with a zero behind each one with the value 255. */
static int
add_bytes(BitWriter *w, const uint8_t *start)
{
	const uint8_t *from = w->buffer + 16 + ROOM;
	int n = (int) (from - start);
	size_t room;
	uint8_t *const to = output_space(w->out, 2 * n + 32, &room), *p = to;
	if (!to)
		return 0;
	while (n > 0) LOOP(lessens(n)) {
		const vec v = wasm_i8x16_shuffle(wasm_v128_load(from - 16), wasm_v128_load(from - 16), 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
		const uint32_t marks = wasm_i8x16_bitmask(wasm_i8x16_eq(v, wasm_i8x16_const_splat(-1)));
		wasm_v128_store(p, v);
		int now = marks ? __builtin_ctz(marks) + 1 : 16;
		now = now > n ? n : now;
		from -= now;
		n -= now;
		p += now;
		if (marks && p[-1] == 255)
			*p++ = 0;
	}
	output_used(w->out, p - to);
	return 1;
}

/* Up to 56 bits in front of p */
INLINE uint8_t *
append(uint64_t *waiting, unsigned *count, uint8_t *p, uint64_t bits, unsigned n)
{
	const unsigned all = *count + n;
	*waiting |= __builtin_rotateright64(bits, all);
	memcpy(p - 8, waiting, 8);
	*waiting <<= all & 56;
	*count = all & 7;
	return p - (all >> 3);
}

/* code: for each symbol. The upper half is its length. */
STEP uint8_t *
pack(BitWriter *w, const uint32_t *tokens, int n, const uint32_t *code)
{
	uint64_t bits = w->bits;
	unsigned count = w->count;
	uint8_t *p = w->buffer + 16 + ROOM;
#define BITS_OF(v, size, t) \
		const uint32_t v##_code = code[(t) & (SYMBOLS - 1)], v##_more = (t) >> 9 & 31, size = (v##_code >> 16) + v##_more; \
		const uint64_t v = (uint64_t) (v##_code & 0xffff) << v##_more | (t) >> 14
	for (; n >= 2; n -= 2, tokens += 2) LOOP(lessens(n)) {
		const uint32_t t0 = tokens[0], t1 = tokens[1];
		BITS_OF(a, size_a, t0);
		BITS_OF(b, size_b, t1);
		if (__builtin_expect(size_a + size_b > 56, 0)) {
			p = append(&bits, &count, p, a, size_a);
			p = append(&bits, &count, p, b, size_b);
		} else
			p = append(&bits, &count, p, a << size_b | b, size_a + size_b);
	}
	if (n) {
		BITS_OF(a, size_a, *tokens);
		p = append(&bits, &count, p, a, size_a);
	}
#undef BITS_OF
	w->bits = bits;
	w->count = count;
	return p;
}

static int
write_tokens(BitWriter *w, const uint32_t *tokens, size_t n, const uint32_t *code)
{
	for (size_t now; n; n -= now, tokens += now) LOOP(lessens(n)) {
		now = n < AT_ONCE ? n : AT_ONCE;
		if (!add_bytes(w, pack(w, tokens, now, code)))
			return 0;
	}
	return 1;
}

/* The last byte is filled with ones (T.81, F.1.2.3). */
static int
end_bits(BitWriter *w)
{
	const uint8_t last = (uint8_t) (w->bits >> 56 | 255 >> w->count), both[2] = { last, 0 };
	return !w->count || output_write(w->out, both, last == 255 ? 2 : 1);
}

/* ---- Which scans ---- */

/* The bits in the file for these symbols and their code, if the counts are for a part of the rows */
static double
price(const Counts *c, const Plan *p, double part)
{
	Code code;
	make_code(&code, c->symbols);
	return (code.bits + plain_bits(c, p)) / part + 8 * (17 + code.symbols + 14);
}

enum { LISTS = 8, MOST_SCANS_OUT = 40, MOST_LOW = 3 };

/* Whether it's one of two colors. If there are four layers, the third one can also be a part of a print, which doesn't matter much. */
static int
is_color(int layer)
{
	return layer == 1 || layer == 2;
}

/* What the bands of a layer are: none of these cuts, or up to two */
typedef struct {
	uint8_t bands, cut[2];
} Cuts;

typedef struct {
	const Layer *layer;
	int number, every;
	double part;                   /* of the blocks that are counted */
	uint32_t *tokens;              /* room for those of all of them */
} Look;

static double
price_scan(const Look *k, Plan p)
{
	Counts c[2] = { 0 };
	p.layer = k->number;
	make_tokens(k->tokens, c, k->layer, &p, (Rows) { 0, k->layer->down, k->every });
	return price(&c[1], &p, k->part);
}

static double
price_first(const Look *k, int first, int last, int low)
{
	return price_scan(k, (Plan) { .first = first, .last = last, .low = low });
}

static double
price_later(const Look *k, int low)
{
	return price_scan(k, (Plan) { .first = 1, .last = 63, .low = low, .later = 1 });
}

/* The first levels of a block are often large, and the last ones rare and small. So bands with their own codes are smaller:
 * two for brightness, and one for colors. They are nearly as good as the best ones. */
static double
usual_bands(const Look *k, int low, Cuts *cuts)
{
	*cuts = is_color(k->number) ? (Cuts) { 1, { 0 } } : (Cuts) { 2, { 9 } };
	return cuts->bands == 1 ? price_first(k, 1, 63, low) : price_first(k, 1, 8, low) + price_first(k, 9, 63, low);
}

/* Look for better ones. best: the price of those in `cuts` */
static void
better_bands(const Look *k, int low, double best, Cuts *cuts)
{
	static const uint8_t EDGES[] = { 1, 2, 3, 6, 14, 64 };
	enum { MOST_EDGES = sizeof(EDGES), END = MOST_EDGES - 1 };
	double cost[MOST_EDGES][MOST_EDGES];
	for (int a = 0; a < END; a++)
		for (int b = a + 1; b <= END; b++)
			cost[a][b] = price_first(k, EDGES[a], EDGES[b] - 1, low);
	/* a and b are the same for two bands, and all of them for one. */
	for (int a = 0; a < END; a++)
		for (int b = a; b < END; b++) {
			const double all = (a ? cost[0][a] : 0) + (b > a ? cost[a][b] : 0) + cost[b][END];
			if (all >= best || (!a && b))
				continue;
			best = all;
			*cuts = !a ? (Cuts) { 1, { 0 } } : a == b ? (Cuts) { 2, { EDGES[a] } } : (Cuts) { 3, { EDGES[a], EDGES[b] } };
		}
}

/* The most tokens that a scan can have for this part of the rows */
static size_t
tokens_of_part(const Layer *l, int every)
{
	const Plan worst = { .last = 63, .later = 1 };
	size_t all = 0;
	for (int y = 0; y < l->down; y += every) LOOP(lessens(l->down + every - y))
		all += most_tokens(l, &worst, y, y + 1);
	return all;
}

/* The scans for all levels but the means */
static int
choose_scans(const Layer *l, int number, enum Effort effort, Plan *plan, uint32_t *tokens, size_t room)
{
	int every = (uint32_t) l->across * l->down / (effort == EFFORT_SMALL ? LARGE_SAMPLE : SAMPLE);
	every = every < 1 ? 1 : every > l->down ? l->down : every;
	while (every < l->down && tokens_of_part(l, every) > room) LOOP(lessens(l->down - every))
		every++;
	const Look k = { l, number, every, (double) ((l->down + every - 1) / every) / l->down, tokens };
	const int most = (is_color(number) ? 1 : 2) + (effort == EFFORT_SMALL);
	double best = 0, later = 0, later_cost[MOST_LOW];
	int low = 0;
	Cuts cuts = { 0 };
	for (int i = 0; i <= most; i++) {
		Cuts now;
		const double cost = usual_bands(&k, i, &now) + later;
		if (!i || cost < best) {
			best = cost;
			low = i;
			cuts = now;
		}
		if (i < most)
			later_cost[i] = price_later(&k, i), later += later_cost[i];
	}
	if (effort == EFFORT_SMALL) {
		for (int i = 0; i < low; i++)
			best -= later_cost[i];
		better_bands(&k, low, best, &cuts);
	}
	int n = 0;
	for (int i = 0, from = 1; i < cuts.bands; i++) {
		const int to = i < cuts.bands - 1 ? cuts.cut[i] - 1 : 63;
		plan[n++] = (Plan) { .layer = number, .first = from, .last = to, .low = low };
		from = to + 1;
	}
	while (low-- > 0)
		plan[n++] = (Plan) { .layer = number, .first = 1, .last = 63, .low = low, .later = 1 };
	return n;
}

/* ---- The file ---- */

/* A scan with its codes. The second color can take those of the first one. */
typedef struct {
	Plan plan;
	Code code[2];                  /* for the means, and for all others */
	int shared;                    /* they are in the file already */
	const uint32_t *tokens;        /* NULL if there was no room for them. Then they are made again. */
	size_t count;
} ScanOut;

/* Up to so many tokens are kept until all scans have their codes. */
enum { MOST_KEPT_TOKENS = 2 << 20, USUAL_PART = 128 << 10 };

typedef struct {
	JpegReader *reader;
	Layer layer[MOST_LAYERS];
	int layers;
	ScanOut *scan;                 /* MOST_SCANS_OUT */
	int scans;
	uint32_t *tokens;              /* those that are kept, and behind them, room for some rows of the others */
	size_t kept, used, part;
	BitWriter bits;
	Counts counts[MOST_SCANS_OUT][2];
} Repacker;

static int
allocate_tokens(Repacker *r)
{
	size_t most = 0, row = 0;
	for (int i = 0; i < r->layers; i++) {
		const Layer *const l = &r->layer[i];
		most += 4 * (size_t) l->so_far[l->down] + 24 * (size_t) l->across * l->down;
		row = row > 134 * (size_t) l->across + 2 ? row : 134 * (size_t) l->across + 2;
	}
	r->kept = most < MOST_KEPT_TOKENS ? most : MOST_KEPT_TOKENS;
	r->part = row > USUAL_PART ? row : most > USUAL_PART ? USUAL_PART : row > most ? row : most;
	r->tokens = malloc(sizeof(uint32_t) * (r->kept + r->part));
	return r->tokens != NULL;
}

/* The next rows from y on whose tokens fit into the room for a part */
static Rows
next_rows(const Repacker *r, const Layer *l, const Plan *p, int y)
{
	int to = y + 1;
	while (to < l->down && most_tokens(l, p, y, to + 1) <= r->part) LOOP(lessens(l->down - to))
		to++;
	return (Rows) { y, to, 1 };
}

/* Count the symbols of a scan, and keep its tokens if there is room. */
static void
count_scan(Repacker *r, ScanOut *s, Counts counts[2])
{
	const Layer *const l = &r->layer[s->plan.layer];
	memset(counts, 0, 2 * sizeof(Counts));
	if (most_tokens(l, &s->plan, 0, l->down) <= r->kept - r->used) {
		uint32_t *const to = r->tokens + r->used;
		s->tokens = to;
		s->count = make_tokens(to, counts, l, &s->plan, (Rows) { 0, l->down, 1 }) - to;
		r->used += s->count;
		return;
	}
	s->tokens = NULL;
	for (Rows rows = { 0 }; rows.to < l->down;) LOOP(lessens(l->down - rows.to)) {
		rows = next_rows(r, l, &s->plan, rows.to);
		make_tokens(r->tokens + r->kept, counts, l, &s->plan, rows);
	}
}

static int
write_scan(Repacker *r, const ScanOut *s, Output *out)
{
	const Layer *const l = &r->layer[s->plan.layer];
	BitWriter *const w = &r->bits;
	uint32_t code[SYMBOLS] = { 0 };
	memcpy(code, s->code[s->plan.last > 0].code, sizeof(s->code[1].code));
	for (int i = 0; s->plan.at_once && i < 16; i++)
		code[MEAN + i] = s->code[0].code[i];
	w->out = out;
	w->bits = w->count = 0;
	if (s->tokens)
		return write_tokens(w, s->tokens, s->count, code) && end_bits(w);
	/* Nobody needs the tokens of the scans in front of this one any more, but those behind it. */
	Counts counts[2];
	uint32_t *const tokens = r->tokens + r->kept;
	for (Rows rows = { 0 }; rows.to < l->down;) LOOP(lessens(l->down - rows.to)) {
		rows = next_rows(r, l, &s->plan, rows.to);
		if (!write_tokens(w, tokens, make_tokens(tokens, counts, l, &s->plan, rows) - tokens, code))
			return 0;
	}
	return end_bits(w);
}

static uint64_t
size_of_code(const Code *c, uint64_t plain)
{
	return c->symbols ? c->bits + plain + 8 * (17 + c->symbols) : plain;
}

/* Whether a scan is for the second color, and the one before is the same for the first color */
static int
is_second(const Plan *a, const Plan *b)
{
	return a->layer == 1 && b->layer == 2 && a->first == b->first && a->last == b->last && a->low == b->low && a->later == b->later && a->at_once == b->at_once;
}

/* Count these scans and make their codes. Returns the bits that all of them take. */
static uint64_t
make_scans(Repacker *r, const Plan *plan, int n, ScanOut *scan)
{
	uint64_t all = 0;
	for (int i = 0; i < n; i++) {
		ScanOut *const s = &scan[i];
		s->plan = plan[i];
		s->shared = 0;
		count_scan(r, s, r->counts[i]);
		uint64_t own = 0;
		for (int t = 0; t < 2; t++) {
			r->counts[i][t].plain = plain_bits(&r->counts[i][t], &plan[i]);
			make_code(&s->code[t], r->counts[i][t].symbols);
			own += size_of_code(&s->code[t], r->counts[i][t].plain);
		}
		if (i && is_second(&plan[i - 1], &plan[i])) {
			ScanOut *const first = &scan[i - 1];
			Code both[2];
			uint64_t apart = own, together = 0;
			for (int t = 0; t < 2; t++) {
				Counts sum = r->counts[i][t];
				for (int k = 0; k < 256; k++)
					sum.symbols[k] += r->counts[i - 1][t].symbols[k];
				make_code(&both[t], sum.symbols);
				apart += size_of_code(&first->code[t], 0);
				together += size_of_code(&both[t], r->counts[i][t].plain);
			}
			if (together <= apart) {
				memcpy(first->code, both, sizeof(both));
				memcpy(s->code, both, sizeof(both));
				s->shared = 1;
				own = together - (apart - own);
			}
		}
		all += own + 8 * 10;
	}
	return all;
}

static uint8_t *
segment(Output *out, int marker, int size)
{
	uint8_t *const p = output_add(out, 4 + size);
	if (!p)
		return NULL;
	p[0] = 255;
	p[1] = marker;
	p[2] = (size + 2) >> 8;
	p[3] = (uint8_t) (size + 2);
	return p + 4;
}

/* Is this an RGB profile that we can read? See save_profile(). */
static int
is_known(const uint8_t *p, uint32_t n)
{
	return n >= 132 && n <= MOST_PROFILE && PROFILE_NUMBER(p, 16) == 0x52474220 && PROFILE_NUMBER(p, 36) == 0x61637370 && PROFILE_NUMBER(p, 0) == n &&
		PROFILE_NUMBER(p, 128) <= (n - 132) / 12;
}

/* A part of the color profile. Returns 0 if memory runs out. */
static int
write_profile(Output *out, int part, int parts, const uint8_t *data, uint32_t size)
{
	uint8_t *const p = segment(out, 0xe2, 14 + size);
	if (!p)
		return 0;
	memcpy(p, "ICC_PROFILE", 12);
	p[12] = part;
	p[13] = parts;
	memcpy(p + 14, data, size);
	return 1;
}

/* A profile with a single part: none if it says the same as sRGB, or a short one that says the same as this one */
static int
write_known_profile(Output *out, const uint8_t *profile, uint32_t n)
{
	uint8_t bytes[SHORT_PROFILE];
	if (profile_is_srgb(profile, n))
		return 1;
	const size_t size = shorten_profile(bytes, profile, n);
	return size && size < n ? write_profile(out, 1, 1, bytes, size) : write_profile(out, 1, 1, profile, n);
}

/* What tells decoders how to show the picture: which colors it has, how to turn it, and its color profile */
static int
write_meaning(const JpegReader *r, const uint8_t *file, Output *out)
{
	uint8_t *p;
	if (r->jfif) {
		static const uint8_t JFIF[14] = { 'J', 'F', 'I', 'F', 0, 1, 1, 0, 0, 1, 0, 1, 0, 0 };
		if (!(p = segment(out, 0xe0, sizeof(JFIF))))
			return 0;
		memcpy(p, JFIF, sizeof(JFIF));
	}
	if (r->data.orientation > 1) {
		const uint8_t EXIF[32] = { 'E', 'x', 'i', 'f', 0, 0, 'M', 'M', 0, 42, 0, 0, 0, 8, 0, 1, 1, 0x12, 0, 3, 0, 0, 0, 1, 0, r->data.orientation };
		if (!(p = segment(out, 0xe1, sizeof(EXIF))))
			return 0;
		memcpy(p, EXIF, sizeof(EXIF));
	}
	const JpegData *const d = &r->data;
	int whole = d->parts > 0;
	for (int i = 1; i <= d->parts; i++)
		whole &= d->start[i] != 0;
	if (whole && d->parts == 1 && r->components != 4 && is_known(file + d->start[1], d->size[1])) {
		if (!write_known_profile(out, file + d->start[1], d->size[1]))
			return 0;
	} else if (whole)
		for (int i = 1; i <= d->parts; i++)
			if (!write_profile(out, i, d->parts, file + d->start[i], d->size[i]))
				return 0;
	if (r->adobe) {
		const uint8_t ADOBE[12] = { 'A', 'd', 'o', 'b', 'e', 0, 100, 0, 0, 0, 0, r->adobe - 1 };
		if (!(p = segment(out, 0xee, sizeof(ADOBE))))
			return 0;
		memcpy(p, ADOBE, sizeof(ADOBE));
	}
	return 1;
}

/* The steps, and the sizes of the components. Those with the same steps share a table. */
static int
write_frame(const JpegReader *r, int at_once, Output *out)
{
	int table[MOST_LAYERS], wide = 0;
	for (int i = 0; i < r->components; i++) {
		const uint16_t *const steps = (const uint16_t *) r->component[i].quant;
		table[i] = i;
		for (int j = i; j-- > 0;)
			if (!memcmp(steps, r->component[j].quant, sizeof(r->component[j].quant)))
				table[i] = table[j];
		if (table[i] != i)
			continue;
		int most = 0;
		for (int k = 0; k < SQUARE; k++)
			most |= steps[k];
		const int two = most > 255;
		uint8_t *const p = segment(out, 0xdb, 1 + (SQUARE << two));
		if (!p)
			return 0;
		wide |= two;
		p[0] = two << 4 | i;
		for (int k = 0; k < SQUARE; k++) {
			const int step = steps[jpeg_places[k]];
			if (two) {
				p[1 + 2 * k] = step >> 8;
				p[2 + 2 * k] = (uint8_t) step;
			} else
				p[1 + k] = step;
		}
	}
	uint8_t *p = segment(out, !at_once ? 0xc2 : wide ? 0xc1 : 0xc0, 6 + 3 * r->components);
	if (!p)
		return 0;
	*p++ = 8;
	*p++ = r->h >> 8;
	*p++ = (uint8_t) r->h;
	*p++ = r->w >> 8;
	*p++ = (uint8_t) r->w;
	*p++ = r->components;
	for (int i = 0; i < r->components; i++) {
		*p++ = r->component[i].id;
		*p++ = r->component[i].h << 4 | r->component[i].v;
		*p++ = table[i];
	}
	return 1;
}

static int
write_scan_header(const JpegReader *r, const ScanOut *s, Output *out)
{
	uint8_t *p;
	/* Sequential files with 8 bits have two codes of each kind (table B.5). The one for the last layer that needs it is gone then. */
	const int slot = s->plan.layer > 0;
	if (!s->shared)
		for (int t = 0; t < 2; t++) {
			const Code *const c = &s->code[t];
			if (!c->symbols)
				continue;
			if (!(p = segment(out, 0xc4, 17 + c->symbols)))
				return 0;
			p[0] = t << 4 | slot;
			memcpy(p + 1, c->count + 1, 16);
			memcpy(p + 17, c->symbol, c->symbols);
		}
	if (!(p = segment(out, 0xda, 6)))
		return 0;
	p[0] = 1;
	p[1] = r->component[s->plan.layer].id;
	p[2] = slot << 4 | slot;
	p[3] = s->plan.first;
	p[4] = s->plan.last;
	p[5] = s->plan.later ? (s->plan.low + 1) << 4 | s->plan.low : s->plan.low;
	return 1;
}

/* Below so many bytes, a single scan for each component can be smaller. */
enum { SMALL_FILE = 6000 };

static int
write_file(Repacker *r, const uint8_t *file, size_t size, enum Effort effort, Output *out)
{
	Plan plan[MOST_SCANS_OUT];
	int n = 0;
	if (!allocate_tokens(r))
		return 413;
	for (int i = 0; i < r->layers; i++)
		plan[n++] = (Plan) { .layer = i };
	/* The scans of both colors are side by side, so that they can share codes. */
	Plan own[MOST_LAYERS][LISTS + 2];
	int count[MOST_LAYERS], most = 0;
	for (int i = 0; i < r->layers; i++) {
		count[i] = choose_scans(&r->layer[i], i, effort, own[i], r->tokens, r->kept + r->part);
		most = count[i] > most ? count[i] : most;
	}
	for (int k = 0; k < most; k++)
		for (int i = 0; i < r->layers; i++)
			if (k < count[i])
				plan[n++] = own[i][k];
	uint64_t bits = make_scans(r, plan, n, r->scan);
	r->scans = n;
	if (size <= SMALL_FILE) {
		ScanOut *const single = r->scan + n;
		for (int i = 0; i < r->layers; i++)
			plan[i] = (Plan) { .layer = i, .last = 63, .at_once = 1 };
		const uint64_t other = make_scans(r, plan, r->layers, single);
		if (other <= bits) {
			memmove(r->scan, single, r->layers * sizeof(ScanOut));
			r->scans = r->layers;
			bits = other;
		}
	}
	uint8_t *const p = output_add(out, 2);
	if (!p)
		return 413;
	p[0] = 255;
	p[1] = 0xd8;
	if (!write_meaning(r->reader, file, out) || !write_frame(r->reader, r->scan->plan.at_once, out))
		return 413;
	if (out->size + bits / 8 >= size)
		return 409;
	for (int i = 0; i < r->scans; i++) {
		const ScanOut *const s = &r->scan[i];
		if (!write_scan_header(r->reader, s, out))
			return 413;
		if (!write_scan(r, s, out))
			return 413;
	}
	uint8_t *const end = output_add(out, 2);
	if (!end)
		return 413;
	end[0] = 255;
	end[1] = 0xd9;
	return out->size < size ? 0 : 409;
}

/* ---- Second pictures ---- */

static int
contains(const uint8_t *p, size_t n, const char *word)
{
	const size_t length = strlen(word);
	for (size_t i = 0; i + length <= n; i++) LOOP(lessens(n - i)) {
		const uint8_t *const found = memchr(p + i, word[0], n - length - i + 1);
		if (!found)
			return 0;
		i = found - p;
		if (!memcmp(found, word, length))
			return 1;
	}
	return 0;
}

/* Whether the file says that other pictures follow behind it. They can change how it looks: phones store there how
 * much brighter each part should be on screens which can do that. */
static int
has_more_pictures(const uint8_t *file, size_t size)
{
	size_t at = 2;
	while (size - at >= 4 && at < size && file[at] == 0xff && file[at + 1] != 0xda) LOOP(lessens(size - at)) {
		const int marker = file[at + 1], n = file[at + 2] << 8 | file[at + 3];
		if (marker == 0xff) {
			at++;
			continue;
		}
		if (n < 2 || (size_t) n > size - at - 2)
			return 0;
		const uint8_t *const p = file + at + 4;
		if (marker == 0xe2 && ((n >= 6 && !memcmp(p, "MPF", 4)) || (n >= 30 && !memcmp(p, "urn:iso:std:iso:ts:21496", 24))))
			return 1;
		if (marker == 0xe1 && contains(p, n - 2, "hdr-gain-map"))
			return 1;
		at += 2 + (size_t) n;
	}
	return 0;
}

/* With the usual time, this is for files of up to about 70 KB, which take 1.5 ms on an EPYC 9V74 and at most 2.6. The time
 * depends on their bytes and hardly on their pixels. Only a nearly empty picture can have more blocks than this. */
enum { QUICK_BLOCKS = 1 << 17 };

int
jpeg_repack(const uint8_t *file, size_t size, int ways, Output *out, RepackedSize *found)
{
	const float most = QUICK_BLOCKS * TIMES_USUAL(more_time(ways));
	if (size < 4 || has_more_pictures(file, size))
		return 409;
	Repacker *const r = calloc(1, sizeof(*r));
	int status = 413;
	if (r && (r->reader = jpeg_reader_new()) && (r->scan = malloc(MOST_SCANS_OUT * sizeof(ScanOut)))) {
		status = jpeg_layers_read(r->reader, file, size, r->layer, most < MOST_LAYERS_BLOCKS ? (int) most : MOST_LAYERS_BLOCKS);
		r->layers = r->reader->components;
		if (!status)
			status = write_file(r, file, size, EFFORT_IN(ways), out);
		*found = (RepackedSize) { r->reader->w, r->reader->h, r->reader->data.orientation >= 5 };
	}
	if (r) {
		jpeg_reader_free(r->reader);
		jpeg_layers_free(r->layer);
		free(r->scan);
		free(r->tokens);
	}
	free(r);
	return status;
}
