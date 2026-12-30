/* Coefficients, sections 5.11.39, 5.11.47, 7.12.2 and 7.12.3 of the
 * specification. Levels up to 15 are read from the last coefficient to the
 * first, and then signs and the rest of large levels in the other direction.
 * The functions for levels make a list of those that are not 0. */
#include <stdlib.h>
#include "coefficients.h"
#include "kinds.h"
#include "tables.h"
#include "weights.h"

/* What transforms tell the ones below and on their right: is there a level at
 * all, is the sum of all levels above 3, and the sign of the first one */
enum { SOME = 1 << 7, LARGE = 1 << 6, NEGATIVE = 1 << 5, POSITIVE = 1 << 4 };

/* ---- Kinds and steps ---- */

static const uint8_t kinds7[7] = { IDENTITY, DCT_DCT, V_DCT, H_DCT, ADST_ADST, ADST_DCT, DCT_ADST };
static const uint8_t kinds5[5] = { IDENTITY, DCT_DCT, ADST_ADST, ADST_DCT, DCT_ADST };
static const uint8_t kinds16[16] = {
	IDENTITY, V_DCT, H_DCT, V_ADST, H_ADST, V_FLIP, H_FLIP, DCT_DCT, ADST_DCT, DCT_ADST, FLIP_DCT, DCT_FLIP,
	ADST_ADST, FLIP_FLIP, ADST_FLIP, FLIP_ADST
};
static const uint8_t kinds12[12] = {
	IDENTITY, V_DCT, H_DCT, DCT_DCT, ADST_DCT, DCT_ADST, FLIP_DCT, DCT_FLIP, ADST_ADST, FLIP_FLIP, ADST_FLIP, FLIP_ADST
};
/* Blocks that are filtered from their neighbours have the odds of similar ones. */
static const uint8_t filter_modes[5] = { DC, V, H, D157, DC };
/* The transform of chroma follows from its prediction. */
static const uint8_t chroma_kinds[14] = {
	DCT_DCT, ADST_DCT, DCT_ADST, DCT_DCT, ADST_ADST, ADST_DCT, DCT_ADST, DCT_ADST, ADST_DCT,
	ADST_ADST, ADST_DCT, DCT_ADST, ADST_ADST, DCT_DCT
};

/* `step` is that of the frame, or the last one a block has changed. */
static int
step_of_segment(const Frame *f, int segment, int step)
{
	return f->carried.features[segment] >> SEGMENT_STEP & 1 ? limit(step + f->carried.values[segment][SEGMENT_STEP], 0, 255) : step;
}

void
choose_steps(Decoder *d, const Tile *t, const Block *b)
{
	const Frame *const f = d->frame;
	if (d->current_step == t->step && d->current_segment == b->segment)
		return;
	d->current_step = t->step;
	d->current_segment = b->segment;
	const int step = step_of_segment(f, b->segment, t->step);
	for (int plane = 0; plane < 3; plane++) {
		d->steps[plane][0] = d->all_steps[0][limit(step + f->dc_delta[plane], 0, 255)];
		d->steps[plane][1] = d->all_steps[1][limit(step + f->ac_delta[plane], 0, 255)];
		d->weights[plane] = f->lossless[b->segment] ? 0 : d->all_weights[plane];
	}
}

/* Where the weights of a transform start. Its size is 4 << lw and 4 << lh, and
 * they have the same order as its values. */
static const uint16_t weights_at[4][4] = { { 0, 16, 48 }, { 112, 144, 208, 336 }, { 592, 656, 784, 1040 }, { 0, 1552, 1808, 2320 } };
enum { ALL_WEIGHTS = 3344 };

static int
next_half(int *at)
{
	const int byte = packed_weights[*at >> 1];
	return (*at)++ & 1 ? byte & 15 : byte >> 4;
}

/* A matrix from packed_weights with w columns, or a symmetric one if w is 0. All numbers are modulo 256. */
static void
unpack_matrix(int *at, int w, int h, uint8_t to[32][32])
{
	int sums[33][33] = { 0 };
	for (int y = 0; y < h; y++) {
		for (int x = 0; x < (w ? w : y + 1); x++) {
			int change = next_half(at);
			if (change == 8) {
				change = next_half(at) << 4;
				change = (int8_t) (change | next_half(at));
			} else if (change > 8)
				change -= 16;
			const int sum = change + sums[y + 1][x] + sums[y][x + 1] - sums[y][x];
			sums[y + 1][x + 1] = to[y][x] = sum;
			if (!w)
				sums[x + 1][y + 1] = to[x][y] = sum;
		}
	}
}

/* The specification has a table for each size of a transform, but those of squares have some of the rows and columns of
 * the largest one, which is symmetric, and so are all pairs of the others. */
static void
unpack_weights(uint8_t *all, int set)
{
	static const uint8_t sizes[5][2] = { { 0, 1 }, { 1, 2 }, { 2, 3 }, { 0, 2 }, { 1, 3 } };
	uint8_t square[32][32], other[32][32];
	int at = weights_start[set];
	unpack_matrix(&at, 0, 32, square);
	for (int l = 0; l < 4; l++) {
		const int first = 3 >> l, side = 4 << l;
		for (int i = 0; i < side * side; i++)
			all[weights_at[l][l] + i] = 32 + square[(i / side << (3 - l)) + first][(i % side << (3 - l)) + first];
	}
	for (int i = 0; i < 5; i++) {
		const int lw = sizes[i][0], lh = sizes[i][1], w = 4 << lw, h = 4 << lh;
		unpack_matrix(&at, w, h, other);
		for (int y = 0; y < h; y++) {
			for (int x = 0; x < w; x++) {
				const int weight = 32 + square[y << (3 - lh)][(x << (3 - lw)) + (4 >> lw)] + other[y][x];
				all[weights_at[lw][lh] + x * h + y] = all[weights_at[lh][lw] + y * w + x] = weight;
			}
		}
	}
}

int
prepare_steps(Decoder *d)
{
	const Frame *const f = d->frame;
	const int depth = (d->sequence->bits - 8) >> 1;
	for (int i = 0, first = 0, others = 0; i < 256; i++) {
		d->all_steps[0][i] = first += dc_steps[depth][i];
		d->all_steps[1][i] = others += ac_steps[depth][i];
	}
	for (int i = 0; i < 32 * 32; i++)
		d->same_weights[i] = 32;
	for (int plane = 0; f->weights && plane < d->sequence->planes; plane++) {
		if (f->weight_level[plane] == 15)
			continue;
		uint8_t *const all = d->all_weights[plane] = malloc(ALL_WEIGHTS);
		if (!all)
			return 0;
		unpack_weights(all, 2 * f->weight_level[plane] + (plane > 0));
	}
	return 1;
}

/* Section 5.11.47: only luma has one of its own. */
static int
read_kind(Decoder *d, Tile *t, const Block *b, int tw, int th)
{
	const Frame *const f = d->frame;
	Symbols *const s = &t->symbols;
	const int most = larger(tw, th), least = smaller(tw, th);
	if (most > 3 || (most == 3 && !b->copied) || !step_of_segment(f, b->segment, f->step))
		return DCT_DCT;
	if (b->copied) {
		if (f->few_kinds || most == 3)
			return read_flag(s, t->modes.kind2[least]) ? DCT_DCT : IDENTITY;
		return least == 2 ? kinds12[read_many(s, t->modes.kind12, 12)] : kinds16[read_many(s, t->modes.kind16[least], 16)];
	}
	const int mode = b->filter < 0 ? b->mode : filter_modes[b->filter], few = f->few_kinds || least == 2;
	const int symbol = read_some(s, few ? t->modes.kind5[least][mode] : t->modes.kind7[least][mode], few ? 5 : 7);
	return few ? kinds5[symbol] : kinds7[symbol];
}

/* Section 5.11.40. x and y are the place in the plane. */
static int
chroma_kind(const Decoder *d, const Block *b, int x, int y, int tw, int th)
{
	const int most = larger(tw, th), least = smaller(tw, th);
	if (b->lossless || most > 3 || (most == 3 && !b->copied))
		return DCT_DCT;
	if (!b->copied)
		return chroma_kinds[b->chroma_mode];
	const int column = larger(b->x, x << d->sequence->half_w), row = larger(b->y, y << d->sequence->half_h);
	const int kind = d->kinds[row & (SQUARE - 1)][column & (SQUARE - 1)];
	if (d->frame->few_kinds || most == 3)
		return kind == IDENTITY ? kind : DCT_DCT;
	return least == 2 && kind > H_DCT ? DCT_DCT : kind;
}

/* ---- What is known before the first symbol ---- */

/* The odds for no coefficients at all, by the transforms above and on the left */
INLINE int
near_none(const Block *b, int chroma, int half_w, int half_h, vec above, vec left, int tw, int th)
{
	const int top = !!wasm_i8x16_bitmask(above), side = !!wasm_i8x16_bitmask(left);
	if (chroma)
		return 7 + top + side + (larger(b->lw - half_w, 0) + larger(b->lh - half_h, 0) > tw + th ? 3 : 0);
	if (tw == b->lw && th == b->lh)
		return 0;
	static const uint8_t odds[3][3] = { { 1, 2, 3 }, { 2, 4, 5 }, { 3, 5, 6 } };
	return odds[top + !!wasm_i8x16_bitmask(wasm_i8x16_add(above, above))][side + !!wasm_i8x16_bitmask(wasm_i8x16_add(left, left))];
}

/* The sign of the first coefficient is similar to the ones around it. */
INLINE int
near_sign(vec above, vec left)
{
	const int positive = __builtin_popcount(wasm_i8x16_bitmask(wasm_i16x8_shl(above, 3))) + __builtin_popcount(wasm_i8x16_bitmask(wasm_i16x8_shl(left, 3)));
	const int negative = __builtin_popcount(wasm_i8x16_bitmask(wasm_i16x8_shl(above, 2))) + __builtin_popcount(wasm_i8x16_bitmask(wasm_i16x8_shl(left, 2)));
	return positive < negative ? 1 : positive > negative ? 2 : 0;
}

/* The place after the last coefficient: first how many bits it has, and then
 * these. `all` is the logarithm of the number of coefficients. */
static int
read_end(Tile *t, int size, int chroma, int all, int straight)
{
	Symbols *const s = &t->symbols;
	struct LevelOdds *const o = &t->levels;
	const int n = all < 8 ? read_some(s, o->few_ends[all - 4][chroma][straight], all + 1) : read_many(s, o->many_ends[all - 8][chroma][straight], all + 1);
	if (n < 2)
		return n + 1;
	const int half = read_flag(s, o->end_more[size][chroma][n - 2]);
	return (1 << (n - 1)) + 1 + (half << (n - 2)) + read_bits(s, n - 2);
}

/* ---- Levels up to 15 ---- */

/* The odds for the last coefficient depend on its place. */
INLINE uint16_t *
last_odds(struct LevelOdds *o, int size, int chroma, int end, int all)
{
	const int i = end - 1;
	return o->last[size][chroma][!i ? 0 : i <= 1 << all >> 3 ? 1 : i <= 1 << all >> 2 ? 2 : 3];
}

/* What comes on top of 3, in up to four steps */
INLINE int
read_rest(Symbols *s, uint16_t *odds)
{
	int level = 3, step;
	do {
		step = read_few(s, odds, 4);
		level += step;
	} while (step == 3 && level < 15);
	return level;
}

/* A transform is read diagonal by diagonal, and its place in one of them is the
 * row, or the column if there are fewer of these. The odds for a level depend on
 * five neighbours in the two diagonals before, so they are known for all places
 * at once: these are the first ones for each diagonal and place, and the
 * neighbours add up to 4. Transforms that are tall or wide have others for their
 * first two rows or columns. */
#define EACH_PLACE(X, line) { X(line, 0), X(line, 1), X(line, 2), X(line, 3), X(line, 4), X(line, 5), X(line, 6), X(line, 7) }
#define EACH_LINE(X) { EACH_PLACE(X, 0), EACH_PLACE(X, 1), EACH_PLACE(X, 2), EACH_PLACE(X, 3), EACH_PLACE(X, 4), \
	EACH_PLACE(X, 5), EACH_PLACE(X, 6), EACH_PLACE(X, 7), EACH_PLACE(X, 8), EACH_PLACE(X, 9) }
#define USUAL(line, i) ((line) < 1 ? 0 : (line) < 2 ? 1 : (line) < 4 ? 6 : 21)
#define TALL(line, i) ((line) && (i) >= (line) - 1 ? 11 : USUAL(line, i))
#define WIDE(line, i) ((line) && (i) >= (line) - 1 ? 16 : USUAL(line, i))
/* 32x64 coefficients, of which the first 32x32 are read like a square */
#define HALF(line, i) ((line) && (i) < 2 ? 11 : USUAL(line, i))
static const uint8_t first_odds[4][10][8] = { EACH_LINE(USUAL), EACH_LINE(TALL), EACH_LINE(WIDE), EACH_LINE(HALF) };
/* The same for what comes on top of 3, where three neighbours add up to 6 */
#define REST(line, i) (!(line) ? 0 : (line) == 1 || ((line) == 2 && (i) == 1) ? 7 : 14)
static const uint8_t rest_odds[4][8] = { EACH_PLACE(REST, 0), EACH_PLACE(REST, 1), EACH_PLACE(REST, 2), EACH_PLACE(REST, 3) };

/* The diagonals of the first coefficients */
static const uint8_t diagonals[36] = {
	0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7
};

/* A place in a transform of 1 << lw times 1 << lh coefficients */
typedef struct {
	/* Is the place a column? */
	int tall, square;
	/* The logarithm of the most places, and the longer side */
	int least, longest;
	/* How the index of a value follows from the diagonal and the place */
	int rise, slope;
	/* The current diagonal, the place and the last one there, and the way to it:
	 * squares change their direction with each diagonal. */
	int line, i, stop, way, index;
} Walk;

INLINE void
start_line(Walk *w)
{
	const int first = larger(w->line - w->longest + 1, 0), last = smaller(w->line, (1 << w->least) - 1);
	w->way = w->square & w->line & 1 ? -1 : 1;
	w->i = w->way > 0 ? first : last;
	w->stop = w->way > 0 ? last : first;
	w->index = w->line * w->rise + w->i * w->slope;
}

/* Find the last coefficient. */
INLINE void
start_walk(Walk *w, int end, int lw, int lh)
{
	w->tall = lh > lw;
	w->square = lh == lw;
	w->least = smaller(lw, lh);
	w->longest = 1 << larger(lw, lh);
	w->rise = w->tall ? 1 : 1 << lh;
	w->slope = w->tall ? (1 << lh) - 1 : 1 - (1 << lh);
	const int places = 1 << w->least, corner = places * (places + 1) / 2, from = end - 1, back = (1 << (lw + lh)) - end;
	/* How many coefficients of its diagonal are before the last one */
	int before;
	if (from < corner) {
		int line = from < 36 ? diagonals[from] : 8;
		while ((line + 1) * (line + 2) / 2 <= from)
			line++;
		w->line = line;
		before = from - line * (line + 1) / 2;
	} else if (back < corner) {
		int line = back < 36 ? diagonals[back] : 8;
		while ((line + 1) * (line + 2) / 2 <= back)
			line++;
		w->line = (1 << lw) + (1 << lh) - 2 - line;
		before = (line + 1) * (line + 2) / 2 - 1 - back;
	} else {
		w->line = places + ((from - corner) >> w->least);
		before = (from - corner) & (places - 1);
	}
	start_line(w);
	w->i = w->stop - w->way * before;
	w->index = w->line * w->rise + w->i * w->slope;
}

/* The levels of transforms whose diagonals have at most 8 places until the last
 * coefficient. Each byte of a number is the level at one of them. */
INLINE int
read_short(Symbols *s, struct LevelOdds *o, uint32_t *items, int end, int lw, int lh, int size, int chroma, int taller)
{
	Odds4 *const base = o->base[size][chroma], *const more = o->more[smaller(size, 3)][chroma];
	Walk w;
	start_walk(&w, end, lw, lh);
	const uint8_t (*const first)[8] = first_odds[taller > 0 ? w.square ? 3 : 1 : taller < 0 ? 2 : 0];
	uint64_t now = 0, odds, rest;
	__builtin_memcpy(&odds, first[smaller(w.line, 9)], 8);
	__builtin_memcpy(&rest, rest_odds[smaller(w.line, 3)], 8);
	/* What the diagonal before counts for the next one */
	vec far = SPLAT8(0), far_rest = SPLAT8(0);
	int n = 0, level = 1 + read_few(s, last_odds(o, size, chroma, end, lw + lh), 3);
	for (;;) {
		if (level > 2)
			level = read_rest(s, more[rest >> 8 * w.i & 255]);
		now |= (uint64_t) level << 8 * w.i;
		items[n] = w.index << 8 | level;
		n += level != 0;
		if (w.i != w.stop) {
			w.i += w.way;
			w.index += w.way * w.slope;
		} else {
			if (!w.line)
				return n;
			w.line--;
			start_line(&w);
			const vec levels = wasm_i64x2_splat(now), most3 = wasm_u8x16_min(levels, SPLAT8(3)), zero = SPLAT8(0);
			const vec near = wasm_i8x16_add(most3, wasm_u64x2_shr(most3, 8)), next = wasm_u64x2_shr(levels, 8);
			const vec sum = wasm_u8x16_avgr(wasm_i8x16_add(near, far), zero);
			const vec rest_sum = wasm_u8x16_avgr(wasm_i8x16_add(wasm_i8x16_add(levels, next), far_rest), zero);
			odds = wasm_i64x2_extract_lane(wasm_i8x16_add(wasm_u8x16_min(sum, SPLAT8(4)), wasm_v128_load64_zero(first[smaller(w.line, 9)])), 0);
			rest = wasm_i64x2_extract_lane(wasm_i8x16_add(wasm_u8x16_min(rest_sum, SPLAT8(6)), wasm_v128_load64_zero(rest_odds[smaller(w.line, 3)])), 0);
			odds = w.line ? odds : 0;
			far = wasm_i8x16_add(near, wasm_u64x2_shr(most3, 16));
			far_rest = next;
			now = 0;
		}
		level = read_few(s, base[odds >> 8 * w.i & 255], 4);
	}
}

/* A vector whose bytes from n on are 255 */
INLINE vec
bytes_from(int n)
{
	return wasm_v128_not(first_bytes(limit(n, 0, 16)));
}

/* The odds for the levels of a diagonal, and for what comes on top of 3, by the
 * levels of the two diagonals before */
INLINE void
near_levels(uint8_t *odds, uint8_t *rest, const uint8_t *near, const uint8_t *far, const Walk *w, int taller)
{
	const int first = USUAL(w->line, 0), special = taller > 0 ? 11 : 16;
	for (int i = 0; i < 1 << w->least; i += 16) {
		const vec most3 = SPLAT8(3), zero = SPLAT8(0), a = wasm_v128_load(near + i), b = wasm_v128_load(near + i + 1);
		const vec c = wasm_v128_load(far + i), d = wasm_v128_load(far + i + 1), e = wasm_v128_load(far + i + 2);
		const vec sum = wasm_i8x16_add(wasm_i8x16_add(wasm_u8x16_min(a, most3), wasm_u8x16_min(b, most3)),
			wasm_i8x16_add(wasm_i8x16_add(wasm_u8x16_min(c, most3), wasm_u8x16_min(d, most3)), wasm_u8x16_min(e, most3)));
		const vec others = !taller ? zero : taller > 0 && w->square ? first_bytes(i ? 0 : 2) : bytes_from(w->line - 1 - i);
		const vec start = wasm_v128_bitselect(wasm_i8x16_splat(special), wasm_i8x16_splat(first), others);
		wasm_v128_store(odds + i, wasm_i8x16_add(wasm_u8x16_min(wasm_u8x16_avgr(sum, zero), SPLAT8(4)), start));
		const vec rest_sum = wasm_i8x16_add(wasm_i8x16_add(a, b), d);
		const vec rest_start = w->line < 3 && !i ? wasm_v128_load64_zero(rest_odds[w->line]) : SPLAT8(14);
		wasm_v128_store(rest + i, wasm_i8x16_add(wasm_u8x16_min(wasm_u8x16_avgr(rest_sum, zero), SPLAT8(6)), rest_start));
	}
	if (!w->line)
		odds[0] = 0;
}

/* The same for diagonals with up to 32 places. The levels of the last three are
 * in memory. */
STEP int
read_long(Symbols *symbols, struct LevelOdds *o, uint32_t *items, int end, int lw, int lh, int size, int chroma, int taller)
{
	Odds4 *const base = o->base[size][chroma], *const more = o->more[smaller(size, 3)][chroma];
	Symbols copy = *symbols, *const s = &copy;
	uint8_t levels[3][64] = { 0 }, odds[32], rest[32];
	Walk w;
	start_walk(&w, end, lw, lh);
	near_levels(odds, rest, levels[1], levels[2], &w, taller);
	int n = 0, level = 1 + read_few(s, last_odds(o, size, chroma, end, lw + lh), 3), now = 0;
	for (;;) {
		if (level > 2)
			level = read_rest(s, more[rest[w.i]]);
		levels[now][w.i] = level;
		items[n] = w.index << 8 | level;
		n += level != 0;
		if (w.i != w.stop) {
			w.i += w.way;
			w.index += w.way * w.slope;
		} else {
			if (!w.line)
				break;
			w.line--;
			start_line(&w);
			near_levels(odds, rest, levels[now], levels[now ? now - 1 : 2], &w, taller);
			now = now < 2 ? now + 1 : 0;
			wasm_v128_store(levels[now], SPLAT8(0));
			wasm_v128_store(levels[now] + 16, SPLAT8(0));
		}
		level = read_few(s, base[odds[w.i]], 4);
	}
	*symbols = copy;
	return n;
}

static int
up_to(int x, int most)
{
	return x < most ? x : most;
}

/* Transforms in only one direction have up to 16x16 coefficients, which are read
 * row by row or column by column. */
STEP int
read_lines(Symbols *s, struct LevelOdds *o, uint32_t *items, int end, int lw, int lh, int size, int chroma, int by_rows)
{
	enum { STRIDE = 16 + 4 };
	Odds4 *const base = o->base[size][chroma], *const more = o->more[smaller(size, 3)][chroma];
	/* One column after the other. Behind the last ones there are zeros. */
	uint8_t levels[STRIDE * STRIDE] = { 0 };
	int n = 0;
	for (int i = end - 1; i >= 0; i--) {
		const int line = i >> (by_rows ? lw : lh), at = i & ((1 << (by_rows ? lw : lh)) - 1);
		const int row = by_rows ? line : at, column = by_rows ? at : line, step = by_rows ? 1 : STRIDE;
		uint8_t *const p = levels + column * STRIDE + row;
		int level;
		if (i == end - 1) {
			level = 1 + read_few(s, last_odds(o, size, chroma, end, lw + lh), 3);
		} else {
			const int sum = up_to(p[1], 3) + up_to(p[STRIDE], 3) + up_to(p[2 * step], 3) + up_to(p[3 * step], 3) + up_to(p[4 * step], 3);
			level = read_few(s, base[up_to((sum + 1) >> 1, 4) + 26 + 5 * up_to(line, 2)], 4);
		}
		if (level > 2)
			level = read_rest(s, more[up_to((p[1] + p[STRIDE] + p[2 * step] + 1) >> 1, 6) + (!i ? 0 : !line ? 7 : 14)]);
		*p = level;
		items[n] = (column << lh | row) << 8 | level;
		n += level != 0;
	}
	return n;
}

/* ---- Values ---- */

/* What is above 14: first a zero for each bit after the first one. Returns -1
 * if there are too many. */
INLINE int
read_large(Symbols *s)
{
	int bits = 0;
	while (!read_bit(s))
		if (++bits == 20)
			return -1;
	return (1 << bits | read_bits(s, bits)) - 1;
}

/* How levels become values */
typedef struct {
	int16_t *values;
	const uint8_t *weights;
	int shift, most;
	/* The sum of all levels, and 1 if one of them was too large */
	int levels, wrong;
	/* The sum of all values without their signs, and all of their bits */
	int sum, bits;
} Scale;

/* The rest of a level after its sign, and its value */
INLINE void
put_value(Symbols *s, Scale *v, uint32_t *item, int negative, int step)
{
	const int index = *item >> 8;
	int level = *item & 255;
	if (level == 15) {
		const int rest = read_large(s);
		v->wrong |= rest < 0;
		level = (level + rest) & 0xfffff;
	}
	v->levels += level;
	const int factor = (step * v->weights[index] + 16) >> 5, value = ((uint32_t) level * factor & 0xffffff) >> v->shift;
	const int most = v->most + negative, inside = value < most ? value : most, result = negative ? -inside : inside;
	v->sum += inside;
	v->bits |= inside;
	v->values[index] = result;
	*item = (uint32_t) index << 20 | (result & 0xfffff);
}

/* Whether a cosine or sine transform in both directions can have lanes of 16 bits, see transforms.c. Usually, the sum of all
 * values is small enough. If not, each row still can be, and the sums in the columns are smaller after the shift. */
static int
fits_lanes(const uint32_t *items, int count, int sum, int lh, int shift)
{
	if (sum <= MOST_SUM)
		return 1;
	int rows[32] = { 0 }, most = 0;
	for (int i = 0; i < count; i++) {
		int *const row = rows + (items[i] >> 20 & ((1 << lh) - 1));
		*row += abs((int32_t) (items[i] << 12) >> 12);
		most = larger(most, *row);
	}
	return most <= MOST_SUM && sum >> shift <= MOST_SUM;
}

int
read_coefficients(Decoder *d, Tile *t, const Block *b, int plane, int x, int y, int tw, int th, Coefficients *c)
{
	const int chroma = plane > 0, half_w = chroma & d->sequence->half_w, half_h = chroma & d->sequence->half_h;
	uint8_t *const above = d->above_levels[plane] + x, *const left = d->left_levels[plane] + (y & ((SQUARE >> half_h) - 1));
	const vec top = wasm_v128_and(wasm_v128_load(above), first_bytes(1 << tw)), side = wasm_v128_and(wasm_v128_load(left), first_bytes(1 << th));
	const int size = (tw + th + 1) >> 1;
	c->end = 0;
	c->kind = DCT_DCT;
	int flags = 0;
	if (!read_flag(&t->symbols, t->levels.none[size][near_none(b, chroma, half_w, half_h, top, side, tw, th)])) {
		uint32_t *const items = d->items;
		struct LevelOdds *const o = &t->levels;
		const int lw = smaller(tw, 3) + 2, lh = smaller(th, 3) + 2;
		c->kind = chroma ? chroma_kind(d, b, x, y, tw, th) : read_kind(d, t, b, tw, th);
		const int end = c->end = read_end(t, size, chroma, lw + lh, c->kind >= V_DCT);
		int n = 0, all = 0;
		if (c->kind >= V_DCT)
			n = read_lines(&t->symbols, o, items, end, lw, lh, size, chroma, !((c->kind - V_DCT) & 1));
		else if (end > 36 && smaller(lw, lh) > 3)
			n = read_long(&t->symbols, o, items, end, lw, lh, size, chroma, th - tw);
		Symbols copy = t->symbols, *const s = &copy;
		if (!n)
			n = read_short(s, o, items, end, lw, lh, size, chroma, th - tw);
		c->count = n;
		Scale v = { d->values, d->same_weights, tw + th > 6 ? 2 : tw + th > 4, (1 << (d->sequence->bits + 7)) - 1, 0, 0, 0, 0 };
		if (c->kind < IDENTITY && d->weights[plane])
			v.weights = d->weights[plane] + weights_at[lw - 2][lh - 2];
		/* The last item can be the first coefficient. */
		if (items[n - 1] < 256) {
			const int negative = read_flag(s, o->dc_sign[chroma][near_sign(top, side)]);
			put_value(s, &v, &items[--n], negative, d->steps[plane][0]);
			flags = negative ? NEGATIVE : POSITIVE;
		}
		const int step = d->steps[plane][1];
		while (n) {
			all |= items[--n] >> 8;
			put_value(s, &v, &items[n], read_bit(s), step);
		}
		t->symbols = copy;
		if (v.wrong)
			return 422;
		/* The next power of two above all columns and rows */
		c->columns = all >> lh ? 2 << (31 - __builtin_clz(all >> lh)) : 1;
		c->rows = all & ((1 << lh) - 1) ? 2 << (31 - __builtin_clz(all & ((1 << lh) - 1))) : 1;
		d->largest_sum = larger(d->largest_sum, v.sum);
		c->small = c->kind < IDENTITY ? fits_lanes(items, c->count, v.sum, lh, shifts[th][tw]) : (c->kind == IDENTITY ? v.bits : v.sum) < MOST_VALUE;
		flags |= SOME | (v.levels > 3 ? LARGE : 0);
	}
	const vec bytes = wasm_i8x16_splat(flags);
	put_bytes(above, bytes, first_bytes(smaller(1 << tw, d->columns[chroma] - x)));
	put_bytes(left, bytes, first_bytes(smaller(1 << th, d->rows[chroma] - y)));
	return 0;
}
