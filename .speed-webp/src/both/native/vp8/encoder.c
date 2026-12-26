/* A VP8 key frame encoder for small pictures and animation frames. */
#include <math.h>
#include <stdlib.h>
#include "coder.h"
#include "block.h"
#include "../unseen.h"

enum { QUEUE = 32, MAX_PARTS = 8 };
static const uint16_t large_cost[4] = { 663, 919, 872, 919 };
static const uint16_t chroma_cost[4] = { 302, 984, 439, 642 };

/* ---- What belongs to a macroblock ---- */

/* What does not change after vp8_new() */
typedef struct {
	Matrix small, large, second, chroma;
	/* By the modes above and to the left. Four bits hold any mode. */
	int32_t submode_score[16][16][12] __attribute__((aligned(16)));
	int32_t large_score[4] __attribute__((aligned(16)));
	int32_t chroma_score[4] __attribute__((aligned(16)));
	/* Costs of the bits for the modes, and for having one for each block */
	unsigned large_bits[4], color_bits[4], small_bits;
	unsigned second_share;       /* what a cost of averages counts, in 1/256 */
	int penalty;                 /* of 4x4 modes */
	int quiet, quiet_chroma;     /* with smaller squared errors, all levels are zero */
} Settings;

/* The source of a macroblock in blocks of 4x4 samples, and the same with 16
 * bits for each of them */
typedef struct {
	vec luma[16], chroma[8];
	vec wide_luma[32], wide_chroma[16];
} Blocks;

/* The edges of the macroblock to the left */
typedef struct {
	/* Columns from bottom to top, then the corner */
	uint8_t y[24], u[16], v[16];
	uint8_t modes[4];
	unsigned set;                /* blocks with coefficients */
} Left;

/* Predictions of whole macroblocks, for a square of n * n blocks. */
typedef struct {
	vec column[8];     /* pixels above, repeated over the columns */
	vec row[4];        /* pixels to the left, repeated over the rows */
	vec corner, dc;
} Large;

/* What the steps of coding a macroblock leave for each other */
typedef struct {
	Large edges[3];              /* of Y, U and V */
	vec predicted[32];
	vec near[5][6];              /* the pixels of the blocks of brightness, and of those around them */
	/* The levels of 16 blocks of brightness, 4 of U, 4 of V, and those of the averages.
	 * Does any block of these four planes have others than zero? */
	vec levels[25][2];
	unsigned some[4];
	vec large[16][2];            /* the coefficients of the brightness with a single mode */
} Work;

typedef struct {
	const Settings *settings;
	uint32_t *tokens, *modes;    /* the next symbols */
	uint8_t *above_y, *above_u, *above_v, *above_modes;
	uint16_t *above_set;
	Left left;
	int last_column;
	Unseen unseen;               /* these squares have no levels */
	Blocks source;
	Matrix small, large, second, chroma;  /* the same as in the settings, but at a constant address */
	Work work;
} Macroblock;

/* ---- Variables which are only used during a call ---- */

/* How often each branch of the tree of coefficients is taken: a row with its 11
 * nodes for each type, band and context */
typedef struct {
	uint32_t zero, one;
} Tally;
typedef Tally Branches[4 * 8 * 3][11];
/* For each vector: 12 classes with more coefficients after them, 12 which
 * end the block. The vectors of the start: 2 * context + nonempty. */
typedef uint16_t Counts[BYTES][32];
enum {
	NODES = 4 * 8 * 3 * 11,
	HEADER_ENTRIES = 9 * NODES + 128,
	COLUMNS = 16384 / 16,        /* of macroblocks in the widest picture */
};
typedef struct {
	uint16_t entry[HEADER_ENTRIES];
	int n, parts;                /* where the number of partitions is */
} Header;

static Counts counts __attribute__((aligned(16)));
static Branches branches;
static TokenProbs probs;
static Header header;
static int ready;                /* the tables are complete */
/* The macroblock that is being coded. At a constant address, most of its parts need no
 * check of their bounds. */
static Macroblock current __attribute__((aligned(16)));
/* The colors of a macroblock, with those right around it: the first ones are above and to the left. There is zero
 * where nobody sees anything, or where nobody needs to know it. For a macroblock at the edge of the picture, the
 * alpha of its pixels and of those right around it, with zero behind the edge */
static struct {
	uint8_t u[10][16], v[10][16];
	uint8_t alpha[18][32];
} around __attribute__((aligned(16)));

#define VP8_VARIABLES , whole(rows), whole(row_bits), whole(mode_vecs), whole(submode_cost), whole(ending_row), \
	whole(&current), whole(&around), whole(&lanes), whole(counts), whole(branches), whole(probs), whole(&header), ready
#include "encoder.h"
_Static_assert(QUEUE == VP8_QUEUE && PARTITIONS == QUEUE * (MAX_PARTS + 1) && COLUMNS * 16 > VP8_SIDE, "these belong together");

/* ---- The encoder ---- */

typedef struct {
	int width, height;
	uint32_t rows, macroblocks, skipped;
	uint32_t early;              /* rows which are coded already */
	uint32_t symbols;            /* of all coefficients */
	int part_bits;               /* of the number of partitions for them */
	int first;                   /* the first one of these */
	Place runs;                  /* an array with the coefficients of each row */
	Run modes;
} Frame;

/* The edges of the row above */
typedef struct {
	uint8_t y[16 * COLUMNS], u[8 * COLUMNS], v[8 * COLUMNS], modes[4 * COLUMNS];
	uint16_t set[COLUMNS];       /* blocks with coefficients */
} Above;

struct Vp8 {
	Settings settings;
	Vp8Tuning tuning;
	int filter;

	Output tokens, modes;        /* symbols */
	size_t symbols;              /* tokens which are not coded yet */
	Frame frames[QUEUE];
	int count, coded, begun;

	/* The coefficients of all frames, then their modes */
	Partition list[PARTITIONS];
	int parts;                   /* how many of these are for coefficients */
	int skip;                    /* the probability of a macroblock with coefficients */
	/* The start of the mode partitions. In a batch, it depends only on the number of
	 * partitions, and this one is for these bits. */
	int head_bits;
	Coder prefix;
	uint8_t head[SINGLE_BYTES(HEADER_ENTRIES)];
	size_t head_size;
	Vectors vectors __attribute__((aligned(16)));

	Above above;                 /* vp8_new() doesn't clear this */
};
#ifdef CBMC
const size_t vp8_bytes = sizeof(Vp8);
#endif
#define ENCODER(v) object(v, sizeof(Vp8))

/* Estimated costs have this unit for a squared error of 1 in a sample. Coefficients have two fractional bits, and
 * their squares have it, too. */
enum { COST_UNIT = 64 };

/* ---- Quantizers ---- */

static int
clamp(int x, int low, int high)
{
	return x < low ? low : x > high ? high : x;
}

/* From 0 to 2^24 */
static int
whole_number(float x)
PROMISE(needs(1) writes() gives(returned >= 0 && returned <= 1 << 24))
{
	return x > 0 ? x < 1 << 24 ? (int) x : 1 << 24 : 0;
}

static vec
dc_then_ac(int dc, int ac)
{
	return wasm_i16x8_replace_lane(wasm_i16x8_splat(ac), 0, dc);
}

/* scale is the scale of the transform output, relative to the format. */
static void
set_matrix(Matrix *m, int dc, int ac, int scale, float dead_dc, float dead_ac)
PROMISE(
	needs(object(m, sizeof(Matrix)) && dc >= 4 && dc <= 1000 && ac >= 4 && ac <= 1000 && scale >= 1 && scale <= 4)
	writes(*m)
)
{
	m->step[0] = dc_then_ac(dc, ac);
	m->step[1] = wasm_i16x8_splat(ac);
	const int inverse_ac = (32768 + scale * ac / 2) / (scale * ac);
	m->inverse[0] = dc_then_ac((32768 + scale * dc / 2) / (scale * dc), inverse_ac);
	m->inverse[1] = wasm_i16x8_splat(inverse_ac);
	const int offset = whole_number(dead_ac * scale * ac + 0.5f);
	m->dead[0] = dc_then_ac(whole_number(dead_dc * scale * dc + 0.5f), offset);
	m->dead[1] = wasm_i16x8_splat(offset);
	m->least[0] = m->least[1] = wasm_i32x4_splat(0);
	/* With these limits and prices, public pictures had the smallest files at the same quality. */
	const float step = scale * ac;
	const int limit = whole_number(0.63f * step);
	m->limit[0] = dc_then_ac(whole_number(0.5f * scale * dc), limit);
	m->limit[1] = wasm_i16x8_splat(limit);
	m->price = whole_number(0.25f / 8 * step * step);
	m->slope = whole_number(0.15f * step + 0.5f);
}

/* Short waves are hard to see, and their levels cost the most bits. So a wave needs to be
 * stronger for a level if it is shorter. A mean always gets the nearest level. */
static void
set_least(Matrix *m, int ac, int scale, float least, float slope)
PROMISE(
	needs(object(m, sizeof(Matrix)) && ac >= 4 && ac <= 1000 && scale >= 1 && scale <= 4)
	writes(*m)
)
{
	/* The number of half waves from left to right plus from top to bottom, in the order of forward() */
	static const uint8_t WAVES[16] = { 0, 1, 1, 2, 2, 3, 3, 4, 2, 3, 3, 4, 4, 5, 5, 6 };
	int16_t strength[16];
	for (int i = 0; i < 16; i++)
	COUNTS(i, 16, whole(strength))
		strength[i] = WAVES[i] ? whole_number(scale * ac * (least + slope * (WAVES[i] - 1))) & 0x7fff : 0;
	m->least[0] = wasm_v128_load(strength);
	m->least[1] = wasm_v128_load(strength + 8);
}

static float
quantizer_scale(int quality)
{
	const float q = quality / 100.f;
	return cbrtf(q < 0.75f ? q * (2.f / 3) : 2 * q - 1);
}

void
vp8_tuning(Vp8Tuning *t, int quality)
{
	/* Errors of means make edges between blocks, which are easy to see. So their steps are much finer than
	 * usual. This pays for slightly coarser waves, except for the best qualities. */
	const int place = clamp((int) (127 * (1 - quantizer_scale(quality))), 0, 127);
	const int coarser = place < 9 ? 0 : place < 13 ? 1 : 2;
	*t = (Vp8Tuning) {
		.step = clamp(place + coarser, 0, 127),
		.mean = -15, .second = -8, .chroma_mean = -15,
		.dead_dc = 0, .dead_ac = 0.05f, .dead_chroma = 0.03f,
		.least = 0.55f, .least_slope = 0.08f,
		.filter = -1,
		.mode_weight = 75, .chroma_weight = 85,
		.submode_weight = 0.025f, .split_penalty = 800 / 256.f,
		.symbols = 1 << 20,
	};
}

/* The scores of the 4x4 modes for two neighbours, from their costs in bits */
static void
submode_scores(int32_t score[12], const uint16_t cost[SUBMODES], float weight)
PROMISE(
	needs(object(score, 12 * sizeof(int32_t)) && object(cost, SUBMODES * sizeof(uint16_t)))
	writes(whole(score))
)
{
	for (int mode = 0; mode < SUBMODES; mode++)
	COUNTS(mode, SUBMODES, whole(score))
		score[mode] = whole_number(cost[mode] * weight / 256 + 0.5f) << 4 | mode;
	score[10] = score[11] = 1 << 30;
}

static void
set_scores(Settings *s, const Vp8Tuning *t, int ac)
PROMISE(
	needs(object(s, sizeof(Settings)) && object(t, sizeof(Vp8Tuning)) && ac >= 4 && ac <= 284)
	writes(*s)
)
{
	const float bit = t->submode_weight * ac * ac;
	const int one = 145; /* the fixed probability of having a mode for each block, in 1/256 */
	for (int above = 0; above < SUBMODES; above++)
	COUNTS(above, SUBMODES, whole(s))
		for (int left = 0; left < SUBMODES; left++)
		COUNTS(left, SUBMODES, whole(s))
			submode_scores(s->submode_score[above][left], submode_cost[above][left], bit);
	for (int i = 0; i < 4; i++)
	COUNTS(i, 4, whole(s))
	{
		s->large_score[i] = whole_number(large_cost[i] * t->mode_weight / 256);
		s->chroma_score[i] = whole_number(chroma_cost[i] * t->chroma_weight / 256);
		s->large_bits[i] = whole_number((large_cost[i] + vp8_bit_cost[255 - one]) * bit * (COST_UNIT / 256.f));
		s->color_bits[i] = whole_number(chroma_cost[i] * bit * (COST_UNIT / 256.f));
	}
	s->small_bits = whole_number(vp8_bit_cost[one] * bit * (COST_UNIT / 256.f));
}

/* A lower bound for the squared error of a square that has a level other than zero. With this error,
 * no coefficient is larger than `scale` times its root. The transforms are precise to two units. */
static float
least_error(const Matrix *q, float scale)
PROMISE(needs(object(q, sizeof(Matrix))) writes())
{
	const float mean = (1 << 14) / (float) wasm_i16x8_extract_lane(q->inverse[0], 0) + wasm_i16x8_extract_lane(q->dead[0], 0) - 2;
	const float wave = (1 << 14) / (float) wasm_i16x8_extract_lane(q->inverse[1], 0) + wasm_i16x8_extract_lane(q->dead[1], 0) - 2;
	const float least = (mean < wave ? mean : wave) / scale;
	return least > 0 ? least * least : 0;
}

static void
set_quantizers(Vp8 *v)
PROMISE(
	needs(ENCODER(v))
	writes(v->settings, v->tuning, v->filter)
)
{
	Vp8Tuning *const t = &v->tuning;
	Settings *const s = &v->settings;
	t->step = clamp(t->step, 0, 127);
	t->mean = clamp(t->mean, -15, 15);
	t->second = clamp(t->second, -15, 15);
	t->chroma_mean = clamp(t->chroma_mean, -15, 15);
	const int dc = vp8_dc_steps[clamp(t->step + t->mean, 0, 127)], ac = vp8_ac_steps[t->step];
	set_scores(s, t, ac);
	set_matrix(&s->small, dc, ac, 4, t->dead_dc, t->dead_ac);
	set_least(&s->small, ac, 4, t->least, t->least_slope);
	s->large = s->small;
	s->large.inverse[0] = wasm_i16x8_replace_lane(s->large.inverse[0], 0, 0);
	s->large.step[0] = wasm_i16x8_replace_lane(s->large.step[0], 0, 0);
	const int place = clamp(t->step + t->second, 0, 127), second_ac = vp8_ac_steps[place] * 155 / 100;
	const int wide = second_ac < 8 ? 8 : second_ac;
	set_matrix(&s->second, 2 * vp8_dc_steps[place], wide, 1, t->dead_dc, t->dead_dc);
	s->second_share = whole_number(256.f * (4 * ac) * (4 * ac) / (wide * wide)); /* A level costs the same in both. */
	set_matrix(&s->chroma, vp8_dc_steps[clamp(t->step + t->chroma_mean, 0, 117)], ac, 4,
		t->dead_chroma, t->dead_chroma);
	s->penalty = whole_number(t->split_penalty * ac * ac);
	const float waves = least_error(&s->small, 8), means = least_error(&s->second, 4);
	s->quiet = whole_number(waves < means ? waves : means);
	s->quiet_chroma = whole_number(least_error(&s->chroma, 8));
	/* Level 40 of libwebp, for a single segment */
	const int level = (ac >> 2) * 200 / 256;
	v->filter = t->filter >= 0 ? t->filter : level < 2 ? 0 : level > 63 ? 63 : level;
}

/* ---- Memory ---- */

static void
drop_bytes(Partition *p)
PROMISE(needs(object(p, sizeof(Partition))) writes(pointer(p->bytes), heap))
{
	if (p->bytes)
		free(piece_at(p->bytes));
	p->bytes = NULL;
}

/* Forget all pictures. The memory for symbols stays. */
static void
empty_queue(Vp8 *v)
PROMISE(needs(ENCODER(v)) writes(whole(v), heap))
{
	for (int i = 0; i < PARTITIONS; i++)
	COUNTS(i, PARTITIONS, whole(v), heap)
		drop_bytes(&v->list[i]);
	output_rewind(&v->tokens);
	output_rewind(&v->modes);
	v->symbols = 0;
	v->count = v->coded = v->begun = 0;
}

Vp8 *
vp8_new(const Vp8Tuning *t)
{
	if (!ready) {
		symbol_tables();
		block_tables();
		ready = 1;
	}
	Vp8 *const v = aligned_alloc(16, sizeof(*v));
	if (!v)
		return NULL;
	/* add_picture() begins with the row above. */
	memset(v, 0, offsetof(Vp8, above));
	v->tuning = *t;
	set_quantizers(v);
	return v;
}

void
vp8_free(Vp8 *v)
{
	if (!v)
		return;
	empty_queue(v);
	output_clear(&v->tokens);
	output_clear(&v->modes);
	free(v);
}

/* ---- Source pixels ---- */

INLINE void
columns_of(vec r0, vec r1, vec r2, vec r3, vec out[4])
{
	const vec a = zip_low8(r0, r1), b = zip_high8(r0, r1);
	const vec c = zip_low8(r2, r3), d = zip_high8(r2, r3);
	out[0] = zip_low16(a, c);
	out[1] = zip_high16(a, c);
	out[2] = zip_low16(b, d);
	out[3] = zip_high16(b, d);
}

INLINE vec
add_neighbours(vec a, vec b)
{
	return wasm_i16x8_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

INLINE vec
weigh(vec br, vec ga, vec k_br, vec k_ga, int shift)
{
	return wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_dot_i16x8(br, k_br), wasm_i32x4_dot_i16x8(ga, k_ga)), shift);
}

INLINE void
widen_light(Blocks *b)
{
	for (int i = 0; i < 16; i++) {
		b->wide_luma[2 * i] = wasm_u16x8_extend_low_u8x16(b->luma[i]);
		b->wide_luma[2 * i + 1] = wasm_u16x8_extend_high_u8x16(b->luma[i]);
	}
}

INLINE void
widen_colors(Blocks *b)
{
	for (int i = 0; i < 8; i++) {
		b->wide_chroma[2 * i] = wasm_u16x8_extend_low_u8x16(b->chroma[i]);
		b->wide_chroma[2 * i + 1] = wasm_u16x8_extend_high_u8x16(b->chroma[i]);
	}
}

/* The blocks of a macroblock from its rows. Those for colors have eight bytes for each
 * of them. */
INLINE void
store_light(Blocks *b, const vec row[16])
{
	for (int y = 0; y < 16; y += 4)
		columns_of(row[y], row[y + 1], row[y + 2], row[y + 3], b->luma + y);
	widen_light(b);
}

INLINE void
store_colors(Blocks *b, const vec color[8])
{
	for (int y = 0; y < 2; y++) {
		vec c[4];
		columns_of(color[4 * y], color[4 * y + 1], color[4 * y + 2], color[4 * y + 3], c);
		b->chroma[2 * y] = c[0];
		b->chroma[2 * y + 1] = c[1];
		b->chroma[4 + 2 * y] = c[2];
		b->chroma[4 + 2 * y + 1] = c[3];
	}
	widen_colors(b);
}

/* BT.601 with video range. Opaque alpha supplies the constant terms.
 * Chroma is the plain average of four pixels. */
STEP void
import_pixels(Blocks *b, const uint8_t *p, int stride)
PROMISE(
	needs(object(b, sizeof(Blocks)) && stride >= 0 && stride <= 1 << 16 && object(p, 15 * stride + 64))
	writes(*b)
)
{
	const vec even = SPLAT16(0xff);
	const vec y_br = PAIR16(3208, 8414), y_ga = PAIR16(16520, 2120);
	const vec u_br = PAIR16(14392, -4857), u_ga = PAIR16(-9535, 16512);
	const vec v_br = PAIR16(-2340, 14392), v_ga = PAIR16(-12052, 16512);
	vec row[16], color[8];
	for (int y = 0; y < 16; y += 2) {
		const uint8_t *const first = p + y * stride, *const second = first + stride;
		vec br[4], ga[4], light[2][4];
		for (int i = 0; i < 4; i++) {
			const vec a = wasm_v128_load(first + 16 * i), b = wasm_v128_load(second + 16 * i);
			const vec a_br = wasm_v128_and(a, even), a_ga = wasm_u16x8_shr(a, 8);
			const vec b_br = wasm_v128_and(b, even), b_ga = wasm_u16x8_shr(b, 8);
			light[0][i] = weigh(a_br, a_ga, y_br, y_ga, 15);
			light[1][i] = weigh(b_br, b_ga, y_br, y_ga, 15);
			br[i] = wasm_i16x8_add(a_br, b_br);
			ga[i] = wasm_i16x8_add(a_ga, b_ga);
		}
		for (int i = 0; i < 2; i++)
			row[y + i] = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(light[i][0], light[i][1]),
				wasm_i16x8_narrow_i32x4(light[i][2], light[i][3]));
		const vec br0 = add_neighbours(br[0], br[1]), br1 = add_neighbours(br[2], br[3]);
		const vec ga0 = add_neighbours(ga[0], ga[1]), ga1 = add_neighbours(ga[2], ga[3]);
		color[y / 2] = wasm_u8x16_narrow_i16x8(
			wasm_i16x8_narrow_i32x4(weigh(br0, ga0, u_br, u_ga, 17), weigh(br1, ga1, u_br, u_ga, 17)),
			wasm_i16x8_narrow_i32x4(weigh(br0, ga0, v_br, v_ga, 17), weigh(br1, ga1, v_br, v_ga, 17)));
	}
	store_light(b, row);
	store_colors(b, color);
}

/* The colors of a macroblock from planes */
STEP void
import_colors(Blocks *b, const uint8_t *u, const uint8_t *v, int stride)
PROMISE(
	needs(object(b, sizeof(Blocks)) && stride >= 0 && stride <= 1 << 16)
	needs(object(u, 7 * (stride / 2) + 8) && object(v, 7 * (stride / 2) + 8))
	writes(*b)
)
{
	for (int i = 0; i < 2; i++) {
		vec row[4], c[4];
		for (int k = 0; k < 4; k++) {
			const int at = (4 * i + k) * (stride / 2);
			row[k] = wasm_v128_load64_lane(v + at, wasm_v128_load64_zero(u + at), 1);
		}
		columns_of(row[0], row[1], row[2], row[3], c);
		b->chroma[2 * i] = c[0];
		b->chroma[2 * i + 1] = c[1];
		b->chroma[4 + 2 * i] = c[2];
		b->chroma[4 + 2 * i + 1] = c[3];
	}
	widen_colors(b);
}

/* All of it */
STEP void
import_planes(Blocks *b, const uint8_t *y, const uint8_t *u, const uint8_t *v, int stride)
PROMISE(
	needs(object(b, sizeof(Blocks)) && stride >= 0 && stride <= 1 << 16 && object(y, 15 * stride + 16))
	needs(object(u, 7 * (stride / 2) + 8) && object(v, 7 * (stride / 2) + 8))
	writes(*b)
)
{
	for (int i = 0; i < 4; i++) {
		const uint8_t *const row = y + 4 * i * stride;
		columns_of(wasm_v128_load(row), wasm_v128_load(row + stride), wasm_v128_load(row + 2 * stride),
			wasm_v128_load(row + 3 * stride), b->luma + 4 * i);
	}
	widen_light(b);
	import_colors(b, u, v, stride);
}

/* Copy a block, repeating the last row and column of the picture. */
static void
copy_edge_pixels(uint32_t out[256], const uint8_t *p, int stride, int w, int h)
PROMISE(
	needs(w >= 1 && w <= 16 && h >= 1 && h <= 16 && stride >= 0 && stride <= 1 << 16)
	needs(object(out, 256 * sizeof(uint32_t)) && object(p, stride * (h - 1) + 4 * w))
	writes(whole(out))
)
{
	for (int y = 0; y < 16; y++)
	COUNTS(y, 16, whole(out))
	{
		const uint32_t *row = (const uint32_t *) (p + (y < h ? y : h - 1) * stride);
		for (int x = 0; x < 16; x++)
		COUNTS(x, 16, whole(out))
			out[16 * y + x] = row[x < w ? x : w - 1];
	}
}

/* The same for a plane: `side` rows and columns of it, with this distance in
 * `out` */
static void
copy_edge_values(uint8_t *out, int side, const uint8_t *p, int stride, int w, int h)
PROMISE(
	needs((side == 8 || side == 16) && w >= 1 && w <= side && h >= 1 && h <= side && stride >= 0 && stride <= 1 << 16)
	needs(object(out, side * side) && object(p, stride * (h - 1) + w))
	writes(whole(out))
)
{
	for (int y = 0; y < side; y++)
	COUNTS(y, side, whole(out))
	{
		const uint8_t *const row = p + (y < h ? y : h - 1) * stride;
		for (int x = 0; x < side; x++)
		COUNTS(x, side, whole(out))
			out[side * y + x] = row[x < w ? x : w - 1];
	}
}

INLINE vec
sum_quarters(vec top, vec bottom)
{
	const vec a = wasm_u32x4_extadd_pairwise_u16x8(top), b = wasm_u32x4_extadd_pairwise_u16x8(bottom);
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

INLINE vec
sum_lanes(vec x)
{
	x = wasm_i32x4_add(x, wasm_i32x4_shuffle(x, x, 2, 3, 0, 1));
	return wasm_i32x4_add(x, wasm_i32x4_shuffle(x, x, 1, 0, 3, 2));
}

/* sum / number for each quarter, or for all of them where there is no number */
INLINE vec
quarter_means(vec sum, vec number)
{
	const vec none = wasm_i32x4_eq(number, wasm_i32x4_splat(0));
	const vec s = wasm_v128_bitselect(sum_lanes(sum), sum, none), n = wasm_v128_bitselect(sum_lanes(number), number, none);
	return wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(wasm_f32x4_div(wasm_f32x4_convert_i32x4(s), wasm_f32x4_convert_i32x4(n)),
		wasm_f32x4_splat(.5f)));
}

/* ---- Pictures with transparent parts ---- */

/* Add four pixels to the sums of a color. Each one counts by its opacity in 32 steps, and the sum
 * of alpha gets 255 for each step. Returns the pixels as if they were opaque. */
typedef struct {
	vec br, ga;
} Shares;
INLINE Shares
add_shares(Shares *sum, vec c, vec *transparent)
{
	const vec c_br = wasm_v128_and(c, SPLAT16(0xff)), c_ga = wasm_u16x8_shr(c, 8);
	const vec share = wasm_u32x4_shr(wasm_i16x8_add(c_ga, PAIR16(0, 7)), 19);
	const vec shares = wasm_v128_or(share, wasm_i32x4_shl(share, 16)), c_g1 = wasm_v128_or(c_ga, PAIR16(0, 255));
	*transparent = wasm_i32x4_eq(share, wasm_i32x4_splat(0));
	sum->br = wasm_i16x8_add(sum->br, wasm_i16x8_mul(c_br, shares));
	sum->ga = wasm_i16x8_add(sum->ga, wasm_i16x8_mul(c_g1, shares));
	return (Shares) { c_br, c_g1 };
}

/* Four colors of 2 x 2 pixels from their sums, or zero, which no color is */
typedef struct {
	vec u, v;
} Colors;
INLINE Colors
colors_of(vec s_br, vec s_ga)
{
	const vec zero = wasm_i32x4_splat(0), all = wasm_u32x4_shr(s_ga, 16);
	const vec scale = wasm_f32x4_div(SPLATF(4.f * 255), wasm_f32x4_convert_i32x4(all));
	const vec start = wasm_v128_andnot(SPLAT32(4 * 255 * 16512), wasm_i32x4_eq(all, zero));
	const vec u = wasm_i32x4_add(wasm_i32x4_dot_i16x8(s_br, PAIR16(14392, -4857)), wasm_i32x4_dot_i16x8(s_ga, PAIR16(-9535, 0)));
	const vec v = wasm_i32x4_add(wasm_i32x4_dot_i16x8(s_br, PAIR16(-2340, 14392)), wasm_i32x4_dot_i16x8(s_ga, PAIR16(-12052, 0)));
	return (Colors) {
		wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(u), scale)), start), 17),
		wasm_i32x4_shr(wasm_i32x4_add(wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(v), scale)), start), 17),
	};
}

/* The rows of a macroblock. Transparent pixels are zero. */
STEP void
clear_rows(const uint8_t *p, int stride, vec row[16], vec color[8])
PROMISE(
	needs(stride >= 0 && stride <= 1 << 16 && object(p, 15 * stride + 64) && object(row, 16 * sizeof(vec)) && object(color, 8 * sizeof(vec)))
	writes(whole(row), whole(color))
)
{
	const vec zero = wasm_i32x4_splat(0), y_br = PAIR16(3208, 8414), y_ga = PAIR16(16520, 2120);
	for (int y = 0; y < 16; y += 2) {
		Shares sum[4];
		vec light[2][4];
		for (int i = 0; i < 4; i++) {
			sum[i] = (Shares) { zero, zero };
			for (int k = 0; k < 2; k++) {
				vec transparent;
				const Shares c = add_shares(&sum[i], wasm_v128_load(p + (y + k) * stride + 16 * i), &transparent);
				light[k][i] = wasm_v128_andnot(weigh(c.br, c.ga, y_br, y_ga, 15), transparent);
			}
		}
		for (int k = 0; k < 2; k++)
			row[y + k] = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(light[k][0], light[k][1]),
				wasm_i16x8_narrow_i32x4(light[k][2], light[k][3]));
		const Colors c0 = colors_of(add_neighbours(sum[0].br, sum[1].br), add_neighbours(sum[0].ga, sum[1].ga));
		const Colors c1 = colors_of(add_neighbours(sum[2].br, sum[3].br), add_neighbours(sum[2].ga, sum[3].ga));
		color[y / 2] = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(c0.u, c1.u), wasm_i16x8_narrow_i32x4(c0.v, c1.v));
	}
}

/* How much three groups of 2 x 2 pixels count for each of eight samples in the group between them: with
 * their alpha in one row of the 4 x 4 pixels around it. The row begins one pixel before the first group. */
typedef struct {
	vec left, middle, right;     /* 16 bits */
} Weights;

INLINE Weights
weights_of(const uint8_t *row)
{
	const vec a = wasm_v128_load(row), b = wasm_v128_load(row + 2), low = SPLAT16(0xff);
	return (Weights) { wasm_v128_and(a, low), wasm_i16x8_add(wasm_u16x8_shr(a, 8), wasm_v128_and(b, low)), wasm_u16x8_shr(b, 8) };
}

/* Two weights for each of eight samples */
typedef struct {
	vec low, high;
} Pairs;

INLINE Pairs
pairs_of(vec a, vec b)
{
	return (Pairs) { zip_low16(a, b), zip_high16(a, b) };
}

/* Add the products with two colors for each sample. */
INLINE void
add_products(vec sum[2], const Pairs *weights, vec colors)
{
	sum[0] = wasm_i32x4_add(sum[0], wasm_i32x4_dot_i16x8(weights->low, wasm_u16x8_extend_low_u8x16(colors)));
	sum[1] = wasm_i32x4_add(sum[1], wasm_i32x4_dot_i16x8(weights->high, wasm_u16x8_extend_high_u8x16(colors)));
}

/* The means of one component. c has its values above, beside and below the samples, from the group to the
 * left of the first sample on. The weights are those above, beside, below, and to the right in both of these. */
INLINE vec
mean_of(const vec c[3], const Pairs weights[4], const vec part[2])
{
	vec sum[2] = { wasm_i32x4_splat(0), wasm_i32x4_splat(0) };
	add_products(sum, &weights[0], wasm_i8x16_shuffle(c[0], c[0], 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8));
	add_products(sum, &weights[1], wasm_i8x16_shuffle(c[1], c[1], 0, 2, 1, 3, 2, 4, 3, 5, 4, 6, 5, 7, 6, 8, 7, 9));
	add_products(sum, &weights[2], wasm_i8x16_shuffle(c[2], c[2], 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8));
	add_products(sum, &weights[3], wasm_i8x16_shuffle(c[0], c[2], 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23, 8, 24, 9, 25));
	for (int i = 0; i < 2; i++)
		sum[i] = wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(sum[i]), part[i]), SPLATF(.5f)));
	return wasm_i16x8_narrow_i32x4(sum[0], sum[1]);
}

/* A transparent sample of the colors gets into the 4 x 4 pixels around it. If somebody sees any of these, it is
 * the mean of their colors, weighted by alpha. For the others, this gives zero. The weights add up to
 * 3060 at most, so the mean is one of the nearest numbers. Both rows of the group itself are in `own`. */
INLINE vec
mean_colors(const Weights *up, const Weights *own, const Weights *down, const vec u[3], const vec v[3])
{
	const vec all = wasm_i16x8_add(wasm_i16x8_add(wasm_i16x8_add(up->left, up->middle), wasm_i16x8_add(up->right, own->left)),
		wasm_i16x8_add(wasm_i16x8_add(own->right, down->left), wasm_i16x8_add(down->middle, down->right)));
	if (!wasm_v128_any_true(all))
		return all;
	const vec part[2] = { wasm_f32x4_div(SPLATF(1.f), wasm_f32x4_convert_i32x4(wasm_u32x4_extend_low_u16x8(all))),
		wasm_f32x4_div(SPLATF(1.f), wasm_f32x4_convert_i32x4(wasm_u32x4_extend_high_u16x8(all))) };
	const Pairs weights[4] = { pairs_of(up->left, up->middle), pairs_of(own->left, own->right), pairs_of(down->left, down->middle),
		pairs_of(up->right, down->right) };
	return wasm_u8x16_narrow_i16x8(mean_of(u, weights, part), mean_of(v, weights, part));
}

/* The blocks of brightness of such a macroblock. All zeros take the mean of their quarter, or of the
 * macroblock if a quarter only has zeros. */
INLINE void
store_clear_light(Blocks *b, vec row[16])
{
	const vec zero = wasm_i32x4_splat(0);
	vec light[2] = { zero, zero }, dark[2] = { zero, zero }, none[16];
	for (int y = 0; y < 16; y++) {
		none[y] = wasm_i8x16_eq(row[y], zero);
		light[y / 8] = wasm_i16x8_add(light[y / 8], wasm_u16x8_extadd_pairwise_u8x16(row[y]));
		dark[y / 8] = wasm_i8x16_sub(dark[y / 8], none[y]);
	}
	const vec means = quarter_means(sum_quarters(light[0], light[1]), wasm_i32x4_sub(wasm_i32x4_splat(64),
		sum_quarters(wasm_u16x8_extadd_pairwise_u8x16(dark[0]), wasm_u16x8_extadd_pairwise_u8x16(dark[1]))));
	for (int y = 0; y < 16; y += 8) {
		const vec fill = y ? wasm_i8x16_shuffle(means, means, 8, 8, 8, 8, 8, 8, 8, 8, 12, 12, 12, 12, 12, 12, 12, 12) :
			wasm_i8x16_shuffle(means, means, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4);
		for (int i = 0; i < 8; i++)
			row[y + i] = wasm_v128_or(row[y + i], wasm_v128_and(fill, none[y + i]));
	}
	store_light(b, row);
}

/* The same for the colors */
INLINE void
store_clear_colors(Blocks *b, vec color[8])
{
	const vec zero = wasm_i32x4_splat(0);
	vec colors[2] = { zero, zero }, without[2] = { zero, zero }, none[8];
	for (int y = 0; y < 8; y++) {
		none[y] = wasm_i8x16_eq(color[y], zero);
		colors[y / 4] = wasm_i16x8_add(colors[y / 4], wasm_u16x8_extadd_pairwise_u8x16(color[y]));
		without[y / 4] = wasm_i8x16_sub(without[y / 4], none[y]);
	}
	const vec c0 = wasm_u32x4_extadd_pairwise_u16x8(colors[0]), c1 = wasm_u32x4_extadd_pairwise_u16x8(colors[1]);
	const vec w0 = wasm_u32x4_extadd_pairwise_u16x8(wasm_u16x8_extadd_pairwise_u8x16(without[0]));
	const vec w1 = wasm_u32x4_extadd_pairwise_u16x8(wasm_u16x8_extadd_pairwise_u8x16(without[1]));
	const vec number = wasm_i32x4_sub(wasm_i32x4_splat(16), low_halves(w0, w1));
	const vec us = quarter_means(low_halves(c0, c1), number), vs = quarter_means(high_halves(c0, c1), number);
	for (int y = 0; y < 8; y += 4) {
		const vec fill = y ? wasm_i8x16_shuffle(us, vs, 8, 8, 8, 8, 12, 12, 12, 12, 24, 24, 24, 24, 28, 28, 28, 28) :
			wasm_i8x16_shuffle(us, vs, 0, 0, 0, 0, 4, 4, 4, 4, 16, 16, 16, 16, 20, 20, 20, 20);
		for (int i = 0; i < 4; i++)
			color[y + i] = wasm_v128_or(color[y + i], wasm_v128_and(fill, none[y + i]));
	}
	store_colors(b, color);
}

/* ---- Pictures ---- */

typedef struct {
	const uint8_t *bgra, *alpha;
	const uint8_t *y, *u, *v;    /* instead of the pixels */
	int complete;                /* the planes consist of whole macroblocks */
	int moving;                  /* a frame of an animation */
	const Unseen *unseen;        /* for each macroblock, or NULL */
	size_t macroblocks;          /* how many of these there are */
	int stride, width, height;
	size_t bytes;                /* of the pixels, or of the brightness */
	size_t colors;               /* of U, and of V */
	size_t alpha_bytes;
} Picture;

/* What a proof has to know about a picture */
#define PICTURE(s) (object(s, sizeof(Picture)) && VP8_SIZES((s)->width, (s)->height) && \
	(s)->macroblocks <= 1 << 20 && \
	((s)->unseen == NULL || object((s)->unseen, sizeof(Unseen) * (s)->macroblocks)) && (s)->stride <= 1 << 16 && ((s)->y ? \
	(s)->stride % 16 == 0 && (s)->stride >= ((s)->complete ? ((s)->width + 15) & ~15 : (s)->width) && (s)->bytes <= 1 << 30 && \
	object((s)->y, (s)->bytes) && object((s)->u, (s)->colors) && object((s)->v, (s)->colors) : \
	(s)->stride >= 4 * (s)->width && object((s)->bgra, (s)->bytes) && \
	((s)->alpha == NULL || object((s)->alpha, (s)->alpha_bytes))))

/* The source of a row of macroblocks: up to 16 rows of pixels, or planes */
typedef struct {
	const uint8_t *bgra, *alpha; /* alpha is NULL if all pixels are opaque. */
	const uint8_t *y, *u, *v;
	const Unseen *unseen;        /* for each macroblock, or NULL */
	int complete;                /* the planes have all values of the last macroblock */
	int moving;
	int stride, width, height;
	int above, below;            /* so many more rows of pixels before and behind these are there: up to 2 */
} Strip;
#define STRIP_ROWS(s) ((s)->above + (s)->height + (s)->below)
#define STRIP_PLANES(s, rows, columns) ((s)->stride % 16 == 0 && object((s)->y, (s)->stride * ((rows) - 1) + (columns)) && \
	object((s)->u, VP8_COLORS((s)->stride, columns, rows)) && object((s)->v, VP8_COLORS((s)->stride, columns, rows)))
#define STRIP(s) (object(s, sizeof(Strip)) && (s)->width >= 1 && (s)->width <= VP8_SIDE && (s)->height >= 1 && (s)->height <= 16 && \
	(s)->stride >= (s)->width && (s)->stride <= 1 << 16 && \
	((s)->unseen == NULL || object((s)->unseen, sizeof(Unseen) * (((s)->width + 15) >> 4))) && ((s)->y ? \
	((s)->complete ? (s)->stride >= (((s)->width + 15) & ~15) && STRIP_PLANES(s, 16, ((s)->width + 15) & ~15) : \
		STRIP_PLANES(s, (s)->height, (s)->width)) : \
	(s)->above >= 0 && (s)->above % 2 == 0 && (s)->above <= 2 && (s)->below >= 0 && (s)->below <= 2 && \
	(s)->stride >= 4 * (s)->width && object((s)->bgra, (s)->stride * (STRIP_ROWS(s) - 1) + 4 * (s)->width) && \
	((s)->alpha == NULL || object((s)->alpha, (s)->width * STRIP_ROWS(s)))))

/* The color of the 2 x 2 pixels with this one: U, and V in the next byte. The last row and column of the picture
 * go on. y counts from the first row of the strip, and can be in those above and below. */
static unsigned
color_at(const Strip *s, int x, int y)
PROMISE(needs(STRIP(s) && !s->y && x >= 0 && x < s->width && y >= -s->above && y < s->height + s->below) writes())
{
	const vec zero = wasm_i32x4_splat(0);
	const int left = x & ~1, first = s->above + (y & ~1), second = first + 1 < STRIP_ROWS(s) ? first + 1 : first;
	const uint8_t *const a = s->bgra + first * s->stride + 4 * left, *const b = s->bgra + second * s->stride + 4 * left;
	const int bytes = left + 1 < s->width ? 8 : 4;
	Shares sum = { zero, zero };
	vec ignored;
	add_shares(&sum, bytes == 8 ? wasm_v128_load64_lane(b, wasm_v128_load64_zero(a), 1) :
		wasm_i32x4_shuffle(wasm_v128_load32_zero(a), wasm_v128_load32_zero(b), 0, 0, 4, 4), &ignored);
	sum.br = wasm_i16x8_add(sum.br, swap_halves(sum.br));
	sum.ga = wasm_i16x8_add(sum.ga, swap_halves(sum.ga));
	const Colors c = colors_of(add_neighbours(sum.br, sum.br), add_neighbours(sum.ga, sum.ga));
	return (uint32_t) wasm_i32x4_extract_lane(c.u, 0) | (uint32_t) wasm_i32x4_extract_lane(c.v, 0) << 8;
}

/* Copy the alpha of a macroblock at the edge of the picture, and of the pixels right around it. */
static void
copy_alpha_around(const Strip *s, int left)
PROMISE(
	needs(STRIP(s) && !s->y && s->alpha != NULL && left >= 0 && left < s->width)
	writes(whole(&around))
)
{
	const int start = left ? left - 1 : 0, skipped = left ? 0 : 1, n = s->width - start < 18 - skipped ? s->width - start : 18 - skipped;
	memset(around.alpha, 0, sizeof(around.alpha));
	for (int i = 0; i < 18; i++)
	COUNTS(i, 18, whole(&around))
	{
		const int row = s->above + i - 1;
		if (row >= 0 && row < STRIP_ROWS(s))
			memcpy(around.alpha[i] + skipped, s->alpha + row * s->width + start, n & 31);
	}
}

/* Put the color of a pixel into the ones around the macroblock. */
static void
put_around(const Strip *s, int x, int y, int column, int row)
PROMISE(
	needs(STRIP(s) && !s->y && column >= 0 && column < 10 && row >= 0 && row < 10)
	writes(whole(&around))
)
{
	if (x < 0 || x >= s->width || y < -s->above || y >= s->height + s->below)
		return;
	const unsigned c = color_at(s, x, y);
	around.u[row][column] = c;
	around.v[row][column] = c >> 8;
}

/* What to find on each side of a macroblock: above, below, to the left, and to the right */
typedef struct {
	unsigned groups[4];          /* a bit for each 2 x 2 pixels whose color is needed. Above and below, the first ones are to the left. */
	unsigned seen[4];            /* two bits for each of them: whether somebody sees the two pixels next to the macroblock */
} Sides;

/* Find the colors around a macroblock. */
static void
find_around(const Strip *s, int left, const Sides *n)
PROMISE(
	needs(STRIP(s) && !s->y && left >= 0 && left < s->width && object(n, sizeof(Sides)))
	writes(whole(&around))
)
{
	for (int side = 0; side < 4; side++)
	COUNTS(side, 4, whole(&around))
	{
		const unsigned seen = n->seen[side];
		for (unsigned groups = n->groups[side] & 0x3ff; groups; groups &= groups - 1)
		LOOP(writes(groups, whole(&around)) keeps(groups <= 0x3ff) lessens(groups))
		{
			const int i = __builtin_ctz(groups) % 10, two = seen >> 2 * i & 3, at = 2 * i + (two & 1 ? 0 : 1);
			if (two && side < 2)
				put_around(s, left - 2 + at, side ? 16 : -1, i, 9 * side);
			else if (two)
				put_around(s, left + (side == 3 ? 16 : -1), at, side == 3 ? 9 : 0, 1 + i % 8);
		}
	}
}

/* Which pixels in the row above or below a macroblock have alpha. The first one is to the left of it, and
 * belongs to a group with one before, so its bit is the second one. */
INLINE unsigned
seen_in_row(const uint8_t *row)
{
	const unsigned most = wasm_i8x16_bitmask(wasm_i8x16_eq(wasm_v128_load(row), wasm_i32x4_splat(0))) ^ 0xffff;
	return (most | (row[16] ? 1 << 16 : 0) | (row[17] ? 1 << 17 : 0)) << 1;
}

/* The same for the 16 pixels beside it */
INLINE unsigned
seen_in_column(const uint8_t *p, int stride)
{
	unsigned seen = 0;
	for (int y = 0; y < 16; y++)
		seen |= (p[y * stride] ? 1u : 0) << y;
	return seen;
}

/* Give the transparent samples of a macroblock the means of the colors that they touch. alpha begins with the
 * pixel above and to the left. The colors are also in `around`, with those of its neighbours. */
STEP void
fill_means(const uint8_t *alpha, int stride, vec color[8])
PROMISE(
	needs(stride >= 18 && stride <= VP8_SIDE && object(alpha, 17 * stride + 18) && object(color, 8 * sizeof(vec)))
	writes(whole(color))
)
{
	const vec zero = wasm_i32x4_splat(0);
	Weights up = weights_of(alpha), first = weights_of(alpha + stride);
	vec u[3] = { zero, wasm_v128_load(around.u[0]), wasm_v128_load(around.u[1]) };
	vec v[3] = { zero, wasm_v128_load(around.v[0]), wasm_v128_load(around.v[1]) };
	for (int y = 0; y < 8; y++) {
		const uint8_t *const row = alpha + (2 * y + 2) * stride;
		const Weights second = weights_of(row), down = weights_of(row + stride);
		u[0] = u[1], u[1] = u[2], u[2] = wasm_v128_load(around.u[y + 2]);
		v[0] = v[1], v[1] = v[2], v[2] = wasm_v128_load(around.v[y + 2]);
		const vec none = wasm_i8x16_eq(color[y], zero);
		if (wasm_v128_any_true(none)) {
			const Weights own = { wasm_i16x8_add(first.left, second.left), zero, wasm_i16x8_add(first.right, second.right) };
			color[y] = wasm_v128_or(color[y], wasm_v128_and(mean_colors(&up, &own, &down, u, v), none));
		}
		up = second;
		first = down;
	}
}

/* Transparent samples of the colors get into all pixels that they touch. Give them a color that is right for
 * those which somebody sees. The macroblock begins at this column. */
static void
fill_touching(const Strip *s, int left, vec color[8])
PROMISE(
	needs(STRIP(s) && !s->y && s->alpha != NULL && left >= 0 && left < s->width)
	needs(object(color, 8 * sizeof(vec)))
	writes(whole(color), whole(&around))
)
{
	const vec zero = wasm_i32x4_splat(0);
	unsigned none[8], first = 0, last = 0, any = 0;
	for (int y = 0; y < 8; y++) {
		none[y] = wasm_i8x16_bitmask(wasm_i8x16_eq(color[y], zero));
		/* Those of U. Where nobody sees it, V is zero as well. */
		first |= (none[y] & 1) << y;
		last |= (none[y] >> 7 & 1) << y;
		any |= none[y];
	}
	if (!any)
		return;
	const uint8_t *alpha = around.alpha[0];
	int stride = 32;
	if (s->above && s->below && s->height == 16 && left && left + 17 <= s->width) {
		stride = s->width;
		alpha = s->alpha + (s->above - 1) * stride + left - 1;
	}
	else
		copy_alpha_around(s, left);
	/* Each sample at an edge can touch three groups in the next row or column. */
	const unsigned up = none[0] & 0xff, down = none[7] & 0xff;
	const Sides sides = {
		.groups = { up | up << 1 | up << 2, down | down << 1 | down << 2, (first | first << 1 | first >> 1) & 0xff, (last | last << 1 | last >> 1) & 0xff },
		.seen = { up ? seen_in_row(alpha) : 0, down ? seen_in_row(alpha + 17 * stride) : 0,
			first ? seen_in_column(alpha + stride, stride) : 0, last ? seen_in_column(alpha + stride + 17, stride) : 0 },
	};
	/* The rows begin with a value from another macroblock, and also end with one. */
	for (int y = 0; y < 8; y++) {
		wasm_v128_store(around.u[1 + y], wasm_i8x16_shuffle(color[y], zero, 16, 0, 1, 2, 3, 4, 5, 6, 7, 16, 16, 16, 16, 16, 16, 16));
		wasm_v128_store(around.v[1 + y], wasm_i8x16_shuffle(color[y], zero, 16, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 16, 16, 16, 16, 16));
	}
	wasm_v128_store(around.u[0], zero);
	wasm_v128_store(around.v[0], zero);
	wasm_v128_store(around.u[9], zero);
	wasm_v128_store(around.v[9], zero);
	find_around(s, left, &sides);
	fill_means(alpha, stride, color);
}

/* A macroblock with pixels that aren't opaque. If all of them are transparent, only its colors matter. */
INLINE void
import_clear(Blocks *b, const uint8_t *p, int stride, const Strip *s, int left, int transparent)
{
	vec row[16], color[8];
	if (!transparent) {
		clear_rows(p, stride, row, color);
		store_clear_light(b, row);
	}
	else
		for (int y = 0; y < 8; y++)
			color[y] = wasm_i32x4_splat(0);
	fill_touching(s, left, color);
	store_clear_colors(b, color);
}

/* Load a macroblock from planes. */
static void
load_planes(Blocks *b, const Strip *s, int column, Unseen unseen)
PROMISE(
	needs(object(b, sizeof(Blocks)) && STRIP(s) && s->y != NULL && column >= 0 && column <= (s->width - 1) / 16)
	writes(*b)
)
{
	const int w = s->width - 16 * column < 16 ? s->width - 16 * column : 16, h = s->height;
	const uint8_t *const y = s->y + 16 * column, *const u = s->u + 8 * column, *const v = s->v + 8 * column;
	if (s->complete || (w == 16 && h == 16)) {
		if ((unseen & UNSEEN_LIGHT) == UNSEEN_LIGHT)
			import_colors(b, u, v, s->stride);
		else
			import_planes(b, y, u, v, s->stride);
		return;
	}
	uint8_t bright[256] __attribute__((aligned(16))), first[64], second[64];
	copy_edge_values(bright, 16, y, s->stride, w, h);
	copy_edge_values(first, 8, u, s->stride / 2, (w + 1) / 2, (h + 1) / 2);
	copy_edge_values(second, 8, v, s->stride / 2, (w + 1) / 2, (h + 1) / 2);
	import_planes(b, bright, first, second, 16);
}

/* Load a macroblock from pixels. */
static void
load_pixels(Blocks *b, const Strip *s, int column, Unseen unseen)
PROMISE(
	needs(object(b, sizeof(Blocks)) && STRIP(s) && !s->y && column >= 0 && column <= (s->width - 1) / 16)
	writes(*b, whole(&around))
)
{
	const int w = s->width - 16 * column < 16 ? s->width - 16 * column : 16, h = s->height;
	const uint8_t *from = s->bgra + s->above * s->stride + 64 * column;
	int stride = s->stride;
	uint32_t copy[256] __attribute__((aligned(16)));
	if (w < 16 || h < 16) {
		copy_edge_pixels(copy, from, stride, w, h);
		from = (const uint8_t *) copy;
		stride = 64;
	}
	if (!(unseen & UNSEEN_CLEAR) || !s->alpha)
		import_pixels(b, from, stride);
	else
		/* A frame of an animation can have other pixels there, which it only keeps. */
		import_clear(b, from, stride, s, 16 * column, !s->moving && (unseen & UNSEEN_LIGHT) == UNSEEN_LIGHT);
}

/* ---- Macroblocks ---- */

/* Block x, y of the brightness, or one next to it */
#define NEAR(m, x, y) (m)->work.near[(y) + 1][(x) + 1]

/* What proofs have to know about its brightness: 16 pixels above, and 4 to the right
 * of them. And there is room for the symbols of this many blocks. */
#define BRIGHTNESS(m) (object(m, sizeof(Macroblock)) && object((m)->above_y, (m)->last_column ? 16 : 20))
#define TOKENS(m, blocks) object((m)->tokens, sizeof(uint32_t) * ((blocks) * BLOCK_SYMBOLS + BLOCK_SLACK))
/* What is written there */
#define ADDS(m, blocks) within(before((m)->tokens), (m)->tokens, before((m)->tokens) + (blocks) * BLOCK_SYMBOLS)
/* Four modes at once */
#define SMALL(modes) ((((const uint32_t *) (modes))[0] & 0xf0f0f0f0) == 0)
#define ALL_SMALL(modes) (SMALL(modes) && SMALL((modes) + 4) && SMALL((modes) + 8) && SMALL((modes) + 12))

INLINE vec
add_lanes4(vec a, vec b, vec c, vec d)
{
	const vec ab = wasm_i32x4_add(zip_low32(a, b), zip_high32(a, b));
	const vec cd = wasm_i32x4_add(zip_low32(c, d), zip_high32(c, d));
	return wasm_i32x4_add(low_halves(ab, cd), high_halves(ab, cd));
}

/* Four sums of the squared errors of a prediction. An error above 127 counts like that. */
INLINE vec
squares(vec s, vec p, vec most, vec ones)
{
	const vec d = wasm_u8x16_min(wasm_v128_or(wasm_u8x16_sub_sat(s, p), wasm_u8x16_sub_sat(p, s)), most);
	return wasm_i32x4_dot_i16x8(wasm_i16x8_relaxed_dot_i8x16_i7x16(d, d), ones);
}

/* Make the ten predictions of a block, and their scores. The low four bits of a score hold the mode. */
INLINE void
score_submodes(vec e, vec source, const int32_t score[12], vec p[16], vec scores[3])
PROMISE(
	needs(object(score, 12 * sizeof(int32_t)) && object(p, 16 * sizeof(vec)) && object(scores, 3 * sizeof(vec)))
	writes(whole(p), whole(scores))
)
{
	const Edge s = smooth_edge(e);
	const vec most = SPLAT8(127), ones = SPLAT16(1);
	const vec lower = low_halves(s.two, s.three);
	const vec upper = wasm_v128_or(pick8(s.two, 5, 6, 7, 8, 9, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1),
		pick8(s.three, -1, -1, -1, -1, -1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12));
	p[0] = predict_dc(e);
	const vec dc = squares(source, p[0], most, ones);
	p[1] = predict_tm(e);
	const vec tm = squares(source, p[1], most, ones);
	p[2] = pick8(s.three, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9);
	const vec ve = squares(source, p[2], most, ones);
	p[3] = pick8(s.three, 4, 3, 2, 1, 4, 3, 2, 1, 4, 3, 2, 1, 4, 3, 2, 1);
	const vec he = squares(source, p[3], most, ones);
	p[4] = pick8(s.three, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 8, 7, 6, 5);
	const vec rd = squares(source, p[4], most, ones);
	/* upper = two[5..9], three[3..12] */
	p[5] = pick8(upper, 0, 7, 6, 5, 1, 8, 0, 7, 2, 9, 1, 8, 3, 10, 2, 9);
	const vec vr = squares(source, p[5], most, ones);
	p[6] = pick8(s.three, 7, 8, 9, 10, 8, 9, 10, 11, 9, 10, 11, 12, 10, 11, 12, 13);
	const vec ld = squares(source, p[6], most, ones);
	p[7] = pick8(upper, 1, 9, 2, 10, 2, 10, 3, 11, 3, 11, 4, 12, 4, 12, 13, 14);
	const vec vl = squares(source, p[7], most, ones);
	/* lower = two[0..7], three[0..7] */
	p[8] = pick8(lower, 4, 3, 2, 1, 13, 12, 11, 10, 14, 4, 3, 2, 15, 13, 12, 11);
	const vec hd = squares(source, p[8], most, ones);
	p[9] = pick8(lower, 3, 2, 1, 0, 11, 10, 9, 0, 2, 1, 0, 0, 10, 9, 0, 0);
	const vec hu = squares(source, p[9], most, ones);
	const vec last = wasm_i32x4_add(zip_low32(hd, hu), zip_high32(hd, hu));
	const vec a = add_lanes4(dc, tm, ve, he), b = add_lanes4(rd, vr, ld, vl), c = wasm_i32x4_add(last, swap_halves(last));
	scores[0] = wasm_i32x4_add(wasm_i32x4_shl(a, 4), wasm_v128_load(score));
	scores[1] = wasm_i32x4_add(wasm_i32x4_shl(b, 4), wasm_v128_load(score + 4));
	scores[2] = wasm_i32x4_add(wasm_i32x4_shl(c, 4), wasm_v128_load(score + 8));
}

INLINE unsigned
least_score(const vec scores[3])
{
	vec a = wasm_i32x4_min(wasm_i32x4_min(scores[0], scores[1]), scores[2]);
	a = wasm_i32x4_min(a, swap_halves(a));
	a = wasm_i32x4_min(a, wasm_i32x4_shuffle(a, a, 1, 0, 3, 2));
	return wasm_i32x4_extract_lane(a, 0);
}

INLINE vec
right_pixels(const Macroblock *m)
{
	/* The last macroblock of a row repeats the pixel above it. */
	return m->last_column ? wasm_i8x16_splat(m->above_y[15]) : wasm_v128_load32_zero(m->above_y + 16);
}

/* The least score after this one, which goes away */
INLINE unsigned
next_score(vec scores[3], unsigned last)
{
	for (int k = 0; k < 3; k++)
		scores[k] = wasm_v128_or(scores[k], wasm_u32x4_shr(wasm_i32x4_eq(scores[k], wasm_i32x4_splat(last)), 1));
	return least_score(scores);
}

/* Four modes, which are always valid indices of submode_score */
INLINE void
load_modes(uint8_t out[4], const uint8_t in[4])
{
	uint32_t four;
	memcpy(&four, in, 4);
	four &= 0x0f0f0f0f;
	memcpy(out, &four, 4);
}

INLINE unsigned
sum16(vec x)
{
	x = wasm_i32x4_dot_i16x8(x, SPLAT16(1));
	x = wasm_i32x4_add(x, swap_halves(x));
	return (unsigned) wasm_i32x4_extract_lane(x, 0) + wasm_i32x4_extract_lane(x, 1);
}

STEP void
large_edges(Large *p, const uint8_t *above, const uint8_t *left, int n, int has_above, int has_left)
PROMISE(
	needs((n == 2 || n == 4) && object(p, sizeof(Large)) && object(above, 4 * n) && object(left, 4 * n + 1))
	writes(*p)
)
{
	const vec top = n == 4 ? wasm_v128_load(above) : wasm_v128_load64_zero(above);
	const vec side = n == 4 ? wasm_v128_load(left) : wasm_v128_load64_zero(left);
	for (int x = 0; x < n; x++)
	COUNTS(x, n, whole(p))
	{
		const vec four = wasm_v128_load32_zero(above + 4 * x);
		p->column[2 * x] = pick8(four, 0, -1, 0, -1, 0, -1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1);
		p->column[2 * x + 1] = pick8(four, 2, -1, 2, -1, 2, -1, 2, -1, 3, -1, 3, -1, 3, -1, 3, -1);
	}
	for (int y = 0; y < n; y++)
	COUNTS(y, n, whole(p))
		p->row[y] = pick8(wasm_v128_load32_zero(left + 4 * (n - 1 - y)), 3, -1, 2, -1, 1, -1, 0, -1, 3, -1, 2, -1, 1, -1, 0, -1);
	p->corner = wasm_i16x8_splat(left[4 * n]);
	unsigned sum = 0, count = 0;
	if (has_above) {
		sum += sum16(wasm_u16x8_extadd_pairwise_u8x16(top));
		count++;
	}
	if (has_left) {
		sum += sum16(wasm_u16x8_extadd_pairwise_u8x16(side));
		count++;
	}
	const unsigned size = 4 * n * count;
	p->dc = wasm_i16x8_splat(count ? (sum + size / 2) / size : 128);
}

INLINE vec
clamp_pixels(vec x)
{
	return wasm_i16x8_min(wasm_i16x8_max(x, wasm_i16x8_splat(0)), SPLAT16(255));
}

INLINE vec
square(vec a, vec b)
{
	const vec d = wasm_i16x8_sub(a, b);
	return wasm_i32x4_dot_i16x8(d, d);
}

#define wasm_i32x4_and_low(a) wasm_v128_and(a, wasm_i32x4_const_splat(65535))
/* The least and the largest of 16 pixels in x, then of 16 in y: as bytes 0 and 8 */
#define ENDS(op, x, y) ({ \
		vec e_ = wasm_u8x16_##op(low_halves(x, y), high_halves(x, y)); \
		e_ = wasm_u8x16_##op(e_, wasm_i32x4_shuffle(e_, e_, 1, 0, 3, 2)); \
		e_ = wasm_u8x16_##op(e_, wasm_i16x8_shuffle(e_, e_, 1, 0, 3, 2, 5, 4, 7, 6)); \
		wasm_u8x16_##op(e_, wasm_u16x8_shr(e_, 8)); })

/* The squared errors of TM alone, where it is cut off */
STEP unsigned
tm_errors(const Large *p, const vec *source, int n)
{
	vec tm = wasm_i32x4_splat(0);
	for (int y = 0; y < n; y++) {
		const vec lift = wasm_i16x8_sub(p->row[y], p->corner);
		for (int i = 0; i < 2 * n; i++)
			tm = wasm_i32x4_add(tm, square(source[2 * n * y + i], clamp_pixels(wasm_i16x8_add(p->column[i], lift))));
	}
	return wasm_i32x4_extract_lane(sum_lanes(tm), 0);
}

INLINE vec
two_sums(vec a, vec b)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

/* Squared errors of the four modes. The error of a prediction p for pixels s is the sum of s * s + p * (p - 2 * s), and
 * p depends on the column, the row, or on both: so sums of the columns and rows are enough. */
STEP vec
large_errors(const Large *p, const vec *source, int n)
PROMISE(
	needs((n == 2 || n == 4) && object(p, sizeof(Large)) && object(source, sizeof(vec) * 2 * n * n))
	writes()
)
{
	const vec ones = SPLAT16(1), zero = wasm_i32x4_splat(0);
	vec squares = zero, in_column[8] = { zero, zero, zero, zero, zero, zero, zero, zero }, in_row[4];
	for (int y = 0; y < n; y++) {
		vec row = zero;
		for (int i = 0; i < 2 * n; i++) {
			const vec s = source[2 * n * y + i];
			squares = wasm_i32x4_add(squares, wasm_i32x4_dot_i16x8(s, s));
			in_column[i] = wasm_i16x8_add(in_column[i], s);
			row = wasm_i16x8_add(row, s);
		}
		in_row[y] = row;
	}
	const vec corner = p->corner;
	vec ve = zero, he = zero, tm = zero, all = zero, above = zero, beside = zero;
	vec columns[2] = { zero, zero }, rows[2] = { zero, zero };
	const int shift = n == 4 ? 4 : 3;
	for (int k = 0; k < n / 2; k++) {
		/* Eight columns, then eight rows */
		const vec *const c = in_column + 4 * k;
		const vec s = wasm_i16x8_narrow_i32x4(two_sums(wasm_i32x4_dot_i16x8(c[0], ones), wasm_i32x4_dot_i16x8(c[1], ones)),
			two_sums(wasm_i32x4_dot_i16x8(c[2], ones), wasm_i32x4_dot_i16x8(c[3], ones)));
		const vec *const q = p->column + 4 * k;
		const vec x = wasm_i16x8_narrow_i32x4(wasm_i32x4_shuffle(wasm_i32x4_and_low(q[0]), wasm_i32x4_and_low(q[1]), 0, 2, 4, 6),
			wasm_i32x4_shuffle(wasm_i32x4_and_low(q[2]), wasm_i32x4_and_low(q[3]), 0, 2, 4, 6));
		ve = wasm_i32x4_add(ve, wasm_i32x4_dot_i16x8(x, wasm_i16x8_sub(wasm_i16x8_shl(x, shift), wasm_i16x8_shl(s, 1))));
		above = wasm_i32x4_add(above, wasm_i32x4_dot_i16x8(x, ones));
		const vec t = wasm_i16x8_add(low_halves(in_row[2 * k], in_row[2 * k + 1]), high_halves(in_row[2 * k], in_row[2 * k + 1]));
		const vec y = low_halves(p->row[2 * k], p->row[2 * k + 1]), lift = wasm_i16x8_sub(y, corner);
		he = wasm_i32x4_add(he, wasm_i32x4_dot_i16x8(y, wasm_i16x8_sub(wasm_i16x8_shl(y, shift), wasm_i16x8_shl(t, 1))));
		tm = wasm_i32x4_add(tm, wasm_i32x4_dot_i16x8(lift, wasm_i16x8_sub(wasm_i16x8_shl(lift, shift), wasm_i16x8_shl(t, 1))));
		beside = wasm_i32x4_add(beside, wasm_i32x4_dot_i16x8(lift, ones));
		all = wasm_i32x4_add(all, wasm_i32x4_dot_i16x8(t, ones));
		columns[k] = x;
		rows[k] = y;
	}
	if (n == 2) {
		columns[1] = columns[0];
		rows[1] = rows[0];
	}
	const vec x = wasm_u8x16_narrow_i16x8(columns[0], columns[1]), y = wasm_u8x16_narrow_i16x8(rows[0], rows[1]);
	const vec most = ENDS(max, x, y), least = ENDS(min, x, y);
	const int k = wasm_i16x8_extract_lane(corner, 0);
	const int cut = wasm_u8x16_extract_lane(most, 0) + wasm_u8x16_extract_lane(most, 8) - k > 255 || wasm_u8x16_extract_lane(least, 0) + wasm_u8x16_extract_lane(least, 8) < k;
	const vec both = add_lanes4(above, beside, all, zero), sums = add_lanes4(zero, tm, ve, he);
	const int dc = wasm_i16x8_extract_lane(p->dc, 0), sum = wasm_i32x4_extract_lane(both, 2);
	const int of_dc = dc * ((dc << 2 * shift) - 2 * sum);
	const int of_tm = wasm_i32x4_extract_lane(sums, 2) + 2 * wasm_i32x4_extract_lane(both, 0) * wasm_i32x4_extract_lane(both, 1);
	const vec result = wasm_i32x4_add(wasm_i32x4_add(sums, wasm_i32x4_make(of_dc, of_tm, 0, 0)), wasm_i32x4_splat(wasm_i32x4_extract_lane(sum_lanes(squares), 0)));
	return __builtin_expect(cut, 0) ? wasm_i32x4_replace_lane(result, 1, tm_errors(p, source, n)) : result;
}

INLINE void
large_prediction(const Large *p, int mode, int n, vec *out)
{
	for (int y = 0; y < n; y++)
		for (int i = 0; i < 2 * n; i++) {
			vec q;
			switch (mode) {
			case MODE_DC: q = p->dc; break;
			case MODE_TM: q = clamp_pixels(wasm_i16x8_add(p->column[i], wasm_i16x8_sub(p->row[y], p->corner))); break;
			case MODE_V: q = p->column[i]; break;
			default: q = p->row[y];
			}
			out[2 * n * y + i] = q;
		}
}

/* The mode with the least sum of its error and this score, below 2^29 */
INLINE int
best_of_four(vec errors, const int32_t bias[4], int *score)
{
	vec s = wasm_i32x4_add(errors, wasm_v128_load(bias));
	s = wasm_v128_or(wasm_i32x4_shl(s, 2), wasm_i32x4_const(0, 1, 2, 3));
	s = wasm_i32x4_min(s, swap_halves(s));
	s = wasm_i32x4_min(s, wasm_i32x4_shuffle(s, s, 1, 0, 3, 2));
	const int least = wasm_i32x4_extract_lane(s, 0);
	*score = least >> 2;
	return least & 3;
}

/* ---- Coding ---- */

INLINE void
residual(vec s0, vec s1, vec p0, vec p1, vec c[2])
{
	forward(wasm_i16x8_sub(s0, p0), wasm_i16x8_sub(s1, p1), c);
}

/* The neighbours of a block from the blocks to the left, above to the left, above
 * and above to the right */
INLINE vec
edge_of(const vec *near)
{
	const vec left = pick8(near[-1], 15, 15, 14, 13, 12, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1);
	const vec corner = pick8(near[-7], -1, -1, -1, -1, -1, 15, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1);
	const vec above = pick8(near[-6], -1, -1, -1, -1, -1, -1, 3, 7, 11, 15, -1, -1, -1, -1, -1, -1);
	const vec right = pick8(near[-5], -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 3, 7, 11, 15, 15, 15);
	return wasm_v128_or(wasm_v128_or(left, corner), wasm_v128_or(above, right));
}

/* Lay the pixels around the brightness where edge_of() looks for them. */
INLINE void
surround(Macroblock *m)
PROMISE(needs(BRIGHTNESS(m)) writes(m->work))
{
	const vec right = right_pixels(m), above = wasm_v128_load(m->above_y);
	const vec twice = zip_low8(above, above), twice2 = zip_high8(above, above), after = zip_low8(right, right);
	NEAR(m, -1, -1) = wasm_i8x16_splat(m->left.y[16]);
	NEAR(m, 0, -1) = zip_low16(twice, twice);
	NEAR(m, 1, -1) = zip_high16(twice, twice);
	NEAR(m, 2, -1) = zip_low16(twice2, twice2);
	NEAR(m, 3, -1) = zip_high16(twice2, twice2);
	/* No block of this macroblock knows more pixels to the right. */
	NEAR(m, 4, -1) = NEAR(m, 4, 0) = NEAR(m, 4, 1) = NEAR(m, 4, 2) = zip_low16(after, after);
	const vec left = pick8(wasm_v128_load(m->left.y), 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
	NEAR(m, -1, 0) = wasm_i32x4_shuffle(left, left, 0, 0, 0, 0);
	NEAR(m, -1, 1) = wasm_i32x4_shuffle(left, left, 1, 1, 1, 1);
	NEAR(m, -1, 2) = wasm_i32x4_shuffle(left, left, 2, 2, 2, 2);
	NEAR(m, -1, 3) = wasm_i32x4_shuffle(left, left, 3, 3, 3, 3);
}

/* Keep the right column for the next macroblock. */
INLINE void
put_sides(Macroblock *m, vec r0, vec r1, vec r2, vec r3)
{
	const vec a = zip_high32(r3, r2), b = zip_high32(r1, r0);
	wasm_v128_store(m->left.y, pick8(high_halves(a, b), 3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12));
}

/* The levels of a block of transformed residuals. Returns zero if all of them are. */
INLINE vec
put_levels(vec out[2], const vec c[2], const Matrix *q)
{
	out[0] = levels_of(c[0], q->dead[0], q->inverse[0]);
	out[1] = levels_of(c[1], q->dead[1], q->inverse[1]);
	return wasm_v128_or(out[0], out[1]);
}

/* The same for brightness: weak waves have no level. */
INLINE vec
put_strong_levels(vec out[2], const vec c[2], const Matrix *q)
{
	out[0] = wasm_v128_and(levels_of(c[0], q->dead[0], q->inverse[0]), wasm_i16x8_gt(wasm_i16x8_abs(c[0]), q->least[0]));
	out[1] = wasm_v128_and(levels_of(c[1], q->dead[1], q->inverse[1]), wasm_i16x8_gt(wasm_i16x8_abs(c[1]), q->least[1]));
	return wasm_v128_or(out[0], out[1]);
}

/* The pixels of a block with these levels */
INLINE vec
pixels_of(const vec l[2], const Matrix *q, const vec predicted[2])
{
	return reconstruct(wasm_i16x8_mul(l[0], q->step[0]), wasm_i16x8_mul(l[1], q->step[1]), predicted[0], predicted[1]);
}

/* About how much these coefficients cost: the squared errors of those without a level, and the bits of all others.
 * Shorter waves have more zeros in front of them, which take bits, too. */
INLINE unsigned
cost_of(const vec c[2], const Matrix *q)
{
	const vec x = wasm_i16x8_abs(c[0]), y = wasm_i16x8_abs(c[1]);
	const vec a = wasm_i16x8_gt(x, q->limit[0]), b = wasm_i16x8_gt(y, q->limit[1]);
	const vec weak = wasm_v128_andnot(x, a), weak2 = wasm_v128_andnot(y, b);
	const vec strong = wasm_i16x8_add(wasm_v128_and(x, a), wasm_v128_and(y, b));
	const vec squares = wasm_i32x4_add(wasm_i32x4_dot_i16x8(weak, weak), wasm_i32x4_dot_i16x8(weak2, weak2));
	const vec prices = wasm_i32x4_add(wasm_i32x4_dot_i16x8(a, wasm_i16x8_const(-5, -6, -6, -8, -8, -10, -10, -12)),
		wasm_i32x4_dot_i16x8(b, wasm_i16x8_const(-8, -10, -10, -12, -12, -14, -14, -16)));
	const vec bits = wasm_i32x4_add(wasm_i32x4_mul(prices, wasm_i32x4_splat(q->price)),
		wasm_i32x4_mul(wasm_i32x4_dot_i16x8(strong, SPLAT16(1)), wasm_i32x4_splat(q->slope)));
	return wasm_i32x4_extract_lane(sum_lanes(wasm_i32x4_add(squares, bits)), 0);
}

/* Blocks that don't wait for each other: a block waits for those to its left and above, and for the one above to
 * its right. The second one is the same if there is only one. */
static const uint8_t pairs[10][2] = {
	{ 0, 0 }, { 1, 1 }, { 2, 4 }, { 3, 5 }, { 6, 8 }, { 7, 9 }, { 10, 12 }, { 11, 13 }, { 14, 14 }, { 15, 15 },
};

/* What the blocks of a macroblock share */
typedef struct {
	/* The modes in five rows of five. The first row is above the macroblock, and each other one begins with the
	 * mode to the left of it. */
	uint8_t modes[25];
	vec some;                    /* which levels aren't zero */
	unsigned score;              /* of the modes until now */
	unsigned cost;               /* of the modes and coefficients until now */
} Split;

/* The modes of a block whose costs are compared. More of them take more time for hardly smaller files. */
enum { TRIED_MODES = 3 };

/* The coefficients of a block with this prediction. Returns about how much they cost. */
INLINE unsigned
try_block(const Macroblock *m, int i, vec prediction, vec c[2])
PROMISE(needs(object(m, sizeof(Macroblock)) && i >= 0 && i < 16 && object(c, 2 * sizeof(vec))) writes(whole(c)))
{
	const vec *const source = m->source.wide_luma + 2 * i;
	residual(source[0], source[1], wasm_u16x8_extend_low_u8x16(prediction), wasm_u16x8_extend_high_u8x16(prediction), c);
	return cost_of(c, &m->small);
}

/* Choose the mode of a block from the pixels around it, as a decoder has them: of a few with small errors, the one
 * that costs the least. Its prediction gets to where the pixels will be. waves are the coefficients of the rest.
 * Proof: any-loads */
INLINE void
choose_mode(Macroblock *m, Split *s, int i, vec waves[2])
PROMISE(
	needs(object(m, sizeof(Macroblock)) && object(m->settings, sizeof(Settings)) && object(s, sizeof(Split)))
	needs(i >= 0 && i < 16 && object(waves, 2 * sizeof(vec)))
	writes(m->work, *s, bytes(waves, 2 * sizeof(vec)))
)
{
	const int at = 5 * (i >> 2) + (i & 3) + 6;
	const int32_t *const bits = m->settings->submode_score[s->modes[at - 5] & 15][s->modes[at - 1] & 15];
	vec *const near = &NEAR(m, i & 3, i >> 2);
	const vec e = edge_of(near);
	vec predictions[16], scores[3];
	score_submodes(e, m->source.luma[i], bits, predictions, scores);
	unsigned r = least_score(scores), best = r & 15, least = ~0u;
	s->score += r >> 4;
	for (int n = 0; n < TRIED_MODES && !(m->unseen >> i & 1); n++) {
		if (n)
			r = next_score(scores, r);
		vec c[2];
		const unsigned cost = try_block(m, i, predictions[r & 15], c) + (unsigned) (any_at(&bits[(r & 15) % SUBMODES]) >> 4) * COST_UNIT;
		if (cost < least) {
			least = cost;
			best = r & 15;
			waves[0] = c[0];
			waves[1] = c[1];
		}
	}
	if (least != ~0u)
		s->cost += least;
	*near = predictions[best];
	s->modes[at] = best;
}

/* Code what the prediction of a block misses, and make its pixels. */
INLINE void
code_block(Macroblock *m, Split *s, int i, const vec waves[2])
PROMISE(
	needs(object(m, sizeof(Macroblock)) && object(s, sizeof(Split)) && i >= 0 && i < 16 && object(waves, 2 * sizeof(vec)))
	writes(m->work, *s)
)
{
	vec *const near = &NEAR(m, i & 3, i >> 2), *const levels = m->work.levels[i];
	if (m->unseen >> i & 1) {
		levels[0] = levels[1] = wasm_i32x4_splat(0);
		return;
	}
	const vec wide[2] = { wasm_u16x8_extend_low_u8x16(*near), wasm_u16x8_extend_high_u8x16(*near) };
	s->some = wasm_v128_or(s->some, put_strong_levels(levels, waves, &m->small));
	*near = pixels_of(levels, &m->small, wide);
}

/* Code the brightness with a mode for each block, as long as the score of these modes is below the limit.
 * Returns whether it is. What nobody sees is as the decoder expects it. */
STEP int
code_split(Macroblock *m, Split *s, unsigned limit)
PROMISE(
	needs(BRIGHTNESS(m) && object(m->settings, sizeof(Settings)) && object(m->above_modes, 4) && object(s, sizeof(Split)))
	writes(m->work, *s)
)
{
	s->some = wasm_i32x4_splat(0);
	s->score = s->cost = 0;
	load_modes(s->modes + 1, m->above_modes);
	for (int y = 0; y < 4; y++)
		s->modes[5 * y + 5] = m->left.modes[y] & 15;
	surround(m);
	for (int k = 0; k < 10; k++) {
		const int i = pairs[k][0] & 15, j = pairs[k][1] & 15;
		vec waves[2], waves2[2];
		choose_mode(m, s, i, waves);
		if (j != i)
			choose_mode(m, s, j, waves2);
		if (s->score >= limit)
			return 0;
		code_block(m, s, i, waves);
		if (j != i)
			code_block(m, s, j, waves2);
	}
	return 1;
}

/* The next macroblocks see the pixels of code_split(). */
STEP void
keep_split(Macroblock *m, const Split *s, uint8_t mode[16])
PROMISE(
	needs(BRIGHTNESS(m) && object(s, sizeof(Split)) && object(mode, 16))
	writes(m->work, m->left, bytes(m->above_y, 16), whole(mode))
	gives(ALL_SMALL(mode))
)
{
	for (int y = 0; y < 4; y++)
		load_modes(mode + 4 * y, s->modes + 5 * y + 6);
	m->work.some[0] = wasm_v128_any_true(s->some);
	m->work.some[3] = 0;
	put_sides(m, NEAR(m, 3, 0), NEAR(m, 3, 1), NEAR(m, 3, 2), NEAR(m, 3, 3));
	m->left.y[16] = m->above_y[15];
	wasm_v128_store(m->above_y, bottom_row(&NEAR(m, 0, 3)));
}

/* The Walsh-Hadamard transform of the 16 DC coefficients, which have two
 * fractional bits. */
static void
second_forward(const int16_t in[16], int16_t out[16])
PROMISE(needs(object(in, 32) && object(out, 32)) writes(whole(out)))
{
	int t[16];
	for (int i = 0; i < 4; i++, in += 4) {
		const int a0 = in[0] + in[2], a1 = in[1] + in[3], a2 = in[1] - in[3], a3 = in[0] - in[2];
		t[4 * i] = a0 + a1;
		t[4 * i + 1] = a3 + a2;
		t[4 * i + 2] = a3 - a2;
		t[4 * i + 3] = a0 - a1;
	}
	for (int i = 0; i < 4; i++) {
		const int a0 = t[i] + t[8 + i], a1 = t[4 + i] + t[12 + i], a2 = t[4 + i] - t[12 + i], a3 = t[i] - t[8 + i];
		out[i] = (a0 + a1 + 4) >> 3;
		out[4 + i] = (a3 + a2 + 4) >> 3;
		out[8 + i] = (a3 - a2 + 4) >> 3;
		out[12 + i] = (a0 - a1 + 4) >> 3;
	}
}

static void
second_inverse(const int16_t in[16], int16_t out[16])
PROMISE(needs(object(in, 32) && object(out, 32)) writes(whole(out)))
{
	int t[16];
	for (int i = 0; i < 4; i++) {
		const int a0 = in[i] + in[12 + i], a1 = in[4 + i] + in[8 + i], a2 = in[4 + i] - in[8 + i], a3 = in[i] - in[12 + i];
		t[i] = a0 + a1;
		t[8 + i] = a0 - a1;
		t[4 + i] = a3 + a2;
		t[12 + i] = a3 - a2;
	}
	for (int i = 0; i < 4; i++) {
		const int *r = t + 4 * i;
		const int dc = r[0] + 3, a0 = dc + r[3], a1 = r[1] + r[2], a2 = r[1] - r[2], a3 = dc - r[3];
		out[4 * i] = (a0 + a1) >> 3;
		out[4 * i + 1] = (a3 + a2) >> 3;
		out[4 * i + 2] = (a0 - a1) >> 3;
		out[4 * i + 3] = (a3 - a2) >> 3;
	}
}

/* The averages of the 16 blocks of brightness, which have a block of levels of their
 * own. dc becomes what the decoder adds to each block. */
INLINE void
code_averages(Macroblock *m, int16_t dc[16])
{
	int16_t wide[16];
	vec *const l = m->work.levels[24];
	second_forward(dc, wide);
	const vec c[2] = { wasm_v128_load(wide), wasm_v128_load(wide + 8) };
	m->work.some[3] = wasm_v128_any_true(put_levels(l, c, &m->second));
	wasm_v128_store(wide, wasm_i16x8_mul(l[0], m->second.step[0]));
	wasm_v128_store(wide + 8, wasm_i16x8_mul(l[1], m->second.step[1]));
	second_inverse(wide, dc);
}

/* The coefficients of the brightness with a single mode */
STEP void
transform_large(Macroblock *m, int mode)
PROMISE(needs(object(m, sizeof(Macroblock))) writes(m->work))
{
	Work *const w = &m->work;
	large_prediction(&w->edges[0], mode, 4, w->predicted);
	for (int i = 0; i < 16; i++)
		residual(m->source.wide_luma[2 * i], m->source.wide_luma[2 * i + 1], w->predicted[2 * i], w->predicted[2 * i + 1], w->large[i]);
}

/* About how much they cost, together with the bits of the mode */
STEP unsigned
cost_of_large(const Macroblock *m, int mode)
PROMISE(needs(object(m, sizeof(Macroblock)) && object(m->settings, sizeof(Settings))) writes())
{
	const Settings *const v = m->settings;
	unsigned cost = v->large_bits[mode & 3];
	int16_t dc[16], wide[16];
	for (int i = 0; i < 16; i++) {
		const vec c[2] = { wasm_i16x8_replace_lane(m->work.large[i][0], 0, 0), m->work.large[i][1] };
		dc[i] = wasm_i16x8_extract_lane(m->work.large[i][0], 0);
		if (!(m->unseen >> i & 1))
			cost += cost_of(c, &m->small);
	}
	second_forward(dc, wide);
	const vec averages[2] = { wasm_v128_load(wide), wasm_v128_load(wide + 8) };
	return cost + (unsigned) ((uint64_t) cost_of(averages, &m->second) * v->second_share >> 8);
}

/* The brightness with a single mode, after transform_large(). If it is quiet, all levels are zero. */
STEP void
code_large(Macroblock *m, int mode, int quiet)
PROMISE(
	needs(BRIGHTNESS(m))
	writes(m->work, m->left, bytes(m->above_y, 16))
)
{
	int16_t dc[16] = { 0 };
	Work *const w = &m->work;
	vec some = wasm_i8x16_const_splat(0), r[16];
	if (quiet)
		large_prediction(&w->edges[0], mode, 4, w->predicted);
	w->some[0] = w->some[3] = 0;
	w->levels[24][0] = w->levels[24][1] = some;
	if (!quiet) {
		for (int i = 0; i < 16; i++) {
			const vec *const c = w->large[i];
			dc[i] = wasm_i16x8_extract_lane(c[0], 0);
			if (m->unseen >> i & 1) {
				w->levels[i][0] = w->levels[i][1] = wasm_i32x4_splat(0);
				continue;
			}
			some = wasm_v128_or(some, put_strong_levels(w->levels[i], c, &m->large));
		}
		w->some[0] = wasm_v128_any_true(some);
		code_averages(m, dc);
	}
	/* Only the blocks at the right and the bottom predict other macroblocks. */
	for (int i = 3; i < 16; i += i < 11 ? 4 : 1) {
		const vec *const p = w->predicted + 2 * i;
		if (w->some[0]) {
			const vec first = wasm_v128_and(wasm_i32x4_splat(dc[i]), KEPT16(-1, 0, 0, 0, 0, 0, 0, 0));
			const vec c0 = wasm_v128_or(wasm_i16x8_mul(w->levels[i][0], m->large.step[0]), first);
			r[i] = reconstruct(c0, wasm_i16x8_mul(w->levels[i][1], m->large.step[1]), p[0], p[1]);
		}
		else {
			const vec all = wasm_i16x8_splat((dc[i] + 4) >> 3);
			r[i] = wasm_u8x16_narrow_i16x8(wasm_i16x8_add(p[0], all), wasm_i16x8_add(p[1], all));
		}
	}
	put_sides(m, r[3], r[7], r[11], r[15]);
	m->left.y[16] = m->above_y[15];
	wasm_v128_store(m->above_y, bottom_row(r + 12));
}

/* The coefficients of the colors with this mode, those of U first. Returns about how much they and the mode cost. */
STEP unsigned
try_colors(Macroblock *m, int mode, vec c[8][2])
PROMISE(
	needs(object(m, sizeof(Macroblock)) && object(m->settings, sizeof(Settings)) && object(c, 16 * sizeof(vec)))
	writes(m->work, bytes(c, 16 * sizeof(vec)))
)
{
	const vec *const p = m->work.predicted;
	unsigned cost = m->settings->color_bits[mode & 3];
	for (int plane = 0; plane < 2; plane++) {
		large_prediction(&m->work.edges[1 + plane], mode, 2, m->work.predicted);
		for (int i = 0; i < 4; i++) {
			const vec *const source = m->source.wide_chroma + 8 * plane + 2 * i;
			residual(source[0], source[1], p[2 * i], p[2 * i + 1], c[4 * plane + i]);
			if (!(m->unseen & UNSEEN_COLOR << i))
				cost += cost_of(c[4 * plane + i], &m->chroma);
		}
	}
	return cost;
}

/* ---- The modes of the colors in pairs ---- */

/* What cost_of() adds up: lane k has the four waves with h = k. */
INLINE vec
lane_costs(vec c0, vec c1, vec limit, vec price0, vec price1, const Matrix *q)
{
	const vec x = wasm_i16x8_abs(c0), y = wasm_i16x8_abs(c1);
	const vec a = wasm_i16x8_gt(x, limit), b = wasm_i16x8_gt(y, limit);
	const vec weak = wasm_v128_andnot(x, a), weak2 = wasm_v128_andnot(y, b);
	const vec strong = wasm_i16x8_add(wasm_v128_and(x, a), wasm_v128_and(y, b));
	const vec squares = wasm_i32x4_add(wasm_i32x4_dot_i16x8(weak, weak), wasm_i32x4_dot_i16x8(weak2, weak2));
	const vec prices = wasm_i32x4_add(wasm_i32x4_dot_i16x8(a, price0), wasm_i32x4_dot_i16x8(b, price1));
	return wasm_i32x4_add(squares, wasm_i32x4_add(wasm_i32x4_mul(prices, wasm_i32x4_splat(q->price)),
		wasm_i32x4_mul(wasm_i32x4_dot_i16x8(strong, SPLAT16(1)), wasm_i32x4_splat(q->slope))));
}

/* The same for the first coefficients of 8 blocks */
INLINE unsigned
mean_costs(vec c, const Matrix *q)
{
	const vec x = wasm_i16x8_abs(c), a = wasm_i16x8_gt(x, wasm_i16x8_shuffle(q->limit[0], q->limit[0], 0, 0, 0, 0, 0, 0, 0, 0));
	const vec weak = wasm_v128_andnot(x, a);
	const vec bits = wasm_i32x4_add(wasm_i32x4_mul(wasm_i32x4_dot_i16x8(a, SPLAT16(-5)), wasm_i32x4_splat(q->price)),
		wasm_i32x4_mul(wasm_i32x4_dot_i16x8(wasm_v128_and(x, a), SPLAT16(1)), wasm_i32x4_splat(q->slope)));
	return wasm_i32x4_extract_lane(sum_lanes(wasm_i32x4_add(wasm_i32x4_dot_i16x8(weak, weak), bits)), 0);
}

/* Sums of neighbours in a, then in b */
INLINE vec
sums_of_two(vec a, vec b)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

/* What the modes of the colors share, for 8 blocks. A prediction that depends on the row alone changes only the waves
 * with h = 0. So the horizontal mode has the other waves of the pixels themselves, and TM those of the vertical mode.
 * Both have the same waves with h = 0 and v = 1 to 3: here as pairs of 0 and v = 1, and of v = 2 and 3. */
typedef struct {
	int32_t beside[2][8] __attribute__((aligned(16)));
	int16_t mean[4][8] __attribute__((aligned(16)));     /* the first coefficient for each mode */
	unsigned beside_cost;
	vec seen;                    /* a mask for the columns and rows of blocks, 32 bits for each */
	int cut_off;                 /* the TM prediction of some color would be */
} Shared;

/* Whether the TM prediction of any color would be cut off */
INLINE int
cut_off(const Large *p)
{
	vec all = wasm_i32x4_splat(0);
	for (int y = 0; y < 2; y++) {
		const vec lift = wasm_i16x8_sub(p->row[y], p->corner);
		for (int i = 0; i < 4; i++)
			all = wasm_v128_or(all, wasm_i16x8_add(p->column[i], lift));
	}
	return wasm_v128_any_true(wasm_v128_and(all, wasm_i16x8_splat(-256)));
}

STEP void
share_colors(const Macroblock *m, Shared *c)
{
	const Matrix *const q = &m->chroma;
	const vec high = wasm_i32x4_const_splat(-65536), ones = SPLAT16(1);
	vec beside = wasm_i32x4_splat(0), x[4][2];
	const vec seen = wasm_i32x4_eq(wasm_v128_and(wasm_i32x4_splat(m->unseen), wasm_i32x4_const(UNSEEN_COLOR, UNSEEN_COLOR * 2, UNSEEN_COLOR * 4, UNSEEN_COLOR * 8)), wasm_i32x4_splat(0));
	for (int plane = 0; plane < 2; plane++) {
		const vec *const s = m->source.wide_chroma + 8 * plane;
		const Large *const e = &m->work.edges[1 + plane];
		/* The sums of rows of pixels, of two blocks in each vector */
		vec t[2], one[2], two[2], three[2];
		for (int y = 0; y < 2; y++) {
			const vec left = wasm_i16x8_add(s[4 * y], s[4 * y + 1]), right = wasm_i16x8_add(s[4 * y + 2], s[4 * y + 3]);
			t[y] = wasm_i16x8_add(low_halves(left, right), high_halves(left, right));
			const vec r = wasm_i16x8_shl(wasm_i16x8_sub(t[y], wasm_i16x8_shl(e->row[y], 2)), 3);
			one[y] = wasm_i32x4_dot_i16x8(r, wasm_i16x8_const(21407, 8867, -8867, -21407, 21407, 8867, -8867, -21407));
			two[y] = wasm_i32x4_dot_i16x8(r, wasm_i16x8_const(16384, -16384, -16384, 16384, 16384, -16384, -16384, 16384));
			three[y] = wasm_i32x4_dot_i16x8(r, wasm_i16x8_const(8867, -21407, 21407, -8867, 8867, -21407, 21407, -8867));
		}
		const vec k0 = wasm_v128_and(sums_of_two(one[0], one[1]), high);
		const vec k1 = wasm_v128_or(wasm_u32x4_shr(sums_of_two(two[0], two[1]), 16), wasm_v128_and(sums_of_two(three[0], three[1]), high));
		wasm_v128_store(c->beside[0] + 4 * plane, k0);
		wasm_v128_store(c->beside[1] + 4 * plane, k1);
		beside = wasm_i32x4_add(beside, wasm_v128_and(seen, lane_costs(k0, k1, q->limit[1], wasm_i16x8_const(-5, -6, -5, -6, -5, -6, -5, -6), wasm_i16x8_const(-8, -10, -8, -10, -8, -10, -8, -10), q)));
		/* The first coefficient of a block is twice the sum of its 16 pixels: what a prediction takes from it. */
		const vec sums = wasm_i32x4_shl(sums_of_two(wasm_i32x4_dot_i16x8(t[0], ones), wasm_i32x4_dot_i16x8(t[1], ones)), 1);
		const vec rows = wasm_i32x4_shl(sums_of_two(wasm_i32x4_dot_i16x8(e->row[0], ones), wasm_i32x4_dot_i16x8(e->row[1], ones)), 3);
		const vec pairs_of = sums_of_two(wasm_i32x4_dot_i16x8(wasm_i16x8_add(e->column[0], e->column[1]), ones), wasm_i32x4_dot_i16x8(wasm_i16x8_add(e->column[2], e->column[3]), ones));
		x[MODE_DC][plane] = wasm_i32x4_sub(sums, wasm_i32x4_shl(wasm_i32x4_extend_low_i16x8(e->dc), 5));
		x[MODE_H][plane] = wasm_i32x4_sub(sums, rows);
		x[MODE_V][plane] = wasm_i32x4_sub(sums, wasm_i32x4_shl(sums_of_two(pairs_of, pairs_of), 1));
		x[MODE_TM][plane] = wasm_i32x4_add(wasm_i32x4_sub(x[MODE_V][plane], rows), wasm_i32x4_shl(wasm_i32x4_extend_low_i16x8(e->corner), 5));
	}
	for (int mode = 0; mode < 4; mode++)
		wasm_v128_store(c->mean[mode], wasm_i16x8_narrow_i32x4(wasm_v128_and(x[mode][0], seen), wasm_v128_and(x[mode][1], seen)));
	c->seen = seen;
	c->cut_off = cut_off(&m->work.edges[1]) | cut_off(&m->work.edges[2]);
	c->beside_cost = wasm_i32x4_extract_lane(sum_lanes(beside), 0);
}

/* Transform the colors for DC and the horizontal mode, or for the vertical one and TM. Returns the cheaper one of both,
 * and lowers least to about how much it costs. If none is below that, the answer is before. */
STEP int
try_pair(const Macroblock *m, const Shared *c, int vertical, int before, unsigned *least, vec out[8][2])
{
	const Matrix *const q = &m->chroma;
	const vec p0 = wasm_i16x8_const(-5, -6, -6, -8, -8, -10, -10, -12), p1 = wasm_i16x8_const(-8, -10, -10, -12, -12, -14, -14, -16);
	const vec without_mean = wasm_i16x8_const(0, -1, -1, -1, -1, -1, -1, -1), use = wasm_i16x8_splat(-vertical);
	const vec seen[4] = { wasm_i32x4_shuffle(c->seen, c->seen, 0, 0, 0, 0), wasm_i32x4_shuffle(c->seen, c->seen, 1, 1, 1, 1),
		wasm_i32x4_shuffle(c->seen, c->seen, 2, 2, 2, 2), wasm_i32x4_shuffle(c->seen, c->seen, 3, 3, 3, 3) };
	vec sum = wasm_i32x4_splat(0);
	for (int i = 0; i < 8; i++) {
		const vec *const s = m->source.wide_chroma + 2 * i, *const column = m->work.edges[1 + (i >> 2)].column + 2 * (i & 1);
		forward(wasm_i16x8_sub(s[0], wasm_v128_and(column[0], use)), wasm_i16x8_sub(s[1], wasm_v128_and(column[1], use)), out[i]);
		sum = wasm_i32x4_add(sum, wasm_v128_and(seen[i & 3], lane_costs(wasm_v128_and(out[i][0], without_mean), out[i][1], q->limit[1], p0, p1, q)));
	}
	const int plain = vertical ? MODE_V : MODE_DC, with_rows = vertical ? MODE_TM : MODE_H;
	const unsigned *const bits = m->settings->color_bits;
	const unsigned column = wasm_i32x4_extract_lane(sum, 0), rest = wasm_i32x4_extract_lane(sum_lanes(sum), 0) - column;
	const unsigned a = bits[plain] + rest + column + mean_costs(wasm_v128_load(c->mean[plain]), q);
	const unsigned b = vertical && c->cut_off ? ~0u : bits[with_rows] + rest + c->beside_cost + mean_costs(wasm_v128_load(c->mean[with_rows]), q);
	const unsigned now = a < b ? a : b;
	if (now >= *least)
		return before;
	*least = now;
	return a <= b ? plain : with_rows;
}

/* Put the coefficients of a mode into those of its pair. */
INLINE void
finish_pair(const Shared *c, int mode, vec out[8][2])
{
	for (int i = 0; i < 8; i++) {
		if (mode == MODE_H || mode == MODE_TM) {
			out[i][0] = wasm_i32x4_replace_lane(out[i][0], 0, c->beside[0][i]);
			out[i][1] = wasm_i32x4_replace_lane(out[i][1], 0, c->beside[1][i]);
		}
		out[i][0] = wasm_i16x8_replace_lane(out[i][0], 0, c->mean[mode][i]);
	}
}

/* The colors with the mode that costs the least. If they are quiet, they get this mode, and all levels are zero.
 * Returns the mode. */
STEP int
code_chroma(Macroblock *m, int mode, int quiet)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && object(m->settings, sizeof(Settings)) && object(m->above_u, 8) && object(m->above_v, 8))
	writes(m->work, m->left, bytes(m->above_u, 8), bytes(m->above_v, 8))
)
{
	vec tried[2][8][2];
	unsigned least = ~0u;
	const vec (*waves)[2] = (const vec (*)[2]) tried[0];
	if (!quiet) {
		Shared c;
		share_colors(m, &c);
		mode = try_pair(m, &c, 0, mode, &least, tried[0]);
		const unsigned was = least;
		mode = try_pair(m, &c, 1, mode, &least, tried[1]);
		if (least != was)
			waves = (const vec (*)[2]) tried[1];
		finish_pair(&c, mode, (vec (*)[2]) waves);
	}
	Work *const w = &m->work;
	for (int plane = 0; plane < 2; plane++) {
		vec some = wasm_i8x16_const_splat(0), r[4];
		vec (*const levels)[2] = w->levels + 16 + 4 * plane;
		const vec *const p = w->predicted;
		large_prediction(&w->edges[1 + plane], mode, 2, w->predicted);
		for (int i = 0; i < 4 && !quiet; i++) {
			if (m->unseen & UNSEEN_COLOR << i) {
				levels[i][0] = levels[i][1] = wasm_i32x4_splat(0);
				continue;
			}
			some = wasm_v128_or(some, put_levels(levels[i], waves[4 * plane + i], &m->chroma));
		}
		w->some[1 + plane] = wasm_v128_any_true(some);
		/* The first block predicts no others. */
		for (int i = 1; i < 4; i++)
			r[i] = w->some[1 + plane] ? pixels_of(levels[i], &m->chroma, p + 2 * i) : wasm_u8x16_narrow_i16x8(p[2 * i], p[2 * i + 1]);
		uint8_t *top = plane ? m->above_v : m->above_u, *side = plane ? m->left.v : m->left.u;
		side[8] = top[7];
		const vec sides = pick8(zip_high32(r[3], r[1]), 11, 10, 9, 8, 15, 14, 13, 12, 11, 10, 9, 8, 15, 14, 13, 12);
		wasm_v128_store64_lane(side, sides, 0);
		vec row = wasm_i16x8_narrow_i32x4(wasm_u32x4_shr(r[2], 24), wasm_u32x4_shr(r[3], 24));
		row = wasm_u8x16_narrow_i16x8(row, row);
		wasm_v128_store64_lane(top, row, 0);
	}
	return mode;
}

/* Append the symbols of n * n blocks. above has a bit for each block above them, and left
 * for those to the left: do they have coefficients? Afterwards these bits are about the
 * last row and the last column. */
INLINE uint32_t *
put_blocks(uint32_t *out, const vec (*levels)[2], int n, int type, int some, unsigned *above, unsigned *left)
{
	unsigned up = *above, side = *left;
	*above = *left = 0;
	if (!some) {
		for (int i = 0; i < n * n; i++) {
			const unsigned context = (i < n ? up >> i & 1 : 0) + (i % n ? 0 : side >> i / n & 1);
			*out++ = symbol_of(1, ROW_START + 4 * context, VEC_START + 3 * type);
		}
		return out;
	}
	for (int y = 0; y < n; y++) {
		unsigned last = side & 1;
		for (int x = 0; x < n; x++, levels++) {
			last = put_block(&out, (*levels)[0], (*levels)[1], 1, type, (up & 1) + last);
			up = up >> 1 | last << (n - 1);
		}
		side = side >> 1 | last << (n - 1);
	}
	*above = up;
	*left = side;
	return out;
}

/* Append the symbols of a macroblock. divided: does each block of brightness have a mode? */
STEP void
put_tokens(Macroblock *m, int divided)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && object(m->above_set, sizeof(uint16_t)) && TOKENS(m, 25))
	writes(pointer(m->tokens), whole(m->tokens), m->left, *m->above_set)
	gives(ADDS(m, 25))
)
{
	const Work *const w = &m->work;
	const unsigned up = *m->above_set, side = m->left.set;
	unsigned above = up & 15, left = side & 15, averages = up & 256, averages2 = side & 256;
	uint32_t *out = m->tokens;
	if (divided)
		out = put_blocks(out, w->levels, 4, 3, w->some[0], &above, &left);
	else {
		averages = put_block(&out, w->levels[24][0], w->levels[24][1], 0, 1, (averages + averages2) >> 8) << 8;
		averages2 = averages;
		out = put_blocks(out, w->levels, 4, 0, w->some[0], &above, &left);
	}
	above |= averages;
	left |= averages2;
	for (int plane = 0; plane < 2; plane++) {
		const int at = 4 + 2 * plane;
		unsigned a = up >> at & 3, b = side >> at & 3;
		out = put_blocks(out, w->levels + 16 + 4 * plane, 2, 2, w->some[1 + plane], &a, &b);
		above |= a << at;
		left |= b << at;
	}
	*m->above_set = above;
	m->left.set = left;
	m->tokens = out;
}

/* The mean of the 4 * n pixels above and to the left, if they are there */
INLINE int
edge_mean(const uint8_t *above, const uint8_t *left, int n, int has_above, int has_left)
{
	unsigned sum = 0;
	if (has_above)
		sum += sum16(wasm_u16x8_extadd_pairwise_u8x16(n == 4 ? wasm_v128_load(above) : wasm_v128_load64_zero(above)));
	if (has_left)
		sum += sum16(wasm_u16x8_extadd_pairwise_u8x16(n == 4 ? wasm_v128_load(left) : wasm_v128_load64_zero(left)));
	const int shift = (n == 4 ? 3 : 2) + has_above + has_left;
	return has_above | has_left ? (sum + (1u << (shift - 1))) >> shift : 128;
}

/* The brightness of a macroblock that nobody sees is the mean of what is around it. */
static void
fill_light(Macroblock *m, int has_above, int has_left)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && object(m->above_y, 16))
	needs((has_above == 0 || has_above == 1) && (has_left == 0 || has_left == 1))
	writes(m->left, bytes(m->above_y, 16))
)
{
	const int y = edge_mean(m->above_y, m->left.y, 4, has_above, has_left);
	m->left.y[16] = m->above_y[15];
	memset(m->left.y, y, 16);
	memset(m->above_y, y, 16);
}

/* The same for its colors */
static void
fill_colors(Macroblock *m, int has_above, int has_left)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && object(m->above_u, 8) && object(m->above_v, 8))
	needs((has_above == 0 || has_above == 1) && (has_left == 0 || has_left == 1))
	writes(m->left, bytes(m->above_u, 8), bytes(m->above_v, 8))
)
{
	const int u = edge_mean(m->above_u, m->left.u, 2, has_above, has_left), v = edge_mean(m->above_v, m->left.v, 2, has_above, has_left);
	m->left.u[8] = m->above_u[7];
	m->left.v[8] = m->above_v[7];
	memset(m->left.u, u, 8);
	memset(m->above_u, u, 8);
	memset(m->left.v, v, 8);
	memset(m->above_v, v, 8);
}

INLINE uint32_t
fixed_symbol(int row)
{
	return symbol_of(row_bits[row], row, VEC_FIXED);
}

/* Append the symbols of 16 modes. The modes above and to the left of each one choose its
 * probabilities. */
INLINE void
put_submodes(Macroblock *m, vec mode)
{
	const vec up = wasm_i32x4_shuffle(wasm_v128_load32_zero(m->above_modes), mode, 0, 4, 5, 6);
	const vec side = wasm_i8x16_shuffle(mode, wasm_v128_load32_zero(m->left.modes), 16, 0, 1, 2, 17, 4, 5, 6, 18, 8, 9, 10, 19, 12, 13, 14);
	const vec twice = wasm_i8x16_add(up, up), four = wasm_i8x16_add(twice, twice);
	const vec at = wasm_i8x16_add(wasm_i8x16_add(wasm_i8x16_add(four, four), twice), side);
	put_symbols(m->modes, pick(wasm_v128_load(row_bits + ROW_SUBMODE), mode), wasm_i8x16_add(mode, SPLAT8(ROW_SUBMODE - 256)), at);
	m->modes += 16;
	wasm_v128_store32_lane(m->above_modes, mode, 3);
	wasm_v128_store32_lane(m->left.modes, pick8(mode, 3, 7, 11, 15, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1), 0);
}

enum {
	/* Bounds for one macroblock. */
	MB_SYMBOLS = 25 * BLOCK_SYMBOLS + BLOCK_SLACK,
	MB_MODES = 19,
};

/* Returns whether the macroblock has no coefficients. */
static int
code_macroblock(Macroblock *m, int has_above, int has_left)
PROMISE(
	needs((has_above == 0 || has_above == 1) && (has_left == 0 || has_left == 1))
	needs(BRIGHTNESS(m) && object(m->settings, sizeof(Settings)) && TOKENS(m, 25) && object(m->above_u, 8) && object(m->above_v, 8) && object(m->above_modes, 4))
	needs(object(m->above_set, sizeof(uint16_t)) && object(m->modes, sizeof(uint32_t) * MB_MODES))
	writes(pointer(m->tokens), whole(m->tokens), pointer(m->modes), whole(m->modes), m->left, m->work)
	writes(whole(m->above_y), whole(m->above_u), whole(m->above_v), whole(m->above_modes), whole(m->above_set))
	gives(returned >= 0 && returned <= 1 && ADDS(m, 25))
	gives(within(before(m->modes), m->modes, before(m->modes) + MB_MODES))
)
{
	if ((m->unseen & UNSEEN_ALL) == UNSEEN_ALL) {
		fill_light(m, has_above, has_left);
		fill_colors(m, has_above, has_left);
		memset(m->above_modes, 0, 4);
		memset(m->left.modes, 0, 4);
		*m->above_set = 0;
		m->left.set = 0;
		*m->modes++ = fixed_symbol(ROW_SKIP + 1);
		*m->modes++ = fixed_symbol(ROW_I16 + MODE_DC);
		*m->modes++ = fixed_symbol(ROW_CHROMA + MODE_DC);
		return 1;
	}

	const Settings *const v = m->settings;
	Work *const w = &m->work;
	Large *const e = w->edges;
	large_edges(&e[1], m->above_u, m->left.u, 2, has_above, has_left);
	large_edges(&e[2], m->above_v, m->left.v, 2, has_above, has_left);
	int score, mode = MODE_DC, divided = 0, quiet = 1;
	uint8_t split[16];
	/* Without any pixel that somebody sees, this is only about its colors. */
	const int light = (m->unseen & UNSEEN_LIGHT) != UNSEEN_LIGHT;
	if (light) {
		large_edges(&e[0], m->above_y, m->left.y, 4, has_above, has_left);
		mode = best_of_four(large_errors(&e[0], m->source.wide_luma, 4), v->large_score, &score);
		quiet = (int) ((unsigned) score - v->large_score[mode]) < v->quiet;
		const int limit = (int) ((unsigned) score - v->penalty);
		Split s;
		divided = !quiet && limit > 0 && code_split(m, &s, 2u * limit);
		/* Far from the limit, the errors are enough to decide. Near it, the costs do. */
		const int certain = divided && s.score < (unsigned) (limit - limit / 4);
		if (!quiet && !certain)
			transform_large(m, mode);
		if (divided && !certain)
			divided = s.cost + v->small_bits < cost_of_large(m, mode);
		if (divided)
			keep_split(m, &s, split);
		else
			code_large(m, mode, quiet);
	}
	else {
		fill_light(m, has_above, has_left);
		w->some[0] = w->some[3] = 0;
		w->levels[24][0] = w->levels[24][1] = wasm_i32x4_splat(0);
	}
	const vec errors = wasm_i32x4_add(large_errors(&e[1], m->source.wide_chroma, 2), large_errors(&e[2], m->source.wide_chroma + 8, 2));
	int chroma = best_of_four(errors, v->chroma_score, &score);
	const int quiet_chroma = (int) ((unsigned) score - v->chroma_score[chroma]) < v->quiet_chroma;
	chroma = code_chroma(m, chroma, quiet_chroma) & 3;
	const int skip = !(w->some[0] | w->some[1] | w->some[2] | w->some[3]);
	if (skip) {
		/* Without averages, those of the neighbours stay. */
		*m->above_set &= divided ? 256 : 0;
		m->left.set &= divided ? 256 : 0;
	}
	else
		put_tokens(m, divided);

	*m->modes++ = fixed_symbol(ROW_SKIP + skip);
	if (divided) {
		*m->modes++ = fixed_symbol(ROW_I4);
		put_submodes(m, wasm_v128_load(split));
	}
	else {
		*m->modes++ = fixed_symbol(ROW_I16 + mode);
		memset(m->above_modes, mode, 4);
		memset(m->left.modes, mode, 4);
	}
	*m->modes++ = fixed_symbol(ROW_CHROMA + chroma);
	return skip;
}

/* ---- Statistics and headers ---- */

enum { SAMPLES = 32000, SAMPLE = 64 };

/* The table has room for any symbol. */
INLINE void
count_symbol(uint32_t symbol)
PROMISE(needs(1) writes(whole(counts)))
{
	counts[symbol >> 24][symbol >> 9 & 31]++;
}

/* Count SAMPLE symbols, then skip some, so that the next ones begin after this
 * distance. Returns where to continue in the symbols which follow. */
STEP size_t
count_symbols(const uint32_t *symbol, size_t n, size_t distance, size_t at)
PROMISE(
	needs(n <= UINT32_MAX / sizeof(uint32_t) && object(symbol, sizeof(uint32_t) * n))
	needs(distance >= 1 && distance <= 1 << 28)
	writes(whole(counts))
)
{
	for (; at < n; at += distance)
	LOOP(writes(at, whole(counts)) lessens(n > at ? n - at : 0))
		for (size_t i = at; i < n && i < at + SAMPLE; i++)
		LOOP(writes(i, whole(counts)) keeps(i >= at && i <= n) lessens(n - i))
			count_symbol(symbol[i]);
	return at - n;
}

/* The same for the coefficients of a picture */
static size_t
count_picture(const Frame *f, size_t distance, size_t at)
PROMISE(
	needs(object(f, sizeof(Frame)) && distance >= 1 && distance <= 1 << 28)
	writes(whole(counts))
)
{
	for (uint32_t row = 0; row < f->rows; row++)
	COUNTS(row, f->rows, at, whole(counts))
	{
		Run r = run_at(f->runs, row);
		while (r.symbols)
		LOOP(writes(r, at, whole(counts)) lessens(r.symbols))
		{
			uint32_t n;
			const uint32_t *const symbol = next_symbols(&r, &n);
			if (!symbol)
				break;
			at = count_symbols(symbol, n, distance, at);
			skip_symbols(&r, n);
		}
	}
	return at;
}

static int64_t
branch_cost(Tally t, int p)
{
	return (int64_t) t.zero * vp8_bit_cost[p] + (int64_t) t.one * vp8_bit_cost[255 - p];
}

INLINE int
branch_row(int type, int band, int context)
{
	return (8 * type + band) * 3 + context;
}

/* Add the counts of one vector to those of its band, and to the first node of
 * the next position. */
static void
count_vector(int type, int n, int context, uint32_t sum[12])
PROMISE(
	needs(type >= 0 && type < 4 && n >= 0 && n < 16 && context >= 0 && context < 3 && object(sum, 12 * sizeof(uint32_t)))
	writes(whole(sum), whole(branches))
)
{
	const int row = (16 * type + n) * 3 + context;
	uint32_t more = 0, last = 0;
	for (int class = 0; class < 12; class++)
	COUNTS(class, 12, more, last, whole(sum))
	{
		const uint32_t before_others = counts[row][class], at_end = counts[row][16 + class];
		sum[class] += before_others + at_end;
		more += before_others;
		last += at_end;
	}
	if (n == 15)
		return;
	const int next = branch_row(type, bands[n + 1], 0);
	branches[next + 1][0].zero += counts[row][17];
	branches[next + 1][0].one += counts[row][1];
	branches[next + 2][0].zero += last - counts[row][17];
	branches[next + 2][0].one += more - counts[row][0] - counts[row][1];
}

/* The other nodes, from the counts of the classes */
static void
count_nodes(Tally t[11], const uint32_t s[12])
PROMISE(
	needs(object(t, 11 * sizeof(Tally)) && object(s, 12 * sizeof(uint32_t)))
	writes(whole(t))
)
{
	const uint32_t from8 = s[8] + s[9] + s[10] + s[11], from5 = s[5] + s[6] + s[7] + from8;
	const uint32_t from2 = s[2] + s[3] + s[4] + from5;
	t[1] = (Tally) { s[0], s[1] + from2 };
	t[2] = (Tally) { s[1], from2 };
	t[3] = (Tally) { s[2] + s[3] + s[4], from5 };
	t[4] = (Tally) { s[2], s[3] + s[4] };
	t[5] = (Tally) { s[3], s[4] };
	t[6] = (Tally) { s[5] + s[6] + s[7], from8 };
	t[7] = (Tally) { s[5] + s[6], s[7] };
	t[8] = (Tally) { s[8] + s[9], s[10] + s[11] };
	t[9] = (Tally) { s[8], s[9] };
	t[10] = (Tally) { s[10], s[11] };
}

/* The first node of the first position, from the symbols that begin a block */
static void
count_starts(int type)
PROMISE(needs(type >= 0 && type < 4) writes(whole(branches)))
{
	for (int context = 0; context < 3; context++)
	COUNTS(context, 3, whole(branches))
	{
		const int row = branch_row(type, type == 0, context);
		branches[row][0].zero += counts[VEC_START + 3 * type][2 * context];
		branches[row][0].one += counts[VEC_START + 3 * type][2 * context + 1];
	}
}

/* Fold the counts of the symbols of one type into counts for each node of the
 * tree. */
STEP void
count_branches(int type)
PROMISE(needs(type >= 0 && type < 4) writes(whole(branches)))
{
	uint32_t sum[8][3][12] = { 0 };
	for (int n = type == 0; n < 16; n++)
	COUNTS(n, 16, whole(sum), whole(branches))
		for (int context = 0; context < 3; context++)
		COUNTS(context, 3, whole(sum), whole(branches))
			count_vector(type, n, context, sum[bands[n]][context]);
	for (int band = 0; band < 8; band++)
	COUNTS(band, 8, whole(branches))
		for (int context = 0; context < 3; context++)
		COUNTS(context, 3, whole(branches))
			count_nodes(branches[branch_row(type, band, context)], sum[band][context]);
	count_starts(type);
}

static void
put_entry(Header *h, uint16_t entry)
{
	if (h->n >= 0 && h->n < HEADER_ENTRIES)
		h->entry[h->n++] = entry;
}

static void
put_bits(Header *h, unsigned value, int bits)
PROMISE(
	needs(object(h, sizeof(Header)) && bits >= 0 && bits <= 32)
	writes(*h)
)
{
	while (bits--)
	LOOP(writes(bits, *h) keeps(bits >= 0 && bits <= 32) lessens(bits))
		put_entry(h, entry_of(128, value >> bits & 1));
}

static void
put_signed(Header *h, int value, int bits)
PROMISE(
	needs(object(h, sizeof(Header)) && bits >= 0 && bits <= 32)
	writes(*h)
)
{
	put_bits(h, value != 0, 1);
	if (value) {
		put_bits(h, value < 0 ? 0u - value : value, bits);
		put_bits(h, value < 0, 1);
	}
}

/* Everything which precedes the modes is the same for the whole batch, except for
 * the number of partitions. The sizes of the pictures follow later. */
static void
write_settings(const Vp8 *v, Header *h)
PROMISE(
	needs(ENCODER(v) && object(h, sizeof(Header)))
	writes(*h)
)
{
	const Vp8Tuning *t = &v->tuning;
	put_bits(h, 0, 2);                    /* colour space, clamping */
	put_bits(h, 0, 1);                    /* no segments */
	put_bits(h, 0, 1);                    /* normal loop filter */
	put_bits(h, v->filter, 6);
	put_bits(h, 0, 3);                    /* sharpness */
	put_bits(h, 0, 1);                    /* no filter deltas */
	h->parts = h->n;
	put_bits(h, 0, 2);
	put_bits(h, t->step, 7);
	put_signed(h, t->mean, 4);
	put_signed(h, t->second, 4);
	put_signed(h, t->second, 4);
	put_signed(h, t->chroma_mean, 4);
	put_signed(h, 0, 4);
	put_bits(h, 0, 1);                    /* do not keep probabilities */
}

/* Choose the probabilities from the counts. Each picture of the batch repeats
 * the updates, and the counts are samples: only one of step symbols. */
STEP void
write_probabilities(Header *h, TokenProbs probs, const Branches branches, int step, int pictures)
PROMISE(
	needs(object(h, sizeof(Header)) && object(probs, sizeof(TokenProbs)) && object(branches, sizeof(Branches)))
	needs(step >= 1 && pictures >= 1 && pictures <= QUEUE)
	writes(*h, whole(probs))
)
{
	const Tally *const count = branches[0];
	const uint8_t *const updates = vp8_update_probs[0][0][0], *const usual = vp8_token_probs[0][0][0];
	uint8_t *const out = probs[0][0][0];
	for (int i = 0; i < NODES; i++)
	COUNTS(i, NODES, *h, whole(probs))
	{
		const Tally c = count[i];
		const int update = updates[i];
		int p = usual[i], use = 0;
		const uint32_t total = c.zero + c.one;
		if (total) {
			const int next = c.one ? 255 - (int) (c.one * 255 / total & 255) : 255;
			const int64_t gain = branch_cost(c, p) - branch_cost(c, next);
			const int price = pictures * (vp8_bit_cost[255 - update] - vp8_bit_cost[update] + 8 * 256);
			if (gain > price / step && next > 0) {
				use = 1;
				p = next;
			}
		}
		put_entry(h, entry_of(update, use));
		if (use)
			put_bits(h, p, 8);
		out[i] = p;
	}
}

/* ---- Batches of pictures ---- */

static int
queued(const Vp8 *v)
{
	return clamp(v->count, 0, QUEUE);
}

/* The bits of the number of partitions for the coefficients of a picture */
static int
part_bits(const Vp8 *v, int picture)
{
	return v->frames[picture & (QUEUE - 1)].part_bits & 3;
}

/* The partition with the given part of the coefficients of a picture */
static int
token_part(const Vp8 *v, int picture, int part)
{
	return clamp(v->frames[picture & (QUEUE - 1)].first, 0, MAX_PARTS * (QUEUE - 1)) + (part & (MAX_PARTS - 1));
}

static int
mode_part(const Vp8 *v, int picture)
{
	return clamp(v->parts, 0, MAX_PARTS * QUEUE) + (picture & (QUEUE - 1));
}

/* Independent partitions advance together. So none should be longer than what a lane has
 * to do. Each costs about five bytes. */
static void
choose_parts(Vp8 *v, int count)
PROMISE(
	needs(ENCODER(v) && count >= 0 && count <= QUEUE)
	writes(bytes(v->frames, sizeof(v->frames)))
)
{
	const int fixed = v->tuning.parts > 0 ? __builtin_ctz(v->tuning.parts) & 3 : 0;
	for (int i = 0; i < count; i++)
	COUNTS(i, count, bytes(v->frames, sizeof(v->frames)))
	{
		Frame *const f = &v->frames[i];
		int bits = fixed;
		while (!v->tuning.parts && bits < 3 && 2u << bits <= f->rows && f->symbols > 1000u << bits &&
			(uint64_t) f->symbols * LANES > (uint64_t) v->symbols << bits)
		LOOP(writes(bits) keeps(bits >= 0 && bits <= 3) lessens(3 - bits))
			bits++;
		f->part_bits = bits;
	}
}

/* Give numbers to the partitions of all pictures. */
static void
number_parts(Vp8 *v, int count)
PROMISE(
	needs(ENCODER(v) && count >= 0 && count <= QUEUE)
	writes(bytes(v->frames, sizeof(v->frames)), v->parts)
	gives(v->parts >= 0 && v->parts <= MAX_PARTS * count)
)
{
	int parts = 0;
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, parts, bytes(v->frames, sizeof(v->frames)))
		keeps(i >= 0 && i <= count && parts >= 0 && parts <= MAX_PARTS * i)
		lessens(count - i)
	)
	{
		v->frames[i].first = parts;
		parts += 1 << part_bits(v, i);
	}
	v->parts = parts;
}

/* Code the start of the modes for pictures with this number of partitions. */
static void
code_head(Vp8 *v, int bits)
PROMISE(
	needs(ENCODER(v) && bits >= 0 && bits <= 3)
	writes(whole(v), whole(&header))
)
{
	const int at = clamp(header.parts, 0, HEADER_ENTRIES - 2);
	header.entry[at] = entry_of(128, bits >> 1);
	header.entry[at + 1] = entry_of(128, bits & 1);
	v->head_size = code_single(&v->prefix, header.entry, clamp(header.n, 0, HEADER_ENTRIES), v->head);
	v->head_bits = bits;
}

/* Choose the probabilities from the symbols so far, and code what all
 * pictures begin with. */
static void
begin_batch(Vp8 *v, int count)
PROMISE(
	needs(ENCODER(v) && count >= 1 && count <= QUEUE)
	writes(whole(v), whole(counts), whole(branches), whole(probs), whole(&header))
)
{
	uint64_t macroblocks = 0, skipped = 0;
	size_t at = 0;
	const int step = 1 + (int) (v->symbols / SAMPLES);
	memset(counts, 0, sizeof(counts));
	for (int i = 0; i < count; i++)
	COUNTS(i, count, macroblocks, skipped, at, whole(counts))
	{
		const Frame *const f = &v->frames[i];
		macroblocks += f->macroblocks;
		skipped += f->skipped;
		at = count_picture(f, (size_t) SAMPLE * step, at);
	}
	memset(branches, 0, sizeof(branches));
	for (int type = 0; type < 4; type++)
	COUNTS(type, 4, whole(branches))
		count_branches(type);
	const int skip = skipped && macroblocks ? 255 - (int) (skipped * 255 / macroblocks & 255) : 255;
	v->skip = skip ? skip : 1;
	choose_parts(v, count);
	header.n = 0;
	write_settings(v, &header);
	write_probabilities(&header, probs, branches, step, count);
	put_bits(&header, 1, 1);
	put_bits(&header, v->skip, 8);
	token_vectors(v->vectors, probs);
	code_head(v, part_bits(v, 0));
	v->begun = 1;
}

/* Begin a partition with room for this many bytes. */
static int
begin_partition(Partition *p, size_t room)
PROMISE(needs(object(p, sizeof(Partition))) writes(*p, heap))
{
	*p = (Partition) { .bytes = new_piece(room), .coder = coder_start(), .next = -1 };
	return p->bytes != NULL;
}

/* Begin the partitions with the coefficients of a picture. A symbol rarely
 * needs more than one byte. */
static int
begin_tokens(Vp8 *v, int picture)
PROMISE(
	needs(ENCODER(v) && picture >= 0 && picture < QUEUE)
	writes(whole(v), heap)
)
{
	const Frame *const f = &v->frames[picture];
	const int parts = 1 << part_bits(v, picture);
	size_t symbols[MAX_PARTS] = { 0 };
	for (uint32_t row = 0; row < f->rows; row++)
	COUNTS(row, f->rows, whole(symbols))
		symbols[row & (parts - 1)] += run_at(f->runs, row).symbols;
	for (int k = 0; k < parts; k++)
	COUNTS(k, parts, whole(v), heap)
		if (!begin_partition(&v->list[token_part(v, picture, k)], symbols[k] + LANE_BYTES + 1))
			return 0;
	return 1;
}

/* Hand the rows of a picture to its partitions in turn. */
static void
hand_over(Vp8 *v, int picture, uint32_t from, uint32_t to, int open)
PROMISE(
	needs(ENCODER(v) && picture >= 0 && picture < QUEUE)
	writes(whole(v))
)
{
	const Place runs = v->frames[picture].runs;
	const int bits = part_bits(v, picture);
	for (int k = 0; k < 1 << bits; k++)
	COUNTS(k, 1 << bits, whole(v))
	{
		Partition *const p = &v->list[token_part(v, picture, k)];
		const uint32_t first = from + k;
		p->now = (Run) { 0 };
		p->runs = runs;
		p->at = first;
		p->distance = 1 << bits;
		p->left = to > first ? ((to - first - 1) >> bits) + 1 : 0;
		p->open = open;
	}
}

/* Begin the partition with the modes of a picture. The start of the modes is coded. */
static int
begin_modes(Vp8 *v, int picture)
PROMISE(
	needs(ENCODER(v) && picture >= 0 && picture < QUEUE)
	writes(whole(v), heap)
)
{
	const Run modes = v->frames[picture].modes;
	const size_t head = v->head_size < sizeof(v->head) ? v->head_size : sizeof(v->head);
	Piece *const bytes = new_piece(head + modes.symbols + LANE_BYTES + 1);
	if (!bytes || bytes->room < head)
		return 0;
	copy_bytes(bytes->data, v->head, head);
	bytes->size = head;
	check_piece(bytes);
	v->list[mode_part(v, picture)] = (Partition) { .now = modes, .modes = 1, .bytes = bytes, .coder = v->prefix, .next = -1 };
	return 1;
}

/* The same for all pictures, together with their starts */
static int
begin_all_modes(Vp8 *v, int count)
PROMISE(
	needs(ENCODER(v) && count >= 0 && count <= QUEUE)
	writes(whole(v), whole(&header), heap)
)
{
	/* The start is there for some of them. */
	const int there = v->head_bits & 3;
	for (int k = 0; k < 4; k++)
	COUNTS(k, 4, whole(v), whole(&header), heap)
		for (int i = 0; i < count; i++)
		COUNTS(i, count, whole(v), whole(&header), heap)
		{
			if (part_bits(v, i) != (there + k) % 4)
				continue;
			if (v->head_bits != (there + k) % 4)
				code_head(v, (there + k) % 4);
			if (!begin_modes(v, i))
				return 0;
		}
	return 1;
}

/* Code the rows of a large picture which are complete. */
static int
code_early(Vp8 *v, uint32_t from, uint32_t to)
PROMISE(
	needs(ENCODER(v))
	writes(whole(v), whole(counts), whole(branches), whole(probs), whole(&header), whole(&lanes), heap)
)
{
	if (!v->begun) {
		begin_batch(v, 1);
		number_parts(v, 1);
		if (!begin_tokens(v, 0))
			return 0;
	}
	hand_over(v, 0, from, to, 1);
	if (!code_partitions(v->list, 1 << part_bits(v, 0), v->symbols, v->vectors))
		return 0;
	output_rewind(&v->tokens);
	v->symbols = 0;
	return 1;
}

/* ---- Rows of macroblocks ---- */

/* The symbols of a row of macroblocks */
typedef struct {
	Run tokens;
	uint32_t modes, skipped;
} Coded;

enum {
	/* The room for coefficients in a piece of memory, and the distance between
	 * rows. Which of them are counted for the probabilities depends on where
	 * a piece ends. */
	TOKEN_BYTES = 59984, GAP = 16,
};

/* Code a macroblock below a row. Returns whether it has no coefficients. */
static int
code_below(Macroblock *m, Above *above, int column, int has_above)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && object(m->settings, sizeof(Settings)) && TOKENS(m, 25))
	needs(object(m->modes, sizeof(uint32_t) * MB_MODES) && object(above, sizeof(Above)))
	needs(column >= 0 && column < COLUMNS && (m->last_column || column < COLUMNS - 1) && (has_above == 0 || has_above == 1))
	writes(*m, whole(m->tokens), whole(m->modes), *above)
	gives(returned >= 0 && returned <= 1 && ADDS(m, 25))
	gives(within(before(m->modes), m->modes, before(m->modes) + MB_MODES))
)
{
	m->above_y = above->y + 16 * column;
	m->above_u = above->u + 8 * column;
	m->above_v = above->v + 8 * column;
	m->above_modes = above->modes + 4 * column;
	m->above_set = above->set + column;
	return code_macroblock(m, has_above, column > 0);
}

/* Where the symbols of the next macroblock go. Returns 0 if memory runs out. */
static int
find_room(Output *tokens, Output *modes, uint32_t **token, uint32_t **mode)
PROMISE(
	needs(object(tokens, sizeof(Output)) && object(modes, sizeof(Output)) && object(token, sizeof(*token)) && object(mode, sizeof(*mode)))
	writes(*tokens, *modes, pointer(*token), pointer(*mode), heap)
	gives(!returned || (object(*token, sizeof(uint32_t) * MB_SYMBOLS) && object(*mode, sizeof(uint32_t) * MB_MODES)))
)
{
	size_t room;
	*token = (uint32_t *) output_room(tokens, sizeof(uint32_t) * MB_SYMBOLS, TOKEN_BYTES, &room);
	*mode = (uint32_t *) output_space(modes, sizeof(uint32_t) * MB_MODES, &room);
	return *token && *mode;
}

/* Turn a macroblock of a row into symbols. m has the edges of the one to the
 * left. Returns 0 if memory runs out. */
static int
code_column(Vp8 *v, Macroblock *m, const Strip *s, int row, int column, Coded *r)
PROMISE(
	needs(ENCODER(v) && object(m, sizeof(Macroblock)))
	needs(STRIP(s) && column >= 0 && column <= (s->width - 1) / 16 && object(r, sizeof(Coded)))
	writes(v->tokens, v->modes, v->above, *m, *r, whole(&around), heap)
)
{
	uint32_t *token, *mode;
	if (!find_room(&v->tokens, &v->modes, &token, &mode))
		return 0;
	if (!column)
		r->tokens.start = output_end(&v->tokens);
	m->settings = &v->settings;
	m->tokens = token;
	m->modes = mode;
	m->last_column = column == (s->width - 1) / 16;
	m->unseen = s->unseen ? s->unseen[column] : 0;
	if (s->moving)
		m->unseen |= unseen_outside(s->width - 16 * column, s->height);
	if ((m->unseen & UNSEEN_ALL) != UNSEEN_ALL) {
		if (s->y)
			load_planes(&m->source, s, column, m->unseen);
		else
			load_pixels(&m->source, s, column, m->unseen);
	}
	r->skipped += code_below(m, &v->above, column, row > 0);
	const uint32_t symbols = m->tokens - token, mode_symbols = m->modes - mode;
	output_used(&v->tokens, sizeof(*token) * symbols);
	output_used(&v->modes, sizeof(*mode) * mode_symbols);
	r->tokens.symbols += symbols;
	r->modes += mode_symbols;
	return 1;
}

/* Turn a row of macroblocks into symbols. */
static int
code_strip(Vp8 *v, const Strip *s, int row, Coded *r)
PROMISE(
	needs(ENCODER(v) && STRIP(s) && object(r, sizeof(Coded)))
	writes(v->tokens, v->modes, v->above, *r, whole(&current), whole(&around), heap)
)
{
	Macroblock *const m = &current;
	m->small = v->settings.small;
	m->large = v->settings.large;
	m->second = v->settings.second;
	m->chroma = v->settings.chroma;
	memset(&m->left, 0, sizeof(m->left));
	memset(m->left.y, 129, sizeof(m->left.y));
	memset(m->left.u, 129, sizeof(m->left.u));
	memset(m->left.v, 129, sizeof(m->left.v));
	if (!row)
		m->left.y[16] = m->left.u[8] = m->left.v[8] = 127;
	*r = (Coded) { 0 };
	const int columns = (s->width + 15) / 16;
	for (int column = 0; column < columns; column++)
	COUNTS(column, columns, v->tokens, v->modes, v->above, *m, *r, whole(&around), heap)
		if (!code_column(v, m, s, row, column, r))
			return 0;
	output_used(&v->tokens, (-output_end(&v->tokens).at & 15) + GAP);
	return 1;
}

/* The parts of a strip that pictures of both kinds have. Returns the rows of the picture from there on,
 * or 0 if it ends before. */
INLINE int
begin_strip(const Picture *s, int row, Strip *out)
{
	const int rest = s->height - 16 * row;
	const size_t columns = (s->width + 15) >> 4, at = columns * row;
	*out = (Strip) { .complete = s->complete, .moving = s->moving, .stride = s->stride, .width = s->width, .height = rest < 16 ? rest : 16 };
	if (s->unseen && (at > s->macroblocks || s->macroblocks - at < columns))
		return 0;
	if (s->unseen)
		out->unseen = s->unseen + at;
	return rest;
}

/* Turn a row of macroblocks into symbols, from planes. Returns 0 if memory runs out. */
static int
code_row_of_planes(Vp8 *v, const Picture *s, int row, Coded *r)
PROMISE(
	needs(ENCODER(v) && PICTURE(s) && s->y != NULL && row >= 0 && row < COLUMNS && object(r, sizeof(Coded)))
	writes(v->tokens, v->modes, v->above, *r, whole(&current), whole(&around), heap)
)
{
	Strip strip;
	if (begin_strip(s, row, &strip) < 1)
		return 0;
	const size_t at = (size_t) 16 * s->stride * row;
	const int w = s->complete ? (s->width + 15) & ~15 : s->width, h = s->complete ? 16 : strip.height;
	if (at > s->bytes || s->bytes - at < (size_t) (s->stride * (h - 1) + w) || at / 4 > s->colors || s->colors - at / 4 < VP8_COLORS(s->stride, w, h))
		return 0;
	strip.y = s->y + at;
	strip.u = s->u + at / 4;
	strip.v = s->v + at / 4;
	return code_strip(v, &strip, row, r);
}

/* A row of macroblocks of pixels, with those around it. Returns 0 if the picture ends before it. */
static int
strip_of(const Picture *s, int row, Strip *out)
{
	const int rest = begin_strip(s, row, out);
	if (rest < 1)
		return 0;
	out->above = row ? 2 : 0;
	out->below = rest < 18 ? rest - out->height : 2;
	const size_t first = 16 * row - out->above, at = first * s->stride;
	if (at > s->bytes || s->bytes - at < (size_t) (s->stride * (STRIP_ROWS(out) - 1) + 4 * s->width))
		return 0;
	out->bgra = s->bgra + at;
	if (s->alpha) {
		const size_t start = first * s->width;
		if (start > s->alpha_bytes || s->alpha_bytes - start < (size_t) (s->width * STRIP_ROWS(out)))
			return 0;
		out->alpha = s->alpha + start;
	}
	return 1;
}

/* Find what nobody sees in a row of macroblocks. */
static void
find_unseen(const Strip *s, Unseen *out)
PROMISE(
	needs(STRIP(s) && !s->y && s->alpha != NULL && object(out, sizeof(Unseen) * COLUMNS))
	writes(whole(out))
)
{
	const int above = s->above ? 1 : 0, below = s->below ? 1 : 0;
	unseen_row(s->alpha + (s->above - above) * s->width, above, s->height, below, s->width, s->moving, out);
}

/* The same as code_row_of_planes(), from pixels */
static int
code_row_of_pixels(Vp8 *v, const Picture *s, int row, Coded *r)
PROMISE(
	needs(ENCODER(v) && PICTURE(s) && !s->y && row >= 0 && row < COLUMNS && object(r, sizeof(Coded)))
	writes(v->tokens, v->modes, v->above, *r, whole(&current), whole(&around), heap)
)
{
	Strip strip;
	Unseen unseen[COLUMNS];
	if (!strip_of(s, row, &strip))
		return 0;
	if (strip.alpha) {
		find_unseen(&strip, unseen);
		strip.unseen = unseen;
	}
	return code_strip(v, &strip, row, r);
}

/* What is above the first row */
static void
clear_edges(Above *above, int columns)
PROMISE(
	needs(object(above, sizeof(Above)) && columns >= 1 && columns <= COLUMNS)
	writes(*above)
)
{
	memset(above->y, 127, 16 * columns);
	memset(above->u, 127, 8 * columns);
	memset(above->v, 127, 8 * columns);
	memset(above->modes, 0, 4 * columns);
	memset(above->set, 0, sizeof(uint16_t) * columns);
}

/* Room for the runs of all rows, which are still empty */
static Run *
add_runs(Output *o, int rows, Place *start)
PROMISE(
	needs(object(o, sizeof(Output)) && rows >= 1 && rows <= COLUMNS && object(start, sizeof(Place)))
	writes(*o, *start, heap)
	gives(returned == NULL || object(returned, sizeof(Run) * rows))
)
{
	/* A multiple of the size of a pointer */
	output_used(o, -output_end(o).at & 15);
	const size_t size = sizeof(Run) * rows;
	uint8_t *const p = output_add(o, size);
	if (!p)
		return NULL;
	const Place end = output_end(o);
	*start = (Place) { end.piece, end.at - size };
	memset(p, 0, size);
	return (Run *) p;
}

static int
add_picture(Vp8 *v, const Picture *s)
PROMISE(
	needs(ENCODER(v) && PICTURE(s))
	writes(whole(v), whole(&current), whole(&around), whole(counts), whole(branches), whole(probs), whole(&header), whole(&lanes), heap)
)
{
	if (v->coded)
		empty_queue(v);
	const int number = v->count, columns = (s->width + 15) >> 4, rows = (s->height + 15) >> 4;
	if (number < 0 || number >= QUEUE)
		return 0;
	Frame *const f = &v->frames[number];
	*f = (Frame) { .width = s->width, .height = s->height, .rows = rows };
	Run *const runs = add_runs(&v->modes, rows, &f->runs);
	if (!runs)
		return 0;
	f->modes.start = output_end(&v->modes);
	clear_edges(&v->above, columns);
	for (int row = 0; row < rows; row++)
	COUNTS(row, rows, whole(runs), whole(v), whole(&current), whole(&around), whole(counts), whole(branches), whole(probs),
		whole(&header), whole(&lanes), heap)
	{
		Coded c;
		if (!(s->y ? code_row_of_planes(v, s, row, &c) : code_row_of_pixels(v, s, row, &c)))
			return 0;
		runs[row] = c.tokens;
		f->modes.symbols += c.modes;
		f->macroblocks += columns;
		f->skipped += c.skipped;
		f->symbols += c.tokens.symbols;
		v->symbols += c.tokens.symbols;
		/* Code the rows of a large picture which are complete. */
		if (v->symbols > (size_t) v->tuning.symbols && !number && (row + 1) % MAX_PARTS == 0 && row + 1 < rows) {
			if (!code_early(v, f->early, row + 1))
				return 0;
			f->early = row + 1;
		}
	}
	v->count = number + 1;
	return 1;
}

int
vp8_add(Vp8 *v, const uint8_t *bgra, int stride, int width, int height, const uint8_t *alpha, int moving)
{
	const Picture s = { .bgra = bgra, .alpha = alpha, .moving = moving, .stride = stride, .width = width, .height = height,
		.bytes = (size_t) stride * (height - 1) + 4 * width, .alpha_bytes = (size_t) width * height };
	return add_picture(v, &s);
}

int
vp8_add_visible(Vp8 *v, const uint8_t *bgra, int stride, int width, int height, const Unseen *unseen)
{
	const Picture s = { .bgra = bgra, .unseen = unseen, .macroblocks = VP8_MACROBLOCKS(width, height), .moving = 1,
		.stride = stride, .width = width, .height = height, .bytes = (size_t) stride * (height - 1) + 4 * width };
	return add_picture(v, &s);
}

int
vp8_add_planes(Vp8 *v, const uint8_t *planes, int width, int height)
{
	const size_t bytes = (size_t) vp8_stride(width) * vp8_rows(height);
	const Picture s = { .y = planes, .u = planes + bytes, .v = planes + bytes + bytes / 4, .complete = 1,
		.stride = vp8_stride(width), .width = width, .height = height, .bytes = bytes, .colors = bytes / 4 };
	return add_picture(v, &s);
}

int
vp8_add_visible_planes(Vp8 *v, const Vp8Planes *p, int width, int height, const Unseen *unseen)
{
	const Picture s = { .y = p->y, .u = p->u, .v = p->v, .unseen = unseen, .macroblocks = VP8_MACROBLOCKS(width, height),
		.moving = 1, .stride = p->stride, .width = width, .height = height,
		.bytes = (size_t) p->stride * (height - 1) + width, .colors = VP8_COLORS(p->stride, width, height) };
	return add_picture(v, &s);
}

/* The payload of a partition, without its unused first byte */
static size_t
part_size(const Partition *p)
PROMISE(needs(object(p, sizeof(Partition))) writes())
{
	const Piece *const bytes = piece_at(p->bytes);
	return bytes && bytes->size ? bytes->size - 1 : 0;
}

/* Whether all partitions are small enough for the format */
static int
parts_fit(const Vp8 *v, int count)
PROMISE(needs(ENCODER(v) && count >= 0 && count <= PARTITIONS) writes())
{
	const int modes = mode_part(v, 0);
	for (int i = 0; i < count; i++)
	COUNTS(i, count)
		if (part_size(&v->list[i]) >> (i < modes ? 24 : 19))
			return 0;
	return 1;
}

int
vp8_flush(Vp8 *v)
{
	const int count = queued(v);
	if (v->coded || !count)
		return 1;
	/* The first picture can have begun early. */
	const int begun = v->begun;
	if (!begun)
		begin_batch(v, count);
	/* The entries of the start are gone if it was in another call. */
	for (int i = 1; begun && i < count; i++)
	COUNTS(i, count, bytes(v->frames, sizeof(v->frames)))
		v->frames[i].part_bits = v->head_bits;
	number_parts(v, count);
	v->coded = 1;
	size_t symbols = v->symbols;
	for (int i = 0; i < count; i++)
	COUNTS(i, count, symbols, whole(v), heap)
	{
		if (!(begun && !i) && !begin_tokens(v, i))
			return 0;
		hand_over(v, i, v->frames[i].early, v->frames[i].rows, 0);
		symbols += v->frames[i].modes.symbols;
	}
	if (!begin_all_modes(v, count))
		return 0;
	mode_vecs[VEC_FIXED][7] = v->skip;
	const int parts = mode_part(v, 0) + count;
	return code_partitions(v->list, parts, symbols, v->vectors) && parts_fit(v, parts);
}

int
vp8_count(const Vp8 *v)
{
	return v->count;
}

size_t
vp8_symbols(const Vp8 *v)
{
	return v->symbols;
}

size_t
vp8_size(const Vp8 *v, int index)
{
	const int parts = 1 << part_bits(v, index);
	size_t size = 10 + part_size(&v->list[mode_part(v, index)]) + 3 * (parts - 1);
	for (int k = 0; k < parts; k++)
	COUNTS(k, parts, size)
		size += part_size(&v->list[token_part(v, index, k)]);
	return size;
}

/* Append a partition, and free it. */
static int
write_part_of(Partition *p, Output *out)
PROMISE(
	needs(object(p, sizeof(Partition)) && object(out, sizeof(Output)))
	writes(whole(p), *out, heap)
)
{
	const Piece *const bytes = piece_at(p->bytes);
	const int done = bytes && bytes->size && output_write(out, bytes->data + 1, bytes->size - 1);
	drop_bytes(p);
	return done;
}

/* Append the size of a partition. */
static int
write_size(const Partition *p, Output *out)
PROMISE(
	needs(object(p, sizeof(Partition)) && object(out, sizeof(Output)))
	writes(*out, heap)
)
{
	const size_t n = part_size(p);
	const uint8_t size[3] = { n, n >> 8, n >> 16 };
	return output_write(out, size, sizeof(size));
}

int
vp8_write(Vp8 *v, int index, Output *out)
{
	const Frame *const f = &v->frames[index & (QUEUE - 1)];
	const int parts = 1 << part_bits(v, index);
	const uint32_t tag = 1 << 4 | (uint32_t) part_size(&v->list[mode_part(v, index)]) << 5;
	const uint8_t head[10] = { tag, tag >> 8, tag >> 16, 0x9d, 0x01, 0x2a,
		f->width, f->width >> 8, f->height, f->height >> 8 };
	int done = output_write(out, head, sizeof(head)) && write_part_of(&v->list[mode_part(v, index)], out);
	for (int k = 0; done && k < parts - 1; k++)
	COUNTS(k, parts, done, *out, heap)
		done = write_size(&v->list[token_part(v, index, k)], out);
	for (int k = 0; done && k < parts; k++)
	COUNTS(k, parts, done, whole(v), *out, heap)
		done = write_part_of(&v->list[token_part(v, index, k)], out);
	return done;
}
