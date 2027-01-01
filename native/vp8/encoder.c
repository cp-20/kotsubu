/* A VP8 key frame encoder for small pictures and animation frames. */
#include <math.h>
#include <stdlib.h>
#include "coder.h"
#include "block.h"
#include "../sharp-colors.h"
#include "../unseen.h"

enum { QUEUE = 32, MAX_PARTS = 8 };
static const uint16_t large_cost[4] = { 663, 919, 872, 919 };
static const uint16_t chroma_cost[4] = { 302, 984, 439, 642 };

/* ---- What belongs to a macroblock ---- */

/* What the modes of blocks cost, by the modes above and to the left. Four bits hold any mode. */
typedef struct {
	int32_t score[16][16][12] __attribute__((aligned(16)));
	int32_t least[16][16];       /* the smallest of these */
} Prices;

/* What does not change after vp8_new() */
typedef struct {
	Matrix small, large, second, chroma;
	int32_t large_score[4] __attribute__((aligned(16)));
	int32_t chroma_score[4] __attribute__((aligned(16)));
	/* Costs of the bits for the modes, and for having one for each block */
	unsigned large_bits[4], color_bits[4], small_bits;
	unsigned second_share;       /* what a guess for averages counts, in 1/256 */
	int penalty;                 /* of 4x4 modes */
	int quiet, quiet_chroma;     /* with smaller squared errors, all levels are zero */
} Settings;

/* The source of a macroblock in blocks of 4x4 samples, and the same with 16
 * bits for each of them */
typedef struct {
	vec luma[16], chroma[8];
	vec wide_luma[32], wide_chroma[16];
	int moved;                   /* Its colors make up for light that a decoder would lose, see sharpen(). */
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
	/* The coefficients of the brightness, with a mode for each block and with a single one */
	vec small[16][2], large[16][2];
} Work;

typedef struct {
	const Settings *settings;
	const Prices *prices;
	const Settings *usual;       /* those of most macroblocks */
	const Prices *usual_prices;  /* finer and coarser steps have these, too: they are near enough */
	const Settings *flat;        /* the ones for flat areas, or NULL */
	const Settings *varied;      /* finer and coarser ones, or NULL */
	float middle;                /* what a usual macroblock of the picture is worth, see worth_of() */
	uint32_t kinds[4];           /* how many macroblocks have each kind of steps */
	int row_skip;                /* the first row of the symbols that say whether there are coefficients, and perhaps which steps */
	int usual_skip;              /* the same with the usual steps */
	int kind;                    /* of the steps that are in use */
	uint32_t *tokens, *modes;    /* the next symbols */
	uint8_t *above_y, *above_u, *above_v, *above_modes;
	uint16_t *above_set;
	Left left;
	int last_column;
	int effort, otherwise;       /* for the choice of modes, see below */
	Unseen unseen;               /* these squares have no levels */
	Blocks source;
	Matrix small, large, second, chroma;  /* the same as in the settings, but at a constant address */
	Work work;
	uint32_t single;             /* the last color of a macroblock with only one, and its samples: see is_plain() */
	uint8_t samples[4];
} Macroblock;

#define SETTINGS(m) (object((m)->settings, sizeof(Settings)) && object((m)->prices, sizeof(Prices)))

/* A flat area with a color between two steps would get a tint, which is easy to see in a screenshot. With coarse steps, a macroblock
 * where this happens gets finer ones. Those after it repeat its color for nothing. */
enum {
	COARSE_COLOR = 12,           /* Colors with this step or a larger one need that: up to Q79. */
	FLAT_STEP = 22,              /* the index of the finer steps. Their colors are as at Q80. */
	/* The samples of a flat macroblock differ by at most so much, in its colors and in its brightness. */
	FLAT_COLOR = 2, FLAT_LIGHT = 4,
	FAR_COLOR = 48,              /* An error of a color is too large from here on, in 1/64 of a level. */
};

/* The kinds of steps that a macroblock can have. These are the segments of the format. */
enum {
	USUAL_STEPS, FINER_STEPS, COARSER_STEPS, FLAT_STEPS, STEP_KINDS,
	/* Fewer macroblocks than this save less than the map of their kinds takes. */
	FEW_VARIED = 48,
	SAMPLED = 64,                /* so many of them tell what a usual one is worth, or up to twice as many */
};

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
	HEADER_ENTRIES = MOST_ENTRIES,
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
static Settings flat;            /* those for flat areas: the same for all encoders */
static Prices flat_prices;
static Settings varied[2];       /* finer and coarser ones for the picture that is being added */
/* The macroblock that is being coded. At a constant address, most of its parts need no
 * check of their bounds. */
static Macroblock current __attribute__((aligned(16)));
/* For a macroblock at the edge of the picture: its pixels and those right around it, and their alpha, which is zero
 * behind the edge. Only the first 18 pixels of a row count. */
static struct {
	uint32_t pixels[18][20];
	uint8_t alpha[18][32], last[18][32];     /* the last ones are only for the outermost rows and columns: see surrounded() */
} around __attribute__((aligned(16)));

#define VP8_VARIABLES , whole(rows), whole(row_bits), whole(mode_vecs), whole(submode_cost), whole(ending_row), \
	whole(&current), whole(&around), whole(&lanes), whole(counts), whole(branches), whole(probs), whole(&header), whole(&flat), whole(&flat_prices), whole(varied), ready
#include "encoder.h"
_Static_assert(QUEUE == VP8_QUEUE && PARTITIONS == QUEUE * (MAX_PARTS + 1) && COLUMNS * 16 > VP8_SIDE, "these belong together");

/* ---- The encoder ---- */

typedef struct {
	int width, height;
	uint32_t rows, macroblocks, skipped, kinds[STEP_KINDS];
	uint32_t early;              /* rows which are coded already */
	uint32_t symbols;            /* of all coefficients */
	int part_bits;               /* of the number of partitions for them */
	int first;                   /* the first one of these */
	int table;                   /* of its probabilities */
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
	Prices prices;
	int has_flat;                /* Flat macroblocks can have steps of their own. */
	int has_varied;              /* Others can have finer or coarser ones. */
	int steps[STEP_KINDS];            /* the indices of all of them */
	int share[3];                /* the probabilities of USUAL_STEPS or FINER_STEPS, then of USUAL_STEPS and of COARSER_STEPS in their halves */
	int one_kind;                /* This batch has only the usual kind, so it doesn't say which macroblock has which. */
	int vary;                    /* The picture that is being added has finer and coarser steps, too. */
	int coarser;                 /* what its colors add to the index of all steps */
	float middle;                /* see Macroblock */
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
	/* The start of the mode partitions. It depends only on the table and on the number of
	 * partitions, and this one is for these bits. */
	int head_bits;
	Coder prefix;
	uint8_t head[SINGLE_BYTES(HEADER_ENTRIES)];
	size_t head_size;
	int tables;                  /* how many are in use */
	/* Each choice of probabilities gets a number. These are the last one, that of `head`, that of the table any_table,
	 * and that at the start of the modes of any_picture. */
	only_proof(struct { unsigned last, head, vectors, modes; } said;)

	/* vp8_new() doesn't clear these. */
	Above above;
	Vectors vectors[TABLES] __attribute__((aligned(16)));
};
#ifdef CBMC
const size_t vp8_bytes = sizeof(Vp8);
#endif
#define ENCODER(v) object(v, sizeof(Vp8))

/* The coefficients of a picture need the probabilities that its own header has. The proof of this follows any one
 * picture, any table and any partition. */
anything(any_picture);
anything(any_table);
anything(any_place);
#define ONE_OF(i, n) ((i) >= 0 && (i) < (n) ? (i) : 0)
#define ANY_FRAME(v) ((v)->frames[ONE_OF(any_picture, QUEUE)])
#define ANY_PART(v) ((v)->list[ONE_OF(any_place, PARTITIONS)])
#define TABLE_OF(v, i) ((v)->frames[i].table & (TABLES - 1))
#define PARTS_OF(v, i) (1 << ((v)->frames[i].part_bits & 3))
/* any_place isn't one of the partitions with the coefficients of picture i. */
#define FIRST_FITS(v, i) ((v)->frames[i].first >= 0 && (v)->frames[i].first <= MAX_PARTS * (QUEUE - 1))
#define END_OF(v, i) ((int64_t) (v)->frames[i].first + PARTS_OF(v, i))
#define ELSEWHERE(v, i) (any_place < (v)->frames[i].first || any_place >= END_OF(v, i))
/* Such a partition has the table of the picture, and its rows. */
#define BELONGS(v, i) (ANY_PART(v).table == TABLE_OF(v, i) && ANY_PART(v).runs.at == (v)->frames[i].runs.at && ANY_PART(v).runs.number == (v)->frames[i].runs.number)
#define PART_STAYS(v, was) (any_place != ONE_OF(any_place, PARTITIONS) || (ANY_PART(v).table == was(ANY_PART(v).table) && ANY_PART(v).runs.at == was(ANY_PART(v).runs.at) && ANY_PART(v).runs.number == was(ANY_PART(v).runs.number)))
/* No two pictures share a partition. */
#define APART(v, count) every(other, QUEUE, other >= (count) || (FIRST_FITS(v, other) && (any_picture < 0 || any_picture >= (count) || other == any_picture || \
	(other < any_picture ? END_OF(v, other) <= ANY_FRAME(v).first : (v)->frames[other].first >= END_OF(v, ONE_OF(any_picture, QUEUE))))))
/* any_place isn't one of the partitions with coefficients at all. */
#define BEHIND_PARTS(v) (any_place >= (v)->parts || (v)->parts > MAX_PARTS * QUEUE)
#define OF_TABLE(v, table, count) (any_picture >= 0 && any_picture < (count) && TABLE_OF(v, ONE_OF(any_picture, QUEUE)) == (table))
#define WRITES_HEAD(v) (v)->prefix, (v)->head_size, (v)->head_bits, bytes((v)->head, sizeof((v)->head)), whole(&header), (v)->said.head
#define WRITES_TABLE(v) WRITES_HEAD(v), bytes((v)->vectors, sizeof((v)->vectors)), whole(counts), whole(branches), whole(probs), (v)->said.last, (v)->said.vectors
#define LIST_OF(v) bytes((v)->list, sizeof((v)->list))

/* Estimated costs have this unit for a squared error of 1 in a sample. Coefficients have two fractional bits, and
 * their squares have it, too. */
enum { COST_UNIT = 64 };

/* How the modes are chosen:
 * - BY_ERRORS: the smallest error. Large pictures need the most time, and so do many frames, see movie_new() in webp.c.
 * - GUESSES: also a guess of the bits, for two modes with large errors, and where one mode for all blocks is about as good as one for
 *   each. MORE_GUESSES: for up to three modes
 * - MOST_COSTS: the bits of the levels, for a few modes of each block, except where the errors are small. Photos would take 0.3 to 0.8 ms
 *   more for files that are 1 % smaller (EPYC 9V74), and screenshots 0.1. So only the macroblocks of is_drawn() get it, and the others one of the above.
 * - ALL_COSTS: this everywhere, and for modes with much larger errors, too */
enum { BY_ERRORS, GUESSES, MORE_GUESSES, MOST_COSTS, ALL_COSTS };
/* In macroblocks. So many take about 0.1 ms longer with MORE_GUESSES. Wide photos with 360 pixels in a row have 345 or 391, and some
 * of them already need nearly the 10 ms that Cloudflare gives a conversion. */
enum { SMALL_PICTURE = 300 };
/* Guesses make files about 2 % smaller at any size, but from about 450 x 450 pixels on, they take more than 0.4 ms. Costs would
 * make large screenshots 3 % smaller, but take 0.3 ms more for them, and 0.3 to 0.8 for scanned pages. */
enum { LARGE_PICTURE = 800 };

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
set_matrix(Matrix *m, int dc, int ac, int scale, float dead_dc, float dead_ac, int eighth)
PROMISE(
	needs(object(m, sizeof(Matrix)) && dc >= 4 && dc <= 1000 && ac >= 4 && ac <= 1000 && scale >= 1 && scale <= 4)
	needs(eighth >= 0 && eighth <= INT16_MAX)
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
	m->wide[0] = dc_then_ac(scale * dc, scale * ac);
	m->wide[1] = wasm_i16x8_splat(scale * ac);
	m->eighth = wasm_i16x8_splat(eighth);
	/* With these limits and prices, public pictures had the smallest files at the same quality. */
	const float step = scale * ac;
	const int limit = whole_number(0.63f * step);
	m->limit[0] = dc_then_ac(whole_number(0.5f * scale * dc), limit);
	m->limit[1] = wasm_i16x8_splat(limit);
	m->price = wasm_i32x4_splat(whole_number(0.25f / 8 * step * step));
	m->slope = wasm_i32x4_splat(whole_number(0.15f * step + 0.5f));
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
		/* Below Q80, rounding changes colors by more than what sharpen() makes up for. With the qualities that "auto" chooses, files only got 0.2 %
		 * smaller for the same look. Above Q90, too little is allowed: a screenshot was outside of our definition of correctness at Q92. */
		.allowed = quality < 80 || quality > 90 ? 0 : 1 + (100 - quality) / 10.f,
		.most_coarser = 2,
	};
}

void
vp8_tune_photo(Vp8Tuning *t)
{
	t->step = clamp(t->step + clamp(t->step / 10, 0, 2), 0, 127);
	/* Finer steps of means than 7 levels take many bytes, and nobody sees the difference. This is for Q90 and better. */
	const int finer = clamp(3 - t->step, -15, -8);
	t->mean = finer;
	t->second = (finer - 1) / 2;
	t->chroma_mean = finer;
	/* The colors of a photo are smoother. Below Q85, moving them only made files 0.3 % smaller for the same look, and that isn't worth the time. */
	if (t->allowed > 2.5f)
		t->allowed = 0;
	t->most_coarser = 1;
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

/* The small mode with the fewest bits for two neighbours */
static void
find_least(Prices *p)
PROMISE(needs(object(p, sizeof(Prices))) writes(*p))
{
	for (int above = 0; above < SUBMODES; above++)
	COUNTS(above, SUBMODES, whole(p))
		for (int left = 0; left < SUBMODES; left++)
		COUNTS(left, SUBMODES, whole(p))
		{
			const int32_t *const score = p->score[above][left];
			int least = score[0];
			for (int mode = 1; mode < SUBMODES; mode++)
			COUNTS(mode, SUBMODES, least)
				least = score[mode] < least ? score[mode] : least;
			p->least[above][left] = least;
		}
}

int
vp8_step(int quality)
{
	Vp8Tuning t;
	vp8_tuning(&t, quality);
	return vp8_ac_steps[clamp(t.step, 0, 127)];
}

/* The bits of these modes with the steps of `ac` */
static void
set_prices(Prices *p, const Vp8Tuning *t, int ac)
PROMISE(
	needs(object(p, sizeof(Prices)) && object(t, sizeof(Vp8Tuning)) && ac >= 4 && ac <= 284)
	writes(*p)
)
{
	const float bit = t->submode_weight * ac * ac;
	for (int above = 0; above < SUBMODES; above++)
	COUNTS(above, SUBMODES, whole(p))
		for (int left = 0; left < SUBMODES; left++)
		COUNTS(left, SUBMODES, whole(p))
			submode_scores(p->score[above][left], submode_cost[above][left], bit);
	find_least(p);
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

/* Everything else that depends on the steps */
static void
set_steps(Settings *s, const Vp8Tuning *t)
PROMISE(
	needs(object(s, sizeof(Settings)) && object(t, sizeof(Vp8Tuning)))
	writes(*s)
)
{
	const int dc = vp8_dc_steps[clamp(t->step + t->mean, 0, 127)], ac = vp8_ac_steps[t->step];
	set_scores(s, t, ac);
	/* A bit costs 0.025 squared steps. With this, public pictures had the smallest files at the same quality. */
	const int eighth = ac * ac / 5;
	set_matrix(&s->small, dc, ac, 4, t->dead_dc, t->dead_ac, eighth);
	set_least(&s->small, ac, 4, t->least, t->least_slope);
	s->large = s->small;
	s->large.inverse[0] = wasm_i16x8_replace_lane(s->large.inverse[0], 0, 0);
	s->large.step[0] = wasm_i16x8_replace_lane(s->large.step[0], 0, 0);
	const int place = clamp(t->step + t->second, 0, 127), second_ac = vp8_ac_steps[place] * 155 / 100;
	const int wide = second_ac < 8 ? 8 : second_ac;
	set_matrix(&s->second, 2 * vp8_dc_steps[place], wide, 1, t->dead_dc, t->dead_dc, (eighth + 2) / 4); /* An error counts four times there. */
	s->second_share = whole_number(256.f * (4 * ac) * (4 * ac) / (wide * wide)); /* A level costs the same in both. */
	set_matrix(&s->chroma, vp8_dc_steps[clamp(t->step + t->chroma_mean, 0, 117)], ac, 4,
		t->dead_chroma, t->dead_chroma, eighth);
	s->penalty = whole_number(t->split_penalty * ac * ac);
	const float waves = least_error(&s->small, 8), means = least_error(&s->second, 4);
	s->quiet = whole_number(waves < means ? waves : means);
	s->quiet_chroma = whole_number(least_error(&s->chroma, 8));
	/* Without any error, there are no levels at any quality. */
	s->quiet += !s->quiet;
	s->quiet_chroma += !s->quiet_chroma;
}

/* The indices of steps that are about 0.84 and 1.16 times as large. With these, the points of public pictures stay the same on average. */
static int
finer_step(int step)
PROMISE(needs(step >= 0 && step <= 127) writes() gives(returned >= 0 && returned <= step))
{
	int i = step;
	while (i > 0 && 32 * vp8_ac_steps[i - 1] >= 27 * vp8_ac_steps[step])
	LOOP(writes(i) keeps(i >= 0 && i <= step) lessens(i))
		i--;
	return i;
}

static int
coarser_step(int step)
PROMISE(needs(step >= 0 && step <= 127) writes() gives(returned >= step && returned <= 127))
{
	int i = step;
	while (i < 127 && 32 * vp8_ac_steps[i + 1] <= 37 * vp8_ac_steps[step])
	LOOP(writes(i) keeps(i >= step && i <= 127) lessens(127 - i))
		i++;
	return i;
}

/* Level 40 of libwebp, for a single segment */
static int
smoothing_for(int step)
PROMISE(needs(step >= 0 && step <= 127) writes() gives(returned >= 0 && returned <= 63))
{
	const int level = (vp8_ac_steps[step] >> 2) * 200 / 256;
	return level < 2 ? 0 : level > 63 ? 63 : level;
}

static void
set_quantizers(Vp8 *v, int coarser)
PROMISE(
	needs(ENCODER(v) && coarser >= 0 && coarser <= 2)
	writes(v->settings, v->prices, v->has_flat, v->has_varied, bytes(v->steps, sizeof(v->steps)), v->tuning, v->filter, v->coarser)
)
{
	Vp8Tuning *const t = &v->tuning;
	t->step = clamp(t->step, 0, 127);
	t->mean = clamp(t->mean, -15, 15);
	t->second = clamp(t->second, -15, 15);
	t->chroma_mean = clamp(t->chroma_mean, -15, 15);
	Vp8Tuning now = *t;
	now.step = clamp(t->step + coarser, 0, 127);
	v->coarser = coarser;
	set_steps(&v->settings, &now);
	set_prices(&v->prices, &now, vp8_ac_steps[now.step]);
	v->has_flat = vp8_dc_steps[clamp(now.step + t->chroma_mean, 0, 117)] >= COARSE_COLOR;
	v->steps[USUAL_STEPS] = now.step;
	v->steps[FINER_STEPS] = finer_step(now.step);
	v->steps[COARSER_STEPS] = coarser_step(now.step);
	v->steps[FLAT_STEPS] = FLAT_STEP;
	v->has_varied = t->varied && v->steps[FINER_STEPS] < v->steps[COARSER_STEPS];
	v->filter = t->filter >= 0 ? t->filter : smoothing_for(now.step);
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
	v->one_kind = 0;
}

Vp8 *
vp8_new(const Vp8Tuning *t)
{
	if (!ready) {
		symbol_tables();
		block_tables();
		Vp8Tuning usual;
		vp8_tuning(&usual, 50);
		usual.step = FLAT_STEP;
		set_steps(&flat, &usual);
		set_prices(&flat_prices, &usual, vp8_ac_steps[FLAT_STEP]);
		ready = 1;
	}
	Vp8 *const v = aligned_alloc(16, sizeof(*v));
	if (!v)
		return NULL;
	/* add_picture() begins with the row above. */
	memset(v, 0, offsetof(Vp8, above));
	v->tuning = *t;
	set_quantizers(v, 0);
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

/* The colors of BT.601 with the range of video. The alpha of opaque pixels supplies the constant terms. */
static const Shades SHADES = {
	.bright = { PAIRS(3208, 8414), PAIRS(16520, 2120) },
	.first = { PAIRS(14392, -4857), PAIRS(-9535, 16512) },
	.second = { PAIRS(-2340, 14392), PAIRS(-12052, 16512) },
	.m = PAIRS(-4579, -8115), .p = PAIRS(20117, 10371), .q = FOURS(0.92241f),
	.scale = FOURS(219.f / 255), .start = FOURS(16.5f),
};

/* Do the colors of two neighbouring groups differ by more than `limit`? A decoder mixes these. Zero stands for a group that nobody
 * sees. */
INLINE int
uneven_groups(const vec color[8], int clear, int limit)
{
	const vec zero = wasm_i32x4_splat(0);
	vec apart = zero;
	for (int y = 0; y < 8; y++) {
		const vec c = color[y], next = wasm_i8x16_shuffle(c, c, 1, 2, 3, 4, 5, 6, 7, 7, 9, 10, 11, 12, 13, 14, 15, 15), below = color[y < 7 ? y + 1 : y];
		vec beside = wasm_v128_or(wasm_u8x16_sub_sat(c, next), wasm_u8x16_sub_sat(next, c)), down = wasm_v128_or(wasm_u8x16_sub_sat(c, below), wasm_u8x16_sub_sat(below, c));
		if (clear) {
			const vec none = wasm_i8x16_eq(c, zero);
			beside = wasm_v128_andnot(beside, wasm_v128_or(none, wasm_i8x16_eq(next, zero)));
			down = wasm_v128_andnot(down, wasm_v128_or(none, wasm_i8x16_eq(below, zero)));
		}
		apart = wasm_u8x16_max(apart, wasm_u8x16_max(beside, down));
	}
	return wasm_v128_any_true(wasm_u8x16_gt(apart, wasm_i8x16_splat(limit)));
}

/* Are all pixels of a macroblock like the first one? */
/* Proof: any-loads */
INLINE int
single_color(const uint8_t *p, int stride)
PROMISE(needs(stride >= 0 && stride <= 1 << 16 && object(p, 15 * stride + 64)) writes())
{
	const vec first = wasm_v128_load32_splat(p);
	for (int y = 0; y < 16; y++) {
		const uint8_t *const row = p + y * stride;
		const vec a = wasm_v128_or(wasm_v128_xor(wasm_v128_load(row), first), wasm_v128_xor(wasm_v128_load(row + 16), first));
		const vec b = wasm_v128_or(wasm_v128_xor(wasm_v128_load(row + 32), first), wasm_v128_xor(wasm_v128_load(row + 48), first));
		if (wasm_v128_any_true(wasm_v128_or(a, b)))
			return 0;
	}
	return 1;
}

/* The samples of a macroblock whose pixels are all like this one, the same as those of import_rows() */
/* Proof: any-loads */
INLINE void
import_single(Blocks *b, const uint8_t *p)
PROMISE(needs(object(b, sizeof(Blocks)) && object(p, 4)) writes(*b))
{
	const vec pixel = wasm_v128_load32_splat(p), br = wasm_v128_and(pixel, SPLAT16(0xff)), ga = wasm_u16x8_shr(pixel, 8);
	const vec four_br = wasm_i16x8_shl(br, 2), four_ga = wasm_i16x8_shl(ga, 2);
	const vec light = weigh_shades(br, ga, SHADES.bright, 15), u = weigh_shades(four_br, four_ga, SHADES.first, 17), v = weigh_shades(four_br, four_ga, SHADES.second, 17);
	const vec wide[3] = { wasm_i16x8_narrow_i32x4(light, light), wasm_i16x8_narrow_i32x4(u, u), wasm_i16x8_narrow_i32x4(v, v) };
	const vec y = wasm_u8x16_narrow_i16x8(wide[0], wide[0]);
	for (int i = 0; i < 16; i++) {
		b->luma[i] = y;
		b->wide_luma[2 * i] = b->wide_luma[2 * i + 1] = wide[0];
	}
	for (int k = 0; k < 2; k++)
		for (int i = 0; i < 4; i++) {
			b->chroma[4 * k + i] = wasm_u8x16_narrow_i16x8(wide[1 + k], wide[1 + k]);
			b->wide_chroma[8 * k + 2 * i] = b->wide_chroma[8 * k + 2 * i + 1] = wide[1 + k];
		}
}

/* The largest differences between the pixels of each group of 2 x 2 */
/* Proof: any-loads */
STEP vec
far_in_groups(const uint8_t *p, int stride)
PROMISE(needs(stride >= 0 && stride <= 1 << 16 && object(p, 15 * stride + 64)) writes())
{
	vec far = wasm_i32x4_splat(0);
	for (int y = 0; y < 16; y += 2)
		for (int i = 0; i < 4; i++) {
			const vec a = tones_of_pixels(wasm_v128_load(p + y * stride + 16 * i)), b = tones_of_pixels(wasm_v128_load(p + (y + 1) * stride + 16 * i));
			far = farther(farther(far, a, b), a, wasm_i32x4_shuffle(a, a, 1, 0, 3, 2));
		}
	return far;
}

/* How the colors of a picture are compared, to find the macroblocks that need more than plain means: see comparison_for(). In an
 * animation, they aren't, because the same pixels have to stay the same in all frames. In a large picture, only groups are, because
 * the rest takes too long. */
enum { NOT_COMPARED, ONLY_GROUPS, ALL_COMPARED };

/* For the three functions below: the samples of a macroblock from opaque pixels */
INLINE int
import_opaque(Blocks *b, const uint8_t *p, int stride, int comparison)
{
	const vec even = SPLAT16(0xff);
	vec row[16], color[8], low = SPLAT16(255), high = SPLAT16(-255);
	for (int y = 0; y < 16; y += 2) {
		const uint8_t *const first = p + y * stride, *const second = first + stride;
		vec br[4], ga[4], light[2][4];
		for (int i = 0; i < 4; i++) {
			const vec a = wasm_v128_load(first + 16 * i), b = wasm_v128_load(second + 16 * i);
			const vec a_br = wasm_v128_and(a, even), a_ga = wasm_u16x8_shr(a, 8);
			const vec b_br = wasm_v128_and(b, even), b_ga = wasm_u16x8_shr(b, 8);
			light[0][i] = weigh_shades(a_br, a_ga, SHADES.bright, 15);
			light[1][i] = weigh_shades(b_br, b_ga, SHADES.bright, 15);
			br[i] = wasm_i16x8_add(a_br, b_br);
			ga[i] = wasm_i16x8_add(a_ga, b_ga);
			if (comparison != ALL_COMPARED)
				continue;
			const vec a_tones = tones_of(a_br, a_ga), b_tones = tones_of(b_br, b_ga);
			low = wasm_i16x8_min(low, wasm_i16x8_min(a_tones, b_tones));
			high = wasm_i16x8_max(high, wasm_i16x8_max(a_tones, b_tones));
		}
		for (int i = 0; i < 2; i++)
			row[y + i] = wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(light[i][0], light[i][1]),
				wasm_i16x8_narrow_i32x4(light[i][2], light[i][3]));
		const vec br0 = add_neighbours(br[0], br[1]), br1 = add_neighbours(br[2], br[3]);
		const vec ga0 = add_neighbours(ga[0], ga[1]), ga1 = add_neighbours(ga[2], ga[3]);
		color[y / 2] = wasm_u8x16_narrow_i16x8(
			wasm_i16x8_narrow_i32x4(weigh_shades(br0, ga0, SHADES.first, 17), weigh_shades(br1, ga1, SHADES.first, 17)),
			wasm_i16x8_narrow_i32x4(weigh_shades(br0, ga0, SHADES.second, 17), weigh_shades(br1, ga1, SHADES.second, 17)));
	}
	store_light(b, row);
	store_colors(b, color);
	if (comparison == NOT_COMPARED)
		return 0;
	if (comparison == ONLY_GROUPS)
		return uneven_groups(color, 0, STRONG_GROUPS);
	/* If all colors of the macroblock are near each other, those of neighbours are, too. */
	const vec middle = wasm_i16x8_max(high, wasm_i32x4_shuffle(high, high, 1, 0, 3, 2)), least = wasm_i16x8_min(low, wasm_i32x4_shuffle(low, low, 1, 0, 3, 2));
	const vec most = wasm_i16x8_max(middle, wasm_i32x4_shuffle(middle, middle, 2, 3, 0, 1)), all = wasm_i16x8_min(least, wasm_i32x4_shuffle(least, least, 2, 3, 0, 1));
	return uneven_groups(color, 0, UNEVEN_GROUPS) | 2 * wasm_v128_any_true(wasm_i16x8_gt(wasm_i16x8_sub(most, all), SPLAT16(UNEVEN)));
}

/* Bit 0 of the result: the colors of its groups are uneven. Bit 1: those of single pixels could be, because they aren't all near
 * each other. */
STEP int
import_rows(Blocks *b, const uint8_t *p, int stride)
PROMISE(
	needs(object(b, sizeof(Blocks)) && stride >= 0 && stride <= 1 << 16 && object(p, 15 * stride + 64))
	writes(*b)
)
{
	return import_opaque(b, p, stride, ALL_COMPARED);
}

/* For large pictures. Returns whether some groups have very different colors. */
STEP int
import_large(Blocks *b, const uint8_t *p, int stride)
PROMISE(
	needs(object(b, sizeof(Blocks)) && stride >= 0 && stride <= 1 << 16 && object(p, 15 * stride + 64))
	writes(*b)
)
{
	return import_opaque(b, p, stride, ONLY_GROUPS);
}

/* For animations */
STEP void
import_plain(Blocks *b, const uint8_t *p, int stride)
PROMISE(
	needs(object(b, sizeof(Blocks)) && stride >= 0 && stride <= 1 << 16 && object(p, 15 * stride + 64))
	writes(*b)
)
{
	import_opaque(b, p, stride, NOT_COMPARED);
}

/* The samples of a macroblock from opaque pixels. The color of a group is the plain mean of its four pixels.
 * Returns whether some of these colors are so different that sharpen() is worth it. */
INLINE int
import_pixels(Blocks *b, const uint8_t *p, int stride, int comparison)
{
	if (single_color(p, stride)) {
		import_single(b, p);
		return 0;
	}
	if (comparison == NOT_COMPARED) {
		import_plain(b, p, stride);
		return 0;
	}
	if (comparison == ONLY_GROUPS)
		return import_large(b, p, stride);
	const int uneven = import_rows(b, p, stride);
	return uneven == 2 ? wasm_v128_any_true(wasm_i16x8_gt(far_in_groups(p, stride), SPLAT16(UNEVEN))) : uneven & 1;
}

/* The colors of a macroblock and of the groups around it. p is two pixels above and to the left
 * of the macroblock, and has two more on all sides. */
/* Proof: any-loads */
STEP int
find_groups(Groups *u, Groups *v, const uint8_t *p, int stride)
PROMISE(
	needs(object(u, sizeof(Groups)) && object(v, sizeof(Groups)) && stride >= 0 && stride <= 1 << 16 && object(p, 19 * stride + 80))
	writes(*u, *v)
)
{
	const vec middle = SPLAT16(128);
	vec tied = wasm_i32x4_splat(0);
	for (int y = 0; y < 10; y += 2) {
		const uint8_t *const from[2] = { p + 2 * y * stride, p + (2 * y + 2) * stride };
		for (int k = 0; k < 2; k++) {
			const Tints a = tints_of(from[k], from[k] + 16, stride, &tied, &SHADES), b = tints_of(from[k] + 32, from[k] + 48, stride, &tied, &SHADES);
			wasm_v128_store(u->of[y + k], wasm_i16x8_sub(wasm_i16x8_narrow_i32x4(a.first, b.first), middle));
			wasm_v128_store(v->of[y + k], wasm_i16x8_sub(wasm_i16x8_narrow_i32x4(a.second, b.second), middle));
		}
		/* The last two groups of both rows */
		const Tints last = tints_of(from[0] + 64, from[1] + 64, stride, &tied, &SHADES);
		const vec c = wasm_i16x8_sub(wasm_i16x8_narrow_i32x4(last.first, last.second), middle);
		wasm_v128_store32_lane(u->of[y] + 8, c, 0);
		wasm_v128_store32_lane(u->of[y + 1] + 8, c, 1);
		wasm_v128_store32_lane(v->of[y] + 8, c, 2);
		wasm_v128_store32_lane(v->of[y + 1] + 8, c, 3);
	}
	return wasm_v128_any_true(tied);
}

/* How far the colors of the groups of a macroblock should move, in levels */
typedef struct {
	vec u[8], v[8];
	vec by_u[8][2], by_v[8][2];     /* how far the brightness has to move for each level of these, so that the light stays the same */
} Moves;

/* The sums of the squares of blue, green and red in each group: from two rows of eight pixels, each channel in a vector */
INLINE void
add_squares_of(vec sum[3], const vec c[3])
{
	for (int i = 0; i < 3; i++)
		sum[i] = wasm_i32x4_add(sum[i], wasm_i32x4_dot_i16x8(c[i], c[i]));
}

/* Eight pixels: blue, green and red */
INLINE void
load_channels(vec c[3], const uint8_t *p)
{
	const vec x = wasm_v128_load(p), y = wasm_v128_load(p + 16);
	const vec a = wasm_i8x16_shuffle(x, x, 0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15), b = wasm_i8x16_shuffle(y, y, 0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
	const vec blue_green = zip_low32(a, b);
	c[0] = wasm_u16x8_extend_low_u8x16(blue_green);
	c[1] = wasm_u16x8_extend_high_u8x16(blue_green);
	c[2] = wasm_u16x8_extend_low_u8x16(zip_high32(a, b));
}

/* How far four colors should move, from how much light is missing in blue, green and red. This is less than all of it, because the
 * brightness moves, too. */
INLINE vec
move_for(const vec missing[3], float blue, float green, float red)
{
	const vec sum = wasm_f32x4_add(wasm_f32x4_add(wasm_f32x4_mul(missing[0], wasm_f32x4_splat(blue)), wasm_f32x4_mul(missing[1], wasm_f32x4_splat(green))), wasm_f32x4_mul(missing[2], wasm_f32x4_splat(red)));
	/* These are less than 256. rounded() is for numbers that aren't negative. */
	return wasm_i32x4_sub(rounded(wasm_f32x4_add(sum, SPLATF(256.f))), SPLAT32(256));
}

/* Not zero where one of eight groups has another color than the one to its left or right */
INLINE vec
differs_beside(const Neighbours *own)
{
	return wasm_v128_or(wasm_v128_xor(own->own, own->left), wasm_v128_xor(own->own, own->right));
}

/* The brightness of a macroblock with these colors around each pixel. With `moves`, also how far its colors should move, so that a decoder shows as
 * much light of each channel in each group as the source has. */
INLINE void
find_light(vec row[16], const uint8_t *p, int stride, const Groups *u, const Groups *v, Moves *moves)
{
	for (int y = 0; y < 8; y++) {
		const Neighbours own_u = neighbours_of(u->of[y + 1]), own_v = neighbours_of(v->of[y + 1]);
		const vec zero = wasm_i32x4_splat(0);
		vec edge = wasm_v128_or(differs_beside(&own_u), differs_beside(&own_v));
		vec is[2][3] = { { zero, zero, zero }, { zero, zero, zero } }, was[2][3] = { { zero, zero, zero }, { zero, zero, zero } };
		for (int k = 0; k < 2; k++) {
			const uint8_t *const from = p + (2 * y + k) * stride;
			const Neighbours other_u = neighbours_of(u->of[y + 2 * k]), other_v = neighbours_of(v->of[y + 2 * k]);
			vec mixed_u[2], mixed_v[2];
			mix_tints(mixed_u, &own_u, &other_u);
			mix_tints(mixed_v, &own_v, &other_v);
			const vec light = row[2 * y + k] = right_row(from, mixed_u, mixed_v, &SHADES);
			edge = wasm_v128_or(edge, wasm_v128_or(wasm_v128_xor(own_u.own, other_u.own), wasm_v128_xor(own_v.own, other_v.own)));
			for (int i = 0; i < 2 && moves; i++) {
				vec source[3], shown[3];
				load_channels(source, from + 32 * i);
				shown_with_colors(shown, i ? wasm_u16x8_extend_high_u8x16(light) : wasm_u16x8_extend_low_u8x16(light), mixed_u[i], mixed_v[i]);
				add_squares_of(was[i], source);
				add_squares_of(is[i], shown);
			}
		}
		if (!moves)
			continue;
		vec move[2][2];
		for (int i = 0; i < 2; i++) {
			vec missing[3], root[3];
			for (int c = 0; c < 3; c++) {
				root[c] = wasm_f32x4_sqrt(wasm_f32x4_convert_i32x4(is[i][c]));
				missing[c] = wasm_f32x4_sub(wasm_f32x4_sqrt(wasm_f32x4_convert_i32x4(was[i][c])), root[c]);
			}
			/* Seven tenths of the usual factors, and the root of a sum of four squares is twice that of their mean. */
			move[0][i] = move_for(missing, .35f / 255 * 112.f, .35f / 255 * -74.203f, .35f / 255 * -37.797f);
			move[1][i] = move_for(missing, .35f / 255 * -18.214f, .35f / 255 * -93.786f, .35f / 255 * 112.f);
			/* The light is a sum of squares, so each channel counts by its weight and by how strong it is. In 1/16 of a level */
			const vec green = wasm_f32x4_mul(root[1], SPLATF(92.f)), blue = wasm_f32x4_mul(root[0], SPLATF(9.f)), red = wasm_f32x4_mul(root[2], SPLATF(27.f));
			const vec part = wasm_f32x4_div(SPLATF(-16 * 219.f / 255), wasm_f32x4_add(wasm_f32x4_add(green, blue), wasm_f32x4_add(red, SPLATF(1.f))));
			moves->by_u[y][i] = wasm_f32x4_mul(part, wasm_f32x4_sub(wasm_f32x4_mul(blue, SPLATF(2.017f)), wasm_f32x4_mul(green, SPLATF(.3917f))));
			moves->by_v[y][i] = wasm_f32x4_mul(part, wasm_f32x4_sub(wasm_f32x4_mul(red, SPLATF(1.596f)), wasm_f32x4_mul(green, SPLATF(.8129f))));
		}
		/* A group with the same color as those beside it stays. A bright color could otherwise move in a flat area, because a file only has whole
		 * numbers for it. */
		const vec flat = wasm_i16x8_eq(edge, zero);
		moves->u[y] = wasm_v128_andnot(wasm_i16x8_narrow_i32x4(move[0][0], move[0][1]), flat);
		moves->v[y] = wasm_v128_andnot(wasm_i16x8_narrow_i32x4(move[1][0], move[1][1]), flat);
	}
}

/* Colors move by at most this many levels. */
#define FARTHEST 3
/* If the squares of all moves in a macroblock have a smaller sum, they aren't worth the time. */
#define FEW_MOVES 64

INLINE vec
at_most(vec move, int farthest)
{
	return wasm_i16x8_max(wasm_i16x8_splat(-farthest), wasm_i16x8_min(wasm_i16x8_splat(farthest), move));
}

/* The sum of the squares of the 64 moves of a color, if none is farther than this */
INLINE int
squares_of_moves(const vec move[8], int farthest)
{
	vec sum = wasm_i32x4_splat(0);
	for (int y = 0; y < 8; y++) {
		const vec near = at_most(move[y], farthest);
		sum = wasm_i32x4_add(sum, wasm_i32x4_dot_i16x8(near, near));
	}
	sum = wasm_i32x4_add(sum, wasm_i64x2_shuffle(sum, sum, 1, 0));
	return wasm_i32x4_extract_lane(sum, 0) + wasm_i32x4_extract_lane(sum, 1);
}

/* Move a color of a macroblock by at most `farthest`, and by less if the sum of the squares would be above `most`. `in` says where the picture
 * ends, or is NULL inside of it. */
INLINE void
move_colors(Groups *to, const Groups *from, const vec move[8], int farthest, int most, const Inside *in)
{
	for (int i = 0; i < FARTHEST && squares_of_moves(move, farthest) > most; i++)
		farthest--;
	*to = *from;
	for (int y = 0; y < 8; y++) {
		const vec color = wasm_i16x8_add(wasm_v128_load(from->of[y + 1] + 1), at_most(move[y], farthest));
		wasm_v128_store(to->of[y + 1] + 1, wasm_i16x8_max(SPLAT16(-112), wasm_i16x8_min(SPLAT16(112), color)));
	}
	if (in)
		repeat_groups(to, in);
}

/* Move the brightness of a macroblock with its colors, so that each pixel keeps its luminance. This is a bit less exact than right_row(), and much
 * faster. If the sum of the squares would be above `most` in one of the quarters, this returns 0, and nothing moves. */
INLINE int
move_light(vec row[16], const Groups *u, const Groups *v, const Groups *new_u, const Groups *new_v, const Moves *m, int most, const Inside *in)
{
	Groups light = { 0 };
	int too_much = 0;
	for (int half = 0; half < 8; half += 4) {
		vec squares = SPLAT32(0);
		for (int i = 0; i < 4; i++) {
			const int y = half + i;
			const vec a = wasm_i16x8_sub(wasm_v128_load(new_u->of[y + 1] + 1), wasm_v128_load(u->of[y + 1] + 1));
			const vec b = wasm_i16x8_sub(wasm_v128_load(new_v->of[y + 1] + 1), wasm_v128_load(v->of[y + 1] + 1));
			const vec low = wasm_f32x4_add(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(wasm_i32x4_extend_low_i16x8(a)), m->by_u[y][0]), wasm_f32x4_mul(wasm_f32x4_convert_i32x4(wasm_i32x4_extend_low_i16x8(b)), m->by_v[y][0]));
			const vec high = wasm_f32x4_add(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(wasm_i32x4_extend_high_i16x8(a)), m->by_u[y][1]), wasm_f32x4_mul(wasm_f32x4_convert_i32x4(wasm_i32x4_extend_high_i16x8(b)), m->by_v[y][1]));
			const vec both = wasm_i16x8_narrow_i32x4(wasm_i32x4_trunc_sat_f32x4(low), wasm_i32x4_trunc_sat_f32x4(high));
			wasm_v128_store(light.of[y + 1] + 1, both);
			squares = wasm_i32x4_add(squares, wasm_i32x4_dot_i16x8(both, both));
		}
		/* Four pixels for each group, and squares of sixteenths */
		squares = wasm_i32x4_add(squares, wasm_i32x4_shuffle(squares, squares, 1, 0, 3, 2));
		too_much |= wasm_v128_any_true(wasm_i32x4_gt(squares, wasm_i32x4_splat(64 * most)));
	}
	if (too_much)
		return 0;
	if (in)
		repeat_groups(&light, in);
	for (int y = 0; y < 8; y++) {
		const Neighbours own = neighbours_of(light.of[y + 1]);
		for (int k = 0; k < 2; k++) {
			const Neighbours other = neighbours_of(light.of[y + 2 * k]);
			vec mixed[2];
			mix_tints(mixed, &own, &other);
			vec *const to = &row[2 * y + k];
			const vec low = wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(*to), wasm_i16x8_shr(wasm_i16x8_add(mixed[0], SPLAT16(128)), 8));
			const vec high = wasm_i16x8_add(wasm_u16x8_extend_high_u8x16(*to), wasm_i16x8_shr(wasm_i16x8_add(mixed[1], SPLAT16(128)), 8));
			*to = wasm_u8x16_narrow_i16x8(low, high);
		}
	}
	return 1;
}

/* The samples of a macroblock from opaque pixels again. Its groups have about these colors, and its brightness is the one with which a decoder
 * shows the luminance of each pixel. A decoder mixes the colors of neighbouring groups, and cuts off what is brighter than white or darker than
 * black. So a group can show more or less blue, green and red light than the source has. Its color moves a bit to make up for that.
 *
 * `allowed` is how much the mean of 8 x 8 samples may be wrong at this quality, see native/proofs/Spec/Loss.lean. A square may have about 14 times
 * that as the root of the sum of its squares, and rounding takes half of it. The moves of a color get 6 times it, and those of the brightness 4.9
 * times. No file of our public pictures was outside of the definition then. If nothing is allowed, nothing moves. */
/* Proof: any-loads */
STEP void
sharpen(Blocks *b, const uint8_t *p, int stride, const Groups *u, const Groups *v, const Inside *in, float allowed)
PROMISE(
	needs(object(b, sizeof(Blocks)) && stride >= 0 && stride <= 1 << 16 && object(p, 15 * stride + 64))
	needs(object(u, sizeof(Groups)) && object(v, sizeof(Groups)) && (!in || INSIDE(in)))
	writes(*b)
)
{
	const vec middle = SPLAT16(128);
	vec row[16], color[8];
	Moves moves;
	Groups new_u, new_v;
	const int most = (int) (36 * allowed * allowed), most_light = (int) (24 * allowed * allowed);
	find_light(row, p, stride, u, v, allowed > 0 ? &moves : NULL);
	if (allowed > 0 && squares_of_moves(moves.u, FARTHEST) + squares_of_moves(moves.v, FARTHEST) >= FEW_MOVES)
		for (int farthest = FARTHEST; farthest > 0; farthest >>= 1) {
			move_colors(&new_u, u, moves.u, farthest, most, in);
			move_colors(&new_v, v, moves.v, farthest, most, in);
			if (move_light(row, u, v, &new_u, &new_v, &moves, most_light, in)) {
				u = &new_u;
				v = &new_v;
				b->moved = 1;
				break;
			}
		}
	for (int y = 0; y < 8; y++)
		color[y] = wasm_u8x16_narrow_i16x8(wasm_i16x8_add(wasm_v128_load(u->of[y + 1] + 1), middle), wasm_i16x8_add(wasm_v128_load(v->of[y + 1] + 1), middle));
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
	const vec zero = wasm_i32x4_splat(0);
	for (int y = 0; y < 16; y += 2) {
		Shares sum[4];
		vec light[2][4];
		for (int i = 0; i < 4; i++) {
			sum[i] = (Shares) { zero, zero };
			for (int k = 0; k < 2; k++) {
				vec transparent;
				const Shares c = add_shares(&sum[i], wasm_v128_load(p + (y + k) * stride + 16 * i), &transparent);
				light[k][i] = wasm_v128_andnot(weigh_shades(c.br, c.ga, SHADES.bright, 15), transparent);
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

/* A decoder gives a pixel 9 sixteenths of the color of its own group, 3 of each group beside that one, and 1 of the one across the
 * corner. At the edges of the picture, a group is missing, and the next one counts for it. There, 3 and 1 are 4. So a pixel
 * around a group can show more of its color than its own four, if these are nearly transparent. Then the color comes from
 * all 16. This can only be if the group is FAINT: 9 times as much alpha is more than 4 * 255. */
_Static_assert(9 * FAINT > 4 * 255, "a group that isn't faint keeps its own color");

/* The largest alpha of the pixels beside each of eight groups, and of those above and below. rows[i][k] has k more columns than
 * the pixels to the left of these groups, and is for the outer or the inner two of four rows. */
INLINE vec
most_beside(const vec rows[2][3])
{
	const vec low = SPLAT16(0xff);
	const vec beside = wasm_i16x8_max(wasm_v128_and(rows[1][0], low), wasm_u16x8_shr(rows[1][2], 8));
	return wasm_i16x8_max(beside, wasm_i16x8_max(wasm_v128_and(rows[0][1], low), wasm_u16x8_shr(rows[0][1], 8)));
}

INLINE void
load_around(vec rows[2][3], const uint8_t *alpha, int across)
{
	for (int i = 0; i < 3; i++) {
		rows[0][i] = wasm_u8x16_max(wasm_v128_load(alpha + i), wasm_v128_load(alpha + 3 * across + i));
		rows[1][i] = wasm_u8x16_max(wasm_v128_load(alpha + across + i), wasm_v128_load(alpha + 2 * across + i));
	}
}

/* For which ones of eight groups is that so? `most` has the largest alpha of their own pixels. The other alpha begins with the pixel
 * above and to the left of these. `last` is the same for only those pixels where a group is missing, or NULL. */
INLINE vec
surrounded(vec most, const uint8_t *alpha, const uint8_t *last, int across)
{
	vec rows[2][3];
	load_around(rows, alpha, across);
	const vec nine = wasm_i16x8_mul(most, SPLAT16(9)), corners = wasm_i16x8_max(wasm_v128_and(rows[0][0], SPLAT16(0xff)), wasm_u16x8_shr(rows[0][2], 8));
	vec shown = wasm_i16x8_max(wasm_i16x8_mul(most_beside(rows), SPLAT16(3)), corners);
	if (last) {
		load_around(rows, last, across);
		shown = wasm_i16x8_max(shown, wasm_i16x8_shl(most_beside(rows), 2));
	}
	return wasm_i16x8_lt(nine, shown);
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
	int guesses;                 /* as in Vp8Tuning */
	float allowed;               /* how much the mean of 8 x 8 samples may be wrong at this quality, in levels */
	enum Effort effort;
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
	float allowed;
	int effort, otherwise;       /* how modes are chosen, and how where costs hardly pay */
	int large;                   /* more macroblocks than LARGE_PICTURE */
	int stride, width, height;
	int above, below;            /* so many more rows of pixels before and behind these are there: up to 2 */
} Strip;

INLINE int
comparison_for(const Strip *s)
{
	return s->moving ? NOT_COMPARED : s->large ? ONLY_GROUPS : ALL_COMPARED;
}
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

/* Copy the pixels of a macroblock at the edge of the picture and of those right around it, and their alpha. */
static void
copy_touching(const Strip *s, int left)
PROMISE(
	needs(STRIP(s) && !s->y && s->alpha != NULL && left >= 0 && left < s->width)
	writes(whole(&around))
)
{
	const int start = left ? left - 1 : 0, skipped = left ? 0 : 1, n = s->width - start < 18 - skipped ? s->width - start : 18 - skipped;
	/* A decoder misses a group beside each pixel of the first column and row, and of the last ones if their number is even. */
	const int end = s->width % 2 == 0 && s->width - left <= 16 ? s->width - left : 0;
	memset(&around, 0, sizeof(around));
	for (int i = 0; i < 18; i++)
	COUNTS(i, 18, whole(&around))
	{
		const int row = s->above + i - 1;
		if (row >= 0 && row < STRIP_ROWS(s)) {
			memcpy(around.alpha[i] + skipped, s->alpha + row * s->width + start, n & 31);
			memcpy(around.pixels[i] + skipped, s->bgra + row * s->stride + 4 * start, 4 * (n & 31));
			if ((row == 0 && !s->above) || (row == STRIP_ROWS(s) - 1 && !s->below && s->height % 2 == 0))
				memcpy(around.last[i], around.alpha[i], sizeof(around.last[i]));
			if (!left)
				around.last[i][1] = around.alpha[i][1];
			if (end)
				around.last[i][end] = around.alpha[i][end];
		}
	}
}

/* The largest alpha of the 2 x 2 pixels of each sample. p has all pixels of the macroblock. A frame of an animation can keep
 * some that it doesn't show. They have alpha here, but not in the plane of the frame. */
STEP void
most_alpha(vec most[8], const uint8_t *p, int stride)
PROMISE(
	needs(stride >= 0 && stride <= 1 << 16 && object(p, 15 * stride + 64) && object(most, 8 * sizeof(vec)))
	writes(whole(most))
)
{
	for (int y = 0; y < 8; y++) {
		const uint8_t *const row = p + 2 * y * stride;
		vec pair[2];
		for (int i = 0; i < 2; i++) {
			const vec a = wasm_u8x16_max(wasm_v128_load(row + 32 * i), wasm_v128_load(row + stride + 32 * i));
			const vec b = wasm_u8x16_max(wasm_v128_load(row + 32 * i + 16), wasm_v128_load(row + stride + 32 * i + 16));
			pair[i] = wasm_i16x8_narrow_i32x4(wasm_u32x4_shr(a, 24), wasm_u32x4_shr(b, 24));
		}
		most[y] = wasm_i16x8_max(wasm_i16x8_shuffle(pair[0], pair[1], 0, 2, 4, 6, 8, 10, 12, 14), wasm_i16x8_shuffle(pair[0], pair[1], 1, 3, 5, 7, 9, 11, 13, 15));
	}
}

/* Transparent and faint samples of the colors get into all pixels that they touch. Give them the mean of these pixels, or the
 * stronger one of both means. p and alpha begin with the pixel above and to the left of the macroblock. `last` is like in surrounded(). */
/* Proof: unwind load_around.0:4 tints_around.0:4 tints_around.1:5 tints_around.2:4 */
STEP void
fill_means(const uint8_t *p, int stride, const uint8_t *alpha, const uint8_t *last, int across, const vec most[8], vec color[8], int stronger)
PROMISE(
	needs(stride >= 0 && stride <= 1 << 16 && object(p, 17 * stride + 80) && across >= 18 && across <= VP8_SIDE && object(alpha, 17 * across + 20))
	needs(last == NULL || object(last, 17 * across + 20))
	needs(object(most, 8 * sizeof(vec)) && object(color, 8 * sizeof(vec)))
	writes(whole(color))
)
{
	for (int y = 0; y < 8; y++)
	COUNTS(y, 8, whole(color))
	{
		if (!wasm_v128_any_true(wasm_i16x8_lt(most[y], SPLAT16(FAINT))))
			continue;
		uint8_t *const out = (uint8_t *) &color[y];
		const uint8_t *const pixels = p + 2 * y * stride, *const shown = alpha + 2 * y * across;
		/* webp.c counts on this: no other groups get such a color. */
		const vec faint = wasm_i16x8_lt(most[y], SPLAT16(FAINT));
		const unsigned some = wasm_i16x8_bitmask(wasm_v128_and(faint, surrounded(most[y], shown, last ? last + 2 * y * across : NULL, across)));
		for (int x = 0; x < 8 && some >> x; x++)
		COUNTS(x, 8, whole(color))
			if (some >> x & 1) {
				const Tints t = tints_around(pixels + 8 * x, stride, shown + 2 * x, across, stronger, &SHADES);
				out[x] = wasm_i32x4_extract_lane(t.first, 0);
				out[8 + x] = wasm_i32x4_extract_lane(t.second, 0);
			}
	}
}

/* The same for the macroblock that begins at this column. What is behind the edges doesn't matter. */
static void
fill_touching(const Strip *s, int left, const vec most[8], vec color[8], int stronger)
PROMISE(
	needs(STRIP(s) && !s->y && s->alpha != NULL && left >= 0 && left < s->width)
	needs(object(most, 8 * sizeof(vec)) && object(color, 8 * sizeof(vec)))
	writes(whole(color), whole(&around))
)
{
	vec faint = wasm_i32x4_splat(0);
	for (int y = 0; y < 8; y++)
		faint = wasm_v128_or(faint, wasm_i16x8_lt(most[y], SPLAT16(FAINT)));
	if (!wasm_v128_any_true(faint))
		return;
	if (s->above && s->below && s->height == 16 && left && left + 19 <= s->width)
		fill_means(s->bgra + (s->above - 1) * s->stride + 4 * (left - 1), s->stride, s->alpha + (s->above - 1) * s->width + left - 1, NULL, s->width, most, color, stronger);
	else {
		copy_touching(s, left);
		fill_means((const uint8_t *) around.pixels, sizeof(around.pixels[0]), around.alpha[0], around.last[0], sizeof(around.alpha[0]), most, color, stronger);
	}
}

/* Copy the pixels of a macroblock, and two more on all sides. Behind the edges of the picture, the last pixel goes on.
 * Returns which groups are in the picture. */
static Inside
copy_around(uint32_t copy[400], const Strip *s, int left)
PROMISE(
	needs(object(copy, 400 * sizeof(uint32_t)) && STRIP(s) && !s->y && left >= 0 && left % 16 == 0 && left < s->width)
	writes(whole(copy))
	gives(returned.left >= 0 && returned.left <= 1 && returned.right >= 1 && returned.right <= 9)
	gives(returned.top >= 0 && returned.top <= 1 && returned.bottom >= 1 && returned.bottom <= 9)
)
{
	const int rows = STRIP_ROWS(s), columns = s->width;
	for (int y = 0; y < 20; y++)
	COUNTS(y, 20, whole(copy))
	{
		const int from = y + s->above - 2;
		const uint32_t *const row = (const uint32_t *) (s->bgra + (from < 0 ? 0 : from < rows ? from : rows - 1) * s->stride);
		for (int x = 0; x < 20; x++)
		COUNTS(x, 20, whole(copy))
		{
			const int at = left + x - 2;
			copy[20 * y + x] = row[at < 0 ? 0 : at < columns ? at : columns - 1];
		}
	}
	const int across = (columns - 1 - left) / 2 + 1, down = (rows - 1 - s->above) / 2 + 1;
	return (Inside) { .left = !left, .top = !s->above, .right = across < 9 ? across : 9, .bottom = down < 9 ? down : 9 };
}

/* Do two neighbours that somebody sees have very different colors, in one of the groups of a macroblock, or on both sides of
 * its border? p is two pixels above and to the left of it, and has two more on all sides. */
/* Proof: any-loads */
STEP int
uneven_seen(const uint8_t *p, int stride)
PROMISE(needs(stride >= 0 && stride <= 1 << 16 && object(p, 19 * stride + 80)) writes())
{
	vec far = wasm_i32x4_splat(0);
	for (int y = 2; y < 18; y += 2) {
		const uint8_t *const row = p + y * stride, *const below = row + stride;
		for (int x = 8; x < 72; x += 16) {
			const Seen a = seen_tones(wasm_v128_load(row + x));
			far = farther_beside(farther_seen(far, a, seen_tones(wasm_v128_load(below + x))), a);
		}
		/* The pixels on both sides of the left and the right border */
		far = farther_beside(far, seen_tones(wasm_v128_load64_lane(row + 68, wasm_v128_load64_zero(row + 4), 1)));
		far = farther_beside(far, seen_tones(wasm_v128_load64_lane(below + 68, wasm_v128_load64_zero(below + 4), 1)));
	}
	for (int x = 8; x < 72; x += 16) {
		far = farther_seen(far, seen_tones(wasm_v128_load(p + stride + x)), seen_tones(wasm_v128_load(p + 2 * stride + x)));
		far = farther_seen(far, seen_tones(wasm_v128_load(p + 17 * stride + x)), seen_tones(wasm_v128_load(p + 18 * stride + x)));
	}
	return wasm_v128_any_true(wasm_i16x8_gt(far, SPLAT16(UNEVEN)));
}

/* What the pixels of a row of ten groups are: 2 if all are opaque, 0 if nobody sees any, or else 1 */
INLINE int
opacity_of(const uint8_t *p, int stride)
{
	vec all = wasm_i32x4_splat(-1), any = wasm_i32x4_splat(0);
	for (int i = 0; i < 80; i += 16) {
		const vec a = wasm_v128_load(p + i), b = wasm_v128_load(p + stride + i);
		all = wasm_v128_and(all, wasm_v128_and(a, b));
		any = wasm_v128_or(any, wasm_v128_or(a, b));
	}
	return wasm_i32x4_all_true(wasm_i32x4_eq(wasm_u32x4_shr(all, 24), SPLAT32(255))) ? 2 : wasm_v128_any_true(wasm_u32x4_shr(any, 24));
}

/* How much the colors of two groups count in the mixture of a decoder, up to SEEN, each in two lanes. Faint ones can get those of
 * the pixels around them later, so they count less. */
enum { SEEN = 8 };
INLINE vec
weights_of_seen(vec a, vec b)
{
	const vec larger = wasm_u32x4_shr(wasm_u8x16_max(a, b), 24), most = wasm_i32x4_max(larger, wasm_i32x4_shuffle(larger, larger, 1, 0, 3, 2));
	return wasm_i32x4_min(wasm_u32x4_shr(wasm_i32x4_add(wasm_i32x4_mul(most, SPLAT32(3)), SPLAT32(31)), 5), SPLAT32(SEEN));
}

/* A row of ten groups from pixels that can be transparent. Groups that nobody sees are zero in all three. */
/* Proof: any-loads */
INLINE int
find_seen_row(int16_t *u, int16_t *v, int16_t *seen, const uint8_t *row, int stride)
PROMISE(
	needs(object(u, 32) && object(v, 32) && object(seen, 32) && stride >= 0 && stride <= 1 << 16 && object(row, stride + 80))
	writes(bytes(u, 32), bytes(v, 32), bytes(seen, 32))
)
{
	const vec middle = SPLAT32(128), zero = wasm_i32x4_splat(0);
	const int opacity = opacity_of(row, stride);
	vec tied = zero;
	if (opacity != 1) {
		/* Most rows are like this. Two more groups than there are have the same pixels as the last ones. */
		vec us[2] = { zero, zero }, vs[2] = { zero, zero };
		for (int i = 0; i < 2 && opacity; i++) {
			const Tints a = tints_of(row + 48 * i, row + 48 * i + 16, stride, &tied, &SHADES), b = i ? a : tints_of(row + 32, row + 48, stride, &tied, &SHADES);
			us[i] = wasm_i16x8_sub(wasm_i16x8_narrow_i32x4(a.first, b.first), SPLAT16(128));
			vs[i] = wasm_i16x8_sub(wasm_i16x8_narrow_i32x4(a.second, b.second), SPLAT16(128));
		}
		wasm_v128_store(u, us[0]);
		wasm_v128_store(v, vs[0]);
		wasm_v128_store64_lane(u + 6, us[1], 0);
		wasm_v128_store64_lane(v + 6, vs[1], 0);
		wasm_v128_store(seen, opacity ? SPLAT16(SEEN) : zero);
		wasm_v128_store32_lane(seen + 8, opacity ? SPLAT16(SEEN) : zero, 0);
		return wasm_v128_any_true(tied);
	}
	for (int x = 0; x < 10; x += 2) {
		vec some;
		const vec a = wasm_v128_load(row + 8 * x), b = wasm_v128_load(row + stride + 8 * x);
		const Tints t = seen_tints_of(a, b, &some, &tied, &SHADES);
		const vec us = wasm_v128_and(wasm_i32x4_sub(t.first, middle), some), vs = wasm_v128_and(wasm_i32x4_sub(t.second, middle), some);
		/* Everything is there twice: the first group in lanes 0 and 1, the second one in 2 and 3. */
		const vec colors = wasm_i16x8_narrow_i32x4(us, vs), weights = weights_of_seen(a, b);
		wasm_v128_store32_lane(u + x, wasm_i16x8_shuffle(colors, colors, 0, 2, 0, 2, 0, 2, 0, 2), 0);
		wasm_v128_store32_lane(v + x, wasm_i16x8_shuffle(colors, colors, 4, 6, 4, 6, 4, 6, 4, 6), 0);
		wasm_v128_store32_lane(seen + x, wasm_i16x8_shuffle(weights, weights, 0, 4, 0, 4, 0, 4, 0, 4), 0);
	}
	return wasm_v128_any_true(tied);
}

/* The same as find_groups() for such pixels */
/* Proof: any-loads */
STEP int
find_seen_groups(Groups *u, Groups *v, Groups *seen, const uint8_t *p, int stride)
PROMISE(
	needs(object(u, sizeof(Groups)) && object(v, sizeof(Groups)) && object(seen, sizeof(Groups)))
	needs(stride >= 0 && stride <= 1 << 16 && object(p, 19 * stride + 80))
	writes(*u, *v, *seen)
)
{
	int tied = 0;
	for (int y = 0; y < 10; y++)
		tied |= find_seen_row(u->of[y], v->of[y], seen->of[y], p + 2 * y * stride, stride);
	return tied;
}

/* Is there a group in this row that nobody sees, or a faint one? */
INLINE int
some_hidden(const Neighbours *seen)
{
	return !wasm_i8x16_all_true(wasm_i16x8_eq(wasm_v128_and(seen->left, seen->right), SPLAT16(SEEN)));
}

INLINE Neighbours
weighted(const Neighbours *color, const Neighbours *seen)
{
	return (Neighbours) { wasm_i16x8_mul(color->left, seen->left), wasm_i16x8_mul(color->own, seen->own), wasm_i16x8_mul(color->right, seen->right) };
}

/* The colors of a macroblock from those of its groups. Those that nobody sees are zero. */
INLINE void
colors_of_groups(vec color[8], const Groups *u, const Groups *v, const Groups *seen)
{
	const vec middle = SPLAT16(128);
	for (int y = 0; y < 8; y++) {
		const vec none = wasm_i16x8_eq(wasm_v128_load(seen->of[y + 1] + 1), SPLAT16(0));
		color[y] = wasm_v128_andnot(wasm_u8x16_narrow_i16x8(wasm_i16x8_add(wasm_v128_load(u->of[y + 1] + 1), middle),
			wasm_i16x8_add(wasm_v128_load(v->of[y + 1] + 1), middle)), wasm_i8x16_narrow_i16x8(none, none));
	}
}

/* The other way around, when all of them are what a decoder gets */
INLINE void
groups_of_colors(Groups *u, Groups *v, Groups *seen, const vec color[8])
{
	const vec middle = SPLAT16(128);
	for (int y = 0; y < 8; y++) {
		wasm_v128_store(u->of[y + 1] + 1, wasm_i16x8_sub(wasm_u16x8_extend_low_u8x16(color[y]), middle));
		wasm_v128_store(v->of[y + 1] + 1, wasm_i16x8_sub(wasm_u16x8_extend_high_u8x16(color[y]), middle));
		wasm_v128_store(seen->of[y + 1] + 1, SPLAT16(SEEN));
	}
}

/* The brightness with which a decoder shows the luminance of each pixel next to these colors. The rows are like those of
 * clear_rows(). p is like above. */
/* Proof: any-loads */
STEP void
sharp_rows(vec row[16], const uint8_t *p, int stride, const Groups *u, const Groups *v, const Groups *seen)
PROMISE(
	needs(object(row, 16 * sizeof(vec)) && stride >= 0 && stride <= 1 << 16 && object(p, 19 * stride + 80))
	needs(object(u, sizeof(Groups)) && object(v, sizeof(Groups)) && object(seen, sizeof(Groups)))
	writes(whole(row))
)
{
	for (int y = 0; y < 8; y++) {
		const Neighbours own_u = neighbours_of(u->of[y + 1]), own_v = neighbours_of(v->of[y + 1]), own_seen = neighbours_of(seen->of[y + 1]);
		for (int k = 0; k < 2; k++) {
			const Neighbours other_u = neighbours_of(u->of[y + 2 * k]), other_v = neighbours_of(v->of[y + 2 * k]), other_seen = neighbours_of(seen->of[y + 2 * k]);
			vec mixed_u[2], mixed_v[2], parts[2];
			if (some_hidden(&own_seen) || some_hidden(&other_seen)) {
				const Neighbours u_own = weighted(&own_u, &own_seen), u_other = weighted(&other_u, &other_seen);
				const Neighbours v_own = weighted(&own_v, &own_seen), v_other = weighted(&other_v, &other_seen);
				mix_tints(mixed_u, &u_own, &u_other);
				mix_tints(mixed_v, &v_own, &v_other);
				mix_tints(parts, &own_seen, &other_seen);
				for (int i = 0; i < 2; i++) {
					mixed_u[i] = without_hidden(mixed_u[i], parts[i]);
					mixed_v[i] = without_hidden(mixed_v[i], parts[i]);
				}
			}
			else {
				mix_tints(mixed_u, &own_u, &other_u);
				mix_tints(mixed_v, &own_v, &other_v);
			}
			row[2 * y + k] = seen_row(p + (2 * y + k + 2) * stride + 8, mixed_u, mixed_v, &SHADES);
		}
	}
}

/* Sharpen a macroblock of a still picture with transparent parts, if its colors are uneven. This also does what fill_touching() does,
 * because the brightness depends on the colors in the end. `most` is NULL if the macroblock is opaque. For the groups around it,
 * this only guesses these colors, and leaves out what nobody sees. If the colors aren't uneven, the rows stay as they are, and this
 * returns 0. */
static int
sharpen_seen(vec row[16], vec color[8], const Strip *s, int left, int uneven, const vec most[8])
PROMISE(
	needs(object(row, 16 * sizeof(vec)) && object(color, 8 * sizeof(vec)) && STRIP(s) && !s->y && left >= 0 && left % 16 == 0 && left < s->width)
	needs(s->alpha != NULL && (most == NULL || object(most, 8 * sizeof(vec))))
	writes(whole(row), whole(color), whole(&around))
)
{
	const int whole = left && left <= s->width - 18 && s->height == 16 && s->above == 2 && s->below == 2;
	uint32_t copy[400] __attribute__((aligned(16)));
	const uint8_t *p = (const uint8_t *) copy;
	int stride = 80;
	Inside in = { 0 };
	if (whole) {
		p = s->bgra + 4 * (left - 2);
		stride = s->stride;
	}
	else
		in = copy_around(copy, s, left);
	if (!uneven && (comparison_for(s) != ALL_COMPARED || !uneven_seen(p, stride)))
		return 0;
	Groups u, v, seen;
	if (find_seen_groups(&u, &v, &seen, p, stride))
		return 0;
	colors_of_groups(color, &u, &v, &seen);
	if (most) {
		fill_touching(s, left, most, color, 1);
		groups_of_colors(&u, &v, &seen, color);
	}
	if (!whole) {
		repeat_groups(&u, &in);
		repeat_groups(&v, &in);
		repeat_groups(&seen, &in);
	}
	sharp_rows(row, p, stride, &u, &v, &seen);
	return 1;
}

/* A macroblock with pixels that aren't opaque. If all of them are transparent, only its colors matter. */
INLINE void
import_clear(Blocks *b, const uint8_t *p, int stride, const Strip *s, int left, int transparent)
{
	vec row[16], color[8], most[8];
	int filled = 0;
	if (!transparent) {
		most_alpha(most, p, stride);
		clear_rows(p, stride, row, color);
		const int comparison = comparison_for(s);
		if (comparison != NOT_COMPARED)
			filled = sharpen_seen(row, color, s, left,
				uneven_groups(color, 1, comparison == ONLY_GROUPS ? STRONG_GROUPS : UNEVEN_GROUPS), most);
		store_clear_light(b, row);
	}
	else
		for (int y = 0; y < 8; y++)
			most[y] = color[y] = wasm_i32x4_splat(0);
	if (!filled)
		fill_touching(s, left, most, color, 0);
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

/* By how much blue and red are above green, for four pixels from this one on. y counts from the first row of the strip,
 * and can be in those above and below. */
/* Proof: any-loads */
INLINE vec
tones_at(const Strip *s, int x, int y)
PROMISE(needs(STRIP(s) && !s->y && x >= 0 && x <= s->width - 4 && y >= -s->above && y < s->height + s->below) writes())
{
	return tones_of_pixels(wasm_v128_load(s->bgra + (s->above + y) * s->stride + 4 * x));
}

/* The same for two pixels, and the two below them */
/* Proof: any-loads */
INLINE vec
tones_beside(const Strip *s, int x, int y)
PROMISE(needs(STRIP(s) && !s->y && x >= 0 && x <= s->width - 2 && y >= 0 && y < s->height - 1) writes())
{
	const uint8_t *const p = s->bgra + (s->above + y) * s->stride + 4 * x, *const below = s->bgra + (s->above + y + 1) * s->stride + 4 * x;
	return tones_of_pixels(wasm_v128_load64_lane(below, wasm_v128_load64_zero(p), 1));
}

/* The largest differences up to now, also with those between 16 pixels of a row and the ones below them */
INLINE vec
far_across(vec far, const Strip *s, int x, int y)
PROMISE(needs(STRIP(s) && !s->y && x >= 0 && x <= s->width - 16 && y >= -s->above && y < s->height + s->below - 1) writes())
{
	const uint8_t *const p = s->bgra + (s->above + y) * s->stride + 4 * x, *const q = p + s->stride;
	vec other = wasm_i32x4_splat(0);
	for (int i = 0; i < 4; i++)
		other = wasm_v128_or(other, wasm_v128_xor(wasm_v128_load(p + 16 * i), wasm_v128_load(q + 16 * i)));
	if (!wasm_v128_any_true(other))
		return far;
	for (int i = 0; i < 16; i += 4)
		far = farther(far, tones_at(s, x + i, y), tones_at(s, x + i, y + 1));
	return far;
}

/* Does one of these pixels differ from the one to its right? As in far_along(), an odd last row doesn't count. */
INLINE int
differs_along(const Strip *s, int x)
PROMISE(needs(STRIP(s) && !s->y && x >= 0 && x <= s->width - 2) writes())
{
	const uint8_t *const p = s->bgra + s->above * s->stride + 4 * x;
	vec other = wasm_i32x4_splat(0);
	for (int y = 0; y + 1 < s->height; y += 2)
	LOOP(
		writes(y, other)
		keeps(y >= 0 && y <= s->height && y % 2 == 0)
		lessens(s->height - y)
	)
	{
		const vec four = wasm_v128_load64_lane(p + (y + 1) * s->stride, wasm_v128_load64_zero(p + y * s->stride), 1);
		other = wasm_v128_or(other, wasm_v128_xor(four, wasm_i32x4_shuffle(four, four, 1, 1, 3, 3)));
	}
	return wasm_v128_any_true(other);
}

/* The same for the two pixels from this one on in all rows of the strip, but not in the last one if their number is odd */
INLINE vec
far_along(vec far, const Strip *s, int x)
PROMISE(needs(STRIP(s) && !s->y && x >= 0 && x <= s->width - 2) writes())
{
	for (int y = 0; y + 1 < s->height; y += 2)
	LOOP(
		writes(y, far)
		keeps(y >= 0 && y <= s->height && y % 2 == 0)
		lessens(s->height - y)
	)
	{
		const vec tones = tones_beside(s, x, y);
		far = farther(far, tones, wasm_i32x4_shuffle(tones, tones, 1, 1, 3, 3));
	}
	return far;
}

/* Do the pixels on both sides of an edge of this macroblock have very different colors? If it is a small one at the
 * right edge of the picture, only those on its left count. */
STEP int
uneven_edges(const Strip *s, int left)
PROMISE(
	needs(STRIP(s) && !s->y && left >= 0 && left % 16 == 0 && left < s->width)
	writes()
)
{
	vec far = wasm_i32x4_splat(0);
	if (left + 16 <= s->width) {
		if (s->above)
			far = far_across(far, s, left, -1);
		if (s->below)
			far = far_across(far, s, left, s->height - 1);
	}
	if (left && differs_along(s, left - 1))
		far = far_along(far, s, left - 1);
	if (left + 16 < s->width && differs_along(s, left + 15))
		far = far_along(far, s, left + 15);
	return wasm_v128_any_true(wasm_i16x8_gt(far, SPLAT16(UNEVEN)));
}

/* Sharpen a macroblock at an edge of the picture. It needs a copy, because there are no pixels behind the edge. */
static void
sharpen_edge(Blocks *b, const Strip *s, int left)
PROMISE(
	needs(object(b, sizeof(Blocks)) && STRIP(s) && !s->y && left >= 0 && left % 16 == 0 && left < s->width)
	writes(*b)
)
{
	uint32_t copy[400] __attribute__((aligned(16)));
	const Inside in = copy_around(copy, s, left);
	Groups u, v;
	if (find_groups(&u, &v, (const uint8_t *) copy, 80))
		return;
	repeat_groups(&u, &in);
	repeat_groups(&v, &in);
	sharpen(b, (const uint8_t *) (copy + 42), 80, &u, &v, &in, s->allowed);
}

/* Are all pixels of a macroblock and the two around it on each side opaque? At the edges of the picture, this can say no. */
STEP int
opaque_around(const Strip *s, int left)
PROMISE(
	needs(STRIP(s) && !s->y && s->alpha != NULL && left >= 0 && left % 16 == 0 && left < s->width)
	writes()
)
{
	const int rows = STRIP_ROWS(s);
	if (!left || left > s->width - 18 || s->height < 16)
		return 0;
	vec all = wasm_i32x4_splat(-1);
	for (int y = 0; y < rows; y++)
	COUNTS(y, rows, all)
	{
		const uint8_t *const row = s->alpha + y * s->width + left;
		all = wasm_v128_and(all, wasm_v128_and(wasm_v128_load(row - 2), wasm_v128_load(row + 2)));
	}
	return wasm_i8x16_all_true(wasm_i8x16_eq(all, wasm_i32x4_splat(-1)));
}

/* The colors of an opaque macroblock. Next to pixels that aren't opaque, this only stores the usual samples, and returns 2 if some
 * colors are very different, or 1. Then the rest is for sharpen_seen(). Otherwise, it returns 0. */
INLINE int
import_sharp(Blocks *b, const uint8_t *p, int stride, const Strip *s, int left)
{
	const int comparison = comparison_for(s), uneven = import_pixels(b, p, stride, comparison);
	if (comparison == NOT_COMPARED || (comparison == ONLY_GROUPS && !uneven))
		return 0;
	if (s->alpha && !opaque_around(s, left))
		return 1 + !!uneven;
	if (!uneven && !uneven_edges(s, left))
		return 0;
	const int whole = left && left + 18 <= s->width && s->height == 16 && s->above == 2 && s->below == 2;
	if (!whole) {
		sharpen_edge(b, s, left);
		return 0;
	}
	Groups u, v;
	const uint8_t *const from = s->bgra + 4 * (left - 2);
	if (find_groups(&u, &v, from, s->stride))
		return 0;
	sharpen(b, from + 2 * s->stride + 8, s->stride, &u, &v, NULL, s->allowed);
	return 0;
}

/* Where the color of a group is in a macroblock */
INLINE int
place_of_color(int x, int y)
{
	return y / 4 * 32 + x / 4 * 16 + x % 4 * 4 + y % 4;
}

/* Only so many columns and rows of the colors are in the picture. Behind them, the last color goes on. That of the last pixels
 * alone can be quite another one, because the last color can also have others in it. */
/* Proof: unwind widen_colors.0:9 */
static void
repeat_colors(Blocks *b, int columns, int rows)
PROMISE(
	needs(object(b, sizeof(Blocks)) && columns >= 1 && columns <= 8 && rows >= 1 && rows <= 8)
	writes(*b)
)
{
	uint8_t *const u = (uint8_t *) b->chroma, *const v = u + 64;
	for (int y = 0; y < 8; y++)
	COUNTS(y, 8, *b)
		for (int x = y < rows ? columns : 0; x < 8; x++)
		COUNTS(x, 8, *b)
		{
			const int to = place_of_color(x, y), from = place_of_color(x < columns ? x : columns - 1, y < rows ? y : rows - 1);
			u[to] = u[from];
			v[to] = v[from];
		}
	widen_colors(b);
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
	if (!(unseen & UNSEEN_CLEAR) || !s->alpha) {
		const int uneven = import_sharp(b, from, stride, s, 16 * column);
		vec row[16], color[8];
		if (uneven && sharpen_seen(row, color, s, 16 * column, uneven > 1, NULL)) {
			store_light(b, row);
			store_colors(b, color);
		}
	}
	else
		/* A frame of an animation can have other pixels there, which it only keeps. */
		import_clear(b, from, stride, s, 16 * column, !s->moving && (unseen & UNSEEN_LIGHT) == UNSEEN_LIGHT);
	if (w < 15 || h < 15)
		repeat_colors(b, (w + 1) / 2, (h + 1) / 2);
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

/* Four modes, which are always valid indices of the scores */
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

/* Squared errors of the four modes. */
STEP vec
large_errors(const Large *p, const vec *source, int n)
PROMISE(
	needs((n == 2 || n == 4) && object(p, sizeof(Large)) && object(source, sizeof(vec) * 2 * n * n))
	writes()
)
{
	vec dc = wasm_i32x4_splat(0), tm = dc, ve = dc, he = dc;
	for (int y = 0; y < n; y++)
	COUNTS(y, n, dc, tm, ve, he)
	{
		const vec lift = wasm_i16x8_sub(p->row[y], p->corner);
		for (int i = 0; i < 2 * n; i++)
		COUNTS(i, 2 * n, dc, tm, ve, he)
		{
			const vec s = source[2 * n * y + i];
			dc = wasm_i32x4_add(dc, square(s, p->dc));
			tm = wasm_i32x4_add(tm, square(s, clamp_pixels(wasm_i16x8_add(p->column[i], lift))));
			ve = wasm_i32x4_add(ve, square(s, p->column[i]));
			he = wasm_i32x4_add(he, square(s, p->row[y]));
		}
	}
	return add_lanes4(dc, tm, ve, he);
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

/* About how many bits the levels of a block take, in eighths of a bit, for each type of block. The bits of a level depend on its size
 * and on that of the one before it: 0, 1 or more. `first` has those of each such pair for the first place, and `later` for all others.
 * `sizes` is what sizes from 3 on add. `end` depends on how many places there are until the last level, and has the bits of zeros after
 * zeros, too. Fitted to the bits that public pictures needed */
typedef struct { uint8_t first[16], later[16], sizes[16]; int16_t end[17]; } LevelBits;
static const LevelBits level_bits[4] __attribute__((aligned(16))) = {
	{ .first = { 0, 26, 92, 0, 3, 7, 58, 0, 1, 0, 46, 0, 0, 0, 0, 0 },
		.later = { 0, 1, 62, 0, 22, 26, 73, 0, 9, 5, 30, 0, 0, 0, 0, 0 },
		.sizes = { 0, 0, 0, 24, 49, 66, 64, 99, 99, 99, 98, 133, 133, 131, 129, 126 },
		.end = { 1, 11, 13, 23, 31, 34, 48, 48, 53, 59, 61, 69, 78, 82, 76, 109, 0 } },
	{ .first = { 0, 34, 43, 0, 14, 6, 13, 0, 11, 0, 0, 0, 0, 0, 0, 0 },
		.later = { 0, 5, 51, 0, 9, 13, 54, 0, 0, 0, 19, 0, 0, 0, 0, 0 },
		.sizes = { 0, 0, 0, 18, 38, 54, 54, 87, 87, 87, 87, 135, 134, 134, 133, 160 },
		.end = { 18, 16, 34, 37, 48, 58, 67, 66, 75, 82, 89, 92, 98, 103, 107, 94, 110 } },
	{ .first = { 0, 16, 39, 0, 7, 4, 14, 0, 14, 5, 0, 0, 0, 0, 0, 0 },
		.later = { 0, 13, 34, 0, 2, 17, 33, 0, 16, 19, 28, 0, 0, 0, 0, 0 },
		.sizes = { 0, 0, 0, 11, 19, 27, 26, 39, 38, 37, 37, 57, 54, 54, 53, 72 },
		.end = { 1, 17, 41, 37, 50, 56, 62, 78, 75, 81, 90, 95, 104, 113, 119, 113, 109 } },
	{ .first = { 0, 13, 29, 0, 9, 8, 10, 0, 15, 12, 0, 0, 0, 0, 0, 0 },
		.later = { 0, 13, 18, 0, 0, 15, 14, 0, 21, 29, 19, 0, 0, 0, 0, 0 },
		.sizes = { 0, 0, 0, 10, 17, 26, 23, 38, 36, 36, 35, 58, 56, 55, 54, 76 },
		.end = { 4, 20, 38, 38, 47, 57, 66, 80, 79, 87, 98, 102, 114, 121, 123, 111, 110 } },
};

/* About how much a block with these coefficients costs: the squared errors that its levels leave, and their bits. context says how many
 * of the blocks above and to the left have levels, and `some` gets whether this one does. */
INLINE unsigned
cost_of_levels(const vec c[2], const Matrix *q, int type, int context, unsigned *some)
{
	const LevelBits *const p = &level_bits[type];
	const vec x = wasm_i16x8_abs(c[0]), y = wasm_i16x8_abs(c[1]);
	vec a = times(wasm_i16x8_sub(x, q->dead[0]), q->inverse[0]), b = times(wasm_i16x8_sub(y, q->dead[1]), q->inverse[1]);
	if (type == 0 || type == 3) {
		a = wasm_v128_and(a, wasm_i16x8_gt(x, q->least[0]));
		b = wasm_v128_and(b, wasm_i16x8_gt(y, q->least[1]));
	}
	const vec e = wasm_i16x8_sub(x, wasm_i16x8_mul(a, q->wide[0])), f = wasm_i16x8_sub(y, wasm_i16x8_mul(b, q->wide[1]));
	const vec errors = wasm_i32x4_add(wasm_i32x4_dot_i16x8(e, e), wasm_i32x4_dot_i16x8(f, f));
	/* The levels in the order of the file. Type 0 has no first one: this is zero, and comes last here. */
	const vec all = wasm_u8x16_min(wasm_u8x16_narrow_i16x8(a, b), SPLAT8(15));
	const vec sizes = type == 1 ? pick8(all, ZIGZAG_ROWS) : type ? pick8(all, ZIGZAG_PAIRED) : pick8(all, 2, 1, 8, 3, 4, 6, 5, 10, 9, 11, 12, 7, 14, 13, 15, 0);
	const unsigned set = (unsigned) wasm_i8x16_bitmask(wasm_i8x16_gt(sizes, SPLAT8(0)));
	const vec kind = wasm_u8x16_min(sizes, SPLAT8(2));
	const vec before = wasm_i8x16_shuffle(wasm_i8x16_splat(context), kind, 0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30);
	const vec twice = wasm_i8x16_add(before, before), pair = wasm_i8x16_add(kind, wasm_i8x16_add(twice, twice));
	const vec first = wasm_v128_and(pick(wasm_v128_load(p->first), pair), KEPT8(-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0));
	const vec later = wasm_v128_and(pick(wasm_v128_load(p->later), pair), KEPT8(0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1));
	const vec bits = wasm_i8x16_add(wasm_v128_or(first, later), pick(wasm_v128_load(p->sizes), sizes));
	const vec cost = wasm_i32x4_add(errors, wasm_i32x4_dot_i16x8(wasm_u16x8_extadd_pairwise_u8x16(bits), q->eighth));
	*some = set != 0;
	return (unsigned) wasm_i32x4_extract_lane(sum_lanes(cost), 0) + (unsigned) (wasm_i16x8_extract_lane(q->eighth, 0) * p->end[31 - __builtin_clz(set << 1 | 1)]);
}

/* Which blocks of a row or a column have levels, after one more is known */
#define WITH(set, i, some) (((set) & ~(1u << (i))) | (some) << (i))

/* About how much these coefficients cost: the squared errors of those without a level, and the bits of all others.
 * Shorter waves have more zeros in front of them, which take bits, too. */
INLINE unsigned
guessed_cost(const vec c[2], const Matrix *q)
{
	const vec x = wasm_i16x8_abs(c[0]), y = wasm_i16x8_abs(c[1]);
	const vec a = wasm_i16x8_gt(x, q->limit[0]), b = wasm_i16x8_gt(y, q->limit[1]);
	const vec weak = wasm_v128_andnot(x, a), weak2 = wasm_v128_andnot(y, b);
	const vec strong = wasm_i16x8_add(wasm_v128_and(x, a), wasm_v128_and(y, b));
	const vec squares = wasm_i32x4_add(wasm_i32x4_dot_i16x8(weak, weak), wasm_i32x4_dot_i16x8(weak2, weak2));
	const vec prices = wasm_i32x4_add(wasm_i32x4_dot_i16x8(a, wasm_i16x8_const(-5, -6, -6, -8, -8, -10, -10, -12)),
		wasm_i32x4_dot_i16x8(b, wasm_i16x8_const(-8, -10, -10, -12, -12, -14, -14, -16)));
	const vec bits = wasm_i32x4_add(wasm_i32x4_mul(prices, q->price),
		wasm_i32x4_mul(wasm_i32x4_dot_i16x8(strong, SPLAT16(1)), q->slope));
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
	unsigned score;              /* of the modes until now, or what they cost */
	unsigned above, left;        /* With costs: which blocks have levels, in the last row and column until now */
} Split;

/* A block with its mode. The next one waits for its pixels, so this doesn't take the way through m->work. */
typedef struct {
	vec prediction, waves[2];    /* the coefficients of the rest */
} Block;

/* What the bits of a mode cost, from its score */
#define BITS_OF(prices, mode) ((unsigned) (any_at(&(prices)[(mode) % SUBMODES]) >> 4) * COST_UNIT)

/* How many modes to compare, if the best one by its error has this error. The estimated costs of others are only
 * worth their time if a good part of the error could go away. That needs an error of several levels. */
INLINE int
modes_to_try(const Macroblock *m, const Matrix *q, unsigned error, int levels, int most)
{
	const unsigned level = 8 * (unsigned) wasm_i32x4_extract_lane(q->price, 0);
	if (m->effort == BY_ERRORS || error * COST_UNIT <= level * (m->effort >= MORE_GUESSES ? 4 : levels))
		return 1;
	return m->effort >= MORE_GUESSES ? most : 2;
}

/* The coefficients of a block with this prediction */
INLINE void
forward_block(const Macroblock *m, int i, vec prediction, vec c[2])
PROMISE(needs(object(m, sizeof(Macroblock)) && i >= 0 && i < 16 && object(c, 2 * sizeof(vec))) writes(whole(c)))
{
	const vec *const source = m->source.wide_luma + 2 * i;
	residual(source[0], source[1], wasm_u16x8_extend_low_u8x16(prediction), wasm_u16x8_extend_high_u8x16(prediction), c);
}

/* Of a few modes of a block with the smallest scores, take the one that costs the least, by a guess. r is the first of them. Its
 * coefficients get to m->work.small. Most blocks don't need this, so it isn't a part of choose_mode().
 * Proof: any-loads */
STEP unsigned
guess_modes(Macroblock *m, int i, const int32_t bits[12], const vec predictions[16], vec scores[3], unsigned r, int tries)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && i >= 0 && i < 16 && object(bits, 12 * sizeof(int32_t)))
	needs(object(predictions, 16 * sizeof(vec)) && object(scores, 3 * sizeof(vec)))
	writes(m->work, whole(scores))
	gives(returned < 16)
)
{
	unsigned best = r & 15, least = ~0u;
	for (int n = 0; n < 3 && n < tries; n++) {
		if (n)
			r = next_score(scores, r);
		vec c[2];
		forward_block(m, i, predictions[r & 15], c);
		const unsigned cost = guessed_cost(c, &m->small) + BITS_OF(bits, r & 15);
		if (cost < least) {
			least = cost;
			best = r & 15;
			m->work.small[i][0] = c[0];
			m->work.small[i][1] = c[1];
		}
	}
	return best;
}

/* Choose the mode of a block from the pixels around it, as a decoder has them. */
INLINE void
choose_mode(Macroblock *m, Split *s, int i, Block *b)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && SETTINGS(m) && object(s, sizeof(Split)))
	needs(i >= 0 && i < 16 && object(b, sizeof(Block)))
	writes(m->work, *s, *b)
)
{
	const int at = 5 * (i >> 2) + (i & 3) + 6;
	const int above = s->modes[at - 5] & 15, left = s->modes[at - 1] & 15;
	const int32_t *const bits = m->prices->score[above][left];
	vec *const near = &NEAR(m, i & 3, i >> 2);
	const vec e = edge_of(near), one = pick8(e, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
	/* Next to text and lines, many blocks are between pixels of a single color. Then all modes predict the same. */
	if (!wasm_v128_any_true(wasm_v128_xor(e, one))) {
		const int least = m->prices->least[above][left];
		s->modes[at] = least & 15;
		s->score += least >> 4;
		*b = (Block) { .prediction = one };
		if (wasm_v128_any_true(wasm_v128_xor(m->source.luma[i], one))) {
			const vec error = squares(m->source.luma[i], one, SPLAT8(127), SPLAT16(1)), two = wasm_i32x4_add(error, swap_halves(error));
			s->score += (unsigned) wasm_i32x4_extract_lane(two, 0) + (unsigned) wasm_i32x4_extract_lane(two, 1);
			forward_block(m, i, one, b->waves);
		}
		m->work.small[i][0] = b->waves[0];
		m->work.small[i][1] = b->waves[1];
		return;
	}
	vec predictions[16], scores[3], c[2];
	score_submodes(e, m->source.luma[i], bits, predictions, scores);
	const unsigned r = least_score(scores);
	const int tries = m->unseen >> i & 1 ? 1 : modes_to_try(m, &m->small, r >> 4, 8, 3);
	unsigned mode = r & 15;
	if (tries > 1) {
		mode = guess_modes(m, i, bits, predictions, scores, r, tries);
		c[0] = m->work.small[i][0];
		c[1] = m->work.small[i][1];
	}
	else {
		forward_block(m, i, predictions[mode], c);
		m->work.small[i][0] = c[0]; /* for cost_of_split() */
		m->work.small[i][1] = c[1];
	}
	s->score += r >> 4;
	s->modes[at] = mode;
	*b = (Block) { .prediction = predictions[mode], .waves = { c[0], c[1] } };
}

/* Code what the prediction of a block misses, and make its pixels. */
INLINE void
code_block(Macroblock *m, Split *s, int i, const Block *b)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && object(s, sizeof(Split)) && i >= 0 && i < 16 && object(b, sizeof(Block)))
	writes(m->work, *s)
)
{
	vec *const near = &NEAR(m, i & 3, i >> 2), *const levels = m->work.levels[i];
	if (m->unseen >> i & 1) {
		levels[0] = levels[1] = wasm_i32x4_splat(0);
		*near = b->prediction;
		return;
	}
	const vec wide[2] = { wasm_u16x8_extend_low_u8x16(b->prediction), wasm_u16x8_extend_high_u8x16(b->prediction) };
	s->some = wasm_v128_or(s->some, put_strong_levels(levels, b->waves, &m->small));
	*near = pixels_of(levels, &m->small, wide);
}

/* Code the brightness with a mode for each block, as long as the score of these modes is below the limit.
 * Returns whether it is, and then also the modes. What nobody sees is as the decoder expects it. */
STEP int
code_split(Macroblock *m, Split *out, unsigned limit)
PROMISE(
	needs(BRIGHTNESS(m) && SETTINGS(m) && object(m->above_modes, 4) && object(out, sizeof(Split)))
	writes(m->work, *out)
)
{
	Split s = { .some = wasm_i32x4_splat(0) };
	load_modes(s.modes + 1, m->above_modes);
	for (int y = 0; y < 4; y++)
		s.modes[5 * y + 5] = m->left.modes[y] & 15;
	surround(m);
	for (int k = 0; k < 10; k++) {
		const int i = pairs[k][0] & 15, j = pairs[k][1] & 15;
		Block a, b;
		choose_mode(m, &s, i, &a);
		if (j != i)
			choose_mode(m, &s, j, &b);
		if (s.score >= limit)
			return 0;
		code_block(m, &s, i, &a);
		if (j != i)
			code_block(m, &s, j, &b);
	}
	*out = s;
	return 1;
}

/* Of the modes of a block with the smallest errors, take the one that costs the least. r is the first of them. Its levels get to
 * m->work. A mode with twice the error of the first one hardly ever costs less. Proof: any-loads */
STEP unsigned
compare_modes(Macroblock *m, Split *s, int i, const int32_t bits[12], const vec predictions[16], vec scores[3], unsigned r, int tries)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && object(s, sizeof(Split)) && i >= 0 && i < 16 && object(bits, 12 * sizeof(int32_t)))
	needs(object(predictions, 16 * sizeof(vec)) && object(scores, 3 * sizeof(vec)) && tries >= 1)
	writes(m->work, *s, whole(scores))
	gives(returned < 16)
)
{
	const int context = (s->above >> (i & 3) & 1) + (s->left >> (i >> 2) & 1);
	const unsigned most = m->effort == ALL_COSTS ? ~0u : 2 * r;
	unsigned least = ~0u, mode[4], some;
	vec c[4][2];
	for (int n = 0; n < 4 && n < tries; n++) {
		if (n) {
			r = next_score(scores, r);
			if (r > most)
				break;
		}
		mode[n] = r & 15;
		forward_block(m, i, predictions[mode[n]], c[n]);
		/* The number of the mode in the lowest bits, as nobody can predict a branch here. */
		const unsigned cost = 4 * (cost_of_levels(c[n], &m->small, 3, context, &some) + BITS_OF(bits, mode[n])) + (unsigned) n;
		least = cost < least ? cost : least;
	}
	const int n = least & 3;
	put_strong_levels(m->work.levels[i], c[n], &m->small);
	s->score += least >> 2;
	return mode[n];
}

/* The same as code_split(), but with the modes that cost the least, as long as all of them cost less than the limit. */
STEP int
code_cheapest_split(Macroblock *m, Split *out, unsigned limit)
PROMISE(
	needs(BRIGHTNESS(m) && SETTINGS(m) && object(m->above_modes, 4) && object(m->above_set, sizeof(uint16_t)) && object(out, sizeof(Split)))
	writes(m->work, *out)
)
{
	Split s = { .some = wasm_i32x4_splat(0), .score = m->settings->small_bits, .above = *m->above_set, .left = m->left.set };
	load_modes(s.modes + 1, m->above_modes);
	for (int y = 0; y < 4; y++)
		s.modes[5 * y + 5] = m->left.modes[y] & 15;
	surround(m);
	for (int i = 0; i < 16; i++) {
		const int x = i & 3, y = i >> 2, at = 5 * y + x + 6, unseen = m->unseen >> i & 1;
		const int above = s.modes[at - 5] & 15, left = s.modes[at - 1] & 15;
		const int32_t *const bits = m->prices->score[above][left];
		vec *const near = &NEAR(m, x, y), *const levels = m->work.levels[i];
		const vec e = edge_of(near), one = pick8(e, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
		vec predictions[16], scores[3];
		unsigned mode;
		int empty = unseen;
		/* Between pixels of a single color, all modes predict the same. */
		if (!wasm_v128_any_true(wasm_v128_xor(e, one))) {
			const unsigned r = (unsigned) m->prices->least[above][left];
			mode = r & 15;
			predictions[mode] = one;
			empty |= !wasm_v128_any_true(wasm_v128_xor(m->source.luma[i], one));
			if (!empty)
				compare_modes(m, &s, i, bits, predictions, scores, r, 1);
		} else {
			score_submodes(e, m->source.luma[i], bits, predictions, scores);
			const unsigned r = least_score(scores);
			mode = empty ? r & 15 : compare_modes(m, &s, i, bits, predictions, scores, r, 4);
		}
		if (empty) {
			s.score += BITS_OF(bits, mode);
			levels[0] = levels[1] = wasm_i32x4_splat(0);
		}
		if (s.score >= limit)
			return 0;
		const vec p = predictions[mode], wide[2] = { wasm_u16x8_extend_low_u8x16(p), wasm_u16x8_extend_high_u8x16(p) }, both = wasm_v128_or(levels[0], levels[1]);
		const unsigned some = wasm_v128_any_true(both);
		*near = some ? pixels_of(levels, &m->small, wide) : p;
		s.modes[at] = mode;
		s.some = wasm_v128_or(s.some, both);
		s.above = WITH(s.above, x, some);
		s.left = WITH(s.left, y, some);
	}
	*out = s;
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

/* About how much the brightness costs with a single mode, after transform_large(). Proof: any-loads */
STEP unsigned
cost_of_large(const Macroblock *m, int mode)
PROMISE(needs(object(m, sizeof(Macroblock)) && SETTINGS(m) && object(m->above_set, sizeof(uint16_t))) writes())
{
	unsigned cost = m->settings->large_bits[mode & 3], above = *m->above_set, left = m->left.set, some;
	int16_t dc[16], wide[16];
	for (int i = 0; i < 16; i++) {
		const int x = i & 3, y = i >> 2;
		const vec c[2] = { wasm_i16x8_replace_lane(m->work.large[i][0], 0, 0), m->work.large[i][1] };
		dc[i] = wasm_i16x8_extract_lane(m->work.large[i][0], 0);
		some = 0;
		if (!(m->unseen >> i & 1))
			cost += cost_of_levels(c, &m->large, 0, (above >> x & 1) + (left >> y & 1), &some);
		above = WITH(above, x, some);
		left = WITH(left, y, some);
	}
	second_forward(dc, wide);
	const vec averages[2] = { wasm_v128_load(wide), wasm_v128_load(wide + 8) };
	return cost + 4 * cost_of_levels(averages, &m->second, 1, (*m->above_set >> 8 & 1) + (m->left.set >> 8 & 1), &some);
}

/* About how much the brightness costs with a mode for each block, after code_split(). Proof: any-loads */
STEP unsigned
guessed_split(const Macroblock *m, const Split *s)
PROMISE(needs(object(m, sizeof(Macroblock)) && SETTINGS(m) && object(s, sizeof(Split))) writes())
{
	const Settings *const v = m->settings;
	unsigned cost = v->small_bits;
	for (int i = 0; i < 16; i++) {
		const int at = 5 * (i >> 2) + (i & 3) + 6;
		cost += BITS_OF(m->prices->score[s->modes[at - 5] & 15][s->modes[at - 1] & 15], s->modes[at]);
		if (!(m->unseen >> i & 1))
			cost += guessed_cost(m->work.small[i], &m->small);
	}
	return cost;
}

/* The same with a single mode, after transform_large() */
STEP unsigned
guessed_large(const Macroblock *m, int mode)
PROMISE(needs(object(m, sizeof(Macroblock)) && SETTINGS(m)) writes())
{
	const Settings *const v = m->settings;
	unsigned cost = v->large_bits[mode & 3];
	int16_t dc[16], wide[16];
	for (int i = 0; i < 16; i++) {
		const vec c[2] = { wasm_i16x8_replace_lane(m->work.large[i][0], 0, 0), m->work.large[i][1] };
		dc[i] = wasm_i16x8_extract_lane(m->work.large[i][0], 0);
		if (!(m->unseen >> i & 1))
			cost += guessed_cost(c, &m->small);
	}
	second_forward(dc, wide);
	const vec averages[2] = { wasm_v128_load(wide), wasm_v128_load(wide + 8) };
	return cost + (unsigned) ((uint64_t) guessed_cost(averages, &m->second) * v->second_share >> 8);
}

/* The last column of the prediction of a square with this mode, from the bottom to the top, and its last row. n is the side of the
 * square, 8 or 16. These are the next edges if nothing is added to the prediction. */
INLINE void
leave_prediction(const Large *p, int mode, uint8_t *above, uint8_t *left, int n)
{
	const uint8_t corner = left[n], last = above[n - 1];
	const vec top = n == 16 ? wasm_v128_load(above) : wasm_v128_load64_zero(above), side = n == 16 ? wasm_v128_load(left) : wasm_v128_load64_zero(left);
	vec row = top, column = side;
	switch (mode) {
	case MODE_DC: row = column = pick8(p->dc, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0); break;
	case MODE_V: column = wasm_i8x16_splat(last); break;
	case MODE_H: row = wasm_i8x16_splat(left[0]); break;
	default: {
		const vec across = wasm_i16x8_splat(left[0] - corner), down = wasm_i16x8_splat(last - corner);
		row = wasm_u8x16_narrow_i16x8(wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(top), across), wasm_i16x8_add(wasm_u16x8_extend_high_u8x16(top), across));
		column = wasm_u8x16_narrow_i16x8(wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(side), down), wasm_i16x8_add(wasm_u16x8_extend_high_u8x16(side), down));
	}
	}
	left[n] = last;
	if (n == 16) {
		wasm_v128_store(left, column);
		wasm_v128_store(above, row);
	}
	else {
		wasm_v128_store64_lane(left, column, 0);
		wasm_v128_store64_lane(above, row, 0);
	}
}

/* The brightness with a single mode. If it is quiet, all levels are zero. If it is known, its coefficients are
 * there after transform_large(). */
STEP void
code_large(Macroblock *m, int mode, int quiet, int known)
PROMISE(
	needs(BRIGHTNESS(m))
	writes(m->work, m->left, bytes(m->above_y, 16))
)
{
	Work *const w = &m->work;
	if (quiet) {
		w->some[0] = w->some[3] = 0;
		w->levels[24][0] = w->levels[24][1] = wasm_i32x4_splat(0);
		leave_prediction(&w->edges[0], mode, m->above_y, m->left.y, 16);
		return;
	}
	int16_t dc[16] = { 0 };
	vec some = wasm_i8x16_const_splat(0), r[16];
	if (!known)
		large_prediction(&w->edges[0], mode, 4, w->predicted);
	w->some[0] = w->some[3] = 0;
	w->levels[24][0] = w->levels[24][1] = some;
	for (int i = 0; i < 16; i++) {
		vec c[2];
		if (known) {
			c[0] = w->large[i][0];
			c[1] = w->large[i][1];
		}
		else
			residual(m->source.wide_luma[2 * i], m->source.wide_luma[2 * i + 1], w->predicted[2 * i], w->predicted[2 * i + 1], c);
		dc[i] = wasm_i16x8_extract_lane(c[0], 0);
		if (m->unseen >> i & 1) {
			w->levels[i][0] = w->levels[i][1] = wasm_i32x4_splat(0);
			continue;
		}
		some = wasm_v128_or(some, put_strong_levels(w->levels[i], c, &m->large));
	}
	w->some[0] = wasm_v128_any_true(some);
	code_averages(m, dc);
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

/* The coefficients of the colors with this mode, those of U first. Returns about how much they and the mode cost. If
 * those of U already cost too much, those of V are missing. */
STEP unsigned
try_colors(Macroblock *m, int mode, vec c[8][2], unsigned most)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && SETTINGS(m) && object(m->above_set, sizeof(uint16_t)) && object(c, 16 * sizeof(vec)))
	writes(m->work, bytes(c, 16 * sizeof(vec)))
)
{
	const vec *const p = m->work.predicted;
	unsigned cost = m->settings->color_bits[mode & 3];
	for (int plane = 0; plane < 2; plane++) {
		unsigned above = *m->above_set >> (4 + 2 * plane), left = m->left.set >> (4 + 2 * plane);
		large_prediction(&m->work.edges[1 + plane], mode, 2, m->work.predicted);
		for (int i = 0; i < 4; i++) {
			const vec *const source = m->source.wide_chroma + 8 * plane + 2 * i;
			residual(source[0], source[1], p[2 * i], p[2 * i + 1], c[4 * plane + i]);
			unsigned some = 0;
			if (!(m->unseen & UNSEEN_COLOR << i))
				cost += m->effort < MOST_COSTS ? guessed_cost(c[4 * plane + i], &m->chroma) : cost_of_levels(c[4 * plane + i], &m->chroma, 2, (above >> (i & 1) & 1) + (left >> (i >> 1) & 1), &some);
			above = WITH(above, i & 1, some);
			left = WITH(left, i >> 1, some);
		}
		if (cost >= most)
			break;
	}
	return cost;
}

/* The colors, with this mode or another one that costs less. So many are tried, those with small scores first. If a score is half as
 * large again as the first one, the mode hardly ever costs less.
 * Without a try, all levels are zero. Returns the mode. */
STEP int
code_chroma(Macroblock *m, int mode, vec scores, int tries)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && SETTINGS(m) && object(m->above_set, sizeof(uint16_t)) && object(m->above_u, 8) && object(m->above_v, 8))
	writes(m->work, m->left, bytes(m->above_u, 8), bytes(m->above_v, 8))
)
{
	vec tried[2][8][2];
	int32_t left[4];
	wasm_v128_store(left, scores);
	unsigned least = ~0u;
	int now = 0, i = mode & 3;
	const int most = m->effort != MOST_COSTS ? INT32_MAX - 1 : left[i] + left[i] / 2;
	/* Nothing to compare? */
	if (tries > 1 && (left[0] <= most) + (left[1] <= most) + (left[2] <= most) + (left[3] <= most) == 1)
		tries = 1;
	for (int n = 0; tries > 1 && n < 4 && n < tries; n++) {
		if (n) {
			i = 0;
			for (int k = 1; k < 4; k++)
				i = left[k] < left[i] ? k : i;
			if (left[i] > most)
				break;
		}
		left[i] = INT32_MAX;
		const unsigned cost = try_colors(m, i, tried[now], least);
		if (cost < least) {
			least = cost;
			mode = i;
			now = !now;
		}
	}
	const vec (*const waves)[2] = (const vec (*)[2]) tried[!now];
	Work *const w = &m->work;
	if (!tries) {
		w->some[1] = w->some[2] = 0;
		leave_prediction(&w->edges[1], mode, m->above_u, m->left.u, 8);
		leave_prediction(&w->edges[2], mode, m->above_v, m->left.v, 8);
		return mode;
	}
	for (int plane = 0; plane < 2; plane++) {
		vec some = wasm_i8x16_const_splat(0), r[4];
		vec (*const levels)[2] = w->levels + 16 + 4 * plane;
		const vec *const source = m->source.wide_chroma + 8 * plane, *const p = w->predicted;
		large_prediction(&w->edges[1 + plane], mode, 2, w->predicted);
		for (int i = 0; i < 4; i++) {
			if (m->unseen & UNSEEN_COLOR << i) {
				levels[i][0] = levels[i][1] = wasm_i32x4_splat(0);
				continue;
			}
			vec c[2];
			if (tries > 1) {
				c[0] = waves[4 * plane + i][0];
				c[1] = waves[4 * plane + i][1];
			}
			else
				residual(source[2 * i], source[2 * i + 1], p[2 * i], p[2 * i + 1], c);
			some = wasm_v128_or(some, put_levels(levels[i], c, &m->chroma));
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

/* The symbols and the edges of a macroblock without coefficients, whose modes are both MODE_DC */
INLINE void
put_nothing(Macroblock *m)
{
	memset(m->above_modes, 0, 4);
	memset(m->left.modes, 0, 4);
	*m->above_set = 0;
	m->left.set = 0;
	*m->modes++ = fixed_symbol(m->usual_skip + 1);
	*m->modes++ = fixed_symbol(ROW_I16 + MODE_DC);
	*m->modes++ = fixed_symbol(ROW_CHROMA + MODE_DC);
}

INLINE int
squared(int a, int b)
{
	return (a - b) * (a - b);
}

/* Most of a drawing or a screenshot are areas with a single color. If all samples of a macroblock are the same, and all of those
 * around it, too, then all modes predict the same, and the first one costs the least. If this is near enough, there are no
 * coefficients, and the edges stay as they are. So this says what code_macroblock() would do, for a tenth of the time. */
INLINE int
is_plain(const Macroblock *m, const uint8_t samples[4])
{
	const Settings *const v = m->usual;
	const int y = m->above_y[0], a = m->above_u[0], b = m->above_v[0];
	const vec light = wasm_i8x16_splat(y), colors = low_halves(wasm_i8x16_splat(a), wasm_i8x16_splat(b));
	const vec other = wasm_v128_or(wasm_v128_xor(wasm_v128_load(m->above_y), light),
		wasm_v128_or(wasm_v128_xor(wasm_v128_load(m->left.y), light), wasm_v128_xor(wasm_v128_load(m->left.y + 1), light)));
	const vec top = wasm_v128_load64_lane(m->above_v, wasm_v128_load64_zero(m->above_u), 1);
	const vec side = wasm_v128_load64_lane(m->left.v, wasm_v128_load64_zero(m->left.u), 1);
	const vec side2 = wasm_v128_load64_lane(m->left.v + 1, wasm_v128_load64_zero(m->left.u + 1), 1);
	const vec other2 = wasm_v128_or(wasm_v128_xor(top, colors), wasm_v128_or(wasm_v128_xor(side, colors), wasm_v128_xor(side2, colors)));
	if (wasm_v128_any_true(wasm_v128_or(other, other2)))
		return 0;
	const int error = 256 * squared(samples[0], y), error2 = 64 * (squared(samples[1], a) + squared(samples[2], b));
	return error < v->quiet && (int) ((unsigned) error + v->large_score[MODE_DC]) <= v->penalty && error2 < (m->flat ? 64 : v->quiet_chroma);       /* the steps for flat areas could make any other color exact */
}

/* Does this macroblock with details look like letters or lines? Then at least 4 of its 16 blocks have nearly one brightness. In photos, the
 * details are everywhere. */
INLINE int
is_drawn(const Macroblock *m)
PROMISE(needs(object(m, sizeof(Macroblock))) writes())
{
	int flat = 0;
	for (int i = 0; i < 16; i++) {
		const vec a = m->source.wide_luma[2 * i], b = m->source.wide_luma[2 * i + 1], first = wasm_i16x8_splat(wasm_i16x8_extract_lane(a, 0));
		const vec most = wasm_i16x8_max(wasm_i16x8_abs(wasm_i16x8_sub(a, first)), wasm_i16x8_abs(wasm_i16x8_sub(b, first)));
		flat += !wasm_v128_any_true(wasm_i16x8_gt(most, SPLAT16(2)));
	}
	return flat >= 4;
}

/* Returns whether the macroblock has no coefficients. */
static int
code_macroblock(Macroblock *m, int has_above, int has_left)
PROMISE(
	needs((has_above == 0 || has_above == 1) && (has_left == 0 || has_left == 1))
	needs(BRIGHTNESS(m) && SETTINGS(m) && TOKENS(m, 25) && object(m->above_u, 8) && object(m->above_v, 8) && object(m->above_modes, 4))
	needs(object(m->above_set, sizeof(uint16_t)) && object(m->modes, sizeof(uint32_t) * MB_MODES))
	writes(pointer(m->tokens), whole(m->tokens), pointer(m->modes), whole(m->modes), m->left, m->work)
	writes(bytes(m->above_y, 16), bytes(m->above_u, 8), bytes(m->above_v, 8), bytes(m->above_modes, 4), *m->above_set)
	gives(returned >= 0 && returned <= 1 && ADDS(m, 25))
	gives(within(before(m->modes), m->modes, before(m->modes) + MB_MODES))
)
{
	if ((m->unseen & UNSEEN_ALL) == UNSEEN_ALL) {
		fill_light(m, has_above, has_left);
		fill_colors(m, has_above, has_left);
		put_nothing(m);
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
		if (m->effort == MOST_COSTS && !quiet && !is_drawn(m))
			m->effort = m->otherwise;
		Split s;
		int known = 0;
		if (m->effort < MOST_COSTS) {
			const int by_errors = m->effort == BY_ERRORS;
			divided = limit > 0 && code_split(m, &s, by_errors ? (unsigned) limit : 2u * limit);
			/* Far from the limit, the errors are enough to decide. Near it, the guesses do. */
			known = divided && !by_errors && s.score >= (unsigned) (limit - limit / 4);
			if (known) {
				transform_large(m, mode);
				divided = guessed_split(m, &s) < guessed_large(m, mode);
			}
		}
		else if (!quiet && !(m->effort == MOST_COSTS && limit <= -v->penalty / 2)) {
			/* With a large error, a mode for each block costs less nearly always. */
			known = limit <= v->penalty / 2;
			if (known)
				transform_large(m, mode);
			divided = code_cheapest_split(m, &s, known ? cost_of_large(m, mode) : ~0u);
		}
		if (divided)
			keep_split(m, &s, split);
		else
			code_large(m, mode, quiet, known);
	}
	else {
		fill_light(m, has_above, has_left);
		w->some[0] = w->some[3] = 0;
		w->levels[24][0] = w->levels[24][1] = wasm_i32x4_splat(0);
	}
	const vec errors = wasm_i32x4_add(large_errors(&e[1], m->source.wide_chroma, 2), large_errors(&e[2], m->source.wide_chroma + 8, 2));
	int chroma = best_of_four(errors, v->chroma_score, &score);
	const vec scores = wasm_i32x4_add(errors, wasm_v128_load(v->chroma_score));
	const int quiet_chroma = (int) ((unsigned) score - v->chroma_score[chroma]) < v->quiet_chroma;
	const int tries = quiet_chroma ? 0 : m->effort < MOST_COSTS ? modes_to_try(m, &m->chroma, (unsigned) score - v->chroma_score[chroma], 32, 4) : m->effort == ALL_COSTS ? 4 : 3;
	chroma = code_chroma(m, chroma, scores, tries) & 3;
	const int skip = !(w->some[0] | w->some[1] | w->some[2] | w->some[3]);
	if (skip) {
		/* Without averages, those of the neighbours stay. */
		*m->above_set &= divided ? 256 : 0;
		m->left.set &= divided ? 256 : 0;
	}
	else
		put_tokens(m, divided);

	*m->modes++ = fixed_symbol(m->row_skip + skip);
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

enum {
	SAMPLES = 32000, SAMPLE = 64,
	/* A picture with this many coefficients gets a table of its own. Making one takes about 20 us, so
	 * with fewer coefficients it saves too little. */
	OWN_TABLE = 6000,
};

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
	const int several = v->has_flat || v->has_varied ? !v->one_kind : 0;
	put_bits(h, several, 1);              /* Are there segments? */
	if (several) {
		put_bits(h, 7, 3);            /* a map, and values that replace the usual ones */
		for (int i = 0; i < STEP_KINDS; i++)
		COUNTS(i, STEP_KINDS, *h)
		{
			put_bits(h, 1, 1);
			put_bits(h, v->steps[i], 7);
			put_bits(h, 0, 1);
		}
		for (int i = 0; i < STEP_KINDS; i++)
		COUNTS(i, STEP_KINDS, *h)
		{
			put_bits(h, 1, 1);
			put_bits(h, i == FINER_STEPS || i == COARSER_STEPS ? smoothing_for(clamp(v->steps[i], 0, 127)) : v->filter, 6);
			put_bits(h, 0, 1);
		}
		for (int i = 0; i < 3; i++)
		COUNTS(i, 3, *h)
		{
			put_bits(h, 1, 1);
			put_bits(h, v->share[i], 8);
		}
	}
	put_bits(h, 0, 1);                    /* normal loop filter */
	put_bits(h, v->filter, 6);
	put_bits(h, 0, 3);                    /* sharpness */
	put_bits(h, 0, 1);                    /* no filter deltas */
	h->parts = h->n;
	put_bits(h, 0, 2);
	put_bits(h, v->steps[USUAL_STEPS], 7);
	put_signed(h, t->mean, 4);
	put_signed(h, t->second, 4);
	put_signed(h, t->second, 4);
	put_signed(h, t->chroma_mean, 4);
	put_signed(h, 0, 4);
	put_bits(h, 0, 1);                    /* do not keep probabilities */
}

/* The probability that is the nearest to the share of zeros. In a sample, the
 * usual one counts as one more symbol, because something can be missing there
 * just by chance. */
static int
nearest_probability(Tally c, int usual, int sampled)
PROMISE(
	needs(usual >= 0 && usual <= 255 && (sampled == 0 || sampled == 1))
	writes()
	gives(returned >= 1 && returned <= 255)
)
{
	const uint64_t zeros = 256 * (uint64_t) c.zero + sampled * usual, all = (uint64_t) c.zero + c.one + sampled;
	const uint64_t p = all ? (zeros + all / 2) / all : 1;
	return p < 1 ? 1 : p < 255 ? (int) p : 255;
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
		const int price = pictures * (vp8_bit_cost[255 - update] - vp8_bit_cost[update] + 8 * 256);
		/* No bit costs more than the first one of the table, so a few of them can't save this. */
		if (((uint64_t) c.zero + c.one) * step * vp8_bit_cost[0] > (uint64_t) price) {
			const int next = nearest_probability(c, p, step > 1);
			const int64_t gain = branch_cost(c, p) - branch_cost(c, next);
			if (gain > price / step) {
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
	gives(APART(v, count))
	gives(any_picture < 0 || any_picture >= count || END_OF(v, ONE_OF(any_picture, QUEUE)) <= v->parts)
	gives(ANY_FRAME(v).table == before(ANY_FRAME(v).table) && ANY_FRAME(v).part_bits == before(ANY_FRAME(v).part_bits))
)
{
	int parts = 0;
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, parts, bytes(v->frames, sizeof(v->frames)))
		keeps(i >= 0 && i <= count && parts >= 0 && parts <= MAX_PARTS * i)
		keeps(APART(v, i) && every(other, QUEUE, other >= i || END_OF(v, other) <= parts))
		keeps(ANY_FRAME(v).table == entered(ANY_FRAME(v).table) && ANY_FRAME(v).part_bits == entered(ANY_FRAME(v).part_bits))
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
	writes(WRITES_HEAD(v))
	gives(v->said.head == v->said.last && v->head_bits == bits)
)
{
	const int at = clamp(header.parts, 0, HEADER_ENTRIES - 2);
	header.entry[at] = entry_of(128, bits >> 1);
	header.entry[at + 1] = entry_of(128, bits & 1);
	v->head_size = code_single(&v->prefix, header.entry, clamp(header.n, 0, HEADER_ENTRIES), v->head);
	v->head_bits = bits;
	only_proof(v->said.head = v->said.last;)
}

/* The number of the table for a picture */
static int
table_of(const Vp8 *v, int picture)
{
	return v->frames[picture & (QUEUE - 1)].table & (TABLES - 1);
}

/* Each picture repeats its probabilities, so sharing them only saves time. Pictures with many coefficients
 * have tables of their own, as long as there are some. */
static void
choose_tables(Vp8 *v, int count)
PROMISE(
	needs(ENCODER(v) && count >= 1 && count <= QUEUE)
	writes(bytes(v->frames, sizeof(v->frames)), v->tables)
	gives(v->tables >= 1 && v->tables <= TABLES)
	gives(any_picture < 0 || any_picture >= count || (ANY_FRAME(v).table >= 0 && ANY_FRAME(v).table < v->tables))
)
{
	/* The first table is for all pictures with fewer coefficients, if there are any. */
	int tables = 0;
	for (int i = 0; i < count; i++)
	LOOP(writes(i, tables) keeps(i >= 0 && i <= count && (tables == 0 || tables == 1)) keeps(tables == 1 || any_picture < 0 || any_picture >= i || ANY_FRAME(v).symbols >= OWN_TABLE) lessens(count - i))
		tables |= v->frames[i].symbols < OWN_TABLE;
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, tables, bytes(v->frames, sizeof(v->frames)))
		keeps(i >= 0 && i <= count && tables >= 0 && tables <= TABLES)
		keeps(any_picture < 0 || any_picture >= i || (ANY_FRAME(v).table >= 0 && ANY_FRAME(v).table < (tables ? tables : 1)))
		lessens(count - i)
	)
	{
		Frame *const f = &v->frames[i];
		f->table = f->symbols >= OWN_TABLE && tables < TABLES ? tables++ : 0;
	}
	v->tables = clamp(tables, 1, TABLES);
}

/* Choose the probabilities of a table from the symbols of its pictures, and code what
 * these begin with. */
static void
make_table(Vp8 *v, int table, int count)
PROMISE(
	needs(ENCODER(v) && table >= 0 && table < TABLES && count >= 1 && count <= QUEUE)
	writes(WRITES_TABLE(v))
	gives(v->said.head == v->said.last)
	gives(any_table == table ? v->said.vectors == v->said.last : v->said.vectors == before(v->said.vectors))
)
{
	size_t at = 0, symbols = 0;
	int first = 0, pictures = 0;
	for (int i = count - 1; i >= 0; i--)
	LOOP(writes(i, first, pictures, symbols) keeps(i >= -1 && i < count && first >= 0 && first < count && pictures >= 0 && pictures < count - i) lessens(i + 1))
		if (table_of(v, i) == table) {
			first = i;
			pictures++;
			symbols += v->frames[i].symbols;
		}
	const int step = 1 + (int) (symbols / SAMPLES);
	memset(counts, 0, sizeof(counts));
	for (int i = 0; i < count; i++)
	COUNTS(i, count, at, whole(counts))
		if (table_of(v, i) == table)
			at = count_picture(&v->frames[i], (size_t) SAMPLE * step, at);
	memset(branches, 0, sizeof(branches));
	for (int type = 0; type < 4; type++)
	COUNTS(type, 4, whole(branches))
		count_branches(type);
	header.n = 0;
	write_settings(v, &header);
	write_probabilities(&header, probs, branches, step, pictures ? pictures : 1);
	only_proof(v->said.last++;)
	put_bits(&header, 1, 1);
	put_bits(&header, v->skip, 8);
	token_vectors(v->vectors[table], probs);
	only_proof(if (table == any_table) v->said.vectors = v->said.last;)
	code_head(v, part_bits(v, first));
}

/* Change the modes of a picture so that they don't say which steps a macroblock has. */
static void
leave_out_steps(Run r)
PROMISE(needs(1) writes(heap))
{
	while (r.symbols)
	LOOP(writes(r, heap) lessens(r.symbols))
	{
		uint32_t n;
		uint32_t *const symbol = (uint32_t *) next_symbols(&r, &n);
		if (!symbol)
			break;
		for (uint32_t i = 0; i < n; i++)
		COUNTS(i, n, heap)
		{
			const int row = symbol[i] >> 8 & 255;
			if ((row & ~1) == ROW_STEPS)
				symbol[i] = fixed_symbol(ROW_SKIP + (row & 1));
		}
		skip_symbols(&r, n);
	}
}

/* The probability of a zero, from how often there is one and how often there isn't */
static int
share_of_zeros(uint64_t zeros, uint64_t ones)
PROMISE(needs(zeros <= UINT32_MAX && ones <= UINT32_MAX) writes() gives(returned >= 1 && returned <= 255))
{
	const uint64_t all = zeros + ones;
	const int share = 255 - (int) (all ? (ones * 255 + all / 2) / all & 255 : 0);
	return share < 1 ? 1 : share;
}

/* Choose what the pictures have in common, from the symbols so far, and make the first table. `complete` says that no more symbols follow. */
static void
begin_batch(Vp8 *v, int count, int complete)
PROMISE(
	needs(ENCODER(v) && count >= 1 && count <= QUEUE)
	writes(bytes(v->frames, sizeof(v->frames)), v->skip, bytes(v->share, sizeof(v->share)), v->one_kind, v->tables, v->begun, WRITES_TABLE(v), heap)
	gives(v->tables >= 1 && v->tables <= TABLES)
	gives(any_picture < 0 || any_picture >= count || (ANY_FRAME(v).table >= 0 && ANY_FRAME(v).table < v->tables))
	gives(v->said.head == v->said.last && (any_table != 0 || v->said.vectors == v->said.last))
)
{
	uint64_t macroblocks = 0, skipped = 0;
	uint32_t kinds[STEP_KINDS] = { 0 };
	for (int i = 0; i < count; i++)
	COUNTS(i, count, macroblocks, skipped, whole(kinds))
	{
		macroblocks += v->frames[i].macroblocks;
		skipped += v->frames[i].skipped;
		for (int k = 0; k < STEP_KINDS; k++)
			kinds[k] += v->frames[i].kinds[k];
	}
	const int skip = skipped && macroblocks ? 255 - (int) (skipped * 255 / macroblocks & 255) : 255;
	v->skip = skip ? skip : 1;
	const uint64_t others = (uint64_t) kinds[COARSER_STEPS] + kinds[FLAT_STEPS];
	v->share[0] = share_of_zeros(((uint64_t) kinds[USUAL_STEPS] + kinds[FINER_STEPS]) & UINT32_MAX, others & UINT32_MAX);
	v->share[1] = share_of_zeros(kinds[USUAL_STEPS], kinds[FINER_STEPS]);
	v->share[2] = share_of_zeros(kinds[COARSER_STEPS], kinds[FLAT_STEPS]);
	v->one_kind = (v->has_flat || v->has_varied) && complete && !kinds[FINER_STEPS] && !others;
	for (int i = 0; v->one_kind && i < count; i++)
	COUNTS(i, count, heap)
		leave_out_steps(v->frames[i].modes);
	choose_parts(v, count);
	choose_tables(v, count);
	make_table(v, 0, count);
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
	writes(LIST_OF(v), heap)
	gives(!FIRST_FITS(v, picture) || !ELSEWHERE(v, picture) || PART_STAYS(v, before))
)
{
	const Frame *const f = &v->frames[picture];
	const int parts = 1 << part_bits(v, picture);
	size_t symbols[MAX_PARTS] = { 0 };
	for (uint32_t row = 0; row < f->rows; row++)
	COUNTS(row, f->rows, whole(symbols))
		symbols[row & (parts - 1)] += run_at(f->runs, row).symbols;
	for (int k = 0; k < parts; k++)
	LOOP(
		writes(k, LIST_OF(v), heap)
		keeps(k >= 0 && k <= parts)
		keeps(!FIRST_FITS(v, picture) || !ELSEWHERE(v, picture) || PART_STAYS(v, entered))
		lessens(parts - k)
	)
		if (!begin_partition(&v->list[token_part(v, picture, k)], symbols[k] + LANE_BYTES + 1))
			return 0;
	return 1;
}

/* Hand the rows of a picture to its partitions in turn. */
static void
hand_over(Vp8 *v, int picture, uint32_t from, uint32_t to, int open)
PROMISE(
	needs(ENCODER(v) && picture >= 0 && picture < QUEUE)
	writes(LIST_OF(v))
	gives(!FIRST_FITS(v, picture) || (ELSEWHERE(v, picture) ? PART_STAYS(v, before) : BELONGS(v, picture)))
)
{
	const Place runs = v->frames[picture].runs;
	const int bits = part_bits(v, picture);
	for (int k = 0; k < 1 << bits; k++)
	LOOP(
		writes(k, LIST_OF(v))
		keeps(k >= 0 && k <= 1 << bits)
		keeps(!FIRST_FITS(v, picture) || !ELSEWHERE(v, picture) || PART_STAYS(v, entered))
		keeps(!FIRST_FITS(v, picture) || ELSEWHERE(v, picture) || any_place - v->frames[picture].first >= k || BELONGS(v, picture))
		lessens((1 << bits) - k)
	)
	{
		Partition *const p = &v->list[token_part(v, picture, k)];
		const uint32_t first = from + k;
		p->now = (Run) { 0 };
		p->runs = runs;
		p->at = first;
		p->distance = 1 << bits;
		p->left = to > first ? ((to - first - 1) >> bits) + 1 : 0;
		p->open = open;
		p->table = table_of(v, picture);
	}
}

/* Begin the partition with the modes of a picture. The start of the modes is coded. */
static int
begin_modes(Vp8 *v, int picture)
PROMISE(
	needs(ENCODER(v) && picture >= 0 && picture < QUEUE)
	writes(LIST_OF(v), v->said.modes, heap)
	gives(BEHIND_PARTS(v) || PART_STAYS(v, before))
	gives(v->said.modes == before(v->said.modes) || picture == any_picture)
	gives(!returned || picture != any_picture || v->said.modes == v->said.head)
)
{
	const Run modes = v->frames[picture].modes;
	const size_t head = v->head_size < sizeof(v->head) ? v->head_size : sizeof(v->head);
	Piece *const bytes = new_piece(head + modes.symbols + LANE_BYTES + 1);
	if (!bytes || bytes->room < head)
		return 0;
	copy_bytes(bytes->data, v->head, head only_proof(, 0));
	bytes->size = head;
	check_piece(bytes);
	v->list[mode_part(v, picture)] = (Partition) { .now = modes, .modes = 1, .bytes = bytes, .coder = v->prefix, .next = -1 };
	only_proof(if (picture == any_picture) v->said.modes = v->said.head;)
	return 1;
}

/* Begin the modes of those pictures with this table that have so many bits for the number of their partitions. */
static int
begin_modes_with(Vp8 *v, int table, int bits, int count)
PROMISE(
	needs(ENCODER(v) && bits >= 0 && bits <= 3 && count >= 0 && count <= QUEUE)
	writes(LIST_OF(v), WRITES_HEAD(v), v->said.modes, heap)
	gives(BEHIND_PARTS(v) || PART_STAYS(v, before))
	gives(before(v->said.head) != v->said.last || v->said.head == v->said.last)
	gives(OF_TABLE(v, table, count) && (ANY_FRAME(v).part_bits & 3) == bits ?
		!returned || before(v->said.head) != v->said.last || v->said.modes == v->said.last : v->said.modes == before(v->said.modes))
)
{
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, LIST_OF(v), WRITES_HEAD(v), v->said.modes, heap)
		keeps(i >= 0 && i <= count && (BEHIND_PARTS(v) || PART_STAYS(v, entered)))
		keeps(entered(v->said.head) != v->said.last || v->said.head == v->said.last)
		keeps(OF_TABLE(v, table, count) && (ANY_FRAME(v).part_bits & 3) == bits ?
			entered(v->said.head) != v->said.last || any_picture >= i || v->said.modes == v->said.last : v->said.modes == entered(v->said.modes))
		lessens(count - i)
	)
	{
		if (table_of(v, i) != table || part_bits(v, i) != bits)
			continue;
		if (v->head_bits != bits)
			code_head(v, bits);
		if (!begin_modes(v, i))
			return 0;
	}
	return 1;
}

/* The same for all pictures with this table, together with their starts */
static int
begin_modes_of(Vp8 *v, int table, int count)
PROMISE(
	needs(ENCODER(v) && count >= 0 && count <= QUEUE)
	writes(LIST_OF(v), WRITES_HEAD(v), v->said.modes, heap)
	gives(BEHIND_PARTS(v) || PART_STAYS(v, before))
	gives(before(v->said.head) != v->said.last || v->said.head == v->said.last)
	gives(OF_TABLE(v, table, count) ?
		!returned || before(v->said.head) != v->said.last || v->said.modes == v->said.last : v->said.modes == before(v->said.modes))
)
{
	/* The start is there for some of them. */
	const int there = v->head_bits & 3;
	for (int k = 0; k < 4; k++)
	LOOP(
		writes(k, LIST_OF(v), WRITES_HEAD(v), v->said.modes, heap)
		keeps(k >= 0 && k <= 4 && (BEHIND_PARTS(v) || PART_STAYS(v, entered)))
		keeps(entered(v->said.head) != v->said.last || v->said.head == v->said.last)
		keeps(OF_TABLE(v, table, count) ? entered(v->said.head) != v->said.last || (((ANY_FRAME(v).part_bits & 3) - there) & 3) >= k || v->said.modes == v->said.last :
			v->said.modes == entered(v->said.modes))
		lessens(4 - k)
	)
		if (!begin_modes_with(v, table, (there + k) % 4, count))
			return 0;
	return 1;
}

/* Begin the modes of all pictures. The first table is there, and the start that belongs to it. */
static int
begin_all_modes(Vp8 *v, int count)
PROMISE(
	needs(ENCODER(v) && count >= 1 && count <= QUEUE)
	writes(LIST_OF(v), WRITES_TABLE(v), v->said.modes, heap)
	gives(BEHIND_PARTS(v) || PART_STAYS(v, before))
	gives(!returned || before(v->said.head) != before(v->said.last) || (any_table == 0 && before(v->said.vectors) != before(v->said.last)) ||
		!OF_TABLE(v, any_table, count) || any_table >= v->tables || v->said.modes == v->said.vectors)
)
{
	const int tables = clamp(v->tables, 1, TABLES);
	for (int i = 0; i < tables; i++)
	LOOP(
		writes(i, LIST_OF(v), WRITES_TABLE(v), v->said.modes, heap)
		keeps(i >= 0 && i <= tables && (BEHIND_PARTS(v) || PART_STAYS(v, entered)))
		keeps(entered(v->said.head) != entered(v->said.last) || i > 0 || (v->said.head == v->said.last && v->said.last == entered(v->said.last) && v->said.vectors == entered(v->said.vectors)))
		keeps(entered(v->said.head) != entered(v->said.last) || (any_table == 0 && entered(v->said.vectors) != entered(v->said.last)) ||
			!OF_TABLE(v, any_table, count) || any_table >= i || v->said.modes == v->said.vectors)
		lessens(tables - i)
	)
	{
		if (i)
			make_table(v, i, count);
		if (!begin_modes_of(v, i, count))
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
		begin_batch(v, 1, 0);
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
	uint32_t modes, skipped, kinds[STEP_KINDS];
} Coded;

enum {
	/* The room for coefficients in a piece of memory, and the distance between
	 * rows. Which of them are counted for the probabilities depends on where
	 * a piece ends. */
	TOKEN_BYTES = 59984, GAP = 16,
};

/* The three samples of a color */
INLINE void
samples_of(uint8_t out[4], uint32_t pixel)
{
	const vec p = wasm_i32x4_splat(pixel), br = wasm_v128_and(p, SPLAT16(0xff)), ga = wasm_u16x8_shr(p, 8);
	const vec four_br = wasm_i16x8_shl(br, 2), four_ga = wasm_i16x8_shl(ga, 2);
	const vec light = weigh_shades(br, ga, SHADES.bright, 15), u = weigh_shades(four_br, four_ga, SHADES.first, 17), v = weigh_shades(four_br, four_ga, SHADES.second, 17);
	const vec all = wasm_i16x8_narrow_i32x4(zip_low32(light, v), zip_low32(u, v));
	wasm_v128_store32_lane(out, wasm_u8x16_narrow_i16x8(pick8(all, 0, 1, 8, 9, 2, 3, 2, 3, -1, -1, -1, -1, -1, -1, -1, -1), all), 0);
}

/* Is this a whole macroblock of a single color, which is_plain() knows? */
/* Proof: any-loads */
INLINE int
all_plain(Macroblock *m, const Strip *s, int column)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && object(m->usual, sizeof(Settings)) && object(m->above_y, 16) && object(m->above_u, 8) && object(m->above_v, 8))
	needs(STRIP(s) && column >= 0 && column <= (s->width - 1) / 16)
	writes(m->single, bytes(m->samples, sizeof(m->samples)))
)
{
	if (m->unseen || s->height < 16)
		return 0;
	if (s->y) {
		const uint8_t *const y = s->y + 16 * column, *const u = s->u + 8 * column, *const v = s->v + 8 * column;
		if (!s->complete && 16 * column + 16 > s->width)
			return 0;
		const vec light = wasm_v128_load8_splat(y), colors = low_halves(wasm_v128_load8_splat(u), wasm_v128_load8_splat(v));
		for (int i = 0; i < 4; i++) {
			const uint8_t *const p = y + 4 * i * s->stride;
			const vec a = wasm_v128_or(wasm_v128_xor(wasm_v128_load(p), light), wasm_v128_xor(wasm_v128_load(p + s->stride), light));
			const vec b = wasm_v128_or(wasm_v128_xor(wasm_v128_load(p + 2 * s->stride), light), wasm_v128_xor(wasm_v128_load(p + 3 * s->stride), light));
			if (wasm_v128_any_true(wasm_v128_or(a, b)))
				return 0;
		}
		vec other = wasm_i32x4_splat(0);
		for (int i = 0; i < 8; i++) {
			const int at = i * (s->stride / 2);
			other = wasm_v128_or(other, wasm_v128_xor(wasm_v128_load64_lane(v + at, wasm_v128_load64_zero(u + at), 1), colors));
		}
		if (wasm_v128_any_true(other))
			return 0;
		const uint8_t samples[4] = { *y, *u, *v };
		return is_plain(m, samples);
	}
	const uint8_t *const p = s->bgra + s->above * s->stride + 64 * column;
	if (16 * column + 16 > s->width || !single_color(p, s->stride))
		return 0;
	uint32_t pixel;
	memcpy(&pixel, p, 4);
	if (m->single != pixel) {
		samples_of(m->samples, pixel);
		m->single = pixel;
	}
	if (!is_plain(m, m->samples))
		return 0;
	/* Next to other colors, its own could move. */
	return comparison_for(s) != ALL_COMPARED || ((!s->alpha || opaque_around(s, 16 * column)) && !uneven_edges(s, 16 * column));
}

/* The samples of a macroblock, if anybody sees them */
INLINE void
load_source(Macroblock *m, const Strip *s, int column)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && STRIP(s) && column >= 0 && column <= (s->width - 1) / 16)
	writes(m->source, whole(&around))
)
{
	if ((m->unseen & UNSEEN_ALL) == UNSEEN_ALL)
		return;
	if (s->y)
		load_planes(&m->source, s, column, m->unseen);
	else
		load_pixels(&m->source, s, column, m->unseen);
}

/* Whether all samples in n vectors differ by at most so much */
INLINE int
is_flat(const vec *x, int n, int most)
{
	vec least = x[0], largest = x[0];
	for (int i = 1; i < n; i++) {
		least = wasm_i16x8_min(least, x[i]);
		largest = wasm_i16x8_max(largest, x[i]);
	}
	/* The range of all lanes: the largest one, and that of the others turned around */
	least = wasm_i16x8_min(least, wasm_i64x2_shuffle(least, least, 1, 0));
	largest = wasm_i16x8_max(largest, wasm_i64x2_shuffle(largest, largest, 1, 0));
	least = wasm_i16x8_min(least, wasm_i32x4_shuffle(least, least, 1, 0, 3, 2));
	largest = wasm_i16x8_max(largest, wasm_i32x4_shuffle(largest, largest, 1, 0, 3, 2));
	const int low = wasm_i16x8_extract_lane(least, 0), low2 = wasm_i16x8_extract_lane(least, 1), high = wasm_i16x8_extract_lane(largest, 0), high2 = wasm_i16x8_extract_lane(largest, 1);
	return (high > high2 ? high : high2) - (low < low2 ? low : low2) <= most;
}

/* The sum of the 64 samples of a color */
INLINE int
sum_of_color(const vec x[8])
{
	vec sum = wasm_i32x4_splat(0);
	for (int i = 0; i < 8; i++)
		sum = wasm_i32x4_add(sum, wasm_i32x4_extadd_pairwise_i16x8(x[i]));
	return wasm_i32x4_extract_lane(sum, 0) + wasm_i32x4_extract_lane(sum, 1) + wasm_i32x4_extract_lane(sum, 2) + wasm_i32x4_extract_lane(sum, 3);
}

/* What it is worth to have finer steps in this macroblock: the logarithm to base 2 of what they do for the look with each bit, against
 * the mean of many public pictures. Errors are easy to see where there is a weak pattern, and hide in a strong one. They are also easier to see
 * in the dark than in the light. For each macroblock of such pictures, finer and coarser steps changed SSIMULACRA2 and butteraugli,
 * and this function fits both. Returns NO_WORTH for one color, which has no waves. */
#define NO_WORTH -100.f
STEP float
worth_of(const vec light[32])
PROMISE(needs(object(light, 512)) writes())
{
	vec squares = wasm_i32x4_splat(0), means = squares, all = squares;
	for (int i = 0; i < 32; i += 8) {
		vec sums[4];
		for (int k = 0; k < 4; k++) {
			const vec a = light[i + 2 * k], b = light[i + 2 * k + 1];
			squares = wasm_i32x4_add(squares, wasm_i32x4_add(wasm_i32x4_dot_i16x8(a, a), wasm_i32x4_dot_i16x8(b, b)));
			sums[k] = wasm_i32x4_extadd_pairwise_i16x8(wasm_i16x8_add(a, b));
		}
		/* Each lane is the sum of another block of 4 x 4 samples. */
		const vec p = zip_low32(sums[0], sums[1]), q = zip_high32(sums[0], sums[1]), r = zip_low32(sums[2], sums[3]), s = zip_high32(sums[2], sums[3]);
		const vec two = wasm_i32x4_add(p, q), more = wasm_i32x4_add(r, s);
		const vec four = wasm_i32x4_add(wasm_i64x2_shuffle(two, more, 0, 2), wasm_i64x2_shuffle(two, more, 1, 3));
		means = wasm_i32x4_add(means, wasm_i32x4_mul(four, four));
		all = wasm_i32x4_add(all, four);
	}
	const int sum = wasm_i32x4_extract_lane(sum_lanes(all), 0), square = wasm_i32x4_extract_lane(sum_lanes(squares), 0);
	const int waves = 16 * square - wasm_i32x4_extract_lane(sum_lanes(means), 0);       /* 4096 times the mean variance of the blocks */
	if ((int64_t) 256 * square - (int64_t) sum * sum < 3600)       /* a variance below 0.055 */
		return NO_WORTH;
	/* From the samples of a file, 16 to 235, to levels from 0 to 255 */
	const float scale = 255 / 219.f, variance = waves * (scale * scale / 4096), level = (sum / 256.f - 16) * scale;
	const float fine = log2f(1 + variance), x = fine < 10 ? fine : 10, y = level < 16 ? 16 : level > 240 ? 240 : level;
	return (x < 4 ? 0.42f + 0.2325f * x : 1.35f - 0.52f * (x - 4)) + (y < 80 ? -0.23f + 0.85f / 64 * (y - 16) : y < 160 ? 0.62f - 0.006f * (y - 80) : 0.14f - 0.67f / 80 * (y - 160));
}

/* Whether this macroblock is flat, and the usual steps would leave one of its colors too far from the right one */
STEP int
needs_flat(const Macroblock *m, int has_above, int has_left)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && object(m->usual, sizeof(Settings)) && object(m->above_u, 8) && object(m->above_v, 8))
	needs((has_above == 0 || has_above == 1) && (has_left == 0 || has_left == 1))
	writes()
	gives(returned == 0 || returned == 1)
)
{
	const vec *const light = m->source.wide_luma, *const colors = m->source.wide_chroma;
	/* Most macroblocks with details have some in the first rows. */
	if (m->unseen || !is_flat(light, 4, FLAT_LIGHT) || !is_flat(colors, 8, FLAT_COLOR) || !is_flat(colors + 8, 8, FLAT_COLOR) || !is_flat(light, 32, FLAT_LIGHT))
		return 0;
	/* Between uneven edges, another mode can predict another mean. That is rare enough. */
	const int u = edge_mean(m->above_u, m->left.u, 2, has_above, has_left), v = edge_mean(m->above_v, m->left.v, 2, has_above, has_left);
	const int step = 8 * wasm_i16x8_extract_lane(m->usual->chroma.step[0], 0);       /* in 1/64 of a level */
	const int apart[2] = { abs(sum_of_color(colors) - 64 * u), abs(sum_of_color(colors + 8) - 64 * v) };
	for (int i = 0; i < 2; i++) {
		const int rest = step > 0 ? apart[i] % step : 0;
		if ((rest < step - rest ? rest : step - rest) > FAR_COLOR)
			return 1;
	}
	return 0;
}

#define STEPS_OF(m) (m)->settings, (m)->prices, (m)->small, (m)->large, (m)->second, (m)->chroma, (m)->row_skip, (m)->kind

/* Code the next macroblocks with these steps. */
INLINE void
use_steps(Macroblock *m, const Settings *s, int kind, int row_skip)
PROMISE(needs(object(m, sizeof(Macroblock)) && object(s, sizeof(Settings))) writes(STEPS_OF(m)))
{
	m->kind = kind;
	m->settings = s;
	m->prices = kind == FLAT_STEPS ? &flat_prices : m->usual_prices;
	m->small = s->small;
	m->large = s->large;
	m->second = s->second;
	m->chroma = s->chroma;
	m->row_skip = row_skip;
}

/* Which steps this macroblock gets */
INLINE int
kind_of(const Macroblock *m, int has_above, int has_left)
PROMISE(
	needs(object(m, sizeof(Macroblock)) && object(m->usual, sizeof(Settings)) && object(m->above_u, 8) && object(m->above_v, 8))
	needs((has_above == 0 || has_above == 1) && (has_left == 0 || has_left == 1))
	writes()
	gives(returned >= USUAL_STEPS && returned < STEP_KINDS && (returned != FLAT_STEPS || m->flat) && (returned == USUAL_STEPS || returned == FLAT_STEPS || m->varied))
)
{
	if (m->flat && needs_flat(m, has_above, has_left))
		return FLAT_STEPS;
	if (!m->varied || m->unseen)
		return USUAL_STEPS;
	const float worth = worth_of(m->source.wide_luma), more = worth - m->middle;
	return worth == NO_WORTH ? USUAL_STEPS : more > 0.625f ? FINER_STEPS : more < -0.625f ? COARSER_STEPS : USUAL_STEPS;
}

/* Turn this macroblock of a strip into symbols. Returns whether it has no coefficients. */
INLINE int
take_macroblock(Macroblock *m, const Strip *s, int row, int column)
PROMISE(
	needs(object(m->usual, sizeof(Settings)) && object(m->usual_prices, sizeof(Prices)) && (missing(m->flat) || object(m->flat, sizeof(Settings))) && (missing(m->varied) || object(m->varied, 2 * sizeof(Settings))))
	needs(BRIGHTNESS(m) && SETTINGS(m) && TOKENS(m, 25) && object(m->above_u, 8) && object(m->above_v, 8) && object(m->above_modes, 4))
	needs(object(m->above_set, sizeof(uint16_t)) && object(m->modes, sizeof(uint32_t) * MB_MODES))
	needs(STRIP(s) && column >= 0 && column <= (s->width - 1) / 16)
	writes(pointer(m->tokens), whole(m->tokens), pointer(m->modes), whole(m->modes), m->left, m->work, m->source, m->single, bytes(m->samples, sizeof(m->samples)), STEPS_OF(m), bytes(m->kinds, sizeof(m->kinds)))
	writes(bytes(m->above_y, 16), bytes(m->above_u, 8), bytes(m->above_v, 8), bytes(m->above_modes, 4), *m->above_set, whole(&around))
	gives(returned >= 0 && returned <= 1 && ADDS(m, 25))
	gives(within(before(m->modes), m->modes, before(m->modes) + MB_MODES))
)
{
	if (all_plain(m, s, column)) {
		put_nothing(m);
		m->kinds[USUAL_STEPS]++;
		return 1;
	}
	load_source(m, s, column);
	const int kind = kind_of(m, row > 0, column > 0);
	m->kinds[kind]++;
	/* Neighbours often have the same kind. */
	if (kind != m->kind)
		use_steps(m, kind == USUAL_STEPS ? m->usual : kind == FLAT_STEPS ? m->flat : &m->varied[kind == COARSER_STEPS], kind, ROW_STEPS + 2 * kind);
	return code_macroblock(m, row > 0, column > 0);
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

/* Turn a macroblock into symbols, which go to these places at the ends of both outputs. m knows the edges around it. */
INLINE void
add_macroblock(Output *tokens, Output *modes, Macroblock *m, const Strip *s, int row, int column, Coded *r, uint32_t *token, uint32_t *mode)
PROMISE(
	needs(object(m->usual, sizeof(Settings)) && object(m->usual_prices, sizeof(Prices)) && (missing(m->flat) || object(m->flat, sizeof(Settings))) && (missing(m->varied) || object(m->varied, 2 * sizeof(Settings))))
	needs(object(tokens, sizeof(Output)) && object(modes, sizeof(Output)) && BRIGHTNESS(m) && SETTINGS(m))
	needs(object(m->above_u, 8) && object(m->above_v, 8) && object(m->above_modes, 4) && object(m->above_set, sizeof(uint16_t)))
	needs(STRIP(s) && column >= 0 && column <= (s->width - 1) / 16 && object(r, sizeof(Coded)))
	needs(object(token, sizeof(uint32_t) * MB_SYMBOLS) && object(mode, sizeof(uint32_t) * MB_MODES))
	writes(*tokens, *modes, *r, whole(token), whole(mode), pointer(m->tokens), pointer(m->modes), m->left, m->work, m->source, m->single, bytes(m->samples, sizeof(m->samples)), STEPS_OF(m), bytes(m->kinds, sizeof(m->kinds)))
	writes(bytes(m->above_y, 16), bytes(m->above_u, 8), bytes(m->above_v, 8), bytes(m->above_modes, 4), *m->above_set, whole(&around), heap)
)
{
	m->tokens = token;
	m->modes = mode;
	r->skipped += take_macroblock(m, s, row, column);
	const uint32_t symbols = m->tokens - token, mode_symbols = m->modes - mode;
	if (symbols)
		output_used(tokens, sizeof(*token) * symbols);
	output_used(modes, sizeof(*mode) * mode_symbols);
	r->tokens.symbols += symbols;
	r->modes += mode_symbols;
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
	m->last_column = column == (s->width - 1) / 16;
	m->effort = s->effort;
	m->otherwise = s->otherwise;
	m->unseen = s->unseen ? s->unseen[column] : 0;
	if (s->moving)
		m->unseen |= unseen_outside(s->width - 16 * column, s->height);
	Above *const above = &v->above;
	m->above_y = above->y + 16 * column;
	m->above_u = above->u + 8 * column;
	m->above_v = above->v + 8 * column;
	m->above_modes = above->modes + 4 * column;
	m->above_set = above->set + column;
	add_macroblock(&v->tokens, &v->modes, m, s, row, column, r, token, mode);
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
	m->flat = v->has_flat ? &flat : NULL;
	m->varied = v->has_varied && v->vary ? varied : NULL;
	m->middle = v->middle;
	memset(m->kinds, 0, sizeof(m->kinds));
	m->usual = &v->settings;
	m->usual_prices = &v->prices;
	m->usual_skip = v->has_flat || v->has_varied ? ROW_STEPS : ROW_SKIP;
	use_steps(m, m->usual, USUAL_STEPS, m->usual_skip);
	m->single = 0;               /* No opaque pixel is like this. */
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
	memcpy(r->kinds, m->kinds, sizeof(r->kinds));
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
	const int macroblocks = ((s->width + 15) >> 4) * ((s->height + 15) >> 4);
	const int large = macroblocks > LARGE_PICTURE, wanted = s->effort;
	const int usual = s->moving ? (s->guesses ? MORE_GUESSES : BY_ERRORS) : large ? BY_ERRORS : MOST_COSTS;
	const int effort = wanted == EFFORT_SMALL ? ALL_COSTS : wanted == EFFORT_FAST ? BY_ERRORS : usual;
	const int otherwise = macroblocks > SMALL_PICTURE ? GUESSES : MORE_GUESSES;
	*out = (Strip) { .large = large, .complete = s->complete, .moving = s->moving, .allowed = s->allowed, .effort = effort, .otherwise = otherwise, .stride = s->stride, .width = s->width, .height = rest < 16 ? rest : 16 };
	if (s->unseen && (at > s->macroblocks || s->macroblocks - at < columns))
		return 0;
	if (s->unseen)
		out->unseen = s->unseen + at;
	return rest;
}

/* A row of macroblocks of planes. Returns 0 if the picture ends before it. */
static int
strip_of_planes(const Picture *s, int row, Strip *out)
{
	if (begin_strip(s, row, out) < 1)
		return 0;
	const size_t at = (size_t) 16 * s->stride * row;
	const int w = s->complete ? (s->width + 15) & ~15 : s->width, h = s->complete ? 16 : out->height;
	if (at > s->bytes || s->bytes - at < (size_t) (s->stride * (h - 1) + w) || at / 4 > s->colors || s->colors - at / 4 < VP8_COLORS(s->stride, w, h))
		return 0;
	out->y = s->y + at;
	out->u = s->u + at / 4;
	out->v = s->v + at / 4;
	return 1;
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

/* Any row of macroblocks. unseen has room for what nobody sees in it. Returns 0 if the picture ends before it. */
static int
strip_at(const Picture *s, int row, Strip *out, Unseen unseen[COLUMNS])
PROMISE(
	needs(PICTURE(s) && row >= 0 && row < COLUMNS && object(out, sizeof(Strip)) && object(unseen, sizeof(Unseen) * COLUMNS))
	writes(*out, whole(unseen))
	gives(!returned || STRIP(out))
)
{
	if (s->y)
		return strip_of_planes(s, row, out);
	if (!strip_of(s, row, out))
		return 0;
	if (out->alpha) {
		find_unseen(out, unseen);
		out->unseen = unseen;
	}
	return 1;
}

/* Turn a row of macroblocks into symbols. Returns 0 if memory runs out. */
static int
code_row(Vp8 *v, const Picture *s, int row, Coded *r)
PROMISE(
	needs(ENCODER(v) && PICTURE(s) && row >= 0 && row < COLUMNS && object(r, sizeof(Coded)))
	writes(v->tokens, v->modes, v->above, *r, whole(&current), whole(&around), heap)
)
{
	Strip strip;
	Unseen unseen[COLUMNS];
	if (!strip_at(s, row, &strip, unseen))
		return 0;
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

/* Better modes make a picture better, but hardly smaller. EFFORT_SMALL has to make files smaller that look like the usual ones,
 * so its waves need to be a bit stronger for a level. The difference is larger where the usual modes are those with the smallest errors.
 * With these numbers, public pictures had about the same SSIMULACRA2 as usual at each quality. set_least() rounds to whole numbers, so
 * 0.045 and 0.048 are the same at Q80 and Q90. */
static void
need_stronger_waves(Settings *to, const Vp8Tuning *t, const Picture *s)
PROMISE(needs(object(to, sizeof(Settings)) && object(t, sizeof(Vp8Tuning)) && PICTURE(s)) writes(*to))
{
	const int macroblocks = ((s->width + 15) >> 4) * ((s->height + 15) >> 4);
	const float more = s->moving || macroblocks > LARGE_PICTURE ? 0.05f : 0.015f;
	set_least(&to->small, vp8_ac_steps[clamp(t->step, 0, 127)], 4, t->least + more, t->least_slope);
	to->large.least[0] = to->small.least[0];
	to->large.least[1] = to->small.least[1];
}

/* What a usual macroblock of a picture is worth: the mean of some that are spread over it. If sharpen() moves the colors of many of them, the picture
 * gets more points for its look than others of the same quality. This returns by how much all steps can be coarser, so that it gets about the same:
 * 1 for more than 7 % of them, and 2 for more than 20 %. That would be too much for photos. */
static int
sample_picture(Vp8 *v, const Picture *s)
PROMISE(
	needs(ENCODER(v) && PICTURE(s))
	writes(v->middle, whole(&current), whole(&around))
	gives(returned >= 0 && returned <= 2)
)
{
	Macroblock *const m = &current;
	const int columns = (s->width + 15) >> 4, rows = (s->height + 15) >> 4, all = columns * rows, apart = all < 2 * SAMPLED ? 1 : all / SAMPLED;
	const int moved = apart < 3 ? 1 : (382 * (int64_t) apart + 500) / 1000;
	float sum = 0;
	int count = 0, seen = 0, corrected = 0;
	for (int row = 0; row < rows; row++)
	LOOP(writes(row, sum, count, seen, corrected, m->unseen, m->source, whole(&around)) keeps(row >= 0 && row <= rows && count >= 0) lessens(rows - row))
	{
		Strip strip;
		Unseen unseen[COLUMNS];
		int column = (int) ((int64_t) (apart - moved % apart) * row % apart);
		if (column >= columns)
			continue;
		if (!strip_at(s, row, &strip, unseen))
			break;
		for (; column < columns; column += apart)
		LOOP(writes(column, sum, count, seen, corrected, m->unseen, m->source, whole(&around)) keeps(column >= 0 && count >= 0) lessens(columns > column ? columns - column : 0))
		{
			m->unseen = strip.unseen ? strip.unseen[column] : 0;
			if (m->unseen)
				continue;
			m->source.moved = 0;
			load_source(m, &strip, column);
			seen++;
			corrected += m->source.moved;
			const float worth = worth_of(m->source.wide_luma);
			if (worth != NO_WORTH) {
				sum += worth;
				count++;
			}
		}
	}
	v->middle = count ? sum / count : 0;
	const int coarser = (100 * corrected > 7 * seen) + (5 * corrected > seen);
	return clamp(coarser, 0, v->tuning.most_coarser > 1 ? 2 : 1);
}

/* The finer and coarser steps of a picture */
static void
set_varied(const Vp8 *v, const Picture *s)
PROMISE(needs(ENCODER(v) && PICTURE(s)) writes(whole(varied)))
{
	for (int i = 0; i < 2; i++) {
		Vp8Tuning t = v->tuning;
		t.step = clamp(v->steps[i ? COARSER_STEPS : FINER_STEPS], 0, 127);
		set_steps(&varied[i], &t);
		if (t.effort == EFFORT_SMALL)
			need_stronger_waves(&varied[i], &t, s);
	}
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
	v->vary = v->has_varied && !s->moving && columns * rows >= FEW_VARIED;
	const int coarser = v->vary ? sample_picture(v, s) : 0;
	/* All pictures that are coded together have the same steps. */
	if (!number && coarser != v->coarser)
		set_quantizers(v, coarser);
	if (v->tuning.effort == EFFORT_SMALL) {
		Vp8Tuning now = v->tuning;
		now.step = v->steps[USUAL_STEPS];
		need_stronger_waves(&v->settings, &now, s);
	}
	if (v->vary)
		set_varied(v, s);
	for (int row = 0; row < rows; row++)
	COUNTS(row, rows, whole(runs), whole(v), whole(&current), whole(&around), whole(counts), whole(branches), whole(probs),
		whole(&header), whole(&lanes), heap)
	{
		Coded c;
		if (!code_row(v, s, row, &c))
			return 0;
		runs[row] = c.tokens;
		f->modes.symbols += c.modes;
		f->macroblocks += columns;
		f->skipped += c.skipped;
		for (int k = 0; k < STEP_KINDS; k++)
			f->kinds[k] += c.kinds[k];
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
	const Picture s = { .effort = v->tuning.effort, .allowed = v->tuning.allowed, .bgra = bgra, .alpha = alpha, .moving = moving, .guesses = v->tuning.guesses, .stride = stride, .width = width, .height = height,
		.bytes = (size_t) stride * (height - 1) + 4 * width, .alpha_bytes = (size_t) width * height };
	return add_picture(v, &s);
}

int
vp8_add_visible(Vp8 *v, const uint8_t *bgra, int stride, int width, int height, const Unseen *unseen)
{
	const Picture s = { .effort = v->tuning.effort, .bgra = bgra, .unseen = unseen, .macroblocks = VP8_MACROBLOCKS(width, height), .moving = 1, .guesses = v->tuning.guesses,
		.stride = stride, .width = width, .height = height, .bytes = (size_t) stride * (height - 1) + 4 * width };
	return add_picture(v, &s);
}

int
vp8_add_planes(Vp8 *v, const uint8_t *planes, int width, int height)
{
	const size_t bytes = (size_t) vp8_stride(width) * vp8_rows(height);
	const Picture s = { .effort = v->tuning.effort, .y = planes, .u = planes + bytes, .v = planes + bytes + bytes / 4, .complete = 1,
		.stride = vp8_stride(width), .width = width, .height = height, .bytes = bytes, .colors = bytes / 4 };
	return add_picture(v, &s);
}

int
vp8_add_visible_planes(Vp8 *v, const Vp8Planes *p, int width, int height, const Unseen *unseen)
{
	const Picture s = { .effort = v->tuning.effort, .y = p->y, .u = p->u, .v = p->v, .unseen = unseen, .macroblocks = VP8_MACROBLOCKS(width, height),
		.moving = 1, .guesses = v->tuning.guesses, .stride = p->stride, .width = width, .height = height,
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
		begin_batch(v, count, 1);
	/* The entries of the start are gone if it was in another call. */
	for (int i = 1; begun && i < count; i++)
	COUNTS(i, count, bytes(v->frames, sizeof(v->frames)))
		v->frames[i].part_bits = v->head_bits;
	number_parts(v, count);
	v->coded = 1;
	size_t symbols = v->symbols;
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, symbols, LIST_OF(v), heap)
		keeps(i >= 0 && i <= count)
		keeps(begun || any_picture < 0 || any_picture >= i || ELSEWHERE(v, ONE_OF(any_picture, QUEUE)) || BELONGS(v, ONE_OF(any_picture, QUEUE)))
		lessens(count - i)
	)
	{
		if (!(begun && !i) && !begin_tokens(v, i))
			return 0;
		hand_over(v, i, v->frames[i].early, v->frames[i].rows, 0);
		symbols += v->frames[i].modes.symbols;
	}
	if (!begin_all_modes(v, count))
		return 0;
	mode_vecs[VEC_FIXED][7] = v->skip;
	for (int i = 0; i < 3; i++)
		mode_vecs[VEC_FIXED][8 + i] = v->share[i];
	const int parts = mode_part(v, 0) + count;
	only_proof(__CPROVER_assert(begun || !OF_TABLE(v, any_table, count) || ELSEWHERE(v, ONE_OF(any_picture, QUEUE)) || (BELONGS(v, ONE_OF(any_picture, QUEUE)) && v->said.modes == v->said.vectors),
		"the coefficients of each picture have the probabilities of its own header");)
	return code_partitions(v->list, parts, symbols, v->vectors) && parts_fit(v, parts);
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
	gives(!returned || OUTPUT_LONGER(out, before))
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
	gives(!returned || OUTPUT_LONGER(out, before))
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
	LOOP(writes(k, done, *out, heap) keeps(k >= 0 && k <= parts) keeps(!done || OUTPUT_LONGER(out, entered)) lessens(parts - k))
		done = write_size(&v->list[token_part(v, index, k)], out);
	for (int k = 0; done && k < parts; k++)
	LOOP(writes(k, done, whole(v), *out, heap) keeps(k >= 0 && k <= parts) keeps(!done || OUTPUT_LONGER(out, entered)) lessens(parts - k))
		done = write_part_of(&v->list[token_part(v, index, k)], out);
	return done;
}
