/* A VP8 key frame encoder for small pictures and animation frames. */
#include "encoder.h"
#include <math.h>
#include <stdlib.h>
#include "coder.h"
#include "block.h"

enum { MODE_DC, MODE_TM, MODE_V, MODE_H, SUBMODES = 10 };
enum { QUEUE = VP8_QUEUE, MAX_PARTS = 8 };
static const uint16_t large_cost[4] = { 663, 919, 872, 919 };
static const uint16_t chroma_cost[4] = { 302, 984, 439, 642 };

typedef struct Chunk {
	struct Chunk *next;
	size_t size;
	uint8_t data[];
} Chunk;

/* A list of blocks which are kept between batches. */
typedef struct {
	Chunk *first, *current;
	size_t used;
} Pool;

/* The symbols of a macroblock row. */
typedef struct {
	Span *first, *last;
	uint32_t symbols;
} Row;

typedef struct {
	int width, height, rows, macroblocks, skipped;
	int early;                   /* rows which are coded already */
	Row *row, modes;
	Partition *mode_part, *token_parts;
} Frame;

struct Vp8 {
	Vp8Tuning tuning;
	Matrix small, large, second, chroma;
	int32_t submode_score[SUBMODES][SUBMODES][12] __attribute__((aligned(16)));
	int32_t large_score[4] __attribute__((aligned(16)));
	int32_t chroma_score[4] __attribute__((aligned(16)));
	int filter;
	float penalty;

	Pool tokens, modes;
	size_t symbols;              /* tokens which are not coded yet */
	Frame frames[QUEUE];
	int count, coded, begun;

	/* Edges of the row above, for the widest picture so far. */
	uint8_t *lines;
	int line_width;

	/* Token partitions of every frame, then the partitions of modes. */
	Partition *list;
	int parts, list_size, list_capacity;
	uint8_t *output;
	/* The start of the mode partitions, the same for the whole batch. */
	Coder prefix;
	uint8_t head[2048];
	size_t head_size;
	uint8_t vectors[VECS][16] __attribute__((aligned(16)));
};


/* ---- Memory ---- */

/* Return at least size contiguous bytes, aligned to 16. */
static uint8_t *
pool_reserve(Pool *p, size_t size)
{
	p->used = (p->used + 15) & ~(size_t) 15;
	while (p->current) {
		if (p->used + size <= p->current->size)
			return p->current->data + p->used;
		if (!p->current->next)
			break;
		p->current = p->current->next;
		p->used = 0;
	}
	size_t bytes = size > 60000 ? size : 60000;
	Chunk *c = malloc(sizeof(*c) + bytes);
	if (!c)
		return NULL;
	c->next = NULL;
	c->size = bytes;
	if (p->current)
		p->current->next = c;
	else
		p->first = c;
	p->current = c;
	p->used = 0;
	return c->data;
}

static void
pool_commit(Pool *p, const void *end)
{
	p->used = (const uint8_t *) end - p->current->data;
}

static void
pool_reset(Pool *p)
{
	p->current = p->first;
	p->used = 0;
}

static void
pool_free(Pool *p)
{
	for (Chunk *c = p->first; c;) {
		Chunk *next = c->next;
		free(c);
		c = next;
	}
	*p = (Pool) { 0 };
}

/* ---- Quantizers ---- */

static int
clamp_step(int x, int high)
{
	return x < 0 ? 0 : x > high ? high : x;
}

static vec
dc_then_ac(int dc, int ac)
{
	return wasm_i16x8_replace_lane(wasm_i16x8_splat(ac), 0, dc);
}

/* scale is the scale of the transform output, relative to the format. */
static void
set_matrix(Matrix *m, int dc, int ac, int scale, float dead_dc, float dead_ac)
{
	m->step[0] = dc_then_ac(dc, ac);
	m->step[1] = wasm_i16x8_splat(ac);
	const int inverse_ac = (32768 + scale * ac / 2) / (scale * ac);
	m->inverse[0] = dc_then_ac((32768 + scale * dc / 2) / (scale * dc), inverse_ac);
	m->inverse[1] = wasm_i16x8_splat(inverse_ac);
	const int offset = (int) (dead_ac * scale * ac + 0.5f);
	m->dead[0] = dc_then_ac((int) (dead_dc * scale * dc + 0.5f), offset);
	m->dead[1] = wasm_i16x8_splat(offset);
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
	*t = (Vp8Tuning) {
		.step = clamp_step((int) (127 * (1 - quantizer_scale(quality))), 127),
		.chroma_dc = -2,
		.dead_dc = 0.125f, .dead_ac = 0.05f, .dead_chroma = 0.06f,
		.filter = -1,
		.submode_weight = 11, .mode_weight = 106, .chroma_weight = 120,
		.split_penalty = 1000 / 256.f,
		.symbols = 1 << 20,
	};
}

static void
set_quantizers(Vp8 *v)
{
	const Vp8Tuning *t = &v->tuning;
	const int dc = vp8_dc_steps[t->step], ac = vp8_ac_steps[t->step];
	set_matrix(&v->small, dc, ac, 4, t->dead_dc, t->dead_ac);
	v->large = v->small;
	v->large.inverse[0] = wasm_i16x8_replace_lane(v->large.inverse[0], 0, 0);
	v->large.step[0] = wasm_i16x8_replace_lane(v->large.step[0], 0, 0);
	const int second_ac = ac * 155 / 100;
	set_matrix(&v->second, 2 * dc, second_ac < 8 ? 8 : second_ac, 1, t->dead_dc, t->dead_dc);
	set_matrix(&v->chroma, vp8_dc_steps[clamp_step(t->step + t->chroma_dc, 117)], ac, 4,
		t->dead_chroma, t->dead_chroma);
	for (int above = 0; above < SUBMODES; above++)
		for (int left = 0; left < SUBMODES; left++) {
			int32_t *s = v->submode_score[above][left];
			for (int mode = 0; mode < SUBMODES; mode++)
				s[mode] = (int) (submode_cost[above][left][mode] * t->submode_weight / 256 + 0.5f) << 4 | mode;
			s[10] = s[11] = 1 << 30;
		}
	for (int i = 0; i < 4; i++) {
		v->large_score[i] = large_cost[i] * t->mode_weight / 256;
		v->chroma_score[i] = chroma_cost[i] * t->chroma_weight / 256;
	}
	v->penalty = t->split_penalty * ac * ac;
	/* Level 60 of libwebp, for a single segment. */
	const int level = (ac >> 2) * 300 / 256;
	v->filter = t->filter >= 0 ? t->filter : level < 2 ? 0 : level > 63 ? 63 : level;
}

Vp8 *
vp8_new(const Vp8Tuning *t)
{
	static int ready;
	if (!ready) {
		symbol_tables();
		block_tables();
		ready = 1;
	}
	Vp8 *v = aligned_alloc(16, (sizeof(Vp8) + 15) & ~(size_t) 15);
	if (!v)
		return NULL;
	memset(v, 0, sizeof(*v));
	v->tuning = *t;
	set_quantizers(v);
	return v;
}

static void
drop_output(Vp8 *v)
{
	for (int i = 0; i < v->list_size; i++)
		free(v->list[i].block);
	v->list_size = 0;
	free(v->output);
	v->output = NULL;
}

void
vp8_free(Vp8 *v)
{
	if (!v)
		return;
	pool_free(&v->tokens);
	pool_free(&v->modes);
	free(v->lines);
	drop_output(v);
	free(v->list);
	free(v);
}

/* ---- Source pixels ---- */

enum { MB = 16 };

typedef struct {
	const Vp8 *v;
	uint32_t *tokens, *modes;
	uint8_t *above_y, *above_u, *above_v, *above_modes;
	uint16_t *above_set;
	/* Left columns from bottom to top, then the corner. */
	uint8_t left_y[24], left_u[16], left_v[16];
	uint8_t left_modes[4];
	unsigned left_set, any;            /* blocks with coefficients */
	int last_column;
	vec luma[16], chroma[8];           /* source blocks */
	vec wide_luma[32], wide_chroma[16];
} Macroblock;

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
widen_blocks(Macroblock *m)
{
	for (int i = 0; i < 16; i++) {
		m->wide_luma[2 * i] = wasm_u16x8_extend_low_u8x16(m->luma[i]);
		m->wide_luma[2 * i + 1] = wasm_u16x8_extend_high_u8x16(m->luma[i]);
	}
	for (int i = 0; i < 8; i++) {
		m->wide_chroma[2 * i] = wasm_u16x8_extend_low_u8x16(m->chroma[i]);
		m->wide_chroma[2 * i + 1] = wasm_u16x8_extend_high_u8x16(m->chroma[i]);
	}
}

/* BT.601 with video range. Opaque alpha supplies the constant terms.
 * Chroma is the plain average of four pixels. */
STEP void
import_pixels(Macroblock *m, const uint8_t *p, int stride)
{
	const vec even = SPLAT16(0xff);
	const vec y_br = PAIR16(3210, 8420), y_ga = PAIR16(16529, 2120);
	const vec u_br = PAIR16(14400, -4860), u_ga = PAIR16(-9540, 16512);
	const vec v_br = PAIR16(-2342, 14400), v_ga = PAIR16(-12058, 16512);
	vec row[16], u[8], v[8];
	for (int y = 0; y < 16; y += 2, p += 2 * stride) {
		vec br[4], ga[4], light[2][4];
		for (int i = 0; i < 4; i++) {
			const vec a = wasm_v128_load(p + 16 * i), b = wasm_v128_load(p + stride + 16 * i);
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
		u[y / 2] = wasm_i16x8_narrow_i32x4(weigh(br0, ga0, u_br, u_ga, 17), weigh(br1, ga1, u_br, u_ga, 17));
		v[y / 2] = wasm_i16x8_narrow_i32x4(weigh(br0, ga0, v_br, v_ga, 17), weigh(br1, ga1, v_br, v_ga, 17));
	}
	for (int y = 0; y < 4; y++)
		columns_of(row[4 * y], row[4 * y + 1], row[4 * y + 2], row[4 * y + 3], m->luma + 4 * y);
	for (int y = 0; y < 2; y++) {
		vec c[4];
		columns_of(wasm_u8x16_narrow_i16x8(u[4 * y], v[4 * y]), wasm_u8x16_narrow_i16x8(u[4 * y + 1], v[4 * y + 1]),
			wasm_u8x16_narrow_i16x8(u[4 * y + 2], v[4 * y + 2]), wasm_u8x16_narrow_i16x8(u[4 * y + 3], v[4 * y + 3]), c);
		m->chroma[2 * y] = c[0];
		m->chroma[2 * y + 1] = c[1];
		m->chroma[4 + 2 * y] = c[2];
		m->chroma[4 + 2 * y + 1] = c[3];
	}
	widen_blocks(m);
}

/* The same for planes */
STEP void
import_planes(Macroblock *m, const uint8_t *y, const uint8_t *u, const uint8_t *v, int stride)
{
	for (int i = 0; i < 4; i++, y += 4 * stride)
		columns_of(wasm_v128_load(y), wasm_v128_load(y + stride), wasm_v128_load(y + 2 * stride),
			wasm_v128_load(y + 3 * stride), m->luma + 4 * i);
	for (int i = 0; i < 2; i++) {
		vec row[4], c[4];
		for (int k = 0; k < 4; k++, u += stride / 2, v += stride / 2)
			row[k] = wasm_v128_load64_lane(v, wasm_v128_load64_zero(u), 1);
		columns_of(row[0], row[1], row[2], row[3], c);
		m->chroma[2 * i] = c[0];
		m->chroma[2 * i + 1] = c[1];
		m->chroma[4 + 2 * i] = c[2];
		m->chroma[4 + 2 * i + 1] = c[3];
	}
	widen_blocks(m);
}

/* Copy a block, repeating the last row and column of the picture. */
static void
copy_edge_pixels(uint32_t out[256], const uint8_t *p, int stride, int w, int h)
{
	for (int y = 0; y < 16; y++) {
		const uint32_t *row = (const uint32_t *) (p + (y < h ? y : h - 1) * stride);
		for (int x = 0; x < 16; x++)
			out[16 * y + x] = row[x < w ? x : w - 1];
	}
}

/* Hidden pixels take the mean colour of the visible ones in their 8x8
 * quarter, or in the block when a quarter has none. */
STEP void
fill_hidden(uint32_t pixels[256])
{
	const vec opaque = SPLAT32(-0x1000000);
	const vec zero = wasm_i32x4_splat(0);
	vec sum[4], total = zero;
	int number[4], all = 0;
	for (int q = 0; q < 4; q++) {
		const uint32_t *p = pixels + (q & 1) * 8 + (q >> 1) * 128;
		vec s = zero, hidden = zero;
		for (int y = 0; y < 8; y++, p += 16)
			for (int i = 0; i < 2; i++) {
				const vec c = wasm_v128_load(p + 4 * i);
				const vec hide = wasm_i32x4_eq(wasm_v128_and(c, opaque), zero);
				const vec seen = wasm_v128_andnot(c, hide);
				s = wasm_i16x8_add(s, wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(seen), wasm_u16x8_extend_high_u8x16(seen)));
				hidden = wasm_i32x4_add(hidden, hide);
			}
		sum[q] = wasm_i32x4_add(wasm_u32x4_extend_low_u16x8(s), wasm_u32x4_extend_high_u16x8(s));
		number[q] = 64 + wasm_i32x4_extract_lane(hidden, 0) + wasm_i32x4_extract_lane(hidden, 1) +
			wasm_i32x4_extract_lane(hidden, 2) + wasm_i32x4_extract_lane(hidden, 3);
		total = wasm_i32x4_add(total, sum[q]);
		all += number[q];
	}
	for (int q = 0; q < 4; q++) {
		const vec s = number[q] ? sum[q] : total;
		const float scale = 1.f / (number[q] ? number[q] : all);
		vec mean = wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_add(wasm_f32x4_mul(wasm_f32x4_convert_i32x4(s),
			wasm_f32x4_splat(scale)), wasm_f32x4_splat(0.5f)));
		mean = wasm_i16x8_narrow_i32x4(mean, mean);
		mean = wasm_v128_or(wasm_u8x16_narrow_i16x8(mean, mean), opaque);
		uint32_t *p = pixels + (q & 1) * 8 + (q >> 1) * 128;
		for (int y = 0; y < 8; y++, p += 16)
			for (int i = 0; i < 2; i++) {
				const vec c = wasm_v128_load(p + 4 * i);
				const vec hide = wasm_i32x4_eq(wasm_v128_and(c, opaque), zero);
				wasm_v128_store(p + 4 * i, wasm_v128_bitselect(mean, wasm_v128_or(c, opaque), hide));
			}
	}
}

/* ---- Mode decisions ---- */

INLINE vec
add_lanes4(vec a, vec b, vec c, vec d)
{
	const vec ab = wasm_i32x4_add(zip_low32(a, b), zip_high32(a, b));
	const vec cd = wasm_i32x4_add(zip_low32(c, d), zip_high32(c, d));
	return wasm_i32x4_add(low_halves(ab, cd), high_halves(ab, cd));
}

INLINE vec
squares(vec s0, vec s1, vec p)
{
	const vec d0 = wasm_i16x8_sub(s0, wasm_u16x8_extend_low_u8x16(p));
	const vec d1 = wasm_i16x8_sub(s1, wasm_u16x8_extend_high_u8x16(p));
	return wasm_i32x4_add(wasm_i32x4_dot_i16x8(d0, d0), wasm_i32x4_dot_i16x8(d1, d1));
}

/* Score the ten predictions of a block. The low four bits hold the mode. */
INLINE unsigned
best_submode(vec e, vec s0, vec s1, const int32_t score[12])
{
	const Edge s = smooth_edge(e);
	const vec lower = low_halves(s.two, s.three);
	const vec upper = wasm_v128_or(pick8(s.two, 5, 6, 7, 8, 9, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1),
		pick8(s.three, -1, -1, -1, -1, -1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12));
	const vec dc = squares(s0, s1, predict_dc(e));
	const vec tm = squares(s0, s1, predict_tm(e));
	const vec ve = squares(s0, s1, pick8(s.three, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9));
	const vec he = squares(s0, s1, pick8(s.three, 4, 3, 2, 1, 4, 3, 2, 1, 4, 3, 2, 1, 4, 3, 2, 1));
	const vec rd = squares(s0, s1, pick8(s.three, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 8, 7, 6, 5));
	/* upper = two[5..9], three[3..12] */
	const vec vr = squares(s0, s1, pick8(upper, 0, 7, 6, 5, 1, 8, 0, 7, 2, 9, 1, 8, 3, 10, 2, 9));
	const vec ld = squares(s0, s1, pick8(s.three, 7, 8, 9, 10, 8, 9, 10, 11, 9, 10, 11, 12, 10, 11, 12, 13));
	const vec vl = squares(s0, s1, pick8(upper, 1, 9, 2, 10, 2, 10, 3, 11, 3, 11, 4, 12, 4, 12, 13, 14));
	/* lower = two[0..7], three[0..7] */
	const vec hd = squares(s0, s1, pick8(lower, 4, 3, 2, 1, 13, 12, 11, 10, 14, 4, 3, 2, 15, 13, 12, 11));
	const vec hu = squares(s0, s1, pick8(lower, 3, 2, 1, 0, 11, 10, 9, 0, 2, 1, 0, 0, 10, 9, 0, 0));
	vec a = wasm_i32x4_shl(add_lanes4(dc, tm, ve, he), 4), b = wasm_i32x4_shl(add_lanes4(rd, vr, ld, vl), 4);
	vec c = wasm_i32x4_shl(add_lanes4(hd, hu, hd, hu), 4);
	a = wasm_i32x4_add(a, wasm_v128_load(score));
	b = wasm_i32x4_add(b, wasm_v128_load(score + 4));
	c = wasm_i32x4_add(c, wasm_v128_load(score + 8));
	a = wasm_i32x4_min(wasm_i32x4_min(a, b), c);
	a = wasm_i32x4_min(a, swap_halves(a));
	a = wasm_i32x4_min(a, wasm_i32x4_shuffle(a, a, 1, 0, 3, 2));
	return wasm_i32x4_extract_lane(a, 0);
}

/* Assemble the neighbours of the four blocks in a row. left holds five
 * pixels from the bottom up to the corner, above 16 pixels and right the
 * four which follow them. */
#define EDGE_0(left, above) wasm_v128_or( \
	pick8(left, 0, 0, 1, 2, 3, 4, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1), \
	pick8(above, -1, -1, -1, -1, -1, -1, 0, 1, 2, 3, 4, 5, 6, 7, 7, 7))
#define EDGE_1(block, above) wasm_v128_or( \
	pick8(block, 15, 15, 14, 13, 12, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1), \
	pick8(above, -1, -1, -1, -1, -1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11, 11))
#define EDGE_2(block, above) wasm_v128_or( \
	pick8(block, 15, 15, 14, 13, 12, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1), \
	pick8(above, -1, -1, -1, -1, -1, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15, 15))
#define EDGE_3(block, above, right) EDGE_1(block, wasm_i8x16_shuffle(above, right, \
	8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23))

/* The bottom rows of four blocks. */
INLINE vec
bottom_row(const vec r[4])
{
	/* The top byte of each column, narrowed twice. */
	return wasm_u8x16_narrow_i16x8(wasm_i16x8_narrow_i32x4(wasm_u32x4_shr(r[0], 24), wasm_u32x4_shr(r[1], 24)),
		wasm_i16x8_narrow_i32x4(wasm_u32x4_shr(r[2], 24), wasm_u32x4_shr(r[3], 24)));
}

INLINE vec
right_pixels(const Macroblock *m)
{
	/* The last macroblock of a row repeats the pixel above it. */
	return m->last_column ? wasm_i8x16_splat(m->above_y[15]) : wasm_v128_load32_zero(m->above_y + 16);
}

/* Choose the 4x4 modes from source pixels. At a high quality they are
 * close to the reconstruction, and the blocks do not wait for it. */
STEP int
choose_submodes(Macroblock *m, uint8_t mode[16], int limit)
{
	const vec right = right_pixels(m);
	vec above = wasm_v128_load(m->above_y);
	int total = 0;
	const uint8_t *up = m->above_modes;
	for (int y = 0; y < 4; y++) {
		const vec *s = m->luma + 4 * y, *w = m->wide_luma + 8 * y;
		const vec left = wasm_v128_load64_zero(m->left_y + 12 - 4 * y);
		uint8_t *out = mode + 4 * y;
		unsigned r = best_submode(EDGE_0(left, above), w[0], w[1], m->v->submode_score[up[0]][m->left_modes[y]]);
		out[0] = r & 15;
		total += r >> 4;
		r = best_submode(EDGE_1(s[0], above), w[2], w[3], m->v->submode_score[up[1]][out[0]]);
		out[1] = r & 15;
		total += r >> 4;
		r = best_submode(EDGE_2(s[1], above), w[4], w[5], m->v->submode_score[up[2]][out[1]]);
		out[2] = r & 15;
		total += r >> 4;
		r = best_submode(EDGE_3(s[2], above, right), w[6], w[7], m->v->submode_score[up[3]][out[2]]);
		out[3] = r & 15;
		total += r >> 4;
		if (total >= limit)
			break;
		above = bottom_row(s);
		up = out;
	}
	return total;
}

/* Predictions of whole macroblocks, for a square of n * n blocks. */
typedef struct {
	vec column[8];     /* pixels above, repeated over the columns */
	vec row[4];        /* pixels to the left, repeated over the rows */
	vec corner, dc;
} Large;

INLINE int
sum16(vec x)
{
	x = wasm_i32x4_dot_i16x8(x, SPLAT16(1));
	x = wasm_i32x4_add(x, swap_halves(x));
	return wasm_i32x4_extract_lane(x, 0) + wasm_i32x4_extract_lane(x, 1);
}

STEP void
large_edges(Large *p, const uint8_t *above, const uint8_t *left, int n, int has_above, int has_left)
{
	const vec top = n == 4 ? wasm_v128_load(above) : wasm_v128_load64_zero(above);
	const vec side = n == 4 ? wasm_v128_load(left) : wasm_v128_load64_zero(left);
	for (int x = 0; x < n; x++) {
		const vec four = wasm_v128_load32_zero(above + 4 * x);
		p->column[2 * x] = pick8(four, 0, -1, 0, -1, 0, -1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1);
		p->column[2 * x + 1] = pick8(four, 2, -1, 2, -1, 2, -1, 2, -1, 3, -1, 3, -1, 3, -1, 3, -1);
	}
	for (int y = 0; y < n; y++)
		p->row[y] = pick8(wasm_v128_load32_zero(left + 4 * (n - 1 - y)), 3, -1, 2, -1, 1, -1, 0, -1, 3, -1, 2, -1, 1, -1, 0, -1);
	p->corner = wasm_i16x8_splat(left[4 * n]);
	int sum = 0, count = 0;
	if (has_above) {
		sum += sum16(wasm_u16x8_extadd_pairwise_u8x16(top));
		count++;
	}
	if (has_left) {
		sum += sum16(wasm_u16x8_extadd_pairwise_u8x16(side));
		count++;
	}
	const int size = 4 * n * count;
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
{
	vec dc = wasm_i32x4_splat(0), tm = dc, ve = dc, he = dc;
	for (int y = 0; y < n; y++) {
		const vec lift = wasm_i16x8_sub(p->row[y], p->corner);
		for (int i = 0; i < 2 * n; i++) {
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

static int
best_of_four(vec errors, const int32_t bias[4], int *score)
{
	int32_t s[4];
	wasm_v128_store(s, wasm_i32x4_add(errors, wasm_v128_load(bias)));
	int best = 0;
	for (int i = 1; i < 4; i++)
		if (s[i] < s[best])
			best = i;
	*score = s[best];
	return best;
}

/* ---- Coding ---- */

INLINE void
residual(vec s0, vec s1, vec p0, vec p1, vec c[2])
{
	forward(wasm_i16x8_sub(s0, p0), wasm_i16x8_sub(s1, p1), c);
}

/* Predict, code and reconstruct a 4x4 block. */
INLINE vec
code_submode(Macroblock *m, vec e, const vec wide[2], int mode, int x, int y, unsigned *set)
{
	const vec p = mode == MODE_DC ? predict_dc(e) : mode == MODE_TM ? predict_tm(e) : predict_mode(e, mode);
	const vec p0 = wasm_u16x8_extend_low_u8x16(p), p1 = wasm_u16x8_extend_high_u8x16(p);
	vec c[2];
	residual(wide[0], wide[1], p0, p1, c);
	const unsigned above = *set >> x & 1, left = m->left_set >> y & 1;
	const unsigned some = code_block(&m->tokens, &m->v->small, c, 3, above + left);
	*set = (*set & ~(1u << x)) | some << x;
	m->left_set = (m->left_set & ~(1u << y)) | some << y;
	m->any |= some;
	return some ? reconstruct(c[0], c[1], p0, p1) : p;
}

/* Keep the right column for the next macroblock. */
INLINE void
put_sides(Macroblock *m, vec r0, vec r1, vec r2, vec r3)
{
	const vec a = zip_high32(r3, r2), b = zip_high32(r1, r0);
	wasm_v128_store(m->left_y, pick8(high_halves(a, b), 3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12));
}

STEP void
code_split(Macroblock *m, const uint8_t mode[16], unsigned *set)
{
	const vec right = right_pixels(m);
	vec above = wasm_v128_load(m->above_y);
	const uint8_t corner = m->above_y[15];
	vec side[4];
	for (int y = 0; y < 4; y++, mode += 4) {
		const vec *w = m->wide_luma + 8 * y;
		const vec left = wasm_v128_load64_zero(m->left_y + 12 - 4 * y);
		vec r[4];
		r[0] = code_submode(m, EDGE_0(left, above), w, mode[0], 0, y, set);
		r[1] = code_submode(m, EDGE_1(r[0], above), w + 2, mode[1], 1, y, set);
		r[2] = code_submode(m, EDGE_2(r[1], above), w + 4, mode[2], 2, y, set);
		r[3] = code_submode(m, EDGE_3(r[2], above, right), w + 6, mode[3], 3, y, set);
		side[y] = r[3];
		above = bottom_row(r);
	}
	put_sides(m, side[0], side[1], side[2], side[3]);
	m->left_y[16] = corner;
	wasm_v128_store(m->above_y, above);
}

/* The Walsh-Hadamard transform of the 16 DC coefficients, which have two
 * fractional bits. */
static void
second_forward(const int16_t in[16], int16_t out[16])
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

STEP void
code_large(Macroblock *m, const Large *p, int mode, unsigned *set)
{
	vec pred[32], c[16][2];
	int16_t dc[16], wide[16];
	large_prediction(p, mode, 4, pred);
	for (int i = 0; i < 16; i++) {
		residual(m->wide_luma[2 * i], m->wide_luma[2 * i + 1], pred[2 * i], pred[2 * i + 1], c[i]);
		dc[i] = wasm_i16x8_extract_lane(c[i][0], 0);
	}
	second_forward(dc, wide);
	const Matrix *q = &m->v->second;
	vec w0 = wasm_v128_load(wide), w1 = wasm_v128_load(wide + 8);
	const vec s0 = wasm_i16x8_shr(w0, 15), s1 = wasm_i16x8_shr(w1, 15);
	const vec m0 = wasm_i16x8_q15mulr_sat(wasm_i16x8_sub(wasm_i16x8_abs(w0), q->dead[0]), q->inverse[0]);
	const vec m1 = wasm_i16x8_q15mulr_sat(wasm_i16x8_sub(wasm_i16x8_abs(w1), q->dead[1]), q->inverse[1]);
	const unsigned context = (*set >> 8 & 1) + (m->left_set >> 8 & 1);
	const unsigned some = put_block(&m->tokens, m0, m1, s0, s1, 0, 1, context);
	m->any |= some;
	w0 = wasm_i16x8_mul(wasm_i16x8_sub(wasm_v128_xor(m0, s0), s0), q->step[0]);
	w1 = wasm_i16x8_mul(wasm_i16x8_sub(wasm_v128_xor(m1, s1), s1), q->step[1]);
	wasm_v128_store(wide, w0);
	wasm_v128_store(wide + 8, w1);
	second_inverse(wide, dc);

	unsigned above = *set & 15, left = m->left_set & 15;
	vec r[16];
	for (int i = 0; i < 16; i++) {
		const int x = i & 3, y = i >> 2;
		const unsigned one = code_block(&m->tokens, &m->v->large, c[i], 0, (above >> x & 1) + (left >> y & 1));
		above = (above & ~(1u << x)) | one << x;
		left = (left & ~(1u << y)) | one << y;
		m->any |= one;
		/* Only the edges predict other macroblocks. */
		if (x != 3 && y != 3)
			continue;
		c[i][0] = wasm_v128_or(c[i][0], wasm_v128_and(wasm_i32x4_splat(dc[i]), KEPT16(-1, 0, 0, 0, 0, 0, 0, 0)));
		r[i] = reconstruct(c[i][0], c[i][1], pred[2 * i], pred[2 * i + 1]);
	}
	*set = (*set & ~0x10fu) | above | some << 8;
	m->left_set = (m->left_set & ~0x10fu) | left | some << 8;
	m->left_y[16] = m->above_y[15];
	put_sides(m, r[3], r[7], r[11], r[15]);
	wasm_v128_store(m->above_y, bottom_row(r + 12));
}

STEP int
code_chroma(Macroblock *m, const Large p[2], int mode, unsigned *set)
{
	for (int plane = 0; plane < 2; plane++) {
		vec pred[8], r[4];
		large_prediction(&p[plane], mode, 2, pred);
		unsigned above = *set >> (4 + 2 * plane) & 3, left = m->left_set >> (4 + 2 * plane) & 3;
		for (int i = 0; i < 4; i++) {
			const int x = i & 1, y = i >> 1;
			vec c[2];
			residual(m->wide_chroma[8 * plane + 2 * i], m->wide_chroma[8 * plane + 2 * i + 1], pred[2 * i], pred[2 * i + 1], c);
			const unsigned one = code_block(&m->tokens, &m->v->chroma, c, 2, (above >> x & 1) + (left >> y & 1));
			above = (above & ~(1u << x)) | one << x;
			left = (left & ~(1u << y)) | one << y;
			m->any |= one;
			if (!i)
				continue;
			r[i] = reconstruct(c[0], c[1], pred[2 * i], pred[2 * i + 1]);
		}
		const unsigned bits = 3u << (4 + 2 * plane);
		*set = (*set & ~bits) | above << (4 + 2 * plane);
		m->left_set = (m->left_set & ~bits) | left << (4 + 2 * plane);
		uint8_t *top = plane ? m->above_v : m->above_u, *side = plane ? m->left_v : m->left_u;
		side[8] = top[7];
		const vec sides = pick8(zip_high32(r[3], r[1]), 11, 10, 9, 8, 15, 14, 13, 12, 11, 10, 9, 8, 15, 14, 13, 12);
		wasm_v128_store64_lane(side, sides, 0);
		vec row = wasm_i16x8_narrow_i32x4(wasm_u32x4_shr(r[2], 24), wasm_u32x4_shr(r[3], 24));
		row = wasm_u8x16_narrow_i16x8(row, row);
		wasm_v128_store64_lane(top, row, 0);
	}
	return 0;
}

static void
fill_edges(Macroblock *m, const Large *y, const Large c[2])
{
	const int light = wasm_i16x8_extract_lane(y->dc, 0);
	m->left_y[16] = m->above_y[15];
	m->left_u[8] = m->above_u[7];
	m->left_v[8] = m->above_v[7];
	memset(m->left_y, light, 16);
	memset(m->above_y, light, 16);
	memset(m->left_u, wasm_i16x8_extract_lane(c[0].dc, 0), 8);
	memset(m->above_u, wasm_i16x8_extract_lane(c[0].dc, 0), 8);
	memset(m->left_v, wasm_i16x8_extract_lane(c[1].dc, 0), 8);
	memset(m->above_v, wasm_i16x8_extract_lane(c[1].dc, 0), 8);
}

INLINE uint32_t
fixed_symbol(int row)
{
	return symbol_of(row_bits[row], row, VEC_FIXED);
}

/* Returns whether the macroblock has no coefficients. */
static int
code_macroblock(Macroblock *m, int visible, int has_above, int has_left)
{
	const Vp8 *v = m->v;
	Large y, c[2];
	large_edges(&y, m->above_y, m->left_y, 4, has_above, has_left);
	large_edges(&c[0], m->above_u, m->left_u, 2, has_above, has_left);
	large_edges(&c[1], m->above_v, m->left_v, 2, has_above, has_left);
	if (!visible) {
		fill_edges(m, &y, c);
		memset(m->above_modes, 0, 4);
		memset(m->left_modes, 0, 4);
		*m->above_set = 0;
		m->left_set = 0;
		*m->modes++ = fixed_symbol(ROW_SKIP + 1);
		*m->modes++ = fixed_symbol(ROW_I16 + MODE_DC);
		*m->modes++ = fixed_symbol(ROW_CHROMA + MODE_DC);
		return 1;
	}

	int score;
	uint8_t split[16];
	int mode = best_of_four(large_errors(&y, m->wide_luma, 4), v->large_score, &score);
	const int limit = score - (int) v->penalty;
	const int divided = limit > 0 && choose_submodes(m, split, limit) < limit;
	const vec errors = wasm_i32x4_add(large_errors(&c[0], m->wide_chroma, 2), large_errors(&c[1], m->wide_chroma + 8, 2));
	const int chroma = best_of_four(errors, v->chroma_score, &score);

	uint32_t *const start = m->tokens;
	m->any = 0;
	unsigned set = *m->above_set;
	const unsigned before = set & 256, side = m->left_set & 256;
	if (divided)
		code_split(m, split, &set);
	else
		code_large(m, &y, mode, &set);
	code_chroma(m, c, chroma, &set);
	const int skip = !m->any;
	if (skip) {
		m->tokens = start;
		set = divided ? before : 0;
		m->left_set = divided ? side : 0;
	}
	*m->above_set = set;

	*m->modes++ = fixed_symbol(ROW_SKIP + skip);
	if (divided) {
		*m->modes++ = fixed_symbol(ROW_I4);
		const uint8_t *up = m->above_modes;
		for (int i = 0; i < 16; i += 4) {
			int left = m->left_modes[i / 4];
			for (int x = 0; x < 4; x++) {
				const int now = split[i + x];
				*m->modes++ = symbol_of(row_bits[ROW_SUBMODE + now], ROW_SUBMODE + now, 10 * up[x] + left);
				left = now;
			}
			m->left_modes[i / 4] = left;
			up = split + i;
		}
		memcpy(m->above_modes, split + 12, 4);
	}
	else {
		*m->modes++ = fixed_symbol(ROW_I16 + mode);
		memset(m->above_modes, mode, 4);
		memset(m->left_modes, mode, 4);
	}
	*m->modes++ = fixed_symbol(ROW_CHROMA + chroma);
	return skip;
}

enum {
	/* Bounds for one macroblock. */
	MB_SYMBOLS = 25 * BLOCK_SYMBOLS + BLOCK_SLACK,
	MB_MODES = 19,
};

/* ---- Statistics and headers ---- */

typedef struct {
	uint32_t zero, one;
} Tally;

/* For each vector: 12 classes with more coefficients after them, 12 which
 * end the block. The vectors of the start: 2 * context + nonempty. */
enum { SAMPLES = 32000, SAMPLE = 64 };
typedef uint16_t Counts[VECS][32];

/* Count every step-th run of symbols, the next one at the given offset.
 * Returns the offset for the following frame. */
STEP size_t
count_symbols(const Frame *f, uint16_t *counts, int step, size_t at)
{
	for (int row = 0; row < f->rows; row++)
		for (const Span *s = f->row[row].first; s; s = s->next) {
			const size_t n = s->end - s->symbol;
			for (; at < n; at += SAMPLE * step)
				for (size_t i = at; i < n && i < at + SAMPLE; i++)
					counts[(s->symbol[i] >> 19 & 0x1fe0) | (s->symbol[i] >> 9 & 31)]++;
			at -= n;
		}
	return at;
}

static int64_t
branch_cost(Tally t, int p)
{
	return (int64_t) t.zero * vp8_bit_cost[p] + (int64_t) t.one * vp8_bit_cost[255 - p];
}

/* Fold the counts of symbols into counts for each node of the tree. */
STEP void
count_branches(const Counts counts, Tally out[4][8][3][11])
{
	memset(out, 0, sizeof(Tally) * 4 * 8 * 3 * 11);
	for (int type = 0; type < 4; type++) {
		uint32_t sum[8][3][12] = { 0 };
		for (int n = type == 0; n < 16; n++)
			for (int context = 0; context < 3; context++) {
				const uint16_t *c = counts[(16 * type + n) * 3 + context];
				uint32_t *s = sum[bands[n]][context], more = 0, last = 0;
				for (int class = 0; class < 12; class++) {
					s[class] += c[class] + c[16 + class];
					more += c[class];
					last += c[16 + class];
				}
				if (n == 15)
					continue;
				Tally *next = &out[type][bands[n + 1]][1][0];
				next->zero += c[17];
				next->one += c[1];
				next = &out[type][bands[n + 1]][2][0];
				next->zero += last - c[17];
				next->one += more - c[0] - c[1];
			}
		for (int band = 0; band < 8; band++)
			for (int context = 0; context < 3; context++) {
				const uint32_t *s = sum[band][context];
				Tally *t = out[type][band][context];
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
		for (int context = 0; context < 3; context++) {
			const uint16_t *c = counts[VEC_START + 3 * type];
			Tally *t = &out[type][type == 0][context][0];
			t->zero += c[2 * context];
			t->one += c[2 * context + 1];
		}
	}
}

typedef struct {
	uint16_t entry[1056 * 9 + 128];
	int n;
} Header;

static void
put_bits(Header *h, unsigned value, int bits)
{
	while (bits--)
		h->entry[h->n++] = entry_of(128, value >> bits & 1);
}

static void
put_signed(Header *h, int value, int bits)
{
	put_bits(h, value != 0, 1);
	if (value) {
		put_bits(h, value < 0 ? -value : value, bits);
		put_bits(h, value < 0, 1);
	}
}

/* Everything which precedes the modes is the same for the whole batch. */
STEP void
write_header(const Vp8 *v, Header *h, TokenProbs probs, Tally branch[4][8][3][11], int step, int frames, int skip)
{
	const Vp8Tuning *t = &v->tuning;
	put_bits(h, 0, 2);                    /* colour space, clamping */
	put_bits(h, 0, 1);                    /* no segments */
	put_bits(h, 0, 1);                    /* normal loop filter */
	put_bits(h, v->filter, 6);
	put_bits(h, 0, 3);                    /* sharpness */
	put_bits(h, 0, 1);                    /* no filter deltas */
	put_bits(h, __builtin_ctz(v->parts), 2);
	put_bits(h, t->step, 7);
	put_signed(h, 0, 4);
	put_signed(h, 0, 4);
	put_signed(h, 0, 4);
	put_signed(h, t->chroma_dc, 4);
	put_signed(h, 0, 4);
	put_bits(h, 0, 1);                    /* do not keep probabilities */
	for (int type = 0; type < 4; type++)
		for (int band = 0; band < 8; band++)
			for (int context = 0; context < 3; context++)
				for (int i = 0; i < 11; i++) {
					const Tally c = branch[type][band][context][i];
					const int update = vp8_update_probs[type][band][context][i];
					int p = vp8_token_probs[type][band][context][i], use = 0;
					const uint32_t total = c.zero + c.one;
					if (total) {
						/* The counts are samples below 2^16. */
						const int next = c.one ? 255 - (int) (c.one * 255 / total) : 255;
						/* Each picture of the batch repeats the updates. */
						const int64_t gain = (branch_cost(c, p) - branch_cost(c, next)) * step;
						const int price = frames * (vp8_bit_cost[255 - update] - vp8_bit_cost[update] + 8 * 256);
						if (gain > price && next > 0) {
							use = 1;
							p = next;
						}
					}
					h->entry[h->n++] = entry_of(update, use);
					if (use)
						put_bits(h, p, 8);
					probs[type][band][context][i] = p;
				}
	put_bits(h, 1, 1);
	put_bits(h, skip, 8);
}

/* ---- Pictures ---- */

/* Continue a row in a new span with room for some more symbols. */
static uint32_t *
start_span(Pool *p, Row *r, int symbols)
{
	Span *s = (Span *) pool_reserve(p, sizeof(Span) + symbols * sizeof(uint32_t));
	if (!s)
		return NULL;
	s->next = NULL;
	if (r->last)
		r->last->next = s;
	else
		r->first = s;
	r->last = s;
	return s->symbol;
}

static void
end_span(Pool *p, Row *r, uint32_t *end)
{
	r->last->end = end;
	r->symbols += end - r->last->symbol;
	pool_commit(p, end);
}

static int
prepare_lines(Vp8 *v, int columns)
{
	if (columns > v->line_width) {
		free(v->lines);
		v->lines = malloc(columns * (16 + 8 + 8 + 4 + 2) + 64);
		if (!v->lines) {
			v->line_width = 0;
			return 0;
		}
		v->line_width = columns;
	}
	return 1;
}

/* 0: hidden, 1: partly visible, 2: opaque */
static int
visibility(const uint8_t *alpha, int width, int w, int h)
{
	unsigned any = 0, all = 255;
	if (w == 16) {
		vec o = wasm_i32x4_splat(0), a = wasm_i32x4_splat(-1);
		for (int y = 0; y < h; y++, alpha += width) {
			const vec p = wasm_v128_load(alpha);
			o = wasm_v128_or(o, p);
			a = wasm_v128_and(a, p);
		}
		any = wasm_v128_any_true(o);
		all = wasm_i8x16_bitmask(wasm_i8x16_eq(a, wasm_i32x4_splat(-1))) == 0xffff ? 255 : 0;
	}
	else
		for (int y = 0; y < h; y++, alpha += width)
			for (int x = 0; x < w; x++) {
				any |= alpha[x];
				all &= alpha[x];
			}
	return all == 255 ? 2 : any != 0;
}

/* Independent partitions advance together, so a small batch needs more of
 * them. Each costs about five bytes. */
static int
choose_parts(const Vp8 *v, int frames, size_t symbols)
{
	int rows = 1, parts = 1;
	for (int i = 0; i < frames; i++)
		if (v->frames[i].rows > rows)
			rows = v->frames[i].rows;
	while (parts < MAX_PARTS && 2 * parts <= rows && 2 * parts * frames <= LANES &&
		symbols > (size_t) 1000 * parts * frames)
		parts *= 2;
	return parts;
}

/* Choose the probabilities from the symbols so far, and lay out all
 * partitions. */
static int
begin_batch(Vp8 *v, int frames)
{
	static Counts counts __attribute__((aligned(16)));
	static Tally branch[4][8][3][11];
	static TokenProbs probs;
	static Header header;
	int macroblocks = 0, skipped = 0;
	size_t mode_symbols = 0, at = 0;
	const int step = 1 + (int) (v->symbols / SAMPLES);
	memset(counts, 0, sizeof(counts));
	for (int i = 0; i < frames; i++) {
		const Frame *f = &v->frames[i];
		macroblocks += f->macroblocks;
		skipped += f->skipped;
		mode_symbols += f->modes.symbols;
		at = count_symbols(f, &counts[0][0], step, at);
	}
	count_branches(counts, branch);
	const int skip = skipped ? 255 - skipped * 255 / macroblocks : 255;
	mode_vecs[VEC_FIXED][7] = skip ? skip : 1;
	v->parts = v->tuning.parts ? v->tuning.parts : choose_parts(v, frames, v->symbols);
	header.n = 0;
	write_header(v, &header, probs, branch, step, frames, mode_vecs[VEC_FIXED][7]);
	token_vectors(v->vectors, probs);
	/* The coder also writes one byte before the start of a partition. */
	v->prefix = coder_start(v->head + 1);
	code_single(&v->prefix, header.entry, header.n);
	v->head_size = v->prefix.out - v->head;

	drop_output(v);
	const int count = frames * (v->parts + 1);
	if (count > v->list_capacity) {
		free(v->list);
		v->list = malloc(count * sizeof(Partition));
		v->list_capacity = v->list ? count : 0;
		if (!v->list)
			return 0;
	}
	/* A symbol rarely needs more than one byte. */
	v->output = malloc(v->symbols + mode_symbols + count * (LANE_BYTES + 1) + frames * v->head_size);
	if (!v->output)
		return 0;
	uint8_t *out = v->output;
	Partition *p = v->list;
	for (int i = 0; i < frames; i++) {
		Frame *f = &v->frames[i];
		f->token_parts = p;
		for (int k = 0; k < v->parts; k++, p++) {
			size_t symbols = 0;
			for (int row = k; row < f->rows; row += v->parts)
				symbols += f->row[row].symbols;
			*p = (Partition) { .vectors = v->vectors, .start = out + 1, .coder = coder_start(out + 1) };
			p->limit = out += symbols + LANE_BYTES + 1;
		}
	}
	for (int i = 0; i < frames; i++, p++) {
		Frame *f = &v->frames[i];
		f->mode_part = p;
		*p = (Partition) { .vectors = mode_vecs, .start = out + 1 };
		p->limit = out += v->head_size + f->modes.symbols + LANE_BYTES + 1;
	}
	v->list_size = count;
	v->begun = 1;
	return 1;
}

static void
set_symbols(Partition *p, const Span *s)
{
	p->span = s;
	p->symbol = s ? s->symbol : NULL;
}

/* Hand the rows of a frame to its token partitions in turn. */
static void
assign_rows(const Vp8 *v, Frame *f, int from, int to, int open)
{
	for (int k = 0; k < v->parts; k++) {
		const Span *first = NULL;
		for (int row = from + k; row < to; row += v->parts) {
			if (!first)
				first = f->row[row].first;
			f->row[row].last->next = row + v->parts < to ? f->row[row + v->parts].first : NULL;
		}
		set_symbols(&f->token_parts[k], first);
		f->token_parts[k].open = open;
	}
}

/* Code the rows of a large picture which are complete. */
static int
code_early(Vp8 *v, int from, int to)
{
	Frame *f = &v->frames[0];
	if (!v->begun && !begin_batch(v, 1))
		return 0;
	assign_rows(v, f, from, to, 1);
	if (!code_partitions(f->token_parts, v->parts))
		return 0;
	pool_reset(&v->tokens);
	v->symbols = 0;
	return 1;
}

typedef struct {
	const uint8_t *bgra, *alpha;
	int stride;
	const uint8_t *planes;       /* instead of the pixels */
	int width, height;
} Picture;

/* Load the source of a macroblock. Returns whether any of it is visible. */
static int
import_macroblock(Macroblock *m, const Picture *s, int column, int row)
{
	if (s->planes) {
		const int stride = vp8_stride(s->width), rows = vp8_rows(s->height);
		const uint8_t *const u = s->planes + stride * rows + 4 * row * stride + 8 * column;
		import_planes(m, s->planes + 16 * row * stride + 16 * column, u, u + stride / 2 * (rows / 2), stride);
		return 1;
	}
	const int w = s->width - 16 * column < 16 ? s->width - 16 * column : 16;
	const int h = s->height - 16 * row < 16 ? s->height - 16 * row : 16;
	const uint8_t *const p = s->bgra + 16 * row * s->stride + 64 * column;
	const int visible = s->alpha ? visibility(s->alpha + 16 * row * s->width + 16 * column, s->width, w, h) : 2;
	if (visible == 1 || (visible && (w < 16 || h < 16))) {
		uint32_t copy[256] __attribute__((aligned(16)));
		copy_edge_pixels(copy, p, s->stride, w, h);
		if (visible == 1)
			fill_hidden(copy);
		import_pixels(m, (const uint8_t *) copy, 64);
	}
	else if (visible)
		import_pixels(m, p, s->stride);
	return visible != 0;
}

static int
add_picture(Vp8 *v, const Picture *s)
{
	const int width = s->width, height = s->height;
	if (v->coded) {
		v->count = v->coded = v->begun = 0;
		v->symbols = 0;
		pool_reset(&v->tokens);
		pool_reset(&v->modes);
	}
	if (v->count == QUEUE)
		return 0;
	const int columns = (width + 15) >> 4, rows_ = (height + 15) >> 4;
	Frame *f = &v->frames[v->count];
	*f = (Frame) { .width = width, .height = height, .rows = rows_ };
	if (!prepare_lines(v, columns))
		return 0;
	f->row = (Row *) pool_reserve(&v->modes, rows_ * sizeof(Row));
	if (!f->row)
		return 0;
	memset(f->row, 0, rows_ * sizeof(Row));
	pool_commit(&v->modes, f->row + rows_);

	Macroblock m;
	m.v = v;
	uint8_t *line_y = v->lines, *line_u = line_y + 16 * columns, *line_v = line_u + 8 * columns;
	uint8_t *line_modes = line_v + 8 * columns;
	uint16_t *line_set = (uint16_t *) (line_modes + 4 * columns);
	memset(line_y, 127, 32 * columns);
	memset(line_modes, 0, 4 * columns);
	memset(line_set, 0, 2 * columns);

	for (int row = 0; row < rows_; row++) {
		Row *const r = &f->row[row];
		m.modes = start_span(&v->modes, &f->modes, columns * MB_MODES);
		m.tokens = start_span(&v->tokens, r, MB_SYMBOLS);
		if (!m.modes || !m.tokens)
			return 0;
		memset(m.left_y, 129, sizeof(m.left_y));
		memset(m.left_u, 129, sizeof(m.left_u));
		memset(m.left_v, 129, sizeof(m.left_v));
		if (!row)
			m.left_y[16] = m.left_u[8] = m.left_v[8] = 127;
		memset(m.left_modes, 0, 4);
		m.left_set = 0;
		for (int column = 0; column < columns; column++) {
			if ((uint8_t *) (m.tokens + MB_SYMBOLS) > v->tokens.current->data + v->tokens.current->size) {
				end_span(&v->tokens, r, m.tokens);
				m.tokens = start_span(&v->tokens, r, MB_SYMBOLS);
				if (!m.tokens)
					return 0;
			}
			m.above_y = line_y + 16 * column;
			m.above_u = line_u + 8 * column;
			m.above_v = line_v + 8 * column;
			m.above_modes = line_modes + 4 * column;
			m.above_set = line_set + column;
			m.last_column = column == columns - 1;
			const int visible = import_macroblock(&m, s, column, row);
			f->skipped += code_macroblock(&m, visible, row > 0, column > 0);
		}
		end_span(&v->tokens, r, m.tokens);
		end_span(&v->modes, &f->modes, m.modes);
		f->macroblocks += columns;
		v->symbols += r->symbols;
		if (v->symbols > (size_t) v->tuning.symbols && !v->count && (row + 1) % MAX_PARTS == 0 && row + 1 < rows_) {
			if (!code_early(v, f->early, row + 1))
				return 0;
			f->early = row + 1;
		}
	}
	v->count++;
	return 1;
}

int
vp8_add(Vp8 *v, const uint8_t *bgra, int stride, int width, int height, const uint8_t *alpha)
{
	const Picture s = { .bgra = bgra, .alpha = alpha, .stride = stride, .width = width, .height = height };
	return add_picture(v, &s);
}

int
vp8_add_planes(Vp8 *v, const uint8_t *planes, int width, int height)
{
	const Picture s = { .planes = planes, .width = width, .height = height };
	return add_picture(v, &s);
}

static size_t
part_size(const Partition *p)
{
	return p->coder.out - p->start;
}

int
vp8_flush(Vp8 *v)
{
	if (v->coded || !v->count)
		return 1;
	if (!v->begun && !begin_batch(v, v->count))
		return 0;
	/* Tokens come first. They are longer and fill the lanes. */
	for (int i = 0; i < v->count; i++) {
		Frame *f = &v->frames[i];
		assign_rows(v, f, f->early, f->rows, 0);
		Partition *p = f->mode_part;
		set_symbols(p, f->modes.first);
		memcpy(p->start - 1, v->head, v->head_size);
		p->coder = v->prefix;
		p->coder.out = p->start - 1 + v->head_size;
	}
	v->coded = 1;
	if (!code_partitions(v->list, v->list_size))
		return 0;
	for (int i = 0; i < v->list_size; i++)
		if (part_size(&v->list[i]) >> (&v->list[i] < v->frames[0].mode_part ? 24 : 19))
			return 0;
	return 1;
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
	const Frame *f = &v->frames[index];
	size_t size = 10 + part_size(f->mode_part) + 3 * (v->parts - 1);
	for (int k = 0; k < v->parts; k++)
		size += part_size(&f->token_parts[k]);
	return size;
}

int
vp8_write(Vp8 *v, int index, Output *out)
{
	const Frame *f = &v->frames[index];
	const uint32_t first = part_size(f->mode_part);
	const uint32_t tag = 1 << 4 | first << 5;
	const uint8_t head[10] = { tag, tag >> 8, tag >> 16, 0x9d, 0x01, 0x2a,
		f->width, f->width >> 8, f->height, f->height >> 8 };
	int done = output_write(out, head, 10) && output_write(out, f->mode_part->start, first);
	for (int k = 0; done && k < v->parts - 1; k++) {
		const size_t n = part_size(&f->token_parts[k]);
		done = output_write(out, (const uint8_t[]) { n, n >> 8, n >> 16 }, 3);
	}
	for (int k = 0; done && k < v->parts; k++) {
		Partition *const p = &f->token_parts[k];
		done = output_write(out, p->start, part_size(p));
		free(p->block);
		p->block = NULL;
	}
	return done;
}
