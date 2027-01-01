/* Builds the samples of trees, and filters them: ITU-T H.265, sections 8.4.4, 8.6
 * and 8.7. This is for samples of the type Sample. */
#include "samples.h"
#include "transforms.h"
#include "predict.h"
#include "residual.h"
#include "filters.h"
#ifdef SMALL
#include "small.h"
#endif

/* ---- Blocks ---- */

/* The transforms of blocks with more than 4 x 4 samples, after hevc_scale(). Bytes have a function for each size. */
#ifdef SMALL
#define TRANSFORMS(n) \
	STEP void \
	NAME(add_##n)(int w, int h, int16_t *levels, int bits, Sample *p, int stride) \
	{ \
		NAME(transform)(n, hevc_waves_##n, w, h, levels, bits, p, stride); \
	}
TRANSFORMS(8)
TRANSFORMS(16)
TRANSFORMS(32)
#undef TRANSFORMS

INLINE void
NAME(add_any)(int size, int w, int h, int16_t *levels, int bits, Sample *p, int stride)
{
	if (size == 3)
		NAME(add_8)(w, h, levels, bits, p, stride);
	else if (size == 4)
		NAME(add_16)(w, h, levels, bits, p, stride);
	else
		NAME(add_32)(w, h, levels, bits, p, stride);
}
#else
STEP void
NAME(add_any)(int size, int w, int h, int16_t *levels, int bits, Sample *p, int stride)
{
	NAME(transform)(1 << size, size == 3 ? hevc_waves_8 : size == 4 ? hevc_waves_16 : hevc_waves_32, w, h, levels, bits, p, stride);
}
#endif

STEP void
NAME(add_4)(int color, int16_t *levels, int bits, Sample *p, int stride)
{
	const vec even = wasm_v128_load(levels), odd = wasm_v128_load(levels + 8), most = wasm_i16x8_splat((1 << bits) - 1);
	vec more[2];
	clear_levels(levels, 1, 1, 0);
	small_transform(color ? hevc_waves_4 : hevc_sines_4, even, odd, wasm_i32x4_splat(1 << (19 - bits)), 20 - bits, more);
	for (int y = 0; y < 4; y++) {
		const vec v = y & 1 ? swap_halves(more[y / 2]) : more[y / 2];
		NAME(put)(p + y * stride, NAME(limits)(wasm_i16x8_add_sat(NAME(wide)(p + y * stride), v), most), 4);
	}
}

/* Adds what the levels of a block mean. */
static void
NAME(add_levels)(const Sequence *s, const Picture *picture, const Block *b, int plane, int16_t *levels, int bits, Sample *p, int stride)
{
	/* The part of the block with levels, in squares */
	uint32_t columns = b->coded | b->coded >> 32;
	columns |= columns >> 16;
	columns |= columns >> 8;
	const int w = 32 - __builtin_clz((columns & 255) | 1), h = (71 - __builtin_clzll(b->coded | 1)) >> 3, size = b->size;
	hevc_scale(s, picture, b, plane, levels, w, h);
	if (b->single && size > 2) {
		const int first = levels[0];
		levels[0] = 0;
		NAME(add_same)((((64 * first + 64) >> 7) * 64 + (1 << (19 - bits))) >> (20 - bits), 1 << size, bits, p, stride);
	} else if (size == 2) {
		NAME(add_4)(plane > 0, levels, bits, p, stride);
	} else {
		NAME(add_any)(size, w, h, levels, bits, p, stride);
	}
}

/* Rare kinds of differences: without a transform, or with a part of the one in the
 * first plane, which is in `first` */
static void
NAME(add_rare)(const Sequence *s, const Picture *picture, const Block *b, int plane, int16_t *levels, Sample *p, int stride, int32_t *first)
{
	const int bits = s->bits[plane > 0], n = 1 << b->size;
	int32_t rest[32 * 32];
	if (b->kind == NOTHING)
		memset(rest, 0, 4 * n * n);
	else
		hevc_difference(s, picture, b, plane, levels, rest);
	if (first && !plane)
		memcpy(first, rest, 4 * n * n);
	for (int y = 0; y < n; y++)
		for (int x = 0; x < n; x++) {
			int value = rest[y * n + x];
			if (b->cross)
				value += (b->cross * ((int32_t) ((uint32_t) first[y * n + x] << s->bits[1]) >> s->bits[0])) >> 3;
			p[y * stride + x] = NAME(limited)(p[y * stride + x] + value, bits);
		}
}

/* Samples that aren't compressed */
static void
NAME(copy_raw)(int16_t *levels, int n, Sample *p, int stride)
{
	for (int y = 0; y < n; y++)
		for (int x = 0; x < n; x++)
			p[y * stride + x] = (uint16_t) levels[y * n + x];
	memset(levels, 0, 2 * n * n);
}

/* Section 8.4.4.1 for a block. `first` has the difference in the first plane if other
 * planes can need it. */
static void
NAME(build)(const Sequence *s, const Picture *picture, Tree *t, int plane, const Block *b, Sample *at, int stride, Sample *lefts, int32_t *first)
{
	const int bits = s->bits[plane > 0], n = 1 << b->size;
	Sample *const p = at + b->y * stride + b->x, *const left = lefts + b->y;
	int16_t *const levels = t->levels + 16 * b->levels;
	if (b->kind == RAW) {
		NAME(copy_raw)(levels, n, p, stride);
	} else {
		NAME(predict_any)(s, b, plane, p, stride, left);
	}
	if (first && !plane && (b->kind == NOTHING || b->kind == RAW))
		memset(first, 0, 4 * n * n);
	else if (first || b->kind == SKIPPED || b->kind == EXACT)
		NAME(add_rare)(s, picture, b, plane, levels, p, stride, first);
	else if (b->kind == TRANSFORM)
		NAME(add_levels)(s, picture, b, plane, levels, bits, p, stride);
	for (int y = 0; y < n; y++)
		left[y] = p[y * stride + n - 1];
}

/* All blocks of a tree. `column` is the number of the tree in its row. `lefts` has the
 * last column of samples that was built, for each plane. */
void
NAME(hevc_build)(const Strip *r, Tree *t, int column, uint16_t lefts[3][2 * SIDE])
{
	const Sequence *const s = r->sequence;
	Sample *at[3] = { 0, 0, 0 };
	for (int plane = 0; plane < (s->chroma ? 3 : 1); plane++)
		at[plane] = (Sample *) r->samples[plane] + (column << (s->block - shift_w(s, plane)));
	if (r->picture->cross) {
		int32_t first[32 * 32];
		for (int i = 0; i < t->count[0]; i++)
			for (int plane = 0; plane < 3; plane++)
				if (i < t->count[plane])
					NAME(build)(s, r->picture, t, plane, &t->blocks[plane][i], at[plane], r->stride[plane], (Sample *) lefts[plane], first);
		return;
	}
	for (int plane = 0; plane < 3; plane++)
		for (int i = 0; i < t->count[plane]; i++) {
#ifdef SMALL
			if (t->blocks[plane][i].size == 2) {
				i = plane ? small_blocks_of_colors(s, r->picture, t, plane, i, at[plane], r->stride[plane], (Sample *) lefts[plane])
					: small_blocks_of_brightness(s, r->picture, t, i, at[plane], r->stride[plane], (Sample *) lefts[plane]);
				if (i >= t->count[plane])
					break;
			}
#endif
			NAME(build)(s, r->picture, t, plane, &t->blocks[plane][i], at[plane], r->stride[plane], (Sample *) lefts[plane], 0);
		}
}

/* Fills the place of a tree that is missing or incomplete with zeros. */
void
NAME(hevc_empty)(const Strip *r, int column)
{
	const Sequence *const s = r->sequence;
	for (int plane = 0; plane < (s->chroma ? 3 : 1); plane++) {
		const int left = column << (s->block - shift_w(s, plane)), top = r->row << (s->block - shift_h(s, plane));
		const int side = 1 << (s->block - shift_w(s, plane)), rows = 1 << (s->block - shift_h(s, plane));
		const int w = (s->w >> shift_w(s, plane)) - left, h = (s->h >> shift_h(s, plane)) - top;
		for (int y = 0; y < (h < rows ? h : rows); y++)
			memset((Sample *) r->samples[plane] + y * r->stride[plane] + left, 0, sizeof(Sample) * (w < side ? w : side));
	}
}

/* Exchanges the row above the trees with the one that other blocks need. */
static void
NAME(exchange)(const Strip *r)
{
	const Sequence *const s = r->sequence;
	for (int plane = 0; plane < (s->chroma ? 3 : 1); plane++) {
		Sample *const a = (Sample *) r->samples[plane] - r->stride[plane], *const b = r->plain[plane];
		for (int x = 0; x < s->w >> shift_w(s, plane); x++) {
			const Sample value = a[x];
			a[x] = b[x];
			b[x] = value;
		}
	}
}

void
NAME(hevc_before)(const Strip *r)
{
	if (r->row)
		NAME(exchange)(r);
}

/* Everything that follows once all trees of the row are there */
void
NAME(hevc_after)(const Strip *r)
{
	const Sequence *const s = r->sequence;
	const int planes = s->chroma ? 3 : 1;
	if (r->row)
		NAME(exchange)(r);
	for (int plane = 0; plane < planes; plane++) {
		const int rows = 1 << (s->block - shift_h(s, plane)), rest = (s->h >> shift_h(s, plane)) - r->row * rows;
		if (rest > rows)
			memcpy(r->plain[plane], (Sample *) r->samples[plane] + (rows - 1) * r->stride[plane], sizeof(Sample) * (s->w >> shift_w(s, plane)));
	}
	NAME(deblock)(r, 1);
	NAME(deblock)(r, 0);
	for (int plane = 1; plane < planes; plane++) {
		NAME(deblock_colors)(r, plane, 1);
		NAME(deblock_colors)(r, plane, 0);
	}
	if (s->sao)
		for (int plane = 0; plane < planes; plane++)
			NAME(offset)(r, plane);
}
