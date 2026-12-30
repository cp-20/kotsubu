/* Frames before the last one, which come back
 *
 * In recordings of a screen, a menu closes, a cursor blinks or a page is shown again. Then a part of the picture is as it was some
 * frames ago, or nearly. Decoders have places for eight frames, and a block can say that it comes from one of them. We keep these
 * frames, too: the pixels of each superblock that has changed since then. For each square of the source, there is a number, which
 * nearly certainly is another one if a pixel is, and a few mean colors, which tell if two squares look nearly the same. */
#pragma once
#include "encoder-moves.h"

/* For tests that try other places */
#ifndef PLACE
#define PLACE(best) best
#endif

enum {
	PLACES = 8,                  /* for frames, also for the last one */
	SQUARES = SIDE / 8 * (SIDE / 8),
};

/* A superblock of an earlier frame */
typedef struct {
	int frames;                  /* that have it */
	uint64_t marks[SQUARES];
	vec looks[SQUARES];
	uint16_t life[SQUARES];      /* How many frames had each square? */
	uint8_t pixels[] __attribute__((aligned(16)));
} Kept;

typedef struct {
	int superblocks;             /* of the picture */
	size_t size, bytes;          /* of a Kept, and all of them */
	/* For each place, what the superblocks of its frame have, or NULL for those that are as in the last frame */
	Kept **kept[PLACES];
	int known, lost;             /* Which places have a frame, and which of these frames aren't complete, as bits */
	int last;                    /* the place of the last frame, */
	int place;                   /* and that for the new one, which is the last frame after that */
	int used;                    /* The new frame can have squares of this one, or -1. */
	int in_vain;                 /* So many squares have changed since the last use, or -1: nobody looks for them any more. */
	/* For all squares of the last frame and the new one, and the first frame with it */
	uint64_t *marks, *new_marks;
	vec *looks, *new_looks;
	uint16_t *since;
	/* For each superblock, which of its squares look nearly the same in two places, and in the new frame and a place */
	uint64_t (*near)[PLACES][PLACES], (*new_near)[PLACES];
	uint8_t *changes;            /* Did a superblock ever change? If not, all places have the same there. */
} Earlier;

static int
earlier_start(Earlier *e, int superblocks, size_t pixels)
{
	const size_t squares = (size_t) superblocks * SQUARES;
	e->superblocks = superblocks;
	e->size = sizeof(Kept) + pixels;
	e->marks = calloc(squares, sizeof(*e->marks));
	e->new_marks = calloc(squares, sizeof(*e->new_marks));
	e->since = calloc(squares, sizeof(*e->since));
	e->looks = aligned_alloc(16, squares * sizeof(*e->looks));
	e->new_looks = aligned_alloc(16, squares * sizeof(*e->new_looks));
	e->near = malloc(superblocks * sizeof(*e->near));
	e->new_near = calloc(superblocks, sizeof(*e->new_near));
	e->changes = calloc(superblocks, 1);
	int complete = e->marks && e->new_marks && e->since && e->looks && e->new_looks && e->near && e->new_near && e->changes;
	if (complete) {
		memset(e->looks, 0, squares * sizeof(*e->looks));
		memset(e->new_looks, 0, squares * sizeof(*e->new_looks));
		memset(e->near, 255, superblocks * sizeof(*e->near));
	}
	for (int i = 0; i < PLACES; i++) {
		e->kept[i] = calloc(superblocks, sizeof(Kept *));
		complete &= !!e->kept[i];
	}
	return complete;
}

INLINE void
let_go(Earlier *e, Kept **at)
{
	Kept *const k = *at;
	*at = NULL;
	if (k && !--k->frames) {
		free(k);
		e->bytes -= e->size;
	}
}

static void
let_all_go(Earlier *e, int place)
{
	for (int i = 0; e->kept[place] && i < e->superblocks; i++)
		let_go(e, &e->kept[place][i]);
	e->known &= ~(1 << place);
	e->lost &= ~(1 << place);
}

static void
earlier_end(Earlier *e)
{
	for (int i = 0; i < PLACES; i++) {
		let_all_go(e, i);
		free(e->kept[i]);
	}
	free(e->marks);
	free(e->new_marks);
	free(e->since);
	free(e->looks);
	free(e->new_looks);
	free(e->near);
	free(e->new_near);
	free(e->changes);
}

/* Random numbers, of which none begins with 0 or 255 */
static const uint32_t keys[64] __attribute__((aligned(16))) = {
	0xd5e23888, 0x3d034cb5, 0xea35a5a6, 0x4259d53a, 0x69c624bc, 0x25fc033e, 0x93f2dcbd, 0x4a219753,
	0x0c8165f2, 0xca651d33, 0xe7ad3ab7, 0x79ed09f7, 0x7b9b5a1f, 0xd011ff74, 0xa9c6bca2, 0xabb1cf18,
	0xd8126c86, 0x97388ddc, 0x6229a7c9, 0x4300632f, 0x171441c0, 0xd9131c5f, 0xdbcaf21b, 0x3c6db08b,
	0x998cdc83, 0x3c431b1b, 0x023a0671, 0xf6c0c923, 0xed9158d3, 0xece4d2a5, 0x2f99e98c, 0x08c6cc0b,
	0x528b695c, 0x741170a1, 0xb9855c09, 0xc93e2d70, 0x4d0d4b12, 0xe1f5a8a3, 0x029520af, 0xf5c06968,
	0x4501622d, 0xc334a358, 0x308e9e66, 0x2f9aafd3, 0x35e76223, 0x5640144f, 0x7005b134, 0x7ef28c42,
	0x3c801138, 0xc7723e1e, 0x225563ec, 0x1537b552, 0xae64c530, 0xe286b298, 0x3631ca75, 0xafa13940,
	0xcc45bc1b, 0x8bc213b1, 0x7429c977, 0x6eb253a6, 0x37bada5b, 0x2ba6cd14, 0x0e5ee602, 0xf72b55ed,
};

/* A number for 8 x 8 pixels, of which only the bits in `mask` count: the sums of products of two pixels, after the keys have changed
 * them. No factor is zero if a pixel is opaque or transparent, so another pixel always is another product. */
INLINE uint64_t
mark_of(const uint8_t *from, size_t stride, uint32_t mask)
{
	const vec used = wasm_i32x4_splat(mask);
	vec sums[2] = { wasm_i64x2_const_splat(0), wasm_i64x2_const_splat(0) };
#pragma clang loop unroll(full)
	for (int y = 0; y < 8; y++) {
		const vec a = wasm_v128_xor(wasm_v128_and(wasm_v128_load(from + y * stride), used), wasm_v128_load(keys + 8 * y));
		const vec b = wasm_v128_xor(wasm_v128_and(wasm_v128_load(from + y * stride + 16), used), wasm_v128_load(keys + 8 * y + 4));
		sums[0] = wasm_i64x2_add(sums[0], wasm_u64x2_extmul_low_u32x4(a, b));
		sums[1] = wasm_i64x2_add(sums[1], wasm_u64x2_extmul_high_u32x4(a, b));
	}
	uint64_t all = 0;
	for (int i = 0; i < 2; i++) {
		all = (all ^ all >> 32 ^ (uint64_t) wasm_i64x2_extract_lane(sums[i], 0)) * 0x9e3779b185ebca87;
		all = (all ^ all >> 32 ^ (uint64_t) wasm_i64x2_extract_lane(sums[i], 1)) * 0xc2b2ae3d27d4eb4f;
	}
	return all ^ all >> 32;
}

/* The mean colors of the four quarters of 8 x 8 pixels */
INLINE vec
look_of(const uint8_t *from, size_t stride, uint32_t mask)
{
	const vec used = wasm_i32x4_splat(mask);
	vec parts[4];
#pragma clang loop unroll(full)
	for (int q = 0; q < 4; q++) {
		vec sum = wasm_i16x8_const_splat(0);
#pragma clang loop unroll(full)
		for (int y = 0; y < 4; y++) {
			const vec row = wasm_v128_and(wasm_v128_load(from + (q / 2 * 4 + y) * stride + q % 2 * 16), used);
			sum = wasm_i16x8_add(sum, wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(row), wasm_u16x8_extend_high_u8x16(row)));
		}
		parts[q] = wasm_u16x8_shr(wasm_i16x8_add(sum, wasm_i64x2_shuffle(sum, sum, 1, 0)), 4);
	}
	return wasm_u8x16_narrow_i16x8(wasm_i64x2_shuffle(parts[0], parts[1], 0, 2), wasm_i64x2_shuffle(parts[2], parts[3], 0, 2));
}

/* The marks and looks of the squares of a superblock that aren't in `same`. There are no new ones for all others. */
STEP void
mark_squares(Earlier *e, int number, uint64_t same, const uint8_t *rgba, size_t stride, int width, int height, uint32_t mask)
{
	uint64_t *const to = e->new_marks + number * SQUARES;
	vec *const looks = e->new_looks + number * SQUARES;
	for (uint64_t rest = ~same; rest; rest &= rest - 1) {
		const int i = __builtin_ctzll(rest), x = i % 8 * 8, y = i / 8 * 8;
		const uint8_t *const from = rgba + y * stride + 4 * x;
		if (x + 8 <= width && y + 8 <= height) {
			to[i] = mark_of(from, stride, mask);
			looks[i] = look_of(from, stride, mask);
			continue;
		}
		if (x >= width || y >= height)
			continue;
		uint8_t part[8 * 32] = { 0 };
		for (int j = 0; j < 8 && y + j < height; j++)
			memcpy(part + 32 * j, from + j * stride, 4 * at_most(width - x, 8));
		to[i] = mark_of(part, 32, mask);
		looks[i] = look_of(part, 32, mask);
	}
}

/* Which squares are the same in two lists of marks */
INLINE uint64_t
equal_marks(const uint64_t *a, const uint64_t *b)
{
	uint64_t all = 0;
	for (int i = 0; i < SQUARES; i += 2)
		all |= (uint64_t) wasm_i64x2_bitmask(wasm_i64x2_eq(wasm_v128_load(a + i), wasm_v128_load(b + i))) << i;
	return all;
}

/* Which of these squares look nearly the same: no mean color is further away. */
INLINE uint64_t
near_squares(const vec *a, const vec *b, uint64_t squares)
{
	const vec most = wasm_i8x16_const_splat(MOST_APART);
	uint64_t all = 0;
	for (; squares; squares &= squares - 1) {
		const int i = __builtin_ctzll(squares);
		const vec far = wasm_v128_or(wasm_u8x16_sub_sat(a[i], b[i]), wasm_u8x16_sub_sat(b[i], a[i]));
		all |= (uint64_t) !wasm_v128_any_true(wasm_u8x16_sub_sat(far, most)) << i;
	}
	return all;
}

/* Compare the new frame with all places. `same` says for each superblock which squares are as in the last frame. */
STEP void
find_near(Earlier *e, const uint64_t *same)
{
	for (int i = 0; i < e->superblocks; i++) {
		uint64_t *const to = e->new_near[i];
		if (!~same[i]) {
			if (e->changes[i])
				memcpy(to, e->near[i][e->last], sizeof(*e->new_near));
			continue;
		}
		e->changes[i] = 1;
		const vec *const looks = e->new_looks + i * SQUARES;
		to[e->last] = same[i] | near_squares(looks, e->looks + i * SQUARES, ~same[i]);
		for (int p = 0; p < PLACES; p++) {
			if (p == e->last || !(e->known >> p & 1))
				continue;
			const Kept *const k = e->kept[p][i];
			int other = 0;
			while (other < p && (!(e->known >> other & 1) || e->kept[other][i] != k))
				other++;
			to[p] = !k ? to[e->last] : other < p ? to[other] : (e->near[i][e->last][p] & same[i]) | near_squares(looks, k->looks, ~same[i]);
		}
	}
}

/* Choose the earlier frame that has most of what is new. `changed` is the number of squares, and `least` says how many of them an
 * earlier frame needs. More than one at a time hardly makes files smaller. */
STEP void
choose_used(Earlier *e, const uint64_t *same, int changed, int least)
{
	int most = changed / PART_BACK > least ? changed / PART_BACK : least;
	e->used = -1;
	for (int p = 0; p < PLACES; p++) {
		if (p == e->last || !(e->known >> p & 1))
			continue;
		int count = 0;
		for (int i = 0; i < e->superblocks; i++)
			if (~same[i])
				count += __builtin_popcountll(e->new_near[i][p] & ~e->new_near[i][e->last]);
		if (count > most) {
			most = count;
			e->used = p;
		}
	}
	e->in_vain = e->used < 0 ? e->in_vain + changed : 0;
	if (e->in_vain <= MOST_IN_VAIN * SQUARES * e->superblocks)
		return;
	e->in_vain = -1;
	for (int p = 0; p < PLACES; p++)
		let_all_go(e, p);
	e->place = e->last;
}

/* What would be lost without the frame at a place: squares that neither the new frame nor another place has, and more if they were
 * there for long */
STEP int
worth_of(const Earlier *e, const uint64_t *same, int place, int number)
{
	int worth = 0;
	for (int i = 0; i < e->superblocks; i++) {
		const Kept *const k = e->kept[place][i];
		if (place == e->last ? !~same[i] : !k)
			continue;
		uint64_t there = e->new_near[i][place];
		for (int p = 0; p < PLACES; p++)
			if (p != place && e->known >> p & 1)
				there |= e->near[i][place][p];
		for (uint64_t rest = ~there; rest; rest &= rest - 1) {
			const int j = __builtin_ctzll(rest);
			worth += k ? k->life[j] : number - e->since[i * SQUARES + j];
		}
	}
	return worth;
}

/* The new frame needs a place: that of the frame that is worth least. */
STEP void
choose_place(Earlier *e, const uint64_t *same, int number)
{
	int least = INT32_MAX, best = 0;
	for (int p = 0; p < PLACES; p++) {
		const int worth = e->known >> p & 1 ? worth_of(e, same, p, number) : -1;
		if (worth < least) {
			least = worth;
			best = p;
		}
	}
	e->place = PLACE(best);
}

/* A superblock of the last frame gets other pixels. Those before that stay for all frames that have them, but not for the one that
 * leaves its place. Without memory, these frames can't be used any more. `planes` are the places in the last frame. */
STEP void
keep_earlier(Earlier *e, int number, int frame, uint8_t *const planes[PLANES], const int strides[PLANES], int count, int halved)
{
	Kept *k = NULL;
	for (int i = 0; i < PLACES; i++) {
		Kept **const at = &e->kept[i][number];
		if (i == e->place || !(e->known >> i & 1) || *at)
			continue;
		if (!k && e->bytes + e->size <= MOST_KEPT && (k = aligned_alloc(16, e->size))) {
			e->bytes += e->size;
			k->frames = 0;
			memcpy(k->marks, e->marks + number * SQUARES, sizeof(k->marks));
			memcpy(k->looks, e->looks + number * SQUARES, sizeof(k->looks));
			for (int j = 0; j < SQUARES; j++)
				k->life[j] = frame - e->since[number * SQUARES + j];
			uint8_t *to = k->pixels;
			for (int p = 0; p < count; p++) {
				const int side = SIDE >> (p ? halved : 0);
				for (int y = 0; y < side; y++, to += side)
					copy_row(to, planes[p] + y * strides[p], side);
			}
		}
		if (k)
			k->frames++;
		else
			e->lost |= 1 << i;
		*at = k;
	}
}

/* After all superblocks of a frame */
static void
earlier_next(Earlier *e, const uint64_t *same, int number)
{
	const int new = e->place;
	for (int i = 0; i < e->superblocks; i++) {
		for (int p = 0; p < PLACES && e->changes[i]; p++)
			e->near[i][new][p] = e->near[i][p][new] = p == new ? ~(uint64_t) 0 : e->new_near[i][p];
		let_go(e, &e->kept[new][i]);
		if (!~same[i])
			continue;
		const size_t from = i * SQUARES;
		/* Squares are there for as long as they look nearly the same. */
		for (uint64_t rest = ~e->new_near[i][e->last]; rest; rest &= rest - 1)
			e->since[from + __builtin_ctzll(rest)] = number;
		for (uint64_t rest = ~same[i]; rest; rest &= rest - 1) {
			const size_t j = from + __builtin_ctzll(rest);
			e->marks[j] = e->new_marks[j];
			e->looks[j] = e->new_looks[j];
		}
	}
	e->last = new;
	e->known |= 1 << new;
	for (int p = 0; p < PLACES; p++)
		if (e->lost >> p & 1)
			let_all_go(e, p);
}
